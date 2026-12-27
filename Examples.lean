module

public import Solution

/-!
# Examples and edge cases

For an infinite pure set, a unary trace is constant away from all
the coordinates of the sample. The resulting linear estimate and
the equality formula give dp-rank one. We then apply the registered
home-sort theorem to every positive arity. We also check what happens
for an empty object tuple and for an inconsistent partial type.
-/

open FirstOrder FirstOrder.Language Finset
open scoped ENNReal Classical

namespace VC.Examples
@[expose] public section

variable {m k n : ℕ} {L : Language.{0, 0}} {T : L.Theory}

/-- All unary formulas over a fixed sample in the empty language are
constant on the complement of the parameter coordinates. -/
theorem pure_bound {M : Type} [Language.empty.Structure M]
    (φ : Language.empty.Formula (Fin 1 ⊕ Fin k)) (b : Fin n → Fin k → M) :
    (traces ∅ φ b).card ≤ n * k + 1 := by
  let S := (univ : Finset (Fin n × Fin k)).image fun i => b i.1 i.2
  let P (v : M) := univ.filter fun i => Holds φ (fun _ => v) (b i)
  have hs (i : Fin n) (j : Fin k) : b i j ∈ S :=
    mem_image.mpr ⟨(i, j), mem_univ _, rfl⟩
  have ho : ∃ u : Finset (Fin n), ∀ v ∉ S, P v = u := by
    by_cases h : ∃ a, a ∉ S
    · obtain ⟨a, ha⟩ := h
      refine ⟨P a, fun v hv => ?_⟩
      let f : M ≃[Language.empty] M := { toEquiv := _root_.Equiv.swap v a }
      have he : f ∘ (fun _ : Fin 1 => v) = fun _ => a :=
        funext fun _ => _root_.Equiv.swap_apply_left v a
      have hb (i : Fin n) : f ∘ b i = b i := by
        funext j
        exact _root_.Equiv.swap_apply_of_ne_of_ne
          (fun hh => hv (hh ▸ hs i j)) (fun hh => ha (hh ▸ hs i j))
      refine Finset.ext fun i => ?_
      simp only [P, mem_filter, mem_univ, true_and]
      have eq := Same.map_elim f.toElementaryEmbedding (fun _ : Fin 1 => v) (b i)
      change Same Language.empty _ (Sum.elim (f ∘ (fun _ : Fin 1 => v)) (f ∘ b i)) at eq
      rw [he, hb] at eq
      exact eq φ
    exact ⟨∅, fun v hv => (h ⟨v, hv⟩).elim⟩
  obtain ⟨u, hu⟩ := ho
  have ht : traces ∅ φ b ⊆ insert u (S.image P) := by
    intro t h
    obtain ⟨x, _, hx⟩ := mem_traces.mp h
    have he : x = fun _ => x 0 := funext fun i => congrArg x (Subsingleton.elim i _)
    rw [he] at hx
    have hP : t = P (x 0) := Finset.ext fun i => by simp only [P, mem_filter, mem_univ,
      true_and, hx]
    rw [hP]
    by_cases hmem : x 0 ∈ S
    · exact mem_insert_of_mem (mem_image_of_mem _ hmem)
    · rw [hu _ hmem]
      exact mem_insert_self _ _
  have hS : S.card ≤ n * k := card_image_le.trans (by simp)
  exact (card_le_card ht).trans ((card_insert_le _ _).trans
    (Nat.add_le_add (card_image_le.trans hS) le_rfl))

theorem pure_rank {U : Language.empty.Theory}
    (hi : ∃ N : U.ModelType.{0, 0, 0}, Infinite N) :
    HasRank U (∅ : Set (Language.empty.Formula (Fin 1))) 1 := by
  refine ⟨depth_one_full hi, density_le_nat_iff.mp ?_⟩
  refine iSup_le fun k => iSup_le fun φ => ?_
  have h : Growth U ∅ φ 1 := by
    refine ⟨(k : ℝ) + 1, by positivity, fun n hn N b => ?_⟩
    rw [Real.rpow_one]
    have hb := pure_bound φ b
    have hu : ((traces ∅ φ b).card : ℝ) ≤ (n : ℝ) * k + 1 := by exact_mod_cast hb
    linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  simpa using h.bound zero_le_one

local instance : Language.empty.Structure ℕ := default

/-- For the complete theory of a pure infinite set the density function is m ↦ m. -/
theorem pure_density (m : ℕ) (hm : 1 ≤ m) :
    density (Language.empty.completeTheory ℕ)
      (∅ : Set (Language.empty.Formula (Fin m))) = (m : ℝ≥0∞) := by
  let U := Language.empty.completeTheory ℕ
  have hi : ∃ N : U.ModelType.{0, 0, 0}, Infinite N :=
    ⟨Theory.ModelType.of U ℕ, inferInstanceAs (Infinite ℕ)⟩
  simpa only [Nat.mul_one] using
    VC.home _ U (completeTheory.isComplete _ _) hi 1 (pure_rank hi) m hm

theorem empty_tuple (T : L.Theory) (p : Set (L.Formula (Fin 0))) : density T p = 0 :=
  density_empty_tuple T p

theorem inconsistent (p : Set (L.Formula (Fin m))) (hp : ⊥ ∈ p) : density T p = 0 := by
  apply density_zero
  intro h
  obtain ⟨N, x, hx⟩ := h.realized
  exact hx ⊥ hp

end
end VC.Examples
