module

public import VCdensity.Mutual

/-!
# The formulation with burden on a dependent type

An inp-pattern has consistent paths and a finite inconsistency bound
in each row. The bound is required for all tuples, including those
outside the partial type. The bridge to dp-rank is local to the type.
-/

open FirstOrder FirstOrder.Language Filter
open scoped ENNReal Classical

namespace VC
@[expose] public section

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M]
    {m k d r : ℕ} {p : Set (L.Formula (Fin m))} {φ : L.Formula (Fin m ⊕ Fin k)}

/-- On p no formula shatters arbitrarily large finite sets of parameters. -/
def NIPOn (T : L.Theory) (p : Set (L.Formula (Fin m))) : Prop :=
  ∀ (k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k)), ∃ d : ℕ,
    ∀ (N : T.ModelType.{0, 0, 0}) (b : Fin d → Fin k → N), ¬Full p φ b

/-- An inp-pattern of finite depth, with infinitely many columns.
Row i is required to be (d i + 1)-inconsistent. -/
def Inp (T : L.Theory) (p : Set (L.Formula (Fin m))) (r : ℕ) : Prop :=
  ∃ (N : T.ModelType.{0, 0, 0}) (a : Fin r → ℕ) (ψ : ∀ i, L.Formula (Fin m ⊕ Fin (a i)))
    (b : ∀ i, ℕ → Fin (a i) → N) (d : Fin r → ℕ),
    (∀ i (u : Fin (d i + 1) → ℕ), StrictMono u → ∀ x, ¬∀ j, Holds (ψ i) x (b i (u j))) ∧
    ∀ f : Fin r → ℕ, ∃ x, Realizes p x ∧ ∀ i, Holds (ψ i) x (b i (f i))

/-- Numerical burden, with all unbounded finite depths giving infinity. -/
noncomputable def burden (T : L.Theory) (p : Set (L.Formula (Fin m))) : ℝ≥0∞ :=
  ⨆ r : ℕ, ⨆ _ : Inp T p r, (r : ℝ≥0∞)

/-- Thin the rows simultaneously and choose the first entry in every row.
If a row were still indiscernible, the tuple would satisfy too many entries. -/
theorem Inp.depth (h : Inp T p r) : Depth T p r := by
  obtain ⟨N, a, ψ, b, d, hi, hb⟩ := h
  obtain ⟨w, hw⟩ := Thin.exists_good (Fin r ×ₗ ℕ)
  let D := fun _ : (Fin r ×ₗ ℕ) → ℕ => N
  choose x hx hy using fun e : (Fin r ×ₗ ℕ) → ℕ => hb (fun i => e (toLex (i, 0)))
  let X := Limit.tuple w D x
  let B (i : Fin r) (j : ℕ) := Limit.tuple w D (fun e => b i (e (toLex (i, j))))
  apply Mutual.depth (N := Limit.model w D) (x := X) (b := B) (mutual_limit N b hw)
  · intro θ hθ
    exact (Limit.realize w D θ x).mpr (Eventually.of_forall fun e => hx e θ hθ)
  intro i
  apply interrupt_iff.mpr
  intro h'
  have hn (n : ℕ) : StrictMono (fun _ : Fin 1 => n) :=
    fun j l h => (h.ne (Subsingleton.elim j l)).elim
  have h0 : Holds (ψ i) X (B i 0) :=
    (Limit.holds w D (ψ i) x _).mpr (Eventually.of_forall fun e => hy e i)
  let u (j : Fin (d i + 1)) := toLex (i, j.val)
  have hu : StrictMono u := fun _ _ e => Prod.Lex.lt_iff.mpr (.inr ⟨rfl, e⟩)
  have hall (j : Fin (d i + 1)) : ∀ᶠ e in w, Holds (ψ i) (x e) (b i (e (u j))) := by
    apply (Limit.holds w D (ψ i) x (fun e => b i (e (u j)))).mp
    have he := (h' _ _ (hn 0) (hn j.val)).with_params X (fun t => ⟨t, rfl⟩)
    exact (he.reindex id (fun t => (0, t)) (ψ i)).mp h0
  obtain ⟨e, he, hall'⟩ := ((hw.strict hu).and (eventually_all.mpr hall)).exists
  exact hi i (e ∘ u) he (x e) hall'

/-- A finite fragment of p already excludes the specified shattering. -/
theorem finite_full_fragment (h : ∀ (N : T.ModelType.{0, 0, 0}) (b : Fin d → Fin k → N),
    ¬Full p φ b) :
    ∃ S : Finset ↥p, ∀ (N : T.ModelType.{0, 0, 0}) (b : Fin d → Fin k → N),
      ¬Full {fragment S} φ b := by
  by_contra! he
  choose N b hb using he
  choose x hx hp using fun S f => hb S f
  let u := Ultrafilter.of (atTop : Filter (Finset ↥p))
  apply h (Limit.model u N) (fun j => Limit.tuple u N (fun S => b S j))
  intro f
  refine ⟨Limit.tuple u N (fun S => x S f), ?_, ?_⟩
  · intro θ hθ
    apply (Limit.realize u N θ _).mpr
    have hev : ∀ᶠ S : Finset ↥p in u, (⟨θ, hθ⟩ : ↥p) ∈ S :=
      (eventually_ge_atTop ({⟨θ, hθ⟩} : Finset ↥p) |>.mono
        (fun _ hs => hs (Finset.mem_singleton_self _))).filter_mono (Ultrafilter.of_le _)
    filter_upwards [hev] with S hS
    exact Formula.realize_iInf.mp (hx S f _ (Set.mem_singleton _)) ⟨⟨θ, hθ⟩, hS⟩
  intro j
  rw [Limit.holds]
  exact (eventually_congr (Eventually.of_forall fun S => hp S f j)).trans eventually_const

namespace Inp

/-- One homogeneous subsequence for a test on a finite ordered set. -/
theorem homogeneous {I : Type} [LinearOrder I] [Finite I] (C : (I → ℕ) → Prop) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∃ c : Prop, ∀ u : I → ℕ, StrictMono u → (C (g ∘ u) ↔ c) := by
  let := Fintype.ofFinite I
  let e := Fintype.orderIsoFinOfCardEq I rfl
  obtain ⟨g, c, hg, hc⟩ := infiniteRamsey_increasing _ (fun s => C (s ∘ e.symm))
  refine ⟨g, hg, c, fun u hu => ?_⟩
  simpa only [Function.comp_assoc, show (⇑e ∘ ⇑e.symm) = id from funext e.apply_symm_apply,
    Function.comp_id] using Iff.of_eq (hc _ (hu.comp e.strictMono))

/-- If all lists of d pairs support the sign pattern + −, take triples and
put the middle member on the chosen side of each pair. This shatters the
d middle members. Therefore we can thin to d-inconsistency. -/
theorem thin (h : ∀ c : Fin d → Fin k → M, ¬Full p φ c) (b : ℕ → Fin k → M) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ q : Fin d → ℕ, StrictMono q →
      ∀ x, Realizes p x → ¬∀ i, Holds φ x (b (g (q i * 2))) ∧
        ¬Holds φ x (b (g (q i * 2 + 1))) := by
  let C (s : (Fin d ×ₗ Fin 2) → ℕ) :=
    ∃ x, Realizes p x ∧ ∀ i, Holds φ x (b (s (toLex (i, 0)))) ∧
      ¬Holds φ x (b (s (toLex (i, 1))))
  obtain ⟨g, hg, c, hc⟩ := homogeneous C
  refine ⟨g, hg, fun q hq x hx hh => ?_⟩
  have ht : c := by
    have hs := blockRead_mono (w := 2) (f := fun _ => (Fin.val : Fin 2 → ℕ)) hq
      (fun _ _ _ e => e) (fun _ j => j.isLt)
    exact (hc _ hs).mp ⟨x, hx, hh⟩
  apply h (fun i => b (g (i.val * 3 + 1)))
  intro v
  let u (i : Fin d) (j : Fin 2) := (if v i then 1 else 0) + j.val
  have hs := blockRead_mono (w := 3) (f := u) (a := Fin.val) (fun _ _ e => e)
    (fun _ _ _ e => Nat.add_lt_add_left e _) (by intro i j; unfold u; split <;> omega)
  obtain ⟨y, hy, he⟩ := (hc _ hs).mpr ht
  refine ⟨y, hy, fun i => ?_⟩
  by_cases hv : v i
  · exact iff_of_true (by simpa [blockRead, jumpIndex, u, hv] using (he i).1) hv
  · exact iff_of_false (by simpa [blockRead, jumpIndex, u, hv] using (he i).2) hv

end Inp

/-- The finite fragment is part of the formula, so its row really is
inconsistent on the entire structure. -/
noncomputable def Inp.test (S : Finset ↥p) (φ : L.Formula (Fin m ⊕ Fin k)) :
    L.Formula (Fin m ⊕ Fin (k+k)) :=
  (fragment S).relabel Sum.inl ⊓ ((φ.relabel (Sum.map id (Fin.castAdd k))) ⊓
    (φ.relabel (Sum.map id (Fin.natAdd k))).not)

theorem Inp.holds_test (S : Finset ↥p) (x : Fin m → M) (u v : Fin k → M) :
    Holds (Inp.test S φ) x (Fin.append u v) ↔
      Realizes {fragment S} x ∧ Holds φ x u ∧ ¬Holds φ x v := by
  have hl : Sum.elim x (Fin.append u v) ∘ Sum.map id (Fin.castAdd k) = Sum.elim x u := by
    funext z
    cases z <;> simp [Fin.append_left]
  have hr : Sum.elim x (Fin.append u v) ∘ Sum.map id (Fin.natAdd k) = Sum.elim x v := by
    funext z
    cases z with
    | inl => rfl
    | inr j => exact Fin.append_right u v j
  simp only [Holds, Inp.test, Formula.realize_not, Formula.realize_inf, Formula.realize_relabel,
    hl, hr, Sum.elim_comp_inl, Realizes, Set.mem_singleton_iff, forall_eq]

theorem Depth.inp (h : Depth T p r) (hn : NIPOn T p) : Inp T p r := by
  obtain ⟨N, a, ψ, b, hb⟩ := depth_iff_ict.mp h
  choose d hd using fun i => hn (a i) (ψ i)
  have hd' (i) (P : T.ModelType.{0, 0, 0}) (c : Fin (d i + 1) → Fin (a i) → P) :
      ¬Full p (ψ i) c := fun hc => hd i P _ (hc.restrict (Fin.castLEEmb (Nat.le_succ _)))
  choose S hS using fun i => finite_full_fragment (hd' i)
  choose g hg he using fun i => Inp.thin (hS i N) (b i)
  let z (i : Fin r) (j : ℕ) := Fin.append (b i (g i (j * 2))) (b i (g i (j * 2 + 1)))
  refine ⟨N, fun i => a i + a i, fun i => Inp.test (S i) (ψ i), z, d, fun i q hq x hx => ?_, ?_⟩
  · have hh (j) := (Inp.holds_test _ _ _ _).mp (hx j)
    exact he i q hq x (hh 0).1 (fun j => (hh j).2)
  intro f
  obtain ⟨x, hx, he⟩ := hb (fun i => g i (f i * 2))
  refine ⟨x, hx, fun i => (Inp.holds_test _ _ _ _).mpr ?_⟩
  exact ⟨by simpa [Realizes] using hx.fragment (S i), (he i _).mpr rfl, fun h' =>
    (hg i (Nat.lt_succ_self _)).ne ((he i _).mp h')⟩

theorem NIPOn.depth_iff_inp (h : NIPOn T p) : Depth T p r ↔ Inp T p r :=
  ⟨fun hd => hd.inp h, Inp.depth⟩

theorem burden_le_density (T : L.Theory) (p : Set (L.Formula (Fin m))) :
    burden T p ≤ density T p :=
  iSup_le fun _ => iSup_le fun h => h.depth.le_density

/-- With numerical burden, the formula for the density also covers
dependent partial types of unbounded finite rank. -/
theorem NIPOn.density_eq_burden (h : NIPOn T p) : density T p = burden T p := by
  rw [density_eq_depth_sup]
  refine iSup_congr fun r => ?_
  rw [h.depth_iff_inp]

theorem density_eq_burden_of_rank (h : HasRank T p r) : density T p = burden T p :=
  NIPOn.density_eq_burden (fun _ => no_full h.2)

end
end VC
