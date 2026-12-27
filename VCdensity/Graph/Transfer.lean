module

public import VCdensity.Graph.Paths

/-! # Returning colored deletion fibers to the finite samples -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Passing powers of a definable relation to a sequence ultraproduct -/

section
variable {α : Type} {m n d k r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {p : Set (L.Formula (Fin m))}

open Limit
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {Z : ∀ n, X n → Fin m → N n}
    {C : ∀ n, α → N n} {φ : Relator L m α}

theorem limit_edge (φ : Relator L m α) (C : ∀ n, α → N n)
    (x y : ∀ n, Fin m → N n) :
    Edge φ (tuple F N C) (tuple F N x) (tuple F N y) ↔
      ∀ᶠ n in F.toFilter, Edge φ (C n) (x n) (y n) := by
  unfold Edge
  rw [← tuple_elim, Limit.test]

theorem limit_route (φ : Relator L m α) (C : ∀ n, α → N n)
    (x y : ∀ n, Fin m → N n) (k : ℕ) :
    Route (Edge φ (tuple F N C)) k (tuple F N x) (tuple F N y) ↔
      ∀ᶠ n in F.toFilter, Route (Edge φ (C n)) k (x n) (y n) := by
  simp only [← Relator.power_edge, limit_edge]

theorem limit_graph (h : ∀ᶠ n in F.toFilter, Graph (Edge φ (C n))) :
    Graph (Edge φ (tuple F N C)) := by
  constructor
  · intro x
    obtain ⟨x, rfl⟩ := present x
    exact (limit_edge _ _ _ _).mpr (h.mono fun _ hn => hn.stay _)
  intro x y he
  obtain ⟨x, rfl⟩ := present x
  obtain ⟨y, rfl⟩ := present y
  exact (limit_edge _ _ _ _).mpr ((h.and ((limit_edge _ _ _ _).mp he)).mono
    fun _ hn => hn.1.rev hn.2)

noncomputable abbrev vertex (F : Ultrafilter ℕ) (N : ℕ → T.ModelType.{0, 0, 0})
    (Z : ∀ n, X n → Fin m → N n) (x : ∀ n, X n) :=
  tuple F N fun n => Z n (x n)

def OnType (F : Ultrafilter ℕ) (N : ℕ → T.ModelType.{0, 0, 0})
    (p : Set (L.Formula (Fin m))) (Z : ∀ n, X n → Fin m → N n) :=
  ∀ x, Realizes p (vertex F N Z x)

theorem OnType.balls (h : OnType F N p Z) (hr : ¬Depth T p r)
    (φ : Relator L m α) (C : ∀ n, α → N n) :
    TameBalls F (fun n => Edge φ (C n)) Z := by
  intro m'
  obtain ⟨k, g, ψ, hψ⟩ := test_left_fin (φ.power m')
  obtain ⟨d, hd⟩ := no_full hr ψ
  refine ⟨d, ?_⟩
  by_contra hh
  have hb : ∀ᶠ n in F.toFilter, ∃ b : Fin d → X n, ∀ f : Fin d → Prop,
      ∃ x, ∀ i, Route (Edge φ (C n)) m' (Z n x) (Z n (b i)) ↔ f i := by
    filter_upwards [Ultrafilter.eventually_not.mpr hh] with n hn
    by_contra he
    exact hn (Cutoff.charts fun b h => he ⟨b, h⟩)
  obtain ⟨b, hb⟩ := eventual_choice hb
  let y (i : Fin d) := vertex F N Z (fun n => b n i)
  apply hd (model F N) (fun i => Sum.elim (tuple F N C) (y i) ∘ g)
  intro f
  obtain ⟨x, hx⟩ := eventual_choice (hb.mono fun n hn => hn f)
  refine ⟨_, h x, fun i => ?_⟩
  rw [← hψ]
  change Edge (φ.power m') _ _ _ ↔ _
  rw [Relator.power_edge]
  exact (limit_route _ _ _ _ _).trans
    ((eventually_congr (hx.mono fun n hn => hn i)).trans eventually_const)

end

/-! ## Transferring universally quantified tests back to the factors -/

section
variable {β : Type} {n k : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {P : Port F N Ω}

open Home
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {C : ∀ n, β → N n}
    {φ : Relator L k β}

theorem u_all {J : ℕ → Type} [∀ n, Nonempty (J n)] {Q : ∀ n, J n → Prop}
    (h : ∀ x : ∀ n, J n, ∀ᶠ n in F.toFilter, Q n (x n)) :
    ∀ᶠ n in F.toFilter, ∀ a, Q n a := by
  by_contra he
  have hh := Ultrafilter.eventually_not.mpr he
  obtain ⟨x, hx⟩ := eventual_choice (hh.mono fun _ hn => not_forall.mp hn)
  exact (hx.and (h x)).exists.elim fun _ he => he.1 he.2

namespace Port
variable (P)

theorem edge (φ : Relator L k β) (C : ∀ n, β → N n) (x y : ∀ n, Fin k → N n) :
    Edge φ (P.read C) (P.read x) (P.read y) ↔
      ∀ᶠ n in F.toFilter, Edge φ (C n) (x n) (y n) := by
  unfold Edge
  rw [← read_elim, test]

theorem graph (h : Graph (Edge φ (P.read C))) :
    ∀ᶠ n in F.toFilter, Graph (Edge φ (C n)) := by
  have h₁ : ∀ᶠ n in F.toFilter, ∀ x, Edge φ (C n) x x :=
    u_all fun x => (P.edge _ _ _ _).mp (h.stay _)
  have h₂ : ∀ᶠ n in F.toFilter, ∀ x y, Edge φ (C n) x y → Edge φ (C n) y x := by
    apply u_all
    intro x
    apply u_all
    intro y
    filter_upwards [Limit.agree (P.edge φ C x y), Limit.agree (P.edge φ C y x)] with n hn hn'
    exact fun h' => hn'.mp (h.rev (hn.mpr h'))
  exact (h₁.and h₂).mono fun _ he => ⟨he.1, fun _ _ => he.2 _ _⟩

end Port

end

/-! ## Choosing common centers on deletion fibers -/

section
variable {α β γ ι : Type} {n k : ℕ}

theorem common_colors {D : β → β → Prop} (hd : Graph D) (f : α → γ) (Z : α → β)
    (h : ∀ a, ∀ X : Fin n → α, (∀ j, f (X j) = a) → ∃ i j, i < j ∧ D (Z (X i)) (Z (X j))) :
    ∃ c : α → Fin (n+1), ∀ x y, f x = f y → c x = c y → Route D 2 (Z x) (Z y) := by
  let Y := fun a => {x // f x = a}
  have hc (a : γ) : ∃ c : Y a → Fin (n+1), ∀ x y, c x = c y → Route D 2 (Z x.val) (Z y.val) := by
    obtain ⟨s, hs, _, he⟩ := centers (R := fun x y : Y a => D (Z x.val) (Z y.val))
      (fun X => h a (Subtype.val ∘ X) (fun j => (X j).property)) Set.univ
    choose z hz hz' using fun x => he x trivial
    let e : ↥s ↪ Fin (n+1) := s.equivFin.toEmbedding.trans (Fin.castLEEmb (by omega))
    refine ⟨fun x => e ⟨z x, hz x⟩, fun x y h => ?_⟩
    have eq : z x = z y := congrArg Subtype.val (e.injective h)
    exact (Route.one (hd.rev (hz' x))).extend (by rw [eq]; exact hz' y)
  choose c hc using hc
  refine ⟨fun x => c (f x) ⟨x, rfl⟩, fun x y h he => ?_⟩
  have hh (x : α) (a : γ) (ha : f x = a) :
      c (f x) ⟨x, rfl⟩ = c a ⟨x, ha⟩ := by subst a; rfl
  exact hc _ ⟨x, h⟩ ⟨y, rfl⟩ ((hh x _ h).symm.trans he)

theorem large_color [Fintype α] [Fintype β] [Nonempty β] (U : Finset α) (c : α → β) :
    ∃ b, mass U / Fintype.card β ≤ mass (bucket U c b) := by
  obtain ⟨b, _, hb⟩ := exists_max_image (univ : Finset β) (fun b => mass (bucket U c b)) univ_nonempty
  refine ⟨b, (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)).mpr ?_⟩
  rw [mul_comm, ← card_univ, ← nsmul_eq_mul, ← sum_const]
  refine le_trans (le_of_eq ?_) (sum_le_sum hb)
  simp only [mass_eq, ← sum_div, ← Nat.cast_sum]
  rw [card_eq_sum_card_fiberwise (f := c) (s := U) (t := univ) (fun _ _ => mem_univ _)]
  rfl

theorem color_all [Fintype α] [Fintype ι] {σ : ι → Type} {D : β → β → Prop}
    (hd : Graph D) (f : (i : ι) → α → σ i) (Z : α → β)
    (h : ∀ i a, ∀ X : Fin n → α, (∀ j, f i (X j) = a) → ∃ j k, j < k ∧ D (Z (X j)) (Z (X k)))
    (U : Finset α) :
    ∃ W ⊆ U, mass U / Fintype.card (ι → Fin (n+1)) ≤ mass W ∧ Colored f (Route D 2) Z W := by
  choose c hc using fun i => common_colors hd (f i) Z (h i)
  let C := fun x i => c i x
  obtain ⟨b, hb⟩ := large_color U C
  refine ⟨_, bucket_sub _ _ _, hb, fun x hx y hy i hi => hc i x y hi ?_⟩
  exact congrFun ((mem_bucket.mp hx).2.trans (mem_bucket.mp hy).2.symm) i

end

/-! ## Uniform bounds on deletion fibers in the finite samples -/

section
variable {α β ι : Type} {n d k : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {P : Port F N Ω}

open Home
variable {X : ℕ → Type} [∀ n, Nonempty (X n)] {Z : ∀ n, X n → Fin k → N n} {C : ∀ n, β → N n}
    {φ : Relator L k β} {u : ι × α ≃ Fin k} {σ : ℕ → ι → Type} {f : ∀ n, (i : ι) → X n → σ n i}

def Retains (f : ∀ n, (i : ι) → X n → σ n i) (Z : ∀ n, X n → Fin k → N n)
    (u : ι × α ≃ Fin k) :=
  ∀ n i x y, f n i x = f n i y → Share (Z n x ∘ u) (Z n y ∘ u) i

theorem Near.bounded {M : Home L Ω} [Countable α] (B : Tests L M.dom α) :
    ∃ n : ℕ, ∀ Z : Fin n → α → Ω, ∃ j k, j < k ∧ Near L M.dom B (Z j) (Z k) := by
  let R := fun S : Set Ω => ∀ B : Tests L S α,
    ∃ n : ℕ, ∀ Z : Fin n → α → Ω, ∃ j k, j < k ∧ Near L S B (Z j) (Z k)
  have h : R (M.dom ∪ ((⊥ : Pack Ω) : Set Ω)) := Near.bound M ⊥
  rw [Pack.coe_bot, Set.union_empty] at h
  exact h B

theorem Retains.bound [Finite ι] [Finite α]
    (h : Retains f Z u) (B : Tests L P.M.dom (ι × α)) (he : Arc u B = Edge φ (P.read C)) :
    ∃ d : ℕ, ∀ᶠ n in F.toFilter, ∀ i a, ∀ A : Fin d → X n, (∀ j, f n i (A j) = a) →
      ∃ j k, j < k ∧ Edge φ (C n) (Z n (A j)) (Z n (A k)) := by
  obtain ⟨d, hd⟩ := Near.bounded B
  refine ⟨d, eventually_all.mpr fun i => ?_⟩
  suffices ∀ᶠ n in F.toFilter, ∀ A : Fin d → X n, ∀ a, (∀ j, f n i (A j) = a) →
      ∃ j k, j < k ∧ Edge φ (C n) (Z n (A j)) (Z n (A k)) from
    this.mono fun _ hn a A => hn A a
  apply u_all
  intro A
  let z := fun (j : Fin d) n => Z n (A n j)
  obtain ⟨j, k, hjk, h₀⟩ := hd (fun j => P.read (z j) ∘ u)
  by_contra hh
  have hn := Ultrafilter.eventually_not.mpr hh
  have hs : ∀ᶠ n in F.toFilter, Share (z j n ∘ u) (z k n ∘ u) i := by
    filter_upwards [hn] with n h'
    obtain ⟨a, ha⟩ := not_forall.mp h'
    have ha' := (not_imp.mp ha).1
    exact h n i _ _ ((ha' j).trans (ha' k).symm)
  have hk : Share (P.read (z j) ∘ u) (P.read (z k) ∘ u) i := by
    intro t ht b
    exact congrArg P.e (Quotient.sound (s := F.toFilter.productSetoid
      (fun n => (N n).Carrier)) (hs.mono fun _ h' => h' t ht b))
  have hg : Arc u B (P.read (z j)) (P.read (z k)) := ⟨⟨i, hk⟩, .inl h₀⟩
  rw [he] at hg
  obtain ⟨n, hn, hg'⟩ := (hn.and ((P.edge _ _ _ _).mp hg)).exists
  exact hn (fun _ _ => ⟨j, k, hjk, hg'⟩)

end

end
end VC
