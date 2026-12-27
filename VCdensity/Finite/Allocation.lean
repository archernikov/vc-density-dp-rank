module

public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Rank
public import VCdensity.Finite.Averages

/-! # Allocating columns to evaluation points -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Invertible finite restrictions, independent summands, and matching -/

section
variable {α β ι κ : Type} {n : ℕ}

namespace Minor

theorem card [Fintype ι] [Fintype α] {f : ι → α → ℝ} (h : LinearIndependent ℝ f) :
    Fintype.card ι ≤ Fintype.card α := by
  simpa using h.fintype_card_le_finrank

theorem precomp [Fintype ι] {f : ι → α → ℝ} {x : β → α}
    (h : LinearIndependent ℝ fun i => f i ∘ x) : LinearIndependent ℝ f := by
  refine Fintype.linearIndependent_iff.mpr fun c hc =>
    Fintype.linearIndependent_iff.mp h c ?_
  funext a
  simpa [sum_apply] using congrFun hc (x a)

theorem pull [Fintype ι] {f : ι → α → ℝ} {x : β → α}
    (h : LinearIndependent ℝ f) (hx : Function.Surjective x) :
    LinearIndependent ℝ fun i => f i ∘ x := by
  refine Fintype.linearIndependent_iff.mpr fun c hc =>
    Fintype.linearIndependent_iff.mp h c ?_
  funext a
  obtain ⟨b, rfl⟩ := hx a
  simpa [sum_apply] using congrFun hc b

theorem square [Fintype ι] {f : ι → α → ℝ} (h : LinearIndependent ℝ f) :
    ∃ x : ι → α, Function.Injective x ∧ LinearIndependent ℝ fun i => f i ∘ x := by
  let v (a : α) (i : ι) := f i a
  obtain ⟨κ, e, he, hspan, hi⟩ := exists_linearIndependent' ℝ v
  let : Fintype κ := @Fintype.ofFinite κ hi.finite_of_isNoetherian
  have hj : LinearIndependent ℝ fun i => f i ∘ e := by
    refine Fintype.linearIndependent_iff.mpr fun c hc =>
      Fintype.linearIndependent_iff.mp h c ?_
    funext a
    have hm : v a ∈ Submodule.span ℝ (Set.range (v ∘ e)) := by
      rw [hspan]
      exact Submodule.subset_span ⟨a, rfl⟩
    have hz : ∀ w ∈ Submodule.span ℝ (Set.range (v ∘ e)), ∑ i, c i * w i = 0 := by
      intro w hw
      induction hw using Submodule.span_induction with
      | mem w hw =>
        obtain ⟨b, rfl⟩ := hw
        simpa [sum_apply, v] using congrFun hc b
      | zero => simp
      | add x y _ _ hx hy => simp [mul_add, sum_add_distrib, hx, hy]
      | smul t x _ hx => simp [mul_left_comm _ t, ← mul_sum, hx]
    simpa [sum_apply, v] using hz (v a) hm
  let p := Fintype.equivOfCardEq (Nat.le_antisymm (card hj) (card hi))
  exact ⟨e ∘ p, he.comp p.injective, pull (f := fun i => f i ∘ e) (x := ⇑p) hj p.surjective⟩

variable [Fintype ι] {f : ι → ι → ℝ}

theorem det (h : LinearIndependent ℝ f) : (Matrix.of f).det ≠ 0 :=
  (Matrix.isUnit_iff_isUnit_det _ |>.mp (Matrix.linearIndependent_row_iff_isUnit.mp h)).ne_zero

theorem summands [Fintype β] (h : LinearIndependent ℝ f) (g : ι → β → ι → ℝ)
    (hg : ∀ i, f i = ∑ j, g i j) :
    ∃ y : ι → β, LinearIndependent ℝ (fun i => g i (y i)) := by
  have hd := det h
  let D := (Matrix.detRowAlternating (n := ι) (R := ℝ)).toMultilinearMap
  change D f ≠ 0 at hd
  rw [funext hg, D.map_sum g] at hd
  obtain ⟨y, _, hy⟩ := exists_ne_zero_of_sum_ne_zero hd
  exact ⟨y, Matrix.linearIndependent_rows_of_det_ne_zero (A := Matrix.of (fun i => g i (y i))) hy⟩

theorem matching (h : LinearIndependent ℝ f) :
    ∃ e : Equiv.Perm ι, ∀ i, f i (e i) ≠ 0 := by
  have hd := det h
  rw [← Matrix.det_transpose, Matrix.det_apply'] at hd
  obtain ⟨e, _, he⟩ := exists_ne_zero_of_sum_ne_zero hd
  exact ⟨e, fun i => (prod_ne_zero_iff.mp (right_ne_zero_of_mul he)) i (mem_univ i)⟩

end Minor

end

/-! ## Allocating an invertible matrix to a partition of its evaluation points -/

section
variable {α β γ ι κ : Type}

namespace Minor
variable [Fintype ι] {f : ι → ι → ℝ}

theorem allocate [Fintype γ] (h : LinearIndependent ℝ f) (c : ι → γ) :
    ∃ e : Equiv.Perm ι, ∀ (a : γ) (κ : Type) [Fintype κ] (u : κ ↪ ι),
      (∀ j, c (e (u j)) = a) →
        LinearIndependent ℝ fun j (v : {v // c v = a}) => f (u j) v.val := by
  let g (i : ι) (a : γ) (j : ι) : ℝ := if c j = a then f i j else 0
  have eq (i) : f i = ∑ a, g i a := by funext j; simp [g]
  obtain ⟨y, hy⟩ := summands h g eq
  obtain ⟨e, he⟩ := matching hy
  have hc (i) : c (e i) = y i := by
    by_contra h'
    exact he i (ite_eq_right h')
  refine ⟨e, fun a κ _ u hu => ?_⟩
  refine Fintype.linearIndependent_iff.mpr fun b hb =>
    Fintype.linearIndependent_iff.mp (hy.comp u u.injective) b ?_
  funext i
  have ha (j : κ) : y (u j) = a := (hc _).symm.trans (hu j)
  by_cases hh : c i = a
  · simpa [Function.comp_def, sum_apply, g, ha, hh] using congrFun hb ⟨i, hh⟩
  simp [g, ha, hh]

theorem on_set [Fintype κ] {α : Type} {v : α → β} {q : β → Prop} {g : κ → β → ℝ}
    (hv : ∀ x, q (v x)) (h : LinearIndependent ℝ (fun i => g i ∘ v)) :
    LinearIndependent ℝ fun i (x : {x // q x}) => g i x.val :=
  precomp (x := fun a => (⟨v a, hv a⟩ : {x // q x})) h

end Minor

noncomputable def countValues [Fintype α] (f : α → β) := (univ.image f).card

theorem countValues_eq [Fintype α] [DecidableEq β] (f : α → β) :
    countValues f = (univ.image f).card := by
  unfold countValues
  exact congrArg Finset.card (Finset.ext fun _ => by simp)

theorem countValues_le [Fintype α] (f : α → β) :
    countValues f ≤ Fintype.card α := card_image_le.trans (by simp)

theorem countValues_mono [Fintype α] [Fintype γ] {f : α → β} {g : γ → ι}
    (e : α → γ) (h : ∀ a b, g (e a) = g (e b) → f a = f b) :
    countValues f ≤ countValues g := by
  let F := univ.image f
  choose x hx using fun y : ↥F => (mem_image.mp y.property).imp
    (fun a ha => ha.2)
  change F.card ≤ _
  rw [← Fintype.card_coe, countValues, ← Fintype.card_coe]
  apply Fintype.card_le_of_injective (fun y : ↥F =>
    (⟨g (e (x y)), mem_image_of_mem _ (mem_univ _)⟩ : ↥(univ.image g))) _
  intro y z he
  exact Subtype.ext ((hx y).symm.trans ((h _ _ (congrArg Subtype.val he)).trans (hx z)))

end

/-! ## A rank-loss bound for simultaneous differences -/

section
variable {α β γ ι : Type} {n : ℕ}

abbrev Rest (i : ι) := {j : ι // j ≠ i}

def omitAt (i : ι) (v : ι → β) (j : Rest i) := v j.val

noncomputable def loss (ι : Type) [Fintype ι] (n : ℕ) :=
  Fintype.card ι * (n * Fintype.card (ι → Bool))

namespace Minor
variable [Fintype ι] [Fintype α] {A : α → ι → β} {Z : α → γ} {F : β → α → ℝ} {C : γ → α → ℝ}

set_option maxHeartbeats 650000 in
theorem count_bad {s : Finset β} {g : β → β} (hg : ∀ b, g b ∈ s)
    (t : α → ι → Bool) (D : ι → ℕ)
    (hD : ∀ i, countValues (fun x => (omitAt i (A x), Z x)) ≤ D i)
    (hi : ∀ i x y, t x i = false → t x = t y → g (A x i) = g (A y i) →
      (omitAt i (A x), Z x) = (omitAt i (A y), Z y) → x = y) :
    (univ.filter fun x => ∃ i, t x i = false).card ≤
      ∑ i, D i * (s.card * Fintype.card (ι → Bool)) := by
  let U (i : ι) := univ.filter (fun x => t x i = false)
  have h : (univ.filter fun x => ∃ i, t x i = false) ⊆ univ.biUnion U := by
    intro x hx
    obtain ⟨i, he⟩ := (mem_filter.mp hx).2
    exact mem_biUnion.mpr ⟨i, mem_univ _, mem_filter.mpr ⟨mem_univ _, he⟩⟩
  apply (card_le_card h).trans
  apply card_biUnion_le.trans
  refine sum_le_sum fun i _ => ?_
  let q x := (omitAt i (A x), Z x)
  let f x := (q x, g (A x i), t x)
  have hf : Set.InjOn f (U i) := by
    intro x hx y _ he
    exact hi i x y (mem_filter.mp hx).2 (congrArg (fun v => v.2.2) he)
      (congrArg (fun v => v.2.1) he) (congrArg Prod.fst he)
  have hs : (U i).image f ⊆ univ.image q ×ˢ (s ×ˢ univ) := by
    intro z hz
    obtain ⟨x, _, rfl⟩ := mem_image.mp hz
    exact mem_product.mpr ⟨mem_image_of_mem _ (mem_univ _), mem_product.mpr ⟨hg _, mem_univ _⟩⟩
  rw [← card_image_of_injOn hf]
  apply (card_le_card hs).trans
  rw [card_product, card_product, card_univ]
  rw [← countValues_eq]
  exact Nat.mul_le_mul_right _ (hD i)

noncomputable def term (F : β → α → ℝ) (g : β → β) (b : β) (a : α) (u : Bool) :=
  if u then F b a - F (g b) a else F (g b) a

omit [Fintype α] in
theorem term_sum (g : β → β) (x a : α) :
    C (Z x) a * ∏ i, F (A x i) a =
    ∑ t : ι → Bool, C (Z x) a * ∏ i, term F g (A x i) a (t i) := by
  rw [← mul_sum, ← Fintype.prod_sum (fun i u => term F g (A x i) a u)]
  simp [term]

theorem differ {s : Finset β} {g : β → β} (hg : ∀ b, g b ∈ s)
    (h : LinearIndependent ℝ (fun x a => C (Z x) a * ∏ i, F (A x i) a))
    (G : ℕ) (hp : ∀ i, G * countValues (fun x => (omitAt i (A x), Z x)) ≤ Fintype.card α) :
    ∃ e : Equiv.Perm α,
      G * (univ.filter fun x => ∃ i, F (A x i) (e x) = F (g (A x i)) (e x)).card ≤
      loss ι s.card * Fintype.card α := by
  let f (x : α) (t : ι → Bool) (a : α) := C (Z x) a * ∏ i, term F g (A x i) a (t i)
  obtain ⟨t, ht⟩ := summands h f (fun x => by
    funext a
    simpa only [f, Finset.sum_apply] using term_sum (A := A) (C := C) (F := F) (Z := Z) g x a)
  obtain ⟨e, he⟩ := matching ht
  let D (i : ι) := countValues fun x => (omitAt i (A x), Z x)
  have hb := count_bad (A := A) (Z := Z) hg t D (fun _ => le_rfl) (by
    intro i x y hix heq hgi hz
    apply ht.injective
    funext a
    change f x (t x) a = f y (t y) a
    unfold f
    rw [← heq, show Z x = Z y from congrArg Prod.snd hz]
    congr 1
    apply prod_congr rfl
    intro j _
    by_cases hji : j = i
    · subst j
      simp [term, hix, hgi]
    rw [show A x j = A y j from congrFun (congrArg Prod.fst hz) ⟨j, hji⟩])
  refine ⟨e, ?_⟩
  have hs : (univ.filter fun x => ∃ i, F (A x i) (e x) = F (g (A x i)) (e x)) ⊆
      univ.filter fun x => ∃ i, t x i = false := by
    intro x hx
    obtain ⟨i, hi⟩ := (mem_filter.mp hx).2
    refine mem_filter.mpr ⟨mem_univ _, i, ?_⟩
    cases hti : t x i
    · rfl
    exfalso
    apply he x
    exact mul_eq_zero_of_right _ (prod_eq_zero (mem_univ i) (by simp [term, hti, hi]))
  refine (Nat.mul_le_mul_left G ((card_le_card hs).trans hb)).trans ?_
  rw [mul_sum]
  let K := s.card * Fintype.card (ι → Bool)
  calc
    _ ≤ ∑ _ : ι, Fintype.card α * K := sum_le_sum fun i _ => by
      rw [← mul_assoc]; exact Nat.mul_le_mul_right K (hp i)
    _ = _ := by simp [loss, K]; ring

end Minor

end

end
end VC
