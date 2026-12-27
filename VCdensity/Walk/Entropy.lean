module

public import Mathlib.Data.Set.Finite.List
public import VCdensity.Walk.Improvement

/-! # Finding the nested partition by minimization -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Logarithmic fiber sizes and the cost of a split -/

section
variable {α : Type}

open Real
namespace Tower
variable [Fintype α] {D U : Finset α} {A B : Tag α} {x y : α}

noncomputable def vol (A : Tag α) (x : α) := ((fib univ A x).card : ℝ)
noncomputable def total (A : Tag α) := ∑ x, log (vol A x)

theorem vol_pos (A : Tag α) (x : α) : 0 < vol A x :=
  Nat.cast_pos.mpr (card_pos.mpr ⟨x, self_mem_fib _ (mem_univ _)⟩)

theorem vol_one (A : Tag α) (x : α) : 1 ≤ vol A x :=
  Nat.one_le_cast.mpr (card_pos.mpr ⟨x, self_mem_fib _ (mem_univ _)⟩)

theorem vol_le (h : Finer A B) (x : α) : vol A x ≤ vol B x :=
  Nat.cast_le.mpr (card_le_card (h.sub _ _))

theorem total_nonneg (A : Tag α) : 0 ≤ total A :=
  sum_nonneg fun _ _ => log_nonneg (vol_one _ _)

theorem total_le (h : Finer A B) : total A ≤ total B :=
  sum_le_sum fun x _ => log_le_log (vol_pos _ _) (vol_le h x)

noncomputable def split (A : Tag α) (D : Finset α) : Tag α :=
  canon (fun x => (A x, x ∈ D))

@[simp] theorem split_eq :
    split A D x = split A D y ↔ A x = A y ∧ (x ∈ D ↔ y ∈ D) := by
  simp [split]

theorem split_fine (A : Tag α) (D : Finset α) : Finer (split A D) A :=
  fun _ _ h => (split_eq.mp h).1

theorem split_compl (A : Tag α) (D : Finset α) (x) :
    vol (split A Dᶜ) x = vol (split A D) x := by
  unfold vol
  rw [fib_congr (A := split A Dᶜ) (B := split A D) (by simp [not_iff_not])]

theorem split_fiber (hx : x ∈ D) :
    fib univ (split A D) x = fib D A x := by
  ext y
  simp [fib, hx, and_comm]

theorem split_sum (hu : ∀ x ∈ D, fib univ A x ⊆ U) :
    (∑ x ∈ D, vol A x / vol (split A D) x) ≤ U.card := by
  rw [← sum_by D A]
  have h (v) (hv : v ∈ vals D A) : (∑ x ∈ bucket D A v,
      vol A x / vol (split A D) x) ≤ (bucket U A v).card := by
    obtain ⟨x, hx, rfl⟩ := mem_vals.mp hv
    have he : bucket U A (A x) = fib univ A x := by
      apply Subset.antisymm (bucket_mono (subset_univ _) _ _)
      exact fun y hy => mem_bucket.mpr ⟨hu _ hx hy, (mem_bucket.mp hy).2⟩
    rw [he]
    have hp : (0:ℝ) < (fib D A x).card :=
      Nat.cast_pos.mpr (card_pos.mpr ⟨x, self_mem_fib _ hx⟩)
    refine le_of_eq ((sum_eq_card_mul (c := vol A x / (fib D A x).card) ?_).trans
      (mul_div_cancel₀ _ hp.ne'))
    intro y hy
    have hh := (mem_bucket.mp hy).2
    unfold vol
    rw [split_fiber (mem_bucket.mp hy).1]
    simp only [fib, hh]
  apply (sum_le_sum h).trans
  have hv : vals D A ⊆ vals U A := by
    intro v hv
    obtain ⟨x, hx, rfl⟩ := mem_vals.mp hv
    exact val_mem _ (hu _ hx (self_mem_fib _ (mem_univ x)))
  apply (sum_le_sum_of_subset_of_nonneg hv (by intros; positivity)).trans
  rw [← Nat.cast_sum, card_by]

end Tower

end

/-! ## Two elementary logarithmic bounds on a split -/

section
variable {α : Type}

open Real
namespace Tower
variable [Fintype α] {D U : Finset α} {A : Tag α} {x : α} {t : ℝ}

noncomputable def price (A : Tag α) (D : Finset α) (x : α) :=
  log (vol A x) - log (vol (split A D) x)

theorem price_eq (A : Tag α) (D : Finset α) (x : α) :
    price A D x = log (vol A x / vol (split A D) x) :=
  (log_div (vol_pos _ _).ne' (vol_pos _ _).ne').symm

theorem price_nn (A : Tag α) (D : Finset α) (x : α) : 0 ≤ price A D x :=
  sub_nonneg.mpr (log_le_log (vol_pos _ _) (vol_le (split_fine A D) _))

theorem total_sub (A : Tag α) (D : Finset α) :
    total A - total (split A D) = ∑ x, price A D x := by
  rw [total, total, ← sum_sub_distrib]
  rfl

theorem cost_small (ht : 0 < t) (hu : ∀ x ∈ D, fib univ A x ⊆ U) :
    (∑ x ∈ D, price A D x) ≤ D.card * log t + (U.card:ℝ) / t - D.card := by
  have h (x) (_ : x ∈ D) :
      price A D x ≤ log t + (vol A x / vol (split A D) x) / t - 1 := by
    rw [price_eq]
    have hv := div_pos (vol_pos A x) (vol_pos (split A D) x)
    have h := log_le_sub_one_of_pos (div_pos hv ht)
    rw [log_div hv.ne' ht.ne'] at h
    linarith
  apply (sum_le_sum h).trans
  rw [sum_sub_distrib, sum_add_distrib, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one,
    ← sum_div]
  gcongr
  exact split_sum hu

theorem split_upper (hd : D.Nonempty) (hu : ∀ x ∈ D, fib univ A x ⊆ U) :
    total A - total (split A D) ≤ D.card * (log ((U.card:ℝ) / D.card) + 1) := by
  have hD := Nat.cast_pos (α := ℝ) |>.mpr (card_pos.mpr hd)
  have hU : (0:ℝ) < U.card := by
    obtain ⟨x, hx⟩ := hd
    exact Nat.cast_pos.mpr (card_pos.mpr ⟨x, hu _ hx (self_mem_fib _ (mem_univ _))⟩)
  have hm := cost_small (div_pos hU hD) hu
  rw [div_div_cancel₀ hU.ne'] at hm
  have hn := cost_small (A := A) (D := Dᶜ) (U := univ) zero_lt_one
    (fun _ _ => subset_univ _)
  have hcomp (x : α) : price A Dᶜ x = price A D x := by rw [price, price, split_compl]
  simp only [hcomp, log_one, mul_zero, zero_add, div_one] at hn
  have he : (D.card:ℝ) + Dᶜ.card = (univ : Finset α).card := by
    exact_mod_cast card_add_card_compl D |>.trans card_univ.symm
  rw [total_sub, ← sum_add_sum_compl D]
  linarith

theorem split_lower (hUne : U.Nonempty) (hd : D.Nonempty) (hu : ∀ x ∈ D, U ⊆ fib univ A x) :
    D.card * log ((U.card:ℝ) / D.card) ≤ total A - total (split A D) := by
  rw [total_sub]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ D)
    (f := price A D) (fun _ _ _ => price_nn _ _ _))
  rw [← nsmul_eq_mul, ← sum_const]
  refine sum_le_sum fun x hx => ?_
  rw [price_eq]
  have hD : (0:ℝ) < D.card := Nat.cast_pos.mpr (card_pos.mpr hd)
  have hU : (0:ℝ) < U.card := by
    exact Nat.cast_pos.mpr (card_pos.mpr hUne)
  apply log_le_log (div_pos hU hD)
  have h₁ : (U.card:ℝ) ≤ vol A x := Nat.cast_le.mpr (card_le_card (hu x hx))
  have h₂ : vol (split A D) x ≤ D.card := by
    rw [vol, split_fiber hx]
    exact Nat.cast_le.mpr (card_le_card (bucket_sub _ _ _))
  exact (div_le_div_of_nonneg_right h₁ hD.le).trans
    (div_le_div_of_nonneg_left (vol_pos _ _).le (vol_pos _ _) h₂)

end Tower

end

/-! ## Minimization over a finite set of nested partitions -/

section
variable {α : Type} {d : ℕ}

open Real
namespace Tower
variable [Fintype α] {D : Finset α} {A B : Tag α} {x : α} {τ : ℝ} {P Q : List (Layer α)}
    {L : Layer α}

noncomputable def root (α : Type) : Tag α := fun _ => ∅

noncomputable def Layer.cost (τ : ℝ) (L : Layer α) :=
  total L.tag - total L.move + τ * total L.cell

noncomputable def cost (τ : ℝ) (P : List (Layer α)) := (P.map (Layer.cost τ)).sum

theorem cost_cons (τ : ℝ) (L : Layer α) (P : List (Layer α)) :
    cost τ (L :: P) = L.cost τ + cost τ P := by simp [cost]

theorem Layer.nn (hτ : 0 ≤ τ) (L : Layer α) : 0 ≤ L.cost τ :=
  add_nonneg (sub_nonneg.mpr (total_le (fun _ _ h => (join_eq.mp h).1)))
    (mul_nonneg hτ (total_nonneg _))

theorem cost_nn (hτ : 0 ≤ τ) (P : List (Layer α)) : 0 ≤ cost τ P := by
  induction P with
  | nil => simp [cost]
  | cons L _ ih => rw [cost_cons]; exact add_nonneg (L.nn hτ) ih

theorem cost_mem (hτ : 0 ≤ τ) (h : L ∈ P) : L.cost τ ≤ cost τ P := by
  induction P with
  | nil => simp at h
  | cons J P ih =>
    rw [cost_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact le_add_of_nonneg_right (cost_nn hτ _)
    exact le_add_of_nonneg_of_le (J.nn hτ) (ih h)

structure Best (τ : ℝ) (A : Tag α) (P : List (Layer α)) : Prop where
  nested : Nested P
  fine : Finer (base P) A
  least : ∀ Q, Q.map Layer.tag = P.map Layer.tag → Nested Q → Finer (base Q) A →
    cost τ P ≤ cost τ Q

theorem Best.tail (h : Best τ A (L :: P)) : Best τ L.cell P := by
  have hn := h.nested
  rw [Nested] at hn
  refine ⟨hn.2, hn.1, fun Q he hn hf => ?_⟩
  have ht := h.least (L::Q) (by simp [he]) (by rw [Nested]; exact ⟨hf, hn⟩) h.fine
  rwa [cost_cons, cost_cons, add_le_add_iff_left] at ht

theorem root_vol (x : α) : vol (root α) x = Fintype.card α := by
  simp [vol, root, fib, bucket]

theorem root_total : total (root α) = Fintype.card α * log (Fintype.card α) := by
  simp [total, root_vol]

theorem root_join (A : Tag α) : total (join A (root α)) = total A := by
  unfold total vol
  exact sum_congr rfl fun x _ => by rw [fib_congr (A := join A (root α)) (B := A) (by simp [root])]

noncomputable def blank (R : List (Tag α)) : List (Layer α) :=
  R.map fun d => ⟨d, root α⟩

theorem blank_ok (R : List (Tag α)) :
    (blank R).map Layer.tag = R ∧ Nested (blank R) ∧
      cost τ (blank R) = R.length * (τ * total (root α)) := by
  induction R with
  | nil => simp [blank, cost, Nested]
  | cons D R ih =>
    change (Layer.mk D (root α) :: blank R).map _ = _ ∧
      Nested (Layer.mk D (root α) :: blank R) ∧ cost τ (Layer.mk D (root α) :: blank R) = _
    rw [List.map_cons, ih.1, Nested, cost_cons, List.length_cons, Nat.cast_add, Nat.cast_one, ih.2.2]
    refine ⟨rfl, ⟨fun _ _ _ => rfl, ih.2.1⟩, ?_⟩
    simp only [Layer.cost, Layer.move, root_join]
    ring

theorem optimal (τ : ℝ) (R : List (Tag α)) :
    ∃ P : List (Layer α), P.map Layer.tag = R ∧ Best τ (root α) P ∧
      cost τ P ≤ R.length * (τ * (Fintype.card α * log (Fintype.card α))) := by
  let Z := {P : List (Layer α) | P.map Layer.tag = R ∧ Nested P}
  have hZ : Z.Finite := (List.finite_length_eq (Layer α) R.length).subset (by
    intro P hp
    have h := congrArg List.length hp.1
    simpa using h)
  obtain ⟨he, hn, hh⟩ := blank_ok (τ := τ) R
  have hb : blank R ∈ Z := ⟨he, hn⟩
  obtain ⟨P, hp, hmin⟩ := Z.exists_min_image (cost τ) hZ ⟨_, hb⟩
  rw [root_total] at hh
  exact ⟨P, hp.1, ⟨hp.2, fun _ _ _ => rfl, fun Q he hn _ => hmin Q ⟨he.trans hp.1, hn⟩⟩,
    (hmin _ hb).trans_eq hh⟩

end Tower

end

/-! ## Comparing a tower with a simultaneous refinement -/

section
variable {α : Type}

open Real
namespace Tower
variable [Fintype α] {D U : Finset α} {A B : Tag α} {x y : α} {τ : ℝ} {P : List (Layer α)}
    {L : Layer α}

noncomputable def Layer.cut (D : Finset α) (L : Layer α) : Layer α :=
  ⟨L.tag, split L.cell D⟩

noncomputable def cut (D : Finset α) (P : List (Layer α)) := P.map (Layer.cut D)

theorem cut_tags (D : Finset α) (P : List (Layer α)) :
    (cut D P).map Layer.tag = P.map Layer.tag := by simp [cut, Layer.cut, Function.comp_def]

theorem cut_base (D : Finset α) (P : List (Layer α)) (x y) :
    base (cut D P) x = base (cut D P) y ↔ base P x = base P y ∧ (x ∈ D ↔ y ∈ D) := by
  cases P with
  | nil =>
    simp only [cut, List.map_nil, base, singleton_inj]
    exact ⟨fun h => ⟨h, by rw [h]⟩, And.left⟩
  | cons L P => exact split_eq

theorem Nested.cut (h : Nested P) (D : Finset α) : Nested (Tower.cut D P) := by
  induction P with
  | nil => trivial
  | cons L P ih =>
    rw [Nested] at h
    change Nested (L.cut D :: Tower.cut D P)
    rw [Nested]
    exact ⟨fun x y he => split_eq.mpr ((cut_base _ _ _ _ |>.mp he).imp (fun hz => h.1 hz) id), ih h.2⟩

theorem Best.compare (h : Best τ A P) (D : Finset α) : cost τ P ≤ cost τ (cut D P) :=
  h.least _ (cut_tags _ _) (h.nested.cut D)
    (fun _ _ he => h.fine ((cut_base _ _ _ _).mp he).1)

theorem Layer.cut_move (D : Finset α) (L : Layer α) :
    total (L.cut D).move = total (split L.move D) := by
  unfold total vol
  refine sum_congr rfl fun x _ => ?_
  rw [fib_congr (A := (L.cut D).move) (B := split L.move D) (by
    simp [Layer.cut, Layer.move, and_assoc])]

theorem Layer.upper (L : Layer α) (hd : D.Nonempty)
    (hu : ∀ x ∈ D, fib univ L.move x ⊆ U) :
    (L.cut D).cost τ - L.cost τ ≤ D.card * (log ((U.card:ℝ) / D.card) + 1) -
      τ * (total L.cell - total (split L.cell D)) := by
  rw [Layer.cost, Layer.cost, cut_move]
  change total L.tag - _ + τ * total (split L.cell D) - _ ≤ _
  linarith only [split_upper hd hu]

theorem tail_upper (h : Nested P) (hd : D.Nonempty) (hτ : 0 ≤ τ)
    (hu : ∀ x ∈ D, fib univ (base P) x ⊆ U) :
    cost τ (cut D P) - cost τ P ≤ P.length * (D.card * (log ((U.card:ℝ)/D.card) + 1)) := by
  induction P with
  | nil => simp [cut, cost]
  | cons L P ih =>
    rw [Nested] at h
    have h₁ := L.upper (τ := τ) (U := U) hd (fun x hx =>
      (Finer.sub (A := L.move) (B := L.cell) (fun _ _ he => (join_eq.mp he).2) univ x).trans
      (hu _ hx))
    have h₂ := ih h.2 (fun x hx => (h.1.sub univ x).trans (hu _ hx))
    have h₃ := mul_nonneg hτ (sub_nonneg.mpr (total_le (split_fine L.cell D)))
    change cost τ (L.cut D :: cut D P) - cost τ (L::P) ≤ _
    rw [cost_cons, cost_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    linarith only [h₁, h₂, h₃]

end Tower

end

/-! ## The entropy comparison gives a rectangle bound -/

section
variable {α : Type} {n d : ℕ}

open Real
namespace Tower
variable [Fintype α] {D E U : Finset α} {A : Tag α} {x : α} {τ b : ℝ} {P : List (Layer α)}
    {L : Layer α}

omit [Fintype α] in
theorem rectangle_num {u v d n ℓ : ℝ} (hd : 0 < d) (hu : d ≤ u) (hv : d ≤ v)
    (hn : d ≤ n) (hl : 0 ≤ ℓ) (hb : 1/2 < b) (hb' : b ≤ 1)
    (ht : (2*b-1)*(ℓ+1) ≤ b*τ)
    (h : τ * (d * log (n/d)) ≤ d * (log (u/d)+1) + ℓ * (d * (log (v/d)+1))) :
    d/n ≤ exp 2 * (u/n)^b * (v/n)^b := by
  have hu' := hd.trans_le hu
  have hv' := hd.trans_le hv
  have hn' := hd.trans_le hn
  have hb₀ : 0 ≤ b := by linarith
  have h₁ := log_nonneg ((one_le_div hd).mpr hu)
  have h₂ := log_nonneg ((one_le_div hd).mpr hv)
  have h₃ := log_nonneg ((one_le_div hd).mpr hn)
  have h₄ : τ * log (n/d) ≤ (ℓ+1) * (log (u/d) + log (v/d) + 2) := by
    apply le_of_mul_le_mul_left _ hd
    linarith only [h, mul_nonneg hd.le
      (show 0 ≤ ℓ * (log (u/d) + 1) + (log (v/d) + 1) by positivity)]
  have h₅ : (2*b-1) * log (n/d) ≤ b * (log (u/d) + log (v/d) + 2) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < ℓ+1)
    linarith only [mul_le_mul_of_nonneg_right ht h₃, mul_le_mul_of_nonneg_left h₄ hb₀]
  rw [log_div hn'.ne' hd.ne', log_div hu'.ne' hd.ne', log_div hv'.ne' hd.ne'] at h₅
  have hp := div_pos hu' hn'
  have hq := div_pos hv' hn'
  rw [← log_le_log_iff (div_pos hd hn') (by positivity), log_div hd.ne' hn'.ne',
    log_mul (by positivity) (by positivity), log_mul (by positivity) (by positivity), log_exp,
    log_rpow hp, log_rpow hq, log_div hu'.ne' hn'.ne', log_div hv'.ne' hn'.ne']
  linarith only [h₅, hb']

theorem Best.rect (h : Best τ A (L :: P)) (hτ : 0 ≤ τ) (hb : 1/2 < b) (hb' : b ≤ 1)
    (ht : (2*b-1)*(P.length+1:ℝ) ≤ b*τ)
    (hs : D ⊆ E) (hd : D.Nonempty)
    (hE : ∀ x ∈ D, E ⊆ fib univ L.cell x)
    {V : Finset α}
    (hu : ∀ x ∈ D, fib univ L.move x ⊆ U)
    (hv : ∀ x ∈ D, fib univ (base P) x ⊆ V) :
    (D.card:ℝ)/E.card ≤ exp 2 * ((U.card:ℝ)/E.card)^b * ((V.card:ℝ)/E.card)^b := by
  have ht' := h.compare D
  change cost τ (L :: P) ≤ cost τ (L.cut D :: cut D P) at ht'
  rw [cost_cons, cost_cons] at ht'
  have hm := L.upper (τ := τ) hd hu
  have hn := h.tail.nested
  have ho := tail_upper hn hd hτ hv
  have hl := split_lower (hd.mono hs) hd hE
  have hU : D ⊆ U := fun x hx => hu x hx (self_mem_fib _ (mem_univ _))
  have hV : D ⊆ V := fun x hx => hv x hx (self_mem_fib _ (mem_univ _))
  apply rectangle_num (Nat.cast_pos.mpr (card_pos.mpr hd))
    (Nat.cast_le.mpr (card_le_card hU)) (Nat.cast_le.mpr (card_le_card hV))
    (Nat.cast_le.mpr (card_le_card hs)) (by positivity) hb hb' ht
  linarith only [ht', hm, ho, mul_le_mul_of_nonneg_left hl hτ]

end Tower

end

/-! ## Effective towers from minimization -/

section
variable {α : Type} {d : ℕ}

open Real
namespace Tower
variable [Fintype α] {D U : Finset α} {A : Tag α} {x y : α} {τ b : ℝ} {P : List (Layer α)}
    {L : Layer α}

omit [Fintype α] in
theorem part_mem {s : Finset α} (p : α → Prop) (h : x ∈ s.filter p) : x ∈ s ∧ p x :=
  mem_filter.mp h

theorem Best.mix (h : Best τ A (L :: P)) (hτ : 0 ≤ τ) (hb : 1/2 < b)
    (hb' : b ≤ 1) (ht : (2*b-1)*(P.length+1:ℝ) ≤ b*τ) (x : α) :
    Mixing (fib univ L.cell x) L.move (base P) b (exp 2) := by
  intro U V hu hv
  let S := fib univ L.cell x
  let D := @Finset.filter α (fun y => U y ∧ V y) (fun y => Classical.propDecidable _) S
  rw [freq_eq, freq_eq, freq_eq]
  rcases D.eq_empty_or_nonempty with hd|hd
  · change (D.card:ℝ) / S.card ≤ _
    rw [hd, card_empty, Nat.cast_zero, zero_div]
    positivity
  have hD {y} (hy : y ∈ D) := part_mem (s := S) (fun z => U z ∧ V z) hy
  have he {y} (hy : y ∈ D) : fib univ L.cell y = fib univ L.cell x :=
    fib_eq (hD hy).1
  apply h.rect hτ hb hb' ht (fun _ hy => (hD hy).1) hd (fun y hy => (he hy).ge)
  · intro y hy z hz
    have hm : z ∈ fib univ L.cell y := mem_bucket.mpr
      ⟨mem_univ _, (join_eq.mp (mem_bucket.mp hz).2).2⟩
    refine mem_filter.mpr ⟨(he hy).le hm, ?_⟩
    exact (hu (mem_bucket.mp hz).2).symm ▸ (hD hy).2.1
  intro y hy z hz
  have hn := h.nested
  rw [Nested] at hn
  have hm := hn.1.sub univ y hz
  refine mem_filter.mpr ⟨(he hy).le hm, ?_⟩
  exact (hv (mem_bucket.mp hz).2).symm ▸ (hD hy).2.2

theorem Best.effective (h : Best τ A P) (hτ : 0 ≤ τ) (hb : 1/2 < b)
    (hb' : b ≤ 1) (ht : (2*b-1)*P.length ≤ b*τ) : Effective b (exp 2) P := by
  induction P generalizing A with
  | nil => trivial
  | cons L P ih =>
    rw [List.length_cons, Nat.cast_add, Nat.cast_one] at ht
    rw [Effective]
    exact ⟨h.mix hτ hb hb' ht, ih h.tail (by linarith)⟩

theorem mix_exponent (hτ : 0 < τ) (hτ' : τ ≤ 1) (d : ℕ) :
    ∃ b : ℝ, 1/2 < b ∧ b ≤ 1 ∧ (2*b-1)*d ≤ b*τ := by
  let a := τ / (d+1:ℝ)
  have h : 0 < a := by unfold a; positivity
  have he : a*(d+1:ℝ) = τ := div_mul_cancel₀ _ (by positivity)
  refine ⟨1/2+a/4, by linarith, ?_, ?_⟩
  · nlinarith [(Nat.cast_nonneg d : (0:ℝ) ≤ d)]
  · nlinarith [mul_nonneg h.le hτ.le]

end Tower

end

end
end VC
