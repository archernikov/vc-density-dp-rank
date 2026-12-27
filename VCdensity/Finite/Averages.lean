module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Analysis.MeanInequalities
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.BigOperators

/-! # Uniform measures on finite samples -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Finite uniform probabilities -/

section
variable {α β ι : Type}

noncomputable def bit (p : Prop) : ℝ := if p then 1 else 0

@[simp] theorem bit_one {p} (h : p) : bit p = 1 := ite_eq_left h
@[simp] theorem bit_zero {p} (h : ¬p) : bit p = 0 := ite_eq_right h
theorem bit_nonneg (p) : 0 ≤ bit p := by unfold bit; split <;> norm_num
theorem bit_le (p) : bit p ≤ 1 := by unfold bit; split <;> norm_num
theorem bit_mono {p q : Prop} (h : p → q) : bit p ≤ bit q := by
  by_cases he : p
  · rw [bit_one he, bit_one (h he)]
  rw [bit_zero he]
  exact bit_nonneg _
theorem bit_and (p q : Prop) : bit (p ∧ q) = bit p * bit q := by
  by_cases hp : p <;> simp [hp]
theorem bit_or (p q : Prop) : bit (p ∨ q) ≤ bit p + bit q := by
  by_cases hp : p
  · simpa [hp] using bit_nonneg q
  simp [hp]
theorem bit_not (p : Prop) : bit (¬p) = 1 - bit p := by
  by_cases hp : p <;> simp [hp]
theorem bit_diff (p q : Prop) : bit (¬(p ↔ q)) = |bit p - bit q| := by
  by_cases hp : p <;> by_cases hq : q <;> simp [hp, hq]
theorem bit_exists {s : Finset α} {p : α → Prop} :
    bit (∃ i ∈ s, p i) ≤ ∑ i ∈ s, bit (p i) := by
  by_cases h : ∃ i ∈ s, p i
  · rw [bit_one h]
    obtain ⟨i, hi, hp⟩ := h
    exact (bit_one hp).symm.le.trans (single_le_sum (f := fun i => bit (p i))
      (fun _ _ => bit_nonneg _) hi)
  rw [bit_zero h]; exact sum_nonneg (fun _ _ => bit_nonneg _)

theorem sum_bit (s : Finset α) (p : α → Prop) :
    ∑ i ∈ s, bit (p i) = ((s.filter p).card : ℝ) := by
  simp [bit]

noncomputable def freq (s : Finset α) (p : α → Prop) := 𝔼 i ∈ s, bit (p i)

theorem freq_eq (s : Finset α) (p : α → Prop) :
    freq s p = ((s.filter p).card : ℝ) / s.card := by
  rw [freq, expect_eq_sum_div_card, sum_bit]

theorem freq_nonneg (s : Finset α) (p : α → Prop) : 0 ≤ freq s p :=
  expect_nonneg (fun _ _ => bit_nonneg _)

theorem freq_le (s : Finset α) (p : α → Prop) : freq s p ≤ 1 := by
  rcases s.eq_empty_or_nonempty with rfl|h
  · simp [freq]
  exact expect_le h (fun _ _ => bit_le _)

theorem freq_mono {s : Finset α} {p q : α → Prop} (h : ∀ i ∈ s, p i → q i) :
    freq s p ≤ freq s q := expect_le_expect fun i hi => bit_mono (h i hi)

noncomputable abbrev pr [Fintype α] := @freq α univ

theorem pr_union [Fintype α] (s : Finset ι) (p : α → ι → Prop) :
    pr (fun x => ∃ i ∈ s, p x i) ≤ ∑ i ∈ s, pr (fun x => p x i) := by
  unfold pr freq
  rw [← expect_sum_comm]
  exact expect_le_expect fun _ _ => bit_exists

theorem mean_prod [Fintype α] [Fintype β] (f : α → β → ℝ) :
    (𝔼 x : α × β, f x.1 x.2) = 𝔼 a, 𝔼 b, f a b :=
  expect_product _ _ _

theorem mean_pi [DecidableEq α] [Fintype α] [Fintype β] (f : α → β → ℝ) :
    (𝔼 x : α → β, ∏ i, f i (x i)) = ∏ i, 𝔼 a, f i a := by
  simp only [Fintype.expect_eq_sum_div_card, prod_div_distrib, prod_const, card_univ,
    Fintype.card_fun, Nat.cast_pow, Fintype.prod_sum]

theorem mean_eval [DecidableEq α] [Fintype α] [Fintype β] [Nonempty β] (i : α) (f : β → ℝ) :
    (𝔼 x : α → β, f (x i)) = 𝔼 a, f a := by
  let g (j : α) (a : β) := if j = i then f a else 1
  have he (x : α → β) : ∏ j, g j (x j) = f (x i) := by simp [g]
  have hh (j : α) : (𝔼 a, g j a) = if j = i then 𝔼 a, f a else 1 := by
    by_cases h : j = i <;> simp [g, h]
  simpa only [he, hh, prod_ite_eq', mem_univ, ite_true] using mean_pi g

theorem mean_sample [DecidableEq α] [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (f : β → ℝ) :
    (𝔼 x : α → β, 𝔼 i, f (x i)) = 𝔼 a, f a := by
  rw [expect_comm]
  simp_rw [mean_eval, Fintype.expect_const]

end

/-! ## Summation over the parts of a finite partition -/

section
variable {α β : Type}

noncomputable def vals (s : Finset α) (f : α → β) : Finset β := s.image f

noncomputable def bucket (s : Finset α) (f : α → β) (b : β) := s.filter fun x => f x = b

noncomputable abbrev fib (s : Finset α) (f : α → β) (x : α) := bucket s f (f x)

variable {s t : Finset α} {f : α → β} {a : α} {b : β}

@[simp] theorem mem_vals : b ∈ vals s f ↔ ∃ x ∈ s, f x = b := mem_image
@[simp] theorem mem_bucket : a ∈ bucket s f b ↔ a ∈ s ∧ f a = b := mem_filter

theorem val_mem (f : α → β) (h : a ∈ s) : f a ∈ vals s f := mem_vals.mpr ⟨a, h, rfl⟩
theorem self_mem_fib (f : α → β) (h : a ∈ s) : a ∈ fib s f a := mem_bucket.mpr ⟨h, rfl⟩
theorem bucket_sub (s : Finset α) (f : α → β) (b : β) : bucket s f b ⊆ s :=
  fun _ h => (mem_bucket.mp h).1

theorem bucket_nonempty (h : b ∈ vals s f) : (bucket s f b).Nonempty := by
  obtain ⟨x, hx, rfl⟩ := mem_vals.mp h
  exact ⟨x, self_mem_fib f hx⟩

theorem bucket_mono (h : s ⊆ t) (f : α → β) (b : β) : bucket s f b ⊆ bucket t f b :=
  fun _ h' => mem_bucket.mpr ⟨h (mem_bucket.mp h').1, (mem_bucket.mp h').2⟩

theorem fib_eq (h : a ∈ bucket s f b) : fib s f a = bucket s f b :=
  congrArg (bucket s f) (mem_bucket.mp h).2

theorem sum_by {G : Type} [AddCommMonoid G] (s : Finset α) (f : α → β) (g : α → G) :
    (∑ b ∈ vals s f, ∑ x ∈ bucket s f b, g x) = ∑ x ∈ s, g x :=
  sum_fiberwise_of_maps_to (fun _ => val_mem _) _

theorem sum_by_le {u v : α → ℝ} (f : α → β)
    (h : ∀ b ∈ vals s f, (∑ x ∈ bucket s f b, u x) ≤ ∑ x ∈ bucket s f b, v x) :
    (∑ x ∈ s, u x) ≤ ∑ x ∈ s, v x := by
  rw [← sum_by s f u, ← sum_by s f v]
  exact sum_le_sum h

theorem sum_fiber (s : Finset α) (f : α → β) (g : β → ℝ) :
    (∑ b ∈ vals s f, (bucket s f b).card * g b) = ∑ x ∈ s, g (f x) := by
  rw [← sum_by s f (fun x => g (f x))]
  apply sum_congr rfl
  intro b _
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl fun x h => congrArg g (mem_bucket.mp h).2.symm

theorem card_by (s : Finset α) (f : α → β) :
    ∑ b ∈ vals s f, (bucket s f b).card = s.card :=
  (card_eq_sum_card_fiberwise (fun _ => val_mem _)).symm

theorem card_by_of_subset (f : α → β) (h : t ⊆ s) :
    ∑ b ∈ vals s f, (bucket t f b).card = t.card :=
  (card_eq_sum_card_fiberwise (fun _ ht => val_mem _ (h ht))).symm

theorem by_fibers (f : α → β) (u : Finset α → Prop)
    (h : ∀ b ∈ vals s f, u (bucket s f b)) (ha : a ∈ s) : u (fib s f a) :=
  h _ (val_mem _ ha)

theorem val_card (s : Finset α) (f : α → β) : (vals s f).card ≤ s.card := card_image_le

theorem filter_bucket (s : Finset α) (f : α → β) (p : α → Prop) (b : β) :
    (bucket s f b).filter p = bucket (s.filter p) f b := by
  ext
  simp only [mem_filter, mem_bucket]
  tauto

theorem mean_const {u : α → ℝ} {c : ℝ} (hs : s.Nonempty) (hu : ∀ x ∈ s, u x = c) :
    (𝔼 x ∈ s, u x) = c :=
  (expect_congr rfl hu).trans (expect_const hs _)

theorem sum_eq_card_mul {u : α → ℝ} {c : ℝ} (hu : ∀ x ∈ s, u x = c) :
    ∑ x ∈ s, u x = s.card * c := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_congr rfl hu

theorem sum_le_card_mul {u : α → ℝ} {c : ℝ} (hu : ∀ x ∈ s, u x ≤ c) :
    ∑ x ∈ s, u x ≤ s.card * c := by
  rw [← nsmul_eq_mul, ← sum_const]
  exact sum_le_sum hu

theorem expect_le_iff_sum_le_mul {f : α → ℝ} {t : ℝ} (h : s.Nonempty) :
    (𝔼 i ∈ s, f i) ≤ t ↔ ∑ i ∈ s, f i ≤ t * s.card := by
  rw [expect_eq_sum_div_card, div_le_iff₀ (Nat.cast_pos.mpr (card_pos.mpr h))]

end

/-! ## Elementary uniform sampling estimates -/

section
variable {α β ι : Type} {n : ℕ}

theorem mean_cons [Fintype α] (f : (Fin (n+1) → α) → ℝ) :
    (𝔼 x, f x) = 𝔼 a, 𝔼 y : Fin n → α, f (Fin.cons a y) := by
  rw [← mean_prod]
  exact (Fintype.expect_equiv (Fin.consEquiv (fun _ : Fin (n+1) => α))
    _ _ fun _ => rfl).symm

theorem bit_all [Fintype α] (p : α → Prop) : bit (∀ x, p x) = ∏ x, bit (p x) := by
  by_cases h : ∀ x, p x
  · simp [h]
  rw [bit_zero h]
  push Not at h
  obtain ⟨x, hx⟩ := h
  exact (prod_eq_zero (mem_univ x) (bit_zero hx)).symm

theorem pr_all [DecidableEq α] [Fintype α] [Fintype β] (p : α → β → Prop) :
    pr (fun y : α → β => ∀ i, p i (y i)) = ∏ i, pr (p i) := by
  unfold pr freq
  simp_rw [bit_all]
  exact mean_pi (fun i b => bit (p i b))

theorem pr_all_same [Fintype α] (p : α → Prop) (n : ℕ) :
    pr (fun y : Fin n → α => ∀ i, p (y i)) = (pr p)^n := by
  rw [pr_all (fun _ : Fin n => fun a => p a)]
  simp

theorem pr_or [Fintype α] (p q : α → Prop) :
    pr (fun x => p x ∨ q x) ≤ pr p + pr q := by
  unfold pr freq
  rw [← expect_add_distrib]
  exact expect_le_expect fun _ _ => bit_or _ _

theorem pr_not [Fintype α] [Nonempty α] (p : α → Prop) : pr (fun x => ¬p x) = 1 - pr p := by
  simp only [pr, freq, bit_not, expect_sub_distrib, Fintype.expect_const]

theorem pr_split [Fintype α] {p q : α → Prop} (h : ∀ x, p x → q x) :
    pr p ≤ pr q := freq_mono fun i _ => h i

theorem pr_any [Fintype α] [Fintype ι] (p : α → ι → Prop) :
    pr (fun x => ∃ i, p x i) ≤ ∑ i, pr (fun x => p x i) := by
  simpa only [mem_univ, true_and] using pr_union univ p

theorem pr_eq [Fintype α] (x : α) : pr (fun y => x = y) = 1 / Fintype.card α := by
  rw [pr, freq_eq]
  have hh : (univ.filter fun y => x = y) = {x} := by ext; simp [eq_comm]
  rw [hh, card_singleton, card_univ, Nat.cast_one]

theorem pr_positive [Fintype α] {p : α → Prop} (h : 0 < pr p) : ∃ x, p x := by
  by_contra! he
  simp [pr, freq, he] at h

theorem collision [Fintype α] [Nonempty α] (n : ℕ) :
    pr (fun x : Fin n → α => ¬ Function.Injective x) ≤ (n:ℝ)^2 / Fintype.card α := by
  induction n with
  | zero =>
    have h (x : Fin 0 → α) : Function.Injective x := fun i => Fin.elim0 i
    simp [pr, freq, h]
  | succ n ih =>
    let A := Fintype.card α
    have ha : (0:ℝ) < A := Nat.cast_pos.mpr Fintype.card_pos
    have h (x : Fin n → α) :
        pr (fun a : α => ¬Function.Injective (Fin.cons a x : Fin (n+1) → α)) ≤
        bit (¬Function.Injective x) + n / (A:ℝ) := by
      apply le_trans (b := pr (fun a : α => ¬ Function.Injective x ∨ ∃ i, x i = a))
      · refine pr_split fun a hh => ?_
        by_contra! h
        apply hh
        intro i j he
        cases i using Fin.cases <;> cases j using Fin.cases <;>
          simp only [Fin.cons_zero, Fin.cons_succ] at he
        · rfl
        · exact False.elim (h.2 _ he.symm)
        · exact False.elim (h.2 _ he)
        exact congrArg Fin.succ (h.1 he)
      apply (pr_or _ _).trans
      apply add_le_add
      · simp [pr, freq]
      apply (pr_any (fun a i => x i = a)).trans
      simp [pr_eq, A, div_eq_mul_inv]
    rw [pr, freq, mean_cons, expect_comm]
    apply (expect_le_expect fun x _ => h x).trans
    rw [expect_add_distrib, Fintype.expect_const]
    refine le_trans (add_le_add ih (le_refl ((n:ℝ) / A))) ?_
    rw [← add_div, Nat.cast_succ]
    exact div_le_div_of_nonneg_right (by nlinarith) ha.le

theorem mean_high [Fintype α] [Nonempty α] (f : α → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (h : ∀ x, f x ≤ 1) (he : c ≤ 𝔼 x, f x) :
    c/2 ≤ pr (fun x => c/2 ≤ f x) := by
  have hx (x) : f x ≤ c/2 + bit (c/2 ≤ f x) := by
    rcases le_total (c/2) (f x) with h'|h'
    · rw [bit_one h']; linarith [h x]
    exact h'.trans (le_add_of_nonneg_right (bit_nonneg _))
  have hp := he.trans (expect_le_expect (fun x _ => hx x))
  rw [expect_add_distrib, Fintype.expect_const] at hp
  unfold pr freq
  linarith

end

/-! ## Hölder and Jensen for finite averages -/

section
variable {α : Type}

open Real
variable {s : Finset α} {f g h : α → ℝ} {p q : ℝ}

structure Budget (s : Finset α) (f : α → ℝ) : Prop where
  nn : ∀ x ∈ s, 0 ≤ f x
  bound : (𝔼 x ∈ s, f x) ≤ 1

theorem normalize (hf : ∀ x ∈ s, 0 ≤ f x) :
    Budget s (fun x => f x / (𝔼 y ∈ s, f y)) ∧
      ∀ x ∈ s, f x = (𝔼 y ∈ s, f y) * (f x / (𝔼 y ∈ s, f y)) := by
  have hm := expect_nonneg hf
  constructor
  · refine ⟨fun x hx => div_nonneg (hf x hx) hm, ?_⟩
    rw [← expect_div]
    exact div_self_le_one _
  intro x hx
  rcases hm.eq_or_lt with hz|hp
  · have h := (expect_eq_zero_iff_of_nonneg hf).mp hz.symm x hx
    rw [← hz, zero_mul, h]
  exact (mul_div_cancel₀ _ hp.ne').symm

theorem Budget.holder (hs : s.Nonempty) (hf : Budget s f) (hg : Budget s g)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : p+q ≤ 1) :
    (𝔼 x ∈ s, f x ^ p * g x ^ q) ≤ 1 := by
  have ht : 0 ≤ 1-(p+q) := by linarith
  have h (x) (hx : x ∈ s) :
      f x^p * g x^q ≤ p * f x + q * g x + (1-(p+q)) := by
    simpa using geom_mean_le_arith_mean3_weighted hp hq ht (hf.nn x hx)
      (hg.nn x hx) (show (0:ℝ) ≤ 1 by norm_num) (by ring)
  apply (expect_le_expect h).trans
  rw [expect_add_distrib, expect_add_distrib, ← mul_expect, ← mul_expect, expect_const hs]
  linarith only [mul_le_mul_of_nonneg_left hf.bound hp, mul_le_mul_of_nonneg_left hg.bound hq]

theorem holder (hs : s.Nonempty) (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x)
    (hp : 0 ≤ p) (hq : 0 ≤ q) (hsum : p+q ≤ 1) :
    (𝔼 x ∈ s, f x ^ p * g x ^ q) ≤ (𝔼 x ∈ s, f x)^p * (𝔼 x ∈ s, g x)^q := by
  obtain ⟨h₁, he⟩ := normalize hf
  obtain ⟨h₂, he'⟩ := normalize hg
  let F := 𝔼 x ∈ s, f x
  let G := 𝔼 x ∈ s, g x
  have ht (x) (hx : x ∈ s) :
      f x^p * g x^q = F^p * G^q * ((f x/F)^p * (g x/G)^q) := by
    calc
      _ = (F*(f x/F))^p * (G*(g x/G))^q :=
        congrArg₂ (· * ·) (congrArg (· ^ p) (he x hx)) (congrArg (· ^ q) (he' x hx))
      _ = _ := by
        rw [mul_rpow (expect_nonneg hf) (h₁.nn x hx),
          mul_rpow (expect_nonneg hg) (h₂.nn x hx)]
        ring
  have hf' : 0 ≤ F := expect_nonneg hf
  have hg' : 0 ≤ G := expect_nonneg hg
  rw [expect_congr rfl ht, ← mul_expect]
  exact mul_le_of_le_one_right (by positivity) (h₁.holder hs h₂ hp hq hsum)

theorem jensen (hs : s.Nonempty) (hf : ∀ x ∈ s, 0 ≤ f x)
    (hp : 0 ≤ p) (hp' : p ≤ 1) : (𝔼 x ∈ s, f x ^ p) ≤ (𝔼 x ∈ s, f x)^p := by
  simpa using holder hs hf (g := fun _ => 1) (by simp) hp le_rfl (by simpa using hp')

theorem mean_event (hs : s.Nonempty) (hf : ∀ x ∈ s, 0 ≤ f x) (P : α → Prop)
    (hp : 0 ≤ p) (hp' : p < 1) :
    (𝔼 x ∈ s, bit (P x) * f x^p) ≤ (freq s P)^(1-p) * (𝔼 x ∈ s, f x)^p := by
  have ht : 0 < 1-p := by linarith
  have hb (x) : bit (P x)^(1-p) = bit (P x) := by
    by_cases h : P x <;> simp [h, zero_rpow ht.ne']
  simpa only [hb, freq] using holder hs (f := fun x => bit (P x)) (fun x _ => bit_nonneg _)
    hf ht.le hp (by linarith)

end

end
end VC
