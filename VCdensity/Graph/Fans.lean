module

public import VCdensity.Geometry.Formulas
public import VCdensity.Graph.Chaining

/-! # Separated paths with a common endpoint -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Resampling an entry of a list of independent draws -/

section
variable {α : Type} {n : ℕ}

variable [Fintype α] [Nonempty α] {w : α → ℝ}

open Function

def trade (i : Fin n) : (Fin n → α) × α → (Fin n → α) × α :=
  fun p => (update p.1 i p.2, p.1 i)

omit [Fintype α] [Nonempty α] in
theorem trade_invol (i : Fin n) : Involutive (trade (α := α) i) := by
  rintro ⟨x, a⟩
  simp [trade]

omit [Fintype α] [Nonempty α] in
theorem trade_prod (w : α → ℝ) (x : Fin n → α) (i : Fin n) (a : α) :
    (∏ j, w (update x i a j)) * w (x i) = (∏ j, w (x j)) * w a := by
  have he : (∏ j ∈ univ.erase i, w (update x i a j)) = ∏ j ∈ univ.erase i, w (x j) :=
    prod_congr rfl fun j hj => by rw [update_of_ne (mem_erase.mp hj).1]
  rw [← mul_prod_erase _ _ (mem_univ i), he, update_self,
    ← mul_prod_erase _ (fun j => w (x j)) (mem_univ i)]
  ring

noncomputable def batch (w : α → ℝ) (f : (Fin n → α) → ℝ) :=
  𝔼 x, (∏ j, w (x j)) * f x

omit [Nonempty α] in
theorem batch_const (hw : (𝔼 a, w a) = 1) (n : ℕ) (c : ℝ) :
    batch (n := n) w (fun _ => c) = c := by
  rw [batch, ← expect_mul, mean_pi (fun _ : Fin n => w)]
  simp [hw]

omit [Nonempty α] in
theorem batch_mono (hw : ∀ x, 0 ≤ w x) {f g : (Fin n → α) → ℝ} (h : ∀ x, f x ≤ g x) :
    batch w f ≤ batch w g :=
  expect_le_expect fun x _ => mul_le_mul_of_nonneg_left (h x) (prod_nonneg (fun _ _ => hw _))

omit [Nonempty α] in
theorem batch_update (hw : (𝔼 a, w a) = 1) (i : Fin n) (f : (Fin n → α) → ℝ) :
    batch w f = batch w (fun x => 𝔼 a, w a * f (update x i a)) := by
  have he (x : Fin n → α) : (𝔼 a, w a * f x) = f x := by rw [← expect_mul, hw, one_mul]
  calc
    _ = batch w (fun x => 𝔼 a, w a * f x) := by simp_rw [he]
    _ = _ := by
      unfold batch
      simp_rw [mul_expect]
      rw [← mean_prod, ← mean_prod]
      apply Fintype.expect_bijective _ (trade_invol i).bijective
      rintro ⟨x, a⟩
      simp only [trade, update_idem, update_eq_self, ← mul_assoc, trade_prod]

omit [Nonempty α] in
theorem batch_one (hw : (𝔼 a, w a) = 1) (i : Fin n) (f : α → ℝ) :
    batch w (fun x => f (x i)) = 𝔼 a, w a * f a := by
  rw [batch_update hw i]
  simp only [update_self, batch_const hw]

omit [Nonempty α] in
theorem batch_pair (hw : (𝔼 a, w a) = 1) {i j : Fin n} (hij : i ≠ j) (f : α → α → ℝ) :
    batch w (fun x => f (x i) (x j)) = 𝔼 a, 𝔼 b, w a * w b * f a b := by
  rw [batch_update hw j]
  simp only [update_self, update_of_ne hij]
  rw [batch_one hw i (fun a => 𝔼 b, w b * f a b)]
  simp only [mul_expect, mul_assoc]

end

/-! ## A second moment estimate for walks ending in a partition average -/

section
variable {α β : Type}

open Real
variable {u : Finset α} {f h : α → ℝ} {q C : ℝ}

variable {A : α → β} {x : α} {z : β}

variable {R : List (Tag α)}

variable [Fintype α] [Nonempty α]

noncomputable def energy (R : List (Tag α)) := 𝔼 x, 𝔼 y, (dens R x y)^2

omit [Nonempty α] in
theorem energy_nn (R : List (Tag α)) : 0 ≤ energy R :=
  expect_nonneg fun _ _ => expect_nonneg fun _ _ => sq_nonneg _

omit [Nonempty α] in
theorem hit_pair (R : List (Tag α)) (P Q : α → Prop) :
    hit (R.reverse ++ R) (fun x y => P x ∧ Q y) =
      𝔼 x, walk univ R (fun y => bit (P y)) x * walk univ R (fun y => bit (Q y)) x := by
  rw [hit_prod, walk_append, walk_inner, List.reverse_reverse]

omit [Nonempty α] in
theorem dens_end {T : List (Tag α)} (he : R.reverse = canon A :: T)
    (x : α) : Finer A (dens R x) := by
  intro y z hy
  have hh := (canon_eq (A := A)).mpr hy
  conv_lhs => rw [← List.reverse_reverse R, dens_rev, he]
  conv_rhs => rw [← List.reverse_reverse R, dens_rev, he]
  simp only [dens, walk_cons, avg, fib, hh]

theorem part_accumulate (hf : Finer A f) (hz : z ∈ vals univ A) :
    (𝔼 y, f y^2 * bit (A y = z)) = (𝔼 y, f y * bit (A y = z))^2 / share A z := by
  have hp := share_pos hz
  obtain ⟨y, _, rfl⟩ := mem_vals.mp hz
  have he (u : ℝ → ℝ) :
      (𝔼 x, u (f x) * bit (A x = A y)) = u (f y) * share A (A y) := by
    rw [share, pr, freq, mul_expect]
    apply expect_congr rfl
    intro x _
    by_cases h : A x = A y
    · rw [hf h]
    simp [h]
  rw [he (·^2), show (𝔼 x, f x * bit (A x = A y)) = _ from he id]
  simp only [id]
  field_simp

theorem energy_eq (hf : ∀ x, Finer A (dens R x)) :
    energy R = ∑ z ∈ vals univ A,
      hit (R.reverse ++ R) (fun x y => A x = z ∧ A y = z) / share A z := by
  simp_rw [hit_pair, expect_div]
  rw [← expect_sum_comm, energy]
  apply expect_congr rfl
  intro x _
  have he (z) (hz : z ∈ vals univ A) :
      (walk univ R (fun y => bit (A y = z)) x * walk univ R (fun y => bit (A y = z)) x)
        / share A z = 𝔼 y, (dens R x y)^2 * bit (A y = z) := by
    rw [part_accumulate (hf x) hz, dens_mean R (fun y => bit (A y = z)), sq]
  rw [sum_congr rfl he, ← expect_sum_comm]
  apply expect_congr rfl
  intro y _
  simp [bit, val_mem A (mem_univ y)]

theorem Improves.energy_bound (h : Improves univ R.reverse (1/2) q C)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hC : 0 ≤ C) (hf : ∀ x, Finer A (dens R x)) :
    energy R ≤ C^2 * ((vals univ A).card:ℝ)^(2*q) := by
  rw [energy_eq hf]
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (sum_power A (show 0 ≤ 2*q by linarith) (by linarith)) (sq_nonneg C))
  rw [mul_sum]
  apply sum_le_sum
  intro z hz
  rw [div_le_iff₀ (share_pos hz)]
  apply (h.rectangle hq hq' hC (fun x => A x = z) (fun x => A x = z)).trans_eq
  change C^2 * share A z^(1-q) * share A z^(1-q) = _
  rw [mul_assoc, ← rpow_add (share_pos hz), mul_assoc,
    show (1-q)+(1-q) = (1-2*q)+1 by ring, rpow_add (share_pos hz), rpow_one]

end

/-! ## Two draws from a common source and endpoint probabilities -/

section
variable {α : Type}

open Real
variable {s : Finset α} {f h : α → ℝ} {p a : ℝ}

variable {x : α}

variable {R : List (Tag α)}

variable [Fintype α] [Nonempty α]

noncomputable def together (R : List (Tag α)) (s : α) (E : α → α → Prop) :=
  𝔼 x, 𝔼 y, dens R s x * dens R s y * bit (E x y)

omit [Nonempty α] in
theorem together_mean (R : List (Tag α)) (E : α → α → Prop) :
    (𝔼 s, together R s E) = hit (R.reverse ++ R) E := by
  rw [hit_dens]
  unfold together
  rw [expect_comm]
  apply expect_congr rfl
  intro x _
  rw [expect_comm]
  apply expect_congr rfl
  intro y _
  rw [← expect_mul, dens_cat]
  simp only [dens_rev]

theorem hit_low (R : List (Tag α)) (ha : 0 ≤ a) :
    hit R (fun x y => dens R x y < a) ≤ a := by
  rw [hit_dens]
  apply expect_le univ_nonempty
  intro x _
  apply expect_le univ_nonempty
  intro y _
  by_cases h : dens R x y < a
  · simpa [h] using h.le
  simpa [h]

theorem event_cauchy (hf : ∀ x, 0 ≤ f x) (P : α → Prop) :
    (𝔼 x, f x * bit (P x)) ≤ √(𝔼 x, f x^2) * √(pr P) := by
  have h := mean_event univ_nonempty (f := fun x => f x ^ 2) (fun _ _ => sq_nonneg _)
    P (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)
  have hh : (1:ℝ) - 1/2 = 1/2 := by norm_num
  simp_rw [sq_half (hf _), hh, ← sqrt_eq_rpow, mul_comm (bit _) _] at h
  rwa [mul_comm (√_)]

theorem pair_high (R : List (Tag α)) (s : α) (E : α → α → Prop)
    (ha : 0 < a) {δ : ℝ} (he : hit (R.reverse ++ R) E ≤ δ) :
    together R s (fun x y => E x y ∧ a ≤ dens (R.reverse ++ R) x y) ≤
      (𝔼 x, dens R s x ^ 2) * √(δ/a) := by
  let T := R.reverse ++ R
  let P (x y : α) := E x y ∧ a ≤ dens T x y
  have hp : pr (fun p : α × α => P p.1 p.2) ≤ δ/a := by
    rw [pr, freq, mean_prod (fun x y => bit (P x y)), le_div_iff₀ ha, expect_mul]
    apply le_trans _ he
    rw [hit_dens]
    apply expect_le_expect
    intro x _
    rw [expect_mul]
    apply expect_le_expect
    intro y _
    by_cases h : P x y
    · simpa [h, h.1] using h.2
    rw [bit_zero h, zero_mul]
    exact mul_nonneg (dens_nn _ _ _) (bit_nonneg _)
  let f (p : α × α) := dens R s p.1 * dens R s p.2
  have h := event_cauchy (f := f) (fun _ => mul_nonneg (dens_nn _ _ _) (dens_nn _ _ _))
    (fun p => P p.1 p.2)
  have hsq : (𝔼 p, (f p)^2) = (𝔼 x, dens R s x^2)^2 := by
    rw [mean_prod (fun x y => (dens R s x * dens R s y)^2)]
    simp only [mul_pow, ← mul_expect, ← expect_mul]
    rw [sq (𝔼 x, dens R s x^2)]
  rw [hsq, sqrt_sq (expect_nonneg fun _ _ => sq_nonneg _),
    mean_prod (fun x y => dens R s x * dens R s y * bit (P x y))] at h
  exact h.trans (mul_le_mul_of_nonneg_left (sqrt_le_sqrt hp)
    (expect_nonneg fun _ _ => sq_nonneg _))

end

/-! ## Several starts and an endpoint drawn from a common source -/

section
variable {α β : Type} {n : ℕ}

open Real
variable {s t u : Finset α} {h : α → ℝ} {c : ℝ}

variable {x : α}

variable {R : List (Tag α)}

variable [Fintype α]

variable {E F : (Fin n → α) → α → ℝ}

noncomputable def fan (R : List (Tag α)) (F : (Fin n → α) → α → ℝ) :=
  𝔼 s, batch (dens R s) (fun e => 𝔼 y, dens R s y * F e y)

theorem fan_mono (R : List (Tag α)) (h : ∀ e y, E e y ≤ F e y) :
    fan R E ≤ fan R F :=
  expect_le_expect fun s _ => batch_mono (dens_nn R s) fun e =>
    expect_le_expect fun y _ => mul_le_mul_of_nonneg_left (h e y) (dens_nn R s y)

theorem fan_add (R : List (Tag α)) (E F : (Fin n → α) → α → ℝ) :
    fan R (fun e y => E e y + F e y) = fan R E + fan R F := by
  simp only [fan, batch, mul_add, expect_add_distrib]

theorem fan_sum (R : List (Tag α)) (t : Finset β) (F : β → (Fin n → α) → α → ℝ) :
    fan R (fun e y => ∑ i ∈ t, F i e y) = ∑ i ∈ t, fan R (F i) := by
  simp only [fan, batch, mul_sum, expect_sum_comm]

variable [Nonempty α]

theorem fan_const (R : List (Tag α)) (n : ℕ) (c : ℝ) :
    fan (n := n) R (fun _ _ => c) = c := by
  simp only [fan, ← expect_mul, dens_mass, one_mul, batch_const (dens_mass _ _),
    Fintype.expect_const]

omit [Nonempty α] in
theorem fan_two (R : List (Tag α)) {i j : Fin n} (hij : i ≠ j) (D : α → α → Prop) :
    fan R (fun e _ => bit (D (e i) (e j))) = hit (R.reverse ++ R) D := by
  rw [← together_mean]
  apply expect_congr rfl
  intro s _
  simp only [← expect_mul, dens_mass, one_mul]
  exact batch_pair (dens_mass R s) hij (fun x y => bit (D x y))

omit [Nonempty α] in
theorem fan_one (R : List (Tag α)) (i : Fin n) (D : α → α → Prop) :
    fan R (fun e y => bit (D (e i) y)) = hit (R.reverse ++ R) D := by
  rw [← together_mean]
  apply expect_congr rfl
  intro s _
  rw [batch_one (dens_mass R s) i (fun x => 𝔼 y, dens R s y * bit (D x y))]
  simp only [together, mul_expect, mul_assoc]

omit [Nonempty α] in
theorem fan_test (R : List (Tag α)) (i : Fin n) (D : (Fin n → α) → α → Prop)
    {u : α → ℝ} (h : ∀ s e, together R s (fun x y => D (Function.update e i x) y) ≤ u s) :
    fan R (fun e y => bit (D e y)) ≤ 𝔼 s, u s := by
  apply expect_le_expect
  intro s _
  rw [batch_update (dens_mass R s) i]
  apply le_trans _ (batch_const (dens_mass R s) n (u s)).le
  apply batch_mono (dens_nn R s)
  intro e
  simpa only [together, mul_expect, mul_assoc] using h s e

theorem fan_choose (R : List (Tag α)) (h : fan R F < 1) :
    ∃ e y, F e y < 1 := by
  by_contra! ht
  exact h.not_ge ((fan_const R n 1).symm.le.trans (fan_mono _ ht))

end

/-! ## Bounding a test chosen by the other starts -/

section
variable {α β γ : Type} {n : ℕ}

open Real
variable {s t u : Finset α} {f h : α → ℝ} {p a : ℝ}

variable {A : α → β} {B : α → γ} {x : α}

variable {R : List (Tag α)}

variable [Fintype α] [Nonempty α]

open Function

theorem fan_adapt (R : List (Tag α)) (D : (Fin n → α) → α → Prop)
    (i : Fin n) {δ : ℝ} (ha : 0 < a)
    (ht : ∀ e, hit (R.reverse ++ R) (fun x y => D (update e i x) y) ≤ δ) :
    fan R (fun e y => bit (D e y)) ≤ a + energy R * √(δ/a) := by
  let T := R.reverse ++ R
  let L (e : Fin n → α) (y : α) := dens T (e i) y < a
  let H (e : Fin n → α) (y : α) := D e y ∧ a ≤ dens T (e i) y
  have hl : fan R (fun e y => bit (L e y)) ≤ a :=
    (fan_one R i (fun x y => dens T x y < a)).le.trans (hit_low _ ha.le)
  have hh : fan R (fun e y => bit (H e y)) ≤ energy R * √(δ/a) := by
    rw [energy, expect_mul]
    apply fan_test _ i
    intro s e
    simpa only [H, T, update_self] using pair_high R s _ ha (ht e)
  apply le_trans _ (add_le_add hl hh)
  rw [← fan_add]
  apply fan_mono
  intro e y
  exact (bit_mono (fun h => or_iff_not_imp_left.mpr (fun he => ⟨h, le_of_not_gt he⟩))).trans
    (bit_or (L e y) (H e y))

omit [Nonempty α] in
theorem observed (A : α → β) (n : ℕ) :
    ∃ t : Finset (Fin n → β), t.card ≤ (vals univ A).card^n ∧
      ∀ e : Fin n → α, A ∘ e ∈ t := by
  let u := vals univ A
  let f (e : Fin n → ↥u) := fun i => (e i).val
  refine ⟨univ.image f, card_image_le.trans ?_, fun e => mem_image.mpr
    ⟨fun i => ⟨_, val_mem A (mem_univ (e i))⟩, mem_univ _, rfl⟩⟩
  simp [u]

omit [Nonempty α] in
theorem fan_list (R : List (Tag α)) (A : α → β) (D : (Fin n → β) → α → α → Prop)
    (i : Fin n) {δ : ℝ} (hδ : 0 ≤ δ)
    (ht : ∀ e, hit (R.reverse ++ R) (fun x y => D (update e i (A x)) x y) ≤ δ) :
    fan R (fun e y => bit (D (A ∘ e) (e i) y)) ≤ ((vals univ A).card:ℝ)^n * δ := by
  obtain ⟨t, ht', he⟩ := observed A n
  let B (p : Fin n → β) (x y : α) := D (update p i (A x)) x y
  let E (x y : α) := ∃ p ∈ t, B p x y
  have hu : hit (R.reverse ++ R) E ≤ (t.card:ℝ) * δ :=
    (hit_sum _ t B).trans (sum_le_card_mul fun p _ => ht p)
  apply le_trans _ (hu.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast ht') hδ))
  rw [← fan_one R i]
  apply fan_mono
  intro e y
  apply bit_mono
  intro h
  refine ⟨_, he e, ?_⟩
  unfold B
  rw [show A (e i) = (A ∘ e) i from rfl, update_eq_self]
  exact h

theorem fan_bound (R : List (Tag α)) (A : α → β) (D : (Fin n → β) → α → α → Prop)
    (i : Fin n) {δ : ℝ} (hδ : 0 ≤ δ) (ha : 0 < a)
    (ht : ∀ e, hit (R.reverse ++ R) (fun x y => D (update e i (A x)) x y) ≤ δ) :
    fan R (fun e y => bit (D (A ∘ e) (e i) y)) ≤
      min (((vals univ A).card:ℝ)^n * δ) (a + energy R * √(δ/a)) := by
  apply le_min (fan_list R A D i hδ ht)
  apply fan_adapt R _ i ha
  intro e
  have he (x : α) : A ∘ update e i x = update (A ∘ e) i (A x) := by
    funext j
    by_cases h : j = i <;> simp [h]
  simp only [he, update_self]
  exact ht _

end

/-! ## Existence of a separated fan satisfying all its path tests -/

section
variable {α β : Type} {n : ℕ}

open Real
variable {s : Finset α} {f g : α → ℝ} {a : ℝ}

variable {A : α → β} {x : α}

variable {R : List (Tag α)}

variable [Fintype α] [Nonempty α]

open Function

theorem fan_choice (R : List (Tag α)) (A : α → β) (D : (Fin n → β) → α → α → Prop)
    (E : α → α → Prop) {δ ε τ : ℝ} (hδ : 0 ≤ δ) (ha : 0 < a)
    (ht : ∀ i e, hit (R.reverse ++ R) (fun x y => D (update e i (A x)) x y) ≤ δ)
    (he : hit (R.reverse ++ R) E ≤ ε)
    (hb : min (((vals univ A).card:ℝ)^n * δ) (a + energy R * √(δ/a)) ≤ τ)
    (hcost : (n:ℝ) * ((n:ℝ)*ε+τ) < 1) :
    ∃ (e : Fin n → α) (y : α), (∀ i j, i ≠ j → ¬ E (e i) (e j)) ∧
      ∀ i, ¬ D (A ∘ e) (e i) y := by
  let f (i j : Fin n) (e : Fin n → α) (_ : α) := bit (i ≠ j ∧ E (e i) (e j))
  let g (i : Fin n) (e : Fin n → α) (y : α) := bit (D (A ∘ e) (e i) y)
  have hf (i j : Fin n) : fan R (f i j) ≤ ε := by
    by_cases hij : i = j
    · simpa only [f, hij, ne_eq, not_true_eq_false, false_and, bit_zero (not_false),
        fan_const] using (hit_nn _ _).trans he
    simpa only [f, ne_eq, hij, not_false_eq_true, true_and] using (fan_two R hij E).le.trans he
  let H (i : Fin n) (e : Fin n → α) (y : α) := (∑ j, f i j e y) + g i e y
  have hfn (i j : Fin n) (e : Fin n → α) (y : α) : 0 ≤ f i j e y := bit_nonneg _
  have hn (i : Fin n) (e : Fin n → α) (y : α) : 0 ≤ H i e y :=
    add_nonneg (sum_nonneg fun j _ => hfn i j e y) (bit_nonneg (D (A ∘ e) (e i) y))
  have hH (i : Fin n) : fan R (H i) ≤ n*ε+τ := by
    unfold H
    rw [fan_add, fan_sum _ _ (f i)]
    exact add_le_add (by simpa using sum_le_card_mul (s := univ) (fun j _ => hf i j))
      ((fan_bound R A D i hδ ha (ht i)).trans hb)
  have hs : fan R (fun e y => ∑ i, H i e y) < 1 := by
    rw [fan_sum R _ H]
    exact lt_of_le_of_lt (sum_le_card_mul (fun i _ => hH i)) (by simpa using hcost)
  obtain ⟨e, y, hy⟩ := fan_choose _ hs
  have hi (i) : H i e y < 1 :=
    lt_of_le_of_lt (single_le_sum (f := fun j => H j e y) (fun j _ => hn j _ _) (mem_univ i)) hy
  refine ⟨e, y, fun i j hij he' => ?_, fun i hd => ?_⟩
  · apply (hi i).not_ge
    have hh : f i j e y = 1 := bit_one ⟨hij, he'⟩
    exact hh.ge.trans ((single_le_sum (f := fun j => f i j e y)
      (fun j _ => hfn i j e y) (mem_univ j)).trans (le_add_of_nonneg_right (bit_nonneg _)))
  apply (hi i).not_ge
  have hh : g i e y = 1 := bit_one hd
  exact hh.ge.trans (le_add_of_nonneg_left (sum_nonneg fun j _ => hfn i j e y))

end

/-! ## The support of a resampling walk -/

section
variable {α β γ : Type} {n : ℕ}

open Real
variable {f g h : α → ℝ}

variable {A : α → β} {B : α → γ} {x : α} {z : β}

variable {R S : List (Tag α)}

variable {D : α → α → Prop}

def Within (D : α → α → Prop) (R : List (Tag α)) : Prop :=
  ∀ A ∈ R, ∀ x y, A x = A y → D x y

theorem Within.passes (h : Within D R) (n : ℕ) : Within D (passes R n) := by
  induction n with
  | zero => simp [Within, VC.passes]
  | succ n ih =>
    intro A ha
    rw [VC.passes, List.mem_append] at ha
    exact ha.elim (h A) (ih A)

theorem Within.rev (h : Within D R) : Within D R.reverse :=
  fun A hA => h A (List.mem_reverse.mp hA)

theorem Within.cat (h : Within D R) (h' : Within D S) : Within D (R ++ S) :=
  fun A hA => (List.mem_append.mp hA).elim (h A) (h' A)

variable [Fintype α]

theorem Within.single (h : ∀ x y, A x = A y → D x y) : Within D [canon A] := by
  intro B hb
  obtain rfl := List.mem_singleton.mp hb
  exact fun x y he => h x y (canon_eq.mp he)

theorem walk_add (R : List (Tag α)) (f g : α → ℝ) (x : α) :
    walk univ R (fun x => f x + g x) x = walk univ R f x + walk univ R g x := by
  rw [← dens_mean]
  simp only [mul_add, expect_add_distrib, dens_mean R f, dens_mean R g]

theorem Within.mono (h : Within D R) (x : α)
    (he : ∀ y, Route D R.length x y → f y ≤ g y) : walk univ R f x ≤ walk univ R g x := by
  induction R generalizing x with
  | nil => exact he x rfl
  | cons A R ih =>
    apply expect_le_expect
    intro y hy
    have hh := (mem_bucket.mp hy).2
    have hd := h A (by simp) x y hh.symm
    apply ih (fun B hb => h B (by simp [hb]))
    intro z hz
    apply he
    rw [List.length_cons, Nat.add_comm]
    exact (Route.one hd).add hz

theorem Within.hit_le (h : Within D R) {P Q : α → α → Prop}
    (he : ∀ x y, Route D R.length x y → P x y → Q x y) :
    hit R P ≤ hit R Q :=
  expect_le_expect fun x _ => h.mono x (fun _ hy => bit_mono (he _ _ hy))

theorem Within.last {A : Tag α} (h : Within D [A]) {P Q F : α → α → Prop}
    (he : ∀ x y z, D y z → P x z → Q x y ∨ F x z) (R : List (Tag α)) :
    hit (R ++ [A]) P ≤ hit R Q + hit (R ++ [A]) F := by
  simp only [hit, walk_append]
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro x _
  rw [← walk_add]
  apply walk_mono _ _ _ (mem_univ _)
  intro y _
  rw [← walk_const [A] (bit (Q x y)) y (mem_univ _), ← walk_add]
  exact h.mono y (fun z hz => (bit_mono
    (he x y z (route_one.mp hz))).trans (bit_or _ _))

end

/-! ## A union bound for failure of existence of an avoiding path -/

section
variable {α β γ : Type} {k : ℕ}

open Real
variable {h : α → ℝ} {c : ℝ}

variable {A : α → β} {B : α → γ} {x : α} {z : β}

variable {R S : List (Tag α)}

variable [Fintype α] [Nonempty α]

def Arrival (D : α → α → Prop) (B F : α → Prop) (k : ℕ) (y : α) :=
  ∃ w : ℕ → α, B (w 0) ∧ w k = y ∧ (∀ i < k, D (w i) (w (i+1))) ∧
    ∀ i ≤ k, ¬ F (w i)

variable {D : α → α → Prop} {P Q : α → Prop} {y z : α}

omit [Fintype α] [Nonempty α] in
theorem Arrival.start (hp : P y) (hq : ¬Q y) : Arrival D P Q 0 y :=
  ⟨fun _ => y, hp, rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim, fun _ _ => hq⟩

omit [Fintype α] [Nonempty α] in
theorem Arrival.succ (h : Arrival D P Q k y) (he : D y z) (hz : ¬Q z) :
    Arrival D P Q (k+1) z := by
  obtain ⟨w, h₀, rfl, hw, hq⟩ := h
  let v := Function.update w (k+1) z
  have hv (i : ℕ) (hi : i ≤ k) : v i = w i := Function.update_of_ne (by omega) _ _
  have hm : v (k+1) = z := Function.update_self _ _ _
  refine ⟨v, by rwa [hv _ (by omega)], hm, fun i hi => ?_, fun i hi => ?_⟩
  · rw [hv _ (by omega)]
    by_cases h : i = k
    · rw [h, hm]; exact he
    rw [hv _ (by omega)]
    exact hw _ (by omega)
  by_cases h : i = k+1
  · rw [h, hm]; exact hz
  rw [hv _ (by omega)]
  exact hq _ (by omega)

variable {B F : α → α → Prop}

omit [Nonempty α] in
theorem avoid (hr : Within D R) (hs : Within D S)
    (hb : ∀ x y, Route D R.length x y → B x y)
    (hf : ∀ T, hit (R ++ T) F ≤ c) :
    hit (R ++ S) (fun x y => ¬ Arrival D (B x) (F x) S.length y) ≤ (S.length+1:ℝ)*c := by
  induction S using List.reverseRecOn with
  | nil =>
    simp only [List.append_nil, List.length_nil, Nat.cast_zero, zero_add, one_mul]
    apply le_trans _ (show hit R F ≤ c by simpa using hf [])
    exact hr.hit_le (fun x y hy he => by
      by_contra h
      exact he (Arrival.start (hb x y hy) h))
  | append_singleton S A ih =>
    have hs' : Within D [A] := fun B h => hs B (List.mem_append.mpr (.inr h))
    have h := ih (fun B h => hs B (List.mem_append.mpr (.inl h)))
    have hc := hf (S ++ [A])
    rw [← List.append_assoc] at hc
    rw [← List.append_assoc, List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    apply le_trans _ ((add_le_add h hc).trans_eq (by ring))
    apply hs'.last
    intro x y z hd hp
    exact or_iff_not_imp_right.mpr (fun hz he => hp (he.succ hd hz))

end

/-! ## Avoiding paths to a common endpoint -/

section
variable {α β γ : Type} {n : ℕ}

open Real
variable {u : Finset α} {h : α → ℝ} {q a b C : ℝ}

variable {A : α → β} {B : α → γ} {x : α}

variable {R S : List (Tag α)}

variable [Fintype α] [Nonempty α]

variable {D : α → α → Prop} {G : List (Tag α)} {δ ε τ u : ℝ}

theorem block_failure (hr : Within D R) (hs : Within D S)
    (h : Improves univ R (1/2) q C) (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hC : 0 ≤ C)
    (A : α → β) (F : β → α → Prop) (hf : ∀ b, pr (F b) ≤ u) :
    hit (R ++ S) (fun x y => ¬ Arrival D (Route D R.length x) (F (A x)) S.length y) ≤
      (S.length+1:ℝ) * (C * √u * ((vals univ A).card:ℝ)^q) := by
  apply avoid hr hs (fun _ _ h => h)
  intro T
  have H : Improves univ (R ++ T) (1/2) q C := h.with_ends hq hq' hC [] T
  exact H.tests hq hq' hC A F (fun b _ => hf b)

theorem rendezvous (hr : Within D R) (hs : Within D S)
    (hg : G.reverse ++ G = R ++ S)
    (h : Improves univ R (1/2) q C) (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hC : 0 ≤ C)
    (A : α → β) (F : (Fin n → β) → α → Prop) (hf : ∀ e, pr (F e) ≤ u)
    (E : α → α → Prop) (hδ : 0 ≤ δ) (ha : 0 < a)
    (hd : (S.length+1:ℝ) * (C * √u * ((vals univ A).card:ℝ)^q) ≤ δ)
    (he : hit (G.reverse ++ G) E ≤ ε)
    (hb : min (((vals univ A).card:ℝ)^n * δ) (a + energy G * √(δ/a)) ≤ τ)
    (hcost : (n:ℝ) * ((n:ℝ)*ε+τ) < 1) :
    ∃ (e : Fin n → α) (y : α), (∀ i j, i ≠ j → ¬ E (e i) (e j)) ∧
      ∀ i, Arrival D (Route D R.length (e i)) (F (A ∘ e)) S.length y := by
  let B (e : Fin n → β) (x y : α) := ¬Arrival D (Route D R.length x) (F e) S.length y
  have ht (i : Fin n) (e : Fin n → β) :
      hit (G.reverse ++ G) (fun x y => B (Function.update e i (A x)) x y) ≤ δ := by
    rw [hg]
    exact (block_failure hr hs h hq hq' hC A (fun b => F (Function.update e i b))
      (fun _ => hf _)).trans hd
  obtain ⟨e, y, he', hb'⟩ := fan_choice G A B E hδ ha ht he hb hcost
  exact ⟨e, y, he', fun i => not_not.mp (hb' i)⟩

end

end
end VC
