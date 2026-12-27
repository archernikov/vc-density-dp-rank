module

public import VCdensity.Finite.Sampling
public import VCdensity.Walk.Resampling

/-! # Joint visits through finite approximations -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Successive finite approximations to the sections of a relation -/

section
variable {α β : Type} {m d : ℕ}

open Real
variable {s : Finset α} {f h : α → ℝ}

variable {x : α} {z : β}

variable [Fintype α] [Nonempty α]

variable {E F G : α → α → Prop}

/-- At scale m the error is at most 1/(2m) in symmetric difference. -/
structure Mesh (E F : α → α → Prop) (d m : ℕ) : Prop where
  err : ∀ x, pr (fun y => ¬ (E x y ↔ F x y)) ≤ 1/(2*(m:ℝ))
  size : (vals univ F).card ≤ (2*(4*m)^3)^d

theorem Charts.mesh (h : Charts (fun y x => E x y) d) (hm : Accurate (d+d) (4*m)) :
    ∃ F, Mesh E F d m := by
  obtain ⟨f, s, hs, hf⟩ := h.net hm
  refine ⟨fun x => E (f x), fun x => (hf x).2.trans ?_, ?_⟩
  · push_cast
    exact le_of_eq (by ring)
  apply le_trans _ (card_image_le (f := E) (s := s) |>.trans hs)
  apply card_le_card
  intro z hz
  obtain ⟨x, _, rfl⟩ := mem_vals.mp hz
  exact mem_image.mpr ⟨_, (hf x).1, rfl⟩

omit [Nonempty α] in
theorem Mesh.start (hm : 0 < m) (h : ∀ x, pr (E x) ≤ 1/(2*(m:ℝ))) :
    Mesh E (fun _ _ => False) d m := by
  refine ⟨by simpa using h, ?_⟩
  apply le_trans _ (show 1 ≤ (2*(4*m)^3)^d from Nat.one_le_iff_ne_zero.mpr (by positivity))
  apply card_le_one.mpr
  intro x hx y hy
  obtain ⟨_, _, rfl⟩ := mem_vals.mp hx
  obtain ⟨_, _, rfl⟩ := mem_vals.mp hy
  rfl

omit [Nonempty α] in
theorem pr_one {P : α → Prop} (hx : P x) : 1/(Fintype.card α:ℝ) ≤ pr P := by
  rw [pr, freq_eq, card_univ]
  have h : 1 ≤ (univ.filter P).card := card_pos.mpr ⟨x, mem_filter.mpr ⟨mem_univ _, hx⟩⟩
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

theorem Mesh.agree (h : Mesh E F d m) (hm : Fintype.card α < 2*m) : F = E := by
  have hα := Fintype.card_pos (α := α)
  funext x y
  apply propext
  by_contra he
  have hh := (pr_one (P := fun z => ¬ (E x z ↔ F x z)) (x := y)
    (fun hc => he hc.symm)).trans (h.err x)
  have hp : 0 < m := by omega
  have hh' := (div_le_div_iff₀ (by positivity) (by positivity)).mp hh
  rw [one_mul, one_mul] at hh'
  have hl : (Fintype.card α:ℝ) < 2*m := by exact_mod_cast hm
  exact (not_le_of_gt hl) hh'

omit [Nonempty α] in
theorem Mesh.delta (h : Mesh E F d m) (h' : Mesh E G d (4*m)) (x : α) :
    pr (fun y => ¬ (F x y ↔ G x y)) ≤ 1/(m:ℝ) := by
  have ht (y : α) (_ : y ∈ (univ : Finset α)) :
      bit (¬(F x y ↔ G x y)) ≤ bit (¬(E x y ↔ F x y)) + bit (¬(E x y ↔ G x y)) := by
    rw [bit_diff, bit_diff, bit_diff, abs_sub_comm (bit (E x y)) (bit (F x y))]
    exact abs_sub_le _ _ _
  have he := expect_le_expect ht
  rw [expect_add_distrib] at he
  apply (he.trans (add_le_add (h.err x) (h'.err x))).trans
  push_cast
  have hn := inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) m)
  by_cases hm : m = 0
  · simp [hm]
  field_simp
  norm_num

end

/-! ## A uniform estimate for repeated passes -/

section
variable {α : Type} {m : ℕ}

open Real
variable {s u : Finset α} {h : α → ℝ} {p q C : ℝ}

variable {R S : List (Tag α)}

noncomputable def rate (u : ℝ) (l : ℕ) := (1/2:ℝ) * u^l

theorem rate_pos {u : ℝ} (hu : 0 < u) (l : ℕ) : 0 < rate u l := by
  unfold rate; positivity

theorem rate_le {u : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1) (l : ℕ) :
    rate u l ≤ 1/2 :=
  mul_le_of_le_one_right (by norm_num) (pow_le_one₀ hu hu')

theorem rate_tendsto {u : ℝ} (hu : 0 ≤ u) (hu' : u < 1) :
    Tendsto (rate u) atTop (nhds 0) := by
  unfold rate
  simpa using
    (tendsto_pow_atTop_nhds_zero_of_lt_one hu hu').const_mul ((1:ℝ)/2)

def passes (R : List (Tag α)) : ℕ → List (Tag α)
  | 0 => []
  | l+1 => R ++ passes R l

theorem passes_add (R : List (Tag α)) (l m : ℕ) :
    passes R (l+m) = passes R l ++ passes R m := by
  induction l with
  | zero => simp [passes]
  | succ l ih => rw [Nat.succ_add, passes, passes, ih, List.append_assoc]

@[simp] theorem passes_length (R : List (Tag α)) (l : ℕ) :
    (passes R l).length = R.length*l := by
  induction l with
  | zero => simp [passes]
  | succ l ih => simp [passes, ih, Nat.mul_succ, Nat.add_comm]

theorem Improves.passes_aux {u : ℝ} (h : Improves s R (1/2) (1/2*u) C)
    (hu : 0 < u) (hu' : u < 1) (hC : 1 ≤ C) (l : ℕ) :
    Improves s (passes R l) (1/2) (rate u l) (C^((1-u^l)/(1-u))) := by
  have hc : 0 < C := lt_of_lt_of_le zero_lt_one hC
  have hu₁ := sub_pos.mpr hu'
  induction l with
  | zero => simpa [passes, rate] using improves_nil s (1/2)
  | succ l ih =>
    have H := h.dilute hc.le (pow_nonneg hu.le l) (pow_le_one₀ hu.le hu'.le)
    have he : (1/2:ℝ)*u*u^l = rate u (l+1) := by unfold rate; rw [pow_succ]; ring
    rw [he] at H
    have hq : rate u (l+1) ≤ rate u l := by
      unfold rate
      rw [pow_succ, ← mul_assoc]
      exact mul_le_of_le_one_right (by positivity) hu'.le
    have hh := ih.append H (rate_le hu.le hu'.le l) hq
      (rpow_nonneg hc.le _) (rpow_nonneg hc.le _)
    rw [← rpow_add hc, show (1-u^l)/(1-u) + u^l = (1-u^(l+1))/(1-u) by
      rw [pow_succ]; field_simp; ring] at hh
    exact hh

theorem Improves.passes_bound (h : Improves s R p q C)
    (hp : 1/2 < p) (hq : 0 < q) (hq' : q < p) (hC : 1 ≤ C) (l : ℕ) :
    Improves s (passes R l) (1/2) (rate (q/p) l) (C^(1/(1-q/p))) := by
  have h₀ : 0 < p := by linarith
  have hu := div_pos hq h₀
  have hu' := (div_lt_one h₀).mpr hq'
  have H := h.dilute (zero_le_one.trans hC) (div_pos (by norm_num) h₀ :
    0 < (1/2:ℝ)/p).le ((div_le_one h₀).mpr hp.le)
  rw [mul_div_cancel₀ _ h₀.ne', show q * (1/2/p) = (1/2:ℝ)*(q/p) by ring] at H
  have H' := H.weaken (rpow_le_self_of_one_le hC ((div_le_one h₀).mpr hp.le))
  exact (H'.passes_aux hu hu' hC l).weaken (rpow_le_rpow_of_exponent_le hC
    (div_le_div_of_nonneg_right (sub_le_self _ (pow_nonneg hu.le _)) (sub_nonneg.mpr hu'.le)))

theorem Improves.with_ends (h : Improves s R (1/2) q C)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hC : 0 ≤ C) (S T : List (Tag α)) :
    Improves s (S ++ R ++ T) (1/2) q C := by
  have H := h.append (improves_trivial s S hq (by linarith)) hq' le_rfl hC zero_le_one
  rw [mul_one] at H
  simpa using (improves_trivial s T (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).append
    H le_rfl hq' zero_le_one hC

end

/-! ## Transition densities on finite stationary spaces -/

section
variable {α β : Type}

open Real
variable {s : Finset α} {f h : α → ℝ}

variable {x : α} {z : β}

variable {R S : List (Tag α)}

variable [Fintype α]

noncomputable def dens (R : List (Tag α)) (x y : α) :=
  Fintype.card α * walk univ R (fun z => bit (z=y)) x

theorem dens_nn (R : List (Tag α)) (x y : α) : 0 ≤ dens R x y :=
  mul_nonneg (by positivity) (walk_nn R (fun _ _ => bit_nonneg _) _ (mem_univ _))

theorem mean_single (f : α → ℝ) (y : α) :
    (Fintype.card α:ℝ) * (𝔼 z, bit (z=y) * f z) = f y := by
  rw [Fintype.card_mul_expect]
  simp [bit]

theorem dens_mean (R : List (Tag α)) (f : α → ℝ) (x : α) :
    (𝔼 y, dens R x y * f y) = walk univ R f x := by
  have hh (z : α) : ∑ y, f y * bit (z=y) = f z := by simp [bit]
  have he (y : α) : dens R x y * f y =
      Fintype.card α * walk univ R (fun z => f y * bit (z=y)) x := by
    rw [dens, walk_mul]; ring
  simp_rw [he]
  rw [← mul_expect, Fintype.card_mul_expect]
  have e := congrFun (walk_sum univ R univ (fun y z => f y * bit (z=y))) x
  simpa only [hh] using e.symm

@[simp] theorem dens_mass (R : List (Tag α)) (x : α) :
    (𝔼 y, dens R x y) = 1 := by
  simpa using (dens_mean R (fun _ => 1) x).trans (walk_const R 1 _ (mem_univ _))

theorem dens_rev (R : List (Tag α)) (x y : α) : dens R.reverse x y = dens R y x := by
  have he := congrArg ((Fintype.card α:ℝ) * ·)
    (walk_inner univ R (fun z => bit (z=y)) (fun z => bit (z=x)))
  rw [mean_single] at he
  simp_rw [mul_comm _ (bit (_ = x))] at he
  rw [mean_single] at he
  exact congrArg ((Fintype.card α:ℝ)* ·) he.symm

theorem dens_cat (R S : List (Tag α)) (x y : α) :
    dens (R ++ S) x y = 𝔼 z, dens R x z * dens S z y := by
  rw [dens_mean R (fun z => dens S z y), dens, walk_append]
  simp only [dens, walk_mul]

noncomputable def hit (R : List (Tag α)) (E : α → α → Prop) :=
  𝔼 x, walk univ R (fun y => bit (E x y)) x

theorem hit_dens (R : List (Tag α)) (E : α → α → Prop) :
    hit R E = 𝔼 x, 𝔼 y, dens R x y * bit (E x y) := by
  simp only [hit, dens_mean R (fun y => bit (E _ y))]

theorem hit_nn (R : List (Tag α)) (E : α → α → Prop) : 0 ≤ hit R E :=
  expect_nonneg fun _ _ => walk_nn R (fun _ _ => bit_nonneg _) _ (mem_univ _)

theorem hit_mono (R : List (Tag α)) {E F : α → α → Prop} (h : ∀ x y, E x y → F x y) :
    hit R E ≤ hit R F :=
  expect_le_expect fun x _ => walk_mono R (fun y _ => bit_mono (h x y)) _ (mem_univ _)

theorem hit_union (R : List (Tag α)) {E F : α → α → Prop} :
    hit R (fun x y => E x y ∨ F x y) ≤ hit R E + hit R F := by
  simp only [hit_dens]
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro x _
  rw [← expect_add_distrib]
  exact expect_le_expect fun y _ => (mul_le_mul_of_nonneg_left (bit_or _ _)
    (dens_nn R x y)).trans_eq (mul_add _ _ _)

theorem hit_sum (R : List (Tag α)) (s : Finset β) (E : β → α → α → Prop) :
    hit R (fun x y => ∃ i ∈ s, E i x y) ≤ ∑ i ∈ s, hit R (E i) := by
  simp only [hit_dens]
  rw [← expect_sum_comm]
  apply expect_le_expect
  intro x _
  rw [← expect_sum_comm]
  exact expect_le_expect fun y _ => (mul_le_mul_of_nonneg_left bit_exists
    (dens_nn R x y)).trans_eq (mul_sum _ _ _)

end

/-! ## Dual estimates for indicators -/

section
variable {α : Type}

open Real
variable {f g h : α → ℝ} {q C : ℝ}

variable {x : α}

variable {R : List (Tag α)}

variable [Fintype α] [Nonempty α]

theorem sq_half {x : ℝ} (hx : 0 ≤ x) : (x^2)^((1:ℝ)/2) = x := by
  rw [← sqrt_eq_rpow, sqrt_sq hx]

theorem Improves.event (h : Improves univ R (1/2) q C)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hC : 0 ≤ C) (P : α → Prop)
    (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x, bit (P x) * walk univ R f x) ≤ C * pr P ^ (1-q) * √(𝔼 x, f x^2) := by
  let F x := f x^2
  have hF : ∀ x ∈ (univ : Finset α), 0 ≤ F x := fun x _ => sq_nonneg _
  obtain ⟨g, hg, he, hw⟩ := h F hF
  have hh : (fun x => F x ^ ((1:ℝ)/2)) = f := funext fun x => sq_half (hf x)
  rw [hh] at hw
  have hf' := expect_nonneg hF
  apply (expect_le_expect (fun x hx => mul_le_mul_of_nonneg_left
    (hw x hx) (bit_nonneg (P x)))).trans
  simp_rw [← mul_assoc (bit _) _ (g _^q), mul_comm (bit _) (C * _), mul_assoc (C * _)]
  rw [← mul_expect]
  have hl := mean_event univ_nonempty hg P hq (by linarith)
  have hk := hl.trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (expect_nonneg hg) he hq) (rpow_nonneg (freq_nonneg _ _) _))
  apply (mul_le_mul_of_nonneg_left hk (mul_nonneg hC (rpow_nonneg hf' _))).trans_eq
  change _ = C * _ * √(𝔼 x, F x)
  rw [sqrt_eq_rpow, show (𝔼 x, F x)^((1:ℝ)/2) = (𝔼 x, F x)^(1/2-q) * (𝔼 x, F x)^q by
    rw [← rpow_add_of_nonneg hf' (sub_nonneg.mpr hq') hq, sub_add_cancel]]
  unfold pr
  ring

theorem Improves.dual (h : Improves univ R.reverse (1/2) q C)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hC : 0 ≤ C) (P : α → Prop) :
    √(𝔼 x, (walk univ R (fun y => bit (P y)) x)^2) ≤ C * pr P ^ (1-q) := by
  let f := walk univ R (fun y => bit (P y))
  have H := h.event hq hq' hC P (f := f)
    (fun x => walk_nn _ (fun _ _ => bit_nonneg _) _ (mem_univ _))
  rw [walk_inner, List.reverse_reverse] at H
  change (𝔼 x, f x * f x) ≤ _ at H
  simp_rw [← sq] at H
  have he : 0 ≤ 𝔼 x, f x^2 := expect_nonneg (fun _ _ => sq_nonneg _)
  rcases he.eq_or_lt with h₀|h₀
  · change √(𝔼 x, f x^2) ≤ _
    rw [← h₀, sqrt_zero]
    exact mul_nonneg hC (rpow_nonneg (freq_nonneg _ _) _)
  apply le_of_mul_le_mul_right _ (sqrt_pos_of_pos h₀)
  change √(𝔼 x, f x^2) * _ ≤ _
  rwa [mul_self_sqrt he]

omit [Nonempty α] in
theorem hit_prod (R : List (Tag α)) (P Q : α → Prop) :
    hit R (fun x y => P x ∧ Q y) =
    𝔼 x, bit (P x) * walk univ R (fun y => bit (Q y)) x := by
  simp only [hit, bit_and, walk_mul]

theorem Improves.rectangle (h : Improves univ R.reverse (1/2) q C)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hC : 0 ≤ C) (P Q : α → Prop) :
    hit (R.reverse ++ R) (fun x y => P x ∧ Q y) ≤
      C^2 * pr P ^ (1-q) * pr Q ^ (1-q) := by
  rw [hit_prod, walk_append]
  apply (h.event hq hq' hC P
    (fun x => walk_nn _ (fun _ _ => bit_nonneg _) _ (mem_univ _))).trans
  apply (mul_le_mul_of_nonneg_left (h.dual hq hq' hC Q)
    (mul_nonneg hC (rpow_nonneg (freq_nonneg _ _) _))).trans_eq
  ring

end

/-! ## Summing bounds indexed by a partition -/

section
variable {α β : Type}

open Real
variable {u : Finset α} {f h : α → ℝ} {q C : ℝ}

variable {A : α → β} {x : α} {z : β}

variable {R : List (Tag α)}

variable [Fintype α] [Nonempty α]

noncomputable def share (A : α → β) (z : β) := pr (fun x => A x = z)

theorem share_pos (hz : z ∈ vals univ A) : 0 < share A z := by
  rw [share, pr, freq_eq]
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr (bucket_nonempty hz))) (Nat.cast_pos.mpr (card_pos.mpr univ_nonempty))

theorem share_sum (A : α → β) :
    (∑ z ∈ vals univ A, share A z) = 1 := by
  simp only [share, pr, freq_eq, ← sum_div, ← Nat.cast_sum]
  change ((∑ z ∈ vals univ A, (bucket univ A z).card):ℕ) / (univ : Finset α).card = (1:ℝ)
  rw [card_by, div_self (by simp)]

theorem sum_power (A : α → β) (hq : 0 ≤ q) (hq' : q ≤ 1) :
    (∑ z ∈ vals univ A, (share A z)^(1-q)) ≤ ((vals univ A).card:ℝ)^q := by
  have hv : (vals univ A).Nonempty := univ_nonempty.image A
  have hL : (0:ℝ) < (vals univ A).card := Nat.cast_pos.mpr (card_pos.mpr hv)
  have h := jensen hv (fun z hz => (share_pos hz).le) (sub_nonneg.mpr hq') (by linarith)
  rw [expect_le_iff_sum_le_mul hv, expect_eq_sum_div_card, share_sum, one_div, inv_rpow hL.le,
    ← rpow_neg hL.le, neg_sub] at h
  apply h.trans_eq
  rw [show (q-1) = q+(-1) by ring, rpow_add hL, rpow_neg_one]
  field_simp

theorem hit_parts (R : List (Tag α)) (A : α → β) (E : β → α → Prop)
    (hq : 0 ≤ q) (hq' : q ≤ 1) (hC : 0 ≤ C)
    (he : ∀ z ∈ vals univ A, hit R (fun x y => A x = z ∧ E z y) ≤
      C * (share A z)^(1-q)) :
    hit R (fun x y => E (A x) y) ≤ C * ((vals univ A).card:ℝ)^q := by
  apply (hit_mono R (F := fun x y => ∃ z ∈ vals univ A, A x = z ∧ E z y)
    (fun x y h => ⟨_, val_mem A (mem_univ _), rfl, h⟩)).trans
  apply (hit_sum R (vals univ A) (fun z x y => A x = z ∧ E z y)).trans
  apply (sum_le_sum he).trans
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (sum_power A hq hq') hC

theorem Improves.tests (h : Improves univ R (1/2) q C)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hC : 0 ≤ C)
    (A : α → β) (E : β → α → Prop) {u : ℝ}
    (he : ∀ z ∈ vals univ A, pr (E z) ≤ u) :
    hit R (fun x y => E (A x) y) ≤ C * √u * ((vals univ A).card:ℝ)^q := by
  apply hit_parts R A E hq (by linarith) (by positivity)
  intro z hz
  rw [hit_prod]
  apply (h.event hq hq' hC (fun x => A x = z) (f := fun y => bit (E z y))
    (fun _ => bit_nonneg _)).trans
  have he' : (𝔼 y, bit (E z y)^2) = pr (E z) := by
    apply expect_congr rfl
    intro y _
    by_cases h : E z y <;> simp [h]
  rw [he', mul_right_comm]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (sqrt_le_sqrt (he z hz)) hC) (rpow_nonneg (share_pos hz).le _)

theorem Improves.joint_tests (h : Improves univ R.reverse (1/2) q C)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hC : 0 ≤ C)
    (A : α → β) (E : β → α → Prop) {u : ℝ} (hu : 0 ≤ u)
    (he : ∀ z ∈ vals univ A, pr (E z) ≤ u) :
    hit (R.reverse ++ R) (fun x y => E (A x) y) ≤
      C^2 * u^(1-q) * ((vals univ A).card:ℝ)^q := by
  apply hit_parts _ A E hq (by linarith) (by positivity)
  intro z hz
  rw [mul_right_comm]
  exact (h.rectangle hq hq' hC _ _).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (freq_nonneg _ _) (he z hz) (by linarith))
    (mul_nonneg (sq_nonneg _) (rpow_nonneg (share_pos hz).le _)))

end

/-! ## Numerical cost of refining a finite approximation -/

section
variable {α : Type} {m d : ℕ}

open Real
variable {u : Finset α} {h : α → ℝ} {q : ℝ}

variable [Fintype α] [Nonempty α]

theorem mesh_size (hm : 32 ≤ m) (d : ℕ) :
    (2*(4*m)^3)^d * (2*(4*(4*m))^3)^d ≤ m^(12*d) := by
  have h : 2*(4*(4*m))^3 ≤ m^6 := by
    have hh : 8192 ≤ m^3 := (by decide : 8192 ≤ 32^3).trans (Nat.pow_le_pow_left hm _)
    exact (show 2*(4*(4*m))^3 = 8192 * m^3 by ring).le.trans
      ((Nat.mul_le_mul_right _ hh).trans_eq (by ring))
  have h' : 2*(4*m)^3 ≤ m^6 := by
    apply le_trans _ h
    gcongr; omega
  rw [pow_mul, show (12:ℕ) = 6 + 6 by decide, pow_add, mul_pow (m^6) (m^6) d]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left h' _) (Nat.pow_le_pow_left h _)

theorem mesh_decay {u : ℝ} (hu : 1 ≤ u)
    (hq : (1+12*(d:ℝ))*q ≤ 1/2) :
    (1/u)^(1-q) * (u^(12*d))^q ≤ 1/√u := by
  have hp := zero_lt_one.trans_le hu
  rw [one_div, inv_rpow hp.le, ← rpow_neg hp.le, neg_sub,
    ← rpow_natCast_mul hp.le, ← rpow_add hp, one_div, sqrt_eq_rpow, ← rpow_neg hp.le]
  apply rpow_le_rpow_of_exponent_le hu
  push_cast
  linarith

end

/-! ## Controlling joint visits by chaining over finite meshes -/

section
variable {α β : Type} {m n d k : ℕ}

open Real
variable {h : α → ℝ} {q C : ℝ}

variable {A : α → β} {x : α} {z : β}

variable {R : List (Tag α)}

variable [Fintype α] [Nonempty α]

variable {E F G : α → α → Prop}

theorem Improves.refinement (h : Improves univ R.reverse (1/2) q C)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hC : 0 ≤ C)
    (hd : (1+12*(d:ℝ))*q ≤ 1/2)
    (hm : 32 ≤ m) (hF : Mesh E F d m) (hG : Mesh E G d (4*m)) :
    hit (R.reverse ++ R) G ≤ hit (R.reverse ++ R) F + C^2 * (1/√(m:ℝ)) := by
  let A x := (F x, G x)
  let D (z : (α → Prop) × (α → Prop)) (y : α) := ¬ (z.1 y ↔ z.2 y)
  have hh (z) (hz : z ∈ vals univ A) : pr (D z) ≤ 1/(m:ℝ) := by
    obtain ⟨x, _, rfl⟩ := mem_vals.mp hz
    exact hF.delta hG x
  have hL : (vals univ A).card ≤ m^(12*d) := by
    have ht : vals univ A ⊆ vals univ F ×ˢ vals univ G := by
      intro z hz
      obtain ⟨x, hx, rfl⟩ := mem_vals.mp hz
      exact mem_product.mpr ⟨val_mem _ hx, val_mem _ hx⟩
    apply (card_le_card ht).trans
    rw [card_product]
    exact (Nat.mul_le_mul hF.size hG.size).trans (mesh_size hm d)
  have hL' : ((vals univ A).card:ℝ) ≤ (m:ℝ)^(12*d) := by exact_mod_cast hL
  apply (hit_mono _ (F := fun x y => F x y ∨ D (A x) y)
    (fun x y hy => or_iff_not_imp_left.mpr fun hx he => hx (he.mpr hy))).trans
  apply (hit_union _).trans
  apply add_le_add le_rfl
  apply (h.joint_tests hq hq' hC A D (by positivity) hh).trans
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hL' hq)
    (rpow_nonneg (by positivity) _)).trans
    (mesh_decay (by exact_mod_cast (show 1 ≤ m by omega)) hd)

theorem chain_cost (C : ℝ) (m : ℕ) :
    C^2 * (1/√(m:ℝ)) + 2*C^2/√((4*m:ℕ):ℝ) = 2*C^2/√(m:ℝ) := by
  push_cast
  rw [sqrt_mul (by norm_num : (0:ℝ) ≤ 4), show √(4:ℝ) = 2 by rw [show (4:ℝ) = 2^2 by norm_num, sqrt_sq (by norm_num : (0:ℝ) ≤ 2)]]
  ring

theorem Improves.chain (h : Improves univ R.reverse (1/2) q C)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hC : 0 ≤ C)
    (hd : (1+12*(d:ℝ))*q ≤ 1/2)
    (he : Charts (fun y x => E x y) d)
    (ha : ∀ k ≥ m, Accurate (d+d) (4*k))
    (hm : 32 ≤ m) (hF : Mesh E F d m)
    (hn : Fintype.card α < n+m) :
    hit (R.reverse ++ R) E ≤ hit (R.reverse ++ R) F + 2*C^2/√(m:ℝ) := by
  induction n generalizing m F with
  | zero =>
    rw [hF.agree (by omega)]
    exact le_add_of_nonneg_right (by positivity)
  | succ n ih =>
    obtain ⟨G, hG⟩ := he.mesh (ha _ (by omega : m ≤ 4*m))
    apply (ih (fun k hk => ha k (by omega)) (by omega) hG (by omega)).trans
    apply (add_le_add (h.refinement hq hq' hC hd hm hF hG) le_rfl).trans_eq
    rw [add_assoc, chain_cost]

theorem Improves.separate (h : Improves univ R.reverse (1/2) q C)
    (hq : 0 ≤ q) (hq' : q ≤ 1/2) (hC : 0 ≤ C)
    (hd : (1+12*(d:ℝ))*q ≤ 1/2)
    (he : Charts (fun y x => E x y) d)
    (ha : ∀ k ≥ m, Accurate (d+d) (4*k))
    (hm : 32 ≤ m) (hE : ∀ x, pr (E x) ≤ 1/(2*(m:ℝ))) :
    hit (R.reverse ++ R) E ≤ 2*C^2/√(m:ℝ) := by
  have hh := h.chain hq hq' hC hd he ha hm (Mesh.start (d := d) (by omega) hE)
    (n := Fintype.card α) (by omega)
  simpa [hit_dens] using hh

end

end
end VC
