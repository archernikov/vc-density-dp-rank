module

public import VCdensity.Walk.Resampling

/-! # An improving walk on a nested partition -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Passage from indicator functions to fractional powers -/

section
variable {α β : Type} {m r : ℕ}

open Real
variable {s u : Finset α} {f g h : α → ℝ} {p a b C : ℝ}

variable {A : α → β} {x : α} {z : β}

theorem geo_upper {u : ℝ} (hu : 0 ≤ u) (hl : u < 1) (m : ℕ) :
    ∑ j ∈ range m, u^j ≤ 1/(1-u) := by
  rw [le_div_iff₀ (by linarith)]
  linarith [geom_sum_mul u m, pow_nonneg hu m]

theorem budget_tail (hf : Budget s f) (ha : 0 < a) :
    freq s (fun x => a < f x) ≤ 1/a := by
  rw [le_div_iff₀ ha, freq, expect_mul]
  apply le_trans _ hf.bound
  apply expect_le_expect
  intro x hx
  by_cases he : a < f x
  · rw [bit_one he, one_mul]; exact he.le
  rw [bit_zero he, zero_mul]; exact hf.nn x hx

theorem level_bound (hp : 0 ≤ p) {z : ℝ} (hz : 0 ≤ z) (m : ℕ) (h : z ≤ 2^m) :
    z^p ≤ 1 + ∑ j ∈ range m, ((2:ℝ)^p * ((2:ℝ)^p)^j * bit (2^j < z)) := by
  induction m with
  | zero =>
    rw [pow_zero] at h
    simpa using Real.rpow_le_rpow hz h hp
  | succ m ih =>
    rw [sum_range_succ, ← add_assoc]
    rcases lt_or_ge ((2:ℝ)^m) z with he|he
    · rw [bit_one he, mul_one]
      have hm : ((2:ℝ)^(m+1))^p = (2:ℝ)^p * ((2:ℝ)^p)^m := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast, pow_succ']
      apply (Real.rpow_le_rpow hz h hp).trans
      rw [hm]
      exact le_add_of_nonneg_left (add_nonneg (by norm_num)
        (sum_nonneg fun j _ => mul_nonneg (by positivity) (bit_nonneg _)))
    rw [bit_zero (not_lt.mpr he), mul_zero, add_zero]
    exact ih he

noncomputable def seriesBound (p b : ℝ) := 1 + 2^p * (1 / (1 - (2:ℝ)^p / 2^b))

theorem seriesBound_ge (hp : p < b) : 1 ≤ seriesBound p b := by
  have he : (2:ℝ)^p / 2^b < 1 := (div_lt_one (by positivity)).mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hp)
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (one_div_nonneg.mpr (by linarith)))

theorem levels (hs : s.Nonempty) (hp : 0 < p) (hb : p < b) (hC : 0 ≤ C)
    (hw : ∀ x ∈ s, 0 ≤ g x) (h : ∀ P : α → Prop, Finer A P →
      (𝔼 x ∈ s, g x * bit (P x)) ≤ C * (freq s P)^b)
    (hf : Budget s f) (ha : Finer A f) :
    (𝔼 x ∈ s, g x * f x^p) ≤ C * seriesBound p b := by
  have h₀ : (𝔼 x ∈ s, g x) ≤ C := by
    simpa only [bit_one trivial, mul_one, freq, expect_const hs, one_rpow] using
      h (fun _ => True) (fun _ _ _ => rfl)
  let P (j : ℕ) (x) := (2:ℝ)^j < f x
  let r := (2:ℝ)^p / 2^b
  have hr : r < 1 := (div_lt_one (by positivity)).mpr
    (Real.rpow_lt_rpow_of_exponent_lt (by norm_num) hb)
  let F (j : ℕ) (x) := (2:ℝ)^p * ((2:ℝ)^p)^j * (g x * bit (P j x))
  have h₁ (j : ℕ) : (𝔼 x ∈ s, F j x) ≤ C * 2^p * r^j := by
    have hh := h (P j) fun _ _ he => by unfold P; rw [ha he]
    have ht := Real.rpow_le_rpow (freq_nonneg s (P j)) (budget_tail hf
      (show (0:ℝ) < 2^j by positivity)) (hp.trans hb).le
    unfold F r
    rw [← mul_expect]
    apply (mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left ht hC))
      (by positivity : 0 ≤ (2:ℝ)^p * ((2:ℝ)^p)^j)).trans
    rw [Real.div_rpow (by norm_num) (by positivity), one_rpow, div_pow,
      show ((2:ℝ)^j)^b = ((2:ℝ)^b)^j by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num), mul_comm,
          Real.rpow_mul (by norm_num), Real.rpow_natCast]]
    exact le_of_eq (by ring)
  obtain ⟨x, _, hx⟩ := exists_max_image s f hs
  obtain ⟨m, hm⟩ := pow_unbounded_of_one_lt (f x) (by norm_num : (1:ℝ) < 2)
  have h₂ (y) (hy : y ∈ s) : g y * f y^p ≤ g y + ∑ j ∈ range m, F j y := by
    refine (mul_le_mul_of_nonneg_left (level_bound hp.le (hf.nn _ hy) m
      ((hx _ hy).trans hm.le)) (hw _ hy)).trans ?_
    rw [mul_add, mul_one, mul_sum]
    exact le_of_eq (congrArg (g y + ·) (sum_congr rfl fun _ _ => by unfold F P; ring))
  apply (expect_le_expect h₂).trans
  rw [expect_add_distrib, expect_sum_comm]
  apply (add_le_add h₀ (sum_le_sum fun j _ => h₁ j)).trans
  rw [← mul_sum, seriesBound, mul_add, mul_one, ← mul_assoc]
  exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left
    (geo_upper (by unfold r; positivity) hr _) (by positivity))

end

/-! ## A local inequality for a pair of partitions -/

section
variable {α β γ : Type}

open Real
variable {s u : Finset α} {f g h : α → ℝ} {p b C K : ℝ}

variable {A : α → β} {B : α → γ} {x : α}

def Mixing (s : Finset α) (A : α → β) (B : α → γ) (b K : ℝ) : Prop :=
  ∀ P Q : α → Prop, Finer A P → Finer B Q →
    freq s (fun x => P x ∧ Q x) ≤ K * (freq s P)^b * (freq s Q)^b

noncomputable def localBound (p b K : ℝ) := K * seriesBound p b * seriesBound p b

theorem localBound_ge (hp : p < b) (hK : 1 ≤ K) : 1 ≤ localBound p b K :=
  one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hK (seriesBound_ge hp))
    (seriesBound_ge hp)

theorem Mixing.test (hm : Mixing s A B b K) (hs : s.Nonempty)
    (hp : 0 < p) (hb : p < b) (hK : 1 ≤ K) (hf : Budget s f) (ha : Finer A f)
    (hg : Budget s g) (hc : Finer B g) :
    (𝔼 x ∈ s, f x^p * g x^p) ≤ localBound p b K := by
  have ht := (zero_le_one.trans (seriesBound_ge hb))
  refine levels hs hp hb (mul_nonneg (zero_le_one.trans hK) ht)
    (fun x hx => rpow_nonneg (hf.nn x hx) _) ?_ hg hc
  intro Q hQ
  have hu := mul_nonneg (zero_le_one.trans hK) (rpow_nonneg (freq_nonneg s Q) b)
  have h : ∀ P : α → Prop, Finer A P →
      (𝔼 x ∈ s, bit (Q x) * bit (P x)) ≤ K * (freq s Q)^b * (freq s P)^b := by
    intro P hP
    simpa only [freq, bit_and, mul_comm, mul_left_comm, mul_assoc] using hm P Q hP hQ
  have he := levels hs hp hb hu (fun x _ => bit_nonneg (Q x)) h hf ha
  simpa only [mul_comm, mul_left_comm, mul_assoc] using he

theorem below_dual (hp : 0 < p) (hp' : p < 1) (hC : 0 ≤ C)
    (hf : ∀ x ∈ s, 0 ≤ f x) (ha : Finer A f)
    (h : ∀ g, Budget s g → Finer A g → (𝔼 x ∈ s, f x * g x^p) ≤ C) :
    ∃ g, Budget s g ∧ ∀ x ∈ s, f x ≤ C * g x^(1-p) := by
  let u (x) := (f x) ^ ((1-p)⁻¹)
  let U := 𝔼 x ∈ s, u x
  have hu (x) (hx : x ∈ s) : 0 ≤ u x := rpow_nonneg (hf x hx) _
  have hU : 0 ≤ U := expect_nonneg hu
  have hq : 0 < 1-p := by linarith
  have he (x) (hx : x ∈ s) : u x^(1-p) = f x := by
    unfold u
    rw [← rpow_mul (hf _ hx), inv_mul_cancel₀ hq.ne', rpow_one]
  let g (x) := u x/U
  obtain ⟨hg, heq⟩ := normalize hu
  have ht : U ≤ U^p * C := by
    apply le_trans _ (mul_le_mul_of_nonneg_left (h g hg (fun x y hxy => by
      unfold g u; rw [ha hxy])) (rpow_nonneg hU p))
    rw [mul_expect]
    refine le_of_eq (expect_congr rfl fun x hx => ?_)
    calc
      u x = u x^(1-p) * u x^p := by
        rw [← rpow_add_of_nonneg (hu x hx) hq.le hp.le, sub_add_cancel, rpow_one]
      _ = _ := by
        rw [he x hx, show u x^p = U^p * g x^p by
          exact (congrArg (· ^ p) (heq x hx)).trans (mul_rpow hU (hg.nn x hx))]
        ring
  have hv : U^(1-p) ≤ C := by
    rcases hU.eq_or_lt with hz|hh
    · rw [← hz, zero_rpow hq.ne']; exact hC
    apply le_of_mul_le_mul_left _ (rpow_pos_of_pos hh p)
    rw [← rpow_add hh, show p + (1-p) = 1 by ring, rpow_one]
    exact ht
  refine ⟨g, hg, fun x hx => ?_⟩
  calc
    _ = U^(1-p) * g x^(1-p) :=
      ((he x hx).symm.trans (congrArg (· ^ (1-p)) (heq x hx))).trans (mul_rpow hU (hg.nn x hx))
    _ ≤ _ := mul_le_mul_of_nonneg_right hv (rpow_nonneg (hg.nn x hx) _)

end

/-! ## The local gain in reciprocal exponents -/

section
variable {α β γ : Type}

open Real
variable {s u : Finset α} {f g h : α → ℝ} {p b K : ℝ}

variable {A : α → β} {B : α → γ} {x : α}

theorem finer_avg (s : Finset α) (A : α → β) (f : α → ℝ) : Finer A (avg s A f) :=
  fun _ _ h => by simp only [avg, fib, h]

theorem Finer.power (h : Finer A f) (p : ℝ) : Finer A (fun x => (f x)^p) :=
  fun _ _ he => congrArg (· ^ p) (h he)

theorem Finer.fixed (h : Finer A f) (hx : x ∈ s) : avg s A f x = f x :=
  mean_const ⟨x, self_mem_fib _ hx⟩ fun _ hy => h (mem_bucket.mp hy).2

theorem Mixing.local_gain (hm : Mixing s A B b K) (hs : s.Nonempty)
    (hp : 1/2 < p) (hb : p < b) (hb' : b ≤ 1) (hK : 1 ≤ K)
    (hf : ∀ x ∈ s, 0 ≤ f x) (ha : Finer B f) :
    ∃ g : α → ℝ, (∀ x ∈ s, 0 ≤ g x) ∧ (𝔼 x ∈ s, g x) ≤ (𝔼 x ∈ s, f x) ∧
    ∀ x ∈ s, avg s A (fun y => f y^p) x ≤
      localBound p b K * (𝔼 y ∈ s, f y)^(p-(1-p)) * g x^(1-p) := by
  have hp' : 0 < p := by linarith
  have hq : 0 ≤ 1-p := by linarith
  have hc := zero_le_one.trans (localBound_ge hb hK)
  obtain ⟨hF, hf'⟩ := normalize hf
  let u := 𝔼 x ∈ s, f x
  have hu : 0 ≤ u := expect_nonneg hf
  let F (x) := f x/u
  have hbF : Finer B F := fun _ _ he => congrArg (· / u) (ha he)
  let W (x) := F x^p
  let V := avg s A W
  have hv (x) (_ : x ∈ s) : 0 ≤ V x :=
    avg_nn A (fun y hy => rpow_nonneg (hF.nn y hy) _) _
  have ht (g) (hg : Budget s g) (ha' : Finer A g) :
      (𝔼 x ∈ s, V x * (g x)^p) ≤ localBound p b K := by
    unfold V
    rw [← avg_inner]
    calc
      _ = 𝔼 x ∈ s, g x^p * F x^p := expect_congr rfl (fun x hx => by
        rw [(ha'.power p).fixed hx, mul_comm])
      _ ≤ _ := hm.test hs hp' hb hK hg ha' hF hbF
  obtain ⟨g', hg', he⟩ := below_dual hp' (hb.trans_le hb') hc hv (finer_avg _ _ _) ht
  refine ⟨fun x => u*g' x, fun x hx => mul_nonneg hu (hg'.nn x hx), ?_, fun x hx => ?_⟩
  · rw [← mul_expect]; exact mul_le_of_le_one_right hu hg'.bound
  have eq : avg s A (fun y => f y^p) x = u^p * V x := by
    unfold V avg
    rw [mul_expect]
    refine expect_congr rfl fun y hy => ?_
    have hys := (mem_bucket.mp hy).1
    exact (congrArg (· ^ p) (hf' y hys)).trans (mul_rpow hu (hF.nn y hys))
  rw [eq, mul_rpow hu (hg'.nn _ hx)]
  refine (mul_le_mul_of_nonneg_left (he _ hx) (rpow_nonneg hu _)).trans_eq ?_
  have hz : u^(p-(1-p)) * u^(1-p) = u^p := by
    rw [← rpow_add_of_nonneg hu (by linarith : 0 ≤ p-(1-p)) hq, sub_add_cancel]
  change _ = localBound p b K * u^(p-(1-p)) * _
  calc
    _ = localBound p b K * (u^(p-(1-p)) * u^(1-p)) * g' x^(1-p) := by rw [hz]; ring
    _ = _ := by ring

end

/-! ## Combining estimates on a partition -/

section
variable {α γ : Type}

open Real
variable {s : Finset α} {f g h : α → ℝ} {p q C K : ℝ}

variable {B : α → γ} {x : α}

variable {R S : List (Tag α)}

theorem improves_empty (S : List (Tag α)) (p q K : ℝ) :
    Improves ∅ S p q K := fun f h => ⟨f, h, le_rfl, by simp⟩

theorem glue_improves (h : ∀ v ∈ vals s B, Improves (bucket s B v) R p q C)
    (hl : ∀ D ∈ R, Finer D B) (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∃ g : α → ℝ, (∀ x ∈ s, 0 ≤ g x) ∧ (𝔼 x ∈ s, g x) ≤ (𝔼 x ∈ s, f x) ∧
      ∀ x ∈ s, walk s R (fun y => f y^p) x ≤ C * (avg s B f x)^(p-q) * g x^q := by
  have h' (v) : Improves (bucket s B v) R p q C := by
    by_cases hv : v ∈ vals s B
    · exact h v hv
    have hz : bucket s B v = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun x hx => hv (mem_vals.mpr ⟨x, mem_bucket.mp hx⟩)
    rw [hz]; exact improves_empty _ _ _ _
  choose G hG hG' ht using fun v => h' v f (fun x hx => hf x (mem_bucket.mp hx).1)
  refine ⟨fun x => G (B x) x, fun x hx => hG _ _ (self_mem_fib _ hx), ?_, fun x hx => ?_⟩
  · rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
    apply div_le_div_of_nonneg_right _ (by positivity)
    apply sum_by_le B
    intro v hv
    have he := hG' v
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card] at he
    have hp : (0:ℝ) < (bucket s B v).card :=
      Nat.cast_pos.mpr (card_pos.mpr (bucket_nonempty hv))
    apply le_trans _ ((div_le_div_iff_of_pos_right hp).mp he)
    exact le_of_eq (sum_congr rfl fun x h => by rw [(mem_bucket.mp h).2])
  rw [← walk_local hl x (self_mem_fib B hx)]
  exact ht _ _ (self_mem_fib B hx)

noncomputable def stepExponent (p q : ℝ) := (1-p)*((p-q)/p) + q

theorem stepExponent_lt (hp : 1/2 < p) (hq : q < p) : stepExponent p q < p := by
  have hp' : 0 < p := by linarith
  rw [stepExponent, ← lt_sub_iff_add_lt, ← mul_div_assoc, div_lt_iff₀ hp']
  nlinarith

theorem stepExponent_pos (hp : 1/2 < p) (hp' : p < 1) (hq : 0 ≤ q) (hq' : q < p) :
    0 < stepExponent p q :=
  add_pos_of_pos_of_nonneg (mul_pos (by linarith) (div_pos (by linarith) (by linarith))) hq

theorem step_bound (hs : s.Nonempty) (hp : 1/2 < p) (hp' : p < 1) (hq : 0 ≤ q) (hq' : q < p)
    (hf : ∀ x ∈ s, 0 ≤ f x) (hg : ∀ x ∈ s, 0 ≤ g x) :
    (𝔼 x ∈ s, f x^(p-q) * g x^q) ≤
      (𝔼 x ∈ s, f x^p)^((p-q)/p) * (𝔼 x ∈ s, g x)^q := by
  have hp₀ : 0 < p := by linarith
  have ht : 0 ≤ (p-q)/p := div_nonneg (by linarith) hp₀.le
  have he : (p-q)/p + q ≤ 1 := by
    rw [← le_sub_iff_add_le, div_le_iff₀ hp₀]; nlinarith
  refine le_trans (le_of_eq ?_) (holder hs (fun x hx => rpow_nonneg (hf x hx) p) hg ht hq he)
  exact expect_congr rfl fun x hx => by rw [← rpow_mul (hf _ hx), mul_div_cancel₀ _ hp₀.ne']

end

/-! ## The gain after one more averaging operator -/

section
variable {α β γ : Type}

open Real
variable {s t u : Finset α} {f g h : α → ℝ} {p q a b C K : ℝ}

variable {B : α → γ} {x : α} {z : β}

variable {R : List (Tag α)}

noncomputable def stepK (p q C K : ℝ) := C * K^((p-q)/p) * (2:ℝ)^(stepExponent p q)

theorem stepK_ge (hp : 0 < p) (hp' : p < 1) (hq : 0 ≤ q) (hq' : q < p)
    (hC : 1 ≤ C) (hK : 1 ≤ K) : 1 ≤ stepK p q C K := by
  have ht := div_nonneg (sub_nonneg.mpr hq'.le) hp.le
  exact one_le_mul_of_one_le_of_one_le
    (one_le_mul_of_one_le_of_one_le hC (one_le_rpow hK ht))
    (one_le_rpow (by norm_num) (add_nonneg (mul_nonneg (sub_nonneg.mpr hp'.le) ht) hq))

theorem step_combine {x y z t : ℝ} (hp : 1/2 < p) (hp' : p < 1)
    (hq : 0 ≤ q) (hq' : q < p) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) (ht : 0 ≤ t)
    (hb : t ≤ K * x^(p-(1-p)) * y^(1-p)) :
    C * (t^((p-q)/p) * z^q) ≤
      stepK p q C K * x^(p-stepExponent p q) * ((y+z)/2)^stepExponent p q := by
  let a := (p-q)/p
  have hp₀ : 0 < p := by linarith
  have ha : 0 ≤ a := div_nonneg (by linarith) hp₀.le
  have ha' : 0 ≤ (1-p)*a := mul_nonneg (by linarith) ha
  have he : (p-(1-p))*a = p-stepExponent p q := by
    unfold stepExponent a
    field_simp; ring
  have hh := rpow_le_rpow ht hb ha
  rw [mul_rpow (mul_nonneg hK (rpow_nonneg hx _)) (rpow_nonneg hy _),
    mul_rpow hK (rpow_nonneg hx _), ← rpow_mul hx, ← rpow_mul hy, he] at hh
  have hs : y^((1-p)*a) * z^q ≤ (2:ℝ)^stepExponent p q * ((y+z)/2)^stepExponent p q := by
    rw [← mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity : 0 ≤ (y+z)/2),
      mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
    change _ ≤ (y+z)^((1-p)*a+q)
    rw [rpow_add_of_nonneg (add_nonneg hy hz) ha' hq]
    exact mul_le_mul (rpow_le_rpow hy (le_add_of_nonneg_right hz) ha')
      (rpow_le_rpow hz (le_add_of_nonneg_left hy) hq) (by positivity) (by positivity)
  apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hh (rpow_nonneg hz q)) hC).trans
  have hu := mul_le_mul_of_nonneg_left hs
    (show 0 ≤ C * K^a * x^(p-stepExponent p q) by positivity)
  unfold stepK
  unfold a at *
  convert hu using 1 <;> ring

theorem prepend_gain {D : Tag α} (hs : s.Nonempty) (hm : Mixing s D B b K)
    (hl : ∀ E ∈ R, Finer E B)
    (h : ∀ v ∈ vals s B, Improves (bucket s B v) R p q C)
    (hp : 1/2 < p) (hb : p < b) (hb' : b ≤ 1) (hK : 1 ≤ K)
    (hq : 0 ≤ q) (hq' : q < p) (hC : 1 ≤ C) :
    Improves s (D :: R) p (stepExponent p q) (stepK p q C (localBound p b K)) := by
  intro f hf
  obtain ⟨g, hg, hg', ht⟩ := glue_improves h hl hf
  have hF (x) (_ : x ∈ s) := avg_nn B hf x
  obtain ⟨u, hu, hu', he⟩ := hm.local_gain hs hp hb hb' hK hF (finer_avg _ _ _)
  rw [avg_stat] at hu'
  simp only [avg_stat] at he
  have hc := zero_le_one.trans hC
  have hK' := zero_le_one.trans (localBound_ge hb hK)
  have hp' := hb.trans_le hb'
  refine ⟨fun x => (u x + avg s D g x)/2, fun x hx =>
    div_nonneg (add_nonneg (hu x hx) (avg_nn D hg x)) (by norm_num), ?_, fun x hx => ?_⟩
  · rw [← expect_div, expect_add_distrib, avg_stat]
    linarith
  rw [walk_cons]
  apply (avg_mono D ht x).trans
  have hs' : (fib s D x).Nonempty := ⟨x, self_mem_fib _ hx⟩
  unfold avg
  simp_rw [mul_assoc C]
  rw [← mul_expect]
  have hh := step_bound hs' hp hp' hq hq'
    (fun _ hy => hF _ (mem_bucket.mp hy).1) (fun _ hy => hg _ (mem_bucket.mp hy).1)
  apply (mul_le_mul_of_nonneg_left hh hc).trans
  exact step_combine hp hp' hq hq' hc hK' (expect_nonneg hf) (hu x hx) (avg_nn _ hg _)
    (avg_nn _ (fun y hy => rpow_nonneg (hF y hy) _) _) (he x hx)

end

/-! ## Nested partitions and the associated resampling walk -/

section
variable {α : Type} {d : ℕ}

open Real
variable {f h : α → ℝ} {p q b C K : ℝ}

namespace Tower
variable [Fintype α]

noncomputable section
structure Layer (α : Type) where
  tag : Tag α
  cell : Tag α
  deriving Fintype
end

variable {P : List (Layer α)} {L : Layer α}

noncomputable def join (A B : Tag α) := canon (fun x => (A x, B x))

@[simp] theorem join_eq {A B : Tag α} {x y : α} :
    join A B x = join A B y ↔ A x = A y ∧ B x = B y := by
  simp [join]

noncomputable def Layer.move (L : Layer α) := join L.tag L.cell

noncomputable def moves (P : List (Layer α)) : List (Tag α) := P.map Layer.move

noncomputable def base : List (Layer α) → Tag α
  | [] => fun x => {x}
  | L :: _ => L.cell

def Nested : List (Layer α) → Prop
  | [] => True
  | L :: P => Finer (base P) L.cell ∧ Nested P

def Effective (b K : ℝ) : List (Layer α) → Prop
  | [] => True
  | L :: P => (∀ x, Mixing (fib univ L.cell x) L.move (base P) b K) ∧ Effective b K P

omit [Fintype α] in
theorem Nested.each (h : Nested P) : ∀ L ∈ P, Finer L.cell (base P) := by
  induction P with
  | nil => simp
  | cons L P ih =>
    rw [Nested] at h
    intro J hJ
    rcases List.mem_cons.mp hJ with rfl|hJ
    · exact fun _ _ he => he
    exact (ih h.2 _ hJ).trans h.1

theorem Nested.fine (h : Nested P) : ∀ A ∈ moves P, Finer A (base P) := by
  intro A ha
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp ha
  exact fun _ _ he => h.each _ hL (join_eq.mp he).2

theorem move_tag (A : Tag α) (h : A ∈ moves P) :
    ∃ B ∈ P.map Layer.tag, Finer A B := by
  obtain ⟨L, hL, rfl⟩ := List.mem_map.mp h
  exact ⟨_, List.mem_map_of_mem hL, fun _ _ he => (join_eq.mp he).1⟩

theorem bucket_fine {A B : Tag α} (h : Finer B A) (x : α)
    {w : Finset α} (hw : w ∈ vals (fib univ A x) B) :
    ∃ y, bucket (fib univ A x) B w = fib univ B y := by
  obtain ⟨y, hy, rfl⟩ := mem_vals.mp hw
  exact ⟨y, h.localize _ (mem_bucket.mp hy).2⟩

omit [Fintype α] in
theorem improve_singleton (x : α) (p : ℝ) :
    Improves {x} [] p 0 1 := by
  intro f hf
  exact ⟨f, hf, le_rfl, by simp⟩

/-- The constants depend only on the number of levels and the parameters
in the rectangle bound. -/
theorem improve_all (d : ℕ) (hp : 1/2 < p) (hb : p < b) (hb' : b ≤ 1) (hK : 1 ≤ K) :
    ∃ q C : ℝ, 0 ≤ q ∧ (0 < d → 0 < q) ∧ q < p ∧ 1 ≤ C ∧
      ∀ {α : Type} [Fintype α] {P : List (Layer α)}, P.length = d →
        Nested P → Effective b K P → ∀ x, Improves (fib univ (base P) x) (moves P) p q C := by
  induction d with
  | zero =>
    refine ⟨0, 1, le_rfl, by simp, by linarith, le_rfl, ?_⟩
    intro α _ P hd _ _ x
    obtain rfl := List.length_eq_zero_iff.mp hd
    have he : fib univ (base ([] : List (Layer α))) x = {x} := by
      ext y
      simp [base, fib]
    rw [he]
    exact improve_singleton x p
  | succ d ih =>
    obtain ⟨q, C, hq, _, hq', hC, hi⟩ := ih
    have hp' := hb.trans_le hb'
    have ht := stepExponent_pos hp hp' hq hq'
    refine ⟨stepExponent p q, stepK p q C (localBound p b K),
      ht.le, fun _ => ht, stepExponent_lt hp hq', stepK_ge (by linarith) hp' hq hq' hC
        (localBound_ge hb hK), ?_⟩
    intro α _ P hd hn he x
    cases P with
    | nil => simp at hd
    | cons L P =>
      rw [Nested] at hn
      rw [Effective] at he
      have hs : (fib univ L.cell x).Nonempty := ⟨x, self_mem_fib _ (mem_univ _)⟩
      apply prepend_gain hs (he.1 x) hn.2.fine _ hp hb hb' hK hq hq' hC
      intro w hw
      obtain ⟨y, hy⟩ := bucket_fine hn.1 x hw
      rw [hy]
      exact hi (by simpa using hd) hn.2 he.2 y

end Tower

end

end
end VC
