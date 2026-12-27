module

public import VCdensity.Finite.Averages
public import VCdensity.Patterns

/-! # Uniform approximation from polynomial trace growth -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Exponential estimates for independent swaps -/

section
variable {α ι : Type} {n : ℕ}

open Real

theorem exp_mean_le [Fintype α] [Nonempty α] (f : α → ℝ) :
    exp (𝔼 i, f i) ≤ 𝔼 i, exp (f i) := by
  let c := 𝔼 i, f i
  have h (i) : exp c * (f i - c + 1) ≤ exp (f i) := by
    have he := mul_le_mul_of_nonneg_left (add_one_le_exp (f i - c)) (exp_pos c).le
    rwa [← exp_add, add_sub_cancel] at he
  have he := expect_le_expect (s := univ) (fun i _ => h i)
  rw [← mul_expect, expect_add_distrib, expect_sub_distrib, Fintype.expect_const,
    Fintype.expect_const, show (𝔼 i, f i) = c from rfl, sub_self, zero_add, mul_one] at he
  exact he

def signed (z : Bool) (x : ℝ) := if z then x else -x

theorem exp_signed_le {t x : ℝ} (ht : |t| ≤ 1) (hx : |x| ≤ 1) :
    (𝔼 z : Bool, exp (t * signed z x)) ≤ exp (t^2) := by
  have hp : |t*x| ≤ |t| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  have h₁ := le_trans (le_abs_self _) (abs_exp_sub_one_sub_id_le (hp.trans ht))
  have h₂ := le_trans (le_abs_self _) (abs_exp_sub_one_sub_id_le
    (show |-(t*x)| ≤ 1 by rw [abs_neg]; exact hp.trans ht))
  have h₃ : (t*x)^2 ≤ t^2 := sq_le_sq.mpr hp
  rw [Fintype.expect_eq_sum_div_card, Fintype.sum_bool, Fintype.card_bool]
  simp only [signed, ite_true, Bool.false_eq_true, ite_false, mul_neg, Nat.cast_ofNat]
  linarith [add_one_le_exp (t^2)]

theorem exp_sum_sign {t : ℝ} (ht : |t| ≤ 1) (f : Fin n → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    (𝔼 z : Fin n → Bool, exp (t * ∑ i, signed (z i) (f i))) ≤ exp (n*t^2) := by
  simp_rw [Finset.mul_sum, exp_sum]
  refine (mean_pi (fun i z => exp (t * signed z (f i)))).le.trans ?_
  have h := prod_le_prod₀ (s := univ)
    (f := fun i => 𝔼 z, exp (t * signed z (f i))) (g := fun _ => exp (t^2))
    (fun _ _ => expect_nonneg fun _ _ => (exp_pos _).le)
    (fun i _ => exp_signed_le ht (hf i))
  rwa [prod_const, card_univ, Fintype.card_fin, ← Real.exp_nat_mul] at h

def toss (z : Fin n → Bool) (x y : Fin n → α) (i : Fin n) := if z i then x i else y i

def switchSamples (α : Type) (z : Fin n → Bool) :
    Equiv.Perm ((Fin n → α) × (Fin n → α)) :=
  let f (p : (Fin n → α) × (Fin n → α)) := (toss z p.1 p.2, toss z p.2 p.1)
  have h : Function.Involutive f := by
    rintro ⟨x, y⟩
    apply Prod.ext <;> funext i <;> simp only [f, toss] <;> split <;> rfl
  ⟨f, f, h, h⟩

theorem avg_switch [Fintype α] (f : (Fin n → α) → (Fin n → α) → ℝ) :
    (𝔼 x, 𝔼 y, f x y) =
    𝔼 x, 𝔼 y, 𝔼 z : Fin n → Bool, f (toss z x y) (toss z y x) := by
  have h (z : Fin n → Bool) :
      (𝔼 x, 𝔼 y, f x y) = 𝔼 x, 𝔼 y, f (toss z x y) (toss z y x) := by
    rw [← mean_prod, ← mean_prod]
    symm
    exact Fintype.expect_equiv (switchSamples α z) _ _ (fun _ => rfl)
  rw [← Fintype.expect_const (ι := Fin n → Bool) (𝔼 x, 𝔼 y, f x y)]
  calc
    _ = 𝔼 z : Fin n → Bool, 𝔼 x, 𝔼 y, f (toss z x y) (toss z y x) :=
      expect_congr rfl fun z _ => h z
    _ = _ := by
      rw [expect_comm]
      exact expect_congr rfl fun _ _ => expect_comm _ _ _

end

/-! ## Polynomially many truth vectors on a list -/

section
variable {α β γ ι : Type} {n d r : ℕ}

def Cutoff (R : α → β → Prop) (d : ℕ) : Prop :=
  ∀ x : Fin d → α, ¬ ∀ p : Fin d → Prop, ∃ y, ∀ i, R (x i) y ↔ p i

def Charts (R : α → β → Prop) (d : ℕ) : Prop :=
  ∀ ⦃n : ℕ⦄, 0 < n → ∀ x : Fin n → α, ∃ F : Finset (Fin n → Prop),
    F.card ≤ (2*n)^d ∧ ∀ y, (fun i => R (x i) y) ∈ F

variable {R : α → β → Prop}

theorem Cutoff.pull (h : Cutoff R d) (f : γ → α) (g : ι → β) :
    Cutoff (fun x y => R (f x) (g y)) d := by
  intro x he
  apply h (f ∘ x)
  intro p
  obtain ⟨y, hy⟩ := he p
  exact ⟨g y, hy⟩

theorem Cutoff.charts (h : Cutoff R d) : Charts R d := by
  intro n hn x
  let A := univ.filter fun s : Finset (Fin n) => ∃ y, ∀ i, i ∈ s ↔ R (x i) y
  have hu : A.vcDim ≤ d := by
    apply Finset.sup_le
    intro s hs
    by_contra! hd
    obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
      (show Fintype.card (Fin d) ≤ s.card by simpa using hd.le)
    apply h (x ∘ e)
    intro p
    let t := s.filter fun j => ∃ i, e i = j ∧ p i
    obtain ⟨u, hu, ht⟩ := (mem_shatterer.mp hs) (filter_subset _ _ : t ⊆ s)
    obtain ⟨y, hy⟩ := (mem_filter.mp hu).2
    refine ⟨y, fun i => ?_⟩
    have hi : e i ∈ s := he ⟨i, rfl⟩
    have hti : e i ∈ t ↔ p i := by simp [t, hi]
    change s ∩ u = t at ht
    rw [← ht, mem_inter, and_iff_right hi] at hti
    exact (hy _).symm.trans hti
  refine ⟨A.image (fun s i => i ∈ s), ?_, fun y => ?_⟩
  · apply card_image_le.trans
    rw [mul_pow]
    exact (sauer hu hn).trans (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := d)))
  let s := univ.filter fun i => R (x i) y
  have hs (i) : i ∈ s ↔ R (x i) y := by simp [s]
  exact mem_image.mpr ⟨s, mem_filter.mpr ⟨mem_univ _, y, hs⟩, funext fun i => propext (hs i)⟩

theorem Charts.pull (h : Charts R d) (f : γ → α) (g : ι → β) :
    Charts (fun x y => R (f x) (g y)) d := by
  intro n hn x
  obtain ⟨s, hs, he⟩ := h hn (f ∘ x)
  exact ⟨s, hs, fun y => he (g y)⟩

theorem Charts.pair {R' : α → γ → Prop} (h : Charts R d) (h' : Charts R' r)
    (f : Prop → Prop → Prop) : Charts (fun x p => f (R x p.1) (R' x p.2) : α → β × γ → Prop) (d+r) := by
  intro n hn x
  obtain ⟨s, hs, he⟩ := h hn x
  obtain ⟨t, ht, he'⟩ := h' hn x
  refine ⟨(s ×ˢ t).image (fun z i => f (z.1 i) (z.2 i)), ?_, fun p => ?_⟩
  · apply card_image_le.trans
    rw [card_product, pow_add]
    exact Nat.mul_le_mul hs ht
  exact mem_image.mpr ⟨(fun i => R (x i) p.1, fun i => R' (x i) p.2), mem_product.mpr ⟨he p.1, he' p.2⟩, rfl⟩

end

/-! ## Symmetrization on a pair of uniform samples -/

section
variable {α β : Type} {n d : ℕ}

open Real

theorem exp_abs_sign {t : ℝ} (ht : |t| ≤ 1) (f : Fin n → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    (𝔼 z : Fin n → Bool, exp (t * |∑ i, signed (z i) (f i)|)) ≤ 2 * exp (n*t^2) := by
  have h (x : ℝ) : exp (t * |x|) ≤ exp (t * x) + exp (-t * x) := by
    rcases le_total 0 x with h|h
    · rw [abs_of_nonneg h]; exact le_add_of_nonneg_right (exp_pos _).le
    rw [abs_of_nonpos h, mul_neg, ← neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le
  apply (expect_le_expect (fun z _ => h (∑ i, signed (z i) (f i)))).trans
  rw [expect_add_distrib, two_mul]
  exact add_le_add (exp_sum_sign ht f hf) (by
    simpa only [neg_sq] using exp_sum_sign (t := -t) (by rwa [abs_neg]) f hf)

noncomputable def err (R : α → β → Prop) (b : β) (x y : Fin n → α) (t : ℝ) :=
  exp (t * |∑ i, (bit (R (x i) b) - bit (R (y i) b))|)

noncomputable def overhead (n d : ℕ) (t : ℝ) :=
  (((2*n)^d : ℕ) : ℝ)^2 * (2 * exp (n*t^2))

variable {R : α → β → Prop} {t : ℝ}

theorem Charts.swaps (h : Charts R d) (hn : 0 < n) (ht : |t| ≤ 1)
    (x y : Fin n → α) (b : (Fin n → α) → β) :
    (𝔼 z : Fin n → Bool, err R (b (toss z x y)) (toss z x y) (toss z y x) t) ≤
      overhead n d t := by
  let P := (Fin n → Prop) × (Fin n → Prop)
  obtain ⟨s, hs, he⟩ := h hn x
  obtain ⟨u, hu, hf⟩ := h hn y
  let f (p : P) (i : Fin n) := bit (p.1 i) - bit (p.2 i)
  let g (z : Fin n → Bool) (p : P) := exp (t * |∑ i, signed (z i) (f p i)|)
  have hg (z : Fin n → Bool) : err R (b (toss z x y)) (toss z x y) (toss z y x) t ≤
      ∑ p ∈ s ×ˢ u, g z p := by
    let a := b (toss z x y)
    let p : P := (fun i => R (x i) a, fun i => R (y i) a)
    have hp : p ∈ s ×ˢ u := mem_product.mpr ⟨he _, hf _⟩
    refine le_trans ?_ (single_le_sum (f := g z) (fun _ _ => (exp_pos _).le) hp)
    apply le_of_eq
    have eq (i : Fin n) : bit (R (toss z x y i) a) - bit (R (toss z y x i) a) =
        signed (z i) (f p i) := by
      unfold signed toss f
      split
      · rfl
      simp only [p, neg_sub]
    exact congrArg (fun q => exp (t * |q|)) (sum_congr rfl (fun i _ => eq i))
  apply (expect_le_expect (fun z _ => hg z)).trans
  rw [expect_sum_comm]
  have hh (p : P) : (𝔼 z, g z p) ≤ 2 * exp (n*t^2) := by
    apply exp_abs_sign ht
    intro i
    exact abs_le.mpr ⟨by unfold f; linarith [bit_nonneg (p.1 i), bit_le (p.2 i)],
      by unfold f; linarith [bit_le (p.1 i), bit_nonneg (p.2 i)]⟩
  apply (sum_le_sum (fun p _ => hh p)).trans
  rw [sum_const, nsmul_eq_mul, card_product, overhead, sq (((2*n)^d : ℕ) : ℝ)]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul hs hu) (by positivity)

end

/-! ## Uniform approximation with a cubic sample bound -/

section
variable {α β : Type} {m n d k : ℕ}

open Real

theorem exp_dominates (k : ℕ) (c : ℝ) :
    ∀ᶠ m : ℕ in atTop, c * (m:ℝ)^k < exp m := by
  have h := (tendsto_exp_div_pow_atTop k).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [h.eventually (eventually_gt_atTop c), eventually_gt_atTop 0] with m hm hp
  exact (lt_div_iff₀ (by positivity : 0 < (m:ℝ)^k)).mp hm

theorem overhead_bound (d : ℕ) :
    ∀ᶠ m : ℕ in atTop, overhead (m^3) d (m:ℝ)⁻¹ <
      exp ((m:ℝ)⁻¹ * ((m^3 : ℕ) * (2/(m:ℝ)))) := by
  filter_upwards [exp_dominates (3*(d*2)) (2*2^(d*2)), eventually_gt_atTop 0] with m hm hp
  have hn : (0:ℝ) < m := by exact_mod_cast hp
  unfold overhead
  push_cast
  rw [show (m:ℝ)⁻¹ * (m^3 * (2/(m:ℝ))) = m + m by field_simp; ring,
    show (m:ℝ)^3 * (m:ℝ)⁻¹^2 = m by field_simp,
    exp_add, ← pow_mul, mul_pow, ← pow_mul]
  linarith only [mul_lt_mul_of_pos_right hm (exp_pos (m:ℝ))]

variable {R : α → β → Prop} [Fintype α] [Nonempty α]

theorem lower_err (R : α → β → Prop) (x : Fin n → α) (b : β) {t : ℝ} (ht : 0 ≤ t) :
    exp (t * (n * |pr (fun i => R (x i) b) - pr (fun a => R a b)|)) ≤
    𝔼 y, err R b x y t := by
  let f (y : Fin n → α) (i : Fin n) := bit (R (x i) b) - bit (R (y i) b)
  have eq : (𝔼 y, ∑ i, f y i) =
      n * (pr (fun i => R (x i) b) - pr (fun a => R a b)) := by
    rw [expect_sum_comm, mul_sub]
    have hi (i : Fin n) : (𝔼 y, f y i) = bit (R (x i) b) - pr (fun a => R a b) := by
      unfold f
      rw [expect_sub_distrib, Fintype.expect_const, mean_eval i (fun a => bit (R a b))]
      rfl
    simp_rw [hi]
    rw [sum_sub_distrib, sum_const, nsmul_eq_mul, card_univ, Fintype.card_fin,
      ← Fintype.card_mul_expect, Fintype.card_fin]
    rfl
  apply le_trans _ (exp_mean_le (fun y => t * |∑ i, f y i|))
  rw [← mul_expect]
  apply exp_le_exp.mpr
  apply mul_le_mul_of_nonneg_left _ ht
  rw [← abs_of_nonneg (Nat.cast_nonneg n : (0:ℝ) ≤ n), ← abs_mul, ← eq]
  exact abs_expect_le _ _

theorem Charts.sample_aux (h : Charts R d) (hn : 0 < n) {t ε : ℝ}
    (ht : 0 ≤ t) (ht' : t ≤ 1) (he : overhead n d t < exp (t * (n * ε))) :
    ∃ x : Fin n → α, ∀ b, |pr (fun i => R (x i) b) - pr (fun a => R a b)| ≤ ε := by
  by_contra! hh
  choose b hb using hh
  apply he.not_ge
  let f (x y : Fin n → α) := err R (b x) x y t
  calc
    _ ≤ 𝔼 x, 𝔼 y, f x y := by
      refine le_expect univ_nonempty fun x _ => le_trans ?_ (lower_err R x (b x) ht)
      exact exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (hb x).le (by positivity)) ht)
    _ ≤ _ := by
      rw [avg_switch f]
      exact expect_le univ_nonempty (fun x _ => expect_le univ_nonempty fun y _ =>
        h.swaps hn (by rwa [abs_of_nonneg ht]) x y b)

theorem Charts.sample (h : Charts R d) (hp : 0 < m)
    (hm : overhead (m^3) d (m:ℝ)⁻¹ < exp ((m:ℝ)⁻¹ * ((m^3 : ℕ) * (2/(m:ℝ))))) :
    ∃ x : Fin (m^3) → α, ∀ b, |pr (fun i => R (x i) b) - pr (fun a => R a b)| ≤ 2/(m:ℝ) :=
  h.sample_aux (by positivity) (by positivity)
    (inv_le_one_of_one_le₀ (by exact_mod_cast hp)) hm

end

/-! ## Sampling for disagreement sets and finite representative lists -/

section
variable {α β : Type} {m d : ℕ}

/-- A length admissible uniformly over all classes of exponent `d`. -/
def Accurate (d m : ℕ) : Prop :=
  0 < m ∧ ∀ {α β : Type} [Fintype α] [Nonempty α] {R : α → β → Prop}, Charts R d →
    ∃ x : Fin (m^3) → α, ∀ b, |pr (fun i => R (x i) b) - pr (fun a => R a b)| ≤ 2/(m:ℝ)

theorem accurate (d : ℕ) : ∀ᶠ m in atTop, Accurate d m := by
  filter_upwards [overhead_bound d, eventually_gt_atTop 0] with m hm hp
  exact ⟨hp, fun h => h.sample hp hm⟩

theorem accurate_const (d : ℕ) : ∃ m, Accurate d m ∧ 2/(m:ℝ) ≤ 1/10 := by
  obtain ⟨m, hm, hp⟩ := ((accurate d).and (eventually_ge_atTop 20)).exists
  have ht : (20:ℝ) ≤ m := by exact_mod_cast hp
  exact ⟨m, hm, (div_le_iff₀ (by linarith : (0:ℝ) < m)).mpr (by linarith)⟩

variable {R : α → β → Prop} [Fintype α] [Nonempty α]

theorem Charts.detect (h : Charts R d) (hm : Accurate (d+d) m) :
    ∃ x : Fin (m^3) → α, ∀ b c, (∀ i, R (x i) b ↔ R (x i) c) →
      pr (fun a => ¬ (R a b ↔ R a c)) ≤ 2/(m:ℝ) := by
  obtain ⟨x, hx⟩ := hm.2 (h.pair h (fun u v => ¬ (u ↔ v)))
  refine ⟨x, fun b c he => ?_⟩
  have hs := hx (b, c)
  have hz : pr (fun i => ¬ (R (x i) b ↔ R (x i) c)) = 0 := by
    simp [pr, freq, he]
  rw [hz, zero_sub, abs_neg] at hs
  exact (le_abs_self _).trans hs

theorem Charts.net [Nonempty β] (h : Charts R d) (hm : Accurate (d+d) m) :
    ∃ g : β → β, ∃ s : Finset β, s.card ≤ (2*m^3)^d ∧
      ∀ b, g b ∈ s ∧ pr (fun a => ¬ (R a b ↔ R a (g b))) ≤ 2/(m:ℝ) := by
  obtain ⟨x, hx⟩ := h.detect hm
  obtain ⟨s, hs, he⟩ := h (show 0 < m^3 from pow_pos hm.1 3) x
  let f (b : β) (i : Fin (m^3)) := R (x i) b
  let g := Function.invFun f
  refine ⟨g ∘ f, s.image g, card_image_le.trans hs, fun b =>
    ⟨mem_image.mpr ⟨_, he b, rfl⟩, hx b _ (fun i => ?_)⟩⟩
  exact Iff.of_eq (congrFun (Function.invFun_eq (show f b ∈ Set.range f from ⟨b, rfl⟩)).symm i)

end

end
end VC
