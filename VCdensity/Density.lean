module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import VCdensity.Patterns

/-! # Growth estimates and the lower bound -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter

/-! ## Numerical bounds

The endpoint is never assumed in passing from upper bounds at all
strictly larger exponents to the infimum. The lower bound is witnessed
by one formula with a polynomial lower bound on a sequence of samples.
-/

section

open scoped ENNReal

variable {L : Language.{0, 0}} {m k r d : ℕ} {T : L.Theory} {p : Set (L.Formula (Fin m))}
    {φ : L.Formula (Fin m ⊕ Fin k)} {e e' : ℝ}

theorem Growth.mono (h : Growth T p φ e) (he : e ≤ e') : Growth T p φ e' := by
  obtain ⟨C, hc, h⟩ := h
  refine ⟨C, hc, fun n hn M b => (h n hn M b).trans ?_⟩
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn) he) hc.le

theorem Growth.bound (h : Growth T p φ e) (he : 0 ≤ e) :
    dualDensity T p φ ≤ ENNReal.ofReal e :=
  iInf_le_of_le e (iInf_le_of_le he (iInf_le_of_le h le_rfl))

theorem dualDensity_le (T : L.Theory) (p : Set (L.Formula (Fin m)))
    (φ : L.Formula (Fin m ⊕ Fin k)) : dualDensity T p φ ≤ density T p :=
  le_iSup_of_le k (le_iSup_of_le φ le_rfl)

theorem growth_of_dualDensity_lt (h : dualDensity T p φ < ENNReal.ofReal e) (he : 0 < e) :
    Growth T p φ e := by
  unfold dualDensity at h
  simp only [iInf_lt_iff] at h
  obtain ⟨a, _, ha, h'⟩ := h
  exact ha.mono ((ENNReal.ofReal_lt_ofReal_iff he).mp h').le

/-- Equivalence with the epsilon formulation, including when r = 0. -/
theorem density_le_iff :
    density T p ≤ (r : ℝ≥0∞) ↔
      ∀ (k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k)) (ε : ℝ), 0 < ε →
        Growth T p φ ((r : ℝ) + ε) := by
  constructor
  · intro h k φ ε hε
    apply growth_of_dualDensity_lt _ (by positivity)
    apply ((dualDensity_le T p φ).trans h).trans_lt
    rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_lt_ofReal_iff (by positivity)]
    exact lt_add_of_pos_right _ hε
  · intro h
    apply iSup_le
    intro k
    apply iSup_le
    intro φ
    apply ENNReal.le_of_forall_pos_le_add
    intro ε hε _
    have hp : 0 < (ε : ℝ) := hε
    have hb := (h k φ ε hp).bound (by positivity)
    simpa only [ENNReal.ofReal_add (Nat.cast_nonneg r) hp.le, ENNReal.ofReal_natCast,
      ENNReal.ofReal_coe_nnreal] using hb

/-- Each particular formula has finite VC-density on a finite-rank type. -/
theorem dualDensity_finite (h : ¬Depth T p r) (φ : L.Formula (Fin m ⊕ Fin k)) :
    dualDensity T p φ < ∞ := by
  obtain ⟨d, hd⟩ := trace_polynomial h φ
  have g : Growth T p φ d := by
    refine ⟨(d:ℝ)+1, by positivity, fun n hn N b => ?_⟩
    rw [Real.rpow_natCast]
    exact_mod_cast hd n hn N b
  exact (g.bound (by positivity)).trans_lt ENNReal.ofReal_lt_top

/-- The fixed formula obtained by tagging rows cannot have a growth
exponent strictly below r. -/
theorem positive_depth_witness (h : Depth T p r) (hr : 0 < r) :
    ∃ (a : ℕ) (θ : L.Formula (Fin m ⊕ Fin a)), (r : ℝ≥0∞) ≤ dualDensity T p θ := by
  obtain ⟨a, θ, hθ⟩ := h.lower hr
  refine ⟨a, θ, le_iInf fun e => le_iInf fun _ => le_iInf fun he => ?_⟩
  rw [← ENNReal.ofReal_natCast]
  apply ENNReal.ofReal_le_ofReal
  by_contra! hlt
  obtain ⟨C, _, hc⟩ := he
  have H : Tendsto (fun n : ℕ => (n : ℝ)^((r:ℝ)-e)) atTop atTop :=
    (tendsto_rpow_atTop (sub_pos.mpr hlt)).comp tendsto_natCast_atTop_atTop
  obtain ⟨n, hn, hn'⟩ := ((eventually_ge_atTop 2).and (H.eventually
    (eventually_gt_atTop (C*(r:ℝ)^e)))).exists
  obtain ⟨N, b, hnb⟩ := hθ n hn
  have hn0 : 0 < n := by omega
  have hnr : 0 < (n:ℝ) := by exact_mod_cast hn0
  have hpow := (show (n:ℝ)^r ≤ ((traces p θ b).card : ℝ) by exact_mod_cast hnb).trans
    (hc (r*n) (Nat.mul_pos hr hn0) N b)
  rw [Nat.cast_mul, Real.mul_rpow (by positivity) hnr.le, ← mul_assoc] at hpow
  change C * (r:ℝ) ^ e < (n:ℝ) ^ ((r:ℝ)-e) at hn'
  rw [Real.rpow_sub hnr, Real.rpow_natCast] at hn'
  exact (not_lt_of_ge hpow) ((lt_div_iff₀ (Real.rpow_pos_of_pos hnr e)).mp hn')

theorem Depth.le_density (h : Depth T p r) : (r : ℝ≥0∞) ≤ density T p := by
  rcases r.eq_zero_or_pos with rfl | hr
  · simp
  obtain ⟨_, θ, hθ⟩ := positive_depth_witness h hr
  exact hθ.trans (dualDensity_le T p θ)

theorem density_top_of_unbounded_depth (h : ∀ r, Depth T p r) : density T p = ∞ := by
  by_contra hne
  obtain ⟨r, hr⟩ := exists_nat_gt (density T p).toReal
  have hle := (h r).le_density
  rw [← ENNReal.ofReal_natCast, ENNReal.ofReal_le_iff_le_toReal hne] at hle
  exact hr.not_ge hle

theorem density_zero (h : ¬Depth T p 1) : density T p = 0 := by
  obtain ⟨C, hc⟩ := bounded_of_not_depth_one h
  apply le_antisymm _ bot_le
  apply iSup_le
  intro k
  apply iSup_le
  intro φ
  have g : Growth T p φ 0 := by
    refine ⟨(C:ℝ)+1, by positivity, fun n hn M b => ?_⟩
    rw [Real.rpow_zero, mul_one]
    exact (show ((traces p φ b).card : ℝ) ≤ (C:ℝ) by exact_mod_cast hc k φ n M b).trans
      (le_add_of_nonneg_right zero_le_one)
  simpa using g.bound le_rfl

theorem home_lower (h : Depth T (∅ : Set (L.Formula (Fin 1))) r) (m : ℕ) :
    ((m*r : ℕ) : ℝ≥0∞) ≤ density T (∅ : Set (L.Formula (Fin m))) :=
  (h.unary_copies m).le_density

end

end
end VC
