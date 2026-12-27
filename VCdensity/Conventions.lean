module

public import VCdensity.DensityRank

/-!
# Finite sets of formulas

A finite family Δ with a common parameter arity is tested against the
same sample. Its full table has |Δ| n entries. Equality tags code the
table by one formula on a sample longer by the fixed factor |Δ|.
This proves equality of the two suprema without an NIP assumption.
-/

open FirstOrder FirstOrder.Language Finset
open scoped ENNReal Classical

namespace VC
@[expose] public section

variable {m n k d : ℕ} {L : Language.{0, 0}} {T : L.Theory}
    {p : Set (L.Formula (Fin m))} {M : Type} [L.Structure M]

noncomputable def jointTraces (p : Set (L.Formula (Fin m)))
    (Δ : Fin d → L.Formula (Fin m ⊕ Fin k)) (b : Fin n → Fin k → M) :=
  (univ : Finset (Finset (Fin d × Fin n))).filter fun u =>
    ∃ x : Fin m → M, Realizes p x ∧ ∀ i j, (i, j) ∈ u ↔ Holds (Δ i) x (b j)

def jointGrowth (T : L.Theory) (p : Set (L.Formula (Fin m)))
    (Δ : Fin d → L.Formula (Fin m ⊕ Fin k)) (e : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ (N : T.ModelType.{0, 0, 0}) (b : Fin n → Fin k → N),
      ((jointTraces p Δ b).card : ℝ) ≤ C * (n : ℝ) ^ e

noncomputable def jointDensity (T : L.Theory) (p : Set (L.Formula (Fin m))) : ℝ≥0∞ :=
  ⨆ (d : ℕ) (k : ℕ) (Δ : Fin d → L.Formula (Fin m ⊕ Fin k)),
    ⨅ (e : ℝ) (_ : 0 ≤ e) (_ : jointGrowth T p Δ e), ENNReal.ofReal e

theorem joint_coding (Δ : Fin d → L.Formula (Fin m ⊕ Fin k)) :
    ∃ (a : ℕ) (θ : L.Formula (Fin m ⊕ Fin a)), ∀ e : ℝ, 0 ≤ e →
      Growth T p θ e → jointGrowth T p Δ e := by
  obtain ⟨a, θ, ht⟩ := tag (l := fun _ : Fin d => k) Δ
  refine ⟨a, θ, ?_⟩
  rintro e he ⟨C, hC, h⟩
  refine ⟨max 1 (C * (d : ℝ) ^ e), lt_max_of_lt_left zero_lt_one, fun n hn N b => ?_⟩
  have small (hu : (jointTraces p Δ b).card ≤ 1) :
      ((jointTraces p Δ b).card : ℝ) ≤ max 1 (C * (d : ℝ) ^ e) * (n : ℝ) ^ e :=
    (show ((jointTraces p Δ b).card : ℝ) ≤ 1 by exact_mod_cast hu).trans
      (one_le_mul_of_one_le_of_one_le (le_max_left _ _)
        (Real.one_le_rpow (by exact_mod_cast hn) he))
  rcases d.eq_zero_or_pos with rfl | hd
  · apply small
    exact card_le_one.mpr fun _ _ _ _ => Subsingleton.elim _ _
  cases subsingleton_or_nontrivial N with
  | inl hs =>
    apply small
    apply card_le_one.mpr
    intro s hs' t ht'
    obtain ⟨x, _, hx⟩ := (mem_filter.mp hs').2
    obtain ⟨y, _, hy⟩ := (mem_filter.mp ht').2
    rw [Subsingleton.elim x y] at hx
    exact Finset.ext fun z => (hx z.1 z.2).trans (hy z.1 z.2).symm
  | inr hu =>
    let f := (finProdFinEquiv : Fin d × Fin n ≃ Fin (d * n))
    choose z hz using fun w : Fin d × Fin n => ht N w.1 (b w.2)
    let code (s : Finset (Fin d × Fin n)) := univ.filter fun l => f.symm l ∈ s
    have hle : (jointTraces p Δ b).card ≤ (traces p θ (z ∘ f.symm)).card := by
      apply card_le_card_of_injOn code
      · intro s hs
        obtain ⟨x, hx, hh⟩ := (mem_filter.mp hs).2
        exact mem_traces.mpr ⟨x, hx, fun l =>
          (mem_filter.trans (and_iff_right (mem_univ _))).trans
            ((hh (f.symm l).1 (f.symm l).2).trans (hz (f.symm l) x).symm)⟩
      intro s _ t _ hst
      exact Finset.ext fun w => by
        simpa only [code, mem_filter, mem_univ, true_and, Equiv.symm_apply_apply] using
          (show f w ∈ code s ↔ f w ∈ code t by rw [hst])
    apply ((Nat.cast_le.mpr hle).trans (h _ (Nat.mul_pos hd hn) N _)).trans
    rw [Nat.cast_mul, Real.mul_rpow (by positivity) (by positivity), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity)

theorem joint_singleton {φ : L.Formula (Fin m ⊕ Fin k)} {e : ℝ}
    (h : jointGrowth T p (fun _ : Fin 1 => φ) e) : Growth T p φ e := by
  obtain ⟨C, hC, hs⟩ := h
  refine ⟨C, hC, fun n hn N b => le_trans ?_ (hs n hn N b)⟩
  let code (s : Finset (Fin n)) := (univ : Finset (Fin 1 × Fin n)).filter fun l => l.2 ∈ s
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn code
  · intro s h
    obtain ⟨x, hx, hh⟩ := mem_traces.mp h
    exact mem_filter.mpr ⟨mem_univ _, x, hx,
      fun i j => (mem_filter.trans (and_iff_right (mem_univ _))).trans (hh j)⟩
  intro s _ t _ he
  exact Finset.ext fun j => by
    simpa only [code, mem_filter, mem_univ, true_and] using
      (show (0, j) ∈ code s ↔ (0, j) ∈ code t by rw [he])

theorem jointDensity_eq (T : L.Theory) (p : Set (L.Formula (Fin m))) :
    jointDensity T p = density T p := by
  refine le_antisymm (iSup_le fun d => iSup_le fun k => iSup_le fun Δ => ?_)
    (iSup_le fun k => iSup_le fun φ => ?_)
  · obtain ⟨a, θ, ht⟩ := joint_coding (T := T) (p := p) Δ
    refine le_trans ?_ (dualDensity_le T p θ)
    refine le_iInf fun e => le_iInf fun he => le_iInf fun hg => ?_
    exact iInf_le_of_le e (iInf_le_of_le he (iInf_le_of_le (ht e he hg) le_rfl))
  · refine le_iSup_of_le 1 (le_iSup_of_le k (le_iSup_of_le (fun _ => φ) ?_))
    exact le_iInf fun _ => le_iInf fun he => le_iInf fun h => (joint_singleton h).bound he


/-! ## The VC-density function with m parameter variables

Here a parameter y picks out a set of points. Count its possible
intersections with n sample points. This reverses the roles of the
tuples in the dual convention of `density`.
-/

noncomputable def primalTraces (φ : L.Formula (Fin k ⊕ Fin m))
    (b : Fin n → Fin k → M) : Finset (Finset (Fin n)) :=
  univ.filter fun u => ∃ y : Fin m → M, ∀ j, j ∈ u ↔ Holds φ (b j) y

def primalGrowth (T : L.Theory) (φ : L.Formula (Fin k ⊕ Fin m)) (e : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ (N : T.ModelType.{0, 0, 0}) (b : Fin n → Fin k → N),
      ((primalTraces φ b).card : ℝ) ≤ C * (n : ℝ) ^ e

noncomputable def vcFunction (T : L.Theory) (m : ℕ) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (φ : L.Formula (Fin k ⊕ Fin m)),
    ⨅ (e : ℝ) (_ : 0 ≤ e) (_ : primalGrowth T φ e), ENNReal.ofReal e

theorem holds_swap (φ : L.Formula (Fin k ⊕ Fin m)) (a : Fin k → M) (b : Fin m → M) :
    Holds (φ.relabel Sum.swap) b a ↔ Holds φ a b := by
  rw [Holds, Formula.realize_relabel, Holds]
  have he : Sum.elim b a ∘ Sum.swap = Sum.elim a b := by
    funext i
    cases i <;> rfl
  rw [he]

theorem primal_eq_traces (φ : L.Formula (Fin k ⊕ Fin m)) (b : Fin n → Fin k → M) :
    primalTraces φ b = traces ∅ (φ.relabel Sum.swap) b := by
  ext s
  simp [primalTraces, mem_traces, Realizes, holds_swap]

theorem primal_swap (φ : L.Formula (Fin m ⊕ Fin k)) (b : Fin n → Fin k → M) :
    primalTraces (φ.relabel Sum.swap) b = traces ∅ φ b := by
  ext s
  simp [primalTraces, mem_traces, Realizes, holds_swap]

theorem vcFunction_eq (T : L.Theory) (m : ℕ) :
    vcFunction T m = density T (∅ : Set (L.Formula (Fin m))) := by
  unfold vcFunction density dualDensity
  refine le_antisymm (iSup_le fun k => iSup_le fun φ => ?_) (iSup_le fun k => iSup_le fun φ => ?_)
  · refine le_iSup_of_le k (le_iSup_of_le (φ.relabel Sum.swap) ?_)
    simp only [primalGrowth, primal_eq_traces, Growth, le_refl]
  · refine le_iSup_of_le k (le_iSup_of_le (φ.relabel Sum.swap) ?_)
    simp only [primalGrowth, primal_swap, Growth, le_refl]

theorem density_empty_tuple (T : L.Theory) (p : Set (L.Formula (Fin 0))) : density T p = 0 := by
  apply density_zero
  intro h
  obtain ⟨k, φ, hφ⟩ := h.uniform (by decide)
  obtain ⟨N, b, hb⟩ := hφ 2
  obtain ⟨x, _, hx⟩ := hb (fun _ => 0)
  obtain ⟨y, _, hy⟩ := hb (fun _ => 1)
  rw [Subsingleton.elim x y] at hx
  exact one_ne_zero ((hy 0 0).mp ((hx 0 0).mpr rfl))


/-- The usual VC-density function, including arity zero. -/
theorem vcFunction_of_rank {r : ℕ} (hr : HasRank T (∅ : Set (L.Formula (Fin 1))) r)
    (m : ℕ) : vcFunction T m = ((m*r : ℕ) : ℝ≥0∞) := by
  rw [vcFunction_eq]
  cases m with
  | zero => simp only [density_empty_tuple, zero_mul, Nat.cast_zero]
  | succ m => exact density_of_rank (home_rank hr _ (Nat.succ_pos _))

/-- In the extended nonnegative reals the entire function is determined
by its value at one, even when the latter value is infinite. -/
theorem vcFunction_linear (T : L.Theory) (m : ℕ) :
    vcFunction T m = (m : ℝ≥0∞) * vcFunction T 1 := by
  rcases m.eq_zero_or_pos with rfl|hm
  · rw [vcFunction_eq, density_empty_tuple, Nat.cast_zero, zero_mul]
  let p := (∅ : Set (L.Formula (Fin 1)))
  by_cases h : ∀ r, Depth T p r
  · rw [vcFunction_eq, vcFunction_eq T 1, density_top_of_unbounded_depth h,
      ENNReal.mul_top (by exact_mod_cast hm.ne')]
    apply density_top_of_unbounded_depth
    intro r
    exact ((h r).unary_copies m).mono (Nat.le_mul_of_pos_left r hm)
  have e := not_forall.mp h
  have he := Nat.find_spec e
  cases heq : Nat.find e with
  | zero =>
    rw [heq] at he
    have h0 (d : ℕ) : vcFunction T d = 0 := by
      rw [vcFunction_eq]
      apply density_zero
      intro hd
      obtain ⟨N, _, _⟩ := hd.realized
      exact he (depth_zero_iff.mpr ⟨N, fun _ => Classical.arbitrary N, by simp [p, Realizes]⟩)
    rw [h0, h0, mul_zero]
  | succ r =>
    rw [heq] at he
    have hr : HasRank T p r :=
      ⟨not_not.mp (Nat.find_min e (show r < Nat.find e by omega)), he⟩
    rw [vcFunction_of_rank hr, vcFunction_of_rank hr, one_mul, Nat.cast_mul]


/-! ## Bounds at integer exponents -/

/-- A separate big-O constant is allowed for each formula. -/
def IntegerBound (T : L.Theory) (p : Set (L.Formula (Fin m))) (d : ℕ) : Prop :=
  ∀ (k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k)), Growth T p φ d

theorem IntegerBound.density_le (h : IntegerBound T p d) : density T p ≤ d := by
  refine iSup_le fun k => iSup_le fun φ => ?_
  simpa only [ENNReal.ofReal_natCast] using (h k φ).bound (Nat.cast_nonneg d)

theorem integerBound_succ (h : density T p ≤ (d : ℝ≥0∞)) : IntegerBound T p (d + 1) := by
  intro k φ
  simpa only [Nat.cast_add, Nat.cast_one] using density_le_iff.mp h k φ 1 zero_lt_one

/-- For a finite-rank type the least integer exponent is the rank
or its successor. This statement leaves the endpoint open for each p. -/
theorem least_integer_bound (h : HasRank T p d) :
    ∃ e : ℕ, IsLeast {a | IntegerBound T p a} e ∧ (e = d ∨ e = d + 1) := by
  have le {a : ℕ} (ha : IntegerBound T p a) : d ≤ a :=
    Nat.cast_le.mp ((density_of_rank h).symm.le.trans ha.density_le)
  by_cases hd : IntegerBound T p d
  · exact ⟨d, ⟨hd, fun _ ha => le ha⟩, .inl rfl⟩
  refine ⟨d+1, ⟨integerBound_succ (density_of_rank h).le, ?_⟩, .inr rfl⟩
  intro a ha
  exact lt_of_le_of_ne (le ha) (fun he => hd (he.symm ▸ ha))

/-- Even an integer exponent bound in one variable gives numerical
bounds in every arity. No dependence on the arity of the samples enters. -/
theorem IntegerBound.powers (h : IntegerBound T (∅ : Set (L.Formula (Fin 1))) d)
    (m : ℕ) : vcFunction T m ≤ ((m*d : ℕ) : ℝ≥0∞) := by
  rw [vcFunction_linear, vcFunction_eq T 1, Nat.cast_mul]
  exact mul_le_mul_right h.density_le _

/-- A uniform integer exponent for the unary formulas thus gives an
actual big-O bound at exponent md + 1 in m variables. -/
theorem IntegerBound.arity (h : IntegerBound T (∅ : Set (L.Formula (Fin 1))) d)
    (m : ℕ) : IntegerBound T (∅ : Set (L.Formula (Fin m))) (m*d+1) := by
  apply integerBound_succ
  rw [← vcFunction_eq]
  exact h.powers m

end
end VC
