module

public import VCdensity.Graph.Fans
public import VCdensity.Graph.Volumes

/-! # Uniform lengths for the finite walks -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Walk lengths and sufficient numerical bounds -/

section
variable {α β γ : Type} {m n d k : ℕ}

open Real
variable {t : Finset α} {h : α → ℝ} {p q a b C K : ℝ}

variable {A : α → β} {B : α → γ} {x : α}

variable {R S : List (Tag α)}

variable [Fintype α] [Nonempty α]

variable {l j : ℕ} {L J U ε δ : ℝ}

def warmup (d j : ℕ) := 1 + d*j
def afterSteps (d j l : ℕ) := d*l + warmup d (j+l)

/-- The three costs are separation, single-walk avoidance and adaptive avoidance. -/
def Affordable (n k m : ℕ) (a b K L J U : ℝ) : Prop :=
  ∃ ε δ : ℝ, 0 < ε ∧ 0 ≤ δ ∧
    2*K^2 / √(m:ℝ) ≤ ε ∧
    (k+1:ℝ)*(K * √U * L^a) ≤ δ ∧
    (L^n * δ ≤ ε ∨ K^2 * J^(2*b) * √(δ/ε) ≤ ε) ∧
    (n:ℝ) * ((n:ℝ)*ε + 2*ε) < 1

def Itinerary (D E : α → α → Prop) (A : α → β) (F : (Fin n → β) → α → Prop)
    (k t : ℕ) : Prop :=
  ∃ (e : Fin n → α) (y : α), (∀ i j, i ≠ j → ¬ E (e i) (e j)) ∧
    ∀ i, Arrival D (Route D k (e i)) (F (A ∘ e)) t y

theorem Affordable.go (hc : Affordable n S.length m a b K L J U)
    (G : List (Tag α)) (hg : G.reverse ++ G = R ++ S)
    (h : Improves univ R (1/2) a K)
    (ha : 0 ≤ a) (ha' : a ≤ 1/2) (hK : 0 ≤ K)
    (h' : Improves univ G.reverse (1/2) b K)
    (hb : 0 ≤ b) (hb' : b ≤ 1/2)
    (A : α → β) (B : α → γ) (hf : ∀ x, Finer B (dens G x))
    (hL : ((vals univ A).card:ℝ) ≤ L) (hJ : ((vals univ B).card:ℝ) ≤ J)
    {D : α → α → Prop} (hr : Within D R) (hs : Within D S)
    (E : α → α → Prop) (he : hit (G.reverse ++ G) E ≤ 2*K^2/√(m:ℝ))
    (F : (Fin n → β) → α → Prop) (hF : ∀ e, pr (F e) ≤ U) :
    Itinerary D E A F R.length S.length := by
  obtain ⟨ε, δ, hε, hδ, he', hd, hbnd, hcost⟩ := hc
  have hh := (h'.energy_bound hb hb' hK hf).trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (by positivity) hJ (by positivity)) (sq_nonneg K))
  apply rendezvous hr hs hg h ha ha' hK A F hF E hδ hε _ (he.trans he') _ hcost
  · exact le_trans (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (rpow_le_rpow (by positivity) hL ha)
        (by positivity)) (by positivity)) hd
  rcases hbnd with ht|ht
  · exact (min_le_left _ _).trans ((mul_le_mul_of_nonneg_right (pow_le_pow_left₀
      (by positivity) hL _) hδ).trans (ht.trans (by linarith)))
  exact (min_le_right _ _).trans ((add_le_add le_rfl
    ((mul_le_mul_of_nonneg_right hh (by positivity)).trans ht)).trans (by linarith))

omit [Nonempty α] in
theorem pass_from (h : Improves univ R p q C)
    (hp : 1/2 < p) (hq : 0 < q) (hq' : q < p)
    (hC : 1 ≤ C) (hK : C^(1/(1-q/p)) ≤ K)
    (B : α → γ) (l : ℕ) :
    Improves univ (canon B :: passes R l) (1/2) (rate (q/p) l) K := by
  have h₀ : 0 < p := by linarith
  have h₁ := div_pos hq h₀
  have h₂ := (div_lt_one h₀).mpr hq'
  have h₃ : 0 ≤ K := (rpow_nonneg (zero_le_one.trans hC) _).trans hK
  simpa using ((h.passes_bound hp hq hq' hC l).weaken hK).with_ends
    (rate_pos h₁ l).le (rate_le h₁.le h₂.le l) h₃ [canon B] []

end

/-! ## Explicit slack for the finite walk estimates -/

section
variable {k : ℕ}

open Real
variable {b c s v w ε : ℝ}

noncomputable def resolution (v : ℝ) : ℕ := ⌈exp (v/2)⌉₊

structure Room (v : ℝ) (k : ℕ) (ε : ℝ) : Prop where
  nn : 0 ≤ v
  big : 8 ≤ exp (v/64)
  steps : (k+1:ℝ) ≤ exp (v/64)
  small : exp (-v/64) ≤ ε/2
  tiny : exp (-v/64) ≤ ε * √ε

theorem exp_large {b : ℝ} (hb : 0 < b) (c : ℝ) :
    ∀ᶠ x : ℝ in atTop, c ≤ exp (b*x) := by
  apply (tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)).eventually
  exact eventually_ge_atTop _

theorem exp_small {b : ℝ} (hb : 0 < b) (hc : 0 < c) :
    ∀ᶠ x : ℝ in atTop, exp (-(b*x)) ≤ c := by
  filter_upwards [exp_large hb c⁻¹] with x hx
  rw [exp_neg]
  exact (inv_le_comm₀ (exp_pos _) hc).mpr hx

theorem room_big (k : ℕ) (hε : 0 < ε) : ∀ᶠ v in atTop, Room v k ε := by
  have hp : (0:ℝ) < 1/64 := by norm_num
  filter_upwards [eventually_ge_atTop (0:ℝ), exp_large hp 8, exp_large hp (k+1:ℝ),
    exp_small hp (half_pos hε), exp_small hp (mul_pos hε (sqrt_pos_of_pos hε))]
    with x hx hb hk he he'
  rw [show (1:ℝ)/64 * x = x/64 by ring] at hb hk he he'
  rw [← neg_div] at he he'
  exact ⟨hx, hb, hk, he, he'⟩

theorem resolution_large (k : ℕ) : ∀ᶠ v in atTop, k ≤ resolution v := by
  filter_upwards [exp_large (by norm_num : (0:ℝ) < 1/2) k] with v hv
  rw [show (1:ℝ)/2*v = v/2 by ring] at hv
  exact_mod_cast hv.trans (Nat.le_ceil _)

theorem resolution_upper (hv : 0 ≤ v) : (resolution v:ℝ) ≤ 2*exp (v/2) := by
  apply (Nat.ceil_lt_add_one (exp_pos (v/2)).le).le.trans
  linarith [one_le_exp_iff.mpr (by positivity : 0 ≤ v/2)]

theorem sqrt_power (v : ℝ) : √(exp v) = exp (v/2) := by
  rw [sqrt_eq_rpow, ← exp_mul, show v * (1/2) = v/2 by ring]

theorem Room.improve (h : Room v k ε) (hs : s ≤ v/64) :
    2*exp (s-v) ≤ 1/(2*(resolution v:ℝ)) := by
  have hm : (0:ℝ) < resolution v := (exp_pos _).trans_le (Nat.le_ceil _)
  rw [le_div_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (resolution_upper h.nn) (by norm_num : (0:ℝ) ≤ 2))
      (by positivity : 0 ≤ 2*exp (s-v))).trans
  rw [show 2*exp (s-v)*(2*(2*exp (v/2))) = 8 * exp (s-v) * exp (v/2) by ring]
  apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h.big
    (exp_pos _).le) (exp_pos _).le).trans
  rw [← exp_add, ← exp_add, exp_le_one_iff]
  linarith [h.nn]

theorem Room.reduce (h : Room w k ε) (hs : s ≤ w/64) :
    2*exp (s-w) ≤ exp (-w/2) := by
  apply (mul_le_mul_of_nonneg_right (show 2 ≤ exp (w/64) by linarith [h.big])
    (exp_pos _).le).trans
  rw [← exp_add, exp_le_exp]
  linarith [h.nn]

end

/-! ## Checking the three costs at exponential scales -/

section
variable {α : Type} {n k : ℕ}

open Real
variable {a b c s t v w ε : ℝ}

theorem Room.separation (h : Room v k ε) (hc : c ≤ v/64) :
    2 * exp c ^ 2 / √(resolution v:ℝ) ≤ ε := by
  apply le_trans (div_le_div_of_nonneg_left (by positivity)
    (sqrt_pos_of_pos (exp_pos (v/2))) (sqrt_le_sqrt (Nat.le_ceil _)))
  rw [sqrt_power, ← exp_nat_mul, mul_div_assoc, ← exp_sub]
  have h₁ : exp ((2:ℕ)*c-v/2/2) ≤ exp (-v/64) := by
    apply exp_le_exp.mpr
    push_cast
    linarith [h.nn]
  linarith [h.small]

theorem Room.avoidance (h : Room w k ε) (hc : c ≤ w/64) (ha : a*s ≤ w/64) :
    (k+1:ℝ) * (exp c * √(exp (-w/2)) * exp s ^ a) ≤ exp (-w/8) := by
  apply (mul_le_mul_of_nonneg_right h.steps (by positivity)).trans
  rw [sqrt_power, ← exp_mul, ← exp_add, ← exp_add, ← exp_add, exp_le_exp]
  linarith [h.nn]

theorem Room.enumerate (h : Room w k ε) (hs : n*s ≤ w/16) :
    exp s ^ n * exp (-w/8) ≤ ε := by
  rw [← exp_nat_mul, ← exp_add]
  apply le_trans _ (h.small.trans (by linarith [h.small, exp_pos (-w/64)]))
  rw [exp_le_exp]
  linarith [h.nn]

theorem Room.adaptive (h : Room w k ε) (he : 0 < ε) (hc : c ≤ w/64)
    (hb : 2*b*t ≤ w/64) :
    exp c ^ 2 * exp t ^ (2*b) * √(exp (-w/8)/ε) ≤ ε := by
  rw [sqrt_div (exp_pos _).le, ← mul_div_assoc, div_le_iff₀ (sqrt_pos_of_pos he)]
  apply le_trans _ h.tiny
  rw [sqrt_power, ← exp_nat_mul, ← exp_mul, ← exp_add, ← exp_add, exp_le_exp]
  push_cast
  linarith [h.nn]

noncomputable def toll (n : ℕ) := 1/((n:ℝ)+2)^2

theorem toll_pos (n : ℕ) : 0 < toll n := by unfold toll; positivity

theorem toll_lt (n : ℕ) : (n:ℝ) * ((n:ℝ)*toll n + 2*toll n) < 1 := by
  unfold toll
  field_simp
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

theorem affordable (hv : Room v k (toll n)) (hw : Room w k (toll n))
    (hc : c ≤ v/64) (hc' : c ≤ w/64)
    (ha : a*s ≤ w/64) (hb : n*s ≤ w/16 ∨ 2*b*t ≤ w/64) :
    Affordable n k (resolution v) a b (exp c) (exp s) (exp t) (exp (-w/2)) := by
  refine ⟨toll n, exp (-w/8), toll_pos _, (exp_pos _).le,
    hv.separation hc, hw.avoidance hc' ha, ?_, toll_lt _⟩
  exact hb.imp hw.enumerate (hw.adaptive (toll_pos _) hc')

end

/-! ## Shrinking thresholds and a uniform warmup time -/

section
variable {n d r : ℕ}

open Real
variable {b j l : ℕ} {u : ℕ → ℕ → ℝ} {t : ℕ → ℕ} {v w : ℕ → ℝ} {F : Ultrafilter ℕ}

variable {B r : ℝ} {i : ℕ}

noncomputable def factor (B : ℝ) (i : ℕ) : ℝ := (1/(256*B))^i
noncomputable def height (B : ℝ) (u : ℕ → ℕ → ℝ) (t : ℕ → ℕ) (i n : ℕ) :=
  factor B i * previous u t i n

theorem factor_pos (hB : 1 ≤ B) (i : ℕ) : 0 < factor B i := by
  have h := zero_lt_one.trans_le hB
  unfold factor; positivity

theorem factor_le (hB : 1 ≤ B) (h : i ≤ j) : factor B j ≤ factor B i :=
  pow_le_pow_of_le_one (by have : 0 < B := zero_lt_one.trans_le hB; positivity)
    ((div_le_one (by linarith)).mpr (by linarith)) h

theorem factor_bound (hB : 1 ≤ B) (i : ℕ) {v w : ℝ} (hv : 0 ≤ v) (hw : v ≤ w) :
    B * (factor B (i+1)*v) ≤ v/64 ∧
    B * (factor B (i+1)*v) ≤ (factor B i*w/2)/64 := by
  have h := zero_lt_one.trans_le hB
  have he : B * (factor B (i+1)*v) = factor B i*v/256 := by
    unfold factor; rw [pow_succ]; field_simp
  have ht : factor B i ≤ 1 := by simpa [factor] using factor_le hB (Nat.zero_le i)
  rw [he]
  constructor
  · linarith [mul_le_of_le_one_left hv ht]
  linarith [mul_le_mul_of_nonneg_left hw (factor_pos hB i).le,
    mul_nonneg (factor_pos hB i).le hv]

theorem choose_warmup (hB : 1 ≤ B) (hr : 0 < r) (hr' : r < 1) (b : ℕ) :
    ∃ j : ℕ, ∀ i < b, rate r j ≤ factor B i / 128 := by
  obtain ⟨j, hj⟩ := ((rate_tendsto hr.le hr').eventually
    (gt_mem_nhds (show 0 < factor B b / 128 from div_pos (factor_pos hB _) (by norm_num)))).exists
  exact ⟨j, fun i hi => (le_of_lt hj).trans (div_le_div_of_nonneg_right (factor_le hB hi.le)
    (by norm_num))⟩

theorem choose_passes (hr : 0 < r) (hr' : r < 1) (j d : ℕ) {A : ℝ} (hA : 0 < A) :
    ∃ l : ℕ, rate r (j+l) ≤ A ∧ (1+12*(d:ℝ))*rate r (j+l) ≤ 1/2 := by
  have hb : 0 < 1+12*(d:ℝ) := by positivity
  have ha := (rate_tendsto hr.le hr').eventually (gt_mem_nhds
    (lt_min hA (div_pos (by norm_num : (0:ℝ) < 1/2) hb)))
  obtain ⟨l, hl⟩ := eventually_atTop.mp ha
  have hh := lt_min_iff.mp (hl (j+l) (by omega))
  refine ⟨l, hh.1.le, ?_⟩
  rw [mul_comm]
  exact (le_div_iff₀ hb).mp hh.2.le

theorem Selected.grows (h : Selected F u b t)
    (hu : ∀ i ≤ bands b, Tendsto (u i) F.toFilter atTop)
    (hB : 1 ≤ B) (hi : i ≤ b) :
    Tendsto (height B u t i) F.toFilter atTop := by
  have ht : Tendsto (previous u t i) F.toFilter atTop := by
    cases i with
    | zero => exact hu _ (h.bound _ hi).le
    | succ i => exact hu _ (h.bound i (by omega))
  exact ht.const_mul_atTop (factor_pos hB _)

end

/-! ## Absorbing the loss from restricting the walk -/

section
variable {d r : ℕ}

open Real
variable {v : ℕ → ℝ}

variable {C a r : ℝ}

noncomputable def inflation (d : ℕ) (r : ℝ) := (d:ℝ) * (1/(1-r)) + 1
noncomputable def cutoff (d : ℕ) (h : ℝ) := 2*(d:ℝ)*exp h
noncomputable def restrictedC (d : ℕ) (C h : ℝ) := cutoff d h ^ d * C

theorem inflation_ge (d : ℕ) (hr : r < 1) : 1 ≤ inflation d r := by
  have h := sub_pos.mpr hr
  exact le_add_of_nonneg_left (by positivity)

theorem cutoff_ge (hd : 0 < d) {h : ℝ} (hh : 0 ≤ h) : 1 ≤ cutoff d h :=
  one_le_mul_of_one_le_of_one_le
    (by linarith [show (1:ℝ) ≤ d by exact_mod_cast hd]) (one_le_exp_iff.mpr hh)

theorem restrictedC_ge (hd : 0 < d) (hC : 1 ≤ C) {h : ℝ} (hh : 0 ≤ h) :
    1 ≤ restrictedC d C h :=
  one_le_mul_of_one_le_of_one_le (one_le_pow₀ (cutoff_ge hd hh)) hC

theorem inflates (d : ℕ) (hC : 1 ≤ C) :
    ∀ᶠ h : ℝ in atTop, restrictedC d C h ^ (1/(1-r)) ≤ exp (inflation d r * h) := by
  let M := (2*(d:ℝ))^d * C
  have hc := zero_lt_one.trans_le hC
  have hm : 0 ≤ M := by unfold M; positivity
  let a := 1/(1-r)
  filter_upwards [tendsto_exp_atTop.eventually (eventually_ge_atTop (M^a))] with h hh
  have he : restrictedC d C h = M * exp ((d:ℝ)*h) := by
    unfold M restrictedC cutoff
    rw [exp_nat_mul, mul_pow]
    ring
  rw [he, mul_rpow hm (exp_pos _).le, ← exp_mul]
  apply (mul_le_mul_of_nonneg_right (show M^a ≤ exp h from hh) (exp_pos _).le).trans_eq
  rw [← exp_add]
  unfold inflation
  congr 1
  ring

theorem scale_mass {h : ℝ} {x : ℝ} (hh : exp (-h) ≤ x) : 1 ≤ exp h * x := by
  apply le_trans _ (mul_le_mul_of_nonneg_left hh (exp_pos h).le)
  rw [← exp_add, add_neg_cancel, exp_zero]

theorem scale_half {h : ℝ} {x y : ℝ} (hh : exp (-h) ≤ x) (hy : x ≤ 2*y) :
    1 ≤ 2 * exp h * y := by linarith only [scale_mass (hh.trans hy)]

theorem scale_loss {h v : ℝ} {x : ℝ} (hh : x ≤ exp (-v)) :
    2 * exp h * x ≤ 2 * exp (h-v) := by
  rw [mul_assoc, sub_eq_add_neg, exp_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh (exp_pos _).le) (by norm_num)

end

/-! ## Choosing a fixed number of passes independent of the number of parameters -/

section
variable {n d r : ℕ}

open Real
variable {j l : ℕ} {v w : ℕ → ℝ} {F : Ultrafilter ℕ}

variable {a r : ℝ}

theorem select_passes (hr : 0 < r) (hr' : r < 1) (j d : ℕ) {s : ℕ → ℝ} (ha : 0 < a)
    (hw : ∀ᶠ n in F.toFilter, 0 ≤ w n)
    (h : Jump F v w ∨ ComparableTo F s w) :
    ∃ l : ℕ, (1+12*(d:ℝ))*rate r (j+l) ≤ 1/2 ∧
      ∀ N : ℕ, ∀ᶠ n in F.toFilter, N*v n ≤ (a*w n/2)/16 ∨
        2*rate r (j+l)*s n ≤ (a*w n/2)/64 := by
  rcases h with h|⟨M, hM, h⟩
  · obtain ⟨l, _, hl⟩ := choose_passes hr hr' j d ha
    refine ⟨l, hl, fun N => ?_⟩
    by_cases hn : N = 0
    · filter_upwards [hw] with n hn'
      left
      rw [hn, Nat.cast_zero, zero_mul]
      positivity
    have hp : (0:ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
    filter_upwards [h (a/(32*N)) (by positivity)] with n hh
    left
    apply (mul_le_mul_of_nonneg_left hh hp.le).trans_eq
    field_simp
    ring
  obtain ⟨l, hl, hl'⟩ := choose_passes hr hr' j d (show 0 < a/(256*M) by positivity)
  refine ⟨l, hl', fun N => ?_⟩
  filter_upwards [h, hw] with n hn hw'
  right
  have hc := (le_div_iff₀ (by positivity)).mp hl
  have h₀ := rate_pos hr (j+l)
  apply (mul_le_mul_of_nonneg_left hn (by positivity : 0 ≤ 2*rate r (j+l))).trans
  linarith only [mul_le_mul_of_nonneg_right hc hw']

end

/-! ## Admissible estimates at each level of a descending list of radii -/

section
variable {m n d k r : ℕ}

open Real
variable {b j l : ℕ} {u : ℕ → ℕ → ℝ} {t : ℕ → ℕ} {v w : ℕ → ℝ} {F : Ultrafilter ℕ}

variable {C B r : ℝ} {i : ℕ}

structure Quota (d k j l N : ℕ) (C r v s t h w : ℝ) : Prop where
  nn : 0 ≤ h
  enlarge : restrictedC d C h ^ (1/(1-r)) ≤ exp (inflation d r * h)
  res : 32 ≤ resolution v
  acc : ∀ m ≥ resolution v, Accurate (k+k) (4*m)
  rate_le : (1+12*(k:ℝ))*rate r (j+l) ≤ 1/2
  sections : 2*exp (h-v) ≤ 1/(2*(resolution v:ℝ))
  tests : 2*exp (h-w) ≤ exp (-w/2)
  bound : Affordable N (afterSteps d j l) (resolution v) (rate r j) (rate r (j+l))
    (exp (inflation d r * h)) (exp s) (exp t) (exp (-w/2))

theorem Selected.estimates (H : Selected F u b t)
    (hu : ∀ i ≤ bands b, Tendsto (u i) F.toFilter atTop)
    (hd : Descends F u (bands b)) (hc : 1 ≤ C) (hr : 0 < r) (hr' : r < 1)
    (hi : i < b) (hj : rate r j ≤ factor (inflation d r) i / 128)
    (k : ℕ) :
    ∃ l : ℕ, ∀ N : ℕ, ∀ᶠ n in F.toFilter,
      Quota d k j l N C r (u (t i+1) n) (u (t i) n) (u (t 0) n)
        (height (inflation d r) u t (i+1) n) (height (inflation d r) u t i n / 2) := by
  let B := inflation d r
  have hB := inflation_ge d hr'
  have hv := hu _ (H.bound i hi.le)
  have hprev : Tendsto (previous u t i) F.toFilter atTop := by
    cases i with
    | zero => exact hu _ (H.bound 0 hi.le).le
    | succ i => exact hu _ (H.bound i (by omega))
  have hh := H.grows hu hB (show i+1 ≤ b from hi)
  have hw : Tendsto (fun n => height B u t i n/2) F.toFilter atTop := by
    simp_rw [div_eq_inv_mul]
    exact (H.grows hu hB hi.le).const_mul_atTop (by norm_num)
  obtain ⟨l, hl, he⟩ := select_passes hr hr' j k (factor_pos hB i)
    (hprev.eventually (eventually_ge_atTop 0)) (H.dichotomy i hi)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (accurate (k+k))
  refine ⟨l, fun N => ?_⟩
  have hg := room_big (afterSteps d j l) (toll_pos N)
  filter_upwards [he N, hh.eventually (inflates (r := r) d hc), hh.eventually (eventually_ge_atTop 0),
    hv.eventually (resolution_large (max 32 m)), hv.eventually hg, hw.eventually hg,
    H.dom hd _ hi] with n hn hn' hh' hres hv' hw' hu'
  have hb := factor_bound hB i hv'.nn (hu'.1.trans hu'.2)
  have hc' := le_mul_of_one_le_left hh' hB
  refine ⟨hh', hn', (max_le_iff.mp hres).1, fun m' hm' => hm _ ((max_le_iff.mp hres).2.trans (hm'.trans (by omega))), hl,
    hv'.improve (hc'.trans hb.1), hw'.reduce (hc'.trans hb.2),
    affordable hv' hw' hb.1 hb.2 ?_ hn⟩
  have hs := hv'.nn.trans hu'.1
  apply (mul_le_mul_of_nonneg_right hj hs).trans
  change _ ≤ (factor B i * previous u t i n / 2) / 64
  linarith only [mul_le_mul_of_nonneg_left hu'.2 (factor_pos hB i).le]

end

/-! ## Choosing paths from the uniform walk estimates -/

section
variable {α β γ : Type} {m n d k : ℕ}

open Real
variable {h : α → ℝ} {p q C K : ℝ}

variable {A : α → β} {B : α → γ} {x : α}

variable {R S : List (Tag α)}

variable [Fintype α] [Nonempty α]

variable {l j : ℕ} {L J U : ℝ}

variable {D E : α → α → Prop}

theorem perform (h : Improves univ R p q C)
    (hp : 1/2 < p) (hq : 0 < q) (hq' : q < p)
    (hC : 1 ≤ C) (hK : C^(1/(1-q/p)) ≤ K)
    (hr : Within D R) (A : α → β) (B : α → γ)
    (hB : ∀ x y, B x = B y → D x y)
    (hL : ((vals univ A).card:ℝ) ≤ L) (hJ : ((vals univ B).card:ℝ) ≤ J)
    (he : Charts (fun y x => E x y) d) (hE : ∀ x, pr (E x) ≤ 1/(2*(m:ℝ)))
    (ha : ∀ k ≥ m, Accurate (d+d) (4*k)) (hm : 32 ≤ m)
    (hd : (1+12*(d:ℝ))*rate (q/p) (j+l) ≤ 1/2)
    (F : (Fin n → β) → α → Prop) (hF : ∀ e, pr (F e) ≤ U)
    (hc : Affordable n (afterSteps R.length j l) m
      (rate (q/p) j) (rate (q/p) (j+l)) K L J U) :
    Itinerary D E A F (warmup R.length j) (afterSteps R.length j l) := by
  let G := (canon B :: passes R (j+l)).reverse
  let T := canon B :: passes R j
  let S := passes R l ++ G
  have heq : G.reverse = canon B :: passes R (j+l) := List.reverse_reverse _
  have hT : T.length = warmup R.length j := by simp [T, warmup, Nat.add_comm]
  have hS : S.length = afterSteps R.length j l := by
    simp [S, G, afterSteps, warmup, Nat.add_comm]
  have hg : G.reverse ++ G = T ++ S := by
    rw [heq, passes_add]
    simp [S, T]
  have hW (k) : Within D (canon B :: passes R k) :=
    (Within.single hB).cat (hr.passes k)
  have hh : Within D S := (hr.passes l).cat (hW (j+l)).rev
  have hI : Improves univ G.reverse (1/2) (rate (q/p) (j+l)) K :=
    heq.symm ▸ pass_from h hp hq hq' hC hK B (j+l)
  have h₀ : 0 < p := by linarith
  have h₁ := div_pos hq h₀
  have h₂ := (div_lt_one h₀).mpr hq'
  have h₃ : 0 ≤ K := (rpow_nonneg (zero_le_one.trans hC) _).trans hK
  have h₄ := (rate_pos h₁ (j+l)).le
  have h₅ := rate_le h₁.le h₂.le (j+l)
  rw [← hS] at hc
  rw [← hT, ← hS]
  exact hc.go G hg (pass_from h hp hq hq' hC hK B j) (rate_pos h₁ j).le
    (rate_le h₁.le h₂.le j) h₃ hI h₄ h₅ A B (dens_end heq) hL hJ
    (hW j) hh E (hI.separate h₄ h₅ h₃ hd he ha hm hE) F hF

end

end
end VC
