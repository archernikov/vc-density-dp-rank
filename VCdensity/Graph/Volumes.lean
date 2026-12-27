module

public import VCdensity.Geometry.Formulas
public import VCdensity.Samples.Matching

/-! # Choosing scales by the volumes of balls -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Mass of finite subsets and passage to the induced uniform law -/

section
variable {α : Type}

variable [Fintype α] {s t : Finset α} {P : α → Prop}

noncomputable def mass (s : Finset α) := pr (fun x => x ∈ s)

@[simp] theorem mass_empty : mass (∅ : Finset α) = 0 := by simp [mass, pr, freq]

theorem mass_nn (s : Finset α) : 0 ≤ mass s := freq_nonneg _ _
theorem mass_le (s : Finset α) : mass s ≤ 1 := freq_le _ _

theorem mass_mono (h : s ⊆ t) : mass s ≤ mass t := freq_mono (fun _ _ => @h _)

theorem mass_eq (s : Finset α) : mass s = (s.card:ℝ) / Fintype.card α := by
  rw [mass, pr, freq_eq, card_univ]
  congr 3
  ext; simp

theorem mass_pos : 0 < mass s ↔ s.Nonempty := by
  constructor
  · intro h
    by_contra! hs
    simp [hs] at h
  intro hs
  have hn : Nonempty α := ⟨hs.choose⟩
  rw [mass_eq]
  exact div_pos (Nat.cast_pos.mpr (card_pos.mpr hs)) (Nat.cast_pos.mpr Fintype.card_pos)

theorem mass_union_le (s t : Finset α) : mass (s ∪ t) ≤ mass s + mass t := by
  unfold mass
  simp only [mem_union]
  exact pr_or _ _

theorem mass_filter (s : Finset α) (P : α → Prop) :
    mass (s.filter P) = pr (fun x => x ∈ s ∧ P x) := by simp [mass]

theorem mass_event [DecidablePred P] : mass (univ.filter P) = pr P := by simp [mass]

theorem mass_marginal (s : Finset α) (P : α → Prop) :
    mass s * pr (fun x : ↥s => P x.val) = mass (s.filter P) := by
  rw [mass_eq, pr, freq, mean_subtype s (fun x => bit (P x)), ← freq, freq_eq, mass_eq]
  rcases s.eq_empty_or_nonempty with rfl|hs
  · simp
  have hp : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr hs)
  field_simp

theorem restrict_pr {K : ℝ} (hK : 0 ≤ K) (hs : 1 ≤ K * mass s)
    (he : ∀ x ∈ s, P x → x ∈ t) :
    pr (fun x : ↥s => P x.val) ≤ K * mass t := by
  have hp := freq_nonneg univ (fun x : ↥s => P x.val)
  apply (le_mul_of_one_le_left hp hs).trans
  rw [mul_assoc, mass_marginal]
  exact mul_le_mul_of_nonneg_left (mass_mono fun x hx =>
    he _ (mem_filter.mp hx).1 (mem_filter.mp hx).2) hK

theorem mass_half (h : s.card ≤ 2*t.card) : mass s ≤ 2*mass t := by
  rw [mass_eq, mass_eq, ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (by exact_mod_cast h) (by positivity)

end

/-! ## Cutting off a group of intervals of controlled mass -/

section
variable {α : Type}

variable [Fintype α] {s t u : Finset α} {δ c : ℝ}

variable {a b : α → ℝ}

theorem quantile (b : α → ℝ) (hc : 0 < c) (hs : c ≤ mass s) :
    ∃ v : ℝ, c ≤ mass (s.filter fun x => b x ≤ v) ∧
      mass (s.filter fun x => b x < v) < c := by
  let T := s.filter fun x => c ≤ mass (s.filter fun y => b y ≤ b x)
  have ht : T.Nonempty := by
    obtain ⟨x, hx, hh⟩ := exists_max_image s b (mass_pos.mp (hc.trans_le hs))
    refine ⟨x, mem_filter.mpr ⟨hx, ?_⟩⟩
    rwa [filter_true_of_mem (fun y hy => hh y hy)]
  obtain ⟨x, hx, hh⟩ := exists_min_image T b ht
  refine ⟨b x, (mem_filter.mp hx).2, ?_⟩
  by_contra! hu
  obtain ⟨y, hy, h'⟩ := exists_max_image _ b (mass_pos.mp (hc.trans_le hu))
  have hy' : y ∈ T := mem_filter.mpr ⟨(mem_filter.mp hy).1, hu.trans
    (mass_mono (fun z hz => mem_filter.mpr ⟨(mem_filter.mp hz).1, h' z hz⟩))⟩
  exact (mem_filter.mp hy).2.not_ge (hh _ hy')

noncomputable def meeting (s : Finset α) (a b : α → ℝ) (v : ℝ) :=
  s.filter fun x => a x ≤ v ∧ v ≤ b x

theorem slice_off (h : ∀ x ∈ s, a x ≤ b x) (hδ : 0 < δ) (hs : δ < mass s)
    (ht : ∀ v, mass (meeting s a b v) < δ/2) :
    ∃ t u : Finset α, t ⊆ s ∧ u ⊂ s ∧ mass t ≤ δ ∧ mass s ≤ 2*mass t + mass u ∧
      ∀ x ∈ t, ∀ y ∈ u, b x < a y := by
  obtain ⟨v, hv, hv'⟩ := quantile b (half_pos hδ) (by linarith : δ/2 ≤ mass s)
  let t := s.filter fun x => b x ≤ v
  let u := s.filter fun x => v < a x
  let B := meeting s a b v
  have ht' : t ⊆ (s.filter fun x => b x < v) ∪ B := by
    intro x hx
    obtain ⟨hx', he⟩ := mem_filter.mp hx
    rcases he.lt_or_eq with h'|rfl
    · exact mem_union_left _ (mem_filter.mpr ⟨hx', h'⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hx', h _ hx', le_rfl⟩)
  have hs' : s ⊆ (t ∪ B) ∪ u := by
    intro x hx
    simp only [t, B, u, meeting, mem_union, mem_filter, hx, true_and]
    grind
  have he (x) (hx : x ∈ t) (y) (hy : y ∈ u) :=
    lt_of_le_of_lt (mem_filter.mp hx).2 (mem_filter.mp hy).2
  have hu : u ⊂ s := by
    refine ⟨filter_subset _ _, fun hh => ?_⟩
    obtain ⟨x, hx⟩ := mass_pos.mp ((half_pos hδ).trans_le hv)
    exact (he x hx x (hh (mem_filter.mp hx).1)).not_ge (h _ (mem_filter.mp hx).1)
  change δ/2 ≤ mass t at hv
  have hb : mass B < δ/2 := ht v
  refine ⟨t, u, filter_subset _ _, hu, ?_, ?_, he⟩
  · exact (mass_mono ht').trans ((mass_union_le _ B).trans (by linarith))
  exact (mass_mono hs').trans ((mass_union_le _ u).trans
    (by linarith [mass_union_le t B]))

end

/-! ## Charging disjoint groups of intervals to their label projections -/

section
variable {α β ι : Type}

variable [Fintype α] {s t u : Finset α} {ε δ : ℝ}

variable [Fintype ι] {σ : ι → Type} {f : (i : ι) → α → σ i} {a b : α → ℝ}

def supportOf (g : α → β) (s : Finset α) (x : α) := g x ∈ vals s g

noncomputable def footprint (f : (i : ι) → α → σ i) (s : Finset α) :=
  ∑ i, pr (supportOf (f i) s)

theorem footprint_upper (f : (i : ι) → α → σ i) (s : Finset α) :
    footprint f s ≤ Fintype.card ι := by
  simpa [footprint] using pr_bound_sum (fun i => supportOf (f i) s) (fun _ => freq_le _ _)

theorem footprint_add (ht : t ⊆ s) (hu : u ⊆ s)
    (he : ∀ i, ∀ x ∈ t, ∀ y ∈ u, f i x ≠ f i y) :
    footprint f t + footprint f u ≤ footprint f s := by
  unfold footprint
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro i _
  unfold pr freq
  rw [← expect_add_distrib]
  apply expect_le_expect
  intro x _
  have hm {w : Finset α} (hw : w ⊆ s) : supportOf (f i) w x → supportOf (f i) s x := by
    intro h
    obtain ⟨y, hy, hy'⟩ := mem_vals.mp h
    exact mem_vals.mpr ⟨y, hw hy, hy'⟩
  by_cases h : supportOf (f i) t x
  · have h' : ¬supportOf (f i) u x := by
      intro h'
      obtain ⟨y, hy, hy'⟩ := mem_vals.mp h
      obtain ⟨z, hz, hz'⟩ := mem_vals.mp h'
      exact he i y hy z hz (hy'.trans hz'.symm)
    rw [bit_zero h', add_zero]
    exact bit_mono (hm ht)
  rw [bit_zero h, zero_add]
  exact bit_mono (hm hu)

theorem Sparse.small (hf : Sparse f ε δ) (hs : mass s ≤ δ) :
    mass s ≤ ε * footprint f s := by
  apply hf (fun x => x ∈ s) (fun i => supportOf (f i) s) _ _ hs
  · intro i x y he hh
    unfold supportOf at *
    rwa [← he]
  exact fun x hx i => val_mem _ hx

theorem Sparse.intervals (hf : Sparse f ε δ) (hε : 0 < ε) (hδ : 0 < δ)
    (h : ∀ x ∈ s, a x ≤ b x)
    (he : ∀ x ∈ s, ∀ y ∈ s, ∀ i, f i x = f i y → a y ≤ b x)
    (ht : ∀ v, mass (meeting s a b v) < δ/2) :
    mass s ≤ 2*ε * footprint f s := by
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases le_or_gt (mass s) δ with hs|hs
    · linarith only [hf.small hs, mass_nn s]
    obtain ⟨t, u, h₁, h₂, h₃, h₄, h₅⟩ := slice_off h hδ hs ht
    have hh : mass u ≤ 2*ε * footprint f u :=
      ih u h₂ (fun x hx => h x (h₂.1 hx))
        (fun x hx y hy => he x (h₂.1 hx) y (h₂.1 hy))
        (fun v => lt_of_le_of_lt (mass_mono (filter_subset_filter _ h₂.1)) (ht v))
    have he' (i) (x) (hx : x ∈ t) (y) (hy : y ∈ u) : f i x ≠ f i y :=
      fun heq => (h₅ x hx y hy).not_ge (he x (h₁ hx) y (h₂.1 hy) i heq)
    have hl := mul_le_mul_of_nonneg_left (footprint_add h₁ h₂.1 he') hε.le
    linarith only [hl, hf.small h₃, hh, h₄]

end

/-! ## Uniform intersection of intervals in an expanding sample -/

section
variable {α ι : Type}

variable [Fintype α] {s t : Finset α} {ε δ c : ℝ}

variable [Fintype ι] {σ : ι → Type} {f : (i : ι) → α → σ i} {a b : α → ℝ}

variable [Nonempty α] [Nonempty ι] {p q C : ℝ}

theorem Spread.concentrate (ι : Type) [Fintype ι] [Nonempty ι]
    (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < p) (hC : 0 < C) (hc : 0 < c) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ {α : Type} [Fintype α] [Nonempty α] {σ : ι → Type}
      {f : (i : ι) → α → σ i} {s : Finset α} {a b : α → ℝ}, Spread p q C f → c ≤ mass s →
      (∀ x ∈ s, a x ≤ b x) →
      (∀ x ∈ s, ∀ y ∈ s, ∀ i, f i x = f i y → a y ≤ b x) →
      ∃ t : Finset α, t ⊆ s ∧ μ ≤ mass t ∧ ∃ v : ℝ, ∀ x ∈ t, a x ≤ v ∧ v ≤ b x := by
  let ε := c / (4*Fintype.card ι)
  have hι : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  have hp₀ : 0 < ε := by unfold ε; positivity
  obtain ⟨δ, hδ, hsp⟩ := spread_sparse ι hp hp' hq hq' hC hp₀
  refine ⟨δ/2, half_pos hδ, ?_⟩
  intro α fa na σ f s a b hf hs h he
  by_cases ht : ∀ v, mass (meeting s a b v) < δ/2
  · have h₁ := (hsp hf).intervals hp₀ hδ h he ht
    have h₂ := hs.trans (h₁.trans (mul_le_mul_of_nonneg_left (footprint_upper f s)
      (by positivity)))
    have heq : 2*ε * Fintype.card ι = c/2 := by unfold ε; field_simp; norm_num
    linarith
  push Not at ht
  obtain ⟨v, hv⟩ := ht
  exact ⟨_, filter_subset _ _, hv, v, fun x hx => (mem_filter.mp hx).2⟩

end

/-! ## Volumes of definable neighborhoods on a finite sample -/

section
variable {α β ι : Type} {m n : ℕ}

open Real
variable [Fintype α] {W V U : Finset α} {D : β → β → Prop} {Z : α → β} {u v : ℝ} {x y : α}

noncomputable def nbhd (D : β → β → Prop) (Z : α → β) (W : Finset α) (m : ℕ) (x : α) :=
  W.filter fun y => Route D m (Z x) (Z y)

omit [Fintype α] in
@[simp] theorem mem_nbhd : y ∈ nbhd D Z W m x ↔ y ∈ W ∧ Route D m (Z x) (Z y) := mem_filter

theorem nbhd_pos (h : Graph D) (hx : x ∈ W) (m : ℕ) (Z : α → β) :
    0 < mass (nbhd D Z W m x) :=
  mass_pos.mpr ⟨x, mem_nbhd.mpr ⟨hx, h.stays _ _⟩⟩

omit [Fintype α] in
theorem nbhd_mono (h : Graph D) (hm : m ≤ n) : nbhd D Z W m x ⊆ nbhd D Z W n x := by
  intro y hy
  obtain ⟨hy, he⟩ := mem_nbhd.mp hy
  exact mem_nbhd.mpr ⟨hy, he.mono h hm⟩

omit [Fintype α] in
theorem nbhd_overlap (he : D (Z x) (Z y)) :
    nbhd D Z W m y ⊆ nbhd D Z W (m+1) x := by
  intro z hz
  obtain ⟨hz, hd⟩ := mem_nbhd.mp hz
  rw [Nat.add_comm]
  exact mem_nbhd.mpr ⟨hz, (Route.one he).add hd⟩

def Sandwich (D : β → β → Prop) (Z : α → β) (W V : Finset α) (m : ℕ) (u : ℝ) :=
  ∀ x ∈ V, mass (nbhd D Z W m x) ≤ exp (-u) ∧
    exp (-u) ≤ mass (nbhd D Z W (m+1) x)

theorem Sandwich.sub (h : Sandwich D Z W V m u) (hu : U ⊆ V) : Sandwich D Z W U m u :=
  fun _ hx => h _ (hu hx)

theorem Sandwich.antitone (hg : Graph D) (hv : V.Nonempty) (hm : m < n)
    (ha : Sandwich D Z W V m u) (hb : Sandwich D Z W V n v) : v ≤ u := by
  obtain ⟨x, hx⟩ := hv
  have hh := (ha x hx).2.trans ((mass_mono (nbhd_mono hg hm)).trans (hb x hx).1)
  exact neg_le_neg_iff.mp (exp_le_exp.mp hh)

def Colored [Fintype ι] {σ : ι → Type} (f : (i : ι) → α → σ i)
    (D : β → β → Prop) (Z : α → β) (W : Finset α) :=
  ∀ x ∈ W, ∀ y ∈ W, ∀ i, f i x = f i y → D (Z x) (Z y)

end

/-! ## Simultaneous bounds for a finite list of radii -/

section
variable {α β ι : Type} {n r : ℕ}

open Real
variable {p q C a b c w u : ℝ}

theorem Spread.levels (ι : Type) [Fintype ι] [Nonempty ι]
    (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < p) (hC : 0 < C) (hc : 0 < c)
    (r : ℕ → ℕ) (n : ℕ) :
    ∃ μ : ℝ, 0 < μ ∧ ∀ {α β : Type} [Fintype α] [Nonempty α] {σ : ι → Type}
      {f : (i : ι) → α → σ i} {D : β → β → Prop} {Z : α → β} {W : Finset α},
      Spread p q C f → c ≤ mass W → Graph D → Colored f D Z W →
      ∃ V ⊆ W, μ ≤ mass V ∧ ∃ u : ℕ → ℝ, ∀ i < n, Sandwich D Z W V (r i) (u i) := by
  induction n with
  | zero =>
    refine ⟨c, hc, ?_⟩
    intro α β _ _ σ f D Z W _ hw _ _
    exact ⟨W, Subset.refl _, hw, fun _ => 0, fun _ h => (Nat.not_lt_zero _ h).elim⟩
  | succ n ih =>
    obtain ⟨μ, hμ, hs⟩ := ih
    obtain ⟨ν, hν, hν'⟩ := Spread.concentrate ι hp hp' hq hq' hC hμ
    refine ⟨ν, hν, ?_⟩
    intro α β _ _ σ f D Z W h hw hg hh
    obtain ⟨V, hV, hv, u, hu⟩ := hs h hw hg hh
    let a (x) := mass (nbhd D Z W (r n) x)
    let b (x) := mass (nbhd D Z W (r n + 1) x)
    have hab (x) (_ : x ∈ V) : a x ≤ b x := mass_mono (nbhd_mono hg (Nat.le_succ _))
    have he (x) (hx : x ∈ V) (y) (hy : y ∈ V) (i) (heq : f i x = f i y) : a y ≤ b x :=
      mass_mono (nbhd_overlap (hh _ (hV hx) _ (hV hy) i heq))
    obtain ⟨U, hU, hv', w, hw'⟩ := hν' h hv hab he
    obtain ⟨x, hx⟩ := mass_pos.mp (hν.trans_le hv')
    have hw₀ := (nbhd_pos hg (hV (hU hx)) (r n) Z).trans_le (hw' x hx).1
    refine ⟨U, hU.trans hV, hv', Function.update u n (-log w), fun i hi => ?_⟩
    by_cases heq : i = n
    · rw [heq, Function.update_self, Sandwich, neg_neg, exp_log hw₀]
      exact hw'
    rw [Function.update_of_ne heq]
    exact (hu i (by omega)).sub hU

end

/-! ## Selecting radii by a dichotomy on consecutive blocks -/

section
variable {n k : ℕ}

open Real
variable {b j : ℕ} {u : ℕ → ℕ → ℝ} {t : ℕ → ℕ} {v w : ℕ → ℝ} {F : Ultrafilter ℕ}

def bands (b : ℕ) := (b+1)*(b+1)+1

def ComparableTo (F : Ultrafilter ℕ) (v w : ℕ → ℝ) :=
  ∃ M : ℝ, 0 < M ∧ ∀ᶠ i in F.toFilter, v i ≤ M*w i

def Jump (F : Ultrafilter ℕ) (v w : ℕ → ℝ) :=
  ∀ a : ℝ, 0 < a → ∀ᶠ i in F.toFilter, v i ≤ a*w i

theorem jump_of_not_comp (h : ¬ComparableTo F v w) : Jump F w v := by
  intro a ha
  have hn : ¬∀ᶠ i in F.toFilter, v i ≤ (1/a) * w i :=
    fun hh => h ⟨1/a, by positivity, hh⟩
  filter_upwards [Ultrafilter.eventually_not.mpr hn] with i hi
  rw [one_div, inv_mul_eq_div] at hi
  exact (div_lt_iff₀ ha).mp (lt_of_not_ge hi) |>.le.trans_eq (mul_comm _ _)

structure Selected (F : Ultrafilter ℕ) (u : ℕ → ℕ → ℝ) (b : ℕ) (t : ℕ → ℕ) : Prop where
  incr : StrictMono t
  bound : ∀ i ≤ b, t i < bands b
  choice : ∀ i < b, Jump F (u (t (i+1))) (u (t i+1)) ∨ ComparableTo F (u (t 0)) (u (t i+1))

def Descends (F : Ultrafilter ℕ) (u : ℕ → ℕ → ℝ) (N : ℕ) :=
  ∀ i j, i ≤ j → j ≤ N → ∀ᶠ n in F.toFilter, u j n ≤ u i n

theorem select_bands (hu : Descends F u (bands b)) : ∃ t, Selected F u b t := by
  let h := b+1
  by_cases hc : ∃ j < b, ComparableTo F (u (j*h+1)) (u ((j+1)*h))
  · obtain ⟨j, hj, M, hM, hc⟩ := hc
    let t (i : ℕ) := j*h + 1 + i
    have ht (i) (hi : i ≤ b) : t i ≤ (j+1)*h := by
      unfold t
      rw [Nat.add_mul, one_mul]
      omega
    have hj' : (j+1)*h < bands b := by
      apply Nat.lt_succ_of_le
      exact Nat.mul_le_mul_right h (by omega)
    refine ⟨t, fun i k hik => Nat.add_lt_add_left hik _, fun i hi =>
      (ht i hi).trans_lt hj', fun i hi => Or.inr ⟨M, hM, ?_⟩⟩
    filter_upwards [hc, hu (t i+1) ((j+1)*h) (ht (i+1) hi) hj'.le] with n hn he
    exact hn.trans (mul_le_mul_of_nonneg_left he hM.le)
  refine ⟨fun i => i*h, fun i k hik => Nat.mul_lt_mul_of_pos_right hik (Nat.succ_pos _),
    fun i hi => Nat.lt_succ_of_le (Nat.mul_le_mul_right h (by omega)), ?_⟩
  intro i hi
  exact Or.inl (jump_of_not_comp (fun he => hc ⟨i, hi, he⟩))

def previous (u : ℕ → ℕ → ℝ) (t : ℕ → ℕ) : ℕ → ℕ → ℝ
  | 0 => u (t 0)
  | i+1 => u (t i+1)

theorem Selected.dichotomy (h : Selected F u b t) (i : ℕ) (hi : i < b) :
    Jump F (u (t i)) (previous u t i) ∨ ComparableTo F (u (t 0)) (previous u t i) := by
  cases i with
  | zero => exact Or.inr ⟨1, zero_lt_one, Eventually.of_forall fun n => by simp [previous]⟩
  | succ i => exact h.choice i (by omega)

theorem Selected.dom (h : Selected F u b t) (hu : Descends F u (bands b))
    (i : ℕ) (hi : i < b) :
    ∀ᶠ n in F.toFilter, u (t i+1) n ≤ u (t i) n ∧ u (t i) n ≤ previous u t i n := by
  have hh := h.bound i hi.le
  refine (hu _ _ (Nat.le_succ _) hh).and ?_
  cases i with
  | zero => exact Eventually.of_forall fun _ => le_rfl
  | succ i => exact hu _ _ (h.incr (Nat.lt_succ_self _)) hh.le

end

end
end VC
