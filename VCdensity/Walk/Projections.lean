module

public import VCdensity.Walk.Entropy

/-! # Retaining gains in all projections -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Charging all projections to the same logarithmic potential -/

section
variable {α β : Type} {k : ℕ}

open Real
namespace Tower
variable [Fintype α] {A : Tag α} {x y : α} {τ : ℝ} {P : List (Layer α)} {L : Layer α}

noncomputable def Layer.toll (L : Layer α) (x : α) :=
  log (vol L.tag x) - log (vol L.move x)

noncomputable def toll (P : List (Layer α)) (x : α) :=
  (P.map fun L => L.toll x).sum

theorem Layer.toll_nn (L : Layer α) (x : α) : 0 ≤ L.toll x := by
  apply sub_nonneg.mpr
  exact log_le_log (vol_pos _ _) (vol_le (fun _ _ h => (join_eq.mp h).1) x)

theorem toll_cons (L : Layer α) (P : List (Layer α)) (x : α) :
    toll (L::P) x = L.toll x + toll P x := by simp [toll]

theorem toll_nn (P : List (Layer α)) (x : α) : 0 ≤ toll P x := by
  induction P with
  | nil => simp [toll]
  | cons L _ ih => rw [toll_cons]; exact add_nonneg (L.toll_nn x) ih

theorem toll_le (h : L ∈ P) (x : α) : L.toll x ≤ toll P x := by
  induction P with
  | nil => simp at h
  | cons J P ih =>
    rw [toll_cons]
    rcases List.mem_cons.mp h with rfl|h
    · exact le_add_of_nonneg_right (toll_nn _ _)
    exact le_add_of_nonneg_of_le (J.toll_nn _) (ih h)

theorem toll_total (hτ : 0 ≤ τ) (P : List (Layer α)) : ∑ x, toll P x ≤ cost τ P := by
  induction P with
  | nil => simp [cost, toll]
  | cons L P ih =>
    simp only [toll_cons, sum_add_distrib, cost_cons]
    refine add_le_add ?_ ih
    unfold Layer.toll Layer.cost total
    rw [sum_sub_distrib]
    exact le_add_of_nonneg_right (mul_nonneg hτ (total_nonneg _))

def Heavy (C : Tag α) (A : α → β) (g : ℕ) (x : α) : Prop :=
  (fib univ A x).card ≤ g * (fib univ (fun y => (C y, A y)) x).card

theorem heavy {g : ℕ} (hg : 0 < g) (hn : Nested P)
    {f : α → β} (hf : canon f ∈ P.map Layer.tag) (h : toll P x < log g) :
    Heavy (base P) f g x := by
  obtain ⟨L, hL, he⟩ := List.mem_map.mp hf
  have ht := (toll_le hL x).trans_lt h
  unfold Layer.toll at ht
  rw [sub_lt_iff_lt_add, ← log_mul (Nat.cast_pos.mpr hg).ne' (vol_pos _ _).ne'] at ht
  have hu := (log_lt_log_iff (vol_pos _ _) (mul_pos (Nat.cast_pos.mpr hg) (vol_pos _ _))).mp ht
  rw [vol, he, fib_canon] at hu
  have hs : fib univ L.move x ⊆ fib univ (fun y => (base P y, f y)) x := by
    intro y hy
    obtain ⟨ha, hb⟩ := join_eq.mp (mem_bucket.mp hy).2
    rw [he] at ha
    exact mem_bucket.mpr ⟨mem_univ _, Prod.ext (hn.each _ hL hb) ((canon_eq (A := f)).mp ha)⟩
  have hj : (fib univ f x).card ≤ g * (fib univ L.move x).card := by
    unfold vol at hu; exact_mod_cast hu.le
  exact hj.trans (Nat.mul_le_mul_left _ (card_le_card hs))

noncomputable def light (P : List (Layer α)) (g : ℕ) :=
  univ.filter fun x => toll P x < log g

theorem many_light {g k : ℕ} (hg : 2 ≤ g) (hs : Fintype.card α ≤ g^k)
    (hτ : 0 ≤ τ) (ht : (P.length:ℝ)*τ*k ≤ 1/8)
    (hc : cost τ P ≤ P.length * (τ * (Fintype.card α * log (Fintype.card α)))) :
    7 * Fintype.card α ≤ 8 * (light P g).card := by
  by_cases hα : Nonempty α
  · have hl := log_pos (show (1:ℝ) < g by exact_mod_cast (show 1 < g by omega))
    have hn : (0:ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    have hu := log_le_log hn (show (Fintype.card α:ℝ) ≤ (g:ℝ)^k by exact_mod_cast hs)
    rw [log_pow] at hu
    have he : (((light P g)ᶜ).card:ℝ) * log g ≤ ∑ x, toll P x := by
      rw [← nsmul_eq_mul, ← sum_const]
      refine (sum_le_sum ?_).trans (sum_le_sum_of_subset_of_nonneg (subset_univ _)
        (fun x _ _ => toll_nn P x))
      intro x hx
      exact le_of_not_gt (fun h => (mem_compl.mp hx) (mem_filter.mpr ⟨mem_univ _, h⟩))
    have hi : (((light P g)ᶜ).card:ℝ) ≤ (Fintype.card α:ℝ)/8 := by
      apply le_of_mul_le_mul_right _ hl
      have h₁ := mul_le_mul_of_nonneg_left hu
        (show 0 ≤ (P.length:ℝ)*τ*Fintype.card α by positivity)
      have h₂ := mul_le_mul_of_nonneg_right ht (show 0 ≤ (Fintype.card α:ℝ)*log g by positivity)
      linarith only [he, toll_total hτ P, hc, h₁, h₂]
    have hh : ((light P g)ᶜ).card * 8 ≤ Fintype.card α := by
      exact_mod_cast (le_div_iff₀ (by norm_num : (0:ℝ) < 8)).mp hi
    have := card_add_card_compl (light P g)
    omega
  have : IsEmpty α := not_nonempty_iff.mp hα
  simp

end Tower

end

/-! ## A projection meets few root cells on the low-cost vertices -/

section
variable {α β γ : Type}

open Real
namespace Tower
variable [Fintype α] {D U : Finset α} {A : Tag α} {x y : α} {b : ℝ}

variable {g : ℕ} {f : α → β} {v : α → γ}

theorem heavy_bound (hc : ∀ x ∈ D, Heavy A f g x) (hv : Finer v f) (z : γ) :
    (vals (bucket D v z) A).card ≤ g := by
  let T := vals (bucket D v z) A
  rcases T.eq_empty_or_nonempty with ht|⟨b, hb⟩
  · change T.card ≤ g
    simp [ht]
  obtain ⟨x, hx, rfl⟩ := mem_vals.mp hb
  let S := fib univ f x
  have hs : 0 < S.card := card_pos.mpr ⟨x, self_mem_fib _ (mem_univ _)⟩
  have h (b) (hb : b ∈ T) : S.card ≤ g * (bucket S A b).card := by
    obtain ⟨y, hy, rfl⟩ := mem_vals.mp hb
    have he := hv ((mem_bucket.mp hy).2.trans (mem_bucket.mp hx).2.symm)
    have hf : fib univ f y = S := congrArg (bucket univ f) he
    have hj : fib univ (fun a => (A a, f a)) y = bucket S A (A y) := by
      ext a
      simp [S, fib, he, and_comm]
    have hh := hc _ (mem_bucket.mp hy).1
    rwa [Heavy, hf, hj] at hh
  have ht : T ⊆ vals S A := by
    intro b hb
    obtain ⟨y, hy, rfl⟩ := mem_vals.mp hb
    apply val_mem
    exact mem_bucket.mpr ⟨mem_univ _, hv ((mem_bucket.mp hy).2.trans (mem_bucket.mp hx).2.symm)⟩
  apply Nat.le_of_mul_le_mul_right _ hs
  have he := sum_le_sum h
  rw [sum_const, smul_eq_mul, ← mul_sum] at he
  apply he.trans
  exact Nat.mul_le_mul_left _ ((sum_le_sum_of_subset ht).trans_eq (card_by S A))

omit [Fintype α] in
theorem incidences (D U : Finset α) (h : D ⊆ U) (v : α → β) (A : α → γ) (b : γ) :
    (vals (bucket D A b) v).card =
      ∑ z ∈ vals U v, if z ∈ vals (bucket D A b) v then 1 else 0 := by
  have ht : (vals U v).filter (fun z => z ∈ vals (bucket D A b) v) =
      vals (bucket D A b) v := by
    ext z
    rw [mem_filter]
    refine and_iff_right_of_imp (fun hz => ?_)
    obtain ⟨x, hx, rfl⟩ := mem_vals.mp hz
    exact val_mem v (h (mem_bucket.mp hx).1)
  rw [← card_filter, ht]

omit [Fintype α] in
theorem incidences_swap (D U : Finset α) (h : D ⊆ U) (v : α → β) (A : α → γ) :
    (∑ b ∈ vals U A, (vals (bucket D A b) v).card) =
      ∑ z ∈ vals U v, (vals (bucket D v z) A).card := by
  simp_rw [incidences D U h v A, incidences D U h A v]
  rw [sum_comm]
  refine sum_congr rfl fun z _ => sum_congr rfl fun b _ => ?_
  have he : z ∈ vals (bucket D A b) v ↔ b ∈ vals (bucket D v z) A := by
    simp only [mem_vals, mem_bucket]
    exact exists_congr fun x => by tauto
  exact if_congr he rfl rfl

theorem projection_sum (hc : ∀ x ∈ D, Heavy A f g x) (hv : Finer v f) :
    (∑ b ∈ vals univ A, (vals (bucket D A b) v).card) ≤
      g * (vals univ v).card := by
  rw [incidences_swap _ _ (subset_univ _)]
  exact (sum_le_sum (fun z _ => heavy_bound hc hv z)).trans_eq
    (by rw [sum_const, smul_eq_mul, mul_comm])

end Tower

end

/-! ## Choosing the root cell and retaining all projection gains -/

section
variable {α ι : Type} {k : ℕ}

open Real
namespace Tower
variable [Fintype α] {D : Finset α} {A : Tag α} {x : α} {τ b : ℝ} {P : List (Layer α)}

variable {g : ℕ} [Fintype ι] {σ : ι → Type}

theorem root_select [Nonempty α] (v : ∀ i : ι, α → σ i)
    (hg : 0 < g) (hg' : 8 * Fintype.card ι ≤ g)
    (he : ∀ i, g^4 * (vals univ (v i)).card ≤ Fintype.card α)
    (hd : 7 * Fintype.card α ≤ 8 * D.card)
    (h : ∀ i, (∑ b ∈ vals univ A, (vals (bucket D A b) (v i)).card) ≤
          g * (vals univ (v i)).card) :
    ∃ x, (fib univ A x).card ≤ 2 * (fib D A x).card ∧
      ∀ i, 4*g^2 * (vals (fib D A x) (v i)).card ≤ (fib univ A x).card := by
  let S := vals univ A
  let H b := ∑ i, (vals (bucket D A b) (v i)).card
  have hh : 8*g^2 * (∑ b ∈ S, H b) ≤ Fintype.card α := by
    apply Nat.le_of_mul_le_mul_left _ hg
    unfold H
    rw [sum_comm, ← mul_assoc, mul_sum]
    have hu (i) (_ : i ∈ (univ : Finset ι)) :
        g * (8*g^2) * (∑ b ∈ S, (vals (bucket D A b) (v i)).card) ≤
          8 * Fintype.card α := by
      apply (Nat.mul_le_mul_left _ (h i)).trans
      convert Nat.mul_le_mul_left 8 (he i) using 1
      ring
    apply (sum_le_sum hu).trans
    rw [sum_const, smul_eq_mul, card_univ, ← mul_assoc, mul_comm _ 8]
    exact Nat.mul_le_mul_right _ hg'
  have hm : ∃ b ∈ S, (bucket univ A b).card + 4*g^2 * H b < 2 * (bucket D A b).card := by
    by_contra! hf
    have hl := sum_le_sum hf
    rw [← mul_sum, sum_add_distrib, ← mul_sum] at hl
    unfold S at hl hh
    rw [card_by_of_subset A (subset_univ D), card_by, card_univ] at hl
    rw [show 8*g^2 = 2*(4*g^2) by ring, mul_assoc] at hh
    have := Fintype.card_pos (α := α)
    omega
  obtain ⟨b, hb, ht⟩ := hm
  obtain ⟨x, _, rfl⟩ := mem_vals.mp hb
  have hu := card_le_card (bucket_mono (subset_univ D) A (A x))
  refine ⟨x, by unfold fib; omega, fun i => ?_⟩
  have h₁ : (vals (fib D A x) (v i)).card ≤ H (A x) :=
    single_le_sum (f := fun j => (vals (bucket D A (A x)) (v j)).card)
      (fun _ _ => Nat.zero_le _) (mem_univ i)
  exact (Nat.mul_le_mul_left _ h₁).trans (by unfold fib; omega)

variable {k : ℕ} {J : Type} [Fintype J] {ρ : J → Type}

omit [Fintype ι] in
theorem choose_cell [Nonempty α] (f : ∀ i : ι, α → σ i) (v : ∀ j : J, α → ρ j)
    (hg : 2 ≤ g) (hg' : 8 * Fintype.card J ≤ g)
    (hs : Fintype.card α ≤ g^k)
    (hv : ∀ j, ∃ i, Finer (v j) (f i))
    (he : ∀ j, g^4 * (vals univ (v j)).card ≤ Fintype.card α)
    (hn : Nested P) (hl : ∀ i, canon (f i) ∈ P.map Layer.tag)
    (hτ : 0 ≤ τ) (ht : (P.length:ℝ)*τ*k ≤ 1/8)
    (hc : cost τ P ≤ P.length * (τ * (Fintype.card α * log (Fintype.card α)))) :
    ∃ (x : α) (D : Finset α), D ⊆ fib univ (base P) x ∧
      (fib univ (base P) x).card ≤ 2 * D.card ∧
      ∀ j, 4*g^2 * (vals D (v j)).card ≤ (fib univ (base P) x).card := by
  have h (j : J) : ∀ x ∈ light P g, Heavy (base P)
      (f (hv j).choose) g x :=
    fun _ hx => heavy (by omega) hn (hl _) (mem_filter.mp hx).2
  obtain ⟨x, hx, hx'⟩ := root_select v (by omega) hg' he (many_light hg hs hτ ht hc)
    (fun j => projection_sum (h j) (hv j).choose_spec)
  exact ⟨x, _, bucket_mono (subset_univ _) _ _, hx, hx'⟩

end Tower

end

/-! ## Transporting the walk to a finite subtype -/

section
variable {α γ : Type}

open Real
variable {s t u : Finset α} {f g h : α → ℝ} {p q C K : ℝ}

variable {x : α}

variable {R : List (Tag α)}

variable {χ : α → γ} {D : Tag α}

theorem mean_subtype (s : Finset α) (f : α → ℝ) :
    (𝔼 x : ↥s, f x.val) = 𝔼 x ∈ s, f x :=
  expect_nbij Subtype.val (fun x _ => x.property) (fun _ _ => rfl)
    Subtype.val_injective.injOn (fun x hx => ⟨⟨x, hx⟩, mem_univ _, rfl⟩)

noncomputable def rebase (t : Finset α) (D : Tag α) : Tag ↥t :=
  canon (fun x => D x.val)

theorem walk_subtype (s : Finset α) (R : List (Tag α)) {v : ↥s → ℝ}
    (he : ∀ x, v x = f x.val) (x : ↥s) :
    walk univ (R.map (rebase s)) v x = walk s R f x.val := by
  induction R generalizing x with
  | nil => exact he _
  | cons D R ih =>
    rw [List.map_cons, walk_cons, walk_cons, avg, avg, rebase, fib_canon]
    refine expect_nbij Subtype.val (fun y hy => ?_) (fun _ _ => ih _)
      Subtype.val_injective.injOn (fun y hy => ?_)
    · exact mem_bucket.mpr ⟨y.property, (mem_bucket.mp hy).2⟩
    exact ⟨⟨y, (mem_bucket.mp hy).1⟩, mem_bucket.mpr ⟨mem_univ _, (mem_bucket.mp hy).2⟩, rfl⟩

theorem Improves.subtype (h : Improves s R p q C) :
    Improves univ (R.map (rebase s)) p q C := by
  intro v hv
  let f (x) := if hx : x ∈ s then v ⟨x, hx⟩ else 0
  have he (x : ↥s) : v x = f x.val := by simp [f, x.property]
  have hm : (𝔼 x ∈ s, f x) = 𝔼 x, v x := by
    rw [← mean_subtype]
    exact expect_congr rfl fun x _ => (he x).symm
  have hf (x) (hx : x ∈ s) : 0 ≤ f x := (hv ⟨x, hx⟩ (mem_univ _)).trans_eq (he _)
  obtain ⟨g, hg, hg', ht⟩ := h _ hf
  refine ⟨fun x => g x.val, fun x _ => hg _ x.property,
    (mean_subtype s g).le.trans (hg'.trans_eq hm), fun x _ => ?_⟩
  rw [walk_subtype (f := fun x => f x^p) _ _ (fun y => congrArg (· ^ p) (he y)), ← hm]
  exact ht _ x.property

theorem prune [Fintype γ] (hK : 0 < K)
    (hf : 2 * R.length * s.card * (Fintype.card γ:ℝ) ≤ K * u.card) (χ : α → γ) :
    ∃ t ⊆ u, u.card ≤ 2*t.card ∧ Thick s R χ t K := by
  apply trim hK
  apply le_trans _ hf
  simp only [mul_assoc]
  have he : (fuel s R χ u:ℝ) ≤ R.length * s.card * (Fintype.card γ:ℝ) :=
    by exact_mod_cast fuel_max s R χ u
  linarith

end

/-! ## Uniform improvement on a large root class -/

section
variable {α ι : Type} {d k : ℕ}

open Real
variable [Fintype α] [Nonempty α] [Fintype ι] {g : ℕ} {p q C : ℝ} {σ : ι → Type}
    {f : (i : ι) → α → σ i} {J : Type} [Fintype J] {ρ : J → Type}

def Spread (p q C : ℝ) (f : (i : ι) → α → σ i) : Prop :=
  ∃ R : List (Tag α), R.length = Fintype.card ι ∧
    (∀ D ∈ R, ∃ i, Finer D (f i)) ∧ Improves univ R p q C

namespace Tower

theorem improve_root (k : ℕ) (ι : Type) [Fintype ι] [Nonempty ι] :
    ∃ p q C : ℝ, 1/2 < p ∧ p < 1 ∧ 0 < q ∧ q < p ∧ 1 ≤ C ∧
    ∀ {α J : Type} [Fintype α] [Nonempty α] [Fintype J] {σ : ι → Type} {ρ : J → Type}
      (f : (i : ι) → α → σ i) (v : (j : J) → α → ρ j) {g : ℕ},
      2 ≤ g → 8 * Fintype.card J ≤ g → Fintype.card α ≤ g^k →
      (∀ j, ∃ i, Finer (v j) (f i)) →
      (∀ j, g^4 * (vals univ (v j)).card ≤ Fintype.card α) →
      ∃ (R : List (Tag α)) (s u : Finset α),
        R.length = Fintype.card ι ∧ (∀ D ∈ R, ∃ i, Finer D (f i)) ∧
        Improves s R p q C ∧ s.Nonempty ∧ u ⊆ s ∧ s.card ≤ 2*u.card ∧
        ∀ j, 4*g^2 * (vals u (v j)).card ≤ s.card := by
  let d := Fintype.card ι
  have hd : 0 < d := Fintype.card_pos
  let τ := (1:ℝ) / (8 * ((d:ℝ)*k + 1))
  have hτ : 0 < τ := by unfold τ; positivity
  have hτ' : τ ≤ 1 := by
    unfold τ
    rw [div_le_iff₀ (by positivity)]
    nlinarith [(show (0:ℝ) ≤ d*k by positivity)]
  have ht : (d:ℝ)*τ*k ≤ 1/8 := by
    unfold τ
    field_simp
    nlinarith
  obtain ⟨b, hb, hb', he⟩ := mix_exponent hτ hτ' d
  obtain ⟨p, hp, hp'⟩ := exists_between hb
  obtain ⟨q, C, _, hq, hq', hC, h⟩ := improve_all d hp hp' hb'
    (one_le_exp (by norm_num : (0:ℝ) ≤ 2))
  refine ⟨p, q, C, hp, hp'.trans_le hb', hq hd, hq', hC, ?_⟩
  intro α J fi na fj σ ρ f v g hg hg' hs hv hV
  let M := (univ : Finset ι).toList.map fun i => canon (f i)
  have hm : M.length = d := by simp [M, d]
  obtain ⟨P, hP, hbP, hc⟩ := optimal τ M
  have hlen : P.length = d := by rw [← List.length_map (f := Layer.tag), hP, hm]
  have hn : ∀ i, canon (f i) ∈ P.map Layer.tag := fun i => by
    rw [hP]
    exact List.mem_map.mpr ⟨i, by simp, rfl⟩
  obtain ⟨x, U, hu, hu', hU⟩ := choose_cell f v hg hg' hs hv hV hbP.nested hn hτ.le
    (by rw [hlen]; exact ht) (by rw [hlen, ← hm]; exact hc)
  have hh := h hlen hbP.nested (hbP.effective hτ.le hb hb' (by rwa [hlen])) x
  refine ⟨moves P, fib univ (base P) x, U, by simpa [moves] using hlen, ?_, hh,
    ⟨x, self_mem_fib _ (mem_univ _)⟩, hu, hu', hU⟩
  intro D hD
  obtain ⟨B, hB, hf⟩ := move_tag D hD
  rw [hP] at hB
  obtain ⟨i, _, rfl⟩ := List.mem_map.mp hB
  exact ⟨i, fun _ _ he => canon_eq.mp (hf he)⟩

end Tower

end

/-! ## Rebasing after discarding poorly represented projections -/

section
variable {α ι : Type} {k : ℕ}

open Real
variable [Fintype α] [Nonempty α] [Fintype ι] {g : ℕ} {p q C : ℝ} {σ : ι → Type}
    {f : (i : ι) → α → σ i} {J : Type} [Fintype J] {ρ : J → Type}

theorem spread_select (k : ℕ) (ι : Type) [Fintype ι] [Nonempty ι] :
    ∃ p q C : ℝ, 1/2 < p ∧ p < 1 ∧ 0 < q ∧ q < p ∧ 1 ≤ C ∧
    ∀ {α J : Type} [Fintype α] [Nonempty α] [Fintype J] {σ : ι → Type} {ρ : J → Type}
      (f : (i : ι) → α → σ i) (v : (j : J) → α → ρ j) {g : ℕ},
      2 ≤ g → 8 * Fintype.card J ≤ g → Fintype.card α ≤ g^k →
      (∀ j, ∃ i, Finer (v j) (f i)) →
      (∀ j, g^4 * (vals univ (v j)).card ≤ Fintype.card α) →
      ∃ (t : Finset α), t.Nonempty ∧ Spread p q C (fun i (x : ↥t) => f i x.val) ∧
        ∀ j, g^2 * (vals t (v j)).card ≤ t.card := by
  obtain ⟨p, q, C, hp, hp', hq, hq', hC, h⟩ := Tower.improve_root k ι
  let K := (4:ℝ) * Fintype.card ι
  have hι : (1:ℝ) ≤ Fintype.card ι := Nat.one_le_cast.mpr Fintype.card_pos
  have hK : 1 ≤ K := by unfold K; linarith
  refine ⟨p, q, K^Fintype.card ι * C, hp, hp', hq, hq',
    one_le_mul_of_one_le_of_one_le (one_le_pow₀ hK) hC, ?_⟩
  intro α J fi na fj σ ρ f v g hg hg' hs hv hV
  obtain ⟨R, s, u, hR, hD, hi, hn, hu, hu', hU⟩ := h f v hg hg' hs hv hV
  let χ (_ : α) := ()
  have hf : 2 * R.length * s.card * (Fintype.card Unit:ℝ) ≤ K * u.card := by
    rw [hR, Fintype.card_unit, Nat.cast_one, mul_one]
    have he : (s.card:ℝ) ≤ 2*u.card := by exact_mod_cast hu'
    unfold K
    linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  have hk := zero_lt_one.trans_le hK
  obtain ⟨t, ht, ht', hh⟩ := prune hk hf χ
  have htn : t.Nonempty := card_pos.mp (by have := card_pos.mpr hn; omega)
  have hi' := (hi.trim hh (ht.trans hu) hk.le (zero_le_one.trans hC) hq'.le).subtype
  rw [hR] at hi'
  refine ⟨t, htn, ⟨_, by simpa using hR, ?_, hi'⟩, fun j => ?_⟩
  · intro D hd
    obtain ⟨E, he, rfl⟩ := List.mem_map.mp hd
    obtain ⟨A, ha, rfl⟩ := List.mem_map.mp he
    obtain ⟨i, hf⟩ := hD _ ha
    refine ⟨i, fun x y he => hf ?_⟩
    simpa [rebase, χ] using he
  have hle : vals t (v j) ⊆ vals u (v j) := by
    intro z hz
    obtain ⟨x, hx, rfl⟩ := mem_vals.mp hz
    exact val_mem _ (ht hx)
  apply (Nat.mul_le_mul_left _ (card_le_card hle)).trans
  have h₁ := hU j
  rw [mul_assoc] at h₁
  omega

end

end
end VC
