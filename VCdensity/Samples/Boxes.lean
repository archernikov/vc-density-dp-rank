module

public import VCdensity.Samples.Maximality

/-! # Frequent colors and small truth cells -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Controlling rare colors by conditional frequencies -/

section
variable {α β γ ι : Type} {k : ℕ}

variable [Fintype α] [Nonempty α] {q : ℕ} {δ η ε : ℝ}

def Sparse [Fintype ι] {σ : ι → Type} (f : (i : ι) → α → σ i) (ε δ : ℝ) : Prop :=
  ∀ (S : α → Prop) (P : ι → α → Prop),
    (∀ i x y, f i x = f i y → P i x → P i y) →
    (∀ x, S x → ∀ i, P i x) →
    pr S ≤ δ → pr S ≤ ε * ∑ i, pr (P i)

def Rare (c : α → γ) (δ : ℝ) (x : α) := pr (fun a => c a = c x) ≤ δ

omit [Nonempty α] in
theorem rare_perm (c : α → γ) (δ : ℝ) (e : Equiv.Perm α) :
    pr (Rare (c ∘ e) δ) = pr (Rare c δ) := by
  refine Fintype.expect_equiv e _ _ fun x => congrArg bit (propext ?_)
  unfold Rare
  exact iff_of_eq (congrArg (· ≤ δ) (Fintype.expect_equiv e _ _ fun _ => rfl))

theorem ineligible (f : α → β) (c : α → γ) (b : γ) (hη : 0 ≤ η) :
    pr (fun x => ¬Eligible f c η x b ∧ c x = b) ≤ η := by
  rw [pr, freq, expect_le_iff_sum_le_mul univ_nonempty]
  rw [← card_by univ f, Nat.cast_sum, mul_sum, ← sum_by univ f]
  refine sum_le_sum fun y _ => ?_
  let s := bucket univ f y
  by_cases h : η * s.card ≤ ((s.filter fun z => c z = b).card : ℝ)
  · apply le_trans (b := 0)
    · refine sum_nonpos fun x hx => ?_
      have he : Eligible f c η x b := by unfold Eligible; rwa [fib_eq hx]
      rw [bit_zero (fun hh => hh.1 he)]
    positivity
  rw [← sum_bit] at h
  apply le_trans _ (le_of_not_ge h)
  exact sum_le_sum fun _ _ => bit_mono And.right

omit [Nonempty α] in
theorem pr_bound_sum [Fintype ι] (p : ι → α → Prop) {k : ℝ}
    (h : ∀ i, pr (p i) ≤ k) :
    (∑ i, pr (p i)) ≤ Fintype.card ι * k := by
  rw [← card_univ]
  exact sum_le_card_mul (fun i _ => h i)

omit [Nonempty α] in
theorem pr_bound_union [Fintype ι] (p : α → ι → Prop) {k : ℝ}
    (h : ∀ i, pr (fun x => p x i) ≤ k) :
    pr (fun x => ∃ i, p x i) ≤ Fintype.card ι * k :=
  (pr_any _).trans (pr_bound_sum _ h)

variable [Fintype γ]

theorem ineligible_any (f : α → β) (c : α → γ) (hη : 0 ≤ η) :
    pr (fun x => ¬Eligible f c η x (c x)) ≤ Fintype.card γ * η := by
  refine le_trans ?_ (pr_bound_union (fun x b => ¬Eligible f c η x b ∧ c x = b)
    fun b => ineligible f c b hη)
  exact pr_split (fun x h => ⟨c x, h, rfl⟩)

noncomputable def options (f : α → β) (c : α → γ) (η : ℝ) (x : α) :=
  univ.filter (Eligible f c η x)

omit [Nonempty α] in
theorem options_eq {f : α → β} (c : α → γ) (η : ℝ) {x y} (he : f x = f y) :
    options f c η x = options f c η y := by
  ext b
  simp only [options, mem_filter, Eligible, fib, he]

variable [Fintype ι] {σ : ι → Type} {f : (i : ι) → α → σ i}

theorem pr_overlap (p : γ → α → Prop) (h : ∀ a, (univ.filter fun b => p b a).card ≤ q) :
    (∑ b, pr (p b)) ≤ q := by
  unfold pr freq
  rw [← expect_sum_comm]
  apply expect_le univ_nonempty
  intro a _
  rw [sum_bit]
  exact_mod_cast h a

theorem Sparse.rare (hδ : 0 ≤ δ) (hs : Sparse f ε δ) (hε : 0 ≤ ε) (c : α → γ)
    (P : γ → ι → α → Prop) (hf : ∀ b i x y, f i x = f i y → P b i x → P b i y)
    (hq : ∀ i x, (univ.filter fun b => P b i x).card ≤ q) :
    pr (fun x => Rare c δ x ∧ ∀ i, P (c x) i x) ≤ ε * (Fintype.card ι * (q:ℝ)) := by
  let R (x : α) (b : γ) := c x = b ∧ Rare c δ x ∧ ∀ i, P b i x
  have hh (b) : pr (fun x => R x b) ≤ δ := by
    by_cases he : ∃ x, R x b
    · obtain ⟨x, rfl, hx, _⟩ := he
      exact le_trans (pr_split (fun y h => h.1)) hx
    push Not at he
    simp [pr, freq, he, hδ]
  have hr (b) := hs (fun x => R x b) (P b) (hf b) (fun _ h => h.2.2) (hh b)
  apply le_trans (b := pr (fun x => ∃ b, R x b)) (pr_split fun x h => ⟨c x, rfl, h⟩)
  apply ((pr_any R).trans (sum_le_sum fun b _ => hr b)).trans
  rw [← mul_sum, sum_comm, ← card_univ]
  exact mul_le_mul_of_nonneg_left (sum_le_card_mul fun i _ =>
    pr_overlap (fun b => P b i) (hq i)) hε

end

/-! ## A frequent common projection and set of colors -/

section
variable {α γ ι κ : Type}

variable [Fintype α] [Nonempty α] [Fintype ι] [Fintype γ] {q : ℕ} {c δ η ε : ℝ} {σ : ι → Type}
    {f : (i : ι) → α → σ i}

def Many (f : (i : ι) → α → σ i) (w : α → γ) (η : ℝ) (q : ℕ) (x : α) (z : ι × Finset γ) : Prop :=
  q ≤ z.2.card ∧ ∀ b ∈ z.2, Eligible (f z.1) w η x b

theorem filter_card_aux (p : γ → Prop) (S : Finset γ)
    (hp : ∀ b, p b → b ∈ S ∧ S.card < q) : (univ.filter p).card ≤ q := by
  rcases (univ.filter p).eq_empty_or_nonempty with he|⟨b, hb⟩
  · simp [he]
  exact (card_le_card (show univ.filter p ⊆ S from fun x hx =>
    (hp x (mem_filter.mp hx).2).1)).trans (hp b (mem_filter.mp hb).2).2.le

theorem Sparse.many (hs : Sparse f ε δ) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (he : ε * (Fintype.card ι * (q:ℝ)) ≤ c/4)
    (hh : Fintype.card ι * (Fintype.card γ * η) ≤ c/4)
    {w : α → γ} (hw : c ≤ pr (Rare w δ)) :
    c/2 ≤ pr (fun x => ∃ z, Many f w η q x z) := by
  let L (i : ι) := options (f i) w η
  let P (b : γ) (i : ι) (x : α) := b ∈ L i x ∧ (L i x).card < q
  have hr := hs.rare (q := q) hδ hε w P (fun b i x y h => by
    simp only [P, L, options_eq w η h, imp_self]) (by
    intro i x
    exact filter_card_aux (fun b => P b i x) (L i x) (fun _ h => h))
  let H (x) := ∃ i, ¬Eligible (f i) w η x (w x)
  have hp : pr H ≤ c/4 := (pr_bound_union (fun x i => ¬Eligible (f i) w η x (w x))
    (fun i => ineligible_any (f i) w hη)).trans hh
  let J (x) := ∃ z, Many f w η q x z
  have hl (x) (hx : Rare w δ x) : H x ∨ J x ∨ (Rare w δ x ∧ ∀ i, P (w x) i x) := by
    by_cases h : H x
    · exact Or.inl h
    by_cases hj : J x
    · exact Or.inr (Or.inl hj)
    refine Or.inr (Or.inr ⟨hx, fun i => ⟨mem_filter.mpr ⟨mem_univ _, ?_⟩, ?_⟩⟩)
    · exact of_not_not fun he => h ⟨i, he⟩
    exact lt_of_not_ge fun ht => hj ⟨(i, L i x), ht, fun _ hb => (mem_filter.mp hb).2⟩
  have hle := (hw.trans (pr_split hl)).trans ((pr_or _ _).trans
    (add_le_add (le_refl _) (pr_or _ _)))
  change c/2 ≤ pr J
  linarith

omit [Nonempty α] in
theorem common_event [Nonempty ι] (R : α → ι → Prop) (h : c ≤ pr (fun a => ∃ i, R a i)) :
    ∃ i, c / (Fintype.card ι : ℝ) ≤ pr (fun a => R a i) := by
  obtain ⟨i, _, hi⟩ := exists_le_of_le_expect (s := univ)
    (f := fun i => pr (fun a => R a i)) univ_nonempty
    (show c / (Fintype.card ι : ℝ) ≤ _ by
      rw [Fintype.expect_eq_sum_div_card]
      exact div_le_div_of_nonneg_right (h.trans (pr_any R)) (by positivity))
  exact ⟨i, hi⟩

set_option maxHeartbeats 500000 in
theorem Sparse.frequent {a₀ : ℝ} [Fintype κ] [Nonempty ι] (hs : Sparse f ε δ)
    (hc : 0 < c) (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (hη : 0 ≤ η)
    (he : ε * (Fintype.card ι * (q:ℝ)) ≤ c/4)
    (hh : Fintype.card ι * (Fintype.card γ * η) ≤ c/4)
    (w : κ → α → γ) (hw : a₀ ≤ pr (fun a => c ≤ pr (Rare (w a) δ))) :
    ∃ z : ι × Finset γ, a₀*(c/2) / (Fintype.card (ι × Finset γ) : ℝ) ≤
        𝔼 x, pr (fun a => Many f (w a) η q x z) := by
  let R (y : α × κ) z := Many f (w y.2) η q y.1 z
  have h : a₀*(c/2) ≤ pr (fun y => ∃ z, R y z) := by
    apply (mul_le_mul_of_nonneg_right hw (by positivity : 0 ≤ c/2)).trans
    unfold pr freq
    rw [expect_mul, mean_prod (fun x a => bit (∃ z, R (x, a) z)),
      expect_comm (univ : Finset α) (univ : Finset κ)]
    refine expect_le_expect fun a _ => ?_
    change bit (c ≤ pr (Rare (w a) δ)) * (c/2) ≤ pr (fun x => ∃ z, R (x, a) z)
    by_cases ha : c ≤ pr (Rare (w a) δ)
    · rw [bit_one ha, one_mul]
      exact hs.many (w := w a) (q := q) (η := η) (c := c) hδ hε hη he hh ha
    rw [bit_zero ha, zero_mul]
    exact freq_nonneg _ _
  obtain ⟨z, hz⟩ := common_event R h
  refine ⟨z, hz.trans_eq ?_⟩
  exact mean_prod (fun x a => bit (R (x, a) z))

end

/-! ## Positive density implies a box of any fixed side length -/

section
variable {α β : Type} {n d : ℕ}

variable {c : ℝ} {l s : ℕ}

theorem many_good [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (P : α → β → Prop) (hc : 0 < c) (he : c ≤ 𝔼 a, pr (P a)) (l : ℕ) :
    c/2 * (c/2)^l ≤ 𝔼 y : Fin l → β, pr (fun a => ∀ i, P a (y i)) := by
  have hm := mean_high (fun a => pr (P a)) hc.le (fun a => freq_le _ _) he
  apply (mul_le_mul_of_nonneg_right hm (by positivity : 0 ≤ (c/2)^l)).trans
  unfold pr freq
  rw [expect_mul, expect_comm (univ : Finset (Fin l → β)) univ]
  apply expect_le_expect
  intro a _
  change bit (c/2 ≤ pr (P a)) * _ ≤ pr (fun y : Fin l → β => ∀ i, P a (y i))
  rw [pr_all_same]
  by_cases h : c/2 ≤ pr (P a)
  · rw [bit_one h, one_mul]
    exact pow_le_pow_left₀ (by positivity) h _
  rw [bit_zero h, zero_mul]
  exact pow_nonneg (freq_nonneg _ _) _

theorem many_distinct [Fintype α] [Fintype β] [Nonempty α] [Nonempty β]
    (P : α → β → Prop) (hc : 0 < c) (he : c ≤ 𝔼 a, pr (P a))
    (hβ : (l:ℝ)^2 / Fintype.card β < c/4 * (c/2)^l) :
    ∃ y : Fin l ↪ β, c/4 * (c/2)^l ≤ pr (fun a => ∀ i, P a (y i)) := by
  let d := c/4 * (c/2)^l
  by_contra! h
  have hu (y : Fin l → β) :
      pr (fun a => ∀ i, P a (y i)) ≤ d + bit (¬Function.Injective y) := by
    by_cases hi : Function.Injective y
    · exact (h ⟨y, hi⟩).le.trans (le_add_of_nonneg_right (bit_nonneg _))
    rw [bit_one hi]
    exact (freq_le _ _).trans (le_add_of_nonneg_left (by unfold d; positivity))
  have hh := (many_good P hc he l).trans (expect_le_expect fun y _ => hu y)
  rw [expect_add_distrib, Fintype.expect_const] at hh
  have hl := (collision (α := β) l).trans_lt hβ
  change c/2 * (c/2)^l ≤ d + pr (fun y : Fin l → β => ¬Function.Injective y) at hh
  unfold d at hh
  linarith

theorem dense_box (s l : ℕ) (hc : 0 < c) :
    ∀ᶠ n : ℕ in atTop, ∀ P : (Fin s → Fin n) → Prop, c ≤ pr P →
      ∃ b : Fin s → Fin l ↪ Fin n, ∀ q : Fin s → Fin l, P (fun i => b i (q i)) := by
  induction s generalizing c with
  | zero =>
    exact Eventually.of_forall fun _ _ h => by
      obtain ⟨x, hx⟩ := pr_positive (hc.trans_le h)
      refine ⟨Fin.elim0, fun q => ?_⟩
      rwa [Subsingleton.elim (fun i => (Fin.elim0 i : Fin l ↪ _) (q i)) x]
  | succ s ih =>
    have hd : 0 < c/4 * (c/2)^l := by positivity
    filter_upwards [ih hd, eventually_gt_atTop 0,
      (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
        (eventually_gt_atTop ((l:ℝ)^2/(c/4*(c/2)^l)))] with n hn hp ht
    let : NeZero n := ⟨hp.ne'⟩
    intro P hP
    have ht' : (l:ℝ)^2 / Fintype.card (Fin n) < c/4 * (c/2)^l := by
      rw [Fintype.card_fin, div_lt_iff₀ (by positivity), mul_comm]
      exact (div_lt_iff₀ hd).mp ht
    let Q (x : Fin s → Fin n) (a : Fin n) := P (Fin.cons a x)
    rw [pr, freq, mean_cons, expect_comm] at hP
    obtain ⟨y, hy⟩ := many_distinct Q hc hP ht'
    obtain ⟨b, hb⟩ := hn _ hy
    refine ⟨Fin.cons y b, fun q => ?_⟩
    have hh := hb (Fin.tail q) (q 0)
    have hq : (fun i => (Fin.cons y b : Fin (s+1) → Fin l ↪ Fin n) i (q i)) =
        Fin.cons (y (q 0)) (fun i => b i (Fin.tail q i)) := by
      funext i
      cases i using Fin.cases <;> rfl
    rw [hq]
    exact hh

end

/-! ## Selecting one box for many vertices -/

section
variable {α : Type} {n : ℕ}

open FirstOrder FirstOrder.Language
variable {e l s : ℕ}

variable {g B : ℕ}

abbrev Box (s l n : ℕ) := Fin s → Fin l ↪ Fin n

def DenseBox (s l n : ℕ) (a : ℝ) :=
  ∀ P : Choice s n → Prop, a ≤ pr P →
    ∃ b : Box s l n, ∀ q : Choice s l, P (fun i => b i (q i))

theorem common_box [Fintype α] [Nonempty α] {a η : ℝ}
    (R : α → Choice s n → Prop) (ha : 0 < a)
    (h : a ≤ 𝔼 x, pr (R x)) (hl : l ≤ n) (hb : DenseBox s l n (a/2))
    (hg : (Fintype.card (Box s l n) : ℝ) ≤ g * (η * (a/2))) :
    ∃ (b : Box s l n) (S : Finset α),
      (Fintype.card α : ℝ) ≤ g * (η * S.card) ∧
      ∀ x ∈ S, ∀ q : Choice s l, R x (fun i => b i (q i)) := by
  let : Nonempty (Box s l n) := ⟨fun _ => Fin.castLEEmb hl⟩
  let P (x : α) (b : Box s l n) := ∀ q : Choice s l, R x (fun i => b i (q i))
  have he := mean_high (fun x => pr (R x)) ha.le (fun _ => freq_le _ _) h
  have hh : a/2 ≤ pr (fun x => ∃ b, P x b) :=
    he.trans (pr_split (fun x hx => hb _ hx))
  obtain ⟨b, hb⟩ := common_event P hh
  let S := univ.filter (fun x => P x b)
  refine ⟨b, S, ?_, fun _ hx => (mem_filter.mp hx).2⟩
  rw [pr, freq_eq, card_univ] at hb
  have ht : (0:ℝ) < Fintype.card (Box s l n) := Nat.cast_pos.mpr Fintype.card_pos
  have ht' : (0:ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
  have hu := ((div_le_div_iff₀ ht ht').mp hb).trans (mul_le_mul_of_nonneg_left hg (Nat.cast_nonneg _))
  apply le_of_mul_le_mul_left _ (half_pos ha)
  convert hu using 1
  unfold S
  ring_nf
  congr 4
  ext x
  simp

theorem schedule {a η : ℝ} (ha : 0 < a) (hη : 0 < η) (s l B : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ g : ℕ, n^n ≤ g →
      B ≤ g ∧ l ≤ n ∧ DenseBox s l n (a/2) ∧
        (Fintype.card (Box s l n) : ℝ) ≤ g * (η * (a/2)) := by
  have hp : 0 < η * (a/2) := by positivity
  filter_upwards [dense_box s l (half_pos ha), eventually_ge_atTop (l*s+1),
    eventually_ge_atTop B, eventually_ge_atTop l,
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
      (eventually_ge_atTop (1/(η*(a/2))))] with n hb hn hB hl ht
  intro g hg
  have hpos : 0 < n := by omega
  refine ⟨hB.trans ((Nat.le_self_pow hpos.ne' _).trans hg), hl, hb, ?_⟩
  have hc : Fintype.card (Box s l n) ≤ n^(l*s) := by
    let e (b : Box s l n) (i : Fin s) (j : Fin l) := b i j
    have hi : Function.Injective e := fun b b' he => by
      funext i; exact Function.Embedding.ext (fun j => congrFun (congrFun he i) j)
    simpa [Fintype.card_fun, pow_mul] using Fintype.card_le_of_injective e hi
  have h₁ := (div_le_iff₀ hp).mp ht
  have h₂ : Fintype.card (Box s l n) * n ≤ g :=
    (Nat.mul_le_mul_right _ hc).trans (by rw [← pow_succ]; exact (Nat.pow_le_pow_right hpos hn).trans hg)
  calc
    _ ≤ (Fintype.card (Box s l n) : ℝ) * ((n:ℝ)*(η*(a/2))) :=
      le_mul_of_one_le_right (by positivity) h₁
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast h₂) hp.le

end

/-! ## Boolean answer strings and their equality tags -/

section
variable {α : Type} {m n k r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {t : ℕ}
    {p : Set (L.Formula (Fin m))} {φ : L.Formula (Fin m ⊕ Fin k)}

variable {ψ : Scheme L m}

namespace Scheme

def xor (ψ : Scheme L m) : Scheme L m := by
  let r (t : Bool) := Sum.map (id : Fin m → Fin m) (fun z : ψ.ix × Fin m =>
    ((t, z.1), z.2))
  exact ⟨Bool × ψ.ix, ((ψ.body.relabel (r true)).iff (ψ.body.relabel (r false))).not⟩

def pair (ψ : Scheme L m) (v w : ψ.ix → Obj p M) : ψ.xor.ix → Obj p M :=
  fun z => if z.1 then v z.2 else w z.2

theorem check_xor (ψ : Scheme L m) (v w : ψ.ix → Obj p M) (x : Obj p M) :
    ψ.xor.check x (ψ.pair v w) ↔ ¬(ψ.check x v ↔ ψ.check x w) := by
  simp only [check, Test, xor, Formula.realize_not, Formula.realize_iff,
    Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  rfl

end Scheme

def answers (φ : L.Formula (Fin m ⊕ Fin k)) (b : Fin n → Fin k → M) (x : Obj p M) (j : Fin n) :=
  Holds φ x.val (b j)

def profiles (ψ : Scheme L m) (b : α → ψ.ix → Obj p M) (x : Obj p M) (j : α) :=
  ψ.check x (b j)

theorem coding_all (hr : ¬Depth T p r) (φ : L.Formula (Fin m ⊕ Fin k)) :
    ∃ ψ : Scheme L m, ∀ (N : T.ModelType.{0, 0, 0}) {α : Type} [Fintype α]
      (x : α → Obj p N), (∃ i j, x i ≠ x j) →
        ∀ {n : ℕ} (b : Fin n → Fin k → N), ∃ v : Fin n → ψ.ix → Obj p N, ∀ j,
          profiles ψ v (x j) = answers φ b (x j) := by
  obtain ⟨ψ, h⟩ := coding hr φ
  refine ⟨ψ, fun N _ _ x hx n b => ?_⟩
  choose z hz using fun i => h N x hx (b i)
  exact ⟨fun i => x ∘ z i, fun j => funext fun i => propext (hz i j)⟩

end

/-! ## An exclusive-disjunction row from many distinct Boolean patterns -/

section
variable {α : Type} {n d r : ℕ}

namespace IsolateRow

open Block

variable {l : ℕ}

def tri (a b c : α) : Fin 3 → α := Fin.cons a (Fin.cons b (fun _ => c))

theorem inc {a b c : Fin n} (h : a < b) (h' : b < c) : StrictMono (tri a b c) := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  cases i using Fin.cases with
  | zero => exact h
  | succ i => rw [Subsingleton.elim i 0]; exact h'

theorem extract (l : ℕ) :
    ∃ q : ℕ, 2 ≤ q ∧ ∀ {α : Type} (S : Finset (α → Prop)), q ≤ S.card →
      ∃ (z : Fin l → α → Prop) (u v : Fin l → α),
        (∀ i, z i ∈ S) ∧ ∀ i j, (¬ (z i (u j) ↔ z i (v j))) ↔ i = j := by
  obtain ⟨q, hq⟩ := finiteRamsey_increasing (C := Prop × Prop) 3 (l*4)
  refine ⟨q+2, by omega, ?_⟩
  intro α S hs
  have : Nonempty α := by
    by_contra! he
    have hh := S.card_le_univ
    simp at hh
    omega
  obtain ⟨w, hw⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin q) ≤ S.card by simp; omega)
  have differ (i j : Fin q) (hij : i < j) : ∃ a, ¬ (w i a ↔ w j a) := by
    by_contra! hh
    exact hij.ne (w.injective (funext fun a => propext (hh a)))
  choose! t ht using differ
  let color (p : Fin 3 → Fin q) := (w (p 2) (t (p 0) (p 1)), w (p 0) (t (p 1) (p 2)))
  obtain ⟨g, c, hg, hc⟩ := hq color
  let f := w ∘ g
  let T (i j) := t (g i) (g j)
  have h (a b d : Fin (l*4)) (ha : a < b) (hb : b < d) :
      (f d (T a b) ↔ c.1) ∧ (f a (T b d) ↔ c.2) := by
    have hh := hc _ (inc ha hb)
    exact ⟨Iff.of_eq (congrArg Prod.fst hh), Iff.of_eq (congrArg Prod.snd hh)⟩
  let e (i : Fin l) := slot (l := 3) i
  have he (i) := slot_mono (l := 3) (t := l) i
  let u (i) := T (e i 0) (e i 1)
  let v (i) := T (e i 2) (e i 3)
  have yes (i) : ∃ j : Fin 4, ¬ (f (e i j) (u i) ↔ f (e i j) (v i)) := by
    have hx : ¬ (f (e i 0) (u i) ↔ f (e i 1) (u i)) :=
      ht _ _ (hg (he i (show (0:Fin 4) < 1 by decide)))
    have hv (j : Fin 4) (hj : j < 2) : f (e i j) (v i) ↔ c.2 :=
      (h _ _ _ (he i hj) (he i (show (2:Fin 4) < 3 by decide))).2
    by_contra! hh
    exact hx ((hh 0).trans ((hv 0 (by decide)).trans ((hv 1 (by decide)).symm.trans (hh 1).symm)))
  choose j hj using yes
  refine ⟨fun i => f (e i (j i)), u, v, fun _ => hw ⟨_, rfl⟩, fun i b => ?_⟩
  rcases lt_trichotomy i b with hlt|rfl|hlt
  · have ht' (r s : Fin 4) (hrs : r < s) : f (e i (j i)) (T (e b r) (e b s)) ↔ c.2 :=
      (h _ _ _ (slot_lt hlt _ _) (he b hrs)).2
    exact iff_of_false (not_not.mpr ((ht' 0 1 (by decide)).trans (ht' 2 3 (by decide)).symm)) hlt.ne
  · exact iff_of_true (hj i) rfl
  have ht' (r s : Fin 4) (hrs : r < s) : f (e i (j i)) (T (e b r) (e b s)) ↔ c.1 :=
    (h _ _ _ (he b hrs) (slot_lt hlt _ _)).1
  exact iff_of_false (not_not.mpr ((ht' 0 1 (by decide)).trans (ht' 2 3 (by decide)).symm)) hlt.ne'

end IsolateRow

end

/-! ## A common box supplies a new row -/

section
variable {α ι : Type} {m n r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {l t s : ℕ} {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g K : ℕ}

variable [Fintype ι] [Nonempty ι] {η : ℝ} {D : Rack T p ψ θ ι n} {χ : Scheme L m}

theorem Rack.Gain.big (hg : D.Gain (g^2)) (hp : 2 ≤ g) (hn : 0 < n) : 1 < Fintype.card D.V := by
  let i := Classical.arbitrary ι
  let : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  let q := Classical.arbitrary (Choice s n)
  have ht : 1 ≤ countValues (D.proj q i) := by
    rw [countValues_eq]
    exact card_pos.mpr (univ_nonempty.image _)
  exact lt_of_lt_of_le (by nlinarith : 1 < g^2)
    ((Nat.le_mul_of_pos_right _ ht).trans (hg q i))

omit [Nonempty ι] in
theorem supplied_row [Fintype α] {q : ℕ} {v : α → χ.ix → D.X}
    (A : D.Assignment (profiles χ v))
    (z : ι × Finset (α → Prop))
    (u : Fin l → α → Prop) (r t : Fin l → α)
    (hu : ∀ i, u i ∈ z.2) (hr : ∀ i j, (¬(u i (r j) ↔ u i (t j))) ↔ i = j)
    (b : Box s l n) {S : Finset D.V}
    (hs : ∀ x ∈ S, ∀ y : Choice s l,
      Many D.drop (A.part fun i => b i (y i)) η q x z)
    (hS : (Fintype.card D.V:ℝ) ≤ g * (η * S.card))
    (hl : 0 < l) (hη : 0 < η) (hp : 0 < g) (hG : D.Gain (g^2)) (hK : D.Size g K) :
    ∃ D' : Rack T p ψ (Fin.cons χ.xor θ) (Rest z.1) l, D'.Good ∧ D'.Gain g ∧ D'.Size g K := by
  let a (j) := χ.pair (v (r j)) (v (t j))
  apply (A.narrow b).install z.1 χ.xor a u _ _ hl hη hp hS
    (fun y => hG (fun i => b i (y i))) hK
  · intro i x he j
    refine (χ.check_xor (v (r j)) (v (t j)) x).trans ?_
    change (¬(profiles χ v x (r j) ↔ profiles χ v x (t j))) ↔ _
    change profiles χ v x = u i at he
    rw [he]
    exact hr i j
  exact fun x hx y j => (hs x hx y).2 _ (hu j)

end

/-! ## Small truth cells on the matched samples -/

section
variable {γ ι : Type} {m n k r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {e l t s : ℕ} {p : Set (L.Formula (Fin m))}
    {φ : L.Formula (Fin m ⊕ Fin k)}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g B K : ℕ}

variable [Fintype ι] [Nonempty ι] {c c' η ε δ : ℝ} {D : Rack T p ψ θ ι n} {χ : Scheme L m}

def Rack.Survey.small (S : D.Survey) (φ : L.Formula (Fin m ⊕ Fin k))
    (b : Fin t → Fin k → D.N) (δ c : ℝ) (q : Choice s n) : Prop :=
  c ≤ pr (Rare (answers φ b ∘ S.w q) δ)

set_option maxHeartbeats 800000 in
theorem Peak.small_cells (H : Peak T p ψ θ ι r)
    (hr : ¬Depth T p (r+1)) (K : ℕ) (φ : L.Formula (Fin m ⊕ Fin k)) (hc : 0 < c) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ δ : ℝ, 0 < δ → ∀ (t : ℕ) (c' : ℝ), 0 < c' →
      ∀ᶠ n : ℕ in atTop, ∀ (g : ℕ), n^n ≤ g → ∀ D : Rack T p ψ θ ι n,
        D.Gain (g^2) → D.Size g K → Sparse D.drop ε δ →
        ∀ (S : D.Survey) (b : Fin t → Fin k → D.N), pr (S.small φ b δ c) < c' := by
  obtain ⟨χ, hχ⟩ := coding_all hr φ
  obtain ⟨l, B, hl, hB⟩ := H.forbid (Fin.cons χ.xor θ) K
  obtain ⟨q, hq, hex⟩ := IsolateRow.extract l
  have hi : (0:ℝ) < Fintype.card ι := Nat.cast_pos.mpr Fintype.card_pos
  let ε := c/4 / (Fintype.card ι * (q:ℝ))
  have he : 0 < ε := by have : 0 < q := (show 1 ≤ q by omega); unfold ε; positivity
  have hε : ε * (Fintype.card ι * (q:ℝ)) ≤ c/4 :=
    (div_mul_cancel₀ _ (by have : 0 < q := (show 1 ≤ q by omega); positivity)).le
  refine ⟨ε, he, fun δ hδ t c' hc' => ?_⟩
  let γ := Fin t → Prop
  let a := c'*(c/2) / (Fintype.card (ι × Finset γ) : ℝ)
  let η := c/4 / (Fintype.card ι * (Fintype.card γ:ℝ))
  have hγ : (0:ℝ) < Fintype.card γ := Nat.cast_pos.mpr Fintype.card_pos
  have hγ' : (0:ℝ) < Fintype.card (ι × Finset γ) := Nat.cast_pos.mpr Fintype.card_pos
  have ha : 0 < a := by unfold a; positivity
  have hp : 0 < η := by unfold η; positivity
  have hη : Fintype.card ι * (Fintype.card γ * η) ≤ c/4 := by
    rw [← mul_assoc, mul_comm _ η]
    exact (div_mul_cancel₀ _ (by positivity)).le
  filter_upwards [schedule ha hp s l (B+2)] with n hn
  intro g hg D hG hK hs S b
  obtain ⟨hb, hn', h₁, h₂⟩ := hn g hg
  by_contra! h
  have ht := hG.big (by omega) (by omega)
  let : Nontrivial D.V := Fintype.one_lt_card_iff_nontrivial.mp ht
  let : NeZero n := ⟨by omega⟩
  obtain ⟨x, y, hxy⟩ := exists_pair_ne D.V
  let f (y : Choice s n × D.V) := S.w y.1 y.2
  let u := Classical.arbitrary (Choice s n)
  obtain ⟨v, hv⟩ := hχ D.N f ⟨(u, x), (u, y), (S.inj _).ne hxy⟩ b
  obtain ⟨A, hA⟩ := S.assign (profiles χ v)
  have hw : c' ≤ pr (fun a => c ≤ pr (Rare (A.part a) δ)) := by
    apply h.trans
    apply pr_split
    intro a hh
    obtain ⟨e, he⟩ := hA a
    have hu : profiles χ v ∘ S.w a = answers φ b ∘ S.w a :=
      funext fun i => hv (a, i)
    rw [he, ← Function.comp_assoc, hu, rare_perm]
    exact hh
  obtain ⟨z, hz⟩ := hs.frequent hc hδ.le he.le hp.le hε hη A.part hw
  obtain ⟨b', U, hU, hu⟩ := common_box
    (fun x a => Many D.drop (A.part a) η q x z) ha hz hn' h₁ h₂
  have hu' : U.Nonempty := by
    by_contra! h'
    rw [h', Finset.card_empty, Nat.cast_zero, mul_zero, mul_zero] at hU
    exact (Nat.cast_pos.mpr Fintype.card_pos).not_ge hU
  obtain ⟨x, hx⟩ := hu'
  obtain ⟨w, y, y', hw', hw''⟩ := hex z.2 (hu x hx (fun _ => ⟨0, by omega⟩)).1
  obtain ⟨D', hd', hg', hs'⟩ := supplied_row A z w y y' hw' hw'' b' hu hU
    (by omega) hp (by omega) hG hK
  exact hB z.1 g (by omega) D' hd' hg' hs'

end

end
end VC
