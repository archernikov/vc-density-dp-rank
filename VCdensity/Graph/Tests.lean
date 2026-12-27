module

public import Mathlib.Data.Finset.Sum
public import VCdensity.Graph.Transfer

/-! # A first change in indiscernibility along a path -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Avoiding a finite family of tests by resampling one coordinate -/

section
variable {α ι : Type} {m k : ℕ}

open Function

theorem pr_update [Fintype α] [Nonempty α] (B : (Fin m → α) → Prop) (i : Fin m) :
    pr B = 𝔼 e : Fin m → α, pr (fun x => B (update e i x)) := by
  simpa only [batch, prod_const_one, one_mul, pr, freq] using
    batch_update (w := fun _ : α => (1:ℝ)) (by simp) i (fun e => bit (B e))

theorem avoid_coords [Fintype ι] {N : ℕ}
    (B : ι → (Fin m → Fin N) → Prop) (hc : Fintype.card ι * k < N)
    (h : ∀ i, ∃ j : Fin m, ∀ e : Fin m → Fin N,
      (univ.filter (fun x => B i (update e j x))).card ≤ k) :
    ∃ e, ∀ i, ¬B i e := by
  have hp : 0 < N := Nat.zero_le _ |>.trans_lt hc
  let _ := NeZero.mk hp.ne'
  have hn : (0:ℝ) < N := Nat.cast_pos.mpr hp
  have he (i) : pr (B i) ≤ (k:ℝ)/N := by
    obtain ⟨j, hj⟩ := h i
    rw [pr_update _ j]
    apply expect_le univ_nonempty
    intro e _
    rw [pr, freq_eq, card_univ, Fintype.card_fin]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hj e)) hn.le
  have hh := pr_bound_union (fun e i => B i e) he
  rw [← mul_div_assoc] at hh
  have hl := hh.trans_lt ((div_lt_one hn).mpr (by exact_mod_cast hc))
  by_contra! ht
  have ht' : pr (fun e => ∃ i, B i e) = 1 :=
    mean_const univ_nonempty (fun e _ => bit_one (ht e))
  exact hl.ne ht'

end

/-! ## A type supported by an internal set of a prescribed size -/

section
variable {α β : Type} {m n : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {M : Type} [L.Structure M]

open Limit
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {Z : ∀ n, X n → Fin m → N n}
    {V : ∀ n, Finset (X n)} {C : ∀ n, α → N n} {H : ℕ → ℝ}

open Real

noncomputable def portion (V : Finset β) (Z : β → Fin m → M) (C : α → M)
    (ψ : L.Formula (Fin m ⊕ α)) := V.filter fun x => Test ψ (Z x) C

def Fat (F : Ultrafilter ℕ) (N : ℕ → T.ModelType.{0, 0, 0}) (V : ∀ n, Finset (X n))
    (Z : ∀ n, X n → Fin m → N n) (H : ℕ → ℝ) (C : ∀ n, α → N n)
    (x : Fin m → model F N) :=
  ∀ ψ : L.Formula (Fin m ⊕ α), Test ψ x (tuple F N C) →
    ∀ᶠ n in F.toFilter, exp (-H n) ≤ mass (portion (V n) (Z n) (C n) ψ)

def Pool (F : Ultrafilter ℕ) (U V : ∀ n, Finset (X n)) (H : ℕ → ℝ) :=
  ∀ᶠ n in F.toFilter, U n ⊆ V n ∧ exp (-H n) ≤ mass (U n)

omit [∀ (n : ℕ), Nonempty (X n)] in
theorem Pool.first {η : ℝ} (hη : 0 < η) (hh : Tendsto H F.toFilter atTop)
    (hV : ∀ᶠ n in F.toFilter, η ≤ mass (V n)) : Pool F V V H := by
  filter_upwards [hV, hh.eventually (eventually_ge_atTop (-log η))] with n hn he
  exact ⟨Subset.rfl, le_trans (exp_le_exp.mpr (by linarith : -H n ≤ log η))
    ((exp_log hη).le.trans hn)⟩

theorem Pool.member {U : ∀ n, Finset (X n)} (h : Pool F U V H) :
    ∃ x : ∀ n, X n, ∀ᶠ n in F.toFilter, x n ∈ U n :=
  eventual_choice (h.mono fun _ hn => mass_pos.mp ((exp_pos _).trans_le hn.2))

omit [∀ (n : ℕ), Nonempty (X n)] in
theorem Fat.pool [Countable L.Symbols] [Countable α] (hf : F.toFilter ≤ atTop)
    {x : Fin m → model F N} (h : Fat F N V Z H C x) :
    ∃ U, Pool F U V H ∧ ∀ y : ∀ n, X n, (∀ᶠ n in F.toFilter, y n ∈ U n) →
      Same L (Sum.elim x (tuple F N C)) (Sum.elim (vertex F N Z y) (tuple F N C)) := by
  let I := {ψ : L.Formula (Fin m ⊕ α) // Test ψ x (tuple F N C)}
  let B (n) (s : Finset (X n)) := s ⊆ V n ∧ exp (-H n) ≤ mass s
  let R (i : I) (n) (s : Finset (X n)) := ∀ a ∈ s, Test i.val (Z n a) (C n)
  have he (s : Finset I) : ∀ᶠ n in F.toFilter, ∃ U, B n U ∧ ∀ i ∈ s, R i n U := by
    let ψ := Formula.iInf fun i : ↥s => i.val.val
    have hψ : Test ψ x (tuple F N C) := Formula.realize_iInf.mpr fun i => i.val.property
    filter_upwards [h ψ hψ] with n hn
    refine ⟨_, ⟨filter_subset _ _, hn⟩, fun i hi a ha => ?_⟩
    exact (Formula.realize_iInf.mp (mem_filter.mp ha).2) ⟨i, hi⟩
  obtain ⟨U, hU, hR⟩ := diagonal hf B R he
  refine ⟨U, hU, fun y hy => Same.of_pos fun ψ hψ => ?_⟩
  exact (Limit.test ψ _ _).mpr ((hy.and (hR ⟨ψ, hψ⟩)).mono fun n hn => hn.2 _ hn.1)

end

/-! ## Homogenizing finitely many arities on a common subsequence -/

section
variable {ι : Type} {m n k : ℕ}

theorem ramsey_several (k : ι → ℕ) (s : Finset ι) (n : ℕ) :
    ∃ N : ℕ, ∀ c : ∀ i, (Fin (k i) → Fin N) → Prop,
      ∃ g : Fin n → Fin N, StrictMono g ∧ ∀ i ∈ s, ∀ p q : Fin (k i) → Fin n,
        StrictMono p → StrictMono q → (c i (g ∘ p) ↔ c i (g ∘ q)) := by
  induction s using Finset.induction_on with
  | empty => exact ⟨n, fun _ => ⟨id, strictMono_id, by simp⟩⟩
  | @insert i s _ ih =>
    obtain ⟨m, hm⟩ := ih
    obtain ⟨N, hN⟩ := finiteRamsey_increasing (C := Prop) (k i) m
    refine ⟨N, fun c => ?_⟩
    obtain ⟨f, b, hf, hf'⟩ := hN (c i)
    obtain ⟨g, hg, hg'⟩ := hm (fun j p => c j (f ∘ p))
    refine ⟨f ∘ g, hf.comp hg, ?_⟩
    intro j hj p q hp hq
    rcases mem_insert.mp hj with rfl|hj
    · exact Iff.of_eq ((hf' _ (hg.comp hp)).trans (hf' _ (hg.comp hq)).symm)
    exact hg' j hj p q hp hq

def Arranged (k : ι → ℕ) (f g : ∀ i, Fin (k i) → ℕ) (s : Finset ι) (m N : ℕ) :=
  ∃ H : Finset (ℕ → Fin N), ∀ c : ∀ i, (Fin (k i) → Fin N) → Prop, ∃ h ∈ H,
    (∀ i < m, ∀ j < m, i ≠ j → h i ≠ h j) ∧ ∀ i ∈ s, (c i (h ∘ f i) ↔ c i (h ∘ g i))

theorem arrange (k : ι → ℕ) (f g : ∀ i, Fin (k i) → ℕ)
    (hf : ∀ i, StrictMono (f i)) (hg : ∀ i, StrictMono (g i))
    (s : Finset ι) (m : ℕ) : ∃ N, Arranged k f g s m N := by
  let u i := univ.sup (f i) + univ.sup (g i)
  let n := m + s.sup u + 1
  obtain ⟨N, hN⟩ := ramsey_several k s n
  let l (i : ℕ) : Fin n := ⟨min i (n-1), by unfold n; omega⟩
  have hl (i : ℕ) (hi : i < n) : (l i).val = i := min_eq_left (by omega)
  have hmono (i) (h₁ : i ∈ s) (a : Fin (k i) → ℕ) (ha : StrictMono a)
      (hb : univ.sup a ≤ u i) : StrictMono (l ∘ a) := by
    have he (j) : a j < n :=
      lt_of_le_of_lt ((le_sup (f := a) (mem_univ j)).trans (hb.trans (le_sup h₁)))
        (by unfold n; omega)
    intro j j' hj
    change (l (a j)).val < (l (a j')).val
    rw [hl _ (he j), hl _ (he j')]
    exact ha hj
  refine ⟨N, univ.image (fun h : Fin n → Fin N => h ∘ l), fun c => ?_⟩
  obtain ⟨h, hh, hc⟩ := hN c
  refine ⟨h ∘ l, mem_image.mpr ⟨h, mem_univ _, rfl⟩, fun i hi j hj hij he => hij ?_, fun i hi =>
    hc i hi _ _ (hmono i hi _ (hf i) (Nat.le_add_right _ _))
      (hmono i hi _ (hg i) (Nat.le_add_left _ _))⟩
  have he' := congrArg Fin.val (hh.injective he)
  rwa [hl _ (show i < n by unfold n; omega), hl _ (show j < n by unfold n; omega)] at he'

end

/-! ## Testing indiscernibility over an extra point -/

section
variable {α β ι : Type} {m k : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}}

variable {M : Type} [L.Structure M]

open Limit
variable {C : α → M} {e : ℕ → Fin m → M} {x : Fin m → M}

abbrev Check (L : Language.{0, 0}) (m : ℕ) (α : Type) :=
  Σ k : ℕ, L.Formula (Fin m ⊕ (α ⊕ Fin k × Fin m)) ×
    {f : Fin k → ℕ // StrictMono f} × {f : Fin k → ℕ // StrictMono f}

def extras (C : α → M) (e : ι → Fin m → M) : α ⊕ ι × Fin m → M :=
  Sum.elim C (Function.uncurry e)

def passesCheck (s : Check L m α) (C : α → M) (x : Fin m → M) (e : ℕ → Fin m → M) :=
  Test s.2.1 x (extras C (e ∘ s.2.2.1.val)) ↔ Test s.2.1 x (extras C (e ∘ s.2.2.2.val))

def Flat (L : Language.{0, 0}) {M : Type} [L.Structure M] (C : α → M) (x : Fin m → M)
    (e : ℕ → Fin m → M) : Prop :=
  ∀ s : Check L m α, passesCheck s C x e

theorem Flat.same (h : Flat L C x e) {f g : Fin k → ℕ} (hf : StrictMono f) (hg : StrictMono g) :
    Same L (Sum.elim x (extras C (e ∘ f))) (Sum.elim x (extras C (e ∘ g))) :=
  fun ψ => h ⟨k, ψ, ⟨f, hf⟩, ⟨g, hg⟩⟩

theorem Flat.all (h : Flat L C x e) {f g : ℕ → ℕ} (hf : StrictMono f) (hg : StrictMono g) :
    Same L (Sum.elim x (extras C (e ∘ f))) (Sum.elim x (extras C (e ∘ g))) := by
  apply Same.of_finite
  intro β hb l
  let _ := Fintype.ofFinite β
  let idx : Fin m ⊕ (α ⊕ ℕ × Fin m) → ℕ := Sum.elim (fun _ => 0) (Sum.elim (fun _ => 0) Prod.fst)
  let k := univ.sup (idx ∘ l) + 1
  have hv : StrictMono (@Fin.val k) := fun _ _ hi => hi
  have h' := h.same (hf.comp hv) (hg.comp hv)
  apply h'.of_rel
  intro i
  have hi : idx (l i) < k := Nat.lt_succ_of_le (le_sup (f := idx ∘ l) (mem_univ i))
  simp only [Function.comp_apply]
  rcases he : l i with a | (b | ⟨j, c⟩)
  · exact ⟨Sum.inl a, rfl, rfl⟩
  · exact ⟨Sum.inr (Sum.inl b), rfl, rfl⟩
  rw [he] at hi
  exact ⟨Sum.inr (Sum.inr (⟨j, hi⟩, c)), rfl, rfl⟩

theorem Flat.equal (h : Flat L C x e) (φ : Relator L m α) (i j : ℕ) :
    Edge φ C x (e i) ↔ Edge φ C x (e j) := by
  have hs := h.same (f := fun _ : Fin 1 => i) (g := fun _ => j)
    (by intro a b h; omega) (by intro a b h; omega)
  have hh : Same L (Sum.elim x (Sum.elim C (e i))) (Sum.elim x (Sum.elim C (e j))) := by
    apply hs.of_rel
    rintro (a|b|c)
    · exact ⟨.inl a, rfl, rfl⟩
    · exact ⟨.inr (.inl b), rfl, rfl⟩
    exact ⟨.inr (.inr (0, c)), rfl, rfl⟩
  exact hh φ

end

/-! ## Avoiding all small members of a finite list -/

section
variable {α β ι : Type} {m n : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {F : Ultrafilter ℕ}

variable {M : Type} [L.Structure M]

open Real

theorem exclude_small [Fintype β] (R : ι → Finset β) (I : Finset ι) (h : ℝ)
    (hb : (I.card:ℝ) ≤ exp (h/2)) :
    ∃ s : Finset β, mass s ≤ exp (-(h/2)) ∧
      ∀ x ∉ s, ∀ i ∈ I, x ∈ R i → exp (-h) ≤ mass (R i) := by
  let P i := mass (R i) < exp (-h)
  let t := I.filter P
  refine ⟨t.biUnion R, ?_, ?_⟩
  · have he : mass (t.biUnion R) ≤ ∑ i ∈ t, mass (R i) := by
      simp only [mass_eq, ← sum_div, ← Nat.cast_sum]
      exact div_le_div_of_nonneg_right (Nat.cast_le.mpr card_biUnion_le) (by positivity)
    apply (he.trans (sum_le_card_mul (c := exp (-h)) (fun i hi => (mem_filter.mp hi).2.le))).trans
    have ht := (Nat.cast_le.mpr (card_le_card (filter_subset P I)) : (t.card:ℝ) ≤ _).trans hb
    apply (mul_le_mul_of_nonneg_right ht (exp_pos _).le).trans_eq
    rw [← exp_add, show h/2 + -h = -(h/2) by ring]
  intro x hx i hi hr
  by_contra! he
  exact hx (mem_biUnion.mpr ⟨i, mem_filter.mpr ⟨hi, he⟩, hr⟩)

theorem check_ramsey (S : Finset (Check L m α)) :
    ∃ (b : ℕ) (H : Finset (ℕ → Fin b)), ∀ (M : Type) [L.Structure M]
      (C : α → M) (y : Fin m → M) (e : Fin b → Fin m → M),
      ∃ f ∈ H, f 0 ≠ f 1 ∧ ∀ s ∈ S, passesCheck s C y (e ∘ f) := by
  obtain ⟨b, H, h⟩ := arrange (fun s : Check L m α => s.1) (fun s => s.2.2.1.val)
    (fun s => s.2.2.2.val) (fun s => s.2.2.1.property) (fun s => s.2.2.2.property) S 2
  refine ⟨b, H, ?_⟩
  intro M _ C y e
  obtain ⟨f, hf, he, hh⟩ := h (fun s g => Test s.2.1 y (extras C (e ∘ g)))
  exact ⟨f, hf, he 0 (by decide) 1 (by decide) (by decide), hh⟩

theorem list_budget {F : Ultrafilter ℕ} {H : ℕ → ℝ} (h : Tendsto H F.toFilter atTop) (n : ℕ) :
    ∀ᶠ j in F.toFilter, (n:ℝ) ≤ exp (H j/2) :=
  by simpa [div_eq_inv_mul] using h.eventually (exp_large (by norm_num : (0:ℝ)<1/2) n)

end

/-! ## A finite list of failures covering a ball -/

section
variable {α ι : Type} {m n k r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

open Limit
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {C : ∀ n, α → N n}
    {φ : Relator L m α}

variable {e : ∀ n, ℕ → Fin m → N n} {x : ∀ n, Fin m → N n}

noncomputable def seqTuple (F : Ultrafilter ℕ) (N : ℕ → T.ModelType.{0, 0, 0})
    (e : ∀ n, ι → Fin m → N n) : ι → Fin m → model F N :=
  fun i => tuple F N (fun n => e n i)

theorem limit_extras (C : ∀ n, α → N n) (e : ∀ n, ι → Fin m → N n) :
    tuple F N (fun n => extras (C n) (e n)) = extras (tuple F N C) (seqTuple F N e) := by
  funext a
  rcases a with a|⟨i, j⟩ <;> rfl

theorem limit_obs (ψ : L.Formula (Fin m ⊕ (α ⊕ Fin k × Fin m))) (f : Fin k → ℕ)
    (x : ∀ n, Fin m → N n) (e : ∀ n, ℕ → Fin m → N n) (C : ∀ n, α → N n) :
    Test ψ (tuple F N x) (extras (tuple F N C) (seqTuple F N e ∘ f)) ↔
      ∀ᶠ n in F.toFilter, Test ψ (x n) (extras (C n) (e n ∘ f)) := by
  rw [← Limit.test (F := F) ψ x (fun n => extras (C n) (e n ∘ f)), limit_extras]
  rfl

theorem limit_check (s : Check L m α) (x : ∀ n, Fin m → N n)
    (e : ∀ n, ℕ → Fin m → N n) (C : ∀ n, α → N n) :
    passesCheck s (tuple F N C) (tuple F N x) (seqTuple F N e) ↔
      ∀ᶠ n in F.toFilter, passesCheck s (C n) (x n) (e n) := by
  apply Iff.symm
  apply (eventually_congr _).trans eventually_const
  filter_upwards [agree (limit_obs (F := F) s.2.1 s.2.2.1.val x e C),
    agree (limit_obs (F := F) s.2.1 s.2.2.2.val x e C)] with n ha hb
  exact iff_congr ha.symm hb.symm

theorem flat_block [Countable L.Symbols] [Countable α] (hf : F.toFilter ≤ atTop)
    {a : Fin m → model F N} (ha : ∀ y, Route (Edge φ (tuple F N C)) r a y →
      ¬ Flat L (tuple F N C) y (seqTuple F N e)) :
    ∃ S : Finset (Check L m α), ∀ y, Route (Edge φ (tuple F N C)) r a y →
      ∃ s ∈ S, ¬ passesCheck s (tuple F N C) y (seqTuple F N e) := by
  obtain ⟨x, rfl⟩ := present a
  let D := Route (Edge φ (tuple F N C)) r
  let P (s : Option (Check L m α)) (y : Fin m → model F N) := s.elim
    (D (tuple F N x) y) (fun s => passesCheck s (tuple F N C) y (seqTuple F N e))
  let Q (s : Option (Check L m α)) (n : ℕ) (y : Fin m → N n) := s.elim
    (Route (Edge φ (C n)) r (x n) y) (fun s => passesCheck s (C n) y (e n))
  have hh (s) (y) : P s (tuple F N y) ↔ ∀ᶠ n in F.toFilter, Q s n (y n) := by
    cases s
    · exact limit_route _ _ _ _ _
    exact limit_check _ _ _ _
  by_contra! ht
  have h₀ (s : Finset (Option (Check L m α))) : ∃ y, ∀ i ∈ s, P i y := by
    obtain ⟨y, hy, he⟩ := ht s.eraseNone
    refine ⟨y, ?_⟩
    rintro (_|i) hi
    · exact hy
    exact he i (mem_eraseNone.mpr hi)
  obtain ⟨y, hy⟩ := internal_sat hf P Q hh h₀
  exact ha y (hy none) (fun i => hy (some i))

end

/-! ## Finite tests for a path and its parameter sequence -/

section
variable {α β : Type} {m k r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {F : Ultrafilter ℕ}

variable {M : Type} [L.Structure M]

open Real

abbrev Trip (X M : Type) (m : ℕ) := (ℕ → Fin m → M) × (ℕ → X)
abbrev Inspection (L : Language.{0, 0}) (m : ℕ) (α : Type) :=
  L.Formula (Fin m ⊕ (α ⊕ ℕ × Fin m))

variable [Fintype β]

structure Follows (D E : (Fin m → M) → (Fin m → M) → Prop)
    (Z : β → Fin m → M) (U : Finset β) (r k : ℕ) (t : Trip β M m) : Prop where
  inside : ∀ j ≤ k, t.2 j ∈ U
  edge : ∀ j < k, D (Z (t.2 j)) (Z (t.2 (j+1)))
  start : ∀ y, Route D r (Z (t.2 0)) y → E y (t.1 0) ∧ ¬E y (t.1 1)

def Keeps (C : α → M) (Z : β → Fin m → M) (V : Finset β) (k : ℕ)
    (h : ℝ) (t : Trip β M m) (χ : Inspection L m α) :=
  ∀ j ≤ k, Test χ (Z (t.2 j)) (extras C t.1) →
    exp (-h) ≤ mass (portion V Z (extras C t.1) χ)

theorem trip_bound (S : Finset (Check L m α)) (P : Finset (Inspection L m α)) :
    ∃ b K : ℕ, ∀ {M β : Type} [L.Structure M] [Fintype β] (C : α → M)
      (Z : β → Fin m → M) (D E : (Fin m → M) → (Fin m → M) → Prop)
      (U V : Finset β) (r k : ℕ) (g h : ℝ),
      Graph E → U ⊆ V → exp (-g) ≤ mass U → (K:ℝ) ≤ exp (h/2) →
      Criterion D E Z V r k b g (h/2) →
      ∃ t, Follows D E Z U r k t ∧
        (∀ s ∈ S, passesCheck s C (Z (t.2 k)) t.1) ∧ ∀ χ ∈ P, Keeps C Z V k h t χ := by
  obtain ⟨b, H, hH⟩ := check_ramsey S
  let I := H ×ˢ P
  refine ⟨b, I.card, ?_⟩
  intro M β _ _ C Z D E U V r k g h hE hu hg hK hc
  let R (e : Fin b → Fin m → M) (i : (ℕ → Fin b) × Inspection L m α) :=
    portion V Z (extras C (e ∘ i.1)) i.2
  choose F hF hf using fun e => exclude_small (R e) I h hK
  obtain ⟨e, y, he, hg'⟩ := hc U hu hg F hF
  obtain ⟨f, hf', hne, hh⟩ := hH M C (Z y) e
  obtain ⟨x, hx, hx', hw, ha⟩ := hg' (f 0)
  refine ⟨(e ∘ f, x), ⟨fun j hj => (hx' j hj).1, hw, ?_⟩, ?_, ?_⟩
  · intro z hz
    exact ⟨hE.rev (ha _ hz), fun h => he _ _ hne _ (ha _ hz) (hE.rev h)⟩
  · rw [← hx] at hh
    exact hh
  intro χ hχ j hj htest
  exact hf e _ (hx' j hj).2 (f, χ) (mem_product.mpr ⟨hf', hχ⟩)
    (mem_filter.mpr ⟨hu (hx' j hj).1, htest⟩)

end

/-! ## An infinite sequence and a single path meeting all finite requirements -/

section
variable {α : Type} {m n k r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

open Limit
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {Z : ∀ n, X n → Fin m → N n}
    {V : ∀ n, Finset (X n)} {C : ∀ n, α → N n} {φ : Relator L m α} {H : ℕ → ℝ}

variable {e : ∀ n, ℕ → Fin m → N n}

open Real
variable {U : ∀ n, Finset (X n)} {G : ℕ → ℝ} {ψ : Relator L m α}

theorem trip_sequence [Countable L.Symbols] [Countable α] (hf : F.toFilter ≤ atTop)
    (hu : Pool F U V G) (hh : Tendsto H F.toFilter atTop)
    (hg : ∀ᶠ n in F.toFilter, Graph (Edge ψ (C n)))
    (hc : ∀ b : ℕ, ∀ᶠ n in F.toFilter,
      Criterion (Edge φ (C n)) (Edge ψ (C n)) (Z n) (V n) r k b (G n) (H n/2)) :
    ∃ (e : ∀ n, ℕ → Fin m → N n) (g : ∀ n, ℕ → X n),
      (∀ᶠ n in F.toFilter,
        Follows (Edge φ (C n)) (Edge ψ (C n)) (Z n) (U n) r k (e n, g n)) ∧
      Flat L (tuple F N C) (vertex F N Z (fun n => g n k)) (seqTuple F N e) ∧
      ∀ j ≤ k, Fat F N V Z H (fun n => extras (C n) (e n)) (vertex F N Z (fun n => g n j)) := by
  let I := Check L m α ⊕ Inspection L m α
  let B (n) (t : Trip (X n) (N n) m) :=
    Follows (Edge φ (C n)) (Edge ψ (C n)) (Z n) (U n) r k t
  let R (i : I) (n) (t : Trip (X n) (N n) m) :=
    Sum.elim (fun s => passesCheck s (C n) (Z n (t.2 k)) t.1)
      (fun χ => Keeps (C n) (Z n) (V n) k (H n) t χ) i
  have he (s : Finset I) : ∀ᶠ n in F.toFilter,
      ∃ t, B n t ∧ ∀ i ∈ s, R i n t := by
    obtain ⟨b, K, hb⟩ := trip_bound s.toLeft s.toRight
    filter_upwards [hu, hg, hc b, list_budget hh K] with n hn h₀ h₁ h₂
    obtain ⟨t, ht, hs, hχ⟩ := hb (C n) (Z n) _ _ _ _ r k _ _ h₀ hn.1 hn.2 h₂ h₁
    refine ⟨t, ht, ?_⟩
    rintro (i|i) hi
    · exact hs i (mem_toLeft.mpr hi)
    exact hχ i (mem_toRight.mpr hi)
  obtain ⟨t, ht, hR⟩ := diagonal hf B R he
  refine ⟨fun n => (t n).1, fun n => (t n).2, ht,
    fun s => (limit_check _ _ _ _).mpr (hR (.inl s)), ?_⟩
  intro j hj χ hχ
  have h₀ := (Limit.test χ _ _).mp hχ
  filter_upwards [h₀, hR (.inr χ)] with n hn he'
  exact he' j hj hn

end

/-! ## The first ball admitting indiscernibility -/

section
variable {α : Type} {m n k r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

open Limit
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {Z : ∀ n, X n → Fin m → N n}
    {V : ∀ n, Finset (X n)} {C : ∀ n, α → N n} {φ : Relator L m α} {H : ℕ → ℝ}

variable {e : ∀ n, ℕ → Fin m → N n} {x : ∀ n, Fin m → N n}

open Real
variable {U : ∀ n, Finset (X n)} {G : ℕ → ℝ} {ψ : Relator L m α}

theorem first_true (P : ℕ → Prop) (h₀ : ¬P 0) (h : P k) :
    ∃ j < k, ¬ P j ∧ P (j+1) := by
  induction k with
  | zero => exact (h₀ h).elim
  | succ k ih =>
    by_cases he : P k
    · obtain ⟨j, hj, hn, hp⟩ := ih he
      exact ⟨j, by omega, hn, hp⟩
    exact ⟨k, Nat.lt_succ_self _, he, h⟩

theorem first_change [Countable L.Symbols] [Countable α] (hf : F.toFilter ≤ atTop)
    (hu : Pool F U V G) (hh : Tendsto H F.toFilter atTop)
    (hg : ∀ᶠ n in F.toFilter, Graph (Edge φ (C n)))
    (hg' : ∀ᶠ n in F.toFilter, Graph (Edge ψ (C n)))
    (hc : ∀ b : ℕ, ∀ᶠ n in F.toFilter,
      Criterion (Edge φ (C n)) (Edge ψ (C n)) (Z n) (V n) r k b (G n) (H n/2)) :
    ∃ (e : ∀ n, ℕ → Fin m → N n) (u : ∀ n, X n) (x y : Fin m → model F N),
      (∀ᶠ n in F.toFilter, u n ∈ U n) ∧
      Fat F N V Z H (fun n => extras (C n) (e n)) x ∧
      Edge φ (tuple F N C) (vertex F N Z u) x ∧
      Route (Edge φ (tuple F N C)) r x y ∧
      Flat L (tuple F N C) y (seqTuple F N e) ∧
      ∀ z, Route (Edge φ (tuple F N C)) r (vertex F N Z u) z →
        ¬ Flat L (tuple F N C) z (seqTuple F N e) := by
  obtain ⟨e, g, hg₀, he, hg₁⟩ := trip_sequence hf hu hh hg' hc
  let w j := vertex F N Z (fun n => g n j)
  let D := Edge φ (tuple F N C)
  let P j := ∃ y, Route D r (w j) y ∧ Flat L (tuple F N C) y (seqTuple F N e)
  have h₀ : ¬P 0 := by
    rintro ⟨y, hy, hf⟩
    obtain ⟨y, rfl⟩ := present y
    have h₁ := (limit_route φ C (fun n => Z n (g n 0)) y r).mp hy
    have ht := hf.equal ψ 0 1
    have h₂ : Edge ψ (tuple F N C) (tuple F N y) (seqTuple F N e 0) :=
      (limit_edge _ _ _ _).mpr ((hg₀.and h₁).mono fun n hn => (hn.1.start _ hn.2).1)
    have h₃ := (limit_edge ψ C y (fun n => e n 1)).mp (ht.mp h₂)
    obtain ⟨n, hn, h₁', h₃'⟩ := (hg₀.and (h₁.and h₃)).exists
    exact (hn.start _ h₁').2 h₃'
  have h₄ : P k := ⟨_, (limit_graph hg).stays _ _, he⟩
  obtain ⟨j, hj, hj', y, hy, hf'⟩ := first_true P h₀ h₄
  exact ⟨e, fun n => g n j, w (j+1), y, hg₀.mono fun n hn => hn.inside j hj.le,
    hg₁ _ hj, (limit_edge _ _ _ _).mpr (hg₀.mono fun n hn => hn.edge j hj), hy, hf',
    fun z h hz => hj' ⟨z, h, hz⟩⟩

end

end
end VC
