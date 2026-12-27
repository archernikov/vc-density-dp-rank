module

public import VCdensity.Patterns
public import VCdensity.Ramsey

/-! # Finite subadditivity and the exact rank of the home powers -/

namespace VC
@[expose] public section

/-! ## Finite arrays with a marked position

In each row choose a marked entry and query a whole block of l entries.
After product Ramsey the color knows only whether the block precedes or
follows the mark, or which of its positions is the mark.
-/

section
namespace Block

variable {l t d : ℕ}

/-- The default state is a block strictly before the marked position. -/
abbrev State (l : ℕ) := Option (Option (Fin l))

def state (p q : Fin t) (j : Fin l) : State l :=
  if q < p then none else if p < q then some none else some (some j)

def marker : State l → Fin (l+1)
  | none => Fin.last l
  | some none => 0
  | some (some j) => j.castSucc

def query : State l → Fin l → Fin (l+1)
  | none => Fin.castSucc
  | some none => Fin.succ
  | some (some _) => Fin.castSucc

/-- Disjoint successive blocks, each with an extra padding entry. -/
def slot (p : Fin t) (j : Fin (l+1)) : Fin (t*(l+1)) :=
  ⟨p.val*(l+1)+j.val, by
    have h := Nat.mul_le_mul_right (l+1) p.isLt
    rw [Nat.succ_mul] at h
    exact lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) h⟩

theorem slot_mono (p : Fin t) : StrictMono (slot (l := l) p) :=
  fun _ _ h => Nat.add_lt_add_left h _

theorem slot_lt {p q : Fin t} (h : p < q) (j j' : Fin (l+1)) : slot p j < slot q j' := by
  have h' := Nat.mul_le_mul_right (l+1) (show p.val+1 ≤ q.val from h)
  rw [Nat.succ_mul] at h'
  apply Fin.lt_def.mpr
  exact lt_of_lt_of_le (Nat.add_lt_add_left j.isLt _) (h'.trans (Nat.le_add_right _ _))

/-- The offset places the fixed central mark at any prescribed position
in the query block. Different tests can use different offsets and still
have literally the same marked parameter. -/
def offset (j : Fin l) (i : Fin (l+1)) : Fin (l+l+1) :=
  ⟨l - j.val + i.val, by omega⟩

def middle (l : ℕ) : Fin (l+l+1) := ⟨l, by omega⟩

theorem offset_mono (j : Fin l) : StrictMono (offset j) :=
  fun _ _ h => Nat.add_lt_add_left h _

@[simp] theorem offset_eq (j i : Fin l) : offset j i.castSucc = middle l ↔ i = j := by
  simp only [offset, middle, Fin.ext_iff, Fin.val_castSucc]
  omega

def central (p : Fin t) (l : ℕ) := slot p (middle l)

def window (q : Fin t) (j i : Fin l) := slot q (offset j i.castSucc)

/-- An increasing tuple of length l+1 suffices to read the mark and the block. -/
theorem realize_state (p q : Fin t) (j : Fin l) :
    ∃ u : Fin (l+1) → Fin (t*(l+l+1)), StrictMono u ∧
      u (marker (state p q j)) = central p l ∧
      (∀ i, u (query (state p q j) i) = window q j i) := by
  have hw : StrictMono (window q j) :=
    (slot_mono q).comp ((offset_mono j).comp Fin.strictMono_castSucc)
  rcases lt_trichotomy q p with h | rfl | h
  · let u : Fin (l+1) → Fin (t*(l+l+1)) :=
      Fin.snoc (window q j) (central p l)
    refine ⟨u, ?_, by simp [state, marker, h, u], by simp [state, query, h, u]⟩
    intro i j'
    cases i using Fin.lastCases with
    | last => intro he; exact (not_lt.mpr (Fin.le_last _) he).elim
    | cast i =>
      cases j' using Fin.lastCases with
      | last => intro _; simp only [u, Fin.snoc_castSucc, Fin.snoc_last]; exact slot_lt h _ _
      | cast j' =>
        intro he
        simp only [u, Fin.snoc_castSucc]
        exact hw (Fin.castSucc_lt_castSucc_iff.mp he)
  · refine ⟨slot q ∘ offset j, (slot_mono q).comp (offset_mono j), ?_, ?_⟩
    · simp [state, marker, central, (offset_eq j j).mpr rfl]
    · simp [state, query, window]
  · let u : Fin (l+1) → Fin (t*(l+l+1)) :=
      Fin.cons (central p l) (window q j)
    refine ⟨u, ?_, by simp [state, marker, h.not_gt, h, u],
      by simp [state, query, h.not_gt, h, u]⟩
    intro i j'
    cases j' using Fin.cases with
    | zero => intro he; exact (not_lt.mpr (Fin.zero_le _) he).elim
    | succ j' =>
      cases i using Fin.cases with
      | zero => intro _; simp only [u, Fin.cons_zero, Fin.cons_succ]; exact slot_lt h _ _
      | succ i =>
        intro he
        simp only [u, Fin.cons_succ]
        exact hw (Fin.succ_lt_succ_iff.mp he)

/-- Product Ramsey in a rectangular array with one common size bound. -/
theorem ramsey_rect (C : Type*) [Finite C] [Nonempty C] (d h n : ℕ) :
    ∃ m : ℕ, ∀ col : (Fin d → Fin h → Fin m) → C,
      ∃ (g : Fin d → Fin n → Fin m) (c : C), (∀ i, StrictMono (g i)) ∧
        ∀ v : Fin d → Fin h → Fin n, (∀ i, StrictMono (v i)) →
          col (fun i => g i ∘ v i) = c := by
  obtain ⟨sizes, hs⟩ := finiteProductRamsey_increasing (C := C) d (fun _ => h) (fun _ => n)
  let m := Finset.univ.sup sizes
  have hle (i : Fin d) : sizes i ≤ m := Finset.le_sup (f := sizes) (Finset.mem_univ i)
  refine ⟨m, fun col => ?_⟩
  obtain ⟨g, c, hg, hc⟩ := hs (fun v => col (fun i => Fin.castLE (hle i) ∘ v i))
  exact ⟨fun i => Fin.castLE (hle i) ∘ g i, c,
    fun i _ _ h' => hg i h', fun v hv => hc v hv⟩

theorem marked_blocks (C : Type*) [Finite C] [Nonempty C] (d l t : ℕ) :
    ∃ m : ℕ, ∀ col : (Fin d → Fin m) → (Fin d → Fin l → Fin m) → C,
      ∃ (x : Fin d → Fin t → Fin m) (b : Fin d → Fin t → Fin l → Fin l → Fin m)
        (c : (Fin d → State l) → C),
        (∀ i p j u, b i p j u = x i p ↔ u = j) ∧
        ∀ (p q : Fin d → Fin t) (j : Fin d → Fin l),
          col (fun i => x i (p i)) (fun i => b i (q i) (j i)) =
            c (fun i => state (p i) (q i) (j i)) := by
  classical
  obtain ⟨m, hm⟩ := ramsey_rect ((Fin d → State l) → C) d (l+1) (t*(l+l+1))
  refine ⟨m, fun col => ?_⟩
  let color := fun (u : Fin d → Fin (l+1) → Fin m) (z : Fin d → State l) =>
    col (fun i => u i (marker (z i))) (fun i => u i ∘ query (z i))
  obtain ⟨g, c, hg, hc⟩ := hm color
  let x := fun (i : Fin d) (p : Fin t) => g i (central p l)
  let b := fun (i : Fin d) (p : Fin t) (j u : Fin l) => g i (window p j u)
  refine ⟨x, b, c, fun i p j u => ?_, fun p q j => ?_⟩
  · rw [show b i p j u = g i (slot p (offset j u.castSucc)) from rfl,
      show x i p = g i (slot p (middle l)) from rfl,
      (hg i).injective.eq_iff, (slot_mono p).injective.eq_iff, offset_eq]
  · choose v hv hmark hquery using fun i => realize_state (p i) (q i) (j i)
    have hh := congrFun (hc v hv) (fun i => state (p i) (q i) (j i))
    simpa only [color, Function.comp_def, hmark, hquery, x, b] using hh

end Block

end

/-! ## A finite choice of rows

A color is a list of answers to tests indexed by z. At a fixed background
take a largest set S of rows on which moving any subset of the marks into
the queried blocks never changes the list. For each remaining row a test
can detect that row while using only S as auxiliary marked rows.
-/

section
namespace Block

open Finset
variable {d l r s n : ℕ} {Z : Type}

def config (U : Finset (Fin d)) (v : Fin d → Fin l) (i : Fin d) : State l :=
  if i ∈ U then some (some (v i)) else none

def Steady (c : (Fin d → State l) → Z → Prop) (S : Finset (Fin d)) : Prop :=
  ∀ U ⊆ S, ∀ v, c (config U v) = c (fun _ => none)

structure Pivot (c : (Fin d → State l) → Z → Prop) (S : Finset (Fin d)) (i : Fin d) where
  U : Finset (Fin d)
  inside : U ⊆ S
  v : Fin d → Fin l
  z : Z
  change : ¬(c (config (insert i U) v) z ↔ c (config U v) z)

theorem pivots (c : (Fin d → State l) → Z → Prop)
    (h : ∀ S, Steady c S → S.card ≤ s) (hd : r+s ≤ d) :
    ∃ (S : Finset (Fin d)) (e : Fin r ↪ Fin d), (∀ i, e i ∉ S) ∧
      ∀ i, Nonempty (Pivot c S (e i)) := by
  classical
  let D := univ.filter (Steady c)
  have hD : D.Nonempty := by
    refine ⟨∅, mem_filter.mpr ⟨mem_univ _, ?_⟩⟩
    intro U hU v
    rw [subset_empty.mp hU]
    exact congrArg c (funext fun i => by simp [config])
  obtain ⟨S, hS, hm⟩ := exists_max_image D Finset.card hD
  have hs := (mem_filter.mp hS).2
  have hle := h S hs
  have hh : Fintype.card (Fin r) ≤ Sᶜ.card := by
    rw [card_compl, Fintype.card_fin, Fintype.card_fin]
    omega
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset hh
  have hdis (i : Fin r) : e i ∉ S := mem_compl.mp (he ⟨i, rfl⟩)
  refine ⟨S, e, hdis, fun i => ?_⟩
  have hf : ¬Steady c (insert (e i) S) := by
    intro h'
    have ht := hm _ (mem_filter.mpr ⟨mem_univ _, h'⟩)
    rw [card_insert_of_notMem (hdis i)] at ht
    exact Nat.not_succ_le_self _ ht
  unfold Steady at hf
  push Not at hf
  obtain ⟨V, hV, v, hv⟩ := hf
  have hi : e i ∈ V := by
    by_contra hen
    exact hv (hs V ((subset_insert_iff_of_notMem hen).mp hV) v)
  have hu : V.erase (e i) ⊆ S := by
    intro a ha
    exact (mem_insert.mp (hV (mem_erase.mp ha).2)).resolve_left (mem_erase.mp ha).1
  have hh' : ∃ z, ¬ (c (config V v) z ↔ c (config (V.erase (e i)) v) z) := by
    by_contra! ht
    exact hv ((funext fun z => propext (ht z)).trans (hs _ hu v))
  obtain ⟨z, hz⟩ := hh'
  exact ⟨⟨_, hu, v, z, by rw [insert_erase hi]; exact hz⟩⟩

/-- Two adjacent blocks per possible choice, with two spare blocks at
the beginning for the fixed background. -/
abbrev width (n : ℕ) := 2*n + 3

def left (t : Fin n) : Fin (width n) := ⟨2*t.val+1, by unfold width; omega⟩
def right (t : Fin n) : Fin (width n) := ⟨2*t.val+2, by unfold width; omega⟩
def anchor (n : ℕ) : Fin (width n) := ⟨1, by unfold width; omega⟩

noncomputable def selection (e : Fin r ↪ Fin d) (f : Fin r → Fin n) : Fin d → Fin (width n) :=
  Function.extend e (right ∘ f) (fun _ => anchor n)

theorem selection_at (e : Fin r ↪ Fin d) (f : Fin r → Fin n) (i : Fin r) :
    selection e f (e i) = right (f i) :=
  e.injective.extend_apply _ _ _

theorem selection_off {e : Fin r ↪ Fin d} {f : Fin r → Fin n} {u : Fin d}
    (hu : ∀ i, e i ≠ u) : selection e f u = anchor n := by
  simp [selection, Function.extend, hu]

theorem selection_pos (e : Fin r ↪ Fin d) (f : Fin r → Fin n) (u : Fin d) :
    0 < selection e f u := by
  by_cases h : ∃ j, e j = u
  · obtain ⟨j, rfl⟩ := h
    rw [selection_at]
    exact Nat.zero_lt_succ _
  · push Not at h
    rw [selection_off h]
    exact Nat.zero_lt_succ _

/-- Query the pivot at w, each auxiliary row at the anchor and every
other row strictly before its marked entry. -/
def blocks (U : Finset (Fin d)) (i : Fin d) (w : Fin (width n)) (u : Fin d) : Fin (width n) :=
  if u = i then w else if u ∈ U then anchor n else 0

noncomputable def readState (e : Fin r ↪ Fin d) (f : Fin r → Fin n)
    (i : Fin r) (U : Finset (Fin d)) (v : Fin d → Fin l) (w : Fin (width n))
    (u : Fin d) : State l :=
  state (selection e f u) (blocks U (e i) w u) (v u)

theorem readState_off {e : Fin r ↪ Fin d} {U : Finset (Fin d)}
    (h : ∀ i, e i ∉ U) (f : Fin r → Fin n) (i : Fin r) (v : Fin d → Fin l)
    (w : Fin (width n)) {u : Fin d} (hu : u ≠ e i) :
    readState e f i U v w u = config U v u := by
  by_cases hm : u ∈ U
  · have hh : ∀ j, e j ≠ u := fun j he => h j (he.symm ▸ hm)
    simp [readState, state, blocks, config, selection_off hh, hu, hm]
  · simp [readState, state, blocks, config, hu, hm, selection_pos]

theorem readState_left {e : Fin r ↪ Fin d} {U : Finset (Fin d)}
    (h : ∀ i, e i ∉ U) (f : Fin r → Fin n) (i : Fin r) (v : Fin d → Fin l) :
    readState e f i U v (left (f i)) = config U v := by
  funext u
  by_cases hu : u = e i
  · subst u
    have hlt : left (f i) < right (f i) := Nat.lt_succ_self _
    simp [readState, state, blocks, config, selection_at, hlt, h i]
  exact readState_off h _ _ _ _ hu

theorem readState_right {e : Fin r ↪ Fin d} {U : Finset (Fin d)}
    (h : ∀ i, e i ∉ U) (f : Fin r → Fin n) (i : Fin r) (v : Fin d → Fin l) :
    readState e f i U v (right (f i)) = config (insert (e i) U) v := by
  funext u
  by_cases hu : u = e i
  · subst u
    simp [readState, state, blocks, config, selection_at]
  rw [readState_off h _ _ _ _ hu]
  simp [config, hu]

theorem readState_same (e : Fin r ↪ Fin d) (U : Finset (Fin d))
    (f : Fin r → Fin n) (i : Fin r) (v : Fin d → Fin l) {t : Fin n} (ht : f i ≠ t) :
    readState e f i U v (right t) = readState e f i U v (left t) := by
  funext u
  by_cases hu : u = e i
  · subst u
    rcases lt_or_gt_of_ne ht with h | h
    · have h₁ : right (f i) < left t := by simp only [Fin.lt_def, right, left]; omega
      have h₂ : right (f i) < right t := by simp only [Fin.lt_def, right]; omega
      simp [readState, blocks, state, selection_at, h₁, h₂, h₁.not_gt, h₂.not_gt]
    · have h₁ : left t < right (f i) := by simp only [Fin.lt_def, right, left]; omega
      have h₂ : right t < right (f i) := by simp only [Fin.lt_def, right]; omega
      simp [readState, blocks, state, selection_at, h₁, h₂]
  · simp [readState, blocks, hu]

theorem Pivot.detect {c : (Fin d → State l) → Z → Prop} {S : Finset (Fin d)}
    {e : Fin r ↪ Fin d} (h : ∀ i, e i ∉ S) (f : Fin r → Fin n) (i : Fin r)
    (P : Pivot c S (e i)) (t : Fin n) :
    (¬(c (readState e f i P.U P.v (right t)) P.z ↔
          c (readState e f i P.U P.v (left t)) P.z)) ↔ f i = t := by
  have hd (i : Fin r) : e i ∉ P.U := fun h' => h i (P.inside h')
  by_cases ht : f i = t
  · subst t
    rw [readState_right hd, readState_left hd]
    exact iff_of_true P.change rfl
  · rw [readState_same e P.U f i P.v ht]
    simp [ht]

end Block

end

/-! ## Splitting an array by a finite family of existence tests

Think of X as the set of first coordinates. A test asks whether the
second coordinate can realize a specified choice on s+1 queried rows,
whose length is l. Failure of a full grid in each fiber forces r rows
of differences between such tests on X.
-/

section
namespace Block
open Finset

abbrev Code (d s l : ℕ) := (Fin (s+1) ↪ Fin d) × (Fin d → Fin l)
abbrev Matrix (d l : ℕ) (Y : Type) := Fin d → Fin l → Y

variable {d r s l n m : ℕ} {X Y : Type}

/-- A block of s+1 rows cannot be steady. -/
theorem steady_bound (c : (Fin d → State l) → Code d s l → Prop)
    (hyes : ∀ (e : Fin (s+1) ↪ Fin d) (j : Fin d → Fin l) (U : Finset (Fin d)),
      (∀ i, e i ∈ U) → c (config U j) (e, j))
    (hno : ∀ e, ∃ j, ¬c (fun _ => none) (e, j))
    (S : Finset (Fin d)) (hS : Steady c S) : S.card ≤ s := by
  by_contra! hlt
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin (s+1)) ≤ S.card by simpa using hlt)
  obtain ⟨j, hj⟩ := hno e
  apply hj
  rw [← hS S (Subset.refl _) j]
  exact hyes e j S (fun i => he ⟨i, rfl⟩)

/-- For a test on r+s rows with the indicated two properties, there are
r ICT rows of length n on X. All sizes are fixed before seeing the test. -/
theorem split (d r s l n : ℕ) (hd : r+s ≤ d) (hl : 0 < l) :
    ∃ m : ℕ, ∀ {X Y : Type} (P : X → Prop) (b : Fin d → Fin m → Y)
      (test : X → Matrix d l Y → Code d s l → Prop),
      (∀ f : Fin d → Fin m, ∃ x, P x ∧
        ∀ (a : Fin d → Fin l → Fin m) (z : Code d s l),
          (∀ i j, a (z.1 i) j = f (z.1 i) ↔ j = z.2 (z.1 i)) →
          test x (fun i => b i ∘ a i) z) →
      (∀ x, P x → ∀ (a : Matrix d l Y) e, ∃ j, ¬test x a (e, j)) →
      ∃ (z : Fin r → Code d s l) (A B : Fin r → Fin n → Matrix d l Y),
        ∀ f : Fin r → Fin n, ∃ x, P x ∧
          ∀ i j, (¬(test x (A i j) (z i) ↔ test x (B i j) (z i))) ↔ f i = j := by
  classical
  obtain ⟨m, hm⟩ := marked_blocks (Code d s l → Prop) d l (width n)
  refine ⟨m, ?_⟩
  intro X Y P b test pos neg
  choose x hx hpos using pos
  obtain ⟨p, a, c, ha, hc⟩ := hm
    (fun f u => test (x f) (fun i => b i ∘ u i))
  let center : Fin d → Fin (width n) := fun _ => anchor n
  let bg : Fin d → Fin (width n) := fun _ => 0
  have hyes (e : Fin (s+1) ↪ Fin d) (v : Fin d → Fin l) (U : Finset (Fin d))
      (hU : ∀ i, e i ∈ U) : c (config U v) (e, v) := by
    let q := fun i => if i ∈ U then anchor n else (0 : Fin (width n))
    have heq : (fun i => state (center i) (q i) (v i)) = config U v := by
      funext i
      have h0 : 0 < anchor n := Nat.zero_lt_succ _
      by_cases hi : i ∈ U <;> simp [center, q, state, config, hi, h0]
    rw [← heq, ← hc]
    apply hpos
    intro i j
    simpa only [q, center, ite_eq_left (hU i)] using ha (e i) (anchor n) (v (e i)) j
  have hno (e : Fin (s+1) ↪ Fin d) : ∃ v, ¬c (fun _ => none) (e, v) := by
    let v := fun _ : Fin d => (⟨0, hl⟩ : Fin l)
    have heq : (fun i => state (center i) (bg i) (v i)) = fun _ => none := by
      funext i
      have h0 : 0 < anchor n := Nat.zero_lt_succ _
      simp [state, center, bg, h0]
    rw [← heq, ← hc]
    exact neg _ (hx _) _ _
  obtain ⟨S, e, he, hex⟩ := pivots c (steady_bound c hyes hno) hd
  let D (i : Fin r) := Classical.choice (hex i)
  let Q (i : Fin r) (w : Fin (width n)) : Matrix d l Y :=
    fun j => b j ∘ a j (blocks (D i).U (e i) w j) ((D i).v j)
  refine ⟨fun i => (D i).z, fun i j => Q i (right j), fun i j => Q i (left j), ?_⟩
  intro f
  let g (i : Fin d) := p i (selection e f i)
  refine ⟨x g, hx g, fun i j => ?_⟩
  have ht (w : Fin (width n)) :
      test (x g) (Q i w) = c (readState e f i (D i).U (D i).v w) :=
    hc (selection e f) (blocks (D i).U (e i) w) (D i).v
  rw [ht, ht]
  exact Pivot.detect he f i (D i) j

end Block

end

/-! ## Formulas for tests on fibers -/

section

open FirstOrder FirstOrder.Language

namespace Fiber
open Block

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {m n k d l s : ℕ}

/-- Move the first m variables into the parameters. -/
def specialize (φ : L.Formula (Fin (m+n) ⊕ Fin k)) :
    L.Formula (Fin n ⊕ Fin (m+k)) :=
  Formula.relabel (Sum.elim (Fin.addCases (m := m) (n := n)
    (fun i => Sum.inr (Fin.castAdd k i)) (fun j => Sum.inl j))
    (fun u => Sum.inr (Fin.natAdd m u))) φ

theorem holds_specialize (φ : L.Formula (Fin (m+n) ⊕ Fin k))
    (x : Fin m → M) (y : Fin n → M) (a : Fin k → M) :
    Holds (specialize φ) y (Fin.append x a) ↔ Holds φ (Fin.append x y) a := by
  rw [Holds, specialize, Formula.realize_relabel, Holds]
  refine iff_of_eq (congrArg φ.Realize ?_)
  funext v
  cases v with
  | inr j => exact Fin.append_right x a j
  | inl i =>
    cases i using Fin.addCases (m := m) (n := n) with
    | left i =>
      simp only [Function.comp_apply, Sum.elim_inl, Fin.addCases_left, Sum.elim_inr,
        Fin.append_left]
    | right i =>
      simp only [Function.comp_apply, Sum.elim_inl, Fin.addCases_right, Fin.append_right]

/-- The second tuple can realize precisely the requested positions
in each of the indicated rows while satisfying the finite guard γ. -/
def Test (φ : L.Formula (Fin (m+n) ⊕ Fin k)) (γ : L.Formula (Fin n))
    (x : Fin m → M) (a : Matrix d l (Fin k → M)) (z : Code d s l) : Prop :=
  ∃ y : Fin n → M, γ.Realize y ∧ ∀ i j,
    Holds φ (Fin.append x y) (a (z.1 i) j) ↔ j = z.2 (z.1 i)

abbrev Index (d l k : ℕ) := Fin d × Fin l × Fin k

def args (a : Matrix d l (Fin k → M)) : Index d l k → M :=
  fun t => a t.1 t.2.1 t.2.2

def pick (m n : ℕ) (i : Fin d) (j : Fin l) :
    Fin (m+n) ⊕ Fin k → (Fin m ⊕ Index d l k) ⊕ Fin n :=
  Sum.elim (Fin.addCases (m := m) (n := n) (fun u => Sum.inl (Sum.inl u)) Sum.inr)
    (fun v => Sum.inl (Sum.inr (i, j, v)))

theorem realize_pick (φ : L.Formula (Fin (m+n) ⊕ Fin k))
    (a : Matrix d l (Fin k → M)) (x : Fin m → M) (y : Fin n → M)
    (i : Fin d) (j : Fin l) :
    (φ.relabel (pick m n i j)).Realize (Sum.elim (Sum.elim x (args a)) y) ↔
      Holds φ (Fin.append x y) (a i j) := by
  rw [Formula.realize_relabel, Holds]
  refine iff_of_eq (congrArg φ.Realize ?_)
  funext v
  cases v with
  | inr => rfl
  | inl h =>
    cases h using Fin.addCases (m := m) (n := n) with
    | left u => simp only [Function.comp_apply, pick, Sum.elim_inl, Fin.addCases_left, Fin.append_left]
    | right u => simp only [Function.comp_apply, pick, Sum.elim_inl, Sum.elim_inr,
        Fin.addCases_right, Fin.append_right]

noncomputable def tester (φ : L.Formula (Fin (m+n) ⊕ Fin k)) (γ : L.Formula (Fin n))
    (z : Code d s l) : L.Formula (Fin m ⊕ Index d l k) :=
  Formula.iExs (Fin n) ((γ.relabel Sum.inr) ⊓
    Formula.iInf fun i : Fin (s+1) => Formula.iInf fun j : Fin l =>
      (φ.relabel (pick m n (z.1 i) j)).iff (if j = z.2 (z.1 i) then ⊤ else ⊥))

theorem realize_tester (φ : L.Formula (Fin (m+n) ⊕ Fin k)) (γ : L.Formula (Fin n))
    (a : Matrix d l (Fin k → M)) (x : Fin m → M) (z : Code d s l) :
    (tester φ γ z).Realize (Sum.elim x (args a)) ↔ Test φ γ x a z := by
  rw [tester, Formula.realize_iExs, Test]
  refine exists_congr fun y => ?_
  rw [Formula.realize_inf, Formula.realize_relabel, Sum.elim_comp_inr, Formula.realize_iInf]
  refine and_congr_right fun _ => forall_congr' fun i => ?_
  rw [Formula.realize_iInf]
  refine forall_congr' fun j => ?_
  rw [Formula.realize_iff, realize_pick]
  split <;> simp_all

theorem coding (φ : L.Formula (Fin (m+n) ⊕ Fin k)) (γ : L.Formula (Fin n))
    (d s l : ℕ) :
    ∃ (a : ℕ) (θ : L.Formula (Fin m ⊕ Fin a)),
      ∀ (N : Type) [L.Structure N] [Nontrivial N] (z : Code d s l)
        (b : Matrix d l (Fin k → N)), ∃ w : Fin a → N, ∀ x, Holds θ x w ↔ Test φ γ x b z := by
  obtain ⟨a, θ, hθ⟩ := code_finite (fun z : Code d s l => tester φ γ z)
  refine ⟨a, θ, fun N _ _ z b => ?_⟩
  obtain ⟨w, hw⟩ := hθ N z (args b)
  exact ⟨w, fun x => (hw x).trans (realize_tester φ γ b x z)⟩

theorem no_full_fiber {φ : L.Formula (Fin (m+n) ⊕ Fin k)} {γ : L.Formula (Fin n)}
    (h : ¬Grid T {γ} (specialize φ) (s+1) l) (hl : 0 < l)
    (N : T.ModelType.{0, 0, 0}) (x : Fin m → N) (a : Matrix d l (Fin k → N))
    (e : Fin (s+1) ↪ Fin d) : ∃ j, ¬Test φ γ x a (e, j) := by
  classical
  by_contra! h'
  apply h
  refine ⟨N, fun i j => Fin.append x (a (e i) j), fun f => ?_⟩
  let v : Fin d → Fin l := Function.extend e f (fun _ => ⟨0, hl⟩)
  obtain ⟨y, hy, hy'⟩ := h' v
  refine ⟨y, by simpa [Realizes] using hy, fun i j => ?_⟩
  rw [holds_specialize]
  have hv : v (e i) = f i := e.injective.extend_apply _ _ _
  simpa only [hv, eq_comm] using hy' i j

end Fiber

end

/-! ## Finite subadditivity of dp-rank

For each selection in a long array, fix a witness pair (x, y). Color
finite subarrays by the following tests at x. Can a second coordinate
satisfying a fixed finite guard realize a prescribed selection on the
queried rows? The guard comes from the excluded grid on the second
projection. The finite splitting lemma supplies the missing rows on x.
-/

section

open FirstOrder FirstOrder.Language

open Block Fiber

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} {m n k d r s l : ℕ}
    {p : Set (L.Formula (Fin m))} {q : Set (L.Formula (Fin n))} {w : Set (L.Formula (Fin (m+n)))}

theorem split_tuple (z : Fin (m+n) → M) :
    ∃ (x : Fin m → M) (y : Fin n → M), z = Fin.append x y := by
  refine ⟨z ∘ Fin.castAdd n, z ∘ Fin.natAdd m, ?_⟩
  funext i
  cases i using Fin.addCases (m := m) (n := n) with
  | left j => rw [Fin.append_left]; rfl
  | right j => rw [Fin.append_right]; rfl

/-- A pattern on pairs has enough depth in its first projection if a fixed
number of rows is already excluded in the second projection. -/
theorem depth_left_of_excluded_right
    (proj : ∀ (N : T.ModelType.{0, 0, 0}) (x : Fin m → N) (y : Fin n → N),
      Realizes w (Fin.append x y) → Realizes p x ∧ Realizes q y)
    (hw : Depth T w d) (hd : 0 < d) (hsize : r+s ≤ d) (hq : ¬Depth T q (s+1)) :
    Depth T p r := by
  classical
  obtain ⟨k, φ, hφ⟩ := hw.uniform hd
  obtain ⟨l, hl, hn⟩ := no_grid hq (specialize (m := m) (n := n) φ)
  obtain ⟨S, hS⟩ := finite_grid_fragment hn
  obtain ⟨a, θ, hθ⟩ := coding φ (fragment S) d s l
  apply depth_of_grids (φ := change θ)
  intro t
  obtain ⟨b, hb⟩ := Block.split d r s l t hsize (by omega)
  obtain ⟨N, B, hB⟩ := hφ (b+2)
  have : Nontrivial N :=
    nontrivial_of_array hB hd (by omega)
  let inc := Fin.castLE (show b ≤ b+2 by omega)
  let A := fun i j => B i (inc j)
  have hg : ∀ f : Fin d → Fin b, ∃ x : Fin m → N, Realizes p x ∧
      ∀ (u : Fin d → Fin l → Fin b) (z : Code d s l),
      (∀ i j, u (z.1 i) j = f (z.1 i) ↔ j = z.2 (z.1 i)) →
      Test φ (fragment S) x (fun i => A i ∘ u i) z := by
    intro f
    obtain ⟨v, hv, hv'⟩ := hB (inc ∘ f)
    obtain ⟨x, y, rfl⟩ := split_tuple v
    obtain ⟨hx, hy⟩ := proj N x y hv
    refine ⟨x, hx, fun u z hu => ⟨y, hy.fragment S, fun i j => ?_⟩⟩
    refine (hv' _ _).trans ?_
    exact ((Fin.castLE_injective _).eq_iff.trans eq_comm).trans (hu i j)
  obtain ⟨z, R, B', hf⟩ := hb (Realizes p) A (Test φ (fragment S)) hg
    (fun x _ u e => no_full_fiber hS (by omega) N x u e)
  choose c hc using fun i j => hθ N (z i) (R i j)
  choose c' hc' using fun i j => hθ N (z i) (B' i j)
  refine ⟨N, fun i j => Fin.append (c i j) (c' i j), fun f => ?_⟩
  obtain ⟨x, hx, he⟩ := hf f
  exact ⟨x, hx, fun i j => by rw [holds_change, hc, hc']; exact he i j⟩

theorem subadditivity
    (proj : ∀ (N : T.ModelType.{0, 0, 0}) (x : Fin m → N) (y : Fin n → N),
      Realizes w (Fin.append x y) → Realizes p x ∧ Realizes q y)
    (hp : ¬Depth T p (r+1)) (hq : ¬Depth T q (s+1)) :
    ¬Depth T w (r+s+1) :=
  fun hw => hp (depth_left_of_excluded_right proj hw (by omega) (by omega) hq)

/-- The exact rank of a Cartesian power of the home sort. -/
theorem home_rank (h : HasRank T (∅ : Set (L.Formula (Fin 1))) r) (m : ℕ) (hm : 1 ≤ m) :
    HasRank T (∅ : Set (L.Formula (Fin m))) (m*r) := by
  refine ⟨h.1.unary_copies m, ?_⟩
  induction m, hm using Nat.le_induction with
  | base => simpa only [one_mul] using h.2
  | succ m _ ih =>
    rw [Nat.succ_mul]
    exact subadditivity (m := m) (n := 1) (fun _ _ _ _ => by simp [Realizes]) ih h.2

end

end
end VC
