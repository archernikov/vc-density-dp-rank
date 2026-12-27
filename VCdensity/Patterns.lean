module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Combinatorics.SetFamily.Shatter
public import Mathlib.Data.Nat.Choose.Bounds
public import Mathlib.ModelTheory.Ultraproducts
public import Mathlib.Order.Filter.AtTopBot.Finset
public import VCdensity.Basic

/-! # Coding ICT patterns and bounding the shatter function -/

namespace VC
@[expose] public section

/-! ## Finite ICT patterns, coding the rows in one formula, and shattering -/

section

open FirstOrder FirstOrder.Language

variable {L : Language.{0, 0}} {m k n r s : ℕ} {T : L.Theory} {M : Type} [L.Structure M]
    {p : Set (L.Formula (Fin m))} {φ : L.Formula (Fin m ⊕ Fin k)} {b : Fin n → Fin k → M}

theorem mem_traces {u : Finset (Fin n)} :
    u ∈ traces p φ b ↔
      ∃ x : Fin m → M, Realizes p x ∧ ∀ j, j ∈ u ↔ Holds φ x (b j) := by
  classical
  simp [traces]

/-- Restricting a pattern to fewer rows. We can ask the longer pattern for
one more column to fill unused positions even when n is zero. -/
theorem Depth.mono (hd : Depth T p r) (h : s ≤ r) : Depth T p s := by
  obtain ⟨l, ψ, hψ⟩ := hd
  refine ⟨fun i => l (i.castLE h), fun i => ψ (i.castLE h), fun n => ?_⟩
  obtain ⟨M, a, ha⟩ := hψ (n+1)
  refine ⟨M, fun i j => a (i.castLE h) j.castSucc, fun f => ?_⟩
  let g : Fin r → Fin (n+1) := fun i =>
    if h' : i.val < s then (f ⟨i.val, h'⟩).castSucc else 0
  obtain ⟨x, hx, hx'⟩ := ha g
  refine ⟨x, hx, fun i j => (hx' _ _).trans ?_⟩
  simp [g, i.isLt]

theorem Depth.realized (hd : Depth T p r) :
    ∃ (N : T.ModelType.{0, 0, 0}) (x : Fin m → N), Realizes p x := by
  obtain ⟨_, _, h⟩ := hd
  obtain ⟨N, _, hN⟩ := h 1
  obtain ⟨x, hx, _⟩ := hN (fun _ => 0)
  exact ⟨N, x, hx⟩

theorem depth_zero_iff : Depth T p 0 ↔
    ∃ (N : T.ModelType.{0, 0, 0}) (x : Fin m → N), Realizes p x := by
  refine ⟨Depth.realized, ?_⟩
  rintro ⟨N, x, hx⟩
  exact ⟨fun i => i.elim0, fun i => i.elim0, fun _ => ⟨N, fun i => i.elim0, fun _ =>
    ⟨x, hx, fun i => i.elim0⟩⟩⟩

/-- Row i carries a parameter block of its own arity. The tag is one
equality to an anchor, with one tag variable per row. -/
theorem tag {ι : Type} [Fintype ι] {l : ι → ℕ}
    (ψ : ∀ i, L.Formula (Fin m ⊕ Fin (l i))) :
    ∃ (a : ℕ) (θ : L.Formula (Fin m ⊕ Fin a)),
      ∀ (N : Type) [L.Structure N] [Nontrivial N] (i : ι) (y : Fin (l i) → N),
        ∃ z : Fin a → N, ∀ x, Holds θ x z ↔ Holds (ψ i) x y := by
  classical
  let A := (Σ i, Fin (l i)) ⊕ (ι ⊕ Unit)
  let e := Fintype.equivFin A
  let key (i : ι) := e (Sum.inr (Sum.inl i))
  let star := e (Sum.inr (Sum.inr ()))
  let ren (i : ι) : Fin m ⊕ Fin (l i) → Fin m ⊕ Fin (Fintype.card A) :=
    Sum.map id (fun j => e (Sum.inl ⟨i, j⟩))
  let t (i : ι) : L.Formula (Fin m ⊕ Fin (Fintype.card A)) :=
    (Term.var (Sum.inr (key i))).equal (Term.var (Sum.inr star))
  refine ⟨_, Formula.iSup (fun i => t i ⊓ (ψ i).relabel (ren i)), ?_⟩
  intro N _ _ i y
  obtain ⟨a, b, hab⟩ := exists_pair_ne N
  let data (j : ι) : Fin (l j) → N := if h : j = i then h.symm ▸ y else fun _ => a
  let val : A → N := Sum.elim (fun z => data z.1 z.2)
    (Sum.elim (fun j => if j = i then a else b) (fun _ => a))
  let z := val ∘ e.symm
  refine ⟨z, fun x => ?_⟩
  have ht (j : ι) : (t j).Realize (Sum.elim x z) ↔ j = i := by
    simp [t, z, key, star, val, Ne.symm hab]
  have hr : Sum.elim x z ∘ ren i = Sum.elim x y := by
    funext v
    cases v with
    | inl => rfl
    | inr j => simp [z, ren, val, data]
  simp only [Holds, Formula.realize_iSup, Formula.realize_inf, ht, Formula.realize_relabel,
    exists_eq_left, hr]

/-- One formula has full finite grids of all sufficiently large widths.
In particular it is independent of the desired accuracy in a density bound. -/
theorem Depth.grids (hd : Depth T p r) (hr : 0 < r) :
    ∃ (a : ℕ) (θ : L.Formula (Fin m ⊕ Fin a)),
      ∀ n : ℕ, 2 ≤ n → ∃ (N : T.ModelType.{0, 0, 0}) (b : Fin (r*n) → Fin a → N),
        ∀ f : Fin r → Fin n, ∃ x : Fin m → N, Realizes p x ∧
          ∀ i j, Holds θ x (b (finProdFinEquiv (i, j))) ↔ f i = j := by
  obtain ⟨l, ψ, hψ⟩ := hd
  obtain ⟨a, θ, hθ⟩ := tag ψ
  refine ⟨a, θ, fun n hn => ?_⟩
  obtain ⟨N, c, hc⟩ := hψ n
  have : Nontrivial N := by
    let i : Fin r := ⟨0, hr⟩
    let j : Fin n := ⟨0, by omega⟩
    let j' : Fin n := ⟨1, by omega⟩
    obtain ⟨x, _, hx⟩ := hc (fun _ => j)
    by_contra! h
    have hj : Holds (ψ i) x (c i j) := (hx i j).mpr rfl
    rw [Subsingleton.elim (c i j) (c i j')] at hj
    have he : j = j' := (hx i j').mp hj
    exact Nat.zero_ne_one (congrArg Fin.val he)
  choose z hz using fun i j => hθ N i (c i j)
  let b := fun t : Fin (r*n) =>
    z (finProdFinEquiv.symm t).1 (finProdFinEquiv.symm t).2
  refine ⟨N, b, fun f => ?_⟩
  obtain ⟨x, hx, h⟩ := hc f
  exact ⟨x, hx, fun i j => by simpa only [b, _root_.Equiv.symm_apply_apply] using (hz i j x).trans (h i j)⟩

/-- A grid gives n^r distinct truth vectors on r*n positions. -/
theorem Depth.lower (hd : Depth T p r) (hr : 0 < r) :
    ∃ (a : ℕ) (θ : L.Formula (Fin m ⊕ Fin a)),
      ∀ n : ℕ, 2 ≤ n → ∃ (N : T.ModelType.{0, 0, 0}) (b : Fin (r*n) → Fin a → N),
        n^r ≤ (traces p θ b).card := by
  classical
  obtain ⟨a, θ, hθ⟩ := hd.grids hr
  refine ⟨a, θ, fun n hn => ?_⟩
  obtain ⟨N, d, h⟩ := hθ n hn
  let code (f : Fin r → Fin n) :=
    Finset.univ.filter fun t : Fin (r*n) =>
      f (finProdFinEquiv.symm t).1 = (finProdFinEquiv.symm t).2
  have hc (f : Fin r → Fin n) (i : Fin r) (j : Fin n) :
      finProdFinEquiv (i, j) ∈ code f ↔ f i = j := by
    simp only [code, Finset.mem_filter, Finset.mem_univ, true_and, _root_.Equiv.symm_apply_apply]
  have hmem (f : Fin r → Fin n) : code f ∈ traces p θ d := by
    obtain ⟨x, hx, hx'⟩ := h f
    refine mem_traces.mpr ⟨x, hx, fun t => ?_⟩
    obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective t
    exact (hc f i j).trans (hx' i j).symm
  have hi : Function.Injective code := by
    intro f g hfg
    funext i
    apply (hc f i (g i)).mp
    rw [hfg]
    exact (hc g i (g i)).mpr rfl
  refine ⟨N, d, ?_⟩
  have hle := Fintype.card_le_of_injective (fun f => (⟨code f, hmem f⟩ : ↥(traces p θ d)))
    (fun _ _ e => hi (congrArg Subtype.val e))
  simpa [Fintype.card_fun] using hle

end

/-! ## Uniform rows and finite formula families -/

section

open FirstOrder FirstOrder.Language

variable {L : Language.{0, 0}} {m l k r n : ℕ} {T : L.Theory} {M : Type} [L.Structure M]
    {p : Set (L.Formula (Fin m))} {φ : L.Formula (Fin m ⊕ Fin k)}

def Grid (T : L.Theory) (p : Set (L.Formula (Fin m)))
    (φ : L.Formula (Fin m ⊕ Fin k)) (r n : ℕ) : Prop :=
  ∃ (N : T.ModelType.{0, 0, 0}) (b : Fin r → Fin n → Fin k → N),
    ∀ f : Fin r → Fin n, ∃ x : Fin m → N, Realizes p x ∧
      ∀ i j, Holds φ x (b i j) ↔ f i = j

theorem Grid.truncate (h : Grid T p φ r n) (hl : l ≤ n) : Grid T p φ r l := by
  obtain ⟨N, b, hb⟩ := h
  refine ⟨N, fun i j => b i (j.castLE hl), fun f => ?_⟩
  obtain ⟨x, hx, h'⟩ := hb (Fin.castLE hl ∘ f)
  exact ⟨x, hx, fun i j =>
    (h' i (j.castLE hl)).trans (Fin.castLE_injective hl).eq_iff⟩

theorem depth_of_grids (h : ∀ n, Grid T p φ r n) : Depth T p r :=
  ⟨fun _ => k, fun _ => φ, h⟩

theorem Depth.uniform (h : Depth T p r) (hr : 0 < r) :
    ∃ (a : ℕ) (θ : L.Formula (Fin m ⊕ Fin a)), ∀ n, Grid T p θ r n := by
  obtain ⟨a, θ, ht⟩ := h.grids hr
  refine ⟨a, θ, fun n => ?_⟩
  obtain ⟨N, b, hb⟩ := ht (n+2) (by omega)
  have hg : Grid T p θ r (n+2) := ⟨N, fun i j => b (finProdFinEquiv (i, j)), hb⟩
  exact hg.truncate (by omega)

theorem no_grid (h : ¬Depth T p r) (φ : L.Formula (Fin m ⊕ Fin k)) :
    ∃ n : ℕ, 2 ≤ n ∧ ¬Grid T p φ r n := by
  by_contra! h'
  exact h (depth_of_grids (φ := φ) fun n =>
    (h' (n+2) (by omega)).truncate (by omega))

theorem nontrivial_of_array {b : Fin r → Fin n → Fin k → M}
    (h : ∀ f : Fin r → Fin n, ∃ x : Fin m → M, Realizes p x ∧
      ∀ i j, Holds φ x (b i j) ↔ f i = j) (hr : 0 < r) (hn : 2 ≤ n) :
    Nontrivial M := by
  let i : Fin r := ⟨0, hr⟩
  let j : Fin n := ⟨0, by omega⟩
  let j' : Fin n := ⟨1, by omega⟩
  obtain ⟨x, _, hx⟩ := h (fun _ => j)
  by_contra! h
  have hj : Holds φ x (b i j) := (hx i j).mpr rfl
  rw [Subsingleton.elim (b i j) (b i j')] at hj
  have he : j = j' := (hx i j').mp hj
  exact Nat.zero_ne_one (congrArg Fin.val he)

/-- Combine finitely many formulas and relabel any finite parameter index
type. Parameters for the combined test can be chosen separately for each row. -/
theorem code_finite {ι β : Type} [Finite ι] [Finite β]
    (ψ : ι → L.Formula (Fin m ⊕ β)) :
    ∃ (a : ℕ) (θ : L.Formula (Fin m ⊕ Fin a)),
      ∀ (N : Type) [L.Structure N] [Nontrivial N] (i : ι) (y : β → N),
        ∃ z : Fin a → N, ∀ x, Holds θ x z ↔ (ψ i).Realize (Sum.elim x y) := by
  classical
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite β
  let e := Fintype.equivFin β
  obtain ⟨a, θ, hθ⟩ := tag (l := fun _ : ι => Fintype.card β)
    (fun i => (ψ i).relabel (Sum.map id e))
  refine ⟨a, θ, fun N _ _ i y => ?_⟩
  obtain ⟨z, hz⟩ := hθ N i (y ∘ e.symm)
  refine ⟨z, fun x => (hz x).trans ?_⟩
  rw [Holds, Formula.realize_relabel]
  have h : Sum.elim x (y ∘ e.symm) ∘ Sum.map id e = Sum.elim x y := by
    funext a
    cases a <;> simp
  rw [h]

/-- Exclusive disjunction of two instances of the same test. -/
def change (φ : L.Formula (Fin m ⊕ Fin k)) : L.Formula (Fin m ⊕ Fin (k+k)) :=
  ((φ.relabel (Sum.map id (Fin.castAdd k))).iff
    (φ.relabel (Sum.map id (Fin.natAdd k)))).not

theorem holds_change (x : Fin m → M) (u v : Fin k → M) :
    Holds (change φ) x (Fin.append u v) ↔ ¬(Holds φ x u ↔ Holds φ x v) := by
  have hl : Sum.elim x (Fin.append u v) ∘ Sum.map id (Fin.castAdd k) = Sum.elim x u := by
    funext z
    cases z <;> simp [Fin.append_left]
  have hr : Sum.elim x (Fin.append u v) ∘ Sum.map id (Fin.natAdd k) = Sum.elim x v := by
    funext z
    cases z with
    | inl => rfl
    | inr j => exact Fin.append_right u v j
  simp only [Holds, change, Formula.realize_not, Formula.realize_iff, Formula.realize_relabel,
    hl, hr]

end

/-! ## Ultraproducts of models and finite fragments of a type -/

section

open FirstOrder FirstOrder.Language Filter

variable {L : Language.{0, 0}} {T : L.Theory} {ι : Type} {m k n r : ℕ}

namespace Limit

variable (u : Ultrafilter ι) (N : ι → T.ModelType.{0, 0, 0})

noncomputable abbrev Domain := u.toFilter.Product (fun i => (N i).Carrier)

theorem models : Domain u N ⊨ T := by
  refine ⟨fun φ hφ => ?_⟩
  rw [Ultraproduct.sentence_realize]
  exact Eventually.of_forall fun i => Theory.realize_sentence_of_mem T hφ

noncomputable abbrev model : T.ModelType.{0, 0, 0} := by
  have := models u N
  exact Theory.ModelType.of T (Domain u N)

noncomputable def tuple {α : Type} (x : ∀ i, α → N i) : α → model u N :=
  fun j => ((fun i => x i j) : Domain u N)

theorem realize {α : Type} (φ : L.Formula α) (x : ∀ i, α → N i) :
    φ.Realize (tuple u N x) ↔ ∀ᶠ i in u, φ.Realize (x i) :=
  Ultraproduct.realize_formula_cast (M := fun i => (N i).Carrier)
    (u := u) φ (fun j i => x i j)

theorem holds (φ : L.Formula (Fin m ⊕ Fin k)) (x : ∀ i, Fin m → N i)
    (b : ∀ i, Fin k → N i) :
    Holds φ (tuple u N x) (tuple u N b) ↔ ∀ᶠ i in u, Holds φ (x i) (b i) := by
  have he : Sum.elim (tuple u N x) (tuple u N b) =
      tuple u N (fun i => Sum.elim (x i) (b i)) := by
    funext j
    cases j <;> rfl
  rw [Holds, he]
  exact realize u N φ _

end Limit

variable {p : Set (L.Formula (Fin m))} {φ : L.Formula (Fin m ⊕ Fin k)}

noncomputable def fragment (S : Finset ↥p) : L.Formula (Fin m) :=
  Formula.iInf fun ψ : ↥S => (ψ.val : L.Formula (Fin m))

theorem Realizes.fragment {M : Type} [L.Structure M] {x : Fin m → M}
    (hx : Realizes p x) (S : Finset ↥p) : (VC.fragment S).Realize x :=
  Formula.realize_iInf.mpr fun ψ => hx _ ψ.val.property

/-- A fixed impossible grid is already impossible on a single
finite conjunction from the partial type. -/
theorem finite_grid_fragment (h : ¬Grid T p φ r n) :
    ∃ S : Finset ↥p, ¬Grid T {fragment S} φ r n := by
  classical
  by_contra! h'
  unfold Grid at h'
  choose N b hb using h'
  choose x hx hp using hb
  let u := Ultrafilter.of (atTop : Filter (Finset ↥p))
  apply h
  refine ⟨Limit.model u N, fun i j => Limit.tuple u N (fun S => b S i j), ?_⟩
  intro f
  refine ⟨Limit.tuple u N (fun S => x S f), ?_, ?_⟩
  · intro ψ hψ
    apply (Limit.realize u N ψ _).mpr
    have hev : ∀ᶠ S : Finset ↥p in u, (⟨ψ, hψ⟩ : ↥p) ∈ S :=
      (eventually_ge_atTop ({⟨ψ, hψ⟩} : Finset ↥p) |>.mono
        (fun _ hs => hs (Finset.mem_singleton_self _))).filter_mono (Ultrafilter.of_le _)
    apply hev.mono
    intro S hS
    have hS' := hx S f _ (Set.mem_singleton (fragment S))
    exact (Formula.realize_iInf.mp hS') ⟨⟨ψ, hψ⟩, hS⟩
  · intro i j
    rw [Limit.holds]
    exact (eventually_congr (Eventually.of_forall fun S => hp S f i j)).trans eventually_const

end

/-! ## Degenerate ranks and Cartesian copies of a unary pattern -/

section

open FirstOrder FirstOrder.Language

variable {L : Language.{0, 0}} {m k n r : ℕ} {T : L.Theory} {M : Type} [L.Structure M]
    {p : Set (L.Formula (Fin m))} {φ : L.Formula (Fin m ⊕ Fin k)} {b : Fin n → Fin k → M}

/-- Distinct traces have distinct representatives realizing the type. -/
theorem representatives (p : Set (L.Formula (Fin m))) (φ : L.Formula (Fin m ⊕ Fin k))
    (b : Fin n → Fin k → M) :
    ∃ x : ↥(traces p φ b) → Fin m → M, Function.Injective x ∧
      (∀ u, Realizes p (x u)) ∧ ∀ u j, j ∈ u.val ↔ Holds φ (x u) (b j) := by
  choose x hx hm using fun u : ↥(traces p φ b) => mem_traces.mp u.property
  refine ⟨x, ?_, hx, hm⟩
  intro u v e
  apply Subtype.ext
  exact Finset.ext fun j => by rw [hm, hm, e]

/-- Equality of two m-tuples, including the unique empty tuple when m = 0. -/
noncomputable def tupleEq (L : Language.{0, 0}) (m : ℕ) : L.Formula (Fin m ⊕ Fin m) :=
  Formula.iInf fun i : Fin m => (Term.var (Sum.inl i)).equal (Term.var (Sum.inr i))

theorem holds_tupleEq (x y : Fin m → M) : Holds (tupleEq L m) x y ↔ x = y := by
  simp [Holds, tupleEq, Formula.realize_iInf, funext_iff]

theorem depth_one_of_injections
    (h : ∀ n : ℕ, ∃ (N : T.ModelType.{0, 0, 0}) (x : Fin n → Fin m → N),
      Function.Injective x ∧ ∀ i, Realizes p (x i)) :
    Depth T p 1 := by
  refine ⟨fun _ => m, fun _ => tupleEq L m, fun n => ?_⟩
  obtain ⟨N, x, hi, hx⟩ := h n
  refine ⟨N, fun _ => x, fun f => ⟨x (f 0), hx _, fun i j => ?_⟩⟩
  rw [Subsingleton.elim i (0 : Fin 1), holds_tupleEq, hi.eq_iff]

/-- If depth one is excluded, one constant bounds all trace counts, even
as the formula and its parameter arity vary. -/
theorem bounded_of_not_depth_one (h : ¬Depth T p 1) :
    ∃ C : ℕ, ∀ (a : ℕ) (ψ : L.Formula (Fin m ⊕ Fin a)) (n : ℕ)
      (N : T.ModelType.{0, 0, 0}) (b : Fin n → Fin a → N), (traces p ψ b).card ≤ C := by
  by_contra! hh
  apply h
  apply depth_one_of_injections
  intro t
  obtain ⟨a, ψ, n, N, b, hb⟩ := hh t
  obtain ⟨x, hi, hx, _⟩ := representatives p ψ b
  let e := Fintype.equivFin ↥(traces p ψ b)
  have hle : t ≤ Fintype.card ↥(traces p ψ b) := by simpa using hb.le
  exact ⟨N, x ∘ e.symm ∘ Fin.castLE hle, hi.comp (e.symm.injective.comp (Fin.castLE_injective _)),
    fun _ => hx _⟩

/-- Each of m object coordinates can carry its own independent copy
of the same unary array. No amalgamation of different models is needed. -/
theorem Depth.unary_copies (hd : Depth T (∅ : Set (L.Formula (Fin 1))) r) (m : ℕ) :
    Depth T (∅ : Set (L.Formula (Fin m))) (m*r) := by
  obtain ⟨l, ψ, hψ⟩ := hd
  let e : Fin (m*r) ≃ Fin m × Fin r := finProdFinEquiv.symm
  let ren (i : Fin m) (j : Fin r) : Fin 1 ⊕ Fin (l j) → Fin m ⊕ Fin (l j) :=
    Sum.map (fun _ => i) id
  refine ⟨fun t => l (e t).2, fun t =>
    (ψ (e t).2).relabel (ren (e t).1 (e t).2), fun n => ?_⟩
  obtain ⟨N, a, ha⟩ := hψ n
  refine ⟨N, fun t => a (e t).2, fun f => ?_⟩
  choose x _ hx using fun i : Fin m => ha (fun j => f (e.symm (i, j)))
  let y : Fin m → N := fun i => x i 0
  refine ⟨y, by simp [Realizes], fun t j => ?_⟩
  have H (i : Fin m) (k : Fin r) :
      Sum.elim y (a k j) ∘ ren i k = Sum.elim (x i) (a k j) := by
    funext z
    cases z with
    | inl z => rw [Subsingleton.elim z (0 : Fin 1)]; rfl
    | inr => rfl
  rw [Holds, Formula.realize_relabel, H]
  simpa only [Holds, Prod.mk.eta, _root_.Equiv.symm_apply_apply] using
    hx (e t).1 (e t).2 j

end

/-! ## A finite depth bound excludes shattering in either orientation,
uniformly in the model. These arguments only use the formulas displayed.
-/

section

open FirstOrder FirstOrder.Language

variable {L : Language.{0, 0}} {m k r n : ℕ} {T : L.Theory} {M : Type} [L.Structure M]
    {p : Set (L.Formula (Fin m))} {φ : L.Formula (Fin m ⊕ Fin k)}

/-- All Boolean assignments on the indexed labels occur on p. -/
def Full (p : Set (L.Formula (Fin m))) (φ : L.Formula (Fin m ⊕ Fin k))
    {ι : Type} (b : ι → Fin k → M) : Prop :=
  ∀ f : ι → Prop, ∃ x : Fin m → M, Realizes p x ∧ ∀ i, Holds φ x (b i) ↔ f i

/-- Orient the same relation with the parameters doing the shattering. -/
def DualFull (p : Set (L.Formula (Fin m))) (φ : L.Formula (Fin m ⊕ Fin k))
    {ι : Type} (x : ι → Fin m → M) : Prop :=
  (∀ i, Realizes p (x i)) ∧
    ∀ f : ι → Prop, ∃ b : Fin k → M, ∀ i, Holds φ (x i) b ↔ f i

theorem Full.restrict {ι κ : Type} {b : ι → Fin k → M} (h : Full p φ b)
    (e : κ ↪ ι) : Full p φ (b ∘ e) := by
  intro f
  obtain ⟨x, hx, h'⟩ := h (fun i => ∃ j, e j = i ∧ f j)
  exact ⟨x, hx, fun i => (h' (e i)).trans (by simp)⟩

theorem DualFull.restrict {ι κ : Type} {x : ι → Fin m → M} (h : DualFull p φ x)
    (e : κ ↪ ι) : DualFull p φ (x ∘ e) := by
  refine ⟨fun i => h.1 (e i), fun f => ?_⟩
  obtain ⟨b, hb⟩ := h.2 (fun i => ∃ j, e j = i ∧ f j)
  exact ⟨b, fun i => (hb (e i)).trans (by simp)⟩

theorem DualFull.transpose {ι : Type} {x : (ι → Prop) → Fin m → M}
    (h : DualFull p φ x) : ∃ b : ι → Fin k → M, Full p φ b := by
  choose b hb using fun i : ι => h.2 (fun f => f i)
  exact ⟨b, fun f => ⟨x f, h.1 f, fun i => hb i f⟩⟩

theorem Full.transpose {ι : Type} {b : (ι → Prop) → Fin k → M}
    (h : Full p φ b) : ∃ x : ι → Fin m → M, DualFull p φ x := by
  choose x hx h' using fun i : ι => h (fun f => f i)
  exact ⟨x, hx, fun f => ⟨b f, fun i => h' i f⟩⟩

/-- Arbitrarily large shattered samples for one formula supply all depths. -/
theorem depth_of_shattering (φ : L.Formula (Fin m ⊕ Fin k))
    (h : ∀ n : ℕ, ∃ (N : T.ModelType.{0, 0, 0}) (b : Fin n → Fin k → N), Full p φ b)
    (r : ℕ) : Depth T p r := by
  refine ⟨fun _ => k, fun _ => φ, fun n => ?_⟩
  obtain ⟨N, b, hb⟩ := h (r*n)
  have h' := hb.restrict (@finProdFinEquiv r n).toEmbedding
  refine ⟨N, fun i j => b (finProdFinEquiv (i, j)), fun f => ?_⟩
  obtain ⟨x, hx, hφ⟩ := h' (fun ij => f ij.1 = ij.2)
  exact ⟨x, hx, fun i j => hφ (i, j)⟩

theorem no_full (h : ¬Depth T p r) (φ : L.Formula (Fin m ⊕ Fin k)) :
    ∃ n : ℕ, ∀ (N : T.ModelType.{0, 0, 0}) (b : Fin n → Fin k → N), ¬Full p φ b := by
  by_contra! hh
  exact h (depth_of_shattering φ hh r)

theorem no_dualFull (h : ¬Depth T p r) (φ : L.Formula (Fin m ⊕ Fin k)) :
    ∃ n : ℕ, ∀ (N : T.ModelType.{0, 0, 0}) (x : Fin n → Fin m → N), ¬DualFull p φ x := by
  classical
  obtain ⟨n, hn⟩ := no_full h φ
  let e := Fintype.equivFin (Fin n → Prop)
  refine ⟨Fintype.card (Fin n → Prop), fun N x hx => ?_⟩
  obtain ⟨b, hb⟩ := (hx.restrict e.toEmbedding).transpose
  exact hn N b hb

end

/-! ## Uniform polynomial bounds for one fixed formula on a finite-rank partial type
The exponent here is the ordinary VC dimension bound, before sharpening.
-/

section

open FirstOrder FirstOrder.Language Finset

variable {L : Language.{0, 0}} {m k r n d : ℕ} {T : L.Theory} {M : Type} [L.Structure M]
    {p : Set (L.Formula (Fin m))} {φ : L.Formula (Fin m ⊕ Fin k)} {b : Fin n → Fin k → M}

/-- Pull back a shattered subset along any injection into its positions. -/
theorem full_of_shatters {s : Finset (Fin n)} (h : (traces p φ b).Shatters s)
    {ι : Type} (e : ι ↪ Fin n) (he : Set.range e ⊆ s) : Full p φ (b ∘ e) := by
  classical
  intro f
  let t := s.filter fun j => ∃ i, e i = j ∧ f i
  obtain ⟨u, hu, hut⟩ := h (filter_subset _ _ : t ⊆ s)
  obtain ⟨x, hx, ht⟩ := mem_traces.mp hu
  refine ⟨x, hx, fun i => ?_⟩
  have hi : e i ∈ s := he ⟨i, rfl⟩
  have hti : e i ∈ t ↔ f i := by simp [t, hi]
  change s ∩ u = t at hut
  rw [← hut, mem_inter, and_iff_right hi] at hti
  exact (ht (e i)).symm.trans hti

theorem vcDim_bound (h : ¬Depth T p r) (φ : L.Formula (Fin m ⊕ Fin k)) :
    ∃ d : ℕ, ∀ (n : ℕ) (N : T.ModelType.{0, 0, 0}) (b : Fin n → Fin k → N),
      (traces p φ b).vcDim ≤ d := by
  obtain ⟨d, hd⟩ := no_full h φ
  refine ⟨d, fun n N b => ?_⟩
  apply Finset.sup_le
  intro s hs
  by_contra! hds
  obtain ⟨e, he⟩ := Function.Embedding.exists_of_card_le_finset
    (show Fintype.card (Fin d) ≤ s.card by simpa using hds.le)
  exact hd N _ (full_of_shatters (mem_shatterer.mp hs) e he)

/-- Polynomial form of the Sauer–Shelah bound. -/
theorem sauer {A : Finset (Finset (Fin n))} (hd : A.vcDim ≤ d) (hn : 0 < n) :
    A.card ≤ (d+1)*n^d := by
  calc
    _ ≤ A.shatterer.card := card_le_card_shatterer A
    _ ≤ ∑ i ∈ Iic A.vcDim, n.choose i := by
      simpa using (card_shatterer_le_sum_vcDim (𝒜 := A))
    _ ≤ ∑ _i ∈ Iic A.vcDim, n^d := by
      apply sum_le_sum
      intro i hi
      exact (Nat.choose_le_pow n i).trans
        (Nat.pow_le_pow_right hn ((mem_Iic.mp hi).trans hd))
    _ = (A.vcDim+1)*n^d := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_succ hd)

/-- Every fixed formula has a polynomial bound with an exponent
independent of the model. -/
theorem trace_polynomial (h : ¬Depth T p r) (φ : L.Formula (Fin m ⊕ Fin k)) :
    ∃ d : ℕ, ∀ (n : ℕ), 0 < n → ∀ (N : T.ModelType.{0, 0, 0}) (b : Fin n → Fin k → N),
      (traces p φ b).card ≤ (d+1)*n^d := by
  obtain ⟨d, hd⟩ := vcDim_bound h φ
  exact ⟨d, fun n hn N b => sauer (hd n N b) hn⟩

end

end
end VC
