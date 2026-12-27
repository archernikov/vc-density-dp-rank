module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Order.Hom.Set
public import VCdensity.Finite.Allocation
public import VCdensity.Finite.Compression
public import VCdensity.Finite.Majority
public import VCdensity.Model.LocalRank

/-! # A fixed parameter scheme for independent products -/

namespace VC
@[expose] public section

open Finset Filter
open FirstOrder FirstOrder.Language
open scoped BigOperators Classical

/-! ## Coding a majority vote by one formula -/

section
variable {α ι : Type} {m n k : ℕ}

variable {L : Language.{0, 0}} {M : Type} [L.Structure M] {l t s : ℕ} {p : Set (L.Formula (Fin m))}
    {φ : L.Formula (Fin m ⊕ Fin k)}

/-- The domain of a partial type in a model. -/
abbrev Obj (p : Set (L.Formula (Fin m))) (M : Type) [L.Structure M] :=
  {x : Fin m → M // Realizes p x}

/-- A fixed formula with all parameters supplied as tuples of the object arity. -/
structure Scheme (L : Language.{0, 0}) (m : ℕ) where
  ix : Type
  [finite : Fintype ix]
  body : L.Formula (Fin m ⊕ (ix × Fin m))

attribute [instance] Scheme.finite

def points (x : α → Fin m → M) (z : ι → α) (i : ι × Fin m) := x (z i.1) i.2

def Scheme.check (ψ : Scheme L m) (x : Obj p M) (z : ψ.ix → Obj p M) : Prop :=
  Test ψ.body x.val (points Subtype.val z)

namespace Coding

noncomputable def vote (f : Fin n → L.Formula α) : L.Formula α :=
  Formula.iSup fun s : {s : Fin n → Prop // 1/2 < pr s} =>
    Formula.iInf fun i : {i : Fin n // s.val i} => f i.val

theorem realize_vote (f : Fin n → L.Formula α) (v : α → M) :
    (vote f).Realize v ↔ 1/2 < pr (fun i => (f i).Realize v) := by
  rw [vote, Formula.realize_iSup]
  constructor
  · rintro ⟨s, hs⟩
    exact s.property.trans_le (freq_mono fun i _ hi => Formula.realize_iInf.mp hs ⟨i, hi⟩)
  exact fun h => ⟨⟨_, h⟩, Formula.realize_iInf.mpr fun i => i.property⟩

abbrev Tags (n l : ℕ) := Fin n × Fin l × (Option Bool)
abbrev Vars (m n l : ℕ) := Fin m ⊕ (Tags n l × Fin m)

def lookup (i : Fin n) (j : Fin l) (t : Option Bool) (a : Fin m) : Vars m n l :=
  Sum.inr ((i, j, t), a)

noncomputable def equal (L : Language.{0, 0}) (m : ℕ) (i : Fin n) (j : Fin l) :
    L.Formula (Vars m n l) :=
  Formula.iInf fun a : Fin m =>
    (Term.var (lookup i j (some true) a)).equal (Term.var (lookup i j (some false) a))

theorem realize_equal (x : Fin m → M) (z : Tags n l → Fin m → M)
    (i : Fin n) (j : Fin l) :
    (equal L m i j).Realize (Sum.elim x (Function.uncurry z)) ↔
      z (i, j, some true) = z (i, j, some false) := by
  simp [equal, Formula.realize_iInf, lookup, funext_iff, Function.uncurry]

noncomputable def read (φ : L.Formula (Fin m ⊕ Fin k)) (l : ℕ) (i : Fin n) :
    L.Formula (Vars m n l) :=
  Formula.iExs (Fin k) ((φ.relabel (Sum.map Sum.inl id)) ⊓
    Formula.iInf fun j : Fin l => (φ.relabel (Sum.map (lookup i j none) id)).iff
      ((equal L m i j).relabel Sum.inl))

theorem realize_read (x : Fin m → M) (z : Tags n l → Fin m → M) (i : Fin n) :
    (read φ l i).Realize (Sum.elim x (Function.uncurry z)) ↔
      ∃ y : Fin k → M, Holds φ x y ∧ ∀ j : Fin l, Holds φ (z (i, j, none)) y ↔
        z (i, j, some true) = z (i, j, some false) := by
  rw [read, Formula.realize_iExs]
  refine exists_congr fun y => ?_
  rw [Formula.realize_inf, Formula.realize_relabel, Sum.elim_comp_map,
    Sum.elim_comp_inl, Function.comp_id, Formula.realize_iInf]
  refine and_congr Iff.rfl (forall_congr' fun j => ?_)
  rw [Formula.realize_iff, Formula.realize_relabel, Sum.elim_comp_map,
    Function.comp_id, Formula.realize_relabel, Sum.elim_comp_inl, realize_equal]
  rfl

noncomputable def scheme (φ : L.Formula (Fin m ⊕ Fin k)) (l n : ℕ) : Scheme L m :=
  ⟨Tags n l, vote (fun i : Fin n => read φ l i)⟩

end Coding

end

/-! ## Uniform recoding over a partial type of finite rank -/

section
variable {α : Type} {m n d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {l s : ℕ}
    {p : Set (L.Formula (Fin m))} {φ : L.Formula (Fin m ⊕ Fin k)}

namespace Coding

theorem represent [Fintype α] (x : α → Obj p M) {a a' : α} (ha : x a ≠ x a')
    (b : Fin k → M) (y : Fin n → Fin k → M)
    (hy : ∀ i, Isolated (fun j c => Holds φ (x j).val c) l (y i))
    (hv : ∀ j, 1/2 < pr (fun i => Holds φ (x j).val (y i)) ↔ Holds φ (x j).val b) :
    ∃ z : (scheme φ l n).ix → α, ∀ j,
      (scheme φ l n).check (x j) (x ∘ z) ↔ Holds φ (x j).val b := by
  let : Nonempty α := ⟨a⟩
  choose u hu using fun i => (hy i).list
  let z (v : Tags n l) := match v.2.2 with
    | none => u v.1 v.2.1
    | some true => a
    | some false => if Holds φ (x (u v.1 v.2.1)).val (y v.1) then a else a'
  let w : Tags n l → Fin m → M := fun v => (x (z v)).val
  have ht (i : Fin n) (j : Fin l) :
      w (i, j, some true) = w (i, j, some false) ↔ Holds φ (x (u i j)).val (y i) := by
    have he : (x a).val ≠ (x a').val := fun h => ha (Subtype.ext h)
    by_cases h : Holds φ (x (u i j)).val (y i) <;> simp [w, z, he, h]
  refine ⟨z, fun j => ?_⟩
  change (vote (fun i : Fin n => read φ l i)).Realize
    (Sum.elim (x j).val (Function.uncurry w)) ↔ _
  rw [realize_vote, ← hv]
  apply iff_of_eq
  congr 2
  funext i
  apply propext
  rw [realize_read]
  simp_rw [ht]
  exact ⟨fun ⟨c, hc, he⟩ => (hu i c he j).mp hc, fun hc => ⟨y i, hc, fun _ => Iff.rfl⟩⟩

end Coding

theorem cutoffs (hr : ¬Depth T p r) (φ : L.Formula (Fin m ⊕ Fin k)) :
    ∃ d s, ∀ N : T.ModelType.{0, 0, 0},
      Cutoff (fun x : Obj p N => Holds φ x.val) d ∧
      Cutoff (fun b (x : Obj p N) => Holds φ x.val b) s := by
  obtain ⟨d, hd⟩ := no_dualFull hr φ
  obtain ⟨s, hs⟩ := no_full hr φ
  refine ⟨d, s, fun N => ⟨fun x h => hd N (fun i => (x i).val)
    ⟨fun i => (x i).property, h⟩, fun y h => hs N y fun z => ?_⟩⟩
  obtain ⟨x, hx⟩ := h z
  exact ⟨_, x.property, hx⟩

/-- A uniform finite power of the given partial type supplies all parameters. -/
theorem coding (hr : ¬Depth T p r) (φ : L.Formula (Fin m ⊕ Fin k)) :
    ∃ ψ : Scheme L m, ∀ (N : T.ModelType.{0, 0, 0}) {α : Type} [Fintype α]
      (x : α → Obj p N), (∃ i j, x i ≠ x j) →
        ∀ b : Fin k → N, ∃ z : ψ.ix → α, ∀ j, ψ.check (x j) (x ∘ z) ↔ Holds φ (x j).val b := by
  obtain ⟨d, s, h⟩ := cutoffs hr φ
  obtain ⟨l, n, hh⟩ := majority d s
  refine ⟨Coding.scheme φ l n, ?_⟩
  intro N α inst x hx b
  obtain ⟨i, j, hij⟩ := hx
  let : Nonempty α := ⟨i⟩
  obtain ⟨y, hy, hv⟩ := hh ((h N).1.pull x id) ((h N).2.pull id x) b
  exact Coding.represent x hij b y hy hv

end

/-! ## Rows, active labels, and independent products -/

section
variable {ι : Type} {m k : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {l t s : ℕ}
    {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g B K : ℕ}

abbrev Choice (s l : ℕ) := Fin s → Fin l

abbrev Params (θ : Fin s → Scheme L m) (l : ℕ) (X : Type) :=
  (j : Fin s) → Fin l → (θ j).ix → X

def zone (R : Params θ l (Obj p M)) (q : Choice s l) (x : Obj p M) : Prop :=
  ∀ i j, (θ i).check x (R i j) ↔ q i = j

/-- The inactive product is recorded only as a function. The reference
model and the vertices may vary. Multiple vertices may carry the same
active tuple. This absorbs arbitrary multiplicities of completions. -/
structure Rack (T : L.Theory) (p : Set (L.Formula (Fin m))) (ψ : Scheme L m)
    (θ : Fin s → Scheme L m) (ι : Type) (l : ℕ) where
  N : T.ModelType.{0, 0, 0}
  V : Type
  [vf : Fintype V]
  [vn : Nonempty V]
  A : V → ι → ψ.ix → Obj p N
  R : Params θ l (Obj p N)
  Z : Choice s l → V → Obj p N → ℝ

attribute [instance] Rack.vf Rack.vn

namespace Rack
variable (D : Rack T p ψ θ ι l)

abbrev X := Obj p D.N

def proj (q : Choice s l) (i : ι) (z : D.V) :=
  (omitAt i (D.A z), D.Z q z)

def Gain (g : ℕ) : Prop := ∀ q i, g * countValues (D.proj q i) ≤ Fintype.card D.V

def Size (g K : ℕ) : Prop := Fintype.card D.V ≤ g^K

variable [Fintype ι]

noncomputable def col (q : Choice s l) (z : D.V) (x : D.X) :=
  D.Z q z x * ∏ i, bit (ψ.check x (D.A z i))

def Good : Prop :=
  ∀ q, LinearIndependent ℝ (fun z (x : {x // zone D.R q x}) => D.col q z x.val)

variable {D}

theorem Good.square (h : D.Good) (q : Choice s l) :
    ∃ w : D.V → D.X, Function.Injective w ∧ (∀ z, zone D.R q (w z)) ∧
      LinearIndependent ℝ fun z => D.col q z ∘ w := by
  obtain ⟨w, hi, he⟩ := Minor.square (h q)
  exact ⟨Subtype.val ∘ w, Subtype.val_injective.comp hi, fun z => (w z).property, he⟩

theorem Good.realized (h : D.Good) (q : Choice s l) : ∃ x, zone D.R q x := by
  obtain ⟨w, _, hw, _⟩ := h.square q
  exact ⟨_, hw (Classical.arbitrary D.V)⟩

end Rack

/-- An arbitrarily large scale, with a fixed polynomial size bound.
The choice of the degree may depend on the requested gain exponent. -/
def Rich (T : L.Theory) (p : Set (L.Formula (Fin m))) (ψ : Scheme L m)
    (θ : Fin s → Scheme L m) (ι : Type) [Fintype ι] : Prop :=
  ∀ t : ℕ, ∃ K : ℕ, ∀ l B : ℕ, ∃ g : ℕ, B ≤ g ∧
    ∃ D : Rack T p ψ θ ι l, D.Good ∧ D.Gain (g^t) ∧ D.Size g K

def Available (T : L.Theory) (p : Set (L.Formula (Fin m))) (ψ : Scheme L m)
    (k s : ℕ) : Prop :=
  ∃ (θ : Fin s → Scheme L m) (ι : Type) (_ : Fintype ι),
    s + Fintype.card ι = k ∧ Rich T p ψ θ ι

end

/-! ## Ordering the supports and controlling all active projections -/

section
variable {α : Type} {m n d k : ℕ}

variable {L : Language.{0, 0}} {M : Type} [L.Structure M] {e : ℕ} {φ : L.Formula (Fin m ⊕ Fin k)}

open scoped FinsetFamily

variable {H : Finset (Finset (Fin n))}
  (hs : (H : Set (Finset (Fin n))).Sized d)

namespace Ordered

include hs
noncomputable def lab (hs : (H : Set (Finset (Fin n))).Sized d) (h : ↥H) : Fin d ↪o Fin n :=
  h.val.orderEmbOfFin (hs h.property)

theorem ran (h : ↥H) : Set.range (lab hs h) = h.val :=
  range_orderEmbOfFin _ _

theorem size : H.card ≤ n^d := by
  have hi : Function.Injective (fun h : ↥H => (lab hs h : Fin d → Fin n)) := by
    intro x y he
    exact Subtype.ext (coe_injective ((ran hs x).symm.trans
      ((congrArg Set.range he).trans (ran hs y))))
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective _ hi

theorem erase_range (h : ↥H) (i : Fin d) :
    Set.range (omitAt i (lab hs h)) = (h.val.erase (lab hs h i) : Set (Fin n)) := by
  ext a
  change (∃ j : Rest i, lab hs h j.val = a) ↔ a ∈ h.val.erase (lab hs h i)
  rw [mem_erase]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨(lab hs h).injective.ne j.property, h.val.orderEmbOfFin_mem _ _⟩
  rintro ⟨hne, ha⟩
  obtain ⟨j, rfl⟩ := (show a ∈ Set.range (lab hs h) by rw [ran]; exact ha)
  exact ⟨⟨j, fun he => hne (congrArg _ he)⟩, rfl⟩

theorem deletions (i : Fin d) {f : ↥H → α}
    (hf : ∀ x y, omitAt i (lab hs x) = omitAt i (lab hs y) → f x = f y) :
    countValues f ≤ (∂ H).card := by
  let e (h : ↥H) : ↥(∂ H) :=
    ⟨h.val.erase (lab hs h i), erase_mem_shadow h.property (h.val.orderEmbOfFin_mem _ _)⟩
  rw [← Fintype.card_coe]
  apply le_trans _ (countValues_le (id : ↥(∂ H) → _))
  refine countValues_mono (fun x => e x) (fun x y he => hf x y ?_)
  have hm (z : ↥H) : StrictMono (omitAt i (lab hs z)) :=
    (lab hs z).strictMono.comp (Subtype.strictMono_coe _)
  apply (hm x).eq_of_range_eq (hm y)
  rw [erase_range, erase_range]
  exact congrArg ((↑) : Finset (Fin n) → Set (Fin n)) (congrArg Subtype.val he)

theorem col (b : Fin n → Fin k → M) (x : Fin m → M) (h : ↥H) :
    column ℝ φ b h.val x = ∏ i, bit (Holds φ x (b (lab hs h i))) := by
  by_cases he : ∀ i ∈ h.val, Holds φ x (b i)
  · rw [column, ite_eq_left he]
    symm
    exact prod_eq_one fun i _ => bit_one (he _ (h.val.orderEmbOfFin_mem _ _))
  rw [column, ite_eq_right he]
  push Not at he
  obtain ⟨a, ha, hh⟩ := he
  obtain ⟨i, rfl⟩ := (show a ∈ Set.range (lab hs h) by rw [ran]; exact ha)
  exact (prod_eq_zero (mem_univ i) (bit_zero hh)).symm

end Ordered

end

end
end VC
