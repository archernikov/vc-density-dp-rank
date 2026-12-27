module

public import Mathlib.Data.Nat.Find
public import Mathlib.ModelTheory.Encoding
public import VCdensity.Model.LocalRank

/-! # Countable saturation and passage to the sequence ultraproduct -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## A countable diagonal principle on a sequence of nonempty sets -/

section
variable {ι : Type} {n k : ℕ}

variable {F : Ultrafilter ℕ} {X : ℕ → Type} [∀ n, Nonempty (X n)]

theorem diagonal [Countable ι] (hf : F.toFilter ≤ atTop)
    (B : ∀ n, X n → Prop) (R : ι → ∀ n, X n → Prop)
    (h : ∀ s : Finset ι, ∀ᶠ n in F.toFilter, ∃ x : X n, B n x ∧ ∀ i ∈ s, R i n x) :
    ∃ x : ∀ n, X n, (∀ᶠ n in F.toFilter, B n (x n)) ∧
      ∀ i, ∀ᶠ n in F.toFilter, R i n (x n) := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let s (k : ℕ) := (range k).preimage e he.injOn
  let P (n k : ℕ) := ∃ x : X n, B n x ∧ ∀ i ∈ s k, R i n x
  let k n := Nat.findGreatest (P n) n
  let x (n) := Classical.epsilon fun y : X n => B n y ∧ ∀ i ∈ s (k n), R i n y
  have hh : ∀ᶠ n in F.toFilter, B n (x n) ∧ ∀ i ∈ s (k n), R i n (x n) := by
    filter_upwards [h (s 0)] with n hn
    exact Classical.epsilon_spec (show P n (k n) from Nat.findGreatest_spec (Nat.zero_le n) hn)
  refine ⟨x, hh.mono (fun _ h => h.1), fun i => ?_⟩
  filter_upwards [hh, h (s (e i+1)), (eventually_ge_atTop (e i+1)).filter_mono hf] with n hn h₁ h₂
  apply hn.2
  simp only [s, mem_preimage, mem_range]
  exact Nat.le_findGreatest h₂ (show P n (e i+1) from h₁)

theorem every_finite {I : Type} {f : Filter I} (s : Finset ι) {R : ι → I → Prop}
    (h : ∀ i ∈ s, ∀ᶠ n in f, R i n) : ∀ᶠ n in f, ∀ i ∈ s, R i n := by
  simpa using (eventually_all.mpr (fun i : ↥s => h i.val i.property) :
    ∀ᶠ n in f, ∀ i : ↥s, R i.val n)

end

/-! ## Presenting tuples in ultraproducts of varying models -/

section
variable {α β : Type} {n : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

namespace Limit

theorem present (x : α → model F N) : ∃ y : ∀ n, α → N n, tuple F N y = x := by
  choose f hf using fun j => Quotient.exists_rep
    (s := F.toFilter.productSetoid (fun n => (N n).Carrier)) (x j)
  exact ⟨fun n j => f j n, funext hf⟩

noncomputable def lift (x : α → model F N) := (present x).choose

@[simp] theorem tuple_lift (x : α → model F N) : tuple F N (lift x) = x := (present x).choose_spec

theorem tuple_elim (x : ∀ n, α → N n) (y : ∀ n, β → N n) :
    tuple F N (fun n => Sum.elim (x n) (y n)) =
      Sum.elim (tuple F N x) (tuple F N y) := by
  funext a
  cases a <;> rfl

theorem test (φ : L.Formula (α ⊕ β)) (x : ∀ n, α → N n) (y : ∀ n, β → N n) :
    Test φ (tuple F N x) (tuple F N y) ↔ ∀ᶠ n in F.toFilter, Test φ (x n) (y n) := by
  unfold Test
  rw [← tuple_elim, realize]

theorem tuple_congr {x y : ∀ n, α → N n}
    (h : ∀ᶠ n in F.toFilter, x n = y n) : tuple F N x = tuple F N y := by
  funext a
  exact Quotient.sound (show F.toFilter.Eventually (fun n => x n a = y n a) from
    h.mono fun _ he => congrFun he a)

theorem tuple_eq [Finite α] (x y : ∀ n, α → N n) :
    tuple F N x = tuple F N y ↔ ∀ᶠ n in F.toFilter, x n = y n := by
  refine ⟨fun h => ?_, tuple_congr⟩
  have hh (a : α) : ∀ᶠ n in F.toFilter, x n a = y n a :=
    Quotient.exact (s := F.toFilter.productSetoid (fun n => (N n).Carrier))
      (congrFun h a)
  exact (eventually_all.mpr hh).mono fun _ h' => funext h'

theorem agree {p : Prop} {P : ℕ → Prop} (h : p ↔ ∀ᶠ n in F.toFilter, P n) :
    ∀ᶠ n in F.toFilter, p ↔ P n := by
  by_cases hp : p
  · exact (h.mp hp).mono fun n hn => iff_of_true hp hn
  exact (Ultrafilter.eventually_not.mpr (mt h.mpr hp)).mono fun n hn => iff_of_false hp hn

theorem truth (φ : L.Formula α) (x : ∀ n, α → N n) :
    ∀ᶠ n in F.toFilter, φ.Realize (tuple F N x) ↔ φ.Realize (x n) :=
  agree (realize F N φ x)

end Limit

end

/-! ## Countable saturation in the sequence ultraproduct -/

section
variable {α β ι : Type} {n r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

namespace Limit

theorem internal_sat [Countable ι] (hf : F.toFilter ≤ atTop)
    (R : ι → (β → model F N) → Prop) (r : ι → ∀ n, (β → N n) → Prop)
    (h : ∀ i x, R i (tuple F N x) ↔ ∀ᶠ n in F.toFilter, r i n (x n))
    (he : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, R i x) :
    ∃ x, ∀ i, R i x := by
  have ht (s : Finset ι) : ∀ᶠ n in F.toFilter, ∃ x : β → N n,
      True ∧ ∀ i ∈ s, r i n x := by
    obtain ⟨x, hx⟩ := he s
    obtain ⟨y, rfl⟩ := present x
    have h₀ : ∀ᶠ n in F.toFilter, ∀ i ∈ s, r i n (y n) :=
      every_finite s (fun i hi => (h _ _).mp (hx _ hi))
    exact h₀.mono (fun n hn => ⟨_, trivial, hn⟩)
  obtain ⟨x, _, hx⟩ := diagonal hf (fun _ _ => True) r ht
  exact ⟨_, fun i => (h _ _).mpr (hx i)⟩

theorem sat [Countable ι] (hf : F.toFilter ≤ atTop)
    (φ : ι → L.Formula (α ⊕ β)) (y : α → model F N)
    (he : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, Test (φ i) y x) :
    ∃ x, ∀ i, Test (φ i) y x := by
  apply internal_sat hf _ (fun i n x => Test (φ i) (lift y n) x) _ he
  intro i x
  simpa only [tuple_lift] using test (F := F) (φ i) (lift y) x

theorem copy [Countable L.Symbols] [Countable α] [Finite β] (hf : F.toFilter ≤ atTop)
    {p q : α → model F N} (h : Same L p q) (x : β → model F N) :
    ∃ y, Same L (Sum.elim x p) (Sum.elim y q) := by
  let I := {φ : L.Formula (α ⊕ β) // Test φ p x}
  have ht (s : Finset I) : ∃ y, ∀ i ∈ s, Test i.val q y := by
    let ψ := Formula.iInf fun i : ↥s => i.val.val
    have he : Test ψ p x := Formula.realize_iInf.mpr (fun i => i.val.property)
    obtain ⟨y, hy⟩ := h.transfer_exists (φ := ψ) (b := x) he
    exact ⟨y, fun i hi => Formula.realize_iInf.mp hy ⟨i, hi⟩⟩
  obtain ⟨y, hy⟩ := sat hf (fun i : I => i.val) q ht
  exact ⟨y, Same.swap (Same.of_pos (fun φ hφ => hy ⟨φ, hφ⟩))⟩

end Limit

end

/-! ## Realizing exterior types in the ultraproduct -/

section
variable {α β : Type}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

theorem Same.obtain_test {A B : Type} [L.Structure A] [L.Structure B] [Nonempty B]
    {u : α → A} {v : α → B} (h : Same L u v) {φ : L.Formula (α ⊕ β)}
    {y : β → A} (hy : Test φ u y) : ∃ z : β → B, Test φ v z := by
  let s := φ.freeVarFinset
  let b := s.preimage (@Sum.inr α β) Sum.inr_injective.injOn
  let ren : ↥s → α ⊕ ↥b := fun i => by
    rcases i with ⟨x|y, h⟩
    · exact Sum.inl x
    · exact Sum.inr ⟨y, mem_preimage.mpr h⟩
  let ψ := φ.restrictFreeVar ren
  have he (U : Type) [L.Structure U] (a : α → U) (c : β → U) :
      Test ψ a (c ∘ Subtype.val) ↔ Test φ a c := by
    apply BoundedFormula.realize_restrictFreeVar (φ := φ) (f := ren)
      (v := Sum.elim a (c ∘ (Subtype.val : ↥b → β))) (Sum.elim a c)
    rintro ⟨x|x, h⟩ <;> rfl
  obtain ⟨c, hc⟩ := h.transfer_exists (φ := ψ) (b := y ∘ Subtype.val) ((he _ _ _).mpr hy)
  let z := Function.extend (Subtype.val : ↥b → β) c (fun _ => Classical.arbitrary B)
  have hz : z ∘ Subtype.val = c := funext fun i => (show z i.val = c i from
    Function.Injective.extend_apply (f := (Subtype.val : ↥b → β)) Subtype.val_injective c
      (fun _ => Classical.arbitrary B) i)
  exact ⟨z, (he _ _ _).mp (by rw [hz]; exact hc)⟩

namespace Limit

theorem reflect [Countable L.Symbols] [Countable α] [Countable β]
    (hf : F.toFilter ≤ atTop) (e : model F N ↪ₑ[L] Ω)
    (a : α → model F N) (x : β → Ω) :
    ∃ y : β → model F N, Same L (Sum.elim (e ∘ a) x) (Sum.elim (e ∘ a) (e ∘ y)) := by
  let I := {φ : L.Formula (α ⊕ β) // Test φ (e ∘ a) x}
  have ht (s : Finset I) : ∃ y : β → model F N, ∀ i ∈ s, Test i.val a y := by
    let ψ := Formula.iInf fun i : ↥s => i.val.val
    have he : Test ψ (e ∘ a) x := Formula.realize_iInf.mpr (fun i => i.val.property)
    obtain ⟨y, hy⟩ := (Same.map e a).symm.obtain_test he
    exact ⟨y, fun i hi => Formula.realize_iInf.mp hy ⟨i, hi⟩⟩
  obtain ⟨y, hy⟩ := sat hf (fun i : I => i.val) a ht
  exact ⟨y, (Same.of_pos (fun φ hφ => hy ⟨φ, hφ⟩)).trans (Same.map_elim e a y)⟩
end Limit

end

/-! ## The sequence ultraproduct as the base of a homogeneous extension -/

section

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

open Cardinal Limit

structure Port (F : Ultrafilter ℕ) {T : L.Theory} (N : ℕ → T.ModelType.{0, 0, 0})
    (Ω : Type) [L.Structure Ω] where
  hf : F.toFilter ≤ atTop
  M : Home L Ω
  e : model F N ↪ₑ[L] Ω
  dom : M.dom = Set.range e

theorem port [Countable L.Symbols] (hf : F.toFilter ≤ atTop) (N : ℕ → T.ModelType.{0, 0, 0}) :
    ∃ (Ω : Type) (_ : L.Structure Ω) (_ : Nonempty Ω) (_ : Ω ⊨ T), Nonempty (Port F N Ω) := by
  let K := (model F N).Carrier ⊕ ℕ
  obtain ⟨Ω, st, hn, ⟨e⟩, hΩ⟩ := large_extension L (model F N) K
  have hc : #(↥(Set.range e) ⊕ ℕ) = #K :=
    Cardinal.mk_congr (Equiv.sumCongr (Equiv.ofInjective e e.injective).symm (Equiv.refl _))
  have hl : Large L (↥(Set.range e) ⊕ ℕ) Ω :=
    ⟨fun a b => hΩ.sat (a.trans_eq hc) (b.trans_eq hc), fun a => hΩ.hom (a.trans_eq hc)⟩
  refine ⟨Ω, st, hn, (Same.map e id).model T, ⟨hf, ⟨Set.range e, hl, ?_⟩, e, rfl⟩⟩
  intro A ha x
  choose a he using fun i : ↥A => ha i.property
  have he' : e ∘ a = Subtype.val := funext he
  obtain ⟨y, hy⟩ := Limit.reflect hf e a (Subtype.val : ↥x → Ω)
  rw [he'] at hy
  have small (a : Pack Ω) : #↥a ≤ #K := mk_le_aleph0.trans (aleph0_le_mk _)
  obtain ⟨f, hf, heq⟩ := hΩ.move (small A) (small x) hy
  refine ⟨f, hf, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  exact ⟨y ⟨z, hz⟩, (congrFun heq ⟨z, hz⟩).symm⟩

end

/-! ## Reading finite families of formulas through the base embedding -/

section
variable {α β : Type} {m n : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {P : Port F N Ω}

namespace Port
variable (P)

noncomputable def read (x : ∀ n, α → N n) := P.e ∘ Limit.tuple F N x

theorem mem (x : ∀ n, α → N n) (a : α) : P.read x a ∈ P.M.dom := by
  rw [P.dom]
  exact ⟨_, rfl⟩

theorem inside [Countable α] (x : ∀ n, α → N n) : P.M.In (Pack.of (P.read x)) := by
  rintro _ ⟨a, rfl⟩
  exact P.mem x a

noncomputable def put (y : α → Ω) := Limit.lift (Function.invFun P.e ∘ y)

theorem read_put {y : α → Ω} (h : ∀ a, y a ∈ P.M.dom) : P.read (P.put y) = y := by
  unfold read put
  rw [Limit.tuple_lift]
  funext a
  exact Function.invFun_eq (P.dom ▸ h a : y a ∈ Set.range P.e)

theorem read_comp (x : ∀ n, α → N n) (f : β → α) :
    P.read (fun n => x n ∘ f) = P.read x ∘ f := rfl

theorem read_elim (x : ∀ n, α → N n) (y : ∀ n, β → N n) :
    P.read (fun n => Sum.elim (x n) (y n)) = Sum.elim (P.read x) (P.read y) := by
  funext i
  cases i <;> rfl

theorem realize (φ : L.Formula α) (x : ∀ n, α → N n) :
    φ.Realize (P.read x) ↔ ∀ᶠ n in F.toFilter, φ.Realize (x n) :=
  (Same.map P.e (Limit.tuple F N x) φ).symm.trans (Limit.realize F N φ x)

theorem test (φ : L.Formula (α ⊕ β)) (x : ∀ n, α → N n) (y : ∀ n, β → N n) :
    Test φ (P.read x) (P.read y) ↔ ∀ᶠ n in F.toFilter, Test φ (x n) (y n) := by
  unfold Test
  rw [← read_elim, realize]

theorem on_type {p : Set (L.Formula (Fin m))} {x : ∀ n, Fin m → N n}
    (h : ∀ n, Realizes p (x n)) : Realizes p (P.read x) :=
  fun φ hφ => (P.realize φ x).mpr (Eventually.of_forall fun n => h n φ hφ)

theorem eq [Finite α] (x y : ∀ n, α → N n) :
    P.read x = P.read y ↔ ∀ᶠ n in F.toFilter, x n = y n :=
  (P.e.injective.comp_left.eq_iff).trans (Limit.tuple_eq _ _)
end Port

end

end
end VC
