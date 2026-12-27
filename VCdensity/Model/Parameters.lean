module

public import VCdensity.Model.Extension

/-! # Countable sets of parameters and the base model -/

namespace VC
@[expose] public section

/-! ## Countable parameter sets and automorphisms

A pack is the set of coordinates of a finite or countable tuple.
Genericity, commutation, and the conditions on probes do not depend
on a choice of enumeration. We retain ordered tuples for formulas,
sequences, and prescriptions.
-/

section

open FirstOrder FirstOrder.Language

variable {L : Language.{0, 0}} {Ω ι α β : Type} [L.Structure Ω]

structure Pack (Ω : Type) where
  carrier : Set Ω
  countable : carrier.Countable

namespace Pack

instance : SetLike (Pack Ω) Ω where
  coe p := p.carrier
  coe_injective := by rintro ⟨s, h⟩ ⟨t, g⟩; exact fun e => by cases e; rfl

instance (a : Pack Ω) : Countable ↥a := a.countable.to_subtype

instance : PartialOrder (Pack Ω) := .ofSetLike _
instance : IsConcreteLE (Pack Ω) Ω := ⟨Iff.rfl⟩
instance : SemilatticeSup (Pack Ω) where
  sup a b := ⟨a.carrier ∪ b.carrier, a.countable.union b.countable⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ ha hb := Set.union_subset ha hb

instance : OrderBot (Pack Ω) where
  bot := ⟨∅, Set.countable_empty⟩
  bot_le _ := Set.empty_subset _

variable {a b : Pack Ω} {x : Ω}

@[simp] theorem coe_sup (a b : Pack Ω) : ((a ⊔ b : Pack Ω) : Set Ω) = (a : Set Ω) ∪ (b : Set Ω) := rfl
@[simp] theorem coe_bot : ((⊥ : Pack Ω) : Set Ω) = ∅ := rfl
@[simp] theorem mem_sup : x ∈ a ⊔ b ↔ x ∈ a ∨ x ∈ b := Iff.rfl
@[simp] theorem notMem_bot : x ∉ (⊥ : Pack Ω) := fun h => h.elim

def of [Countable ι] (p : ι → Ω) : Pack Ω := ⟨Set.range p, Set.countable_range p⟩
def one (x : Ω) : Pack Ω := ⟨{x}, Set.countable_singleton x⟩
def join [Countable ι] (p : ι → Pack Ω) : Pack Ω :=
  ⟨⋃ i, (p i : Set Ω), Set.countable_iUnion fun i => (p i).countable⟩
def sub (a : Pack Ω) (s : Set Ω) : Pack Ω :=
  ⟨a.carrier ∩ s, a.countable.mono Set.inter_subset_left⟩

def Fin (a : Pack Ω) : Prop := a.carrier.Finite

@[simp] theorem coe_of [Countable ι] (p : ι → Ω) : (of p : Set Ω) = Set.range p := rfl
@[simp] theorem mem_of [Countable ι] {p : ι → Ω} : x ∈ of p ↔ ∃ i, p i = x := Iff.rfl
@[simp] theorem mem_one {y : Ω} : x ∈ one y ↔ x = y := Iff.rfl
@[simp] theorem mem_join [Countable ι] {p : ι → Pack Ω} :
    x ∈ join p ↔ ∃ i, x ∈ p i := Set.mem_iUnion
@[simp] theorem mem_sub {s : Set Ω} : x ∈ a.sub s ↔ x ∈ a ∧ x ∈ s := Iff.rfl

theorem of_le [Countable ι] {p : ι → Ω} : of p ≤ a ↔ ∀ i, p i ∈ a :=
  Set.range_subset_iff

theorem le_join [Countable ι] (p : ι → Pack Ω) (i : ι) : p i ≤ join p :=
  Set.subset_iUnion (fun i => (p i : Set Ω)) i

theorem join_le [Countable ι] {p : ι → Pack Ω} : join p ≤ a ↔ ∀ i, p i ≤ a :=
  Set.iUnion_subset_iff

theorem sub_le (a : Pack Ω) (s : Set Ω) : a.sub s ≤ a := Set.inter_subset_left

theorem Fin.mono (hb : b.Fin) (ha : a ≤ b) : a.Fin := Set.Finite.subset hb ha
theorem Fin.sup (ha : a.Fin) (hb : b.Fin) : (a ⊔ b).Fin := Set.Finite.union ha hb
theorem fin_bot : (⊥ : Pack Ω).Fin := Set.finite_empty
theorem fin_of [Finite ι] (p : ι → Ω) : (of p).Fin := Set.finite_range p
theorem fin_join [Finite ι] {p : ι → Pack Ω} (hp : ∀ i, (p i).Fin) :
    (join p).Fin := Set.finite_iUnion hp

theorem of_elim [Countable α] [Countable β] (p : α → Ω) (q : β → Ω) :
    of (Sum.elim p q) = of p ⊔ of q := by
  apply SetLike.ext
  simp only [mem_of, mem_sup, Sum.exists, Sum.elim_inl, Sum.elim_inr, implies_true]

theorem of_val (a : Pack Ω) : of (Subtype.val : ↥a → Ω) = a := by
  apply SetLike.coe_injective
  exact Subtype.range_coe

instance : SMul (Ω ≃[L] Ω) (Pack Ω) where
  smul f a := ⟨f '' a.carrier, a.countable.image f⟩

variable {f g : Ω ≃[L] Ω}

@[simp] theorem coe_act (f : Ω ≃[L] Ω) (a : Pack Ω) :
    ((f • a : Pack Ω) : Set Ω) = f '' (a : Set Ω) := rfl

theorem mem_act : x ∈ f • a ↔ ∃ y ∈ a, f y = x := Iff.rfl

@[simp] theorem act_mem : f x ∈ f • a ↔ x ∈ a := by
  simp [mem_act, f.injective.eq_iff]

theorem act_le (h : a ≤ b) (f : Ω ≃[L] Ω) : f • a ≤ f • b := Set.image_mono h

@[simp] theorem act_sup (f : Ω ≃[L] Ω) (a b : Pack Ω) :
    f • (a ⊔ b) = f • a ⊔ f • b := SetLike.coe_injective (Set.image_union _ _ _)

@[simp] theorem act_bot (f : Ω ≃[L] Ω) : f • (⊥ : Pack Ω) = ⊥ :=
  SetLike.coe_injective (Set.image_empty _)

@[simp] theorem act_of [Countable ι] (f : Ω ≃[L] Ω) (p : ι → Ω) :
    f • of p = of (f ∘ p) := SetLike.coe_injective (Set.range_comp f p).symm

theorem act_join [Countable ι] (f : Ω ≃[L] Ω) (p : ι → Pack Ω) :
    f • join p = join (fun i => f • p i) := SetLike.coe_injective Set.image_iUnion

@[simp] theorem act_symm (f : Ω ≃[L] Ω) (a : Pack Ω) : f.symm • (f • a) = a := by
  apply SetLike.ext
  intro x
  simp [mem_act]

@[simp] theorem symm_act (f : Ω ≃[L] Ω) (a : Pack Ω) : f • (f.symm • a) = a := by
  apply SetLike.ext
  intro x
  simp [mem_act]

@[simp] theorem act_refl (a : Pack Ω) : (Language.Equiv.refl L Ω) • a = a :=
  SetLike.coe_injective (Set.image_id _)

@[simp] theorem act_trans (f g : Ω ≃[L] Ω) (a : Pack Ω) :
    (g.comp f) • a = g • (f • a) := SetLike.coe_injective (Set.image_image g f (a : Set Ω)).symm

theorem Fin.act (ha : a.Fin) (f : Ω ≃[L] Ω) : (f • a).Fin := Set.Finite.image f ha

end Pack

/-- Pointwise stabilizer membership. -/
def Fix (f : Ω ≃[L] Ω) (S : Set Ω) : Prop := ∀ x ∈ S, f x = x

namespace Fix
variable {f g : Ω ≃[L] Ω} {S T : Set Ω} {a b : Pack Ω}

theorem refl (L : Language.{0, 0}) [L.Structure Ω] (S : Set Ω) :
    Fix (Language.Equiv.refl L Ω) S := fun _ _ => rfl

theorem mono (h : Fix f S) (hp : T ⊆ S) : Fix f T := fun x hx => h x (hp hx)
theorem le (h : Fix f b) (hp : a ≤ b) : Fix f a := h.mono hp
theorem union (h : Fix f S) (g : Fix f T) : Fix f (S ∪ T) :=
  fun x hx => hx.elim (h x) (g x)
theorem sup (h : Fix f a) (g : Fix f b) : Fix f (a ⊔ b : Pack Ω) := h.union g
theorem left (h : Fix f (S ∪ T)) : Fix f S := h.mono Set.subset_union_left
theorem right (h : Fix f (S ∪ T)) : Fix f T := h.mono Set.subset_union_right
theorem symm (h : Fix f S) : Fix f.symm S := by
  intro x hx
  exact (congrArg f.symm (h x hx)).symm.trans (f.symm_apply_apply x)

theorem trans (h : Fix f S) (h' : Fix g S) : Fix (g.comp f) S := by
  intro x hx
  exact (congrArg g (h x hx)).trans (h' x hx)

theorem act (h : Fix f a) : f • a = a := by
  apply SetLike.ext
  intro x
  exact ⟨fun ⟨y, hy, e⟩ => (h y hy ▸ e : y = x) ▸ hy, fun hx => ⟨x, hx, h x hx⟩⟩

theorem comp {p : α → Ω} (h : Fix f (Set.range p)) : f ∘ p = p :=
  funext fun i => h _ ⟨i, rfl⟩

theorem of_comp {p : α → Ω} (h : f ∘ p = p) : Fix f (Set.range p) := by
  rintro _ ⟨i, rfl⟩
  exact congrFun h i

theorem of_eq {p : α → Ω} (h : f ∘ p = g ∘ p) : Fix (g.symm.comp f) (Set.range p) :=
  of_comp (by funext i; exact (congrArg g.symm (congrFun h i)).trans (g.symm_apply_apply _))

end Fix

end

/-! ## Limits of types, and moving tuples over a base -/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω α β γ ι κ : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {S T : Set Ω}
    {a b d : Pack Ω}

def TypeLimit (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω]
    (w : Ultrafilter ι) (p : ι → α → Ω) (q : α → Ω) : Prop :=
  ∀ φ : L.Formula α, φ.Realize q ↔ ∀ᶠ i in w, φ.Realize (p i)

namespace TypeLimit
variable {w : Ultrafilter ι} {p p' : ι → α → Ω} {q q' : α → Ω}

theorem comp (h : TypeLimit L w p q) (f : β → α) :
    TypeLimit L w (fun i => p i ∘ f) (q ∘ f) := by
  intro φ
  simpa only [Formula.realize_relabel] using h (φ.relabel f)

theorem elim {r : ι → β → Ω} {s : β → Ω}
    (h : TypeLimit L w (fun i => Sum.elim (p i) (r i)) (Sum.elim q s))
    (f : γ → α) {δ : Type} (g : δ → β) :
    TypeLimit L w (fun i => Sum.elim (p i ∘ f) (r i ∘ g))
      (Sum.elim (q ∘ f) (s ∘ g)) := by
  simpa only [Sum.elim_comp_map] using h.comp (Sum.map f g)

theorem const (p : α → Ω) : TypeLimit L w (fun _ => p) p :=
  fun _ => eventually_const.symm

theorem eq (h : TypeLimit L w p q) (h' : TypeLimit L w p' q')
    (e : ∀ᶠ i in w, Same L (p i) (p' i)) : Same L q q' :=
  fun φ => (h φ).trans ((eventually_congr (e.mono fun _ hi => hi φ)).trans (h' φ).symm)

theorem congr (h : TypeLimit L w p q) (e : ∀ᶠ i in w, Same L (p i) (p' i)) :
    TypeLimit L w p' q :=
  fun φ => (h φ).trans (eventually_congr (e.mono fun _ hi => hi φ))

theorem cong (h : TypeLimit L w p q) (e : Same L q q') : TypeLimit L w p q' :=
  fun φ => (e φ).symm.trans (h φ)

theorem of_fin (h : ∀ n (f : Fin n → α),
    TypeLimit L w (fun i => p i ∘ f) (q ∘ f)) : TypeLimit L w p q := by
  classical
  intro φ
  let s := φ.freeVarFinset
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin ↥s
  have he := (h n (Subtype.val ∘ e.symm)).comp e
  simp only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] at he
  have hh := he (φ.restrictFreeVar id)
  have aux (x : α → Ω) :
      Formula.Realize (φ.restrictFreeVar id) (x ∘ (Subtype.val : ↥s → α)) ↔ φ.Realize x :=
    BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id) (v := x ∘ (Subtype.val : ↥s → α)) x (fun _ => rfl)
  exact (aux q).symm.trans (hh.trans
    (eventually_congr (Eventually.of_forall fun i => aux (p i))))

end TypeLimit

def SameAt (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω]
    (S : Set Ω) (x y : α → Ω) : Prop :=
  Same L (Sum.elim (Subtype.val : ↥S → Ω) x) (Sum.elim Subtype.val y)

namespace SameAt
variable {x y z : α → Ω}

@[refl] theorem refl : SameAt L S x x := Same.refl _
@[symm] theorem symm (h : SameAt L S x y) : SameAt L S y x := Same.symm h
@[trans] theorem trans (h : SameAt L S x y) (h' : SameAt L S y z) :
    SameAt L S x z := Same.trans h h'

theorem same (h : SameAt L S x y) : Same L x y := Same.right h

theorem mono (h : SameAt L S x y) (hs : T ⊆ S) : SameAt L T x y :=
  Same.reindex h (Set.inclusion hs) id

theorem comp (h : SameAt L S x y) (p : β → α) : SameAt L S (x ∘ p) (y ∘ p) :=
  Same.reindex h id p

theorem with_params (h : SameAt L S x y) (p : β → Ω) (hp : ∀ i, p i ∈ S) :
    Same L (Sum.elim p x) (Sum.elim p y) :=
  Same.reindex h (fun i => ⟨p i, hp i⟩) id

theorem of_params {p : β → Ω} (h : Same L (Sum.elim p x) (Sum.elim p y))
    (hp : S ⊆ Set.range p) : SameAt L S x y := by
  choose i hi using fun a : ↥S => hp a.property
  have he : p ∘ i = Subtype.val := funext hi
  unfold SameAt
  simpa only [he, Function.comp_id] using h.reindex i id

theorem move (h : Fix f S) (x : α → Ω) : SameAt L S x (f ∘ x) := by
  unfold SameAt
  have he : f ∘ (Subtype.val : ↥S → Ω) = Subtype.val := funext fun i => h _ i.property
  simpa only [comp_elim, he] using Same.equiv f
    (Sum.elim (Subtype.val : ↥S → Ω) x)

theorem of_finite (h : ∀ b : Pack Ω, b.Fin → (b : Set Ω) ⊆ S → SameAt L b x y) :
    SameAt L S x y := by
  apply Same.of_fin
  intro n f
  let d : Set Ω := Set.range (Sum.elim Subtype.val x ∘ f) ∩ S
  have hd : d.Finite := (Set.finite_range _).subset Set.inter_subset_left
  let b : Pack Ω := ⟨d, hd.countable⟩
  apply Same.of_rel (h b hd Set.inter_subset_right)
  intro i
  simp only [Function.comp_apply]
  cases e : f i with
  | inl j =>
    have hj : j.val ∈ b := ⟨⟨i, by simp [e]⟩, j.property⟩
    exact ⟨Sum.inl ⟨j.val, hj⟩, rfl, rfl⟩
  | inr j => exact ⟨Sum.inr j, rfl, rfl⟩

end SameAt

namespace Large

variable [Infinite κ] {p q : α → Ω}

theorem move (h : Large L κ Ω) (hs : #↥S ≤ #κ) (hp : #α ≤ #κ)
    (he : SameAt L S p q) : ∃ f : Ω ≃[L] Ω, Fix f S ∧ f ∘ p = q := by
  have hb : #(↥S ⊕ α) ≤ #κ := by
    simpa only [mk_sum, lift_id] using
      (add_le_of_le (aleph0_le_mk κ) hs hp)
  obtain ⟨f, hf⟩ := h.hom hb _ _ he
  exact ⟨f, fun x hx => congrFun hf (Sum.inl ⟨x, hx⟩), funext fun i => congrFun hf (Sum.inr i)⟩

theorem aut (h : Large L κ Ω) (hs : #↥S ≤ #κ) (ha : #α ≤ #κ)
    (w : Ultrafilter ι) (F : ι → Ω ≃[L] Ω) (p : α → Ω)
    (ht : #↥T ≤ #κ) (he : ∀ᶠ i in w, Fix (F i) T) (hst : T ⊆ S) :
    ∃ f : Ω ≃[L] Ω, Fix f T ∧ TypeLimit L w
      (fun i => Sum.elim (Subtype.val : ↥S → Ω) (F i ∘ p))
      (Sum.elim Subtype.val (f ∘ p)) := by
  obtain ⟨y, hy⟩ := h.sat hs ha (Subtype.val : ↥S → Ω) w (fun i => F i ∘ p)
  have hh : TypeLimit L w (fun i => Sum.elim (Subtype.val : ↥S → Ω) (F i ∘ p))
      (Sum.elim Subtype.val y) := hy
  have e : SameAt L T p y := TypeLimit.eq (TypeLimit.const _)
    (hh.elim (Set.inclusion hst) id) (he.mono fun _ hi => SameAt.move hi p)
  obtain ⟨f, hf, rfl⟩ := h.move ht ha e
  exact ⟨f, hf, hh⟩

end Large

theorem Same.swap {N : Type} [L.Structure N] {x : α → Ω} {y : α → N}
    {p : β → Ω} {q : β → N} (h : Same L (Sum.elim x p) (Sum.elim y q)) :
    Same L (Sum.elim p x) (Sum.elim q y) := by
  apply h.of_rel
  rintro (i|i)
  · exact ⟨Sum.inr i, rfl, rfl⟩
  · exact ⟨Sum.inl i, rfl, rfl⟩

theorem SameAt.iff_swap {x y : α → Ω} {p : β → Ω} :
    SameAt L (Set.range p) x y ↔ Same L (Sum.elim x p) (Sum.elim y p) := by
  exact ⟨fun h => (h.with_params p (fun i => ⟨i, rfl⟩)).swap,
    fun h => .of_params h.swap (Set.Subset.rfl)⟩

end

/-! ## The base model

The only properties required here are saturation and homogeneity of the
ambient structure, and realization in the base of countable types over
countable subsets of the base.
-/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω α β ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {S : Set Ω}
    {a b t u : Pack Ω}

structure Home (L : Language.{0, 0}) (Ω : Type) [L.Structure Ω] where
  dom : Set Ω
  large : Large L (↥dom ⊕ ℕ) Ω
  rich : ∀ A : Pack Ω, (A : Set Ω) ⊆ dom → ∀ x : Pack Ω,
    ∃ f : Ω ≃[L] Ω, Fix f A ∧ ((f • x : Pack Ω) : Set Ω) ⊆ dom

namespace Home

variable {M : Home L Ω} {A : Pack Ω}

abbrev Index (M : Home L Ω) := ↥M.dom ⊕ ℕ

def In (M : Home L Ω) (a : Pack Ω) := (a : Set Ω) ⊆ M.dom

def Over (M : Home L Ω) (t a : Pack Ω) := (a : Set Ω) ⊆ M.dom ∪ (t : Set Ω)

theorem small (M : Home L Ω) (α : Type) [Countable α] : #α ≤ #(M.Index) :=
  mk_le_aleph0.trans (aleph0_le_mk _)

theorem size (M : Home L Ω) : #↥M.dom ≤ #(M.Index) :=
  mk_le_of_injective (f := (Sum.inl : ↥M.dom → M.Index)) Sum.inl_injective

theorem size_over (M : Home L Ω) (t : Pack Ω) : #↥(M.dom ∪ (t : Set Ω)) ≤ #(M.Index) :=
  (mk_union_le _ _).trans (add_le_of_le (aleph0_le_mk _) M.size (M.small ↥t))

theorem move (M : Home L Ω) [Countable α] {p q : α → Ω}
    (he : SameAt L (M.dom ∪ (t : Set Ω)) p q) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f t ∧ f ∘ p = q := by
  obtain ⟨f, hf, h⟩ := M.large.move (M.size_over _) (M.small _) he
  exact ⟨f, hf.left, hf.right, h⟩

theorem move_base (M : Home L Ω) [Countable α] {p q : α → Ω}
    (he : SameAt L M.dom p q) : ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ f ∘ p = q :=
  M.large.move M.size (M.small _) he

theorem move_small (M : Home L Ω) [Countable α] {p q : α → Ω}
    (he : SameAt L (a : Set Ω) p q) : ∃ f : Ω ≃[L] Ω, Fix f a ∧ f ∘ p = q :=
  M.large.move (M.small ↥a) (M.small _) he

theorem limit (M : Home L Ω) [Countable α] (t : Pack Ω) (w : Ultrafilter ι)
    (p : ι → α → Ω) :
    ∃ q : α → Ω, ∀ {β : Type} (b : β → Ω), (∀ i, b i ∈ M.dom ∪ (t : Set Ω)) →
      TypeLimit L w (fun i => Sum.elim b (p i)) (Sum.elim b q) := by
  obtain ⟨q, hq⟩ := M.large.sat (M.size_over t) (M.small α)
    (Subtype.val : ↥(M.dom ∪ (t : Set Ω)) → Ω) w p
  refine ⟨q, fun b hb => ?_⟩
  exact TypeLimit.elim hq (fun i => ⟨b i, hb i⟩) id

theorem In.mono (ha : M.In a) (hb : b ≤ a) : M.In b := Set.Subset.trans hb ha
theorem In.sup (ha : M.In a) (hb : M.In b) : M.In (a ⊔ b) := Set.union_subset ha hb
theorem in_bot (M : Home L Ω) : M.In ⊥ := Set.empty_subset _
theorem in_join [Countable ι] {p : ι → Pack Ω} (h : ∀ i, M.In (p i)) :
    M.In (Pack.join p) := Set.iUnion_subset h

theorem in_sub (M : Home L Ω) (a : Pack Ω) : M.In (a.sub M.dom) := Set.inter_subset_right

theorem In.over (h : M.In a) (t : Pack Ω) : M.Over t a :=
  Set.Subset.trans h Set.subset_union_left

theorem Over.mono (h : M.Over t a) (hu : t ≤ u) (hb : b ≤ a) : M.Over u b :=
  Set.Subset.trans hb (Set.Subset.trans h (Set.union_subset_union_right _ hu))

theorem Over.left (h : M.Over t a) (hu : t ≤ u) : M.Over u a := h.mono hu le_rfl
theorem Over.right (h : M.Over t a) (hb : b ≤ a) : M.Over t b := h.mono le_rfl hb

theorem Over.sup (h : M.Over t a) (h' : M.Over t b) : M.Over t (a ⊔ b) :=
  Set.union_subset h h'

theorem Over.bot (h : M.Over ⊥ a) : M.In a := by
  simpa only [Over, In, Pack.coe_bot, Set.union_empty] using h

theorem over (M : Home L Ω) (a : Pack Ω) : M.Over a a := Set.subset_union_right
theorem Over.le (h : M.Over t a) : a ≤ a.sub M.dom ⊔ t := by
  intro x hx
  exact (h hx).imp (fun hz => ⟨hx, hz⟩) id

theorem Over.act (h : M.Over t a) (hf : Fix f M.dom) : M.Over (f • t) (f • a) := by
  rintro _ ⟨x, hx, rfl⟩
  rcases h hx with hi|hi
  · rw [hf _ hi]; exact Or.inl hi
  exact Or.inr ⟨x, hi, rfl⟩

theorem In.act (h : M.In a) (hf : Fix f M.dom) : f • a = a := (hf.mono h).act

theorem realize (ha : M.In A) (x : Pack Ω) :
    ∃ f : Ω ≃[L] Ω, Fix f A ∧ M.In (f • x) := M.rich A ha x

end Home

namespace Fix

theorem agree (h : Set.EqOn f g (a : Set Ω)) : f • a = g • a :=
  SetLike.coe_injective (Set.EqOn.image_eq h)

theorem agree_of_eq (h : f ∘ (Subtype.val : ↥a → Ω) = g ∘ Subtype.val) :
    Set.EqOn f g (a : Set Ω) := fun x hx => congrFun h ⟨x, hx⟩

theorem of_agree (h : Set.EqOn f g S) (hg : Fix g S) : Fix f S :=
  fun x hx => (h hx).trans (hg x hx)

theorem act_comp (h : Fix g (f • a : Pack Ω)) : Set.EqOn (g.comp f) f (a : Set Ω) :=
  fun x hx => h (f x) ⟨x, hx, rfl⟩

theorem from_act (h : Fix (g.comp f) a) : Set.EqOn g f.symm ((f • a : Pack Ω) : Set Ω) := by
  rintro _ ⟨x, hx, rfl⟩
  exact (h _ hx).trans (f.symm_apply_apply _).symm

theorem conj (h : Fix f a) (g : Ω ≃[L] Ω) :
    Fix (g.comp (f.comp g.symm)) (g • a : Pack Ω) := by
  rintro _ ⟨x, hx, rfl⟩
  simp [h _ hx]

end Fix

end

end
end VC
