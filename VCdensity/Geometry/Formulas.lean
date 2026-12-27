module

public import VCdensity.Finite.Averages
public import VCdensity.Model.Ultraproduct
public import VCdensity.Types.Lifting

/-! # Definable tests for paths -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Powers of a reflexive symmetric relation -/

section
variable {α β : Type} {m n k : ℕ}

variable {D E : α → α → Prop} {x y z : α}

structure Graph (D : α → α → Prop) : Prop where
  stay : ∀ x, D x x
  rev : ∀ ⦃x y⦄, D x y → D y x

def Route (D : α → α → Prop) : ℕ → α → α → Prop
  | 0 => Eq
  | n+1 => fun x y => ∃ z, Route D n x z ∧ D z y

@[simp] theorem route_zero : Route D 0 x y ↔ x = y := Iff.rfl

theorem Route.one (h : D x y) : Route D 1 x y := ⟨x, rfl, h⟩

@[simp] theorem route_one : Route D 1 x y ↔ D x y := by
  simp [Route]

theorem Route.extend (h : Route D n x y) (h' : D y z) : Route D (n+1) x z := ⟨y, h, h'⟩

theorem Route.add (h : Route D n x y) (h' : Route D m y z) : Route D (n+m) x z := by
  induction m generalizing z with
  | zero => rw [route_zero] at h' ; subst z; exact h
  | succ m ih =>
    obtain ⟨u, hu, he⟩ := h'
    exact (ih hu).extend he

theorem Route.rev (H : Graph D) (h : Route D n x y) : Route D n y x := by
  induction n generalizing y with
  | zero => exact (Eq.symm h)
  | succ n ih =>
    obtain ⟨z, hz, hy⟩ := h
    rw [Nat.add_comm]
    exact (Route.one (H.rev hy)).add (ih hz)

theorem Graph.stays (H : Graph D) (n : ℕ) (x : α) : Route D n x x := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih.extend (H.stay x)

theorem Graph.power (H : Graph D) (n : ℕ) : Graph (Route D n) :=
  ⟨H.stays n, fun _ _ => Route.rev H⟩

theorem Route.mono (H : Graph D) (h : Route D n x y) (he : n ≤ m) : Route D m x y := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le he
  exact h.add (H.stays k y)

theorem Route.expand (h : Route (Route D n) m x y) : Route D (n*m) x y := by
  induction m generalizing y with
  | zero => rwa [Nat.mul_zero]
  | succ m ih =>
    obtain ⟨z, hz, he⟩ := h
    rw [Nat.mul_succ]
    exact (ih hz).add he

theorem Route.map {E : β → β → Prop} (f : α → β) (hf : ∀ a b, D a b → E (f a) (f b))
    (h : Route D n x y) : Route E n (f x) (f y) := by
  induction n generalizing y with
  | zero => exact congrArg f h
  | succ n ih =>
    obtain ⟨z, hz, he⟩ := h
    exact (ih hz).extend (hf _ _ he)

theorem Route.lift (h : Route D n x y) (he : ∀ a b, D a b → E a b) : Route E n x y :=
  h.map id he

end

/-! ## Binary relations given by formulas over a tuple of parameters -/

section
variable {α β : Type} {m n : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}}

variable {M : Type} [L.Structure M]

abbrev Relator (L : Language.{0, 0}) (m : ℕ) (α : Type) :=
  L.Formula (Fin m ⊕ (α ⊕ Fin m))

def Edge (φ : Relator L m α) (C : α → M) (x y : Fin m → M) := Test φ x (Sum.elim C y)

namespace Relator
variable {φ : Relator L m α} {C : α → M} {x y : Fin m → M}

def extend (φ : Relator L m α) (f : α → β) : Relator L m β :=
  φ.relabel (Sum.map id (Sum.map f id))

theorem extend_edge (φ : Relator L m α) (f : α → β) (C : β → M) :
    Edge (φ.extend f) C = Edge φ (C ∘ f) := by
  funext x y
  simp only [Edge, Test, extend, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]

noncomputable def identity : Relator L m α :=
  Formula.iInf fun i => (Term.var (Sum.inl i)).equal (Term.var (Sum.inr (Sum.inr i)))

@[simp] theorem identity_edge : Edge (identity (L := L)) C x y ↔ x = y := by
  simp [Edge, identity, Test, Formula.realize_iInf, funext_iff]

noncomputable def join (φ ψ : Relator L m α) : Relator L m α :=
  Formula.iExs (Fin m) ((Formula.relabel (Sum.elim (fun i => Sum.inl (Sum.inl i))
    (Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inl i))) Sum.inr)) φ) ⊓
    (Formula.relabel (Sum.elim Sum.inr (fun i => Sum.inl (Sum.inr i))) ψ))

theorem join_edge (φ ψ : Relator L m α) (C : α → M) (x y : Fin m → M) :
    Edge (φ.join ψ) C x y ↔ ∃ z, Edge φ C x z ∧ Edge ψ C z y := by
  unfold Edge Test join
  rw [Formula.realize_iExs]
  apply exists_congr
  intro z
  rw [Formula.realize_inf, Formula.realize_relabel, Formula.realize_relabel]
  apply and_congr <;> apply iff_of_eq <;> congr 1 <;> funext j
  · rcases j with a | (b|c) <;> rfl
  rcases j with a | b <;> rfl

noncomputable def power (φ : Relator L m α) : ℕ → Relator L m α
  | 0 => identity
  | n+1 => (power φ n).join φ

theorem power_edge (φ : Relator L m α) (C : α → M) (n : ℕ) :
    Edge (φ.power n) C = Route (Edge φ C) n := by
  induction n with
  | zero => funext x y; exact propext identity_edge
  | succ n ih =>
    funext x y
    rw [power]
    exact propext ((join_edge _ _ _ _ _).trans (by rw [ih]; rfl))

theorem swapped (φ : Relator L m α) (C : α → M) (x y : Fin m → M) :
    Edge φ C x y ↔ Test (φ.relabel (Sum.elim (fun j => Sum.inl j)
      (Sum.elim (fun j => Sum.inr (Sum.inr j)) (fun j => Sum.inr (Sum.inl j)))))
      x (Sum.elim y C) := by
  rw [Test, Formula.realize_relabel, Edge, Test]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with a | (b|c) <;> rfl

end Relator

end

/-! ## Approximating the deletion paths by symmetric relations -/

section
variable {α β ι : Type} {k : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {F : Ultrafilter ℕ}

variable {Ω : Type} [L.Structure Ω]

open Home
variable {M : Home L Ω} {S : Set Ω} {u : ι × α ≃ Fin k} {x y : Fin k → Ω} {B G : Tests L S (ι × α)}

theorem Near.complete [Countable β] {x y : β → Ω}
    (h : ∀ B, Near L M.dom B x y) : Step L M.dom x y := by
  suffices ∀ C : Pack Ω, (∀ B, Near L (M.dom ∪ (C : Set Ω)) B x y) →
      Step L (M.dom ∪ (C : Set Ω)) x y by
        let R := fun S : Set Ω => (∀ B, Near L S B x y) → Step L S x y
        have he : R (M.dom ∪ ((⊥ : Pack Ω) : Set Ω)) := this ⊥
        rw [Pack.coe_bot, Set.union_empty] at he
        exact he h
  intro C hn
  let w := Ultrafilter.of (atTop : Filter (Tests L (M.dom ∪ (C : Set Ω)) β))
  apply Near.limit (M := M) (C := C) (w := w) (F := id)
    (X := fun _ => x) (Y := fun _ => y) (TypeLimit.const _) hn
  intro φ
  exact (eventually_ge_atTop ({φ} : Tests L (M.dom ∪ (C : Set Ω)) β) |>.mono
    fun _ hi => hi (mem_singleton_self _)).filter_mono (Ultrafilter.of_le _)

def Arc (u : ι × α ≃ Fin k) (B : Tests L S (ι × α)) (x y : Fin k → Ω) :=
  (∃ i, Share (x ∘ u) (y ∘ u) i) ∧
  (Near L S B (x ∘ u) (y ∘ u) ∨ Near L S B (y ∘ u) (x ∘ u))

theorem Arc.graph [Nonempty ι] (u : ι × α ≃ Fin k) (B : Tests L S (ι × α)) :
    Graph (Arc u B) := by
  refine ⟨fun x => ⟨⟨Classical.arbitrary _, fun _ _ _ => rfl⟩,
    .inl (Near.of_step (Step.refl _ _ _) _)⟩, ?_⟩
  rintro x y ⟨⟨i, hi⟩, he⟩
  exact ⟨⟨i, fun j hj a => (hi _ hj a).symm⟩, he.symm⟩

theorem Arc.mono (h : Arc u B x y) (hg : G ⊆ B) : Arc u G x y :=
  ⟨h.1, h.2.imp (fun h => h.mono hg) (fun h => h.mono hg)⟩

theorem Arc.path [Countable ι] [Countable α]
    (h : ∀ B : Tests L M.dom (ι × α), Arc u B x y) :
    ∃ t, Path L M.dom t (x ∘ u) (y ∘ u) := by
  obtain ⟨i, hi⟩ := (h ∅).1
  refine ⟨_, Path.edge i le_sup_left le_sup_right hi ?_⟩
  by_cases hh : ∀ B, Near L M.dom B (x ∘ u) (y ∘ u)
  · exact .inl (Near.complete hh)
  push Not at hh
  obtain ⟨B, hB⟩ := hh
  exact .inr (Near.complete fun G =>
    ((h (B ∪ G)).2.resolve_left (fun he => hB (he.mono subset_union_left))).mono subset_union_right)

theorem Home.Path.enlarge [Countable ι] [Countable α] {a b : ι × α → Ω}
    {t t' : Pack Ω} (h : Path L S t a b) (ht : t ≤ t') : Path L S t' a b := by
  induction h with
  | refl _ hx => exact .refl _ (hx.trans ht)
  | edge i hx hy hs he => exact .edge i (hx.trans ht) (hy.trans ht) hs he
  | trans _ _ ih jh => exact .trans ih jh

end

/-! ## Definable tests and arbitrary finite truth tables -/

section
variable {α β ι : Type}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}}

variable {Ω : Type} [L.Structure Ω]

noncomputable def table [Finite ι] (f : ι → L.Formula α) (b : (ι → Prop) → Prop) :
    L.Formula α :=
  Formula.iSup fun q : {q // b q} => Formula.iInf fun i => if q.val i then f i else (f i).not

@[simp] theorem realize_table [Finite ι] (f : ι → L.Formula α) (b : (ι → Prop) → Prop)
    (x : α → Ω) : (table f b).Realize x ↔ b (fun i => (f i).Realize x) := by
  simp only [table, Formula.realize_iSup, Formula.realize_iInf]
  constructor
  · rintro ⟨q, hq⟩
    have he : q.val = fun i => (f i).Realize x := by
      funext i
      specialize hq i
      split at hq
      · exact propext (iff_of_true (by assumption) hq)
      exact propext (iff_of_false (by assumption) (Formula.realize_not.mp hq))
    rw [← he]
    exact q.property
  intro h
  refine ⟨⟨_, h⟩, fun i => ?_⟩
  split
  · assumption
  exact Formula.realize_not.mpr (by assumption)

def Described (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω] (S : Set Ω)
    (R : (α → Ω) → Prop) := ∃ φ : L.Formula (α ⊕ ↥S), ∀ x, Test φ x Subtype.val ↔ R x

namespace Described
variable {S : Set Ω} {R Q : (α → Ω) → Prop}

theorem combine [Finite ι] (R : ι → (α → Ω) → Prop) (h : ∀ i, Described L S (R i))
    (b : (ι → Prop) → Prop) : Described L S (fun x => b (fun i => R i x)) := by
  choose f hf using h
  refine ⟨table f b, fun x => ?_⟩
  rw [Test, realize_table]
  exact iff_of_eq (congrArg b (funext fun i => propext (hf i x)))

theorem or (h : Described L S R) (g : Described L S Q) :
    Described L S (fun x => R x ∨ Q x) := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨ψ, g⟩ := g
  exact ⟨φ ⊔ ψ, fun x => Formula.realize_sup.trans (or_congr (h x) (g x))⟩

theorem and (h : Described L S R) (g : Described L S Q) :
    Described L S (fun x => R x ∧ Q x) := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨ψ, g⟩ := g
  exact ⟨φ ⊓ ψ, fun x => Formula.realize_inf.trans (and_congr (h x) (g x))⟩

theorem pull (h : Described L S R) (g : α → β) :
    Described L S (fun x => R (x ∘ g)) := by
  obtain ⟨φ, h⟩ := h
  refine ⟨φ.relabel (Sum.map g id), fun x => ?_⟩
  rw [Test, Formula.realize_relabel, Sum.elim_comp_map, Function.comp_id]
  exact h _
end Described

end

/-! ## Formula definitions for all finite deletion tests -/

section
variable {α β γ ι : Type} {n k r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}}

variable {Ω : Type} [L.Structure Ω]

open Home
variable {S : Set Ω} {u : ι × α ≃ Fin k} {D : (Fin k → Ω) → (Fin k → Ω) → Prop} {x y : Fin k → Ω}
    {B : Tests L S (ι × α)}

theorem Near.describe (B : Tests L S β) (a b : β → γ) :
    Described L S (fun w : γ → Ω => Near L S B (w ∘ a) (w ∘ b)) := by
  let f := fun i : ↥B => i.val.relabel (Sum.map (Sum.elim a b) id)
  let ok (q : ↥B → Prop) := ∃ X : ℕ → β → Ω, Indisc L S X ∧
    ∀ i : ↥B, q i ↔ Test i.val (Sum.elim (X 0) (X 1)) Subtype.val
  refine ⟨table f ok, fun w => ?_⟩
  rw [Test, realize_table]
  unfold ok Near f
  simp only [Formula.realize_relabel, Sum.elim_comp_map, comp_elim, Function.comp_id]
  apply exists_congr
  intro X
  exact and_congr_right fun _ => ⟨fun h φ hφ => h ⟨φ, hφ⟩, fun h i => h _ i.property⟩

theorem share_describe [Finite ι] [Finite α] (L : Language.{0, 0}) [L.Structure Ω] (S : Set Ω)
    (a b : ι × α → γ) :
    Described L S (fun w : γ → Ω => ∃ i, Share (w ∘ a) (w ∘ b) i) := by
  let f (i : ι × α) : L.Formula (γ ⊕ ↥S) :=
    (Term.var (.inl (a i))).equal (Term.var (.inl (b i)))
  refine ⟨table f (fun q => ∃ i, ∀ j, j ≠ i → ∀ c, q (j, c)), fun w => ?_⟩
  simp [Test, f, Share]

def Stated (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω] (S : Set Ω)
    (D : (Fin k → Ω) → (Fin k → Ω) → Prop) :=
  ∃ (n : ℕ) (φ : Relator L k (Fin n)) (b : Fin n → Ω), (∀ i, b i ∈ S) ∧ D = Edge φ b

theorem Described.stated
    (h : Described L S (fun w : Fin k ⊕ Fin k → Ω => D (w ∘ Sum.inl) (w ∘ Sum.inr))) :
    Stated L S D := by
  obtain ⟨φ, hφ⟩ := h
  obtain ⟨l, n, f, g, ψ, hψ⟩ := test_finite φ
  let a : Fin k ⊕ Fin k → Fin k ⊕ (Fin n ⊕ Fin k) := Sum.elim Sum.inl (Sum.inr ∘ Sum.inr)
  let c : Fin n → Ω := Subtype.val ∘ g
  let r := Sum.elim (a ∘ f) (Sum.inr ∘ Sum.inl)
  refine ⟨n, ψ.relabel r, c, fun i => (g i).property, ?_⟩
  funext x y
  have h := hφ (Sum.elim x y)
  simp only [Sum.elim_comp_inl, Sum.elim_comp_inr] at h
  rw [← h, hψ, Edge, Test, Formula.realize_relabel, Holds]
  congr 1
  funext i
  rcases i with i|i
  · simp only [r, Function.comp_apply, Sum.elim_inl]
    cases f i <;> rfl
  rfl

theorem Arc.stated [Finite ι] [Finite α] (u : ι × α ≃ Fin k) (B : Tests L S (ι × α)) :
    Stated L S (Arc u B) :=
  Described.stated ((share_describe L S (Sum.inl ∘ u) (Sum.inr ∘ u)).and
    ((Near.describe B _ _).or (Near.describe B _ _)))

end

/-! ## Closedness of a fixed length of paths -/

section
variable {α β ι : Type} {n d k : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}}

variable {Ω : Type} [L.Structure Ω]

open Home
variable {M : Home L Ω} {S : Set Ω} {u : ι × α ≃ Fin k} {D : (Fin k → Ω) → (Fin k → Ω) → Prop}
    {x y z : Fin k → Ω} {B G : Tests L S (ι × α)}

variable {T' : Set Ω}
namespace Stated

theorem power (h : Stated L S D) (n : ℕ) : Stated L S (Route D n) := by
  obtain ⟨d, φ, b, hb, rfl⟩ := h
  exact ⟨d, φ.power n, b, hb, (φ.power_edge b n).symm⟩

theorem left {w : Ultrafilter β} {X : β → Fin k → Ω}
    (h : Stated L S D) (ht : S ⊆ T') (hy : ∀ i, y i ∈ T')
    (hl : LimOver L T' w X x) : D x y ↔ ∀ᶠ i in w, D (X i) y := by
  obtain ⟨d, φ, b, hb, rfl⟩ := h
  exact hl.test φ (b := Sum.elim b y) (by rintro (i|i); exact ht (hb _); exact hy _)

theorem right {w : Ultrafilter β} {Y : β → Fin k → Ω}
    (h : Stated L S D) (ht : S ⊆ T') (hx : ∀ i, x i ∈ T')
    (hl : LimOver L T' w Y y) : D x y ↔ ∀ᶠ i in w, D x (Y i) := by
  obtain ⟨d, φ, b, hb, rfl⟩ := h
  let ψ := φ.relabel (Sum.elim (Sum.inr ∘ Sum.inl)
    (Sum.elim (Sum.inr ∘ Sum.inr) Sum.inl))
  have he (y : Fin k → Ω) : Test ψ y (Sum.elim x b) ↔ Edge φ b x y := by
    rw [Test, Formula.realize_relabel, Edge, Test]
    apply iff_of_eq
    congr 1
    funext i
    rcases i with i | i | i <;> rfl
  simp only [← he]
  exact hl.test ψ (by rintro (i|i); exact hx _; exact ht (hb _))
end Stated

theorem Arc.closed [Finite ι] [Finite α] (l : ℕ)
    (h : ∀ B : Tests L M.dom (ι × α), Route (Arc u B) l x y) :
    ∃ t, Path L M.dom t (x ∘ u) (y ∘ u) := by
  induction l generalizing y with
  | zero =>
    have e := route_zero.mp (h ∅)
    subst y
    exact ⟨_, .refl _ le_rfl⟩
  | succ l ih =>
    choose z hz hz' using h
    let w := Ultrafilter.of (atTop : Filter (Tests L M.dom (ι × α)))
    obtain ⟨a, ha⟩ := M.lim w z (Pack.of x ⊔ Pack.of y)
    have he (B : Tests L M.dom (ι × α)) : ∀ᶠ G in w, B ⊆ G :=
      (eventually_ge_atTop B).filter_mono (Ultrafilter.of_le _)
    have hx : ∀ i, x i ∈ M.dom ∪ ((Pack.of x ⊔ Pack.of y : Pack Ω) : Set Ω) :=
      fun i => .inr (Set.mem_union_left _ (show x i ∈ Pack.of x from ⟨i, rfl⟩))
    have hy : ∀ i, y i ∈ M.dom ∪ ((Pack.of x ⊔ Pack.of y : Pack Ω) : Set Ω) :=
      fun i => .inr (Set.mem_union_right _ (show y i ∈ Pack.of y from ⟨i, rfl⟩))
    obtain ⟨t, h₁⟩ := ih (y := a) fun B =>
      (((Arc.stated u B).power l).right Set.subset_union_left
        hx ha).mpr
          ((he B).mono fun G hG => (hz G).lift (fun _ _ h => h.mono hG))
    obtain ⟨t', h₂⟩ := Arc.path (M := M) (x := a) (y := y) (u := u) fun B =>
      ((Arc.stated u B).left Set.subset_union_left
        hy ha).mpr
          ((he B).mono fun G hG => (hz' G).mono hG)
    exact ⟨_, .trans (h₁.enlarge le_sup_left) (h₂.enlarge le_sup_right)⟩

end

/-! ## A single formula covering all endpoints and avoiding a prescribed set -/

section
variable {k : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}}

variable {Ω : Type} [L.Structure Ω]

open Home
variable {M : Home L Ω} {S : Set Ω} {x y z : Fin k → Ω}

theorem Home.separate {J : Type} [Nonempty J] [SemilatticeSup J]
    (R : J → (Fin k → Ω) → (Fin k → Ω) → Prop) (hr : ∀ j, Stated L M.dom (R j))
    (hd : ∀ ⦃i j⦄, i ≤ j → ∀ a b, R j a b → R i a b) (x : Fin k → Ω)
    (X : Pack Ω) (Y : Set (Fin k → Ω))
    (h : ∀ z, (∀ j, R j x z) → ¬Approx L (M.dom ∪ (X : Set Ω)) z Y) :
    ∃ j, ∃ χ : L.Formula (Fin k ⊕ ↥(M.dom ∪ (X : Set Ω))),
      (∀ z, R j x z → Test χ z Subtype.val) ∧ ∀ y ∈ Y, ¬Test χ y Subtype.val := by
  let S := M.dom ∪ (X : Set Ω)
  let Bad := {φ : L.Formula (Fin k ⊕ ↥S) // ∀ y ∈ Y, ¬ Test φ y Subtype.val}
  by_contra hn
  have he (a : J × Finset Bad) : ∃ z, R a.1 x z ∧
      ∀ φ ∈ a.2, ¬ Test φ.val z Subtype.val := by
    by_contra! he
    refine hn ⟨a.1, Formula.iSup (fun i : ↥a.2 => i.val.val), fun z hz => ?_, fun y hy h' => ?_⟩
    · obtain ⟨φ, hφ, hz⟩ := he z hz
      exact Formula.realize_iSup.mpr ⟨⟨φ, hφ⟩, hz⟩
    obtain ⟨φ, hφ⟩ := Formula.realize_iSup.mp h'
    exact φ.val.property _ hy hφ
  choose Z hZ he using he
  let w := Ultrafilter.of (atTop : Filter (J × Finset Bad))
  obtain ⟨z, hz⟩ := M.lim w Z (X ⊔ Pack.of x)
  have big (a : J × Finset Bad) : ∀ᶠ i in w, a ≤ i :=
    (eventually_ge_atTop a).filter_mono (Ultrafilter.of_le _)
  have hx : ∀ i, x i ∈ M.dom ∪ ((X ⊔ Pack.of x : Pack Ω) : Set Ω) :=
    fun i => .inr (Set.mem_union_right _ (show x i ∈ Pack.of x from ⟨i, rfl⟩))
  apply h z (fun j => ((hr j).right Set.subset_union_left hx hz).mpr
    ((big (j, ∅)).mono fun a ha => hd ha.1 _ _ (hZ a)))
  intro φ hφ
  by_contra! hh
  let φ' : Bad := ⟨φ, hh⟩
  have ht : S ⊆ M.dom ∪ ((X ⊔ Pack.of x : Pack Ω) : Set Ω) :=
    Set.union_subset_union_right _ (show X ≤ X ⊔ Pack.of x from le_sup_left)
  have hl := ((hz.mono ht) φ).mp hφ
  obtain ⟨a, ha, he'⟩ := ((big (Classical.arbitrary J, {φ'})).and hl).exists
  exact he a φ' (ha.2 (mem_singleton_self _)) he'

end

end
end VC
