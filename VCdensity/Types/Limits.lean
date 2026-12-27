module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finset.Range
public import VCdensity.Model.LocalRank
public import VCdensity.Types.Independence

/-! # Finite satisfiability and interchange of limits -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## Finite satisfiability and limits

All limits used here are limits of formulas. A tuple finitely
satisfiable in a countable set has an invariant type. Its generic
extensions can be computed by the very same ultrafilter.
-/

section
variable {L : Language.{0, 0}} {Ω α β ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {S T : Set Ω}
    {b d t : Pack Ω}

def Approx (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω] (S : Set Ω) (p : α → Ω)
    (Y : Set (α → Ω)) : Prop :=
  ∀ (φ : L.Formula (α ⊕ ↥S)), Test φ p Subtype.val →
    ∃ y ∈ Y, Test φ y Subtype.val

def LimOver (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω] (S : Set Ω)
    (w : Ultrafilter ι) (X : ι → α → Ω) (p : α → Ω) : Prop :=
  TypeLimit L w (fun i => Sum.elim (X i) (Subtype.val : ↥S → Ω))
    (Sum.elim p (Subtype.val : ↥S → Ω))

variable {p q : α → Ω} {Y : Set (α → Ω)} {w : Ultrafilter ι} {X : ι → α → Ω}

namespace Approx

theorem test (h : Approx L S p Y) {b : β → Ω} (hb : ∀ i, b i ∈ S)
    {φ : L.Formula (α ⊕ β)} (he : Test φ p b) :
    ∃ y ∈ Y, Test φ y b := by
  let e : β → ↥S := fun i => ⟨b i, hb i⟩
  have hh (x : α → Ω) :
      Test (φ.relabel (Sum.map id e)) x Subtype.val ↔ Test φ x b := by
    rw [Test, Formula.realize_relabel, Sum.elim_comp_map]; rfl
  obtain ⟨y, hy, h'⟩ := h _ ((hh p).mpr he)
  exact ⟨y, hy, (hh y).mp h'⟩

theorem mono (h : Approx L S p Y) (hs : T ⊆ S) {Z : Set (α → Ω)} (hy : Y ⊆ Z) :
    Approx L T p Z := by
  intro φ he
  obtain ⟨y, h', hh⟩ := h.test (fun i : ↥T => hs i.property) he
  exact ⟨y, hy h', hh⟩

theorem of_fix (h : Approx L S p Y) (hf : ∀ y ∈ Y, f ∘ y = y)
    {b : β → Ω} (hb : ∀ i, b i ∈ S) (hb' : ∀ i, f (b i) ∈ S) :
    SameAt L (Set.range p) b (f ∘ b) := by
  apply SameAt.iff_swap.mpr
  apply Same.of_pos
  intro φ he
  let d := Sum.elim b (f ∘ b)
  let l : L.Formula (α ⊕ (β ⊕ β)) := φ.relabel (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl)
  let r : L.Formula (α ⊕ (β ⊕ β)) := φ.relabel (Sum.elim (Sum.inr ∘ Sum.inr) Sum.inl)
  have hl (x) : Test l x d ↔ Test φ b x := by
    unfold Test l
    rw [Formula.realize_relabel]
    exact iff_of_eq (congrArg φ.Realize (by funext i; cases i <;> rfl))
  have hr (x) : Test r x d ↔ Test φ (f ∘ b) x := by
    unfold Test r
    rw [Formula.realize_relabel]
    exact iff_of_eq (congrArg φ.Realize (by funext i; cases i <;> rfl))
  by_contra hn
  have hd : Test (l ⊓ r.not) p d :=
    Formula.realize_inf.mpr ⟨(hl _).mpr he, Formula.realize_not.mpr (fun i => hn ((hr _).mp i))⟩
  obtain ⟨y, hy, hy'⟩ := h.test (b := d) (by rintro (i|i); exact hb i; exact hb' i) hd
  obtain ⟨h₁, h₂⟩ := Formula.realize_inf.mp hy'
  have hh := (test_act (φ := φ) f).mpr ((hl _).mp h₁)
  rw [hf _ hy] at hh
  exact Formula.realize_not.mp h₂ ((hr _).mpr hh)

theorem based {M : Home L Ω} [Countable α] {A : Pack Ω}
    (h : Approx L (M.dom ∪ (t : Set Ω)) p Y) (hy : ∀ y ∈ Y, ∀ i, y i ∈ A) :
    M.Based A (Pack.of p) t := by
  apply Home.based_iff.mpr
  intro f hf b hb hb'
  exact h.of_fix (fun y h' => funext fun i => hf _ (hy y h' i))
    (fun i : ↥b => hb i.property) (fun i => hb' ⟨i.val, i.property, rfl⟩)

theorem free {M : Home L Ω} [Countable α] {A : Pack Ω}
    (h : Approx L (M.dom ∪ (t : Set Ω)) p Y) (ha : M.In A)
    (hy : ∀ y ∈ Y, ∀ i, y i ∈ A) : M.Free (Pack.of p) t :=
  (h.based hy).free ha

theorem inv {M : Home L Ω} [Countable α] {A : Pack Ω}
    (h : Approx L M.dom p Y) (ha : M.In A) (hy : ∀ y ∈ Y, ∀ i, y i ∈ A) :
    M.Inv (Pack.of p) := by
  have hh : Approx L (M.dom ∪ ((⊥ : Pack Ω) : Set Ω)) p Y := by simpa using h
  exact (hh.free ha hy).inv

end Approx

namespace LimOver

theorem test (h : LimOver L S w X p) (φ : L.Formula (α ⊕ β)) {b : β → Ω}
    (hb : ∀ i, b i ∈ S) : Test φ p b ↔ ∀ᶠ i in w, Test φ (X i) b :=
  TypeLimit.elim h id (fun i => ⟨b i, hb i⟩) φ

theorem mono (h : LimOver L S w X p) (hs : T ⊆ S) : LimOver L T w X p :=
  TypeLimit.elim h id (Set.inclusion hs)

theorem approx (h : LimOver L S w X p) (hy : ∀ᶠ i in w, X i ∈ Y) : Approx L S p Y := by
  intro φ he
  obtain ⟨i, hi, hj⟩ := (hy.and ((h φ).mp he)).exists
  exact ⟨X i, hi, hj⟩

theorem same (h : LimOver L S w X p) (h' : LimOver L S w X q) : SameAt L S p q :=
  Same.swap (TypeLimit.eq h h' (Eventually.of_forall fun _ => Same.refl _))

theorem congr (h : LimOver L S w X p) (he : SameAt L S p q) : LimOver L S w X q :=
  TypeLimit.cong h (Same.swap he)

theorem of_params (h : ∀ (β : Type) (φ : L.Formula (α ⊕ β)) (b : β → Ω),
    (∀ i, b i ∈ S) → (Test φ p b ↔ ∀ᶠ i in w, Test φ (X i) b)) : LimOver L S w X p :=
  fun φ => h _ φ Subtype.val (fun i => i.property)

end LimOver

namespace Home
variable {M : Home L Ω} [Countable α] {A : Pack Ω}

theorem lim (M : Home L Ω) (w : Ultrafilter ι) (X : ι → α → Ω) (t : Pack Ω) :
    ∃ p, LimOver L (M.dom ∪ (t : Set Ω)) w X p := by
  let S := M.dom ∪ (t : Set Ω)
  obtain ⟨p, hp⟩ := M.limit t w X
  have hh := (hp (Subtype.val : ↥S → Ω) fun i => i.property).comp
    (Sum.swap : α ⊕ ↥S → ↥S ⊕ α)
  have e (x : α → Ω) : Sum.elim (Subtype.val : ↥S → Ω) x ∘ Sum.swap =
      Sum.elim x Subtype.val := by funext i; cases i <;> rfl
  simp only [e] at hh
  exact ⟨p, hh⟩

theorem lim_inv (M : Home L Ω) (w : Ultrafilter ι) (X : ι → α → Ω)
    (hA : M.In A) (h : ∀ᶠ i in w, Pack.of (X i) ≤ A) :
    ∃ p, LimOver L M.dom w X p ∧ M.Inv (Pack.of p) := by
  obtain ⟨p, hp⟩ := M.lim w X ⊥
  have he := hp.mono Set.subset_union_left
  exact ⟨p, he, (he.approx (Y := {y | Pack.of y ≤ A}) h).inv hA
    (fun _ hy => Pack.of_le.mp hy)⟩

theorem Free.limit (hp : M.Free (Pack.of p) t) (h : LimOver L M.dom w X p)
    (hA : M.In A) (hx : ∀ᶠ i in w, Pack.of (X i) ≤ A) :
    LimOver L (M.dom ∪ (t : Set Ω)) w X p := by
  obtain ⟨q, hq⟩ := M.lim w X t
  have hf := (hq.approx (Y := {y | Pack.of y ≤ A}) hx).free hA (fun _ hy => Pack.of_le.mp hy)
  obtain ⟨f, hf', eq⟩ := M.move_base (h.same (hq.mono Set.subset_union_left))
  rw [← eq, ← Pack.act_of] at hf
  obtain ⟨g, hg, hgt, eg⟩ := hp.unique hf' hf
  have e : g ∘ p = q := (show g ∘ p = f ∘ p from funext fun i => eg ⟨i, rfl⟩).trans eq
  exact hq.congr (e ▸ SameAt.move (hg.union hgt) p).symm

end Home

end

/-! ## Commuting limits

If two iterated limits agree on every test then both orders of drawing
have the same joint type. We only assume finite satisfiability in a
countable part of the base model.
-/

section
variable {L : Language.{0, 0}} {Ω α β γ : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {S : Set Ω}
    {a b : Pack Ω}

variable {μ ν : Type} {w : Ultrafilter μ} {v : Ultrafilter ν} {X : μ → α → Ω} {Y : ν → β → Ω}
    {p : α → Ω} {q : β → Ω} {b' : γ → Ω}

theorem LimOver.left_test (h : LimOver L S w X p)
    (hq : ∀ j, q j ∈ S) (hb : ∀ j, b' j ∈ S)
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) :
    Test φ (Sum.elim p q) b' ↔ ∀ᶠ i in w, Test φ (Sum.elim (X i) q) b' := by
  let r : (α ⊕ β) ⊕ γ → α ⊕ (β ⊕ γ) :=
    Sum.elim (Sum.elim Sum.inl (Sum.inr ∘ Sum.inl)) (Sum.inr ∘ Sum.inr)
  have he (x) : Test (φ.relabel r) x (Sum.elim q b') ↔ Test φ (Sum.elim x q) b' := by
    unfold Test
    rw [Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext i
    rcases i with (i|i)|i <;> rfl
  simp only [← he]
  exact h.test _ (by rintro (i|i); exact hq i; exact hb i)

theorem LimOver.right_test (h : LimOver L S v Y q)
    (hp : ∀ j, p j ∈ S) (hb : ∀ j, b' j ∈ S)
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) :
    Test φ (Sum.elim p q) b' ↔ ∀ᶠ i in v, Test φ (Sum.elim p (Y i)) b' := by
  let r : (α ⊕ β) ⊕ γ → β ⊕ (α ⊕ γ) :=
    Sum.elim (Sum.elim (Sum.inr ∘ Sum.inl) Sum.inl) (Sum.inr ∘ Sum.inr)
  have he (y) : Test (φ.relabel r) y (Sum.elim p b') ↔ Test φ (Sum.elim p y) b' := by
    unfold Test
    rw [Formula.realize_relabel]
    apply iff_of_eq
    congr 1
    funext i
    rcases i with (i|i)|i <;> rfl
  simp only [← he]
  exact h.test _ (by rintro (i|i); exact hp i; exact hb i)

namespace Home
variable {M : Home L Ω} [Countable α] [Countable β]

theorem commute_limits (hX : ∀ i, Pack.of (X i) ≤ a) (hY : ∀ j, Pack.of (Y j) ≤ b)
    (ha : M.In a) (hb : M.In b) (hp : LimOver L M.dom w X p) (hq : LimOver L M.dom v Y q)
    (he : ∀ φ : L.Formula ((α ⊕ β) ⊕ ↥M.dom),
      (∀ᶠ i in w, ∀ᶠ j in v, Test φ (Sum.elim (X i) (Y j)) Subtype.val) ↔
      (∀ᶠ j in v, ∀ᶠ i in w, Test φ (Sum.elim (X i) (Y j)) Subtype.val)) :
    M.Distant (Pack.of p) (Pack.of q) := by
  have h₁ := (hp.approx (Y := {x | Pack.of x ≤ a}) (Eventually.of_forall hX)).inv ha
    (fun _ hy => Pack.of_le.mp hy)
  have h₂ := (hq.approx (Y := {x | Pack.of x ≤ b}) (Eventually.of_forall hY)).inv hb
    (fun _ hy => Pack.of_le.mp hy)
  obtain ⟨f, hf, hp'⟩ := h₁.draw (Pack.of q)
  obtain ⟨g, hg, hq'⟩ := h₂.draw (Pack.of p)
  rw [Pack.act_of] at hp' hq'
  have lf := hp'.limit (hp.congr (SameAt.move hf p)) ha (Eventually.of_forall hX)
  have lg := hq'.limit (hq.congr (SameAt.move hg q)) hb (Eventually.of_forall hY)
  have hs : SameAt L M.dom (Sum.elim (f ∘ p) q) (Sum.elim p (g ∘ q)) := by
    apply Same.swap
    intro φ
    rw [show Formula.Realize φ _ ↔ _ from
        lf.left_test (q := q) (b' := (Subtype.val : ↥M.dom → Ω))
          (fun j => .inr ⟨j, rfl⟩) (fun j => .inl j.property) φ,
      show Formula.Realize φ _ ↔ _ from
        lg.right_test (p := p) (b' := (Subtype.val : ↥M.dom → Ω))
          (fun j => .inr ⟨j, rfl⟩) (fun j => .inl j.property) φ]
    refine (eventually_congr ?_).trans ((he φ).trans (eventually_congr ?_).symm)
    · exact Eventually.of_forall fun i => hq.right_test
        (fun j => ha (hX i ⟨j, rfl⟩)) (fun j => j.property) φ
    · exact Eventually.of_forall fun j => hp.left_test
        (fun i => hb (hY j ⟨i, rfl⟩)) (fun i => i.property) φ
  obtain ⟨l, hl, eq⟩ := M.move_base hs
  have e₁ : l ∘ (f ∘ p) = p := funext fun i => congrFun eq (Sum.inl i)
  have e₂ : l ∘ q = g ∘ q := funext fun i => congrFun eq (Sum.inr i)
  have ht := hp'.act hl
  rw [Pack.act_of, Pack.act_of, e₁, e₂] at ht
  have hd := (ht.distant hq'.co).act_right hg.symm
  rwa [← Pack.act_of, Pack.act_symm] at hd

end Home

end

/-! ## Morley sequences on arbitrary linear orders

We use the same definition over the model and over a countable base.
Increasing sublists are compared by matching finite pieces, even when
the original order has no first element.
-/

section
variable {L : Language.{0, 0}} {Ω α ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {S T : Set Ω}
    {a b c u : Pack Ω}

def prev [LT ι] (X : ι → α → Ω) (i : ι) : Set Ω := ⋃ j, ⋃ _ : j < i, Set.range (X j)

theorem mem_prev [LT ι] {X : ι → α → Ω} {i : ι} {x : Ω} :
    x ∈ prev X i ↔ ∃ j < i, ∃ k, X j k = x := by simp [prev, Set.mem_range]

def arr [Countable ι] [Countable α] (X : ι → α → Ω) : Pack Ω :=
  Pack.of (Function.uncurry X)

theorem mem_arr [Countable ι] [Countable α] {X : ι → α → Ω} {x : Ω} :
    x ∈ arr X ↔ ∃ i j, X i j = x := by
  exact ⟨fun ⟨⟨i, j⟩, h⟩ => ⟨i, j, h⟩, fun ⟨i, j, h⟩ => ⟨⟨i, j⟩, h⟩⟩

theorem le_arr [Countable ι] [Countable α] (X : ι → α → Ω) (i : ι) :
    Pack.of (X i) ≤ arr X := Pack.of_le.mpr fun j => ⟨⟨i, j⟩, rfl⟩

theorem arr_le [Countable ι] [Countable α] {X : ι → α → Ω}
    (h : ∀ i, Pack.of (X i) ≤ a) : arr X ≤ a := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact h i ⟨j, rfl⟩

theorem arr_act [Countable ι] [Countable α] (X : ι → α → Ω) (f : Ω ≃[L] Ω) :
    f • arr X = arr (fun i => f ∘ X i) := Pack.act_of _ _

theorem SameAt.uncurry {X Y : ι → α → Ω}
    (h : ∀ (b : Pack Ω), (b : Set Ω) ⊆ S → ∀ F : Finset ι,
      ∃ f : Ω ≃[L] Ω, Fix f b ∧ ∀ i ∈ F, f ∘ X i = Y i) :
    SameAt L S (Function.uncurry X) (Function.uncurry Y) := by
  classical
  apply SameAt.of_finite
  intro b _ hb
  apply Same.of_fin
  intro n e
  let j : Fin n → Option ι := fun i => Sum.elim (fun _ => none) (fun v => some v.1) (e i)
  let F := (Finset.univ.image j).eraseNone
  obtain ⟨f, hf, he⟩ := h b hb F
  let x := Sum.elim (Subtype.val : ↥b → Ω) (Function.uncurry X)
  let y := Sum.elim (Subtype.val : ↥b → Ω) (Function.uncurry Y)
  have eq : f ∘ (x ∘ e) = y ∘ e := by
    funext i
    simp only [Function.comp_apply]
    cases en : e i with
    | inl u => exact hf _ u.property
    | inr v =>
      have hm : v.1 ∈ F := by
        simp only [F, Finset.mem_eraseNone, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨i, by simp [j, en]⟩
      exact congrFun (he v.1 hm) v.2
  exact eq ▸ Same.equiv f (x ∘ e)

def Indisc (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω] [Preorder ι] (S : Set Ω)
    (X : ι → α → Ω) : Prop :=
  ∀ {δ : Type} [LinearOrder δ] [Finite δ] (l r : δ → ι), StrictMono l → StrictMono r →
    SameAt L S (Function.uncurry (X ∘ l)) (Function.uncurry (X ∘ r))

namespace Home.Law

variable {M : Home L Ω} [Countable α] {P : Law M α} {X Y : ι → α → Ω}

def Seq (P : Law M α) [LT ι] (S : Set Ω) (X : ι → α → Ω) : Prop :=
  ∀ i, P.Gen (S ∪ prev X i) (X i)

namespace Seq

variable [LinearOrder ι]

theorem mono (h : P.Seq S X) (hs : T ⊆ S) : P.Seq T X :=
  fun i => (h i).mono (Set.union_subset_union hs Set.Subset.rfl)

theorem comp {δ : Type} [LinearOrder δ] (h : P.Seq S X) {e : δ → ι}
    (he : StrictMono e) : P.Seq S (X ∘ e) := by
  intro i
  apply (h (e i)).mono
  apply Set.union_subset_union Set.Subset.rfl
  intro x hx
  obtain ⟨j, hj, k, rfl⟩ := mem_prev.mp hx
  exact mem_prev.mpr ⟨e j, he hj, k, rfl⟩

theorem act (h : P.Seq S X) (hf : Fix f P.base) :
    P.Seq (f '' S) (fun i => f ∘ X i) := by
  intro i
  apply ((h i).act hf).mono
  rintro x (⟨x, hx, rfl⟩|hx)
  · exact ⟨x, .inl hx, rfl⟩
  obtain ⟨j, hj, k, rfl⟩ := mem_prev.mp hx
  exact ⟨X j k, .inr (mem_prev.mpr ⟨j, hj, k, rfl⟩), rfl⟩

theorem fix (h : P.Seq S X) (hf : Fix f P.base) (hS : Fix f S) :
    P.Seq S (fun i => f ∘ X i) :=
  (h.act hf).mono fun x hx => ⟨x, hx, hS x hx⟩

theorem matching (h : P.Seq S X) (h' : P.Seq S Y)
    (hb : (b : Set Ω) ⊆ S) (F : Finset ι) :
    ∃ f : Ω ≃[L] Ω, Fix f P.base ∧ Fix f b ∧ ∀ i ∈ F, f ∘ X i = Y i := by
  classical
  induction F using Finset.induction_on_max with
  | empty => exact ⟨_, Fix.refl L _, Fix.refl L _, by simp⟩
  | insert i F hm ih =>
    obtain ⟨f, hf, hb', he⟩ := ih
    let c := b ⊔ arr (fun j : ↥F => X j.val)
    have hc : (c : Set Ω) ⊆ S ∪ prev X i := by
      intro x hx
      rcases Pack.mem_sup.mp hx with hx|hx
      · exact .inl (hb hx)
      obtain ⟨j, k, rfl⟩ := mem_arr.mp hx
      exact .inr (mem_prev.mpr ⟨j.val, hm _ j.property, k, rfl⟩)
    have hd : ((f • c : Pack Ω) : Set Ω) ⊆ S ∪ prev Y i := by
      rintro _ ⟨x, hx, rfl⟩
      rcases Pack.mem_sup.mp hx with hx|hx
      · rw [hb' _ hx]; exact .inl (hb hx)
      obtain ⟨j, k, rfl⟩ := mem_arr.mp hx
      exact .inr (mem_prev.mpr ⟨j.val, hm _ j.property, k, (congrFun (he j.val j.property) k).symm⟩)
    obtain ⟨g, hg, eg, eg'⟩ := (h i).matching (h' i) hf hc hd
    refine ⟨g, hg, fun x hx => (eg (show x ∈ c from .inl hx)).trans (hb' _ hx), ?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact eg'
    funext k
    exact (eg (show X j k ∈ c from .inr ⟨(⟨j, hj⟩, k), rfl⟩)).trans (congrFun (he j hj) k)

theorem same (h : P.Seq S X) (h' : P.Seq S Y) :
    SameAt L S (Function.uncurry X) (Function.uncurry Y) := by
  apply SameAt.uncurry
  intro b hb F
  obtain ⟨f, _, hf, he⟩ := h.matching h' hb F
  exact ⟨f, hf, he⟩

theorem indisc (h : P.Seq S X) : Indisc L S X :=
  fun _ _ hl hr => (h.comp hl).same (h.comp hr)

end Seq
end Home.Law

end

/-! ## Eventual agreement on separated sequences

An indiscernible sequence of pairs results from any two increasing
selections on two separated intervals. On a product of tails, a fixed
test has a constant answer by local NIP.
-/

section
variable {L : Language.{0, 0}} {Ω α β γ : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b c d : Pack Ω}

noncomputable def tailU : Ultrafilter ℕ := Ultrafilter.of atTop

theorem tailU_ge (n : ℕ) : ∀ᶠ i in tailU, n ≤ i :=
  (eventually_ge_atTop n).filter_mono (Ultrafilter.of_le (atTop : Filter ℕ))

theorem tailU_eq {p : ℕ → Prop} {v : Prop} (n : ℕ) (h : ∀ i, n ≤ i → (p i ↔ v)) :
    (∀ᶠ i in tailU, p i) ↔ v :=
  (eventually_congr ((tailU_ge n).mono h)).trans eventually_const

def Aligned (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω]
    (X : ℕ → α → Ω) (Y : ℕ → β → Ω) : Prop :=
  ∃ N : ℕ, ∀ e d : ℕ → ℕ, StrictMono e → StrictMono d → N ≤ e 0 → N ≤ d 0 →
    ∃ f : Ω ≃[L] Ω, ∀ i,
      f ∘ Sum.elim (X (N+i)) (Y (N+i)) = Sum.elim (X (e i)) (Y (d i))

theorem any_pattern {P : ℕ → ℕ → Prop}
    (h : ∀ (m : ℕ) (v : Prop), ∃ i j, m ≤ i ∧ m ≤ j ∧ (P i j ↔ v))
    (N : ℕ) (v : ℕ → Prop) :
    ∃ e d : ℕ → ℕ, StrictMono e ∧ StrictMono d ∧ N ≤ e 0 ∧ N ≤ d 0 ∧
      ∀ i, P (e i) (d i) ↔ v i := by
  choose a b ha hb he using h
  let m : ℕ → ℕ := Nat.rec N fun i n => max (a n (v i)) (b n (v i)) + 1
  refine ⟨fun i => a (m i) (v i), fun i => b (m i) (v i),
    strictMono_nat_of_lt_succ ?_, strictMono_nat_of_lt_succ ?_, ha _ _, hb _ _, fun i => he _ _⟩
  · exact fun i => lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left _ _)) (ha _ _)
  exact fun i => lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right _ _)) (hb _ _)

theorem Aligned.stable [Nonempty Ω] [Countable α] [Countable β]
    {X : ℕ → α → Ω} {Y : ℕ → β → Ω} (h : Aligned L X Y)
    (hX : ∀ i, Tame L (Pack.of (X i))) (hY : ∀ i, Tame L (Pack.of (Y i)))
    (φ : L.Formula ((α ⊕ β) ⊕ γ)) (b : γ → Ω) :
    ∃ (n : ℕ) (c : Prop), ∀ i j, n ≤ i → n ≤ j → (Test φ (Sum.elim (X i) (Y j)) b ↔ c) := by
  classical
  obtain ⟨N, hr⟩ := h
  let Z := fun i j => Sum.elim (X i) (Y j)
  have ht : Tame L (Pack.of (Z N N)) := by
    unfold Z
    rw [Pack.of_elim]
    exact (hX _).sup (hY _)
  obtain ⟨n, hn⟩ := ht.dual φ
  by_contra h
  have step (m : ℕ) (v : Prop) :
      ∃ i j, m ≤ i ∧ m ≤ j ∧ (Test φ (Z i j) b ↔ v) := by
    by_contra he
    exact h ⟨m, ¬v, fun i j hi hj => by
      by_contra h'; exact he ⟨i, j, hi, hj, by unfold Z; tauto⟩⟩
  have shift (i : ℕ) : ∃ f : Ω ≃[L] Ω, f ∘ Z N N = Z (N+i) (N+i) := by
    let e := fun j => N+i+j
    have he : StrictMono e := fun _ _ hh => Nat.add_lt_add_left hh _
    obtain ⟨f, hf⟩ := hr e e he he (Nat.le_add_right _ _) (Nat.le_add_right _ _)
    exact ⟨f, hf 0⟩
  choose F hF using shift
  apply hn (fun i => F i.val)
  intro v
  let w (i : ℕ) := if h : i < n then v ⟨i, h⟩ else False
  obtain ⟨e, d, he, hd, he', hd', hp⟩ := any_pattern step N w
  obtain ⟨f, hf⟩ := hr e d he hd he' hd'
  refine ⟨f.symm ∘ b, fun i => ?_⟩
  rw [hF, ← test_pull f]
  unfold Z
  rw [hf]
  exact (hp i.val).trans (by simp [w])

theorem Aligned.commute [Nonempty Ω] [Countable α] [Countable β] {M : Home L Ω}
    {X : ℕ → α → Ω} {Y : ℕ → β → Ω} (h : Aligned L X Y)
    (hX : ∀ i, Tame L (Pack.of (X i))) (hY : ∀ i, Tame L (Pack.of (Y i)))
    (ha : M.In (arr X)) (hb : M.In (arr Y)) {p : α → Ω} {q : β → Ω}
    (hp : LimOver L M.dom tailU X p) (hq : LimOver L M.dom tailU Y q) :
    M.Distant (Pack.of p) (Pack.of q) := by
  apply Home.commute_limits (le_arr _) (le_arr _) ha hb hp hq
  intro φ
  obtain ⟨n, c, hc⟩ := h.stable hX hY φ Subtype.val
  exact (tailU_eq (v := c) n (fun i hi => tailU_eq n (fun j hj => hc i j hi hj))).trans
    (tailU_eq (v := c) n (fun j hj => tailU_eq n (fun i hi => hc i j hi hj))).symm

end

/-! ## Compactness for two prescribed marginals on an orbit -/

section
variable {L : Language.{0, 0}} {Ω α β γ : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {S : Set Ω}
    {M : Home L Ω} {A D : Pack Ω}

namespace Home

variable [Countable α] [Countable β] {x p : α → Ω} {y q : β → Ω}

theorem marginals (hs : #↥S ≤ #(M.Index)) (ha : (A : Set Ω) ⊆ S)
    (h : ∀ (φ : L.Formula (α ⊕ ↥S)) (ψ : L.Formula (β ⊕ ↥S)),
      Test φ p Subtype.val → Test ψ q Subtype.val →
        ∃ f : Ω ≃[L] Ω, Fix f A ∧ Test φ (f ∘ x) Subtype.val ∧ Test ψ (f ∘ y) Subtype.val) :
    ∃ f : Ω ≃[L] Ω, Fix f A ∧ SameAt L S p (f ∘ x) ∧ SameAt L S q (f ∘ y) := by
  classical
  let s := (Subtype.val : ↥S → Ω)
  let F := {φ : L.Formula (α ⊕ ↥S) // Test φ p s}
  let G := {ψ : L.Formula (β ⊕ ↥S) // Test ψ q s}
  let I := Finset F × Finset G
  have aux (i : I) : ∃ f : Ω ≃[L] Ω, Fix f A ∧
      (∀ φ ∈ i.1, Test φ.val (f ∘ x) s) ∧ (∀ ψ ∈ i.2, Test ψ.val (f ∘ y) s) := by
    obtain ⟨f, hf, hx, hy⟩ := h (Formula.iInf fun j : ↥i.1 => j.val.val)
      (Formula.iInf fun j : ↥i.2 => j.val.val)
      (Formula.realize_iInf.mpr fun j => j.val.property)
      (Formula.realize_iInf.mpr fun j => j.val.property)
    exact ⟨f, hf, fun φ hφ => Formula.realize_iInf.mp hx ⟨φ, hφ⟩,
      fun ψ hψ => Formula.realize_iInf.mp hy ⟨ψ, hψ⟩⟩
  choose D hd hx hy using aux
  let w := Ultrafilter.of (atTop : Filter I)
  obtain ⟨f, hf, hlim⟩ := M.large.aut hs (M.small (α ⊕ β)) w D (Sum.elim x y)
    (M.small ↥A) (Eventually.of_forall hd) ha
  have ht {γ : Type} (z : γ → α ⊕ β) : LimOver L S w
      (fun i => D i ∘ Sum.elim x y ∘ z) (f ∘ Sum.elim x y ∘ z) := by
    have hh := (hlim.elim id z).comp (Sum.swap : γ ⊕ ↥S → ↥S ⊕ γ)
    have e (x : γ → Ω) : Sum.elim (Subtype.val : ↥S → Ω) x ∘ Sum.swap =
        Sum.elim x Subtype.val := by funext j; cases j <;> rfl
    simp only [Function.comp_id, e] at hh
    exact hh
  refine ⟨f, hf, Same.swap (Same.of_pos ?_), Same.swap (Same.of_pos ?_)⟩
  · intro φ hφ
    have ev : ∀ᶠ i : I in w, (({⟨φ, hφ⟩}, ∅) : I) ≤ i :=
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
    exact (ht Sum.inl φ).mpr (ev.mono fun i hi =>
      hx i ⟨φ, hφ⟩ (hi.1 (Finset.mem_singleton_self _)))
  · intro ψ hψ
    have ev : ∀ᶠ i : I in w, ((∅, {⟨ψ, hψ⟩}) : I) ≤ i :=
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
    exact (ht Sum.inr ψ).mpr (ev.mono fun i hi =>
      hy i ⟨ψ, hψ⟩ (hi.2 (Finset.mem_singleton_self _)))

end Home

end

end
end VC
