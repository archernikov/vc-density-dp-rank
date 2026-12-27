module

public import VCdensity.Patterns

/-! # Partial elementary maps and diagrams -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter

/-! ## Types of tuples over parameters

The basic API for equality of types and the Tarski–Vaught test below
are adapted from Kueker.Types and Kueker.Relative (Apache 2.0).
The partial elementary relation API works with arbitrary presentations of
both models, allowing repetitions of the same point on either side.
-/

section
variable {L : Language.{0, 0}} {M N P : Type} [L.Structure M] [L.Structure N] [L.Structure P]
    {α β γ δ : Type} {p : α → M} {q : α → N} {r : α → P}

/-- Equality of the complete types of two assignments in possibly different models. -/
def Same (L : Language.{0, 0}) {M N : Type} [L.Structure M] [L.Structure N] (p : α → M) (q : α → N) : Prop :=
  ∀ φ : L.Formula α, φ.Realize p ↔ φ.Realize q

@[refl] theorem Same.refl (p : α → M) : Same L p p := fun _ => Iff.rfl
@[symm] theorem Same.symm (h : Same L p q) : Same L q p := fun φ => (h φ).symm
@[trans] theorem Same.trans (h : Same L p q) (h' : Same L q r) :
    Same L p r := fun φ => (h φ).trans (h' φ)

theorem Same.comp (h : Same L p q) (f : β → α) : Same L (p ∘ f) (q ∘ f) := by
  intro φ
  simpa only [Formula.realize_relabel] using h (φ.relabel f)

theorem Same.map (f : M ↪ₑ[L] N) (p : α → M) : Same L p (f ∘ p) :=
  fun φ => (f.map_formula φ p).symm

theorem Same.eq_iff (h : Same L p q) (i j : α) :
    p i = p j ↔ q i = q j := by
  simpa only [Formula.realize_equal, Term.realize_var] using
      h ((Term.var i).equal (Term.var j))

theorem Same.left {a : β → M} {b : β → N}
    (h : Same L (Sum.elim p a) (Sum.elim q b)) : Same L p q := by
  simpa only [Sum.elim_comp_inl] using h.comp Sum.inl

theorem Same.right {a : β → M} {b : β → N}
    (h : Same L (Sum.elim p a) (Sum.elim q b)) : Same L a b := by
  simpa only [Sum.elim_comp_inr] using h.comp Sum.inr

theorem Same.reindex {a : β → M} {b : β → N}
    (h : Same L (Sum.elim p a) (Sum.elim q b)) (i : γ → α) (j : δ → β) :
    Same L (Sum.elim (p ∘ i) (a ∘ j)) (Sum.elim (q ∘ i) (b ∘ j)) := by
  simpa only [Sum.elim_comp_map] using h.comp (Sum.map i j)

theorem Same.of_finite (h : ∀ (β : Type) [Finite β] (f : β → α),
    Same L (p ∘ f) (q ∘ f)) : Same L p q := by
  classical
  intro φ
  let s := φ.freeVarFinset
  have he := h s Subtype.val (φ.restrictFreeVar id)
  simp only [Formula.Realize] at he ⊢
  exact (BoundedFormula.realize_restrictFreeVar (φ := φ)
    (f := id) (v := p ∘ (Subtype.val : s → _)) p (fun _ => rfl)).symm.trans
      (he.trans (BoundedFormula.realize_restrictFreeVar q (fun _ => rfl)))

theorem Same.of_fin (h : ∀ (n : ℕ) (f : Fin n → α),
    Same L (p ∘ f) (q ∘ f)) : Same L p q := by
  apply Same.of_finite
  intro β hb f
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin β
  simpa only [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id] using
    (h n (f ∘ e.symm)).comp e

theorem Same.model (h : Same L p q) (T : L.Theory) [M ⊨ T] : N ⊨ T := by
  apply (Theory.model_iff T).mpr
  intro φ hφ
  have h' := h (φ.relabel (Empty.elim : Empty → α))
  rw [Formula.realize_relabel, Formula.realize_relabel,
     Unique.eq_default (p ∘ Empty.elim), Unique.eq_default (q ∘ Empty.elim)] at h'
  exact h'.mp (Theory.Model.realize_of_mem (T := T) φ hφ)

theorem Same.empty {T : L.Theory} (hc : T.IsComplete)
    [Nonempty M] [Nonempty N] [M ⊨ T] [N ⊨ T] [IsEmpty α] :
    Same L p q := by
  intro φ
  let ψ : L.Sentence := φ.relabel (isEmptyElim : α → Empty)
  have h := (hc.realize_sentence_iff ψ M).trans (hc.realize_sentence_iff ψ N).symm
  change Formula.Realize ψ (default : Empty → M) ↔ Formula.Realize ψ (default : Empty → N) at h
  unfold ψ at h
  rw [Formula.realize_relabel, Formula.realize_relabel,
    Subsingleton.elim (default ∘ isEmptyElim : α → M) p,
    Subsingleton.elim (default ∘ isEmptyElim : α → N) q] at h
  exact h

theorem Same.transfer_exists [Finite β] (h : Same L p q)
    {φ : L.Formula (α ⊕ β)} {b : β → M} (hb : φ.Realize (Sum.elim p b)) :
    ∃ b' : β → N, φ.Realize (Sum.elim q b') :=
  Formula.realize_iExs.mp ((h (φ.iExs β)).mp (Formula.realize_iExs.mpr ⟨b, hb⟩))

/-- Tarski–Vaught stated using one distinguished free variable. -/
def WitnessClosed (L : Language.{0, 0}) {M : Type} [L.Structure M] (X : Set M) : Prop :=
  ∀ (n : ℕ) (φ : L.Formula (Fin n ⊕ Unit)) (x : Fin n → M), (∀ i, x i ∈ X) →
    ∀ a : M, φ.Realize (Sum.elim x (fun _ => a)) →
    ∃ b ∈ X, φ.Realize (Sum.elim x (fun _ => b))

namespace WitnessClosed

variable {X : Set M}

def substructure (h : WitnessClosed L X) : L.Substructure M where
  carrier := X
  fun_mem := by
    intro n f x hx
    let φ : L.Formula (Fin n ⊕ Unit) :=
      (Term.var (Sum.inr ())).equal (f.term.relabel Sum.inl)
    have he : ∀ y, φ.Realize (Sum.elim x (fun _ => y)) ↔ y = Structure.funMap f x := by
      intro y
      simp only [φ, Formula.realize_equal, Term.realize_var, Term.realize_relabel,
        Sum.elim_inr, Sum.elim_comp_inl, Term.realize_function_term]
    obtain ⟨y, hy, hy'⟩ := h n φ x hx _ ((he _).mpr rfl)
    exact (he y).mp hy' ▸ hy

theorem elementary (h : WitnessClosed L X) : h.substructure.IsElementary := by
  apply Substructure.isElementary_of_exists
  intro n φ x a ha
  let g : Fin (n+1) → Fin n ⊕ Unit :=
    Fin.lastCases (Sum.inr ()) (fun j => Sum.inl j)
  let ψ := φ.toFormula.relabel (Sum.elim Empty.elim g)
  let v : Fin n → M := Subtype.val ∘ x
  have he : ∀ y : M, ψ.Realize (Sum.elim v (fun _ => y)) ↔
      φ.Realize default (Fin.snoc v y) := by
    intro y
    rw [Formula.realize_relabel, BoundedFormula.realize_toFormula]
    rw [Unique.eq_default (_ ∘ (Sum.inl : Empty → Empty ⊕ Fin (n+1)) : Empty → M)]
    have he' : (Sum.elim v (fun _ => y) ∘ Sum.elim Empty.elim g) ∘ Sum.inr =
        (Fin.snoc v y : Fin (n+1) → M) := by
      funext i
      cases i using Fin.lastCases <;> simp [g]
    rw [he']
  obtain ⟨b, hb, hb'⟩ := h n ψ v (fun i => (x i).property) a ((he a).mpr ha)
  exact ⟨⟨b, hb⟩, (he b).mp hb'⟩

def toElementary (h : WitnessClosed L X) : L.ElementarySubstructure M :=
  ⟨h.substructure, h.elementary⟩

@[simp] theorem mem_toElementary (h : WitnessClosed L X) (a : M) :
    a ∈ h.toElementary ↔ a ∈ X := Iff.rfl

end WitnessClosed

theorem Same.of_rel {p' : β → M} {q' : β → N} (h : Same L p q)
    (hr : ∀ i, ∃ j, p' i = p j ∧ q' i = q j) : Same L p' q' := by
  choose f hp hq using hr
  rw [show p' = p ∘ f by funext i; exact hp i, show q' = q ∘ f by funext i; exact hq i]
  exact h.comp _

theorem Same.of_pos (h : ∀ φ : L.Formula α, φ.Realize p → φ.Realize q) :
    Same L p q := by
  refine fun φ => ⟨h φ, fun he => ?_⟩
  by_contra hn
  exact Formula.realize_not.mp (h φ.not (Formula.realize_not.mpr hn)) he

/-- A partial elementary correspondence between two families, which need
not be injective enumerations. -/
def Corr (L : Language.{0, 0}) {M N : Type} [L.Structure M] [L.Structure N]
    (p : α → M) (q : β → N) (R : α → β → Prop) : Prop :=
  ∀ {ι : Type} (a : ι → α) (b : ι → β), (∀ i, R (a i) (b i)) → Same L (p ∘ a) (q ∘ b)

namespace Corr
variable {f : α → M} {g : β → N} {R S : α → β → Prop}

theorem mono (h : Corr L f g R) (hs : ∀ x y, S x y → R x y) : Corr L f g S :=
  fun a b hab => h a b fun i => hs _ _ (hab i)

theorem symm (h : Corr L f g R) : Corr L g f (fun y x => R x y) :=
  fun a b hab => (h b a hab).symm

theorem of_same {a : γ → α} {b : γ → β}
    (h : Same L (f ∘ a) (g ∘ b)) (hs : ∀ x y, R x y → ∃ i, a i = x ∧ b i = y) :
    Corr L f g R := by
  intro ι x y hxy
  apply h.of_rel
  intro i
  obtain ⟨j, hx, hy⟩ := hs _ _ (hxy i)
  exact ⟨j, congrArg f hx.symm, congrArg g hy.symm⟩

theorem of_fin (h : ∀ n (a : Fin n → α) (b : Fin n → β),
    (∀ i, R (a i) (b i)) → Same L (f ∘ a) (g ∘ b)) : Corr L f g R := by
  intro ι a b hab
  exact Same.of_fin fun n e => h n (a ∘ e) (b ∘ e) fun i => hab (e i)

end Corr

noncomputable abbrev Power {ι : Type} (M : Type) (u : Ultrafilter ι) :=
  u.toFilter.Product (fun _ => M)

namespace Power

variable {ι : Type} [Nonempty M] (u : Ultrafilter ι)

noncomputable def tuple (x : ι → α → M) : α → Power M u :=
  fun j => ((fun i => x i j) : Power M u)

theorem los (φ : L.Formula α) (x : ι → α → M) :
    φ.Realize (tuple u x) ↔ ∀ᶠ i in u, φ.Realize (x i) :=
  Ultraproduct.realize_formula_cast (M := fun _ => M)
    (u := u) φ (fun j i => x i j)

noncomputable def eval (w : Ultrafilter (α → M)) : α → Power M w := tuple w id

theorem test (w : Ultrafilter (α → M)) (a : β → α) (φ : L.Formula β) :
    φ.Realize (eval w ∘ a) ↔ ∀ᶠ g : α → M in w, φ.Realize (g ∘ a) :=
  los w φ (fun g => g ∘ a)

theorem limit (w : ι → Ultrafilter (α → M)) (a : β → α) (φ : L.Formula β) :
    φ.Realize (eval (u.bind w) ∘ a) ↔ ∀ᶠ i in u, φ.Realize (eval (w i) ∘ a) := by
  rw [test]
  change (∀ᶠ i in u, ∀ᶠ g : α → M in (w i), φ.Realize (g ∘ a)) ↔ _
  simp_rw [test]

theorem map {w : Ultrafilter ι} (f : ι → α → M) :
    Same L (tuple w f) (eval (w.map f)) := by
  intro φ
  rw [los, eval, los]
  rfl

end Power

end

/-! ## One-point amalgamation of diagrams

The diagram of α names is represented by an ultrafilter on their
assignments. We only compare its restriction to a specified domain.
Adding a point uses finite conjunctions, followed by a limit.
-/

section

open Power

variable {L : Language.{0, 0}} {M N : Type} [L.Structure M] [L.Structure N] [Nonempty M]
    {α β γ ι : Type}

theorem Power.present (u : Ultrafilter ι) (p : α → Power M u) :
    ∃ v : Ultrafilter (α → M), Same L p (eval v) := by
  choose r hr using fun j => Quotient.exists_rep
    (s := u.toFilter.productSetoid (fun _ => M)) (p j)
  have he : tuple u (fun i j => r j i) = p := funext hr
  exact ⟨_, he ▸ Power.map (L := L) (w := u) (fun i j => r j i)⟩

namespace Diagram

abbrev Space (α M : Type) := Ultrafilter (α → M)

def Agree (L : Language.{0, 0}) {M : Type} [L.Structure M] [Nonempty M]
    (D : Set α) (u v : Space α M) : Prop :=
  ∀ {ι : Type} (a : ι → α), (∀ i, a i ∈ D) → Same L (eval u ∘ a) (eval v ∘ a)

variable {D D' : Set α} {u v w : Space α M}

@[refl] theorem Agree.refl : Agree L D u u := fun _ _ => Same.refl _

theorem Agree.mono (h : Agree L D u v) (hs : D' ⊆ D) : Agree L D' u v :=
  fun a ha => h a fun i => hs (ha i)

@[symm] theorem Agree.symm (h : Agree L D u v) : Agree L D v u :=
  fun a ha => (h a ha).symm

@[trans] theorem Agree.trans (h : Agree L D u v) (g : Agree L D v w) : Agree L D u w :=
  fun a ha => (h a ha).trans (g a ha)

theorem Agree.limit (z : Ultrafilter ι) {f : ι → Space α M}
    (h : ∀ᶠ i in z, Agree L D u (f i)) : Agree L D u (z.bind f) := by
  intro β a ha φ
  rw [Power.limit]
  exact (eventually_const (f := z.toFilter)).symm.trans
    (eventually_congr (h.mono fun _ e => e _ ha φ))

theorem Agree.corr (h : Agree L D u v) {R : β → α → Prop}
    {g : β → N} (hc : Corr L g (eval u) R)
    (hr : ∀ i j, R i j → j ∈ D) : Corr L g (eval v) R :=
  fun a b hab => (hc a b hab).trans (h b fun i => hr _ _ (hab i))

theorem Agree.both (h : Agree L D u v) {R : α → α → Prop}
    (hc : Corr L (eval u) (eval u) R)
    (hr : ∀ i j, R i j → i ∈ D ∧ j ∈ D) : Corr L (eval v) (eval v) R :=
  fun a b hab => (h a fun i => (hr _ _ (hab i)).1).symm.trans
    ((hc a b hab).trans (h b fun i => (hr _ _ (hab i)).2))

theorem agree_of_eval {t : α → Power M u} (ht : Same L t (eval v))
    (hd : ∀ i ∈ D, t i = eval u i) : Agree L D u v := by
  intro γ a ha
  rw [← show t ∘ a = eval u ∘ a by funext i; exact hd _ (ha i)]
  exact ht.comp a

/-- Extend the right hand assignment by one fresh name. -/
theorem add_point {p : β → N} {a : β → α} (h : Same L p (eval u ∘ a))
    (ha : ∀ i, a i ∈ D) {x : α} (hx : x ∉ D) (b : N) :
    ∃ v : Space α M, Agree L D u v ∧
      Same L (Sum.elim p (fun _ : Unit => b))
        (eval v ∘ Sum.elim a (fun _ : Unit => x)) := by
  classical
  let s := Sum.elim p (fun _ : Unit => b)
  let t := Sum.elim a (fun _ : Unit => x)
  let F := {φ : L.Formula (β ⊕ Unit) // φ.Realize s}
  have aux (A : Finset F) : ∃ v : Space α M, Agree L D u v ∧
      ∀ φ ∈ A, φ.val.Realize (eval v ∘ t) := by
    let ψ := Formula.iInf fun i : ↥A => i.val.val
    have hm : ψ.Realize s := Formula.realize_iInf.mpr fun i => i.val.property
    obtain ⟨y, hy⟩ := h.transfer_exists hm
    let z : α → Power M u := Function.update (eval u) x (y ())
    obtain ⟨v, hv⟩ := Power.present (L := L) u z
    have hz (i) (hi : i ∈ D) : z i = eval u i :=
      Function.update_of_ne (show i ≠ x from fun e => hx (e ▸ hi)) _ _
    refine ⟨v, agree_of_eval hv hz, fun φ hφ => (hv.comp t _).mp ?_⟩
    have he : z ∘ t = Sum.elim (eval u ∘ a) y := by
      funext j
      cases j with
      | inl i => exact hz _ (ha i)
      | inr i => cases i; exact Function.update_self _ _ _
    rw [he]
    exact (Formula.realize_iInf.mp hy) ⟨φ, hφ⟩
  choose f hf hsat using aux
  let z := Ultrafilter.of (atTop : Filter (Finset F))
  refine ⟨z.bind f, Agree.limit _ (Eventually.of_forall hf), Same.of_pos ?_⟩
  intro φ hφ
  rw [Power.limit]
  have ev : ∀ᶠ A : Finset F in z, ({⟨φ, hφ⟩} : Finset F) ⊆ A :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  exact ev.mono fun A hA => hsat A _ (hA (Finset.mem_singleton_self _))

/-- The same construction for a graph, allowing repeated indices. -/
theorem add_corr {g : β → N} {R : β → α → Prop} (h : Corr L g (eval u) R)
    (hr : ∀ i j, R i j → j ∈ D) {x : α} (hx : x ∉ D) (b : β) :
    ∃ v : Space α M, Agree L D u v ∧
      Corr L g (eval v) (fun i j => R i j ∨ i = b ∧ j = x) := by
  let I := {p : β × α // R p.1 p.2}
  let l : I → β := fun z => z.val.1
  let r : I → α := fun z => z.val.2
  obtain ⟨v, hv, hv'⟩ := add_point (h l r (fun i => i.property))
    (fun i => hr _ _ i.property) hx (g b)
  refine ⟨v, hv, fun {ι} a c hac => hv'.of_rel ?_⟩
  intro i
  rcases hac i with hc | ⟨e, e'⟩
  · exact ⟨Sum.inl ⟨(a i, c i), hc⟩, rfl, rfl⟩
  · exact ⟨Sum.inr (), congrArg g e, congrArg (eval v) e'⟩

end Diagram

end

/-! ## Names for a homogeneous extension

Inductively generated names ask for constants, realizations of joint
types with a prescribed marginal, and the two directions of each
prospective automorphism. Every nonconstant name records all its inputs.
-/

section
namespace Diagram

open Power

variable {L : Language.{0, 0}} {M κ : Type}

inductive Name (κ M : Type) : Type
  | const (a : M)
  | fill (p : κ → Name κ M) (q : Space (κ ⊕ κ) M) (i : κ)
  | move (p t : κ → Name κ M) (forward : Bool) (a : Name κ M)

open Name
abbrev Names (κ M : Type) := Set (Name κ M)
abbrev World (κ M : Type) := Space (Name κ M) M

def Ready (D : Names κ M) : Name κ M → Prop
  | .const _ => True
  | .fill p _ _ => ∀ i, p i ∈ D
  | .move p t _ x => (∀ i, p i ∈ D) ∧ (∀ i, t i ∈ D) ∧ x ∈ D

def Closed (D : Names κ M) := ∀ x ∈ D, Ready D x

variable {D E : Names κ M} {x : Name κ M} {u : World κ M}

theorem Ready.mono (h : Ready D x) (hd : D ⊆ E) : Ready E x := by
  cases x with
  | const a => trivial
  | fill p q i => exact fun j => hd (h j)
  | move p t d a => exact ⟨fun j => hd (h.1 j), fun j => hd (h.2.1 j), hd h.2.2⟩

theorem Closed.add (h : Closed D) (hx : Ready D x) : Closed (insert x D) := by
  intro y hy
  rcases Set.mem_insert_iff.mp hy with rfl | hy
  · exact hx.mono (Set.subset_insert _ _)
  · exact (h y hy).mono (Set.subset_insert _ _)

def Seeds (D : Names κ M) (a : M) (y : Name κ M) :=
  y = const a ∧ y ∈ D

def Fill (D : Names κ M) (p : κ → Name κ M) (q : Space (κ ⊕ κ) M) :
    κ ⊕ κ → Name κ M → Prop
  | .inl i, y => y = p i
  | .inr i, y => y = fill p q i ∧ y ∈ D

def Moves (D : Names κ M) (p t : κ → Name κ M) (a b : Name κ M) : Prop :=
  (∃ i, a = p i ∧ b = t i) ∨ (b = move p t true a ∧ b ∈ D) ∨
    (a = move p t false b ∧ a ∈ D)

theorem Moves.in_dom {p t : κ → Name κ M} {a b : Name κ M}
    (h : Moves D p t a b) (hd : Closed D) (hp : ∀ i, p i ∈ D) (ht : ∀ i, t i ∈ D) :
    a ∈ D ∧ b ∈ D := by
  rcases h with ⟨i, rfl, rfl⟩ | ⟨rfl, hb⟩ | ⟨rfl, ha⟩
  · exact ⟨hp i, ht i⟩
  · exact ⟨(hd _ hb).2.2, hb⟩
  · exact ⟨ha, (hd _ ha).2.2⟩

theorem Fill.in_dom {p : κ → Name κ M} {q : Space (κ ⊕ κ) M}
    {i : κ ⊕ κ} {a : Name κ M} (h : Fill D p q i a) (hp : ∀ j, p j ∈ D) : a ∈ D := by
  cases i with
  | inl j => exact (show a = p j from h) ▸ hp j
  | inr j => exact h.2

variable [L.Structure M] [Nonempty M]

def FillOK (L : Language.{0, 0}) {M : Type} [L.Structure M] [Nonempty M]
    (D : Names κ M) (u : World κ M) (p : κ → Name κ M) (q : Space (κ ⊕ κ) M) :=
  Same L (eval q ∘ Sum.inl) (eval u ∘ p) → Corr L (eval q) (eval u) (Fill D p q)

def MoveOK (L : Language.{0, 0}) {M : Type} [L.Structure M] [Nonempty M]
    (D : Names κ M) (u : World κ M) (p t : κ → Name κ M) :=
  Same L (eval u ∘ p) (eval u ∘ t) → Corr L (eval u) (eval u) (Moves D p t)

structure Valid (L : Language.{0, 0}) {M : Type} [L.Structure M] [Nonempty M]
    (D : Names κ M) (u : World κ M) : Prop where
  closed : Closed D
  seed : Corr L id (eval u) (Seeds D)
  fill : ∀ p q, FillOK L D u p q
  shift : ∀ p t, MoveOK L D u p t

theorem fill_vacuous {p : κ → Name κ M} {q : Space (κ ⊕ κ) M}
    (h : ¬ ∃ i, fill p q i ∈ D) : FillOK L D u p q := by
  intro he
  refine Corr.of_same he ?_
  rintro (i|i) a ha
  · exact ⟨i, rfl, (show a = p i from ha).symm⟩
  · exact (h ⟨i, ha.1 ▸ ha.2⟩).elim

theorem shift_vacuous {p t : κ → Name κ M}
    (h : ¬ ∃ d a, move p t d a ∈ D) : MoveOK L D u p t := by
  intro he
  refine Corr.of_same he ?_
  rintro a b (⟨i, rfl, rfl⟩|⟨rfl, hb⟩|⟨rfl, ha⟩)
  · exact ⟨i, rfl, rfl⟩
  · exact (h ⟨_, _, hb⟩).elim
  · exact (h ⟨_, _, ha⟩).elim

theorem Valid.empty : Valid L (∅ : Names κ M) u where
  closed := fun _ h => h.elim
  seed := by
    intro ι a b hab
    have : IsEmpty ι := ⟨fun i => (hab i).2.elim⟩
    obtain ⟨w⟩ := (inferInstance : Nonempty M)
    apply (show Same L (fun _ : ι => w) (tuple u (fun _ (_ : ι) => w)) from ?_).of_rel
    · exact fun i => isEmptyElim i
    intro φ
    rw [los, eventually_const]
  fill _ _ := fill_vacuous (by simp)
  shift _ _ := shift_vacuous (by simp)

end Diagram

end

end
end VC
