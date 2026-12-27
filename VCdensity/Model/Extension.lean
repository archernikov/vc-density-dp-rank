module

public import VCdensity.Model.Diagrams

/-! # Saturated homogeneous extensions -/

namespace VC
@[expose] public section

/-! ## Extending a valid diagram

Only the command at the head of a new name needs attention. An old
command with any output already present has all its parameters in the
old domain. Its activation condition therefore has the same truth value.
-/

section
namespace Diagram
open FirstOrder FirstOrder.Language Filter

open Power Name

variable {L : Language.{0, 0}} {M κ : Type} [L.Structure M] [Nonempty M] {D : Names κ M}
    {u v : World κ M} {x : Name κ M}

theorem Valid.more (h : Valid L D u) (ha : Agree L D u v) (hx : Ready D x)
    (hs : ∀ a, x = const a → Corr L id (eval v) (Seeds (insert x D)))
    (hf : ∀ p q i, x = Name.fill p q i → FillOK L (insert x D) v p q)
    (hm : ∀ p t d a, x = move p t d a → MoveOK L (insert x D) v p t) :
    Valid L (insert x D) v where
  closed := h.closed.add hx
  seed := by
    by_cases hc : ∃ a, x = const a
    · obtain ⟨a, e⟩ := hc
      exact hs a e
    apply Corr.mono (ha.corr h.seed (fun _ _ h' => h'.2))
    rintro a y ⟨rfl, hy⟩
    exact ⟨rfl, (Set.mem_insert_iff.mp hy).resolve_left fun e => hc ⟨a, e.symm⟩⟩
  fill p q := by
    by_cases hc : ∃ i, x = Name.fill p q i
    · obtain ⟨i, e⟩ := hc
      exact hf p q i e
    have hh (i) (hi : Name.fill p q i ∈ insert x D) : Name.fill p q i ∈ D :=
      (Set.mem_insert_iff.mp hi).resolve_left fun e => hc ⟨i, e.symm⟩
    by_cases ho : ∃ i, Name.fill p q i ∈ insert x D
    · obtain ⟨i, hi⟩ := ho
      have hp : ∀ j, p j ∈ D := h.closed _ (hh i hi)
      intro he
      apply Corr.mono (ha.corr (h.fill p q (he.trans (ha p hp).symm))
        (fun _ _ hz => hz.in_dom hp))
      rintro (j|j) b hb
      · exact hb
      · exact ⟨hb.1, by rw [hb.1]; exact hh _ (hb.1 ▸ hb.2)⟩
    exact fill_vacuous ho
  shift p t := by
    by_cases hc : ∃ d a, x = move p t d a
    · obtain ⟨d, a, e⟩ := hc
      exact hm p t d a e
    have hh (d a) (hi : move p t d a ∈ insert x D) : move p t d a ∈ D :=
      (Set.mem_insert_iff.mp hi).resolve_left fun e => hc ⟨d, a, e.symm⟩
    by_cases ho : ∃ d a, move p t d a ∈ insert x D
    · obtain ⟨d, a, hi⟩ := ho
      have hp : ∀ j, p j ∈ D := (h.closed _ (hh d a hi)).1
      have ht : ∀ j, t j ∈ D := (h.closed _ (hh d a hi)).2.1
      intro he
      have e := (ha p hp).trans (he.trans (ha t ht).symm)
      apply Corr.mono (ha.both (h.shift p t e) (fun _ _ hz => hz.in_dom h.closed hp ht))
      rintro b c (hz|⟨rfl, hc'⟩|⟨rfl, hb'⟩)
      · exact Or.inl hz
      · exact Or.inr (.inl ⟨rfl, hh _ _ hc'⟩)
      · exact Or.inr (.inr ⟨rfl, hh _ _ hb'⟩)
    exact shift_vacuous ho

theorem Valid.addConst (h : Valid L D u) {a : M} (hx : const a ∉ D) :
    ∃ v : World κ M, Agree L D u v ∧ Valid L (insert (const a) D) v := by
  obtain ⟨v, hv, hc⟩ := add_corr h.seed (fun _ _ hz => hz.2) hx a
  refine ⟨v, hv, h.more hv (x := const a) trivial (fun _ _ => hc.mono ?_)
    (by simp) (by simp)⟩
  rintro b y ⟨rfl, hy⟩
  rcases Set.mem_insert_iff.mp hy with e|e
  · exact .inr ⟨(Name.const.inj e), e⟩
  exact .inl ⟨rfl, e⟩

theorem Valid.addFill (h : Valid L D u) {p : κ → Name κ M} {q : Space (κ ⊕ κ) M}
    {i : κ} (hx : Name.fill p q i ∉ D) (hp : ∀ j, p j ∈ D) :
    ∃ v : World κ M, Agree L D u v ∧ Valid L (insert (Name.fill p q i) D) v := by
  suffices ∃ v : World κ M, Agree L D u v ∧ FillOK L (insert (Name.fill p q i) D) v p q by
    obtain ⟨v, hv, hc⟩ := this
    refine ⟨v, hv, h.more hv hp (by simp) ?_ (by simp)⟩
    rintro p' q' i' e
    cases e
    exact hc
  by_cases he : Same L (eval q ∘ Sum.inl) (eval u ∘ p)
  · obtain ⟨v, hv, hc⟩ := add_corr (h.fill p q he) (fun _ _ hz => hz.in_dom hp) hx (Sum.inr i)
    refine ⟨v, hv, fun _ => hc.mono ?_⟩
    rintro (j|j) y hy
    · exact .inl hy
    rcases Set.mem_insert_iff.mp hy.2 with e|e
    · exact .inr ⟨congrArg Sum.inr (Name.fill.inj (hy.1.symm.trans e)).2.2, e⟩
    exact .inl ⟨hy.1, e⟩
  exact ⟨u, Agree.refl, fun e => (he e).elim⟩

theorem Valid.forward (h : Valid L D u) {p t : κ → Name κ M} {a : Name κ M}
    (hx : move p t true a ∉ D) (hr : Ready D (move p t true a)) :
    ∃ v : World κ M, Agree L D u v ∧ MoveOK L (insert (move p t true a) D) v p t := by
  by_cases he : Same L (eval u ∘ p) (eval u ∘ t)
  · have hd := fun b c (h' : Moves D p t b c) => h'.in_dom h.closed hr.1 hr.2.1
    obtain ⟨v, hv, hc⟩ := add_corr (h.shift p t he) (fun b c hz => (hd b c hz).2) hx a
    refine ⟨v, hv, fun _ => ?_⟩
    have hh : Corr L (eval v) (eval v)
        (fun b c => Moves D p t b c ∨ b = a ∧ c = move p t true a) := by
      intro ι b c hbc
      refine (hv b ?_).symm.trans (hc b c hbc)
      intro i
      rcases hbc i with hz|⟨e, _⟩
      · exact (hd _ _ hz).1
      · exact e.symm ▸ hr.2.2
    apply hh.mono
    rintro b c (hz|⟨rfl, hy⟩|⟨rfl, hy⟩)
    · exact .inl (.inl hz)
    · rcases Set.mem_insert_iff.mp hy with e|e
      · exact .inr ⟨(Name.move.inj e).2.2.2, e⟩
      · exact .inl (.inr (.inl ⟨rfl, e⟩))
    · exact .inl (.inr (.inr ⟨rfl, (Set.mem_insert_iff.mp hy).resolve_left (by simp)⟩))
  exact ⟨u, Agree.refl, fun e => (he e).elim⟩

theorem Valid.backward (h : Valid L D u) {p t : κ → Name κ M} {a : Name κ M}
    (hx : move p t false a ∉ D) (hr : Ready D (move p t false a)) :
    ∃ v : World κ M, Agree L D u v ∧ MoveOK L (insert (move p t false a) D) v p t := by
  by_cases he : Same L (eval u ∘ p) (eval u ∘ t)
  · have hd := fun b c (h' : Moves D p t b c) => h'.in_dom h.closed hr.1 hr.2.1
    obtain ⟨v, hv, hc⟩ := add_corr (Corr.symm (h.shift p t he)) (fun b c hz => (hd c b hz).1) hx a
    refine ⟨v, hv, fun _ => ?_⟩
    have hh : Corr L (eval v) (eval v)
        (fun b c => Moves D p t b c ∨ c = a ∧ b = move p t false a) := by
      intro ι b c hbc
      refine (hc c b hbc).symm.trans (hv c ?_)
      intro i
      rcases hbc i with hz|⟨e, _⟩
      · exact (hd _ _ hz).2
      · exact e.symm ▸ hr.2.2
    apply hh.mono
    rintro b c (hz|⟨rfl, hy⟩|⟨rfl, hy⟩)
    · exact .inl (.inl hz)
    · exact .inl (.inr (.inl ⟨rfl, (Set.mem_insert_iff.mp hy).resolve_left (by simp)⟩))
    · rcases Set.mem_insert_iff.mp hy with e|e
      · exact .inr ⟨(Name.move.inj e).2.2.2, e⟩
      · exact .inl (.inr (.inr ⟨rfl, e⟩))
  exact ⟨u, Agree.refl, fun e => (he e).elim⟩

theorem Valid.extend (h : Valid L D u) (hx : x ∉ D) (hr : Ready D x) :
    ∃ v : World κ M, Agree L D u v ∧ Valid L (insert x D) v := by
  cases x with
  | const a => exact h.addConst hx
  | fill p q i => exact h.addFill hx hr
  | move p t d a =>
    have hc : ∃ v : World κ M, Agree L D u v ∧ MoveOK L (insert (move p t d a) D) v p t :=
      by cases d; exact h.backward hx hr; exact h.forward hx hr
    obtain ⟨v, hv, hc⟩ := hc
    refine ⟨v, hv, h.more hv hr (by simp) (by simp) ?_⟩
    rintro p' t' d' a' e
    cases e
    exact hc

end Diagram

end

/-! ## The complete diagram

Take a limit along the tail filter of a chain. The argument works
for tuples of any small cardinality κ. Having even one output at
some stage guarantees that all the parameters of its command were
present together there.
-/

section
namespace Diagram
open FirstOrder FirstOrder.Language Filter

open Power Name

variable {L : Language.{0, 0}} {M κ : Type} [L.Structure M] [Nonempty M] {D : Names κ M}
    {u v : World κ M} {x : Name κ M}

structure State (L : Language.{0, 0}) (κ M : Type) [L.Structure M] [Nonempty M] where
  dom : Names κ M
  rep : World κ M
  ok : Valid L dom rep

namespace State
instance : Preorder (State L κ M) where
  le s t := s.dom ⊆ t.dom ∧ Agree L s.dom s.rep t.rep
  le_refl _ := ⟨Set.Subset.rfl, Agree.refl⟩
  le_trans _ _ _ h g := ⟨h.1.trans g.1, Agree.trans h.2 (Agree.mono g.2 h.1)⟩

instance : Nonempty (State L κ M) := by
  classical
  have h : Nonempty (Name κ M → M) := inferInstance
  exact ⟨⟨∅, Ultrafilter.of ⊤, Valid.empty⟩⟩

theorem of_approx {ι : Type} (s : ι → State L κ M) (f : Filter ι) [f.NeBot]
    (ha : ∀ i, Agree L (s i).dom (s i).rep v)
    (hsub : ∀ i, (s i).dom ⊆ D)
    (he : ∀ a ∈ D, ∀ᶠ i in f, a ∈ (s i).dom) :
    Valid L D v where
  closed := by
    intro a h
    obtain ⟨i, hi⟩ := (he a h).exists
    exact ((s i).ok.closed _ hi).mono (hsub i)
  seed := by
    apply Corr.of_fin
    intro n a b hb
    obtain ⟨i, hi⟩ := (eventually_all.mpr (fun j => he (b j) (hb j).2)).exists
    exact ((s i).ok.seed a b (fun j => ⟨(hb j).1, hi j⟩)).trans (ha i b hi)
  fill p q := by
    by_cases h : ∃ j, Name.fill p q j ∈ D
    · obtain ⟨j, hj⟩ := h
      intro ht
      apply Corr.of_fin
      intro n a b hb
      obtain ⟨k, hk⟩ := (he _ hj).exists
      have hp : ∀ l, p l ∈ D := fun l => hsub k ((s k).ok.closed _ hk l)
      obtain ⟨i, hi, hi'⟩ := ((he _ hj).and (eventually_all.mpr
        (fun l => he (b l) ((hb l).in_dom hp)))).exists
      have hp' : ∀ l, p l ∈ (s i).dom := (s i).ok.closed _ hi
      refine ((s i).ok.fill p q (ht.trans (ha i p hp').symm) a b ?_).trans (ha i b hi')
      intro l
      have hz := hb l
      cases e : a l with
      | inl z => rw [e] at hz; exact hz
      | inr z => rw [e] at hz; exact ⟨hz.1, hi' l⟩
    exact fill_vacuous h
  shift p t := by
    by_cases h : ∃ d a, move p t d a ∈ D
    · obtain ⟨d, c, hc⟩ := h
      intro ht
      apply Corr.of_fin
      intro n a b hb
      obtain ⟨k, hk⟩ := (he _ hc).exists
      have hp := (s k).ok.closed _ hk
      have hD : Closed D := by
        intro z hz
        obtain ⟨i, hi⟩ := (he z hz).exists
        exact ((s i).ok.closed _ hi).mono (hsub i)
      have hd (l) := (hb l).in_dom hD (fun j => hsub k (hp.1 j)) (fun j => hsub k (hp.2.1 j))
      obtain ⟨i, hi, h₁, h₂⟩ := ((he _ hc).and ((eventually_all.mpr
        (fun l => he (a l) (hd l).1)).and (eventually_all.mpr
          (fun l => he (b l) (hd l).2)))).exists
      have hg := (s i).ok.closed _ hi
      have hrel := (ha i p hg.1).trans (ht.trans (ha i t hg.2.1).symm)
      refine (ha i a h₁).symm.trans (((s i).ok.shift p t hrel a b ?_).trans (ha i b h₂))
      intro l
      rcases hb l with h'|h'|h'
      · exact .inl h'
      · exact .inr (.inl ⟨h'.1, h₂ l⟩)
      · exact .inr (.inr ⟨h'.1, h₁ l⟩)
    exact shift_vacuous h

theorem bounded (C : Set (State L κ M)) (hc : IsChain (· ≤ ·) C) (hne : C.Nonempty) :
    BddAbove C := by
  classical
  have : Nonempty ↥C := hne.to_subtype
  have : IsDirectedOrder ↥C := ⟨hc.directedOn.directed_val⟩
  let f := Ultrafilter.of (atTop : Filter ↥C)
  let v := f.bind (fun s => s.val.rep)
  let D := ⋃ s : ↥C, s.val.dom
  have ha (s : ↥C) : Agree L s.val.dom s.val.rep v := by
    apply Agree.limit (f := fun t : ↥C => t.val.rep)
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    exact (eventually_ge_atTop s).mono (fun _ h => h.2)
  have hs (s : ↥C) : s.val.dom ⊆ D := Set.subset_iUnion (fun s : ↥C => s.val.dom) s
  have he (a) (ha : a ∈ D) : ∀ᶠ t : ↥C in atTop, a ∈ t.val.dom := by
    obtain ⟨s, h⟩ := Set.mem_iUnion.mp ha
    exact (eventually_ge_atTop s).mono fun _ ht => ht.1 h
  exact ⟨⟨D, v, of_approx Subtype.val atTop ha hs he⟩, fun s hs' =>
    ⟨hs ⟨s, hs'⟩, ha ⟨s, hs'⟩⟩⟩

theorem total (s : State L κ M) (h : IsMax s) : s.dom = Set.univ := by
  have add (x) (hx : Ready s.dom x) : x ∈ s.dom := by
    by_contra hn
    obtain ⟨v, hv, hv'⟩ := s.ok.extend hn hx
    let t : State L κ M := ⟨insert x s.dom, v, hv'⟩
    have hle : s ≤ t := ⟨Set.subset_insert _ _, hv⟩
    exact hn ((h hle).1 (Set.mem_insert _ _))
  apply Set.eq_univ_of_forall
  intro x
  induction x with
  | const a => exact add _ trivial
  | fill p q i ih => exact add _ ih
  | move p t d a ihp iht iha => exact add _ ⟨ihp, iht, iha⟩

end State

theorem complete (L : Language.{0, 0}) (κ M : Type) [L.Structure M] [Nonempty M] :
    ∃ u : World κ M, Valid L Set.univ u := by
  obtain ⟨s, h⟩ := zorn_le_nonempty (State.bounded (L := L) (κ := κ) (M := M))
  exact ⟨s.rep, (s.total h) ▸ s.ok⟩

end Diagram

end

/-! ## Saturation of the structure of names

We state saturation as the existence of ultrafilter limits of types.
Only the size of the parameter tuple and of the tuple to be realized
is bounded. The index set of the filter is arbitrary.
-/

section

open FirstOrder FirstOrder.Language Filter Cardinal

open Power

variable {L : Language.{0, 0}} {M N κ α β ι : Type} [L.Structure M] [L.Structure N]

def RealizesLimits (L : Language.{0, 0}) (κ M : Type) [L.Structure M] : Prop :=
  ∀ {α β ι : Type}, #α ≤ #κ → #β ≤ #κ → ∀ (p : α → M) (w : Ultrafilter ι) (x : ι → β → M),
    ∃ y : β → M, ∀ φ : L.Formula (α ⊕ β),
      φ.Realize (Sum.elim p y) ↔ ∀ᶠ i in w, φ.Realize (Sum.elim p (x i))

def Homogeneous (L : Language.{0, 0}) (κ M : Type) [L.Structure M] : Prop :=
  ∀ {α : Type}, #α ≤ #κ → ∀ p q : α → M, Same L p q → ∃ f : M ≃[L] M, f ∘ p = q

structure Large (L : Language.{0, 0}) (κ M : Type) [L.Structure M] : Prop where
  sat : RealizesLimits L κ M
  hom : Homogeneous L κ M

theorem Same.elem (f : M → N) (h : Same L id f) : ∃ e : M ↪ₑ[L] N, ⇑e = f :=
  ⟨⟨f, fun {_} φ x => (h.comp x φ).symm⟩, rfl⟩

theorem Same.elem_iff (f : M → N) :
    Same L id f ↔ ∃ e : M ↪ₑ[L] N, ⇑e = f := by
  refine ⟨elem f, ?_⟩
  rintro ⟨e, rfl⟩
  exact Same.map e id

theorem Same.aut (f : M → N) (h : Same L id f) (hs : Function.Surjective f) :
    ∃ e : M ≃[L] N, ⇑e = f := by
  obtain ⟨e, rfl⟩ := Same.elem f h
  exact ⟨⟨_root_.Equiv.ofBijective e ⟨e.injective, hs⟩,
    fun {_} g x => e.toEmbedding.map_fun g x, fun {_} r x => e.toEmbedding.map_rel r x⟩, rfl⟩

theorem Same.equiv (f : M ≃[L] N) (p : α → M) : Same L p (f ∘ p) :=
  Same.map f.toElementaryEmbedding p

theorem comp_elim {γ : Type} (f : M → γ) (p : α → M) (q : β → M) :
    f ∘ Sum.elim p q = Sum.elim (f ∘ p) (f ∘ q) := by
  funext i
  cases i <;> rfl

theorem Same.map_elim (e : M ↪ₑ[L] N) (p : α → M) (q : β → M) :
    Same L (Sum.elim p q) (Sum.elim (e ∘ p) (e ∘ q)) :=
  comp_elim e p q ▸ Same.map e (Sum.elim p q)

namespace Diagram
open Name

variable [Nonempty M] {u : World κ M}

theorem present_limit (w : Ultrafilter ι) (x : ι → α → Power M u) :
    ∃ v : Space α M, ∀ φ : L.Formula α, φ.Realize (eval v) ↔ ∀ᶠ i in w, φ.Realize (x i) := by
  choose f hf using fun i => Power.present (L := L) u (x i)
  refine ⟨w.bind f, fun φ => (Power.limit w f id φ).trans ?_⟩
  exact eventually_congr (Eventually.of_forall fun i => (hf i φ).symm)

theorem Valid.locate (h : Valid L Set.univ u) (p : κ → Name κ M)
    (w : Ultrafilter ι) (x : ι → κ → Power M u) :
    ∃ y : κ → Name κ M, ∀ φ : L.Formula (κ ⊕ κ),
      φ.Realize (Sum.elim (eval u ∘ p) (eval u ∘ y)) ↔
      ∀ᶠ i in w, φ.Realize (Sum.elim (eval u ∘ p) (x i)) := by
  obtain ⟨q, hq⟩ := present_limit (L := L) w (fun i => Sum.elim (eval u ∘ p) (x i))
  have he : Same L (eval q ∘ Sum.inl) (eval u ∘ p) := by
    intro φ
    simpa only [Formula.realize_relabel, Sum.elim_comp_inl, eventually_const] using
      hq (φ.relabel (Sum.inl : κ → κ ⊕ κ))
  have hs := h.fill p q he id (Sum.elim p (Name.fill p q))
    (fun i => by cases i with
                 | inl => rfl
                 | inr => exact ⟨rfl, Set.mem_univ _⟩)
  rw [Function.comp_id, comp_elim] at hs
  exact ⟨Name.fill p q, fun φ => (hs φ).symm.trans (hq φ)⟩

theorem Valid.realize (h : Valid L Set.univ u) (hα : #α ≤ #κ) (hβ : #β ≤ #κ)
    (p : α → Name κ M) (w : Ultrafilter ι) (x : ι → β → Power M u) :
    ∃ y : β → Name κ M, ∀ φ : L.Formula (α ⊕ β),
      φ.Realize (Sum.elim (eval u ∘ p) (eval u ∘ y)) ↔
      ∀ᶠ i in w, φ.Realize (Sum.elim (eval u ∘ p) (x i)) := by
  classical
  obtain ⟨a⟩ := (Cardinal.le_def _ _).mp hα
  obtain ⟨b⟩ := (Cardinal.le_def _ _).mp hβ
  obtain ⟨m⟩ := (inferInstance : Nonempty M)
  let p' := Function.extend a p (fun _ => const m)
  let x' (i) := Function.extend b (x i) (fun _ => eval u (const m))
  obtain ⟨y, hy⟩ := h.locate p' w x'
  refine ⟨y ∘ b, fun φ => ?_⟩
  simpa only [Formula.realize_relabel, Sum.elim_comp_map, Function.comp_assoc, p', x',
    Function.extend_comp a.injective, Function.extend_comp b.injective] using
    hy (φ.relabel (Sum.map a b))

variable [Infinite κ]

theorem Valid.closed_image (h : Valid L Set.univ u) :
    WitnessClosed L (Set.range (eval u)) := by
  intro n φ p hp a ha
  choose b hb using hp
  have he : eval u ∘ b = p := funext hb
  subst p
  obtain ⟨y, hy⟩ := h.realize (mk_le_aleph0.trans (aleph0_le_mk _))
    (mk_le_aleph0.trans (aleph0_le_mk _)) b (pure ()) (fun _ (_ : Unit) => a)
  refine ⟨_, ⟨y (), rfl⟩, ?_⟩
  have hy' := (hy φ).mpr (Eventually.of_forall fun _ => ha)
  rwa [show eval u ∘ y = (fun _ : Unit => eval u (y ())) by rfl] at hy'

noncomputable def Valid.model (h : Valid L Set.univ u) : L.ElementarySubstructure (Power M u) :=
  h.closed_image.toElementary

noncomputable def Valid.point (h : Valid L Set.univ u) (x : Name κ M) : h.model :=
  ⟨eval u x, ⟨x, rfl⟩⟩

theorem Valid.onto (h : Valid L Set.univ u) : Function.Surjective h.point := by
  rintro ⟨a, x, rfl⟩
  exact ⟨x, rfl⟩

theorem Valid.seed_embedding (h : Valid L Set.univ u) : Nonempty (M ↪ₑ[L] h.model) := by
  have he : Same L id (h.point ∘ const) :=
    (h.seed id const (fun _ => ⟨rfl, Set.mem_univ _⟩)).trans
      (Same.map h.model.subtype (h.point ∘ const)).symm
  exact ⟨(Same.elem _ he).choose⟩

theorem Valid.sat (h : Valid L Set.univ u) : RealizesLimits L κ h.model := by
  intro α β ι hα hβ p w x
  choose b hb using fun i => h.onto (p i)
  have he : h.point ∘ b = p := funext hb
  subst p
  obtain ⟨y, hy⟩ := h.realize hα hβ b w (fun i => h.model.subtype ∘ x i)
  refine ⟨h.point ∘ y, fun φ => (Same.map_elim h.model.subtype _ _ φ).trans ((hy φ).trans ?_)⟩
  exact eventually_congr (Eventually.of_forall fun i =>
    (Same.map_elim h.model.subtype (h.point ∘ b) (x i) φ).symm)

end Diagram

end

/-! ## Existence of a saturated homogeneous extension

Extending elementary correspondences in both directions makes them
graphs of automorphisms on the structure of names.
-/

section

open FirstOrder FirstOrder.Language Filter Cardinal

open Power

variable {L : Language.{0, 0}} {M N κ α β : Type} [L.Structure M] [L.Structure N]

theorem Corr.single {p : α → M} {q : β → N} {R : α → β → Prop}
    (h : Corr L p q R) {a b : α} {c d : β} (hac : R a c) (hbd : R b d) :
    p a = p b ↔ q c = q d :=
  (h (fun i : Bool => if i then a else b) (fun i : Bool => if i then c else d)
    (fun i => by cases i; exact hbd; exact hac)).eq_iff true false

theorem Corr.iso {p : α → M} {q : β → N} {R : α → β → Prop}
    (h : Corr L p q R) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hf : ∀ a, ∃ b, R a b) (hg : ∀ b, ∃ a, R a b) :
    ∃ e : M ≃[L] N, ∀ a b, R a b → e (p a) = q b := by
  choose a ha using hp
  choose b hb using fun i => hf (a i)
  have he : Same L id (q ∘ b) := by
    rw [← show p ∘ a = id from funext ha]
    exact h a b hb
  have hmap (x y) (hxy : R x y) : (q ∘ b) (p x) = q y :=
    (h.single (hb (p x)) hxy).mp (ha _)
  have hsur : Function.Surjective (q ∘ b) := by
    intro z
    obtain ⟨y, rfl⟩ := hq z
    obtain ⟨x, hx⟩ := hg y
    exact ⟨p x, hmap x y hx⟩
  obtain ⟨e, he⟩ := Same.aut _ he hsur
  exact ⟨e, by rw [he]; exact hmap⟩

theorem Homogeneous.of_index (h : ∀ p q : κ → M, Same L p q → ∃ f : M ≃[L] M, f ∘ p = q) :
    Homogeneous L κ M := by
  classical
  intro α hα p q hpq
  cases isEmpty_or_nonempty α with
  | inl he => exact ⟨Language.Equiv.refl _ _, Subsingleton.elim _ _⟩
  | inr he =>
    obtain ⟨a⟩ := (Cardinal.le_def _ _).mp hα
    let g := Function.invFun a
    obtain ⟨f, hf⟩ := h _ _ (hpq.comp g)
    have hg : g ∘ a = id := funext (Function.leftInverse_invFun a.injective)
    refine ⟨f, ?_⟩
    simpa only [Function.comp_assoc, hg, Function.comp_id] using congrArg (fun t => t ∘ a) hf

namespace Diagram
open Name
variable [Nonempty M] [Infinite κ] {u : World κ M}

theorem Valid.hom (h : Valid L Set.univ u) : Homogeneous L κ h.model := by
  apply Homogeneous.of_index
  intro p q he
  choose a ha using fun i => h.onto (p i)
  choose b hb using fun i => h.onto (q i)
  have ea : h.point ∘ a = p := funext ha
  have eb : h.point ∘ b = q := funext hb
  subst p q
  have he' : Same L (eval u ∘ a) (eval u ∘ b) :=
    (Same.map h.model.subtype _).symm.trans (he.trans (Same.map h.model.subtype _))
  have hc : Corr L h.point h.point (Moves Set.univ a b) :=
    fun x y hxy => (Same.map h.model.subtype (h.point ∘ x)).trans
      ((h.shift a b he' x y hxy).trans (Same.map h.model.subtype (h.point ∘ y)).symm)
  obtain ⟨e, he⟩ := hc.iso h.onto h.onto
    (fun x => ⟨move a b true x, .inr (.inl ⟨rfl, Set.mem_univ _⟩)⟩)
    (fun y => ⟨move a b false y, .inr (.inr ⟨rfl, Set.mem_univ _⟩)⟩)
  exact ⟨e, funext fun i => he _ _ (.inl ⟨i, rfl, rfl⟩)⟩

end Diagram

theorem large_extension (L : Language.{0, 0}) (M κ : Type) [L.Structure M]
    [Nonempty M] [Infinite κ] :
    ∃ (N : Type) (_ : L.Structure N) (_ : Nonempty N), Nonempty (M ↪ₑ[L] N) ∧ Large L κ N := by
  obtain ⟨u, h⟩ := Diagram.complete L κ M
  obtain ⟨e⟩ := h.seed_embedding
  exact ⟨h.model, inferInstance, Nonempty.map e inferInstance, ⟨e⟩, h.sat, h.hom⟩

end

end
end VC
