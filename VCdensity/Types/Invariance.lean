module

public import VCdensity.Model.Parameters

/-! # Invariant extensions and products -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## Invariance and genericity as statements about partial maps

Here M is a countably saturated model in a homogeneous extension.
`Based A a t` means that the type of a over M, t does not split over A.
`Co a t` allows the coordinates of t to be brought into M, preserving
a and arbitrarily many countable parameters from M.

For invariant a the two tests for genericity over t agree. In particular
one can check genericity over *any* countable invariance base of a.
-/

section
variable {L : Language.{0, 0}} {Ω : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a b c t u : Pack Ω}
    {M : Home L Ω} {A B : Pack Ω}

namespace Home

def Based (M : Home L Ω) (A a t : Pack Ω) : Prop :=
  ∀ (f : Ω ≃[L] Ω), Fix f A → ∀ b : Pack Ω, M.Over t b → M.Over t (f • b) →
    ∃ g : Ω ≃[L] Ω, Fix g a ∧ Set.EqOn g f (b : Set Ω)

def Inv (M : Home L Ω) (a : Pack Ω) := ∃ A, M.In A ∧ M.Based A a ⊥

def Co (M : Home L Ω) (a t : Pack Ω) : Prop :=
  ∀ A, M.In A → ∃ f : Ω ≃[L] Ω, Fix f A ∧ Fix f a ∧ M.In (f • t)

structure Free (M : Home L Ω) (a t : Pack Ω) : Prop where
  inv : M.Inv a
  co : M.Co a t

theorem Based.mono (h : M.Based A a t) (hB : A ≤ B) (hb : b ≤ a) (hu : u ≤ t) :
    M.Based B b u := by
  intro f hf c hc hc'
  obtain ⟨g, hg, he⟩ := h f (hf.le hB) c (hc.left hu) (hc'.left hu)
  exact ⟨g, hg.le hb, he⟩

theorem Based.base (h : M.Based A a t) (hB : A ≤ B) : M.Based B a t :=
  h.mono hB le_rfl le_rfl

theorem Based.left (h : M.Based A a t) (hb : b ≤ a) : M.Based A b t :=
  h.mono le_rfl hb le_rfl

theorem Based.right (h : M.Based A a t) (hu : u ≤ t) : M.Based A a u :=
  h.mono le_rfl le_rfl hu

theorem Based.lift (h : M.Based A a t) (hA : M.In A) (hf : Fix f A)
    (hb : M.Over t b) (hb' : M.Over t (f • b)) :
    ∃ g : Ω ≃[L] Ω, Fix g A ∧ Fix g a ∧ Set.EqOn g f (b : Set Ω) := by
  obtain ⟨g, hg, he⟩ := h f hf (A ⊔ b) ((hA.over t).sup hb) (by
    rw [Pack.act_sup, hf.act]
    exact (hA.over t).sup hb')
  exact ⟨g, fun x hx => (he (show x ∈ A ⊔ b from .inl hx)).trans (hf x hx), hg,
    fun x hx => he (show x ∈ A ⊔ b from .inr hx)⟩

theorem Based.co (h : M.Based A a t) (hA : M.In A) : M.Co a t := by
  intro B hB
  obtain ⟨f, hf, hi⟩ := realize (hA.sup hB) t
  obtain ⟨g, hg, he⟩ := h f (hf.le le_sup_left) (B ⊔ t) ((hB.over _).sup (M.over t)) (by
    rw [Pack.act_sup, (hf.le le_sup_right).act]
    exact (hB.sup hi).over _)
  refine ⟨g, fun x hx => (he (show x ∈ B ⊔ t from .inl hx)).trans (hf _ (.inr hx)), hg, ?_⟩
  rw [Fix.agree (a := t) (show Set.EqOn g f (t : Set Ω) from
    fun x hx => he (show x ∈ B ⊔ t from .inr hx))]
  exact hi

theorem Based.free (h : M.Based A a t) (hA : M.In A) : M.Free a t :=
  ⟨⟨A, hA, h.right bot_le⟩, h.co hA⟩

theorem Co.mono (h : M.Co a t) (hb : b ≤ a) (hu : u ≤ t) : M.Co b u := by
  intro A hA
  obtain ⟨f, hf, hg, hi⟩ := h _ hA
  exact ⟨f, hf, hg.le hb, hi.mono (Pack.act_le hu f)⟩

theorem Co.left (h : M.Co a t) (hb : b ≤ a) : M.Co b t := h.mono hb le_rfl
theorem Co.right (h : M.Co a t) (hu : u ≤ t) : M.Co a u := h.mono le_rfl hu

theorem co_bot (M : Home L Ω) (a : Pack Ω) : M.Co a ⊥ := by
  intro A _
  exact ⟨_, Fix.refl L _, Fix.refl L _, by simpa only [Pack.act_bot] using M.in_bot⟩

theorem bot_co (M : Home L Ω) (a : Pack Ω) : M.Co ⊥ a := by
  intro A hA
  obtain ⟨f, hf, hi⟩ := realize hA a
  exact ⟨f, hf, hf.le bot_le, hi⟩

theorem Inv.mono (h : M.Inv a) (hb : b ≤ a) : M.Inv b := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨A, hA, h.left hb⟩

theorem In.free (h : M.In a) (t : Pack Ω) : M.Free a t :=
  Based.free (A := a) (fun f hf _ _ _ => ⟨f, hf, fun _ _ => rfl⟩) h

theorem bot_free (M : Home L Ω) (t : Pack Ω) : M.Free ⊥ t := M.in_bot.free t
theorem bot_inv (M : Home L Ω) : M.Inv ⊥ := (M.bot_free ⊥).inv
theorem Inv.free_bot (h : M.Inv a) : M.Free a ⊥ := ⟨h, M.co_bot _⟩

theorem Free.mono (h : M.Free a t) (hb : b ≤ a) (hu : u ≤ t) : M.Free b u :=
  ⟨h.inv.mono hb, h.co.mono hb hu⟩
theorem Free.left (h : M.Free a t) (hb : b ≤ a) : M.Free b t := h.mono hb le_rfl
theorem Free.right (h : M.Free a t) (hu : u ≤ t) : M.Free a u := h.mono le_rfl hu

theorem Over.into (h : M.Over t b) (hf : Fix f (b.sub M.dom : Pack Ω)) (hi : M.In (f • t)) :
    M.In (f • b) := by
  apply In.mono _ (Pack.act_le h.le f)
  rw [Pack.act_sup, hf.act]
  exact (M.in_sub _).sup hi

/-- Conjugate the partial map by one simultaneous realization of t in M. -/
theorem Co.based (h : M.Co a t) (hA : M.In A) (ha : M.Based A a ⊥) :
    M.Based A a t := by
  intro f hf b hb hb'
  obtain ⟨g, hg, hga, hi⟩ := h _ (hA.sup ((M.in_sub b).sup (M.in_sub (f • b))))
  have h₀ := hg.le le_sup_left
  have h₁ := hg.le (le_sup_of_le_right le_sup_left)
  have h₂ := hg.le (le_sup_of_le_right le_sup_right)
  let k := g.comp (f.comp g.symm)
  have hk : Fix k A := h₀.symm.trans (hf.trans h₀)
  obtain ⟨l, hl, he⟩ := ha k hk (g • b) ((hb.into h₁ hi).over _) (by
    simp only [k, Pack.act_trans, Pack.act_symm]
    exact (hb'.into h₂ hi).over _)
  refine ⟨g.symm.comp (l.comp g), hga.trans (hl.trans hga.symm), ?_⟩
  intro x hx
  have e : l (g x) = k (g x) := he ⟨x, hx, rfl⟩
  simp [e, k]

theorem Free.based (h : M.Free a t) (hA : M.In A) (ha : M.Based A a ⊥) :
    M.Based A a t := h.co.based hA ha

theorem Free.base (h : M.Free a t) : ∃ A, M.In A ∧ M.Based A a t := by
  obtain ⟨A, hA, hb⟩ := h.inv
  exact ⟨A, hA, h.based hA hb⟩

/-- The order in a product. First draw a over t, then b over t, a. -/
theorem Based.product (h : M.Based A a t) (h' : M.Based A b (t ⊔ a)) (hA : M.In A) :
    M.Based A (a ⊔ b) t := by
  intro f hf c hc hc'
  obtain ⟨g, hg, hga, he⟩ := h.lift hA hf hc hc'
  obtain ⟨j, hj, he'⟩ := h' g hg (c ⊔ a)
    ((hc.left le_sup_left).sup ((M.over _).left le_sup_right)) (by
      rw [Pack.act_sup, hga.act, Fix.agree he]
      exact (hc'.left le_sup_left).sup ((M.over _).left le_sup_right))
  refine ⟨j, Fix.sup ?_ hj, fun x hx => (he' (show x ∈ c ⊔ a from .inl hx)).trans (he hx)⟩
  exact fun x hx => (he' (show x ∈ c ⊔ a from .inr hx)).trans (hga x hx)

theorem Free.product (h : M.Free a t) (h' : M.Free b (t ⊔ a)) : M.Free (a ⊔ b) t := by
  obtain ⟨A, hA, ha⟩ := h.base
  obtain ⟨B, hB, hb⟩ := h'.base
  exact ((ha.base le_sup_left).product (hb.base le_sup_right) (hA.sup hB)).free (hA.sup hB)

theorem Inv.product (h : M.Inv a) (h' : M.Free b a) : M.Inv (a ⊔ b) :=
  (h.free_bot.product (h'.right (sup_le bot_le le_rfl))).inv

/-- For the dual test, first move the last block into M, and keep it
fixed while moving the preceding block. -/
theorem Co.add (h : M.Co a t) (h' : M.Co (a ⊔ t) u) : M.Co a (t ⊔ u) := by
  intro A hA
  obtain ⟨f, hf, hf', hi⟩ := h' A hA
  obtain ⟨g, hg, hg', hj⟩ := h _ (hA.sup hi)
  refine ⟨g.comp f, hf.trans (hg.le le_sup_left), (hf'.le le_sup_left).trans hg', ?_⟩
  rw [Pack.act_trans, Pack.act_sup, (hf'.le le_sup_right).act, Pack.act_sup, (hg.le le_sup_right).act]
  exact hj.sup hi

theorem Free.add (h : M.Free a t) (h' : M.Co (a ⊔ t) u) : M.Free a (t ⊔ u) :=
  ⟨h.inv, h.co.add h'⟩

end Home

end

/-! ## Stationarity over the base model and the product rules -/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a b t : Pack Ω}
    {M : Home L Ω} {A B : Pack Ω}

namespace Home

theorem Based.act (h : M.Based A a t) (hf : Fix f M.dom) (hA : M.In A) :
    M.Based A (f • a) (f • t) := by
  intro g hg b hb hb'
  have hfa := hf.mono hA
  have h₁ := hb.act hf.symm
  have h₂ := hb'.act hf.symm
  rw [Pack.act_symm] at h₁ h₂
  let k := f.symm.comp (g.comp f)
  have hk : Fix k A := hfa.trans (hg.trans hfa.symm)
  obtain ⟨l, hl, he⟩ := h k hk _ h₁ (by
    simp only [k, Pack.act_trans, Pack.symm_act]; exact h₂)
  refine ⟨_, hl.conj f, ?_⟩
  intro x hx
  have hh : l (f.symm x) = k (f.symm x) := he ⟨x, hx, rfl⟩
  simp [hh, k]

theorem Inv.act (h : M.Inv a) (hf : Fix f M.dom) : M.Inv (f • a) := by
  obtain ⟨A, hA, h⟩ := h
  exact ⟨A, hA, (h.act hf hA).right bot_le⟩

theorem Co.act (h : M.Co a t) (hf : Fix f M.dom) : M.Co (f • a) (f • t) := by
  intro A hA
  obtain ⟨g, hg, hga, hi⟩ := h _ hA
  have hfa := hf.mono hA
  refine ⟨_, hfa.symm.trans (hg.trans hfa), hga.conj f, ?_⟩
  rw [Pack.act_trans, Pack.act_trans, Pack.act_symm, hi.act hf]
  exact hi

theorem Free.act (h : M.Free a t) (hf : Fix f M.dom) : M.Free (f • a) (f • t) :=
  ⟨h.inv.act hf, h.co.act hf⟩
theorem Free.act_left (h : M.Free a t) (hf : Fix f M.dom) (ht : Fix f t) :
    M.Free (f • a) t := ht.act ▸ h.act hf
theorem Free.act_right (h : M.Free a t) (hf : Fix f M.dom) (ha : Fix f a) :
    M.Free a (f • t) := ha.act ▸ h.act hf

theorem Co.act_right (h : M.Co a t) (hf : Fix f M.dom) (ha : Fix f a) :
    M.Co a (f • t) := ha.act ▸ h.act hf

theorem Free.split (h : M.Free (a ⊔ b) t) (h' : M.Free b a) : M.Free b (t ⊔ a) := by
  rw [sup_comm t a]
  exact h'.add (by rw [sup_comm b a]; exact h.co)

theorem Free.split' (h : M.Free (a ⊔ b) t) (h' : M.Free a b) : M.Free a (t ⊔ b) := by
  rw [sup_comm t b]
  exact h'.add h.co

theorem Free.sup_right (h : M.Free a t) (h' : M.Free b (t ⊔ a)) (hba : M.Free a b) :
    M.Free a (t ⊔ b) := (h.product h').split' hba

/-- A map between two realizations over M of an invariant type extends
over all the parameters that both were drawn over. -/
theorem Free.unique (h : M.Free a t) (hf : Fix f M.dom) (h' : M.Free (f • a) t) :
    ∃ g : Ω ≃[L] Ω, Fix g M.dom ∧ Fix g t ∧ Set.EqOn g f (a : Set Ω) := by
  obtain ⟨A, hA, hb⟩ := h.base
  obtain ⟨B, hB, hb'⟩ := h'.base
  suffices SameAt L (M.dom ∪ (t : Set Ω)) (Subtype.val : ↥a → Ω) (f ∘ Subtype.val) by
    obtain ⟨g, hg, hgt, he⟩ := M.move this
    exact ⟨g, hg, hgt, Fix.agree_of_eq he⟩
  apply SameAt.of_finite
  intro b _ hbc
  obtain ⟨l, hl, hi⟩ := realize (hA.sup hB) b
  obtain ⟨i, hia, ie⟩ := hb l (hl.le le_sup_left) b hbc (hi.over _)
  obtain ⟨j, hja, je⟩ := hb' l (hl.le le_sup_right) b hbc (hi.over _)
  let k := j.symm.comp (f.comp i)
  have hk : Fix k b := by
    intro x hx
    have ex : i x = l x := ie hx
    have ex' : j x = l x := je hx
    have e : f (l x) = l x := hf _ (hi ⟨x, hx, rfl⟩)
    change j.symm (f (i x)) = x
    rw [ex, e, ← ex', j.symm_apply_apply]
  have e : k ∘ (Subtype.val : ↥a → Ω) = f ∘ Subtype.val := by
    funext x
    change j.symm (f (i x.val)) = f x.val
    rw [hia _ x.property, hja.symm _ ⟨x.val, x.property, rfl⟩]
  rw [← e]
  exact SameAt.move hk _

theorem Free.move (h : M.Free a t) (hf : Fix f M.dom) (h' : M.Free (f • a) t) :
    ∃ g : Ω ≃[L] Ω, Fix g M.dom ∧ Fix g t ∧ g • a = f • a := by
  obtain ⟨g, hg, hgt, he⟩ := h.unique hf h'
  exact ⟨g, hg, hgt, Fix.agree he⟩

/-- The same rule, with the free tuple kept fixed. -/
theorem Free.hold (h : M.Free a t) (hf : Fix f M.dom) (h' : M.Free a (f • t)) :
    ∃ g : Ω ≃[L] Ω, Fix g M.dom ∧ Fix g a ∧ Set.EqOn g f (t : Set Ω) := by
  obtain ⟨g, hg, hgt, he⟩ := h'.unique hf (h.act hf)
  refine ⟨g.symm.comp f, hf.trans hg.symm, ?_, ?_⟩
  · intro x hx
    exact (congrArg g.symm (he hx).symm).trans (g.symm_apply_apply _)
  · exact hgt.symm.act_comp

theorem Free.preserves (h : M.Free a t) (hf : Fix f M.dom) (h' : M.Free a (f • t))
    {p : α → Ω} (hp : ∀ i, p i ∈ t) : SameAt L (M.dom ∪ (a : Set Ω)) p (f ∘ p) := by
  obtain ⟨g, hg, hga, he⟩ := h.hold hf h'
  rw [← show g ∘ p = f ∘ p by funext i; exact he (hp i)]
  exact SameAt.move (hg.union hga) p

end Home

end

/-! ## Drawing an invariant tuple over additional parameters

Move the new parameters into the model over larger and larger countable
subsets. Pull the tuple back each time and pass to a limit of types.
The same argument supplies the closure properties needed for long
products and simultaneous moves.
-/

section
variable {L : Language.{0, 0}} {Ω α β ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω}
    {a b d t u : Pack Ω} {M : Home L Ω} {A B : Pack Ω}

namespace Home

theorem Based.same (h : M.Based A a t) (hf : Fix f A)
    (hb : M.Over t b) (hb' : M.Over t (f • b))
    {p : α → Ω} (hp : ∀ i, p i ∈ b) :
    SameAt L (a : Set Ω) p (f ∘ p) := by
  obtain ⟨g, hg, he⟩ := h f hf _ hb hb'
  rw [← show g ∘ p = f ∘ p by funext i; exact he (hp i)]
  exact SameAt.move hg p

theorem based_iff : M.Based A a t ↔
    ∀ (f : Ω ≃[L] Ω), Fix f A → ∀ b : Pack Ω, M.Over t b → M.Over t (f • b) →
      SameAt L (a : Set Ω) (Subtype.val : ↥b → Ω) (f ∘ Subtype.val) := by
  refine ⟨fun h f hf b hb hb' => h.same hf hb hb' fun i => i.property, ?_⟩
  intro h f hf b hb hb'
  obtain ⟨g, hg, he⟩ := M.move_small (h f hf b hb hb')
  exact ⟨g, hg, Fix.agree_of_eq he⟩

/-- A different tuple can be used to approximate each test. -/
theorem Based.of_limit [Countable α] {w : Ultrafilter ι} {q : α → Ω} {p : ι → α → Ω}
    (lim : ∀ {β : Type} (b : β → Ω), (∀ i, b i ∈ M.dom ∪ (t : Set Ω)) →
      TypeLimit L w (fun i => Sum.elim b (p i)) (Sum.elim b q))
    (hh : ∀ (f : Ω ≃[L] Ω), Fix f A → ∀ b : Pack Ω, M.Over t b → M.Over t (f • b) →
      ∀ᶠ i in w, SameAt L (Set.range (p i)) (Subtype.val : ↥b → Ω) (f ∘ Subtype.val)) :
    M.Based A (Pack.of q) t := by
  rw [based_iff]
  intro f hf b hb hb'
  apply SameAt.iff_swap.mpr
  exact (lim Subtype.val (fun j : ↥b => hb j.property)).eq
    (lim (f ∘ Subtype.val) (fun j : ↥b => hb' ⟨j.val, j.property, rfl⟩))
    ((hh f hf b hb hb').mono fun _ e => SameAt.iff_swap.mp e)

theorem Based.finite (h : ∀ b : Pack Ω, b.Fin → b ≤ a → M.Based A b t) :
    M.Based A a t := by
  rw [based_iff]
  intro f hf b hb hb'
  exact SameAt.of_finite fun d hd he => (h d hd he).same hf hb hb' fun i => i.property

/-- The directed system of countable parts of the base. -/
def Part (M : Home L Ω) := {B : Pack Ω // M.In B}

namespace Part

def val (B : Part M) : Pack Ω := B.1
theorem ok (B : Part M) : M.In B.val := B.2
instance : Preorder (Part M) := Preorder.lift val
instance : IsDirectedOrder (Part M) where
  directed a b := ⟨⟨a.val ⊔ b.val, a.ok.sup b.ok⟩,
    show a.val ≤ a.val ⊔ b.val from le_sup_left, show b.val ≤ a.val ⊔ b.val from le_sup_right⟩
instance : Nonempty (Part M) := ⟨⟨⊥, M.in_bot⟩⟩

noncomputable def tail (M : Home L Ω) : Ultrafilter (Part M) := Ultrafilter.of atTop

theorem contains (hA : M.In A) : ∀ᶠ B : Part M in tail M, A ≤ B.val :=
  (eventually_ge_atTop (⟨A, hA⟩ : Part M)).filter_mono (Ultrafilter.of_le (atTop : Filter (Part M)))

end Part

theorem Based.pull (h : M.Based A a ⊥) (hg : Fix g A) (hf : Fix f A)
    (hb : M.In (g • b)) (hb' : M.In (g • (f • b))) :
    SameAt L (Set.range (g.symm ∘ (Subtype.val : ↥a → Ω)))
      (Subtype.val : ↥b → Ω) (f ∘ Subtype.val) := by
  let k := g.comp (f.comp g.symm)
  have hk : Fix k A := hg.symm.trans (hf.trans hg)
  obtain ⟨l, hl, he⟩ := h k hk (g • b) (hb.over _) (by
    simp only [k, Pack.act_trans, Pack.act_symm]; exact hb'.over _)
  let j := g.symm.comp (l.comp g)
  have hj : Fix j (Set.range (g.symm ∘ (Subtype.val : ↥a → Ω))) := by
    rintro _ ⟨i, rfl⟩
    simp [j, hl _ i.property]
  have eq : j ∘ (Subtype.val : ↥b → Ω) = f ∘ Subtype.val := by
    funext i
    have e : l (g i.val) = k (g i.val) := he ⟨i.val, i.property, rfl⟩
    simp [j, e, k]
  rw [← eq]
  exact SameAt.move hj _

theorem Inv.draw (h : M.Inv a) (t : Pack Ω) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ M.Free (f • a) t := by
  obtain ⟨A, hA, ha⟩ := h
  choose g hg hi using fun i : Part M => realize (hA.sup i.ok) t
  let x := (Subtype.val : ↥a → Ω)
  let p (i : Part M) := (g i).symm ∘ x
  obtain ⟨q, hq⟩ := M.limit t (Part.tail M) p
  have he : SameAt L M.dom x q := by
    apply SameAt.of_finite
    intro b _ hb
    apply TypeLimit.eq (TypeLimit.const _) (hq (Subtype.val : ↥b → Ω)
      (fun j => .inl (hb j.property)))
    filter_upwards [Part.contains (M := M) (A := b) hb] with i hi'
    exact SameAt.move ((hg i).le (le_sup_of_le_right hi')).symm x
  obtain ⟨f, hf, eq⟩ := M.move_base he
  have hb : M.Based A (Pack.of q) t := by
    apply Based.of_limit hq
    intro l hl b hb hb'
    filter_upwards [Part.contains (M.in_sub b), Part.contains (M.in_sub (l • b))] with i hi₁ hi₂
    exact ha.pull ((hg i).le le_sup_left) hl
      (hb.into ((hg i).le (le_sup_of_le_right hi₁)) (hi i))
      (hb'.into ((hg i).le (le_sup_of_le_right hi₂)) (hi i))
  rw [← eq, show x = Subtype.val from rfl, ← Pack.act_of, Pack.of_val] at hb
  exact ⟨f, hf, hb.free hA⟩

/-- A prescribed draw can be enlarged while keeping the old parameters
pointwise fixed. -/
theorem Free.extend (h : M.Free a t) (u : Pack Ω) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f t ∧ M.Free (f • a) (t ⊔ u) := by
  obtain ⟨f, hf, hg⟩ := h.inv.draw (t ⊔ u)
  obtain ⟨g, hg', hgt, he⟩ := h.move hf (hg.right le_sup_left)
  exact ⟨g, hg', hgt, he.symm ▸ hg⟩

/-- Move the extra data instead of moving the draw. -/
theorem Free.extend_right (h : M.Free a t) (u : Pack Ω) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f t ∧ M.Free a (t ⊔ f • u) := by
  obtain ⟨g, hg, hgt, he⟩ := h.extend u
  refine ⟨g.symm, hg.symm, hgt.symm, ?_⟩
  simpa only [Pack.act_symm, Pack.act_sup, hgt.symm.act] using he.act hg.symm

end Home

end

end
end VC
