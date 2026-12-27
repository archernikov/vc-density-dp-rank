module

public import Mathlib.Data.Finset.Lattice.Fold
public import VCdensity.Types.Invariance

/-! # Commutation and independent families -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## Distance and commutation

Distance to a tuple t does not require invariance of its type.
The two directions of the coheir test give a particularly short proof
of both product rules.
-/

section
variable {L : Language.{0, 0}} {Ω : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a b c d t u : Pack Ω}
    {M : Home L Ω} {A B : Pack Ω}

namespace Home

def Distant (M : Home L Ω) (a t : Pack Ω) : Prop :=
  ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ M.Free (f • a) t ∧ M.Co t (f • a)

structure Indep (M : Home L Ω) (a b : Pack Ω) : Prop where
  fst : M.Free a b
  snd : M.Free b a

theorem Free.distant (h : M.Free a t) (h' : M.Co t a) : M.Distant a t :=
  ⟨_, Fix.refl L _, by rw [Pack.act_refl]; exact h, by rw [Pack.act_refl]; exact h'⟩

theorem Distant.inv (h : M.Distant a t) : M.Inv a := by
  obtain ⟨f, hf, ha, _⟩ := h
  simpa only [Pack.act_symm] using ha.inv.act hf.symm

theorem Distant.mono (h : M.Distant a t) (hb : b ≤ a) (hu : u ≤ t) : M.Distant b u := by
  obtain ⟨f, hf, ha, ht⟩ := h
  exact ⟨f, hf, ha.mono (Pack.act_le hb _) hu, ht.mono hu (Pack.act_le hb _)⟩

theorem Distant.left (h : M.Distant a t) (hb : b ≤ a) : M.Distant b t :=
  h.mono hb le_rfl
theorem Distant.right (h : M.Distant a t) (hu : u ≤ t) : M.Distant a u :=
  h.mono le_rfl hu

theorem Distant.act_left (h : M.Distant a t) (hf : Fix f M.dom) : M.Distant (f • a) t := by
  obtain ⟨g, hg, ha, ht⟩ := h
  refine ⟨_, hf.symm.trans hg, ?_⟩
  rw [Pack.act_trans, Pack.act_symm]
  exact ⟨ha, ht⟩

theorem Distant.act_right (h : M.Distant a t) (hf : Fix f M.dom) : M.Distant a (f • t) := by
  obtain ⟨g, hg, ha, ht⟩ := h
  refine ⟨_, hg.trans hf, ?_⟩
  rw [Pack.act_trans]
  exact ⟨ha.act hf, ht.act hf⟩

theorem Distant.act (h : M.Distant a t) (hf : Fix f M.dom) : M.Distant (f • a) (f • t) :=
  (h.act_left hf).act_right hf

theorem Distant.co (h : M.Distant a t) (ha : M.Free a t) : M.Co t a := by
  obtain ⟨f, hf, hf', hg⟩ := h
  obtain ⟨g, hg', hgt, he⟩ := ha.move hf hf'
  rw [← he] at hg
  simpa only [Pack.act_symm] using hg.act_right hg'.symm hgt.symm

theorem Distant.symm (h : M.Distant a t) (ht : M.Inv t) : M.Distant t a := by
  obtain ⟨f, hf, ha, ht'⟩ := h
  have hd := (Free.distant ⟨ht, ht'⟩ ha.co).act_right hf.symm
  rwa [Pack.act_symm] at hd

theorem Distant.flip (h : M.Distant a t) (ht : M.Free t a) : M.Free a t :=
  ⟨h.inv, (h.symm ht.inv).co ht⟩

theorem Distant.indep (h : M.Distant a t) (ht : M.Free t a) : M.Indep a t :=
  ⟨h.flip ht, ht⟩

@[symm] theorem Indep.symm (h : M.Indep a b) : M.Indep b a := ⟨h.snd, h.fst⟩
theorem Indep.distant (h : M.Indep a b) : M.Distant a b := h.fst.distant h.snd.co
theorem Indep.mono (h : M.Indep a b) (hc : c ≤ a) (hd : d ≤ b) : M.Indep c d :=
  ⟨h.fst.mono hc hd, h.snd.mono hd hc⟩
theorem Indep.left (h : M.Indep a b) (hc : c ≤ a) : M.Indep c b := h.mono hc le_rfl
theorem Indep.right (h : M.Indep a b) (hd : d ≤ b) : M.Indep a d := h.mono le_rfl hd
theorem Indep.act (h : M.Indep a b) (hf : Fix f M.dom) : M.Indep (f • a) (f • b) :=
  ⟨h.fst.act hf, h.snd.act hf⟩

theorem Inv.indep_bot (h : M.Inv a) : M.Indep a ⊥ := ⟨h.free_bot, M.bot_free _⟩
theorem Inv.distant_bot (h : M.Inv a) : M.Distant a ⊥ := h.indep_bot.distant
theorem bot_distant (M : Home L Ω) (t : Pack Ω) : M.Distant ⊥ t :=
  (M.bot_free t).distant (M.co_bot _)

/-- A fresh draw can be kept fixed during a realization in M. -/
theorem Co.enlarge (h : M.Co t a) (hb : M.Free b (t ⊔ a)) : M.Co (t ⊔ b) a := by
  obtain ⟨A, hA, hh⟩ := hb.base
  intro B hB
  obtain ⟨f, hf, hft, hi⟩ := h _ (hA.sup hB)
  let s := B ⊔ t ⊔ a
  have hs : M.Over (t ⊔ a) s :=
    ((hB.over _).sup ((M.over t).left le_sup_left)).sup ((M.over a).left le_sup_right)
  have hs' : M.Over (t ⊔ a) (f • s) := by
    rw [show s = B ⊔ t ⊔ a from rfl, Pack.act_sup, Pack.act_sup, (hf.le le_sup_right).act, hft.act]
    exact ((hB.over _).sup ((M.over t).left le_sup_left)).sup (hi.over _)
  obtain ⟨g, hg, he⟩ := hh f (hf.le le_sup_left) _ hs hs'
  have e : Set.EqOn g f (a : Set Ω) := fun x hx => he (show x ∈ s from .inr hx)
  refine ⟨g, ?_, Fix.sup ?_ hg, by rw [Fix.agree e]; exact hi⟩
  · exact fun x hx => (he (show x ∈ s from .inl (.inl hx))).trans (hf _ (.inr hx))
  exact fun x hx => (he (show x ∈ s from .inl (.inr hx))).trans (hft _ hx)

theorem Co.product (h : M.Co t a) (h' : M.Co t b) (hb : M.Free b (t ⊔ a)) :
    M.Co t (a ⊔ b) := by
  rw [sup_comm a b]
  exact h'.add (h.enlarge hb)

theorem Distant.product (h : M.Distant a t) (h' : M.Distant b t) (hab : M.Free b a) :
    M.Distant (a ⊔ b) t := by
  obtain ⟨f, hf, hg⟩ := (h.inv.product hab).draw t
  refine ⟨f, hf, hg, ?_⟩
  rw [Pack.act_sup] at hg ⊢
  exact ((h.act_left hf).co (hg.left le_sup_left)).product
    ((h'.act_left hf).co (hg.left le_sup_right)) (hg.split (hab.act hf))

/-- Distance from t is retained on adjoining a commuting draw after t. -/
theorem Distant.add (h : M.Distant a t) (hu : M.Free u t) (hau : M.Distant a u) :
    M.Distant a (t ⊔ u) := by
  obtain ⟨f, hf, hg⟩ := h.inv.draw (t ⊔ u)
  refine ⟨f, hf, hg, ?_⟩
  have huf := (hau.act_left hf).symm hu.inv
  have h₁ := huf.flip (hg.right le_sup_right)
  exact ((h.act_left hf).co (hg.right le_sup_left)).enlarge (hu.sup_right hg h₁)

theorem Free.swap (h : M.Free a t) (hb : M.Free b (t ⊔ a)) (hd : M.Distant a b) :
    M.Free a (t ⊔ b) := h.sup_right hb (hd.flip (hb.right le_sup_right))

theorem Indep.add (h : M.Indep a t) (hb : M.Free b (t ⊔ a)) (hd : M.Distant a b) :
    M.Indep a (t ⊔ b) :=
  ⟨h.fst.swap hb hd, h.snd.product (by rwa [sup_comm a t])⟩

theorem Indep.product (h : M.Indep a t) (hb : M.Free b (t ⊔ a)) (hd : M.Distant t b) :
    M.Indep (a ⊔ b) t := by
  exact ⟨h.fst.product hb, h.snd.swap (by rwa [sup_comm a t]) hd⟩

end Home

end

/-! ## Countable products of invariant tuples

The elementary part of finite character. The version of distance with
a non-invariant target will additionally use local NIP.
-/

section
variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a b t u : Pack Ω}

namespace Pack

def face (a : Pack Ω) (F : Finset ↥a) : Pack Ω :=
  of (fun i : ↥F => (i.val : Ω))

theorem face_le (a : Pack Ω) (F : Finset ↥a) : a.face F ≤ a :=
  of_le.mpr fun i => i.val.property

theorem face_fin (a : Pack Ω) (F : Finset ↥a) : (a.face F).Fin := fin_of _

theorem covered (hb : b.Fin) (ha : b ≤ a) : ∃ F : Finset ↥a, b ≤ a.face F := by
  classical
  have : Finite ↥b := hb.to_subtype
  let i : ↥b → ↥a := fun x => ⟨x.val, ha x.property⟩
  refine ⟨(Set.finite_range i).toFinset, fun y hy => ?_⟩
  let j := (⟨y, hy⟩ : ↥b)
  exact ⟨⟨i j, (Set.finite_range i).mem_toFinset.mpr ⟨j, rfl⟩⟩, rfl⟩

theorem fin_sub (hb : b.Fin) (s : Set Ω) : (b.sub s).Fin := hb.mono (sub_le _ _)

theorem fin_inter (hb : b.Fin) (a : Pack Ω) : (a.sub b).Fin :=
  Set.Finite.subset hb Set.inter_subset_right

theorem join_finite [Countable ι] {p : ι → Pack Ω} (ha : a.Fin) (h : a ≤ join p) :
    ∃ F : Finset ι, a ≤ F.sup p := by
  classical
  obtain ⟨s, hs, h'⟩ := Set.finite_subset_iUnion (s := (a : Set Ω)) (t := fun i => (p i : Set Ω)) ha h
  refine ⟨hs.toFinset, fun x hx => ?_⟩
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp (h' hx)
  obtain ⟨j, hj⟩ := Set.mem_iUnion.mp hi
  exact (show p i ≤ hs.toFinset.sup p from
    Finset.le_sup (f := p) (hs.mem_toFinset.mpr j)) hj

theorem eventually_le {l : Filter ι} {p : ι → Pack Ω} (ha : a.Fin)
    (h : ∀ x ∈ a, ∀ᶠ i in l, x ∈ p i) : ∀ᶠ i in l, a ≤ p i :=
  (Set.Finite.eventually_all (I := (a : Set Ω)) ha (p := fun x i => x ∈ p i)).mpr h

end Pack

namespace Home
variable {M : Home L Ω} {A : Pack Ω}

theorem Free.finite_left (h : ∀ b : Pack Ω, b.Fin → b ≤ a → M.Free b t) : M.Free a t := by
  choose A hA he using fun F => (h _ (a.face_fin F) (a.face_le F)).base
  apply Based.free _ (in_join hA)
  apply Based.finite
  intro b hb hba
  obtain ⟨F, hF⟩ := Pack.covered hb hba
  exact (he F).mono (Pack.le_join _ F) hF le_rfl

theorem Inv.finite (h : ∀ b : Pack Ω, b.Fin → b ≤ a → M.Inv b) : M.Inv a :=
  (Free.finite_left fun b hb hba => (h b hb hba).free_bot).inv

theorem Free.pullback (h : M.Free (f • a) t)
    (he : SameAt L (M.dom ∪ (t : Set Ω)) (Subtype.val : ↥a → Ω) (f ∘ Subtype.val)) :
    M.Free a t := by
  obtain ⟨g, hg, hgt, he⟩ := M.move he
  rw [← Fix.agree (Fix.agree_of_eq he)] at h
  simpa only [Pack.act_symm] using h.act_left hg.symm hgt.symm

theorem Free.finite_right (h : ∀ u : Pack Ω, u.Fin → u ≤ t → M.Free a u) :
    M.Free a t := by
  obtain ⟨f, hf, hg⟩ := (h _ Pack.fin_bot bot_le).inv.draw t
  apply hg.pullback
  apply SameAt.of_finite
  intro b hb hbt
  let u := b.sub t
  have hu : u ≤ t := Set.inter_subset_right
  obtain ⟨g, hg', hgu, he⟩ := (h _ (Pack.fin_sub hb _) hu).unique hf (hg.right hu)
  have hgb : Fix g b := by
    intro x hx
    exact (hbt hx).elim (hg' x) fun hxt => hgu _ ⟨hx, hxt⟩
  rw [← show g ∘ (Subtype.val : ↥a → Ω) = f ∘ Subtype.val from funext fun i => he i.property]
  exact SameAt.move hgb _

theorem Free.finite (h : ∀ b u : Pack Ω, b.Fin → u.Fin → b ≤ a → u ≤ t → M.Free b u) :
    M.Free a t :=
  Free.finite_left fun b hb hba => Free.finite_right fun u hu hut => h b u hb hu hba hut

theorem Free.directed {l : Filter ι} [l.NeBot] {p q : ι → Pack Ω}
    (h : ∀ᶠ i in l, M.Free (p i) (q i))
    (ha : ∀ x ∈ a, ∀ᶠ i in l, x ∈ p i) (ht : ∀ x ∈ t, ∀ᶠ i in l, x ∈ q i) :
    M.Free a t := by
  apply Free.finite
  intro b u hb hu hba hut
  obtain ⟨i, hi, hb', hu'⟩ := (h.and ((Pack.eventually_le hb (fun x hx => ha x (hba hx))).and
    (Pack.eventually_le hu (fun x hx => ht x (hut hx))))).exists
  exact hi.mono hb' hu'

theorem Distant.finite_left_inv (ht : M.Inv t)
    (h : ∀ b : Pack Ω, b.Fin → b ≤ a → M.Distant b t) : M.Distant a t := by
  obtain ⟨f, hf, hg⟩ := (Inv.finite fun b hb hba => (h b hb hba).inv).draw t
  refine ⟨f, hf, hg, ?_⟩
  apply Free.co (a := t)
  apply Free.finite_right
  intro b hb hba
  have he := Pack.act_le hba f.symm
  rw [Pack.act_symm] at he
  have hd := (h _ (hb.act f.symm) he).act_left hf
  rw [Pack.symm_act] at hd
  exact ⟨ht, hd.co (hg.left hba)⟩

theorem Distant.finite_right_inv (ha : M.Inv a) (ht : M.Inv t)
    (h : ∀ u : Pack Ω, u.Fin → u ≤ t → M.Distant a u) : M.Distant a t :=
  (Distant.finite_left_inv ha (fun u hu hut => (h u hu hut).symm (ht.mono hut))).symm ha

end Home

end

/-! ## Restrictions to small parameter sets

An invariant type is presented by an actual realization over M and a
countable invariance base. The definition of `Gen` uses only transport
to M of countable tuples of parameters. This makes sense for any set S,
including sets which do not contain the whole model.
-/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {S T : Set Ω}
    {b c t u : Pack Ω} {M : Home L Ω} {A : Pack Ω}

namespace Home

structure Law (M : Home L Ω) (α : Type) [Countable α] where
  pt : α → Ω
  base : Pack Ω
  inside : M.In base
  stable : M.Based base (Pack.of pt) ⊥

theorem Inv.law [Countable α] {x : α → Ω} (h : M.Inv (Pack.of x)) :
    ∃ P : Law M α, P.pt = x := by
  obtain ⟨A, hA, ha⟩ := h
  exact ⟨⟨x, A, hA, ha⟩, rfl⟩

namespace Law
variable [Countable α] {P : Law M α} {x y z : α → Ω}

theorem inv (P : Law M α) : M.Inv (Pack.of P.pt) :=
  ⟨_, P.inside, P.stable⟩

def Gen (P : Law M α) (S : Set Ω) (x : α → Ω) : Prop :=
  ∀ b : Pack Ω, (b : Set Ω) ⊆ S → ∀ f : Ω ≃[L] Ω, Fix f P.base → M.In (f • b) →
    ∃ g : Ω ≃[L] Ω, Fix g P.base ∧ Set.EqOn g f (b : Set Ω) ∧ g ∘ x = P.pt

theorem Gen.mono (h : P.Gen S x) (hs : T ⊆ S) : P.Gen T x :=
  fun b hb => h b (Set.Subset.trans hb hs)

theorem Gen.act (h : P.Gen S x) (hf : Fix f P.base) :
    P.Gen (f '' S) (f ∘ x) := by
  intro b hb g hg hi
  have hs : ((f.symm • b : Pack Ω) : Set Ω) ⊆ S := by
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨u, hu, rfl⟩ := hb hx
    rw [f.symm_apply_apply]
    exact hu
  obtain ⟨l, hl, he, he'⟩ := h _ hs _ (hf.trans hg) (by
    rw [Pack.act_trans, Pack.symm_act]; exact hi)
  refine ⟨l.comp f.symm, hf.symm.trans hl, ?_, ?_⟩
  · intro y hy
    exact (he (show f.symm y ∈ f.symm '' (b : Set Ω) from ⟨y, hy, rfl⟩)).trans
      (congrArg g (f.apply_symm_apply y))
  · funext i
    simpa using congrFun he' i

theorem Gen.transport (h : P.Gen S x) (hf : Fix f P.base)
    (hm : Set.MapsTo f.symm T S) : P.Gen T (f ∘ x) :=
  (h.act hf).mono fun y hy => ⟨f.symm y, hm hy, f.apply_symm_apply _⟩

theorem Gen.fix (h : P.Gen S x) (hf : Fix f P.base) (hS : Fix f S) :
    P.Gen S (f ∘ x) :=
  h.transport hf (fun y hy => by rw [hS.symm _ hy]; exact hy)

theorem Gen.matching (h : P.Gen S x) (h' : P.Gen T y) (hf : Fix f P.base)
    (hb : (b : Set Ω) ⊆ S) (hb' : ((f • b : Pack Ω) : Set Ω) ⊆ T) :
    ∃ g : Ω ≃[L] Ω, Fix g P.base ∧ Set.EqOn g f (b : Set Ω) ∧ g ∘ x = y := by
  obtain ⟨k, hk, hi⟩ := realize P.inside (f • b)
  obtain ⟨l, hl, he, hx⟩ := h b hb _ (hf.trans hk) (by rw [Pack.act_trans]; exact hi)
  obtain ⟨j, hj, hj', hy⟩ := h' _ hb' _ hk hi
  refine ⟨j.symm.comp l, hl.trans hj.symm, ?_, ?_⟩
  · intro v hv
    have e : l v = j (f v) := (he hv).trans (hj' ⟨v, hv, rfl⟩).symm
    exact (congrArg j.symm e).trans (j.symm_apply_apply _)
  · funext i
    exact (congrArg j.symm (congrFun (hx.trans hy.symm) i)).trans (j.symm_apply_apply _)

theorem Gen.same (h : P.Gen S x) (h' : P.Gen S y) : SameAt L S x y := by
  apply SameAt.of_finite
  intro b _ hb
  obtain ⟨f, _, he, eq⟩ := h.matching h' (Fix.refl L _) hb (by rw [Pack.act_refl]; exact hb)
  rw [← eq]
  exact SameAt.move (f := f) (fun z hz => he hz) _

theorem Gen.enlarge (h : P.Gen S x) : P.Gen (S ∪ (P.base : Set Ω)) x := by
  intro b hb f hf hi
  let c := b.sub S
  obtain ⟨g, hg, he, hx⟩ := h c Set.inter_subset_right f hf (hi.mono (Pack.act_le (b.sub_le S) f))
  refine ⟨g, hg, ?_, hx⟩
  intro z hz
  rcases hb hz with h'|h'
  · exact he ⟨hz, h'⟩
  exact (hg z h').trans (hf z h').symm

theorem Gen.congr (h : P.Gen S x) (hs : #↥(S ∪ (P.base : Set Ω)) ≤ #(M.Index))
    (he : SameAt L (S ∪ (P.base : Set Ω)) x y) : P.Gen S y := by
  obtain ⟨f, hf, eq⟩ := M.large.move hs (M.small _) he
  exact eq ▸ h.fix hf.right hf.left

theorem gen_of_free (P : Law M α) (hf : Fix f M.dom)
    (h : M.Free (f • Pack.of P.pt) t) :
    P.Gen (M.dom ∪ (t : Set Ω)) (f ∘ P.pt) := by
  have hb : M.Based P.base (f • Pack.of P.pt) t :=
    h.based P.inside ((P.stable.act hf P.inside).right bot_le)
  intro b hbo g hg hi
  obtain ⟨k, hk, hk', he⟩ := hb.lift P.inside hg hbo (hi.over t)
  -- Include the image in M when returning the tuple to the chosen representative.
  refine ⟨f.symm.comp k, hk.trans (hf.symm.mono P.inside), ?_, ?_⟩
  · intro z hz
    exact (congrArg f.symm (he hz)).trans (hf.symm _ (hi ⟨z, hz, rfl⟩))
  · funext i
    exact (congrArg f.symm (hk' _ ⟨P.pt i, ⟨i, rfl⟩, rfl⟩)).trans (f.symm_apply_apply _)

theorem principal (P : Law M α) (h : M.Free (Pack.of P.pt) t) :
    P.Gen (M.dom ∪ (t : Set Ω)) P.pt :=
  P.gen_of_free (Fix.refl L _) (by rw [Pack.act_refl]; exact h)

theorem here (P : Law M α) : P.Gen M.dom P.pt :=
  (P.principal P.inv.free_bot).mono Set.subset_union_left

theorem draw (P : Law M α) (t : Pack Ω) : ∃ x, P.Gen (M.dom ∪ (t : Set Ω)) x := by
  obtain ⟨f, hf, h⟩ := P.inv.draw t
  exact ⟨_, P.gen_of_free hf h⟩

theorem Gen.over (h : P.Gen (M.dom ∪ (t : Set Ω)) x) :
    M.Free (Pack.of x) t ∧ SameAt L M.dom P.pt x := by
  obtain ⟨f, hf, hg⟩ := P.inv.draw t
  obtain ⟨g, hg', hgt, eq⟩ := M.move ((P.gen_of_free hf hg).same h)
  rw [Pack.act_of] at hg
  rw [← eq, ← Pack.act_of]
  exact ⟨hg.act_left hg' hgt, (SameAt.move hf _).trans (SameAt.move hg' _)⟩

theorem gen_iff (P : Law M α) : P.Gen (M.dom ∪ (t : Set Ω)) x ↔
    M.Free (Pack.of x) t ∧ SameAt L M.dom P.pt x := by
  refine ⟨Gen.over, ?_⟩
  rintro ⟨h, hx⟩
  obtain ⟨f, hf, rfl⟩ := M.move_base hx
  rw [← Pack.act_of] at h
  exact P.gen_of_free hf h

theorem Gen.in_base (h : P.Gen M.dom x) : SameAt L M.dom P.pt x := P.here.same h

end Law
end Home

end

/-! ## Independent families of invariant tuples

The condition is symmetric in the indices. Each tuple is drawn last
over the base and any subset of the other tuples. This simultaneously
encodes pairwise commutation and the prescribed joint product.
-/

section
variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b t u : Pack Ω}
    {M : Home L Ω}

namespace Home

variable {F G H : Finset ι} {U V : ι → Pack Ω} {i j : ι}

def Cross (M : Home L Ω) (t : Pack Ω) (F : Finset ι) (U : ι → Pack Ω) : Prop :=
  ∀ i ∈ F, ∀ G : Finset ι, G ⊆ F → i ∉ G → M.Free (U i) (t ⊔ G.sup U)

namespace Cross

theorem empty (M : Home L Ω) (t : Pack Ω) (U : ι → Pack Ω) : M.Cross t ∅ U :=
  fun _ h => (Finset.notMem_empty _ h).elim

theorem mono (h : M.Cross t F U) (ht : u ≤ t) (hg : G ⊆ F)
    (hv : ∀ i ∈ G, V i ≤ U i) : M.Cross u G V := by
  intro i hi H hh hi'
  exact (h i (hg hi) H (hh.trans hg) hi').mono (hv _ hi)
    (sup_le_sup ht (Finset.sup_le fun j hj =>
      (hv j (hh hj)).trans (Finset.le_sup (f := U) hj)))

theorem base (h : M.Cross t F U) (ht : u ≤ t) : M.Cross u F U :=
  h.mono ht (Finset.Subset.refl _) (fun _ _ => le_rfl)

theorem sub (h : M.Cross t F U) (hg : G ⊆ F) : M.Cross t G U :=
  h.mono le_rfl hg (fun _ _ => le_rfl)

theorem congr (h : M.Cross t F U) (hv : ∀ i ∈ F, V i = U i) : M.Cross t F V :=
  h.mono le_rfl (Finset.Subset.refl _) (fun i hi => (hv i hi).le)

theorem single (h : M.Cross t F U) (hi : i ∈ F) : M.Free (U i) t :=
  (h i hi ∅ (Finset.empty_subset _) (Finset.notMem_empty _)).right le_sup_left

theorem pair (h : M.Cross t F U) (hi : i ∈ F) (hj : j ∈ F) (he : i ≠ j) :
    M.Indep (U i) (U j) := by
  classical
  constructor
  · exact (h i hi {j} (Finset.singleton_subset_iff.mpr hj) (by simpa using he)).right
      (le_sup_of_le_right (Finset.le_sup (Finset.mem_singleton_self _)))
  · exact (h j hj {i} (Finset.singleton_subset_iff.mpr hi) (by simpa using he.symm)).right
      (le_sup_of_le_right (Finset.le_sup (Finset.mem_singleton_self _)))

theorem free (h : M.Cross t F U) : M.Free (F.sup U) t := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using M.bot_free t
  | insert i F hi ih =>
    rw [Finset.sup_insert, sup_comm]
    exact (ih (h.sub (Finset.subset_insert _ _))).product
      (h i (Finset.mem_insert_self _ _) F (Finset.subset_insert _ _) hi)

theorem distant (h : M.Cross t F U) (hd : ∀ i ∈ F, M.Distant (U i) b) :
    M.Distant (F.sup U) b := by
  classical
  induction F using Finset.induction_on with
  | empty => simpa using M.bot_distant b
  | insert i F hi ih =>
    rw [Finset.sup_insert, sup_comm]
    have hs := Finset.subset_insert i F
    exact (ih (h.sub hs) fun j hj => hd j (hs hj)).product
      (hd i (Finset.mem_insert_self _ _))
      ((h i (Finset.mem_insert_self _ _) F hs hi).right le_sup_right)

theorem split (h : M.Cross t F U) (hg : G ⊆ F) (hh : H ⊆ F) (hd : Disjoint G H) :
    M.Cross (t ⊔ G.sup U) H U := by
  classical
  intro i hi J hj hi'
  rw [sup_assoc, ← Finset.sup_union]
  apply h _ (hh hi) _ (Finset.union_subset hg (hj.trans hh))
  exact fun hz => (Finset.mem_union.mp hz).elim
    (fun hg' => Finset.disjoint_left.mp hd hg' hi) hi'

theorem extend (h : M.Cross t F U) (ha : M.Free a (t ⊔ F.sup U))
    (hd : ∀ i ∈ F, M.Distant (U i) a) : M.Cross (t ⊔ a) F U := by
  intro i hi G hg hnot
  rw [sup_right_comm t a]
  refine (h i hi G hg hnot).swap (ha.right ?_) (hd i hi)
  exact sup_le (sup_le_sup le_rfl (Finset.sup_mono hg)) (le_sup_of_le_right (Finset.le_sup hi))

theorem insert [DecidableEq ι] (h : M.Cross t F U) (hi : i ∉ F)
    (ha : M.Free (U i) (t ⊔ F.sup U)) (hd : ∀ j ∈ F, M.Distant (U j) (U i)) :
    M.Cross t (insert i F) U := by
  intro j hj G hg hn
  rcases Finset.mem_insert.mp hj with rfl|hj
  · exact ha.right (sup_le_sup le_rfl (Finset.sup_mono ((Finset.subset_insert_iff_of_notMem hn).mp hg)))
  have hs : G.erase i ⊆ F :=
    (Finset.subset_insert_iff_of_notMem (Finset.notMem_erase i G)).mp
      ((Finset.erase_subset _ _).trans hg)
  apply ((h.extend ha hd) j hj (G.erase i) hs (fun hz => hn (Finset.mem_of_mem_erase hz))).right
  apply sup_le (le_sup_of_le_left le_sup_left)
  apply Finset.sup_le
  intro l hl
  by_cases he : l = i
  · subst l; exact le_sup_of_le_left le_sup_right
  exact le_sup_of_le_right (Finset.le_sup (Finset.mem_erase.mpr ⟨he, hl⟩))

end Cross

theorem act_sup_finset (f : Ω ≃[L] Ω) (F : Finset ι) (U : ι → Pack Ω) :
    f • F.sup U = F.sup (fun i => f • U i) := by
  classical
  induction F using Finset.induction_on with
  | empty => simp
  | insert i F _ ih => simp only [Finset.sup_insert, Pack.act_sup, ih]

theorem Cross.act (h : M.Cross t F U) (hf : Fix f M.dom) :
    M.Cross (f • t) F (fun i => f • U i) := by
  intro i hi G hg hn
  simpa only [Pack.act_sup, act_sup_finset] using (h i hi G hg hn).act hf

end Home

end

end
end VC
