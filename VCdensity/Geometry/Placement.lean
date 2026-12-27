module

public import VCdensity.Types.Replacement

/-! # Placing witnesses and defining points -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## Changing single entries while preserving a product -/

section
variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {T : Set Ω} {a d t : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {F G : Finset ι} {U V : ι → Pack Ω} {i j : ι} {s : Pack Ω}

theorem Cross.change [DecidableEq ι] (h : M.Cross s F U) (hi : i ∈ F)
    (hs : M.Free a (s ⊔ (F.erase i).sup U)) (hc : M.Distant a ((F.erase i).sup U)) :
    M.Cross s F (Function.update U i a) := by
  have e (j) (hj : j ∈ F.erase i) : Function.update U i a j = U j :=
    Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
  have h' := ((h.sub (Finset.erase_subset i F)).congr e)
  rw [← Finset.insert_erase hi]
  apply h'.insert (Finset.notMem_erase _ _)
  · rwa [Function.update_self, Finset.sup_congr rfl e]
  intro j hj
  rw [Function.update_self, e _ hj]
  exact (hc.right (Finset.le_sup hj)).symm (h.single (Finset.mem_of_mem_erase hj)).inv

theorem Cross.rebuild [DecidableEq ι] (h : M.Cross s F U) {R Q : ι → Pack Ω → Prop}
    (hr : ∀ i ∈ F, R i (U i))
    (step : ∀ (V : ι → Pack Ω), M.Cross s F V → (∀ j ∈ F, R j (V j)) →
      ∀ (i : ι), i ∈ F → ∃ d : Pack Ω, R i d ∧ Q i d ∧
        M.Cross s F (Function.update V i d)) :
    ∃ V, M.Cross s F V ∧ (∀ i ∈ F, R i (V i)) ∧ ∀ i ∈ F, Q i (V i) := by
  suffices hh : ∀ G ⊆ F, ∃ V, M.Cross s F V ∧ (∀ i ∈ F, R i (V i)) ∧
      ∀ i ∈ G, Q i (V i) from hh F (Finset.Subset.refl _)
  intro G hg
  induction G using Finset.induction_on with
  | empty => exact ⟨U, h, hr, by simp⟩
  | insert i G hi ih =>
    obtain ⟨V, hV, hr, hq⟩ := ih ((Finset.subset_insert _ _).trans hg)
    obtain ⟨d, hd, hd', hc⟩ := step V hV hr i (hg (Finset.mem_insert_self _ _))
    refine ⟨_, hc, ?_, ?_⟩
    · intro j hj
      by_cases e : j = i
      · subst j; rwa [Function.update_self]
      rw [Function.update_of_ne e]
      exact hr j hj
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rwa [Function.update_self]
    rw [Function.update_of_ne (show j ≠ i from fun e => hi (e ▸ hj))]
    exact hq j hj

variable [Nonempty Ω] [Countable L.Symbols]

theorem Cross.freshen (h : M.Cross s F U) (T : ι → Pack Ω)
    (ht : ∀ i ∈ F, Tame L (T i)) (hc : Tame L C)
    (hu : ∀ i ∈ F, (U i).Fin ∧ Tame L (U i) ∧ M.Distant (U i) (T i) ∧ ¬M.Free (U i) (T i)) :
    ∃ V, M.Cross s F V ∧
      (∀ i ∈ F, (V i).Fin ∧ Tame L (V i) ∧ M.Distant (V i) (T i) ∧ ¬M.Free (V i) (T i)) ∧
      ∀ i ∈ F, M.Distant (V i) C := by
  classical
  apply h.rebuild (R := fun i a => a.Fin ∧ Tame L a ∧ M.Distant a (T i) ∧ ¬M.Free a (T i))
    (Q := fun _ a => M.Distant a C) hu
  intro V hv hr i hi
  obtain ⟨h₁, h₂, h₃, h₄⟩ := hr i hi
  have hs := hv i hi (F.erase i) (Finset.erase_subset _ _) (Finset.notMem_erase _ _)
  have he := Tame.fin_sup (F := F.erase i) (U := V)
    (fun j hj => (hr _ (Finset.mem_of_mem_erase hj)).2.1)
  obtain ⟨d, hf, ht', hd, hc', hn⟩ := strong h₁ h₂ hs h₃ h₄
    (((ht i hi).sup hc).sup he)
  exact ⟨d, ⟨hf, ht', hc'.right (le_sup_of_le_left le_sup_left), hn⟩,
    hc'.right (le_sup_of_le_left le_sup_right), hv.change hi hd (hc'.right le_sup_right)⟩

theorem Family.freshen (h : M.Family s t F U) (ht : Tame L t) (hc : Tame L C) :
    ∃ V, M.Family s t F V ∧ ∀ i ∈ F, M.Distant (V i) C := by
  obtain ⟨V, hv, he, h'⟩ := h.cross.freshen (fun _ => t) (fun _ _ => ht) hc
    (fun i hi => ⟨h.fin _ hi, h.tame _ hi, h.dist _ hi, h.fail _ hi⟩)
  exact ⟨V, ⟨hv, fun _ hi => (he _ hi).1, fun _ hi => (he _ hi).2.1,
    fun _ hi => (he _ hi).2.2.1, fun _ hi => (he _ hi).2.2.2⟩, h'⟩

end Home

end

/-! ## Preserving simultaneous freedoms at a limit of automorphisms -/

section
variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {S T : Set Ω}
    {a b d t : Pack Ω} {M : Home L Ω}

namespace Home

variable {F G H : Finset ι} {U : ι → Pack Ω} {i j : ι}

def AutLim (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω]
    (w : Ultrafilter ι) (Y : ι → Ω ≃[L] Ω) (f : Ω ≃[L] Ω) (S : Set Ω) (b : Pack Ω) :=
  TypeLimit L w
    (fun i => Sum.elim (Subtype.val : ↥S → Ω) (Y i ∘ (Subtype.val : ↥b → Ω)))
    (Sum.elim Subtype.val (f ∘ Subtype.val))

theorem AutLim.restrict {w : Ultrafilter ι} {Y : ι → Ω ≃[L] Ω}
    (h : AutLim L w Y f S b) (hs : T ⊆ S) (hd : d ≤ b) : AutLim L w Y f T d :=
  TypeLimit.elim h (Set.inclusion hs) (Set.inclusion hd)

theorem AutLim.free {w : Ultrafilter ι} {Y : ι → Ω ≃[L] Ω}
    (h : AutLim L w Y f (M.dom ∪ (a : Set Ω)) b) (hi : ∀ i, Fix (Y i) M.dom)
    (he : ∀ d : Pack Ω, d.Fin → d ≤ b → ∀ᶠ i in w, M.Free a (Y i • d)) :
    M.Free a (f • b) := by
  have step (d : Pack Ω) (hd : d.Fin) (hdb : d ≤ b) : M.Free a (f • d) := by
    obtain ⟨j, hj⟩ := (he d hd hdb).exists
    have same : SameAt L (M.dom ∪ (a : Set Ω)) (Y j ∘ (Subtype.val : ↥d → Ω))
        (f ∘ Subtype.val) := by
      apply TypeLimit.eq (TypeLimit.const _) (h.restrict Set.Subset.rfl hdb)
      filter_upwards [he d hd hdb] with i hi'
      have he' : M.Free a ((Y i).comp (Y j).symm • (Y j • d)) := by
        rwa [Pack.act_trans, Pack.act_symm]
      have hh := hj.preserves ((hi j).symm.trans (hi i)) he'
        (p := Y j ∘ (Subtype.val : ↥d → Ω)) (fun x => ⟨x.val, x.property, rfl⟩)
      simpa only [SameAt, Language.Equiv.comp_apply, Function.comp_def, Language.Equiv.symm_apply_apply] using hh
    obtain ⟨g, hg, hga, eg⟩ := M.move same
    have eq : g • (Y j • d) = f • d := by
      rw [← Pack.act_trans]
      exact Fix.agree (Fix.agree_of_eq eg)
    exact eq ▸ hj.act_right hg hga
  apply Free.finite_right
  intro d hd hdb
  have hh := step (f.symm • d) (hd.act f.symm)
    (by simpa only [Pack.act_symm] using Pack.act_le hdb f.symm)
  rwa [Pack.symm_act] at hh

theorem free_compact (M : Home L Ω) (t b : Pack Ω) (F : Finset ι) (U : ι → Pack Ω)
    (h : ∀ d : Pack Ω, d.Fin → d ≤ b →
      ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f t ∧ ∀ i ∈ F, M.Free (U i) (f • d)) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f t ∧ ∀ i ∈ F, M.Free (U i) (f • b) := by
  classical
  choose Y hy ht hf using fun G : Finset ↥b => h _ (b.face_fin G) (b.face_le G)
  let w := Ultrafilter.of (atTop : Filter (Finset ↥b))
  have hst : M.dom ∪ (t : Set Ω) ⊆ M.dom ∪ ((t ⊔ F.sup U : Pack Ω) : Set Ω) :=
    Set.union_subset_union_right _ (SetLike.coe_subset_coe.mpr le_sup_left)
  obtain ⟨f, hf', hl⟩ := M.large.aut (M.size_over (t ⊔ F.sup U)) (M.small ↥b)
    w Y Subtype.val (M.size_over t) (Eventually.of_forall (fun i => (hy i).union (ht i))) hst
  have hh : AutLim L w Y f (M.dom ∪ ((t ⊔ F.sup U : Pack Ω) : Set Ω)) b := hl
  refine ⟨f, hf'.left, hf'.right, fun i hi => ?_⟩
  apply AutLim.free (hh.restrict (Set.union_subset_union_right M.dom
    (SetLike.coe_subset_coe.mpr (le_sup_of_le_right (Finset.le_sup hi)))) le_rfl) hy
  intro d hd hdb
  obtain ⟨G, hG⟩ := Pack.covered hd hdb
  have ev : ∀ᶠ H : Finset ↥b in w, G ⊆ H :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  exact ev.mono fun H hH => (hf H i hi).right (Pack.act_le (hG.trans (show b.face G ≤ b.face H from Pack.of_le.mpr
    fun x => Pack.mem_of.mpr ⟨⟨x.val, hH x.property⟩, rfl⟩)) _)

end Home

end

/-! ## Simultaneous placement

The tuple being moved need only be tame and distant from the tests
in the indicated direction. It need not itself be invariant.
-/

section
variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a b t : Pack Ω}
    {M : Home L Ω}

namespace Home

variable {F G H : Finset ι} {U V : ι → Pack Ω} {i j : ι} {s : Pack Ω} {n r : ℕ}

variable [Nonempty Ω]

theorem best_family (M : Home L Ω) (s t : Pack Ω) (hr : Low L r a) (ha : t ≤ s ⊔ a) :
    ∃ (G : Finset ℕ) (V : ℕ → Pack Ω), M.Family s t G V ∧
      ∀ (H : Finset ℕ) (Z : ℕ → Pack Ω), M.Family s t H Z → H.card ≤ G.card := by
  let P := fun n => ∃ (G : Finset ℕ) (V : ℕ → Pack Ω), M.Family s t G V ∧ G.card = n
  obtain ⟨n, ⟨G, V, h, rfl⟩, hn⟩ := greatest (P := P) (n := r)
    ⟨0, ∅, fun _ => ⊥, Family.empty _ _ _ _, rfl⟩
    (by rintro n ⟨_, _, h, rfl⟩; exact h.bound hr ha)
  exact ⟨G, V, h, fun H Z h' => hn _ ⟨H, Z, h', rfl⟩⟩

variable [Countable L.Symbols]

theorem sim_fin (hb : b.Fin) (ht : Tame L b)
    (hu : ∀ i ∈ F, (U i).Fin) (ht' : ∀ i ∈ F, Tame L (U i))
    (hs : ∀ i ∈ F, M.Free (U i) s) (hd : ∀ i ∈ F, M.Distant (U i) b) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f s ∧ ∀ i ∈ F, M.Free (U i) (f • b) := by
  obtain ⟨_, hr⟩ := ht.low hb
  obtain ⟨G, V, h, hm⟩ := M.best_family s b hr le_sup_right
  obtain ⟨V, h, hv⟩ := h.freshen ht (Tame.fin_sup ht')
  obtain ⟨g, hg, hgs, hg'⟩ := h.cross.free.extend (F.sup U)
  have hc := h.cross.distant hv
  refine ⟨g, hg, hgs, fun i hi => ?_⟩
  have hd' := hc.right (Finset.le_sup hi)
  have he := (hd'.symm (hs i hi).inv).act_left hg.symm
  have h₀ := hg'.act hg.symm
  rw [Pack.act_symm, Pack.act_sup, hgs.symm.act] at h₀
  have hf := ((hs i hi).act_left hg.symm hgs.symm).swap
    (h₀.right (sup_le_sup le_rfl (Pack.act_le (Finset.le_sup hi) _))) he
  by_contra hn
  have hn' : ¬M.Free (g.symm • U i) b := by
    intro hh
    have h' := hh.act hg
    rw [Pack.symm_act] at h'
    exact hn h'
  obtain ⟨j, hj⟩ := fresh_index G
  have hh := hm _ _ (h.insert hj ((hu i hi).act _) ((ht' i hi).act _)
    ((hd i hi).act_left hg.symm) hn' hf he)
  rw [Finset.card_insert_of_notMem hj] at hh
  exact Nat.not_succ_le_self _ hh

theorem simultaneous (ht : Tame L b) (hu : ∀ i ∈ F, (U i).Fin)
    (ht' : ∀ i ∈ F, Tame L (U i)) (hs : ∀ i ∈ F, M.Free (U i) s)
    (hd : ∀ i ∈ F, M.Distant (U i) b) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f s ∧ ∀ i ∈ F, M.Free (U i) (f • b) :=
  M.free_compact s b F U fun _ hd' he =>
    sim_fin hd' (ht.mono he) hu ht' hs fun i hi => (hd i hi).right he

end Home

end

/-! ## Extensions, probes and witnesses

The order of the arguments is base, target, witness. An extension
need not be finite. We keep the two directions of relative
independence explicit even for probes.
-/

section
variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b c d u : Pack Ω}
    {M : Home L Ω} {B C : Pack Ω}

namespace Home

variable {F G H : Finset ι} {U : ι → Pack Ω} {i : ι} {s : Pack Ω} {r : ℕ}

structure Ext (M : Home L Ω) (C u : Pack Ω) : Prop where
  tame : Tame L u
  free : M.Free u C
  dist : M.Distant u C

structure Probe (M : Home L Ω) (C u : Pack Ω) : Prop extends M.Ext C u where
  fin : u.Fin

structure Witness (M : Home L Ω) (C a d : Pack Ω) : Prop where
  fin : d.Fin
  tame : Tame L d
  free : M.Free d C
  dist : M.Distant d (C ⊔ a)
  fail : ¬M.Free d (C ⊔ a)

structure Apart (M : Home L Ω) (C a b : Pack Ω) : Prop where
  fst : M.Free a (C ⊔ b)
  snd : M.Free b (C ⊔ a)

namespace Apart

theorem of_free (ha : M.Free a C) (hb : M.Free b (C ⊔ a)) (hd : M.Distant a b) :
    M.Apart C a b := ⟨ha.swap hb hd, hb⟩

@[symm] theorem symm (h : M.Apart C a b) : M.Apart C b a := ⟨h.snd, h.fst⟩
theorem indep (h : M.Apart C a b) : M.Indep a b :=
  ⟨h.fst.right le_sup_right, h.snd.right le_sup_right⟩
theorem dist (h : M.Apart C a b) : M.Distant a b := h.indep.distant
theorem mono (h : M.Apart C a b) (hc : c ≤ a) (hd : d ≤ b) : M.Apart C c d :=
  ⟨h.fst.mono hc (sup_le_sup le_rfl hd), h.snd.mono hd (sup_le_sup le_rfl hc)⟩
theorem act (h : M.Apart C a b) (hf : Fix f M.dom) : M.Apart (f • C) (f • a) (f • b) := by
  constructor <;> simp only [← Pack.act_sup]
  · exact h.fst.act hf
  exact h.snd.act hf

theorem add (h : M.Apart C a b) (hu : M.Apart (C ⊔ b) a u) : M.Apart C a (b ⊔ u) := by
  have he := hu.snd
  rw [sup_right_comm] at he
  exact ⟨sup_assoc C b u ▸ hu.fst, h.snd.product he⟩

end Apart

namespace Ext

theorem bot (M : Home L Ω) (C : Pack Ω) : M.Ext C ⊥ :=
  ⟨(Low.bot L Ω).tame, M.bot_free _, M.bot_distant _⟩
theorem mono (h : M.Ext C u) (hC : B ≤ C) (hv : a ≤ u) : M.Ext B a :=
  ⟨h.tame.mono hv, h.free.mono hv hC, h.dist.mono hv hC⟩
theorem sub (h : M.Ext C u) (hv : a ≤ u) : M.Ext C a := h.mono le_rfl hv
theorem base (h : M.Ext C u) (hv : B ≤ C) : M.Ext B u := h.mono hv le_rfl
theorem act (h : M.Ext C u) (hf : Fix f M.dom) : M.Ext (f • C) (f • u) :=
  ⟨h.tame.act _, h.free.act hf, h.dist.act hf⟩
theorem fix (h : M.Ext C u) (hf : Fix f M.dom) (hc : Fix f C) : M.Ext C (f • u) :=
  hc.act ▸ h.act hf
theorem add (h : M.Ext C u) (hv : M.Ext (C ⊔ u) b) : M.Ext C (u ⊔ b) :=
  ⟨h.tame.sup hv.tame, h.free.product hv.free, h.dist.product
    (hv.dist.right le_sup_left) (hv.free.right le_sup_right)⟩
theorem apart (h : M.Ext C u) (hv : M.Ext (C ⊔ u) b) : M.Apart C u b :=
  Apart.of_free h.free hv.free ((hv.dist.right le_sup_right).symm h.free.inv)
theorem extend (h : M.Ext C u) (hv : M.Ext C b) (he : M.Apart C b u) :
    M.Ext (C ⊔ u) b := ⟨hv.tame, he.fst, hv.dist.add h.free he.dist⟩

end Ext

namespace Probe

theorem bot (M : Home L Ω) (C : Pack Ω) : M.Probe C ⊥ :=
  ⟨Ext.bot _ _, Pack.fin_bot⟩
theorem mono (h : M.Probe C u) (hC : B ≤ C) (hv : a ≤ u) : M.Probe B a :=
  ⟨h.toExt.mono hC hv, h.fin.mono hv⟩
theorem sub (h : M.Probe C u) (hv : a ≤ u) : M.Probe C a := h.mono le_rfl hv
theorem act (h : M.Probe C u) (hf : Fix f M.dom) : M.Probe (f • C) (f • u) :=
  ⟨h.toExt.act hf, h.fin.act _⟩
theorem fix (h : M.Probe C u) (hf : Fix f M.dom) (hc : Fix f C) : M.Probe C (f • u) :=
  hc.act ▸ h.act hf
theorem product (h : M.Probe C a) (hb : M.Probe C b) (hf : M.Free b (C ⊔ a)) :
    M.Probe C (a ⊔ b) := ⟨⟨h.tame.sup hb.tame, h.free.product hf,
      h.dist.product hb.dist (hf.right le_sup_right)⟩, h.fin.sup hb.fin⟩
theorem extend (h : M.Probe C b) (hu : M.Ext C u) (he : M.Apart C b u) :
    M.Probe (C ⊔ u) b := ⟨hu.extend h.toExt he, h.fin⟩
theorem low (h : M.Probe C u) : ∃ r, Low L r u := h.tame.low h.fin

end Probe

namespace Witness

theorem probe (h : M.Witness C a d) : M.Probe C d :=
  ⟨⟨h.tame, h.free, h.dist.right le_sup_left⟩, h.fin⟩
theorem act (h : M.Witness C a d) (hf : Fix f M.dom) :
    M.Witness (f • C) (f • a) (f • d) := by
  refine ⟨h.fin.act f, h.tame.act f, h.free.act hf, ?_, ?_⟩
  · rw [← Pack.act_sup]; exact h.dist.act hf
  rw [← Pack.act_sup]; exact fun hh => h.fail (hh.undo hf)

theorem fix (h : M.Witness C a d) (hf : Fix f M.dom) (hc : Fix f (C ⊔ a : Pack Ω)) :
    M.Witness C a (f • d) := by
  simpa only [(hc.le le_sup_left).act, (hc.le le_sup_right).act] using h.act hf

theorem extend (h : M.Witness C a d) (hu : M.Free u (C ⊔ a)) (he : M.Apart C d u) :
    M.Witness (C ⊔ u) a d := by
  refine ⟨h.fin, h.tame, he.fst, ?_, fun hh => h.fail (hh.right (sup_le_sup le_sup_left le_rfl))⟩
  rw [sup_right_comm]
  exact h.dist.add hu he.dist

theorem fresh [Nonempty Ω] [Countable L.Symbols] (h : M.Witness C a d)
    (ht : Tame L (C ⊔ a)) (hb : Tame L B) (hs : M.Free d (C ⊔ s)) :
    ∃ e, M.Witness C a e ∧ M.Distant e B ∧ M.Free e (C ⊔ s) := by
  obtain ⟨e, he, he', hf, hd, hn⟩ := strong h.fin h.tame hs h.dist h.fail (ht.sup hb)
  exact ⟨e, ⟨he, he', hf.right le_sup_left, hd.right le_sup_left, hn⟩, hd.right le_sup_right, hf⟩

end Witness

theorem Cross.probe (h : M.Cross C F U) (hp : ∀ i ∈ F, M.Probe C (U i)) :
    M.Probe C (F.sup U) := ⟨⟨Tame.fin_sup fun i hi => (hp i hi).tame, h.free,
      h.distant fun i hi => (hp i hi).dist⟩, Pack.fin_sup fun i hi => (hp i hi).fin⟩

theorem Cross.apart (h : M.Cross C F U) (hg : G ⊆ F) (hh : H ⊆ F) (hd : Disjoint G H) :
    M.Apart C (G.sup U) (H.sup U) :=
  ⟨(h.split hh hg hd.symm).free, (h.split hg hh hd).free⟩

end Home

end

/-! ## Points and the sets controlled by probes

We express weight at most one by the incompatibility of two
independent witnesses. All exceptional types in the definition of a
point are combined into one countable tuple.
-/

section
variable {L : Language.{0, 0}} {Ω : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a d t u : Pack Ω}
    {M : Home L Ω} {B C : Pack Ω}

namespace Home

variable {s z : Pack Ω} {r : ℕ}

def Narrow (M : Home L Ω) (C a : Pack Ω) :=
  ∀ ⦃d e⦄, M.Witness C a d → M.Witness C a e → M.Apart C d e → False

def Safe (M : Home L Ω) (C a z : Pack Ω) :=
  ∀ ⦃u⦄, M.Ext (C ⊔ a) u → M.Distant u z → M.Narrow (C ⊔ u) a

structure Point (M : Home L Ω) (C a : Pack Ω) : Prop where
  fin : a.Fin
  tame : Tame L (C ⊔ a)
  has : ∃ d, M.Witness C a d
  stable : ∃ z, Tame L z ∧ M.Safe C a z

def region (M : Home L Ω) (C u : Pack Ω) : Set (Pack Ω) :=
  {a | M.Point C a ∧ ∀ ⦃d⦄, M.Witness C a d → ¬M.Free d (C ⊔ u)}

theorem Narrow.act (h : M.Narrow C a) (hf : Fix f M.dom) :
    M.Narrow (f • C) (f • a) := by
  intro d e hd he ha
  exact h (by simpa only [Pack.act_symm] using hd.act hf.symm : M.Witness C a (f.symm • d))
    (by simpa only [Pack.act_symm] using he.act hf.symm : M.Witness C a (f.symm • e))
    (by simpa only [Pack.act_symm] using ha.act hf.symm)

theorem Safe.act (h : M.Safe C a z) (hf : Fix f M.dom) :
    M.Safe (f • C) (f • a) z := by
  intro u hu hd
  have he : M.Ext (C ⊔ a) (f.symm • u) := by
    simpa only [Pack.act_sup, Pack.act_symm] using hu.act hf.symm
  simpa only [Pack.act_sup, Pack.symm_act] using (h he (hd.act_left hf.symm)).act hf

theorem Safe.extend (h : M.Safe C a z) (hu : M.Ext (C ⊔ a) u) (hd : M.Distant u z) :
    M.Safe (C ⊔ u) a z := by
  intro v hv hv'
  rw [sup_right_comm] at hv
  have he := h (hu.add hv) (hd.product hv' (hv.free.right le_sup_right))
  rwa [sup_assoc]

namespace Point

theorem narrow (h : M.Point C a) : M.Narrow C a := by
  obtain ⟨_, _, hs⟩ := h.stable
  simpa only [sup_bot_eq] using hs (Ext.bot _ _) (M.bot_distant _)

theorem base (h : M.Point C a) : Tame L C := h.tame.mono le_sup_left
theorem self (h : M.Point C a) : Tame L a := h.tame.mono le_sup_right
theorem low (h : M.Point C a) : ∃ r, Low L r a := h.self.low h.fin

theorem act (h : M.Point C a) (hf : Fix f M.dom) : M.Point (f • C) (f • a) := by
  obtain ⟨d, hd⟩ := h.has
  obtain ⟨z, hz, hs⟩ := h.stable
  exact ⟨h.fin.act _, by rw [← Pack.act_sup]; exact h.tame.act _,
    ⟨_, hd.act hf⟩, ⟨z, hz, hs.act hf⟩⟩

theorem fix (h : M.Point C a) (hf : Fix f M.dom) (hc : Fix f C) : M.Point C (f • a) :=
  hc.act ▸ h.act hf

theorem extend (h : M.Point C a) (hz : Tame L z) (hs : M.Safe C a z)
    (hu : M.Ext (C ⊔ a) u) (hd : M.Distant u z) (he : M.Witness (C ⊔ u) a d) :
    M.Point (C ⊔ u) a :=
  ⟨h.fin, by rw [sup_right_comm]; exact h.tame.sup hu.tame, ⟨d, he⟩, ⟨z, hz, hs.extend hu hd⟩⟩

theorem escape (h : M.Point C a) (hn : a ∉ M.region C u) :
    ∃ d, M.Witness C a d ∧ M.Free d (C ⊔ u) := by
  by_contra hh
  exact hn ⟨h, fun d hd he => hh ⟨d, hd, he⟩⟩

end Point

theorem region_mono (M : Home L Ω) (C : Pack Ω) (h : u ≤ t) :
    M.region C u ⊆ M.region C t :=
  fun _ ha => ⟨ha.1, fun _ hh he => ha.2 hh (he.right (sup_le_sup le_rfl h))⟩

theorem region_act (hf : Fix f M.dom) (h : a ∈ M.region C u) :
    f • a ∈ M.region (f • C) (f • u) := by
  refine ⟨h.1.act hf, fun d hd he => ?_⟩
  apply h.2 (d := f.symm • d)
  · simpa only [Pack.act_symm] using hd.act hf.symm
  simpa only [Pack.act_sup, Pack.act_symm] using he.act hf.symm

theorem region_fix (hf : Fix f M.dom) (hc : Fix f C) (h : a ∈ M.region C u) :
    f • a ∈ M.region C (f • u) := by simpa only [hc.act] using region_act hf h

variable [Nonempty Ω] [Countable L.Symbols]

theorem Point.fresh (h : M.Point C a) (hb : Tame L B) :
    ∃ d, M.Witness C a d ∧ M.Distant d B := by
  obtain ⟨d, hd⟩ := h.has
  obtain ⟨e, he, he', _⟩ := hd.fresh h.tame hb (s := ⊥) (by simpa using hd.free)
  exact ⟨e, he, he'⟩

theorem Point.outside (h : M.Point C a) (hu : Tame L u) (hf : M.Free u (C ⊔ a)) :
    a ∉ M.region C u := by
  obtain ⟨d, hd, he⟩ := h.fresh hu
  obtain ⟨f, hf', hfa, h'⟩ := hf.extend_right d
  have hh := hd.fix hf' hfa
  intro hm
  exact hm.2 hh (hh.free.swap (h'.right (sup_le_sup le_sup_left le_rfl)) (he.act_left hf'))

theorem Point.inside (h : M.Point C a) (hd : M.Witness C a d) : a ∈ M.region C d := by
  refine ⟨h, fun e he hf => ?_⟩
  obtain ⟨e', he', hh, h'⟩ := he.fresh h.tame hd.tame hf
  exact h.narrow hd he' (Apart.of_free hd.free h' (hh.symm hd.free.inv))

theorem Point.free_of_outside (h : M.Point C a) (hu : M.Ext C u)
    (hd : M.Distant u (C ⊔ a)) (hn : a ∉ M.region C u) : M.Free u (C ⊔ a) := by
  apply Free.finite_left
  intro d hf hdu
  by_contra hh
  have he := h.inside ⟨hf, hu.tame.mono hdu, hu.free.left hdu, hd.left hdu, hh⟩
  exact hn (M.region_mono C hdu he)

end Home

end

end
end VC
