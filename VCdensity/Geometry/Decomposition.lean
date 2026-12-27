module

public import VCdensity.Geometry.Orbits
public import VCdensity.Geometry.Regularity

/-! # Maximal decomposition over a parameter set -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## Maximizing independent witness lists -/

section
variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b d t u : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {F G : Finset ι} {U V : ι → Pack Ω} {i j : ι} {n r : ℕ}

variable {X Y Z R : Pack Ω}

theorem Family.of_witnesses (h : M.Cross C F U)
    (hw : ∀ i ∈ F, M.Witness C X (U i)) : M.Family C (C ⊔ X) F U :=
  ⟨h, fun _ he => (hw _ he).fin, fun _ he => (hw _ he).tame,
    fun _ he => (hw _ he).dist, fun _ he => (hw _ he).fail⟩

theorem Family.witness (h : M.Family C (C ⊔ X) F U) (hi : i ∈ F) : M.Witness C X (U i) :=
  ⟨h.fin _ hi, h.tame _ hi, h.cross.single hi, h.dist _ hi, h.fail _ hi⟩

theorem Family.probe (h : M.Family C (C ⊔ X) F U) : M.Probe C (F.sup U) :=
  h.cross.probe fun _ hi => (h.witness hi).probe

theorem Family.extend (h : M.Family C (C ⊔ X) F U) (hx : M.Free u (C ⊔ X))
    (ha : M.Apart C (F.sup U) u) : M.Family (C ⊔ u) (C ⊔ u ⊔ X) F U :=
  Family.of_witnesses (h.cross.restore ha.fst) fun _ hi =>
    (h.witness hi).extend hx (ha.mono (Finset.le_sup hi) le_rfl)

theorem Family.append [DecidableEq ι] (h : M.Family C (C ⊔ X) F U) (hi : i ∉ F)
    (hw : M.Witness C X d) (ha : M.Apart C (F.sup U) d) :
    M.Family C (C ⊔ X) (Insert.insert i F) (Function.update U i d) :=
  h.insert hi hw.fin hw.tame hw.dist hw.fail ha.snd ha.symm.dist

theorem Family.act (h : M.Family C t F U) (hf : Fix f M.dom) :
    M.Family (f • C) (f • t) F (fun i => f • U i) :=
  ⟨h.cross.act hf, fun _ hi => (h.fin _ hi).act _, fun _ hi => (h.tame _ hi).act _,
    fun _ hi => (h.dist _ hi).act hf, fun _ hi he => h.fail _ hi (he.undo hf)⟩

theorem Family.toNat (h : M.Family C (C ⊔ X) F U) :
    ∃ (G : Finset ℕ) (V : ℕ → Pack Ω), M.Family C (C ⊔ X) G V ∧ G.card = F.card := by
  classical
  let e (i : ↥F) := (F.equivFin i).val
  have hi : Function.Injective e := Fin.val_injective.comp F.equivFin.injective
  let V := Function.extend e (U ∘ Subtype.val) (fun _ => ⊥)
  have he (i : ↥F) : V (e i) = U i := hi.extend_apply _ _ _
  have hs : M.Cross C F.attach (V ∘ e) :=
    (h.cross.reindex (e := Subtype.val) (F := F.attach) (Subtype.val_injective.injOn)
      (fun i _ => i.property)).congr (fun i _ => he i)
  refine ⟨_, _, Family.of_witnesses hs.image ?_, by
    rw [Finset.card_image_of_injective _ hi, Finset.card_attach]⟩
  intro i hi
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hi
  rw [he]
  exact h.witness j.property

def Bound (M : Home L Ω) (C X : Pack Ω) (n : ℕ) :=
  ∀ ⦃F : Finset ℕ⦄ ⦃U : ℕ → Pack Ω⦄, M.Family C (C ⊔ X) F U → F.card ≤ n

theorem Bound.card (h : M.Bound C X n) (hf : M.Family C (C ⊔ X) F U) : F.card ≤ n := by
  obtain ⟨G, V, hG, e⟩ := hf.toNat
  exact e ▸ h hG

theorem Bound.act (h : M.Bound C X n) (hf : Fix f M.dom) :
    M.Bound (f • C) (f • X) n := by
  intro F U hU
  have hh := hU.act hf.symm
  rw [Pack.act_sup, Pack.act_symm, Pack.act_symm] at hh
  exact h hh

theorem Bound.tight {G : Finset ℕ} {V : ℕ → Pack Ω}
    (h : M.Bound C X (G.card+1)) (hg : M.Family C (C ⊔ X) G V) : M.Tight C X (G.sup V) := by
  intro a b ha hb he hd
  obtain ⟨i, hi⟩ := fresh_index G
  let W := Function.update V i a
  have hi' := hg.append hi ha (hd.mono le_rfl le_sup_left)
  obtain ⟨j, hj⟩ := fresh_index (insert i G)
  have eq : (insert i G).sup W = G.sup V ⊔ a := by
    rw [Finset.sup_insert, show W i = a from Function.update_self _ _ _, sup_comm]
    exact congrArg (· ⊔ a) (Finset.sup_congr rfl fun k hk =>
      Function.update_of_ne (show k ≠ i from fun he => hi (he ▸ hk)) _ _)
  have hd' := he.symm.shift (by rwa [sup_comm b a] : M.Apart C (G.sup V) (b ⊔ a))
  have hs := h (hi'.append hj hb (by rw [eq]; exact hd'.symm))
  rw [Finset.card_insert_of_notMem hj, Finset.card_insert_of_notMem hi] at hs
  exact Nat.not_succ_le_self _ hs

theorem maximize [Nonempty Ω] (hi : M.Inv X) (hr : Low L r X) (Z : Pack Ω) :
    ∃ n, (∃ (C : Pack Ω) (F : Finset ℕ) (U : ℕ → Pack Ω),
      M.Allowed X Z C ∧ M.Family C (C ⊔ X) F U ∧ F.card = n) ∧
      ∀ ⦃C⦄, M.Allowed X Z C → M.Bound C X n := by
  let P (n) := ∃ (C : Pack Ω) (F : Finset ℕ) (U : ℕ → Pack Ω),
    M.Allowed X Z C ∧ M.Family C (C ⊔ X) F U ∧ F.card = n
  have h₀ : P 0 := ⟨⊥, ∅, fun _ => ⊥, Allowed.bot hi _, Family.empty _ _ _ _, rfl⟩
  have hh (n) (hn : P n) : n ≤ r := by
    obtain ⟨_, _, _, _, h, rfl⟩ := hn
    exact h.bound hr le_rfl
  obtain ⟨n, hn, hm⟩ := greatest (P := P) ⟨_, h₀⟩ hh
  exact ⟨n, hn, fun C hc F U h => hm _ ⟨C, F, U, hc, h, rfl⟩⟩

end Home

end

/-! ## Persistence of a mark -/

section
variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {a c d u : Pack Ω} {M : Home L Ω}
    {C : Pack Ω}

namespace Home

variable {F G : Finset ι} {U : ι → Pack Ω} {i : ι} {z : Pack Ω}

variable {X Y Z R : Pack Ω}

def Mark (M : Home L Ω) (C X d : Pack Ω) :=
  ∃ a, a ∈ M.region C X ∧ M.Witness C a d

variable [Nonempty Ω] [Countable L.Symbols]

theorem Probe.avoid (hx : M.Probe C X) (ha : a ∈ M.region C X)
    (hu : M.Ext C u) (he : M.Distant u (C ⊔ a)) (hf : M.Free u (C ⊔ X)) :
    M.Free u (C ⊔ a) := by
  apply Free.finite_left
  intro d hd hdu
  have hp : M.Probe C d := ⟨hu.sub hdu, hd⟩
  by_contra hn
  have ha' := ha.1.inside (d := d) ⟨hd, hp.tame, hp.free, he.left hdu, hn⟩
  have hh := hx.separate hp (hf.left hdu)
  exact (hh ha.1.single ha.1.single (Set.singleton_subset_iff.mpr ha)
    (Set.singleton_subset_iff.mpr ha')).disj.le_bot ⟨rfl, rfl⟩

omit [Nonempty Ω] [Countable L.Symbols] in
theorem keep_region (ha : a ∈ M.region C X) (hp : M.Point (C ⊔ u) a)
    (hu : M.Ext (C ⊔ a) u) (hf : M.Free u (C ⊔ X)) : a ∈ M.region (C ⊔ u) X := by
  refine ⟨hp, fun d hd hh => ?_⟩
  rw [sup_right_comm] at hh
  have he := hf.product hh
  have ext := (hu.base le_sup_left).add hd.probe.toExt
  have hd' := hd.dist
  rw [sup_right_comm] at hd'
  have hdist := hu.dist.product (hd'.right le_sup_left) (hd.free.right le_sup_right)
  have h' : M.Free (u ⊔ d) (C ⊔ a) := by
    apply Free.finite_left
    intro e hfin hle
    by_contra hn
    exact ha.2 (d := e) ⟨hfin, ext.tame.mono hle, ext.free.left hle, hdist.left hle, hn⟩ (he.left hle)
  apply hd.fail
  rw [sup_right_comm]
  exact h'.split (hd.free.right le_sup_right)

theorem Mark.protect (h : M.Mark C X d) (hx : M.Probe C X) :
    ∃ z, Tame L z ∧ ∀ ⦃u⦄, M.Ext C u → M.Distant u z → M.Free u (C ⊔ X) →
      M.Apart C d u → M.Mark (C ⊔ u) X d := by
  obtain ⟨a, ha, hd⟩ := h
  obtain ⟨z, hz, hs⟩ := ha.1.stable
  refine ⟨_, ha.1.tame.sup hz, fun u hu he hf hdu => ?_⟩
  have hca := he.right le_sup_left
  have hf' := hx.avoid ha hu hca hf
  have ext : M.Ext (C ⊔ a) u := ⟨hu.tame, hf', hca⟩
  have hd' := hd.extend hf' hdu
  have hp := ha.1.extend hz hs ext (he.right le_sup_right) hd'
  exact ⟨a, keep_region ha hp ext hf, hd'⟩

theorem protect_all (hx : M.Probe C X) (hz : Tame L Z)
    (hg : G ⊆ F) (hm : ∀ i ∈ G, M.Mark C X (U i)) (c : Pack Ω) :
    ∃ z, Z ≤ z ∧ Tame L z ∧ ∀ ⦃u⦄, M.Admissible C X (F.sup U) c z u →
      ∀ i ∈ G, M.Mark (C ⊔ u) X (U i) := by
  choose y hy ht using fun i : ↥G => (hm i i.property).protect hx
  refine ⟨_, le_sup_left, hz.sup (Tame.join hy), fun u hu i hi => ?_⟩
  exact ht ⟨i, hi⟩ hu.ext (hu.fresh.right (le_sup_of_le_right (Pack.le_join _ _)))
    hu.obj.snd (hu.rest.mono (Finset.le_sup (hg hi)) le_rfl)

end Home

end

/-! ## Increasing the number of marks -/

section
variable {L : Language.{0, 0}} {Ω : Type} [L.Structure Ω] {c d u : Pack Ω} {M : Home L Ω}
    {B C : Pack Ω}

namespace Home

variable {F G H : Finset ℕ} {U V : ℕ → Pack Ω} {i j m n r : ℕ} {X Z z : Pack Ω}

variable [Nonempty Ω] [Countable L.Symbols]

theorem improve (hx : M.Probe C X) (hc : M.Allowed X Z C) (hz : Tame L Z)
    (hf : M.Family C (C ⊔ X) F U) (hw : M.Witness C X c)
    (ha : M.Apart C (F.sup U) c) (hg : G ⊆ F) (hm : ∀ i ∈ G, M.Mark C X (U i))
    (hmax : ∀ ⦃B⦄, M.Allowed X Z B → M.Bound B X (F.card+1)) :
    ∃ B d, M.Allowed X Z B ∧ M.Family B (B ⊔ X) F U ∧
      (∀ i ∈ G, M.Mark B X (U i)) ∧ M.Witness B X d ∧ M.Apart B (F.sup U) d ∧ M.Mark B X d := by
  obtain ⟨z, hZ, hz', hp⟩ := protect_all hx hz hg hm c
  obtain ⟨_, hr⟩ := hw.probe.low
  obtain ⟨v, hv, he⟩ := Admissible.stabilize hx.free ha.fst hr z
  have hb := hv.allowed hc hZ
  have hd := hf.extend hv.obj.snd hv.rest
  have hreg : M.Regular (C ⊔ v) X (F.sup U) c z := by
    refine ⟨hb.tame.sup hw.tame, hz', hx.extend hv.ext hv.obj, hd.probe, hv.keep, he, ?_⟩
    intro u hu
    have hab := (hv.add hu).allowed hc hZ
    rw [← sup_assoc] at hab
    exact (hmax hab).tight (hd.extend hu.obj.snd hu.rest)
  have hxc := (hw.dist.right le_sup_right).symm hx.free.inv
  have hd' := hx.dist.add hw.free hxc
  have hn : ¬M.Free X (C ⊔ c) := fun hh => hw.fail (hw.free.swap hh (hw.dist.right le_sup_right))
  obtain ⟨d, h₁, h₂, h₃, h₄⟩ := hreg.mark hw.fin (sup_le_sup le_sup_left le_rfl) hd' hn
  exact ⟨_, d, hb, hd, hp hv, h₁, h₂, c, h₃, h₄⟩

def Scored (M : Home L Ω) (X Z : Pack Ω) (n m : ℕ) :=
  ∃ (C : Pack Ω) (F G : Finset ℕ) (U : ℕ → Pack Ω),
    M.Allowed X Z C ∧ M.Family C (C ⊔ X) F U ∧ G ⊆ F ∧
    (∀ i ∈ G, M.Mark C X (U i)) ∧ F.card = n ∧ G.card = m

theorem Scored.step (h : M.Scored X Z n m) (he : m < n)
    (hr : Low L r X) (hz : Tame L Z)
    (hmax : ∀ ⦃B⦄, M.Allowed X Z B → M.Bound B X n) : M.Scored X Z n (m+1) := by
  obtain ⟨C, F, G, U, hc, hf, hg, hm, rfl, rfl⟩ := h
  obtain ⟨i, hi, hi'⟩ := Finset.exists_mem_notMem_of_card_lt_card he
  have hs : G ⊆ F.erase i := Finset.subset_erase.mpr ⟨hg, hi'⟩
  have ha := (hf.cross.single_out hi).symm
  have eq : (F.erase i).card + 1 = F.card := Finset.card_erase_add_one hi
  obtain ⟨B, d, hb, hf', hm', hw, ha', hd⟩ :=
    improve (hc.probe hr.fin hr.tame) hc hz (hf.sub (Finset.erase_subset i F))
      (hf.witness hi) ha hs hm (by rw [eq]; exact hmax)
  have hh := hf'.append (Finset.notMem_erase _ _) hw ha'
  rw [Finset.insert_erase hi] at hh
  refine ⟨B, F, insert i G, _, hb, hh, Finset.insert_subset hi hg, ?_, rfl, Finset.card_insert_of_notMem hi'⟩
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · rwa [Function.update_self]
  rw [Function.update_of_ne (show j ≠ i from fun h => hi' (h ▸ hj))]
  exact hm' j hj

theorem all_marked (hi : M.Inv X) (hr : Low L r X) (hz : Tame L Z) :
    ∃ (C : Pack Ω) (F : Finset ℕ) (U : ℕ → Pack Ω), M.Allowed X Z C ∧
      M.Family C (C ⊔ X) F U ∧ (∀ i ∈ F, M.Mark C X (U i)) ∧ M.Bound C X F.card := by
  obtain ⟨n, ⟨C, F, U, hc, hf, hF⟩, hmax⟩ := maximize hi hr Z
  have h (m : ℕ) (he : m ≤ n) : M.Scored X Z n m := by
    induction m with
    | zero => exact ⟨C, F, ∅, U, hc, hf, Finset.empty_subset _, by simp, hF, rfl⟩
    | succ m ih => exact (ih (by omega)).step he hr hz hmax
  obtain ⟨B, H, G, V, hb, hh, hg, hm, hH, hG⟩ := h n le_rfl
  have eq : G = H := Finset.eq_of_subset_of_card_le hg (by omega)
  exact ⟨B, H, V, hb, hh, eq ▸ hm, by rw [hH]; exact hmax hb⟩

end Home

end

/-! ## A decomposition of maximal size -/

section
variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a t : Pack Ω}
    {M : Home L Ω} {A C : Pack Ω}

namespace Home

variable {F H : Finset ι} {U V : ι → Pack Ω} {i j : ι} {n r : ℕ}

variable {X Y Z R : Pack Ω}

open scoped Classical

theorem Cross.members (h : M.Cross C F U) (hi : i ∈ F) (hj : j ∈ F) (hne : i ≠ j) :
    M.Apart C (U i) (U j) := by
  simpa only [Finset.sup_singleton] using h.apart (Finset.singleton_subset_iff.mpr hi)
    (Finset.singleton_subset_iff.mpr hj) (Finset.disjoint_singleton_left.mpr
      (fun h => hne (Finset.mem_singleton.mp h)))

theorem Cross.joint (h : M.Cross C F U) {P : ι → Pack Ω}
    (hp : ∀ i ∈ F, M.Point C (P i)) (hw : ∀ i ∈ F, M.Witness C (P i) (U i)) :
    M.Joint C (F.image P) ∧ Set.InjOn P (F : Set ι) := by
  have hi : Set.InjOn P (F : Set ι) := by
    intro i hi j hj he
    by_contra hn
    exact (hp _ hi).narrow (hw _ hi) (he.symm ▸ hw j hj) (h.members hi hj hn)
  let e := P ∘ (Subtype.val : ↥F → ι)
  have he : Function.Injective e := fun _ _ hh =>
    Subtype.ext (hi (Subtype.property _) (Subtype.property _) hh)
  let V := Function.extend e (U ∘ Subtype.val) (fun _ => ⊥)
  have hv (i) (hi : i ∈ F) : V (P i) = U i := he.extend_apply _ _ ⟨i, hi⟩
  have h' := h.congr (V := V ∘ P) hv
  refine ⟨⟨V, h'.image, ?_, ?_⟩, hi⟩
  · intro a ha
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
    exact hp _ hi
  intro a ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  rw [hv _ hi]
  exact hw _ hi

variable [Nonempty Ω] [Countable L.Symbols]

omit [Nonempty Ω] [Countable L.Symbols] in
theorem region_family {H : Finset (Pack Ω)} {W : Pack Ω → Pack Ω}
    (h : M.Covers C H W) (he : (H : Set _) ⊆ M.region C X)
    (hd : ∀ i ∈ H, M.Distant (W i) (C ⊔ X)) : M.Family C (C ⊔ X) H W :=
  Family.of_witnesses h.cross fun _ hi =>
    ⟨(h.cover _ hi).fin, (h.cover _ hi).tame, h.cross.single hi, hd _ hi, (he hi).2 (h.cover _ hi)⟩

theorem Bound.region {H : Finset (Pack Ω)} (h : M.Bound C X n)
    (ht : Tame L (C ⊔ X)) (hi : M.Joint C H) (he : (H : Set _) ⊆ M.region C X) :
    H.card ≤ n := by
  obtain ⟨W, hW, hd⟩ := hi.fresh ht
  exact h.card (region_family hW he hd)

structure Frame (M : Home L Ω) (C X : Pack Ω) (A : Finset (Pack Ω)) : Prop where
  joint : M.Joint C A
  inside : (A : Set _) ⊆ M.region C X
  bound : M.Bound C X A.card

theorem Frame.basis {A : Finset (Pack Ω)} (h : M.Frame C X A) (ht : Tame L (C ⊔ X)) :
    (M.geom C).IsBasis A (M.region C X) := by
  apply h.joint.indep.isBasis_of_forall_insert h.inside
  rintro a ⟨ha, hna⟩
  apply (Matroid.not_indep_iff (Set.insert_subset (show a ∈ (M.geom C).E from ha.1)
    h.joint.indep.subset_ground)).mp
  intro he
  rw [← Finset.coe_insert, indep_iff] at he
  have hs : (↑(insert a A) : Set _) ⊆ M.region C X := by
    rw [Finset.coe_insert]
    exact Set.insert_subset ha h.inside
  have hb := h.bound.region ht he hs
  rw [Finset.card_insert_of_notMem hna] at hb
  exact Nat.not_succ_le_self _ hb

omit [Nonempty Ω] [Countable L.Symbols] in
theorem Frame.act {A : Finset (Pack Ω)} (h : M.Frame C X A) (hf : Fix f M.dom) (hc : Fix f C) :
    M.Frame C (f • X) (A.image (Pack.rot f)) := by
  refine ⟨h.joint.act hf hc, ?_, ?_⟩
  · rw [Finset.coe_image, ← region_image hf hc]
    exact Set.image_mono h.inside
  rw [Finset.card_image_of_injective _ (Pack.rot f).injective]
  exact hc.act ▸ h.bound.act hf

theorem decompose (hi : M.Inv X) (hr : Low L r X) (hz : Tame L Z) :
    ∃ (C : Pack Ω) (A : Finset (Pack Ω)), M.Allowed X Z C ∧ M.Frame C X A := by
  obtain ⟨C, F, U, hc, hf, hm, hb⟩ := all_marked hi hr hz
  have aux (i : ℕ) : ∃ a, i ∈ F → a ∈ M.region C X ∧ M.Witness C a (U i) := by
    by_cases he : i ∈ F
    · obtain ⟨a, ha⟩ := hm i he
      exact ⟨a, fun _ => ha⟩
    exact ⟨⊥, fun h => (he h).elim⟩
  choose P hp using aux
  obtain ⟨h, h'⟩ := hf.cross.joint (P := P) (fun i hi => (hp i hi).1.1)
    (fun i hi => (hp i hi).2)
  refine ⟨C, _, hc, h, ?_, by rwa [Finset.card_image_of_injOn h']⟩
  intro a ha
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
  exact (hp i hi).1

theorem decompose_over (hi : M.Inv X) (hr : Low L r X) (hz : Tame L Z) (t : Pack Ω) :
    ∃ (C : Pack Ω) (A : Finset (Pack Ω)),
      M.Allowed X Z C ∧ M.Frame C X A ∧ M.Free C (X ⊔ t) := by
  obtain ⟨C, A, hc, ha⟩ := decompose hi hr hz
  obtain ⟨f, hf, hfx, hg⟩ := hc.prod.snd.extend t
  have hpro := hc.prod.act hf
  rw [hfx.act] at hpro
  have he := ha.bound.act hf
  rw [hfx.act] at he
  have hJ : M.Joint (f • C) (A.image (Pack.rot f)) := by
    obtain ⟨U, hU⟩ := ha.joint
    obtain ⟨hj, _⟩ := (hU.cross.act hf).joint (P := Pack.rot f)
      (fun i hi => (hU.point i hi).act hf) (fun i hi => (hU.cover i hi).act hf)
    exact hj
  refine ⟨f • C, _, ⟨hc.tame.act _, hpro, hc.fresh.act_left hf⟩, ⟨hJ, ?_, by
    rwa [Finset.card_image_of_injective _ (Pack.rot f).injective]⟩, hg⟩
  intro a ha'
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha'
  exact hfx.act ▸ region_act hf (ha.inside hi)

end Home

end

end
end VC
