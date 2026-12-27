module

public import VCdensity.Geometry.Matroid
public import VCdensity.Types.Indiscernible

/-! # Orbits, flats and circuits -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## Automorphisms of the point geometry -/

section
variable {L : Language.{0, 0}} {Ω : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b u : Pack Ω}

def Pack.rot (f : Ω ≃[L] Ω) : Equiv.Perm (Pack Ω) where
  toFun a := f • a
  invFun a := f.symm • a
  left_inv _ := Pack.act_symm _ _
  right_inv _ := Pack.symm_act _ _

@[simp] theorem Pack.rot_act (f : Ω ≃[L] Ω) (a : Pack Ω) : rot f a = f • a := rfl

@[simp] theorem Pack.rot_inv (f : Ω ≃[L] Ω) (X : Set (Pack Ω)) :
    rot f.symm '' (rot f '' X) = X := by
  rw [Set.image_image]
  simp only [rot_act, act_symm, Set.image_id']

@[simp] theorem Pack.rot_right (f : Ω ≃[L] Ω) (X : Set (Pack Ω)) :
    rot f '' (rot f.symm '' X) = X := by
  rw [Set.image_image]
  simp only [rot_act, symm_act, Set.image_id']

namespace Home
variable {M : Home L Ω} {C : Pack Ω} {F : Finset (Pack Ω)} {U : Pack Ω → Pack Ω}
    {X Y : Set (Pack Ω)}

open scoped Classical

def push (f : Ω ≃[L] Ω) (U : Pack Ω → Pack Ω) (a : Pack Ω) := f • U (f.symm • a)

@[simp] theorem push_apply (f : Ω ≃[L] Ω) (U : Pack Ω → Pack Ω) (a : Pack Ω) :
    push f U (Pack.rot f a) = f • U a := by simp [push]

theorem push_sup (f : Ω ≃[L] Ω) (U : Pack Ω → Pack Ω) (F : Finset (Pack Ω)) :
    (F.image (Pack.rot f)).sup (push f U) = f • F.sup U := by
  rw [Finset.sup_image, act_sup_finset]
  exact Finset.sup_congr rfl fun i _ => push_apply _ _ _

theorem Covers.act (h : M.Covers C F U) (hf : Fix f M.dom) (hc : Fix f C) :
    M.Covers C (F.image (Pack.rot f)) (push f U) := by
  constructor
  · apply Cross.image
    exact (h.cross.fix hf hc).congr fun i _ => push_apply _ _ _
  · intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
    exact (h.point _ ha).fix hf hc
  intro b hb
  obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hb
  rw [push_apply]
  simpa only [hc.act, Pack.rot_act] using (h.cover _ ha).act hf

theorem Joint.act (h : M.Joint C F) (hf : Fix f M.dom) (hc : Fix f C) :
    M.Joint C (F.image (Pack.rot f)) := ⟨_, h.choose_spec.act hf hc⟩

theorem region_image (hf : Fix f M.dom) (hc : Fix f C) (u : Pack Ω) :
    Pack.rot f '' M.region C u = M.region C (f • u) := by
  apply Set.Subset.antisymm
  · rintro b ⟨a, ha, rfl⟩
    exact region_fix hf hc ha
  intro b hb
  refine ⟨f.symm • b, ?_, Pack.symm_act _ _⟩
  simpa only [Pack.act_symm] using region_fix hf.symm hc.symm hb

variable [Nonempty Ω] [Countable L.Symbols]

theorem indep_act (hf : Fix f M.dom) (hc : Fix f C) (h : (M.geom C).Indep X) :
    (M.geom C).Indep (Pack.rot f '' X) := by
  rw [indep_iff_all] at h ⊢
  intro F hF
  have hs : (↑(F.image (Pack.rot f.symm)) : Set _) ⊆ X := by
    rw [Finset.coe_image]
    exact (Set.image_mono hF).trans (Pack.rot_inv f X).le
  have he := (h _ hs).act hf hc
  have eq : (F.image (Pack.rot f.symm)).image (Pack.rot f) = F := by
    apply Finset.coe_injective
    rw [Finset.coe_image, Finset.coe_image, Pack.rot_right]
  rwa [eq] at he

theorem direct_act (hf : Fix f M.dom) (hc : Fix f C) (h : Direct (M.geom C) X Y) :
    Direct (M.geom C) (Pack.rot f '' X) (Pack.rot f '' Y) := by
  refine ⟨Set.disjoint_image_of_injective (Pack.rot f).injective h.disj, ?_⟩
  rw [← Set.image_union]
  exact indep_act hf hc h.indep

theorem closure_act (hf : Fix f M.dom) (hc : Fix f C) (h : a ∈ (M.geom C).closure X) :
    f • a ∈ (M.geom C).closure (Pack.rot f '' X) := by
  obtain ⟨I, hI, _, hi, ha⟩ := Matroid.exists_mem_finite_closure_of_mem_closure h
  apply (M.geom C).closure_mono (Set.image_mono hI)
  have hp : M.Point C a := (M.geom C).closure_subset_ground _ ha
  by_contra hn
  obtain ⟨he, he'⟩ := ((indep_act hf hc hi).notMem_closure_iff (hp.fix hf hc)).mp hn
  have hj := indep_act hf.symm hc.symm he
  rw [Set.image_insert_eq, Pack.rot_inv, Pack.rot_act, Pack.act_symm] at hj
  exact (hi.notMem_closure_iff hp).mpr ⟨hj, fun h => he' ⟨a, h, rfl⟩⟩ ha

theorem closure_image (hf : Fix f M.dom) (hc : Fix f C) (X : Set (Pack Ω)) :
    Pack.rot f '' (M.geom C).closure X = (M.geom C).closure (Pack.rot f '' X) := by
  apply Set.Subset.antisymm
  · rintro _ ⟨a, ha, rfl⟩
    exact closure_act hf hc ha
  intro a ha
  refine ⟨f.symm • a, ?_, Pack.symm_act _ _⟩
  simpa only [Pack.rot_inv] using closure_act hf.symm hc.symm ha

theorem basis_act (hf : Fix f M.dom) (hc : Fix f C) (h : (M.geom C).IsBasis X Y) :
    (M.geom C).IsBasis (Pack.rot f '' X) (Pack.rot f '' Y) := by
  apply (indep_act hf hc h.indep).isBasis_of_subset_of_subset_closure (Set.image_mono h.subset)
  rw [← closure_image hf hc]
  exact Set.image_mono h.subset_closure

end Home

end

/-! ## Flats attached to probes

The argument uses products in only one direction. The probe drawn
second need not have a type commuting with the first.
-/

section
variable {L : Language.{0, 0}} {Ω : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a d u : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {p q : Pack Ω} {r : ℕ} {F G : Finset (Pack Ω)} {U V W : Pack Ω → Pack Ω}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]

theorem Covers.direct (h : M.Covers C F U) (g : M.Covers C G V)
    (ha : M.Apart C (F.sup U) (G.sup V)) : Direct (M.geom C) F G := by
  have hd : Disjoint (F : Set _) (G : Set _) := Set.disjoint_left.mpr fun i hi hj =>
    (h.point i hi).narrow (h.cover _ hi) (g.cover _ hj)
      (ha.mono (Finset.le_sup hi) (Finset.le_sup hj))
  let W := fun i => if i ∈ F then U i else V i
  have hf (i) (hi : i ∈ F) : W i = U i := ite_eq_left hi
  have hg (i) (hi : i ∈ G) : W i = V i := ite_eq_right (Set.disjoint_right.mp hd hi)
  have hw := h.congr hf
  have hw' := g.congr hg
  have ht : M.Apart C (F.sup W) (G.sup W) := by
    rwa [Finset.sup_congr rfl hf, Finset.sup_congr rfl hg]
  refine ⟨hd, ?_⟩
  rw [← Finset.coe_union, indep_iff]
  refine ⟨W, hw.cross.together (hw'.cross.restore ht.snd)
    (fun i hi => ht.dist.left (Finset.le_sup hi)), ?_, ?_⟩
  · intro i hi
    exact (Finset.mem_union.mp hi).elim (hw.point i) (hw'.point i)
  intro i hi
  exact (Finset.mem_union.mp hi).elim (hw.cover i) (hw'.cover i)

theorem Point.single (h : M.Point C a) : (M.geom C).Indep {a} := by
  simpa only [Finset.coe_singleton] using h.joint.indep

omit [Countable L.Symbols] in
theorem Joint.bound (h : M.Joint C F) (hr : Low L r p)
    (hs : (F : Set _) ⊆ M.region C p) : F.card ≤ r := by
  obtain ⟨U, hu⟩ := h
  exact hu.cross.bound hr fun _ hi => (hs hi).2 (hu.cover _ hi)

theorem Probe.finite (h : M.Probe C p) {X : Set (Pack Ω)} (hi : (M.geom C).Indep X)
    (hs : X ⊆ M.region C p) : X.Finite := by
  obtain ⟨r, hr⟩ := h.low
  by_contra hn
  obtain ⟨F, hF, hc⟩ := Set.Infinite.exists_subset_card_eq hn (r+1)
  have hh := (indep_iff_all.mp hi F hF).bound hr (hF.trans hs)
  omega

theorem Probe.basis (h : M.Probe C p) :
    ∃ F : Finset (Pack Ω), (M.geom C).IsBasis F (M.region C p) := by
  obtain ⟨X, hX⟩ := (M.geom C).exists_isBasis (M.region C p) (fun _ hi => hi.1)
  have hf := h.finite hX.indep hX.subset
  exact ⟨hf.toFinset, by rwa [hf.coe_toFinset]⟩

theorem Probe.basis_apart (h : M.Probe C p) (ht : Tame L u) (hu : M.Free u (C ⊔ p)) :
    ∃ (F : Finset (Pack Ω)) (U : Pack Ω → Pack Ω), (M.geom C).IsBasis (F : Set (Pack Ω)) (M.region C p) ∧
      M.Covers C F U ∧ M.Apart C (F.sup U) u := by
  obtain ⟨F, hF⟩ := h.basis
  obtain ⟨U, hU, he⟩ := (indep_iff.mp hF.indep).fresh ht
  obtain ⟨f, hf, hfp, hf'⟩ := hu.extend_right (F.sup U)
  have hc := hfp.le le_sup_left
  have hd := (hU.cross.distant he).act_left hf
  have hh := basis_act hf hc hF
  rw [region_image hf hc, (hfp.le le_sup_right).act] at hh
  refine ⟨F.image (Pack.rot f), push f U, by rwa [Finset.coe_image], hU.act hf hc, ?_⟩
  rw [push_sup]
  exact Apart.of_free (hU.probe.free.act_left hf hc)
    (hf'.right (sup_le_sup le_sup_left le_rfl)) hd

theorem Probe.separate (h : M.Probe C p) (g : M.Probe C q) (hf : M.Free q (C ⊔ p)) :
    Separated (M.geom C) (M.region C p) (M.region C q) := by
  obtain ⟨F, U, hF, hU, hu⟩ := h.basis_apart g.tame hf
  obtain ⟨G, V, hG, hV, hv⟩ := g.basis_apart hU.probe.tame hu.fst
  exact (hU.direct hV hv.symm).span.mono hF.subset_closure hG.subset_closure

theorem Probe.closed (h : M.Probe C p) : (M.geom C).closure (M.region C p) = M.region C p := by
  refine Set.Subset.antisymm ?_ ((M.geom C).subset_closure _ (fun _ hi => hi.1))
  intro a ha
  have hp : M.Point C a := (M.geom C).closure_subset_ground _ ha
  by_contra hn
  obtain ⟨d, hd, hf⟩ := hp.escape hn
  exact (h.separate hd.probe hf).symm.out (hp.inside hd) hp.single (fun _ hi => hi.1) ha

theorem Probe.span (h : M.Probe C p) {X : Set (Pack Ω)} (hs : X ⊆ M.region C p) :
    (M.geom C).closure X ⊆ M.region C p :=
  ((M.geom C).closure_mono hs).trans h.closed.le

end Home

end

/-! ## Transport preserving every class of a finite invariant coloring -/

section
variable {L : Language.{0, 0}} {Ω β : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a b c : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {n k : ℕ}

def Congruent (M : Home L Ω) (C : Pack Ω) (c : Pack Ω → β) :=
  ∀ (f : Ω ≃[L] Ω), Fix f M.dom → Fix f C → ∀ ⦃x y : Pack Ω⦄, c x = c y → c (f • x) = c (f • y)

variable {color : Pack Ω → β} [Finite β]

theorem Congruent.collision (h : M.Congruent C color) (g : ℕ → Ω ≃[L] Ω)
    (hg : ∀ n, Fix (g n) M.dom) (hc : ∀ n, Fix (g n) C) :
    ∃ i j, i < j ∧ ∀ x, color (g i • x) = color (g j • x) := by
  classical
  choose representative he using fun b : Set.range color => b.property
  let k (i : ℕ) (b : Set.range color) := color (g i • representative b)
  have aux : ∃ i j, i < j ∧ k i = k j := by
    by_contra! hn
    apply not_injective_infinite_finite k
    intro i j eq
    exact le_antisymm (le_of_not_gt (fun e => hn j i e eq.symm)) (le_of_not_gt (fun e => hn i j e eq))
  obtain ⟨i, j, hi, he'⟩ := aux
  refine ⟨i, j, hi, fun x => ?_⟩
  let b : Set.range color := ⟨color x, x, rfl⟩
  have hh : color (representative b) = color x := he b
  exact (h _ (hg i) (hc i) hh.symm).trans
    ((congrFun he' b).trans (h _ (hg j) (hc j) hh))

theorem Linked.match_color (h : M.Linked C a b) (hc : M.Congruent C color) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f C ∧ f • a = b ∧ ∀ x, color (f • x) = color x := by
  induction h with
  | refl =>
    exact ⟨_, Fix.refl L _, Fix.refl L _, Pack.act_refl _, fun x => by rw [Pack.act_refl]⟩
  | rev _ ih =>
    obtain ⟨f, hf, hb, rfl, he⟩ := ih
    exact ⟨f.symm, hf.symm, hb.symm, Pack.act_symm _ _, fun x => by
      simpa only [Pack.symm_act] using (he (f.symm • x)).symm⟩
  | chain _ _ ih ih' =>
    obtain ⟨f, hf, hb, rfl, he⟩ := ih
    obtain ⟨g, hg, hb', rfl, he'⟩ := ih'
    exact ⟨_, hf.trans hg, hb.trans hb', Pack.act_trans _ _ _, fun x => by
      rw [Pack.act_trans, he', he]⟩
  | step X hx =>
    let Y := fun i => Pack.of (X i)
    choose g hg hg' eg using fun i => (Linked.pair hx 0 i).orbit
    obtain ⟨i, j, hij, eq⟩ := hc.collision g hg hg'
    obtain ⟨f, hf, hb, ei, ej⟩ := hx.pair Nat.zero_lt_one hij
    let k := (g j).comp (g i).symm
    have he : k • Y i = Y j := by
      rw [show Y i = g i • Y 0 from (eg i).symm, Pack.act_trans, Pack.act_symm]
      exact eg j
    have he' (x) : color (k • x) = color x := by
      rw [Pack.act_trans, ← eq, Pack.symm_act]
    refine ⟨f.symm.comp (k.comp f), hf.trans (((hg i).symm.trans (hg j)).trans hf.symm),
      hb.trans (((hg' i).symm.trans (hg' j)).trans hb.symm), ?_, ?_⟩
    · have hh : f • Y 0 = Y i := by unfold Y; rw [Pack.act_of, ei]
      have hh' : f • Y 1 = Y j := by unfold Y; rw [Pack.act_of, ej]
      change f.symm.comp (k.comp f) • Y 0 = Y 1
      rw [Pack.act_trans, Pack.act_trans, hh, he, ← hh', Pack.act_symm]
    intro x
    rw [Pack.act_trans, Pack.act_trans]
    simpa only [Pack.act_symm] using hc _ hf.symm hb.symm (he' (f • x))

end Home

end

/-! ## Finitely many circuit components in a probe orbit -/

section
variable {L : Language.{0, 0}} {Ω β : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b : Pack Ω}
    {M : Home L Ω} {B C D : Pack Ω}

namespace Home

variable {k : ℕ} {v z : Pack Ω}

variable [Nonempty Ω] [Countable L.Symbols] {X Y : Set (Pack Ω)}

theorem circuit_act (hf : Fix f M.dom) (hc : Fix f C) (h : (M.geom C).IsCircuit X) :
    (M.geom C).IsCircuit (Pack.rot f '' X) := by
  rw [Matroid.isCircuit_iff_forall_ssubset]
  constructor
  · apply (Matroid.not_indep_iff ?_).mp
    · intro he
      exact h.not_indep (by simpa only [Pack.rot_inv] using indep_act hf.symm hc.symm he)
    rintro _ ⟨a, ha, rfl⟩
    exact Point.fix (h.subset_ground ha) hf hc
  intro Y hy
  have hs : Pack.rot f.symm '' Y ⊂ X := by
    refine ⟨(Set.image_mono hy.1).trans (Pack.rot_inv f X).le, fun he => hy.2 ?_⟩
    exact (Set.image_mono he).trans (Pack.rot_right f Y).le
  simpa only [Pack.rot_right] using indep_act hf hc (h.ssubset_indep hs)

def orbitSet (M : Home L Ω) (C a : Pack Ω) := {b | M.Orbit C a b}

omit [Nonempty Ω] [Countable L.Symbols] in
theorem orbit_mem (h : a ∈ M.region C v) : M.orbitSet (C ⊔ v) a ⊆ M.region C v := by
  rintro b ⟨f, hf, hc, rfl⟩
  simpa only [(hc.le le_sup_right).act] using region_fix hf (hc.le le_sup_left) h

omit [Nonempty Ω] [Countable L.Symbols] in
theorem orbit_stable {x : Pack Ω} (hf : Fix f M.dom) (hc : Fix f B) (h : x ∈ M.orbitSet B a) :
    f • x ∈ M.orbitSet B a :=
  Orbit.trans h ⟨f, hf, hc, rfl⟩

def piece (M : Home L Ω) (C : Pack Ω) (X : Set (Pack Ω)) (a : Pack Ω) :=
  {b | a ∈ X ∧ b ∈ X ∧ Component (M.geom C) X a b}

theorem piece_eq (ha : a ∈ X) (hb : b ∈ X) (h : Component (M.geom C) X a b) :
    M.piece C X a = M.piece C X b := by
  ext y
  exact ⟨fun he => ⟨hb, he.2.1, h.symm.trans he.2.2⟩, fun he => ⟨ha, he.2.1, h.trans he.2.2⟩⟩

theorem piece_act (hf : Fix f M.dom) (hc : Fix f C) (hs : Set.MapsTo (Pack.rot f) X X)
    (h : b ∈ M.piece C X a) : f • b ∈ M.piece C X (f • a) := by
  obtain ⟨ha, hb, he⟩ := h
  refine ⟨hs ha, hs hb, ?_⟩
  rcases he with rfl|⟨I, hi, hI, ha, hb⟩
  · exact .refl
  exact .inr ⟨_, Set.image_subset_iff.mpr (fun _ he => hs (hi he)), circuit_act hf hc hI,
    ⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩

theorem piece_finite (hv : M.Probe C v) (hs : X ⊆ M.region C v) :
    (Set.range (M.piece C X)).Finite := by
  have he : Set.SurjOn (M.piece C X) X (M.piece C X '' X) := Set.Subset.rfl
  obtain ⟨I, hi, hj, eq⟩ := he.exists_subset_injOn_image_eq
  have h : (M.geom C).Indep I := by
    apply Component.indep (fun _ hx => (hs (hi hx)).1) (fun _ hx => (hs (hi hx)).1.single)
    intro x hx y hy he
    apply hj hx hy
    apply piece_eq (hi hx) (hi hy)
    rcases he with rfl|⟨D, hd, hD, hx, hy⟩
    · exact .refl
    exact .inr ⟨D, hd.trans hi, hD, hx, hy⟩
  have hfin := (hv.finite h (hi.trans hs)).image (M.piece C X)
  rw [eq] at hfin
  apply (hfin.insert ∅).subset
  rintro _ ⟨a, rfl⟩
  by_cases ha : a ∈ X
  · exact Or.inr ⟨a, ha, rfl⟩
  exact Or.inl (Set.eq_empty_of_forall_notMem fun _ h => ha h.1)

theorem orbit_color (hv : M.Probe C v) (ha : a ∈ M.region C v) (hle : v ≤ B) :
    ∃ (β : Type) (_ : Finite β) (k : Pack Ω → β), M.Congruent (C ⊔ B) k ∧
      ∀ b, k a = k b → Component (M.geom C) (M.orbitSet (C ⊔ v) a) a b := by
  let X := M.orbitSet (C ⊔ v) a
  let k := M.piece C X
  have hi : (Set.range k).Finite := piece_finite hv (orbit_mem ha)
  refine ⟨↥(Set.range k), hi.to_subtype, fun a => ⟨k a, a, rfl⟩, ?_, ?_⟩
  · intro f hf hc x y hxy
    have e : k x = k y := congrArg Subtype.val hxy
    have h' := hc.le (sup_le_sup le_rfl hle)
    have eq (a) : k (f • a) = Pack.rot f '' k a := by
      apply Set.Subset.antisymm
      · intro b hb
        refine ⟨f.symm • b, ?_, Pack.symm_act _ _⟩
        have hh := piece_act hf.symm (hc.symm.le le_sup_left)
          (X := X) (fun _ h => orbit_stable hf.symm h'.symm h) (a := f • a) hb
        rwa [Pack.act_symm] at hh
      rintro b ⟨z, hz, rfl⟩
      exact piece_act hf (hc.le le_sup_left) (X := X)
        (fun _ h => orbit_stable hf h' h) (a := a) hz
    exact Subtype.ext (by change k _ = k _; rw [eq, eq, e])
  intro b h
  have e : k a = k b := congrArg Subtype.val h
  have h' : a ∈ X := Orbit.refl
  have hh : a ∈ k b := e ▸ (show a ∈ k a from ⟨h', h', .refl⟩)
  exact hh.2.2.symm

end Home

end

/-! ## Transporting a list modulo independent auxiliary points -/

section
variable {L : Language.{0, 0}} {Ω α β : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a b : Pack Ω}

def Modulo {δ : Type} (N : Matroid δ) (Z : Set δ) (x y : δ) :=
  N.closure (insert x Z) = N.closure (insert y Z)

namespace Modulo
variable {δ : Type} {N : Matroid δ} {Z Y : Set δ} {x y : δ}

theorem mono (h : Modulo N Z x y) (hs : Z ⊆ Y) : Modulo N Y x y := by
  have hh : N.closure (insert x Z ∪ Y) = N.closure (insert y Z ∪ Y) :=
    Matroid.closure_union_congr_left h
  simpa only [Modulo, Set.insert_union, Set.union_eq_self_of_subset_left hs] using hh

theorem union (h : Modulo N Z x y) (Y : Set δ) :
    N.closure (insert x Y ∪ Z) = N.closure (insert y Y ∪ Z) := by
  rw [Set.insert_union, Set.insert_union]
  exact h.mono Set.subset_union_right

end Modulo

theorem Direct.mix {N : Matroid α} {I J X Y : Set α} (h : Direct N I J)
    (g : Direct N X Y) (hh : Direct N (I ∪ J) (X ∪ Y)) :
    Direct N (I ∪ X) (J ∪ Y) := by
  constructor
  · rw [Set.disjoint_union_left, Set.disjoint_union_right, Set.disjoint_union_right]
    exact ⟨⟨h.disj, hh.disj.mono Set.subset_union_left Set.subset_union_right⟩,
      ⟨hh.disj.symm.mono Set.subset_union_left Set.subset_union_right, g.disj⟩⟩
  have eq : (I ∪ X) ∪ (J ∪ Y) = (I ∪ J) ∪ (X ∪ Y) := by ext; simp; tauto
  rw [eq]
  exact hh.indep

namespace Home
variable {M : Home L Ω} {C : Pack Ω} {F : Finset (Pack Ω)} {U : Pack Ω → Pack Ω} [Nonempty Ω]
    [Countable L.Symbols]
open scoped Classical

theorem Covers.inside (h : M.Covers C F U) : (F : Set _) ⊆ M.region C (F.sup U) :=
  fun _ hi => M.region_mono C (Finset.le_sup hi) ((h.point _ hi).inside (h.cover _ hi))

theorem Covers.match (h : M.Covers C F U) (hl : M.Linked (C ⊔ F.sup U) a b) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f C ∧ f • a = b ∧
      ∀ i ∈ F, Component (M.geom C) (M.orbitSet (C ⊔ U i) i) i (f • i) := by
  choose β hβ k hc he using fun i : ↥F => orbit_color (h.cover _ i.property).probe
    ((h.point _ i.property).inside (h.cover _ i.property)) (Finset.le_sup (f := U) i.property)
  let color (a : Pack Ω) (i : ↥F) := k i a
  have hm : M.Congruent (C ⊔ F.sup U) color :=
    fun f hf hg _ _ h' => funext fun i => hc i f hf hg (congrFun h' i)
  obtain ⟨f, hf, hc, eq, he'⟩ := hl.match_color hm
  exact ⟨f, hf, hc.le le_sup_left, eq, fun i hi => he ⟨i, hi⟩ _ (congrFun (he' i).symm ⟨i, hi⟩)⟩

theorem Covers.bridge (h : M.Covers C F U)
    (he : ∀ i ∈ F, Component (M.geom C) (M.orbitSet (C ⊔ U i) i) i (f • i)) :
    ∃ Z : Finset (Pack Ω), Direct (M.geom C) F Z ∧ (Z : Set _) ⊆ M.region C (F.sup U) ∧
      ∀ i ∈ F, Modulo (M.geom C) Z i (f • i) := by
  induction F using Finset.induction_on with
  | empty =>
    exact ⟨∅, by simp only [Finset.coe_empty]; exact Direct.empty (M.geom C).empty_indep,
      by simp, by simp⟩
  | insert i F hi ih =>
    have hi' := Finset.mem_insert_self i F
    have hf := h.sub (Finset.subset_insert i F)
    obtain ⟨Z, hZ, hz, hm⟩ := ih hf (fun _ e => he _ (Finset.mem_insert_of_mem e))
    obtain ⟨Y, hy, hy', hY, eq⟩ := (he _ hi').bridge (h.point _ hi').single
    have hp := h.cover i hi'
    have hs := (h.point i hi').inside hp
    have hy'' := hy.trans (orbit_mem hs)
    have hsep := hp.probe.separate hf.probe (by
      have hh := (h.cross.single_out hi').snd
      rwa [Finset.erase_insert hi] at hh)
    have hh := hsep hY.indep hZ.indep
      (Set.union_subset (Set.singleton_subset_iff.mpr hs) hy'') (Set.union_subset hf.inside hz)
    refine ⟨hy'.toFinset ∪ Z, ?_, ?_, ?_⟩
    · rw [Finset.coe_insert, Finset.coe_union, hy'.coe_toFinset, ← Set.singleton_union]
      exact hY.mix hZ hh
    · rw [Finset.coe_union, hy'.coe_toFinset, Finset.sup_insert]
      exact Set.union_subset (hy''.trans (M.region_mono C le_sup_left))
        (hz.trans (M.region_mono C le_sup_right))
    intro j hj
    rw [Finset.coe_union, hy'.coe_toFinset]
    rcases Finset.mem_insert.mp hj with rfl|hj
    · exact Modulo.mono eq Set.subset_union_left
    exact (hm _ hj).mono Set.subset_union_right

end Home

end

/-! ## Closure tests for three points over a common base -/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b c d : Pack Ω}

namespace Modulo
variable {N : Matroid α} {F X : Set α} {x y : α}

theorem test (h : Modulo N F x y) (hs : F ⊆ N.closure X) (hx : x ∈ N.E) (hy : y ∈ N.E) :
    x ∈ N.closure X ↔ y ∈ N.closure X := by
  have hh : N.closure (insert x X) = N.closure (insert y X) := by
    simpa only [Modulo, N.closure_insert_closure_eq_closure_insert] using h.mono hs
  constructor
  · intro he
    rw [← Matroid.closure_insert_eq_of_mem_closure he, hh]
    exact N.mem_closure_of_mem' (Set.mem_insert _ _) hy
  intro he
  rw [← Matroid.closure_insert_eq_of_mem_closure he, ← hh]
  exact N.mem_closure_of_mem' (Set.mem_insert _ _) hx
end Modulo

/-- The two choices for an entry in one row of the array. -/
structure Triangle (N : Matroid α) (F : Set α) (x y d e : α) : Prop where
  left : Direct N {x} (insert d F)
  right : Direct N {d} (insert e F)
  span : d ∈ N.closure (insert x (insert y F))
  span' : e ∈ N.closure (insert x (insert y F))
  turn : y ∈ N.closure (insert x (insert d F))
  back : x ∈ N.closure (insert y (insert d F))

namespace Triangle
variable {N : Matroid α} {F X : Set α} {x y d e : α}

theorem test (h : Triangle N F x y d e) (hs : F ⊆ N.closure X) :
    (x ∈ N.closure X → (y ∈ N.closure X ↔ d ∈ N.closure X)) ∧
    (d ∈ N.closure X → (y ∈ N.closure X ↔ x ∈ N.closure X)) := by
  have hv {a b c} (he : a ∈ N.closure (insert b (insert c F)))
      (hb : b ∈ N.closure X) (hc : c ∈ N.closure X) : a ∈ N.closure X :=
    Matroid.closure_subset_closure_of_subset_closure
      (Set.insert_subset hb (Set.insert_subset hc hs)) he
  exact ⟨fun hx => ⟨hv h.span hx, hv h.turn hx⟩,
    fun hd => ⟨fun hy => hv h.back hy hd, fun hx => hv h.turn hx hd⟩⟩

theorem first (h : Triangle N F x y d e) (hg : insert x (insert y F) ⊆ N.E) :
    {x} ∪ insert d F ⊆ N.closure (insert x (insert y F)) := by
  have hs := N.subset_closure _ hg
  exact Set.union_subset (Set.singleton_subset_iff.mpr (hs (Set.mem_insert x _)))
    (Set.insert_subset h.span (fun _ hi => hs (.inr (.inr hi))))

theorem second (h : Triangle N F x y d e) (hg : insert x (insert y F) ⊆ N.E) :
    {d} ∪ insert e F ⊆ N.closure (insert x (insert y F)) :=
  Set.union_subset (Set.singleton_subset_iff.mpr h.span)
    (Set.insert_subset h.span' (fun _ hi => N.subset_closure _ hg (.inr (.inr hi))))

end Triangle

namespace Home
variable {M : Home L Ω} {C : Pack Ω} {X : Set (Pack Ω)} {p q : Pack Ω} [Nonempty Ω]
    [Countable L.Symbols]

theorem triangle_act (hf : Fix f M.dom) (hc : Fix f C) (h : Triangle (M.geom C) X a b p q) :
    Triangle (M.geom C) (Pack.rot f '' X) (f • a) (f • b) (f • p) (f • q) := by
  constructor
  · simpa only [Set.image_singleton, Set.image_insert_eq, Pack.rot_act] using direct_act hf hc h.left
  · simpa only [Set.image_singleton, Set.image_insert_eq, Pack.rot_act] using direct_act hf hc h.right
  · simpa only [Set.image_insert_eq, Pack.rot_act] using closure_act hf hc h.span
  · simpa only [Set.image_insert_eq, Pack.rot_act] using closure_act hf hc h.span'
  · simpa only [Set.image_insert_eq, Pack.rot_act] using closure_act hf hc h.turn
  simpa only [Set.image_insert_eq, Pack.rot_act] using closure_act hf hc h.back

end Home

end

end
end VC
