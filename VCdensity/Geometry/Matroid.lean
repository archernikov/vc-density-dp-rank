module

public import Mathlib.Combinatorics.Matroid.Circuit
public import Mathlib.Combinatorics.Matroid.IndepAxioms
public import Mathlib.Combinatorics.Matroid.Rank.Finite
public import Mathlib.Data.Set.Card
public import VCdensity.Geometry.Placement

/-! # The finitary matroid of points -/

namespace VC
@[expose] public section

/-! ## Disjoint independent unions in a matroid -/

section
variable {α : Type} {N : Matroid α} {I J X Y : Set α} {a : α}

structure Direct (N : Matroid α) (I J : Set α) : Prop where
  disj : Disjoint I J
  indep : N.Indep (I ∪ J)

def Separated (N : Matroid α) (X Y : Set α) :=
  ∀ ⦃I J : Set α⦄, N.Indep I → N.Indep J → I ⊆ X → J ⊆ Y → Direct N I J

namespace Direct

@[symm] theorem symm (h : Direct N I J) : Direct N J I :=
  ⟨h.disj.symm, Set.union_comm _ _ ▸ h.indep⟩

theorem left (h : Direct N I J) : N.Indep I := h.indep.subset Set.subset_union_left
theorem right (h : Direct N I J) : N.Indep J := h.symm.left

theorem mono (h : Direct N I J) (hx : X ⊆ I) (hy : Y ⊆ J) : Direct N X Y :=
  ⟨h.disj.mono hx hy, h.indep.subset (Set.union_subset_union hx hy)⟩

theorem out (h : Direct N I J) (ha : a ∈ J) :
    a ∉ N.closure (I ∪ J \ {a}) := by
  have hn := h.indep.notMem_closure_sdiff_of_mem (Set.mem_union_right I ha)
  rwa [Set.union_sdiff_distrib, Set.sdiff_singleton_eq_self (Set.disjoint_right.mp h.disj ha)] at hn

theorem out_left (h : Direct N I J) (ha : a ∈ J) : a ∉ N.closure I :=
  fun he => h.out ha (N.closure_mono Set.subset_union_left he)

theorem replace_left (h : Direct N I J) (hx : N.Indep X) (hs : X ⊆ N.closure I) :
    Direct N X J := by
  refine ⟨Set.disjoint_right.mpr (fun _ hi he => h.out_left hi (hs he)),
    (hx.union_indep_iff_forall_notMem_closure_right h.right).mpr ?_⟩
  rintro a ⟨ha, _⟩ he
  apply h.out ha
  simpa only [N.closure_union_closure_left_eq] using
    (N.closure_mono (Set.union_subset_union_left _ hs) he :
      a ∈ N.closure (N.closure I ∪ J \ {a}))

theorem replace_right (h : Direct N I J) (hy : N.Indep Y) (hs : Y ⊆ N.closure J) :
    Direct N I Y := (h.symm.replace_left hy hs).symm

theorem span (h : Direct N I J) : Separated N (N.closure I) (N.closure J) :=
  fun _ _ hx hy hs ht => (h.replace_left hx hs).replace_right hy ht

theorem assoc (h : Direct N (I ∪ J) X) (hd : Disjoint I J) : Direct N I (J ∪ X) :=
  ⟨Set.disjoint_union_right.mpr ⟨hd, h.disj.mono_left Set.subset_union_left⟩,
    by rw [← Set.union_assoc]; exact h.indep⟩

theorem unassoc (h : Direct N I (J ∪ X)) (hd : Disjoint J X) : Direct N (I ∪ J) X :=
  ⟨Set.disjoint_union_left.mpr ⟨h.disj.mono_right Set.subset_union_right, hd⟩,
    by rw [Set.union_assoc]; exact h.indep⟩

theorem empty (hi : N.Indep I) : Direct N I ∅ := ⟨by simp, by simpa⟩

end Direct

theorem Separated.symm (h : Separated N X Y) : Separated N Y X :=
  fun _ _ hi hj hx hy => (h hj hi hy hx).symm

theorem Separated.mono (h : Separated N X Y) (hi : I ⊆ X) (hj : J ⊆ Y) :
    Separated N I J := fun _ _ hx hy h₁ h₂ => h hx hy (h₁.trans hi) (h₂.trans hj)

theorem Separated.out (h : Separated N X Y) (ha : a ∈ X) (he : N.Indep {a})
    (hy : Y ⊆ N.E) : a ∉ N.closure Y := by
  obtain ⟨I, hI⟩ := N.exists_isBasis Y hy
  rw [← hI.closure_eq_closure]
  exact (h.symm hI.indep he hI.subset (Set.singleton_subset_iff.mpr ha)).out_left rfl

end

/-! ## Components of a restriction of a finitary matroid

A common circuit is enough to witness connectedness. We give the
short elimination proof, with induction on the size of the union.
-/

section
variable {α : Type} {N : Matroid α} [N.Finitary] {C D X : Set α} {x y z : α}

def Component (N : Matroid α) (X : Set α) (x y : α) :=
  x = y ∨ ∃ C ⊆ X, N.IsCircuit C ∧ x ∈ C ∧ y ∈ C

namespace Component

omit [N.Finitary] in
@[refl] theorem refl : Component N X x x := .inl rfl
omit [N.Finitary] in
@[symm] theorem symm (h : Component N X x y) : Component N X y x := by
  rcases h with rfl|⟨C, hs, hc, hx, hy⟩
  · exact refl
  exact .inr ⟨C, hs, hc, hy, hx⟩

theorem merge {D : Set α} {z : α} (hc : N.IsCircuit C) (hd : N.IsCircuit D) (hcx : C ⊆ X) (hdx : D ⊆ X)
    (hx : x ∈ C) (hy : y ∈ D) (hz : z ∈ C) (hz' : z ∈ D) :
    Component N X x y := by
  by_cases h : x ∈ D
  · exact .inr ⟨D, hdx, hd, h, hy⟩
  obtain ⟨E, he, hE, hxe⟩ := hc.strong_elimination hd hz hz' hx h
  have hs : E ⊆ C ∪ D := he.trans Set.sdiff_subset
  by_cases h' : y ∈ E
  · exact .inr ⟨E, hs.trans (Set.union_subset hcx hdx), hE, hxe, h'⟩
  have hne : ¬E ⊆ C := fun e =>
    (he ((hE.eq_of_subset_isCircuit hc e).symm ▸ hz)).2 rfl
  obtain ⟨w, hw, hw'⟩ := Set.not_subset.mp hne
  have hwd : w ∈ D := (hs hw).resolve_left hw'
  obtain ⟨F, hf, hF, hyf⟩ := hd.strong_elimination hE hwd hw hy h'
  have ht : F ⊆ C ∪ D := (hf.trans Set.sdiff_subset).trans (Set.union_subset Set.subset_union_right hs)
  have hne' : ¬F ⊆ D := fun e =>
    (hf ((hF.eq_of_subset_isCircuit hd e).symm ▸ hwd)).2 rfl
  obtain ⟨t, htf, htd⟩ := Set.not_subset.mp hne'
  have htc : t ∈ C := (ht htf).resolve_right htd
  have hlt : (C ∪ F).ncard < (C ∪ D).ncard := by
    refine Set.ncard_lt_ncard ⟨Set.union_subset Set.subset_union_left ht, ?_⟩
      (hc.finite.union hd.finite)
    exact fun h => (hf ((h (Or.inr hwd)).resolve_left hw')).2 rfl
  exact merge hc hF hcx (ht.trans (Set.union_subset hcx hdx)) hx hyf htc htf
termination_by (C ∪ D).ncard
decreasing_by exact hlt

@[trans] theorem trans (h : Component N X x y) (h' : Component N X y z) :
    Component N X x z := by
  rcases h with rfl|⟨C, hc, hC, hx, hy⟩
  · exact h'
  rcases h' with rfl|⟨D, hd, hD, hy', hz⟩
  · exact .inr ⟨C, hc, hC, hx, hy⟩
  exact merge hC hD hc hd hx hz hy hy'

omit [N.Finitary] in
theorem indep (hX : X ⊆ N.E) (h : ∀ ⦃x⦄, x ∈ X → N.Indep {x})
    (he : ∀ ⦃x⦄, x ∈ X → ∀ ⦃y⦄, y ∈ X → Component N X x y → x = y) :
    N.Indep X := by
  by_contra hn
  obtain ⟨C, hc, hC⟩ := ((Matroid.not_indep_iff hX).mp hn).exists_isCircuit_subset
  obtain ⟨x, hx⟩ := hC.nonempty
  apply hC.not_indep
  exact (h (hc hx)).subset fun y hy => he (hc hy) (hc hx) (.inr ⟨C, hc, hC, hy, hx⟩)

theorem bridge (h : Component N X x y) (hx : N.Indep {x}) :
    ∃ Z : Set α, Z ⊆ X ∧ Z.Finite ∧ Direct N {x} Z ∧
      N.closure (insert x Z) = N.closure (insert y Z) := by
  rcases h with rfl|⟨C, hs, hc, hx', hy⟩
  · exact ⟨∅, Set.empty_subset _, Set.finite_empty, Direct.empty hx, rfl⟩
  by_cases hxy : x = y
  · exact ⟨∅, Set.empty_subset _, Set.finite_empty, Direct.empty hx, by rw [hxy]⟩
  let Z := C \ {x, y}
  have ex : insert x Z = C \ {y} := by ext; simp [Z]; grind
  have ey : insert y Z = C \ {x} := by ext; simp [Z]; grind
  refine ⟨Z, Set.sdiff_subset.trans hs, hc.finite.sdiff,
    ⟨Set.disjoint_singleton_left.mpr (by simp [Z]), ?_⟩, ?_⟩
  · rw [Set.singleton_union, ex]; exact hc.sdiff_singleton_indep hy
  rw [ex, ey, hc.closure_sdiff_singleton_eq, hc.closure_sdiff_singleton_eq]

end Component

end

/-! ## Independence by means of covers -/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω β ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a d : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {F G H : Finset ι} {U V : ι → Pack Ω} {i j : ι}

theorem Cross.image [DecidableEq β] {e : ι → β} {W : β → Pack Ω}
    (h : M.Cross C F (W ∘ e)) : M.Cross C (F.image e) W := by
  classical
  intro j hj G hg hn
  obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hj
  let H := F.filter fun i => e i ∈ G
  apply (h i hi H (Finset.filter_subset _ _) (fun he => hn (Finset.mem_filter.mp he).2)).right
  apply sup_le_sup le_rfl (Finset.sup_le fun j hj => ?_)
  obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp (hg hj)
  exact Finset.le_sup (f := W ∘ e) (Finset.mem_filter.mpr ⟨hk, hj⟩)

theorem Cross.reindex {G : Finset β} {e : ι → β} {W : β → Pack Ω}
    (h : M.Cross C G W) (he : Set.InjOn e (F : Set ι)) (hs : ∀ i ∈ F, e i ∈ G) :
    M.Cross C F (W ∘ e) := by
  classical
  intro i hi H hh hn
  have hg : H.image e ⊆ G := by
    intro j hj
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hj
    exact hs k (hh hk)
  have hnot : e i ∉ H.image e := by
    intro h'
    obtain ⟨k, hk, hk'⟩ := Finset.mem_image.mp h'
    exact hn (he (hh hk) hi hk' ▸ hk)
  simpa only [Finset.sup_image, Function.comp_apply] using h _ (hs i hi) _ hg hnot

theorem Cross.one (i : ι) (h : M.Free (U i) C) : M.Cross C {i} U := by
  intro j hj G hg hn
  obtain rfl := Finset.mem_singleton.mp hj
  have he : G = ∅ := Finset.eq_empty_iff_forall_notMem.mpr fun k hk =>
    hn (Finset.mem_singleton.mp (hg hk) ▸ hk)
  simpa only [he, Finset.sup_empty, sup_bot_eq] using h

theorem Cross.single_out [DecidableEq ι] (h : M.Cross C F U) (hi : i ∈ F) :
    M.Apart C (U i) ((F.erase i).sup U) := by
  simpa only [Finset.sup_singleton] using h.apart (Finset.singleton_subset_iff.mpr hi)
    (Finset.erase_subset i F) (Finset.disjoint_singleton_left.mpr (Finset.notMem_erase _ _))

section
variable {F G : Finset (Pack Ω)} {U V : Pack Ω → Pack Ω} {z : Pack Ω}

structure Covers (M : Home L Ω) (C : Pack Ω) (F : Finset (Pack Ω))
    (U : Pack Ω → Pack Ω) : Prop where
  cross : M.Cross C F U
  point : ∀ a ∈ F, M.Point C a
  cover : ∀ a ∈ F, M.Witness C a (U a)

def Joint (M : Home L Ω) (C : Pack Ω) (F : Finset (Pack Ω)) :=
  ∃ U, M.Covers C F U

namespace Covers

theorem sub (h : M.Covers C F U) (hg : G ⊆ F) : M.Covers C G U :=
  ⟨h.cross.sub hg, fun _ he => h.point _ (hg he), fun _ he => h.cover _ (hg he)⟩

theorem probe (h : M.Covers C F U) : M.Probe C (F.sup U) :=
  h.cross.probe fun i hi => (h.cover i hi).probe

theorem congr (h : M.Covers C F U) (he : ∀ a ∈ F, V a = U a) : M.Covers C F V :=
  ⟨h.cross.congr he, h.point, fun i hi => he i hi ▸ h.cover i hi⟩

theorem omit_one [DecidableEq (Pack Ω)] (h : M.Covers C F U) (ha : a ∈ F)
    (hd : ∀ i ∈ F, M.Distant (U i) (C ⊔ a)) :
    M.Free ((F.erase a).sup U) (C ⊔ a) := by
  have hs := h.sub (Finset.erase_subset a F)
  by_contra hn
  exact (h.point a ha).narrow (h.cover a ha)
    ⟨hs.probe.fin, hs.probe.tame, hs.probe.free,
      hs.cross.distant (fun i hi => hd _ (Finset.mem_of_mem_erase hi)), hn⟩
    (h.cross.single_out ha)

theorem freshen [Nonempty Ω] [Countable L.Symbols] (h : M.Covers C F U)
    (hz : Tame L z) :
    ∃ V, M.Covers C F V ∧ ∀ a ∈ F, M.Distant (V a) z := by
  obtain ⟨V, hv, he, h'⟩ := h.cross.freshen (fun a => C ⊔ a) (fun i hi => (h.point i hi).tame)
    hz (fun i hi => ⟨(h.cover i hi).fin, (h.cover i hi).tame,
      (h.cover i hi).dist, (h.cover i hi).fail⟩)
  exact ⟨V, ⟨hv, h.point, fun i hi => ⟨(he i hi).1, (he i hi).2.1, hv.single hi,
    (he i hi).2.2.1, (he i hi).2.2.2⟩⟩, h'⟩

theorem insert [DecidableEq (Pack Ω)] (h : M.Covers C F U) (ha : a ∉ F)
    (hp : M.Point C a) (hw : M.Witness C a d) (hf : M.Free d (C ⊔ F.sup U))
    (hd : M.Distant d (F.sup U)) :
    M.Covers C (insert a F) (Function.update U a d) := by
  have he (i) (hi : i ∈ F) : Function.update U a d i = U i :=
    Function.update_of_ne (show i ≠ a from fun e => ha (e ▸ hi)) _ _
  have h' := h.congr he
  constructor
  · apply h'.cross.insert ha
    · rwa [Function.update_self, Finset.sup_congr rfl he]
    intro j hj
    rw [Function.update_self, he _ hj]
    exact (hd.right (Finset.le_sup hj)).symm (h.cross.single hj).inv
  · intro i hi
    rcases Finset.mem_insert.mp hi with rfl|hi
    · exact hp
    exact h.point _ hi
  intro i hi
  rcases Finset.mem_insert.mp hi with rfl|hi
  · rwa [Function.update_self]
  exact h'.cover i hi

end Covers

theorem Joint.empty (M : Home L Ω) (C : Pack Ω) : M.Joint C ∅ :=
  ⟨fun _ => ⊥, Cross.empty _ _ _, by simp, by simp⟩

theorem Joint.sub (h : M.Joint C F) (hg : G ⊆ F) : M.Joint C G :=
  h.imp fun _ hh => hh.sub hg

theorem Joint.point (h : M.Joint C F) (ha : a ∈ F) : M.Point C a :=
  h.choose_spec.point _ ha

theorem Point.joint (h : M.Point C a) : M.Joint C {a} := by
  obtain ⟨d, hd⟩ := h.has
  exact ⟨fun _ => d, Cross.one _ hd.free, by simpa, by simpa⟩

theorem Joint.fresh [Nonempty Ω] [Countable L.Symbols] (h : M.Joint C F)
    (hz : Tame L z) : ∃ V, M.Covers C F V ∧ ∀ a ∈ F, M.Distant (V a) z :=
  h.choose_spec.freshen hz

theorem Joint.tame (h : M.Joint C F) : Tame L (F.sup id) :=
  Tame.fin_sup (fun _ ha => (h.point ha).self)

end
end Home

end

/-! ## Synchronizing the covers of two independent sets

Only two sets are needed in the circuit argument. At each common
point we place a new cover simultaneously for both sets.
-/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a d u : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {s p q z : Pack Ω} {F G I : Finset (Pack Ω)} {U V W : Pack Ω → Pack Ω}

variable [Nonempty Ω] [Countable L.Symbols]

theorem Point.two (h : M.Point C a) (hz : Tame L z)
    (hp : M.Probe C p) (hq : M.Probe C q)
    (hf : M.Free p (C ⊔ a)) (hg : M.Free q (C ⊔ a)) :
    ∃ d, M.Witness C a d ∧ M.Distant d z ∧ M.Apart C d p ∧ M.Apart C d q := by
  obtain ⟨d, hd, he⟩ := h.fresh (hz.sup (hp.tame.sup hq.tame))
  have hdp := he.right (le_sup_of_le_right le_sup_left) (u := p)
  have hdq := he.right (le_sup_of_le_right le_sup_right) (u := q)
  let X : Bool → Pack Ω := fun i => if i then q else p
  have hX (i : Bool) : M.Probe C (X i) := by cases i; exact hp; exact hq
  obtain ⟨f, hf', hfa, hf''⟩ := simultaneous (F := Finset.univ) (U := X)
    (s := C ⊔ a) (h.base.sup hd.tame) (fun i _ => (hX i).fin) (fun i _ => (hX i).tame)
    (by intro i _; cases i; exact hf; exact hg) (by
      intro i _
      apply (hX i).dist.add hd.free
      cases i
      · exact hdp.symm hp.free.inv
      exact hdq.symm hq.free.inv)
  simp only [Pack.act_sup, (hfa.le le_sup_left).act] at hf''
  have hw := hd.fix hf' hfa
  exact ⟨_, hw, (he.right le_sup_left).act_left hf',
    Apart.of_free hw.free (hf'' false (Finset.mem_univ _)) (hdp.act_left hf'),
    Apart.of_free hw.free (hf'' true (Finset.mem_univ _)) (hdq.act_left hf')⟩

open scoped Classical in
omit [Nonempty Ω] [Countable L.Symbols] in
theorem Covers.change (h : M.Covers C F U) (ha : a ∈ F)
    (hw : M.Witness C a d) (hd : M.Apart C d ((F.erase a).sup U))
    (hz : M.Distant d z) (hu : ∀ i ∈ F, M.Distant (U i) z) :
    M.Covers C F (Function.update U a d) ∧ ∀ i ∈ F, M.Distant (Function.update U a d i) z := by
  refine ⟨⟨h.cross.change ha hd.fst hd.dist, h.point, ?_⟩, ?_⟩
  · intro i hi
    by_cases he : i = a
    · subst i; rwa [Function.update_self]
    rw [Function.update_of_ne he]
    exact h.cover _ hi
  intro i hi
  by_cases he : i = a
  · subst i; rwa [Function.update_self]
  rw [Function.update_of_ne he]
  exact hu i hi

theorem sync_aux (h : M.Joint C F) (g : M.Joint C G) (hz : Tame L z)
    (he : ∀ a ∈ I, C ⊔ a ≤ z) (hf : I ⊆ F) (hg : I ⊆ G) :
    ∃ U V, M.Covers C F U ∧ M.Covers C G V ∧
      (∀ i ∈ F, M.Distant (U i) z) ∧ (∀ i ∈ G, M.Distant (V i) z) ∧
      ∀ i ∈ I, U i = V i := by
  classical
  induction I using Finset.induction_on with
  | empty =>
    obtain ⟨U, hU, hu⟩ := h.fresh hz
    obtain ⟨V, hV, hv⟩ := g.fresh hz
    exact ⟨U, V, hU, hV, hu, hv, by simp⟩
  | insert a I ha ih =>
    have hs := Finset.subset_insert a I
    obtain ⟨U, V, hU, hV, hu, hv, eq⟩ :=
      ih (fun i hi => he i (hs hi)) (hs.trans hf) (hs.trans hg)
    have h₀ := Finset.mem_insert_self a I
    have hp := h.point (hf h₀)
    have h₁ := hU.omit_one (hf h₀) fun i hi => (hu i hi).right (he a h₀)
    have h₂ := hV.omit_one (hg h₀) fun i hi => (hv i hi).right (he a h₀)
    obtain ⟨d, hd, hdz, hp', hq'⟩ := hp.two hz
      (hU.sub (Finset.erase_subset a _)).probe (hV.sub (Finset.erase_subset a _)).probe h₁ h₂
    obtain ⟨hU', hu'⟩ := hU.change (hf h₀) hd hp' hdz hu
    obtain ⟨hV', hv'⟩ := hV.change (hg h₀) hd hq' hdz hv
    refine ⟨_, _, hU', hV', hu', hv', fun i hi => ?_⟩
    rcases Finset.mem_insert.mp hi with rfl|hi
    · simp
    have hia : i ≠ a := fun e => ha (e ▸ hi)
    rw [Function.update_of_ne hia, Function.update_of_ne hia, eq _ hi]

open scoped Classical in
theorem synchronize (h : M.Joint C F) (g : M.Joint C G) (hz : Tame L z)
    (he : ∀ a ∈ F ∩ G, C ⊔ a ≤ z) :
    ∃ U, M.Covers C F U ∧ M.Covers C G U ∧ ∀ i ∈ F, M.Distant (U i) z := by
  obtain ⟨U, V, hU, hV, hu, _, he⟩ := sync_aux h g hz he Finset.inter_subset_left Finset.inter_subset_right
  let W := fun i => if i ∈ F then U i else V i
  have eq (i) (hi : i ∈ F) : W i = U i := ite_eq_left hi
  refine ⟨W, hU.congr eq, hV.congr ?_, fun i hi => eq _ hi ▸ hu i hi⟩
  intro i hi
  by_cases h : i ∈ F
  · exact (eq i h).trans (he i (Finset.mem_inter.mpr ⟨h, hi⟩))
  exact ite_eq_right h

end Home

end

/-! ## Intersection of supports inside an independent set

This form of circuit elimination avoids choosing either circuit.
Two supports of a dependence have an intersection which still supports
that dependence.
-/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a d : Pack Ω}
    {M : Home L Ω} {B C : Pack Ω}

namespace Home

variable {z : Pack Ω} {F G H I : Finset (Pack Ω)} {U : Pack Ω → Pack Ω}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]

theorem Covers.adjoin (h : M.Covers C F U) (hp : M.Point C a)
    (hf : M.Free (F.sup U) (C ⊔ a)) : M.Joint C (Insert.insert a F) := by
  by_cases h' : a ∈ F
  · rw [Finset.insert_eq_of_mem h']
    exact ⟨_, h⟩
  obtain ⟨d, hd, he⟩ := hp.fresh h.probe.tame
  obtain ⟨f, hf', hfa, hh⟩ := hf.extend_right d
  have hw := hd.fix hf' hfa
  have hg := hw.free.swap (hh.right (sup_le_sup le_sup_left le_rfl)) (he.act_left hf')
  exact ⟨_, h.insert h' hp hw hg (he.act_left hf')⟩

theorem Covers.difference (h : M.Covers C F U) (hp : M.Point C a)
    (hd : ∀ i ∈ F, M.Distant (U i) (C ⊔ a))
    (hg : G ⊆ F) (hi : I ⊆ G) (hf : M.Free (I.sup U) (C ⊔ a))
    (hn : ¬ M.Joint C (Insert.insert a G)) :
    M.Witness (C ⊔ I.sup U) a ((G \ I).sup U) := by
  have hs := h.sub (Finset.sdiff_subset.trans hg : G \ I ⊆ F)
  have ht := h.cross.apart (hi.trans hg) (Finset.sdiff_subset.trans hg) Finset.disjoint_sdiff
  refine ⟨hs.probe.fin, hs.probe.tame, ht.snd, ?_, ?_⟩
  · rw [sup_right_comm]
    exact (hs.cross.distant (fun i h' => hd i (hg (Finset.mem_sdiff.mp h').1))).add
      hf ht.symm.dist
  intro hh
  rw [sup_right_comm] at hh
  apply hn ((h.sub hg).adjoin hp ?_)
  have h' := hf.product hh
  rwa [← Finset.sup_union, Finset.union_sdiff_of_subset hi] at h'

theorem Joint.inter (h : M.Joint C F) (hg : G ⊆ F) (hh : H ⊆ F)
    (hn : ¬M.Joint C (Insert.insert a G)) (hn' : ¬M.Joint C (insert a H)) :
    ¬M.Joint C (insert a (G ∩ H)) := by
  intro hi
  have hp := hi.point (Finset.mem_insert_self _ _)
  have hnot : a ∉ F := fun ha => hn (h.sub (Finset.insert_subset ha hg))
  let I := G ∩ H
  obtain ⟨z, hz, hz'⟩ := hp.stable
  let B := C ⊔ a ⊔ F.sup id ⊔ z
  have hb : Tame L B := (hp.tame.sup h.tame).sup hz
  have hca : C ⊔ a ≤ B := le_sup_of_le_left le_sup_left
  obtain ⟨U, hU, hU', hu⟩ := synchronize h hi hb (fun i he =>
    sup_le (le_sup_left.trans hca) (le_sup_of_le_left (le_sup_of_le_right
      (Finset.le_sup (f := id) (Finset.mem_inter.mp he).1))))
  have hd (i) (he : i ∈ F) := (hu i he).right hca
  have hif : I ⊆ F := Finset.inter_subset_left.trans hg
  have hdi (i) (he : i ∈ insert a I) : M.Distant (U i) (C ⊔ a) := by
    rcases Finset.mem_insert.mp he with rfl|he
    · exact (hU'.cover _ (Finset.mem_insert_self _ _)).dist
    exact hd i (hif he)
  have hf : M.Free (I.sup U) (C ⊔ a) := by
    have hi' := hU'.omit_one (Finset.mem_insert_self _ _) hdi
    rwa [Finset.erase_insert (fun he => hnot (hif he))] at hi'
  have hs : M.Ext (C ⊔ a) (I.sup U) :=
    ⟨(hU.sub hif).probe.tame, hf, (hU.cross.sub hif).distant fun i he => hd _ (hif he)⟩
  have he := hz' hs ((hU.cross.sub hif).distant fun i he => (hu i (hif he)).right le_sup_right)
  apply he (hU.difference hp hd hg (I := I) Finset.inter_subset_left hf hn)
    (hU.difference hp hd hh Finset.inter_subset_right hf hn')
  have hx := hU.cross.split hif (show F \ I ⊆ F from Finset.sdiff_subset) Finset.disjoint_sdiff
  apply hx.apart
  · exact Finset.sdiff_subset_sdiff hg (Finset.Subset.refl _)
  · exact Finset.sdiff_subset_sdiff hh (Finset.Subset.refl _)
  exact Finset.disjoint_left.mpr fun i hi hj =>
    (Finset.mem_sdiff.mp hi).2 (Finset.mem_inter.mpr
      ⟨(Finset.mem_sdiff.mp hi).1, (Finset.mem_sdiff.mp hj).1⟩)

end Home

end

/-! ## The finitary matroid of points -/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω : Type} [L.Structure Ω] {g : Ω ≃[L] Ω} {S : Set Ω} {a b : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {z : Pack Ω} {n : ℕ} {F I J : Finset (Pack Ω)}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]

theorem Joint.swap (h : M.Joint C I) (g : M.Joint C J) (ha : a ∈ J)
    (hn : ¬M.Joint C (insert a I)) :
    ∃ b ∈ I, b ∉ J ∧ M.Joint C (insert a (I.erase b)) := by
  by_contra! he
  have aux (F : Finset (Pack Ω)) (hf : F ⊆ I \ J) : ¬ M.Joint C (insert a (I \ F)) := by
    induction F using Finset.induction_on with
    | empty => simpa using hn
    | insert i F hi ih =>
      obtain ⟨hiI, hiJ⟩ := Finset.mem_sdiff.mp (hf (Finset.mem_insert_self _ _))
      have hh := h.inter (show I \ F ⊆ I from Finset.sdiff_subset) (Finset.erase_subset i _)
        (ih ((Finset.subset_insert _ _).trans hf)) (he i hiI hiJ)
      have eq : (I \ F) ∩ I.erase i = I \ insert i F := by ext; simp; tauto
      rwa [eq] at hh
  apply aux (I \ J) (Finset.Subset.refl _)
  exact g.sub (Finset.insert_subset ha (by intro x hx; simp at hx; tauto))

theorem Joint.augment (h : M.Joint C F) (g : M.Joint C J) (hc : F.card < J.card) :
    ∃ a ∈ J, a ∉ F ∧ M.Joint C (insert a F) := by
  by_contra! he
  let P (n : ℕ) := ∃ I, M.Joint C I ∧ I.card = F.card ∧
    (∀ a ∈ J, a ∉ I → ¬M.Joint C (insert a I)) ∧ (I ∩ J).card = n
  have hb (n) (hn : P n) : n ≤ J.card := by
    obtain ⟨I, _, _, _, rfl⟩ := hn
    exact Finset.card_le_card Finset.inter_subset_right
  obtain ⟨_, ⟨I, hi, heq, hn, rfl⟩, hm⟩ := greatest (P := P) ⟨_, F, h, rfl, he, rfl⟩ hb
  obtain ⟨a, haj, hai⟩ := Finset.exists_mem_notMem_of_card_lt_card (heq ▸ hc : I.card < J.card)
  obtain ⟨b, hbi, hbj, hab⟩ := hi.swap g haj (hn a haj hai)
  let K := insert a (I.erase b)
  have hK : K.card = F.card := by
    unfold K
    rw [Finset.card_insert_of_notMem
      (fun h' => hai (Finset.mem_of_mem_erase h')), Finset.card_erase_of_mem hbi]
    have := Finset.card_pos.mpr ⟨b, hbi⟩
    omega
  have he' (x) (hx : x ∈ J) (hx' : x ∉ K) : ¬M.Joint C (insert x K) := by
    intro hk
    have hxa : x ≠ a := fun eq => hx' (Finset.mem_insert.mpr (Or.inl eq))
    have hxi : x ∉ I := fun h' => hx' (Finset.mem_insert.mpr (Or.inr
      (Finset.mem_erase.mpr ⟨fun e => hbj (e ▸ hx), h'⟩)))
    have aux (z : Pack Ω) (hz : z ∈ J) (hz' : z ∉ I) :
        ¬ M.Joint C (insert b (insert z (I.erase b))) := by
      rw [Finset.insert_comm, Finset.insert_erase hbi]
      exact hn z hz hz'
    have hh := hk.inter (Finset.subset_insert x K)
      (show insert x (I.erase b) ⊆ insert x K from Finset.insert_subset_insert x (Finset.subset_insert _ _))
      (aux a haj hai) (aux x hx hxi)
    have eq : K ∩ insert x (I.erase b) = I.erase b := by
      ext i
      simp only [K, Finset.mem_inter, Finset.mem_insert]
      grind
    rw [eq, Finset.insert_erase hbi] at hh
    exact hh hi
  have hh := hm _ ⟨K, hab, hK, he', rfl⟩
  have hlt : I ∩ J ⊂ K ∩ J := by
    refine ⟨?_, fun e => hai (Finset.mem_inter.mp (e (Finset.mem_inter.mpr
      ⟨Finset.mem_insert_self _ _, haj⟩))).1⟩
    intro i hi
    obtain ⟨hi, hj⟩ := Finset.mem_inter.mp hi
    exact Finset.mem_inter.mpr ⟨Finset.mem_insert_of_mem (Finset.mem_erase.mpr
      ⟨fun eq => hbj (eq ▸ hj), hi⟩), hj⟩
  exact (Finset.card_lt_card hlt).not_ge hh

noncomputable def geom (M : Home L Ω) (C : Pack Ω) : Matroid (Pack Ω) :=
  (IndepMatroid.ofFinset {a | M.Point C a} (M.Joint C) (Joint.empty _ _)
    (fun _ _ h hs => h.sub hs) (fun _ _ h g => h.augment g)
    (fun _ h _ ha => h.point ha)).matroid

instance geom_finitary (M : Home L Ω) (C : Pack Ω) : (M.geom C).Finitary := by
  exact ⟨fun I h F hf => (h F hf F.finite_toSet) F Set.Subset.rfl⟩

theorem ground (M : Home L Ω) (C : Pack Ω) : (M.geom C).E = {a | M.Point C a} := rfl

theorem indep_iff : (M.geom C).Indep F ↔ M.Joint C F := by
  exact ⟨fun h => h F Set.Subset.rfl, fun h _ hs => h.sub (Finset.coe_subset.mp hs)⟩

theorem indep_iff_all {S : Set (Pack Ω)} :
    (M.geom C).Indep S ↔ ∀ F : Finset (Pack Ω), (F : Set _) ⊆ S → M.Joint C F := Iff.rfl

theorem Joint.indep (h : M.Joint C F) : (M.geom C).Indep F := indep_iff.mpr h

end Home

end

end
end VC
