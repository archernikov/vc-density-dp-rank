module

public import VCdensity.Geometry.Frame

/-! # Propagation of dependence along paths -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## Passing dependence from one row to the next

We quantify over all closed tests containing the common base. This lets
us enlarge that base during the induction without a separate argument.
-/

section
variable {L : Language.{0, 0}} {Ω α ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {d : Pack Ω}
    {M : Home L Ω} {B C : Pack Ω}

namespace Home

variable {p z : Pack Ω} {F : Finset (Pack Ω)}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]

namespace Panel
variable [Countable α] {o : Pack Ω} (P : M.Panel C o ι α) (i : ι)
variable {e v : Pack Ω} {Q Z : Set (Pack Ω)} {K : Finset ι}

theorem switch (hf : Fix f M.dom) (hc : Fix f C)
    (hm : ∀ z ∈ insert (P.d i) (P.F i : Set (Pack Ω)), Modulo (M.geom C) Q z (f • z))
    (hs : Q ⊆ (M.geom C).closure Z)
    (ht : (P.F i : Set (Pack Ω)) ⊆ (M.geom C).closure Z) :
    (f • P.x i ∈ (M.geom C).closure Z →
      (f • P.y i ∈ (M.geom C).closure Z ↔ P.d i ∈ (M.geom C).closure Z)) ∧
    (P.d i ∈ (M.geom C).closure Z →
      (f • P.y i ∈ (M.geom C).closure Z ↔ f • P.x i ∈ (M.geom C).closure Z)) := by
  have he (z) (hz : z ∈ insert (P.d i) (P.F i : Set (Pack Ω))) :
      z ∈ (M.geom C).closure Z ↔ f • z ∈ (M.geom C).closure Z := by
    have hg : M.Point C z := by
      rcases hz with rfl|hz
      · exact P.dg i
      exact P.bg i (P.fs i hz)
    exact (hm _ hz).test hs hg (hg.fix hf hc)
  have ht' : Pack.rot f '' (P.F i : Set (Pack Ω)) ⊆ (M.geom C).closure Z := by
    rintro _ ⟨z, hz, rfl⟩
    exact (he _ (.inr hz)).mp (ht hz)
  have hh := (triangle_act hf hc (P.triangles i)).test ht'
  have hd := he _ (Set.mem_insert _ _)
  exact ⟨fun hx => (hh.1 hx).trans hd.symm, fun hx => hh.2 (hd.mp hx)⟩

def State (K : Finset ι) (v e : Pack Ω) : Prop :=
  M.Linked C e o ∧ ∀ j Z, M.region C v ⊆ (M.geom C).closure Z →
    (P.rest j : Set (Pack Ω)) ⊆ (M.geom C).closure Z →
    (j ∉ K → e ∈ (M.geom C).closure Z) ∧
    (j ∈ K → (P.F j : Set (Pack Ω)) ⊆ (M.geom C).closure Z →
      (e ∈ (M.geom C).closure Z ↔ P.d j ∈ (M.geom C).closure Z))

theorem init : P.State ∅ ⊥ o :=
  ⟨.refl _, fun j _ _ hs => ⟨fun _ => hs (P.os j), fun h => (Finset.notMem_empty _ h).elim⟩⟩

theorem pass (h : P.State K v e) (hi : i ∉ K)
    (ht : M.Transport C (P.x i) e (insert (P.d i) (P.F i : Set (Pack Ω))) (M.region C p)) :
    ∃ e', P.State (insert i K) (v ⊔ p) e' := by
  obtain ⟨f, hf, hc, eq, hm⟩ := ht
  have hl := (P.second i).fix hf hc
  rw [eq] at hl
  refine ⟨_, hl.symm.trans h.1, fun j Z hs ht' => ?_⟩
  have hprev := h.2 j Z ((M.region_mono C le_sup_left).trans hs) ht'
  have hnew := P.switch i hf hc hm ((M.region_mono C le_sup_right).trans hs)
  rw [eq] at hnew
  by_cases he : j = i
  · subst j
    exact ⟨fun h => (h (Finset.mem_insert_self _ _)).elim,
      fun _ hh => (hnew hh).1 (hprev.1 hi)⟩
  have hb : (P.B i : Set (Pack Ω)) ⊆ (M.geom C).closure Z :=
    fun _ h => ht' (P.other he h)
  have hd := Matroid.closure_subset_closure_of_subset_closure hb (P.ds i)
  have hh := (hnew (fun _ h => hb (P.fs _ h))).2 hd
  exact ⟨fun hj => hh.mpr (hprev.1 (fun h => hj (Finset.mem_insert_of_mem h))),
    fun hj hF => hh.trans (hprev.2 ((Finset.mem_insert.mp hj).resolve_left he) hF)⟩

end Panel

end Home

end

/-! ## Accumulating fresh probes -/

section
variable {L : Language.{0, 0}} {Ω α ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {d t u : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {p w z : Pack Ω} {r : ℕ} {F : Finset (Pack Ω)}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]

namespace Panel
variable [Countable α] {o : Pack Ω} (P : M.Panel C o ι α) (i : ι)
variable {e v : Pack Ω} {Q Z : Set (Pack Ω)} {K : Finset ι}

theorem walk (hp : M.Probe C p) (hs : (P.R : Set (Pack Ω)) ⊆ M.region C p)
    (hr : Low L r w) (K : Finset ι) :
    ∃ v e, M.Probe C v ∧ M.Free v (C ⊔ (p ⊔ w)) ∧ P.State K v e := by
  induction K using Finset.induction_on with
  | empty => exact ⟨_, _, .bot _ _, M.bot_free _, P.init⟩
  | insert i K hi ih =>
    obtain ⟨v, e, hv, hf, h⟩ := ih
    obtain ⟨Z, hZ⟩ := hv.basis
    have hd := (hp.separate hv (hf.right (sup_le_sup le_rfl le_sup_left))).symm
      hZ.indep P.joint.indep hZ.subset hs
    let F := Z ∪ P.rest i ∪ {P.x i}
    have h₀ : Direct (M.geom C) F (↑(insert (P.d i) (P.F i)) : Set (Pack Ω)) := by
      simp only [F, Finset.coe_union, Finset.coe_singleton, Finset.coe_insert]
      exact P.start i hd
    have hh := (M.geom C).subset_closure _ h₀.left.subset_ground
    have hx := hh (show P.x i ∈ F from Finset.mem_union_right _ (Finset.mem_singleton_self _))
    have hr' : (P.rest i : Set (Pack Ω)) ⊆ (M.geom C).closure F :=
      fun _ hi => hh (Finset.mem_union_left _ (Finset.mem_union_right _ hi))
    have hz : (Z : Set (Pack Ω)) ⊆ (F : Set (Pack Ω)) :=
      fun _ hi => Finset.mem_union_left _ (Finset.mem_union_left _ hi)
    have he := (h.2 i F (hZ.subset_closure.trans ((M.geom C).closure_mono hz)) hr').1 hi
    obtain ⟨_, hrt⟩ := hp.low
    obtain ⟨_, hrv⟩ := hv.low
    obtain ⟨u, hu, hu', ht⟩ := transport h₀ hx he ((P.first i).trans h.1.symm) ((hrt.sup hr).sup hrv)
    rw [Finset.coe_insert] at ht
    obtain ⟨e', he'⟩ := P.pass i h hi ht
    rw [← sup_assoc] at hu'
    exact ⟨_, _, hv.product hu (hu'.right (sup_le_sup le_sup_left le_rfl)), hf.product hu', he'⟩

theorem test (h : P.State K v e) (hi : i ∈ K)
    (hb : (M.geom C).IsBasis Q (M.region C v)) (z : Pack Ω) :
    let Y := Q ∪ ↑(P.rest i) ∪ insert z (P.F i : Set (Pack Ω))
    e ∈ (M.geom C).closure Y ↔ P.d i ∈ (M.geom C).closure Y := by
  intro Y
  have hq : Q ⊆ Y := fun _ he => .inl (.inl he)
  apply (h.2 i Y (hb.subset_closure.trans ((M.geom C).closure_mono hq)) ?_).2 hi
  · intro x hx
    exact (M.geom C).mem_closure_of_mem' (.inr (.inr hx)) (P.bg _ (P.fs _ hx))
  intro x hx
  exact (M.geom C).mem_closure_of_mem' (.inl (.inr hx))
    (P.joint.indep.subset_ground (Finset.mem_sdiff.mp hx).1)

theorem broken (h : P.State K v e) (hi : i ∈ K) (hv : M.Probe C v)
    (hs : Separated (M.geom C) (M.region C v) P.R) :
    Broken L (M.dom ∪ ((C ⊔ P.R.sup id ⊔ v : Pack Ω) : Set Ω)) e (P.X i 0) (P.X i 1) := by
  intro he
  rw [Set.union_assoc] at he
  obtain ⟨f, hf, hc, eq⟩ := M.move (t := C ⊔ P.R.sup id ⊔ v ⊔ e) he
  have hv' := hc.le le_sup_left
  have hr := hv'.le le_sup_left
  have hm := hr.le le_sup_left
  obtain ⟨Z, hZ⟩ := hv.basis
  have hz' := basis_act hf hm hZ
  rw [region_image hf hm, (hv'.le le_sup_right).act] at hz'
  have hd : e ∈ (M.geom C).closure
      (↑Z ∪ ↑(P.rest i) ∪ insert (P.d i) (P.F i : Set (Pack Ω))) :=
    (P.test i h hi hZ _).mpr ((M.geom C).mem_closure_of_mem' (.inr (.inl rfl)) (P.dg i))
  have hh := closure_act hf hm hd
  have hg := hr.le le_sup_right
  have eq' : f • P.d i = P.alt i := by rw [d, alt, Pack.act_of, eq]
  have h₀ : P.rest i ⊆ P.R := Finset.sdiff_subset
  have h₁ := (P.fs i).trans (P.sub i)
  rw [(hc.le le_sup_right).act, Set.image_union, Set.image_union, Set.image_insert_eq,
    fix_image (hg.le (Finset.sup_mono h₀)), fix_image (hg.le (Finset.sup_mono h₁)),
    Pack.rot_act, eq'] at hh
  exact P.avoid i (hs hz'.indep P.joint.indep hz'.subset Set.Subset.rfl)
    ((P.test i h hi hz' _).mp hh)

end Panel

end Home

end

/-! ## An indiscernible sequence inside a finite-rank flat

Two independent points on such a sequence would give more broken rows
than the rank of a fixed tuple. In particular every indiscernible step
within a probe flat preserves the parallel class.
-/

section
variable {L : Language.{0, 0}} {Ω α ι : Type} [L.Structure Ω] {a b d : Pack Ω} {M : Home L Ω}
    {C : Pack Ω}

namespace Home

variable {p w : Pack Ω} {r : ℕ} {F G : Finset (Pack Ω)} {U : Pack Ω → Pack Ω}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]

variable [Countable α] {o : Pack Ω}

theorem Panel.bound [Fintype ι] (P : M.Panel C o ι α) (hr : Low L r o) : Fintype.card ι ≤ r := by
  obtain ⟨U, hu⟩ := P.joint
  let w := Pack.join (fun i => P.d i ⊔ P.alt i)
  have hd (i) : M.Point C (P.d i) := P.dg i
  have he (i) : M.Point C (P.alt i) := P.eg i
  have hw : Tame L w := Tame.join (fun i => (hd i).self.sup (he i).self)
  have hw' : w.Fin := Pack.fin_join (fun i => (hd i).fin.sup (he i).fin)
  have hf : (P.R.sup id : Pack Ω).Fin := Pack.fin_sup (fun _ hi => (P.joint.point hi).fin)
  obtain ⟨_, hb⟩ := (P.joint.tame.sup hw).low (hf.sup hw')
  obtain ⟨v, e, hv, hf, h⟩ := P.walk hu.probe hu.inside hb Finset.univ
  have hs := (hu.probe.separate hv (hf.right (sup_le_sup le_rfl le_sup_left))).symm
  have h₀ : M.Free v (C ⊔ P.R.sup id ⊔ w) := by
    rw [sup_assoc]
    exact hf.right (sup_le_sup le_rfl le_sup_right)
  exact rows_bound P.rows h₀ (h.1.symm.orbit.low hr)
    (fun i => le_sup_left.trans (Pack.le_join (fun j => P.d j ⊔ P.alt j) i))
    (fun i => le_sup_right.trans (Pack.le_join (fun j => P.d j ⊔ P.alt j) i))
    (fun i => P.broken i h (Finset.mem_univ _) hv (hs.mono Set.Subset.rfl hu.inside))

theorem line {X : ℕ → α → Ω} (h : Indisc L (M.dom ∪ (C : Set Ω)) X)
    (hp : M.Probe C p) (hs : ∀ i, Pack.of (X i) ∈ M.region C p) :
    ¬Direct (M.geom C) {Pack.of (X 0)} {Pack.of (X 1)} := by
  intro hd
  obtain ⟨G, F, a, b, Y, hh⟩ := scene h hp hs hd
  have ha : a ∈ G := by change a ∈ (G : Set (Pack Ω)); rw [hh.shape]; exact .inl rfl
  obtain ⟨r, hr⟩ := (hh.joint.point ha).low
  obtain ⟨o, ho, ⟨P⟩⟩ := hh.panel (r+1)
  have hb := P.bound (ho.low hr)
  simp at hb

end Home

end

/-! ## Parallel classes in a probe flat -/

section
variable {L : Language.{0, 0}} {Ω : Type} [L.Structure Ω] {a b : Pack Ω} {M : Home L Ω}
    {C : Pack Ω}

namespace Home

variable {p : Pack Ω}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]

theorem Linked.parallel (h : M.Linked (C ⊔ p) a b) (hp : M.Probe C p)
    (ha : a ∈ M.region C p) : (M.geom C).closure {a} = (M.geom C).closure {b} := by
  induction h with
  | refl => rfl
  | step X hx =>
    have hh (i) : Pack.of (X i) ∈ M.region C p := orbit_mem ha (Linked.pair hx 0 i).orbit
    have hn := line (Indisc.mono hx (Set.union_subset_union_right _ le_sup_left)) hp hh
    have eq (x : Pack Ω) : insert x (∅ : Set (Pack Ω)) = {x} := by ext; simp
    rw [← eq, ← eq]
    apply Matroid.closure_insert_congr
    rw [eq]
    constructor
    · by_contra he
      obtain ⟨hi, hd⟩ := ((hh 1).1.single.notMem_closure_iff ha.1).mp he
      apply hn
      exact ⟨Set.disjoint_singleton_left.mpr hd, by rw [Set.singleton_union]; exact hi⟩
    exact (Direct.empty ha.1.single).symm.out_left rfl
  | rev h ih => exact (ih (orbit_mem ha h.symm.orbit)).symm
  | chain h _ ih ij => exact (ih ha).trans (ij (orbit_mem ha h.orbit))

theorem region_back (h : (M.geom C).closure {a} = (M.geom C).closure {b})
    (ha : M.Point C a) (hp : M.Probe C p) (hb : b ∈ M.region C p) : a ∈ M.region C p := by
  apply hp.span (Set.singleton_subset_iff.mpr hb)
  rw [← h]
  exact (M.geom C).mem_closure_self _ ha

end Home

end

/-! ## Propagating containment along deletion paths -/

section
variable {L : Language.{0, 0}} {Ω α ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b d t : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {H I : Finset (Pack Ω)}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]
variable {x y : ι × α → Ω} {v : Pack Ω} {H : Finset ι} [Countable α] [Countable ι]

omit [Nonempty Ω] [Countable L.Symbols] in
theorem Path.probe (h : Path L M.dom t x y) (hc : M.Free C t)
    (hx : M.Probe C (part x H)) : M.Probe C (part y H) := by
  obtain ⟨f, hf, hc, eq⟩ := h.move hc
  have hh := hx.fix hf hc
  rwa [part_act, eq] at hh

def Inside (M : Home L Ω) (C v : Pack Ω) (H : Finset ι)
    (x : ι × α → Ω) (I : Finset (Pack Ω)) :=
  ∀ i, (I : Set (Pack Ω)) ⊆ M.region C (v ⊔ part x (H.erase i))

omit [Nonempty Ω] [Countable L.Symbols] in
theorem contains_probe (hx : M.Probe C (part x H))
    (hv : M.Probe C v) (hf : M.Free v (C ⊔ t)) (he : Pack.of x ≤ t) (i : ι) :
    M.Probe C (v ⊔ part x (H.erase i)) := by
  rw [sup_comm]
  have hl := Finset.erase_subset i H
  exact (hx.sub (part_mono hl)).product hv
    (hf.right (sup_le_sup le_rfl ((part_le x _).trans he)))

theorem Path.propagate (h : Path L M.dom t x y) (hc : M.Free C t)
    (hv : M.Probe C v) (hf : M.Free v (C ⊔ t)) (hx : M.Probe C (part x H))
    (hi : M.Inside C v H x I) : M.Inside C v H y I := by
  induction h with
  | refl => exact hi
  | trans h _ ih ij => exact ij (h.probe hc hx) (ih hx hi)
  | @edge x y i hX hY hs he =>
    have hv' := hf
    rw [sup_comm] at hv'
    have ha := (hc.product hv').right (sup_le hX hY)
    have hh : Path L M.dom t x y := .edge i hX hY hs he
    have hy := hh.probe hc hx
    have hu := contains_probe hx hv hf hX i
    intro j d hd
    have hd' := hi i hd
    have hy' : part x (H.erase i) ≤ Pack.of y := by rw [hs.part_eq]; exact part_le _ _
    obtain ⟨f, hf', hg, eq, hl⟩ := step_aut he ha (part_le x (H.erase i)) hy' d
    rw [sup_assoc] at hl
    have hm := hl.parallel hu hd'
    have hj := region_fix hf' ((hg.le le_sup_left).le le_sup_left) (hi j hd)
    rw [Pack.act_sup, ((hg.le le_sup_left).le le_sup_right).act, part_act, eq] at hj
    exact region_back hm hd'.1 (contains_probe hy hv hf hY j) hj

omit [Nonempty Ω] [Countable L.Symbols] [Countable ι] in
theorem Inside.act (h : M.Inside C v H x I) (hf : Fix f M.dom)
    (hc : Fix f (C ⊔ part x H : Pack Ω)) :
    M.Inside C (f • v) H x (I.image (Pack.rot f)) := by
  intro i a ha
  obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
  have he := region_fix hf (hc.le le_sup_left) (h i hb)
  rw [Pack.act_sup, ((hc.le le_sup_right).le (part_mono (Finset.erase_subset i H))).act] at he
  exact he

end Home

end

end
end VC
