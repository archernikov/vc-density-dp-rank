module

public import VCdensity.Geometry.Decomposition
public import VCdensity.Geometry.Indiscernible

/-! # Independent copies of a frame -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## A bound on independent copies of the frame -/

section
variable {L : Language.{0, 0}} {Ω β ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {T : Set Ω}
    {a u : Pack Ω} {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {F G : Finset ι} {U : ι → Pack Ω} {i j : ι} {p : Pack Ω} {n r : ℕ}

variable {X Y Z R : Pack Ω}

open scoped Classical

theorem Cross.group {F : Finset ι} {U : ι → Pack Ω} (h : M.Cross C F U)
    {K : Finset β} {I : β → Finset ι} (hi : ∀ i ∈ K, I i ⊆ F)
    (hd : ∀ i ∈ K, ∀ j ∈ K, i ≠ j → Disjoint (I i) (I j)) :
    M.Cross C K (fun i => (I i).sup U) := by
  intro i he G hg hn
  have hs : G.biUnion I ⊆ F := by
    intro x hx
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
    exact hi j (hg hj) hx
  have hd' : Disjoint (G.biUnion I) (I i) := by
    apply Finset.disjoint_left.mpr
    intro x hx hx'
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
    exact Finset.disjoint_left.mp (hd j (hg hj) i he (fun eq => hn (eq ▸ hj))) hx hx'
  apply (h.split hs (hi i he) hd').free.right
  exact sup_le_sup le_rfl (Finset.sup_le fun j hj =>
    Finset.sup_mono (fun x hx => Finset.mem_biUnion.mpr ⟨j, hj, hx⟩))

variable {I J K : Finset (Pack Ω)} {W : Pack Ω → Pack Ω}

theorem Frame.broken (h : M.Frame C X I) (hw : M.Witness C X u)
    (hh : M.Covers C I W)
    (hd : ∀ i ∈ I, M.Distant (W i) (C ⊔ X ⊔ u)) :
    ¬M.Free (I.sup W) (C ⊔ u) := by
  intro he
  have hf := region_family hh h.inside fun i hi => (hd i hi).right le_sup_left
  have ha := Apart.of_free hw.free he ((hh.cross.distant
    (fun _ hi => (hd _ hi).right le_sup_right)).symm hw.free.inv)
  have h₀ : M.Family C (C ⊔ X) (insert (none : Option (Pack Ω)) (I.image some))
      (fun i => i.elim u W) := by
    let T : Option (Pack Ω) → Pack Ω := fun i => i.elim u W
    have h₁ : M.Family C (C ⊔ X) (I.image some) T := by
      apply Family.of_witnesses (Cross.image (e := some) (W := T) hh.cross)
      intro j hj
      obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hj
      exact hf.witness ha
    have h₂ := h₁.append (i := none) (by simp) hw
      (by rw [Finset.sup_image]; exact ha.symm)
    apply h₂.congr
    intro j _
    cases j with
    | none => rw [Function.update_self]; rfl
    | some j => rw [Function.update_of_ne (by simp)]
  have hb := h.bound.card h₀
  rw [Finset.card_insert_of_notMem (by simp), Finset.card_image_of_injective _ (Option.some_injective _)] at hb
  exact Nat.not_succ_le_self _ hb

def Copies (M : Home L Ω) (C u : Pack Ω) (I J : Finset (Pack Ω)) (n : ℕ) :=
  ∃ g : Fin n → (Ω ≃[L] Ω), (∀ i, Fix (g i) M.dom) ∧
    (∀ i, Fix (g i) (C ⊔ u : Pack Ω)) ∧
    (∀ i, I.image (Pack.rot (g i)) ⊆ J) ∧
    Pairwise fun i j => Disjoint (I.image (Pack.rot (g i))) (I.image (Pack.rot (g j)))

theorem Copies.zero (M : Home L Ω) (C u : Pack Ω) (I J : Finset (Pack Ω)) :
    M.Copies C u I J 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

theorem Copies.bound [Nonempty Ω] [Countable L.Symbols]
    (h : M.Copies C u I J n) (hj : M.Joint C J) (hi : M.Frame C X I)
    (ht : Tame L (C ⊔ X)) (hw : M.Witness C X u) (hr : Low L r u) : n ≤ r := by
  obtain ⟨g, hg, hg', hs, hp⟩ := h
  let Ls (i : Fin n) := I.image (Pack.rot (g i))
  have hz := Tame.join (p := fun i : Fin n => g i • X)
    fun i => (ht.mono le_sup_right).act _
  obtain ⟨W, hW, hd⟩ := hj.fresh (((ht.mono le_sup_left).sup hz).sup hw.tame)
  have hb := hW.cross.group (K := Finset.univ) (I := Ls) (fun i _ => hs i)
    (fun _ _ _ _ e => hp e)
  have he (i : Fin n) : ¬M.Free ((Ls i).sup W) (C ⊔ u) := by
    have hc := (hg' i).le le_sup_left
    have h' := hw.act (hg i)
    rw [hc.act, ((hg' i).le le_sup_right).act] at h'
    exact (hi.act (hg i) hc).broken h' (hW.sub (hs i))
      (fun a ha => (hd a (hs i ha)).right
        (sup_le_sup (sup_le_sup le_rfl (Pack.le_join (fun i : Fin n => g i • X) i)) le_rfl))
  simpa using hb.bound hr (fun i _ => he i)

theorem Copies.act (h : M.Copies C u I J n) (hf : Fix f M.dom) (hf' : Fix f (C ⊔ u : Pack Ω)) :
    M.Copies C u I (J.image (Pack.rot f)) n := by
  obtain ⟨g, hg, hg', hs, hp⟩ := h
  have eq (i : Fin n) :
      I.image (Pack.rot (f.comp (g i))) = (I.image (Pack.rot (g i))).image (Pack.rot f) := by
    rw [Finset.image_image]
    exact Finset.image_congr (fun x _ => Pack.act_trans _ _ _)
  refine ⟨fun i => f.comp (g i), fun i => (hg i).trans hf, fun i => (hg' i).trans hf', ?_, ?_⟩
  · intro i
    rw [eq]; exact Finset.image_subset_image (hs i)
  intro i j hij
  rw [eq, eq]
  exact (Finset.disjoint_image (Pack.rot f).injective).mpr (hp hij)

theorem Copies.more (h : M.Copies C u I J n) (hd : Disjoint (I : Set (Pack Ω)) (J : Set (Pack Ω))) :
    M.Copies C u I (I ∪ J) (n+1) := by
  obtain ⟨g, hg, hg', hs, hp⟩ := h
  let e := Language.Equiv.refl L Ω
  have eq : I.image (Pack.rot e) = I := by
    have he : ⇑(Pack.rot e) = id := funext fun i => Pack.act_refl _
    rw [he, Finset.image_id]
  have hd' : Disjoint I J := Finset.disjoint_left.mpr (fun _ hi hj =>
    Set.disjoint_left.mp hd hi hj)
  refine ⟨Fin.cons e g, ?_, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases
    · rw [Fin.cons_zero]; exact Fix.refl _ _
    rw [Fin.cons_succ]; exact hg _
  · intro i
    cases i using Fin.cases
    · rw [Fin.cons_zero]; exact Fix.refl _ _
    rw [Fin.cons_succ]; exact hg' _
  · intro i
    cases i using Fin.cases
    · rw [Fin.cons_zero, eq]; exact Finset.subset_union_left
    rw [Fin.cons_succ]; exact (hs _).trans Finset.subset_union_right
  intro i j hne
  cases i using Fin.cases <;> cases j using Fin.cases
  · exact (hne rfl).elim
  · rw [Fin.cons_zero, Fin.cons_succ, eq]; exact hd'.mono_right (hs _)
  · rw [Fin.cons_succ, Fin.cons_zero, eq]; exact hd'.symm.mono_left (hs _)
  rw [Fin.cons_succ, Fin.cons_succ]
  exact hp (fun h => hne (congrArg Fin.succ h))

end Home

end

/-! ## The orbit lemma

We can repeat the transport with independent blocks of auxiliary points.
One block gives a probe free over any prescribed finite-rank parameter.
-/

section
variable {L : Language.{0, 0}} {Ω : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b d : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {w z : Pack Ω} {n r : ℕ} {F G I J : Finset (Pack Ω)} {U : Pack Ω → Pack Ω}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]

def Transport (M : Home L Ω) (C a b : Pack Ω) (G Z : Set (Pack Ω)) : Prop :=
  ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f C ∧ f • a = b ∧
    ∀ d ∈ G, Modulo (M.geom C) Z d (f • d)

theorem transport_points (h : Direct (M.geom C) F G)
    (ha : a ∈ (M.geom C).closure F) (hb : b ∈ (M.geom C).closure F)
    (hl : M.Linked C a b) :
    ∃ Z : Finset (Pack Ω), Direct (M.geom C) (↑F ∪ ↑G) Z ∧ M.Transport C a b G Z := by
  have hpa : M.Point C a := (M.geom C).closure_subset_ground _ ha
  have hpb : M.Point C b := (M.geom C).closure_subset_ground _ hb
  obtain ⟨_, hr⟩ := hpa.low
  obtain ⟨z, hz, he⟩ := M.lift_fresh C hr
  have hj : M.Joint C (F ∪ G) := by rw [← indep_iff, Finset.coe_union]; exact h.indep
  obtain ⟨U, hU, hd⟩ := hj.fresh ((hpa.tame.sup hpb.tame).sup hz)
  have hf := hU.sub (show F ⊆ F ∪ G from Finset.subset_union_left)
  have hg := hU.sub (show G ⊆ F ∪ G from Finset.subset_union_right)
  have hd' := hg.cross.distant (fun _ hi => hd _ (Finset.mem_union_right _ hi))
  have hs := hf.probe.separate hg.probe (hU.cross.apart Finset.subset_union_left
    Finset.subset_union_right (by simpa using h.disj)).snd
  have hw := he .refl hl hg.probe (hd'.right le_sup_right)
    (hpa.free_of_outside hg.probe.toExt (hd'.right (le_sup_left.trans le_sup_left))
      (fun hi => (hs.mono hf.inside Set.Subset.rfl).symm.out hi hpa.single h.left.subset_ground ha))
    (hpb.free_of_outside hg.probe.toExt (hd'.right (le_sup_right.trans le_sup_left))
      (fun hi => (hs.mono hf.inside Set.Subset.rfl).symm.out hi hpb.single h.left.subset_ground hb))
  obtain ⟨f, hf', hc, eq, hm⟩ := hg.match hw
  obtain ⟨Z, hZ, hz', ht⟩ := hg.bridge hm
  exact ⟨Z, (hs h.left hZ.indep hf.inside (Set.union_subset hg.inside hz')).unassoc hZ.disj,
    f, hf', hc, eq, ht⟩

theorem transports (h : Direct (M.geom C) F G)
    (ha : a ∈ (M.geom C).closure F) (hb : b ∈ (M.geom C).closure F)
    (hl : M.Linked C a b) (n : ℕ) :
    ∃ (J : Finset (Pack Ω)) (Y : Fin n → Finset (Pack Ω)), Direct (M.geom C) (↑F ∪ ↑G) J ∧
      (∀ i, Y i ⊆ J) ∧ Pairwise (fun i j => Disjoint (Y i) (Y j)) ∧
      ∀ i, M.Transport C a b G (Y i) := by
  induction n with
  | zero =>
    exact ⟨∅, fun i => i.elim0, by rw [Finset.coe_empty]; exact Direct.empty h.indep,
      fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    obtain ⟨J, Y, hj, hs, hp, ht⟩ := ih
    have h' : Direct (M.geom C) (↑(F ∪ J) : Set (Pack Ω)) G := by
      rw [Finset.coe_union, Set.union_comm]
      exact hj.symm.unassoc h.disj
    have he := (M.geom C).closure_mono (show (F : Set _) ⊆ (↑(F ∪ J) : Set (Pack Ω)) from
      Finset.coe_subset.mpr Finset.subset_union_left)
    obtain ⟨Z, hz, hm⟩ := transport_points h' (he ha) (he hb) hl
    rw [Finset.coe_union, Set.union_right_comm] at hz
    have hd : Disjoint J Z := by simpa using (hz.disj.mono_left Set.subset_union_right)
    refine ⟨Z ∪ J, Fin.cons Z Y, ?_, ?_, ?_, ?_⟩
    · rw [Finset.coe_union, Set.union_comm (Z : Set (Pack Ω))]
      exact hz.assoc hj.disj
    · intro i
      cases i using Fin.cases
      · rw [Fin.cons_zero]; exact Finset.subset_union_left
      rw [Fin.cons_succ]; exact (hs _).trans Finset.subset_union_right
    · intro i j hne
      cases i using Fin.cases <;> cases j using Fin.cases
      · exact (hne rfl).elim
      · rw [Fin.cons_zero, Fin.cons_succ]; exact hd.symm.mono_right (hs _)
      · rw [Fin.cons_succ, Fin.cons_zero]; exact hd.mono_left (hs _)
      rw [Fin.cons_succ, Fin.cons_succ]
      exact hp (fun h => hne (congrArg Fin.succ h))
    intro i
    cases i using Fin.cases
    · rw [Fin.cons_zero]; exact hm
    rw [Fin.cons_succ]; exact ht _

theorem transport (h : Direct (M.geom C) F G)
    (ha : a ∈ (M.geom C).closure F) (hb : b ∈ (M.geom C).closure F)
    (hl : M.Linked C a b) (hr : Low L r w) :
    ∃ e, M.Probe C e ∧ M.Free e (C ⊔ w) ∧ M.Transport C a b G (M.region C e) := by
  obtain ⟨J, Y, hj, hs, hp, ht⟩ := transports h ha hb hl (r+1)
  obtain ⟨U, hu⟩ := indep_iff.mp hj.right
  have hh := hu.cross.group (K := Finset.univ) (I := Y) (fun i _ => hs i)
    (fun _ _ _ _ e => hp e)
  have he : ∃ i, M.Free ((Y i).sup U) (C ⊔ w) := by
    by_contra! hn
    have hc := hh.bound hr (fun i _ => hn i)
    simp at hc
  obtain ⟨i, hi⟩ := he
  obtain ⟨f, hf, hc, eq, hm⟩ := ht i
  have hv := hu.sub (hs i)
  exact ⟨_, hv.probe, hi, f, hf, hc, eq, fun d hd => (hm d hd).mono hv.inside⟩

end Home

end

/-! ## Independent copies in the geometry -/

section
variable {L : Language.{0, 0}} {Ω : Type} [L.Structure Ω] {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {F G : Finset (Pack Ω)}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]

theorem join_blocks {X : ℕ → Pack Ω} {G : ℕ → Finset (Pack Ω)}
    (h : ∀ i, M.Probe C (X i)) (hs : ∀ i, (G i : Set _) ⊆ M.region C (X i))
    (hi : ∀ i, M.Joint C (G i))
    (hf : ∀ (i : ℕ) (F : Finset ℕ), (∀ j ∈ F, j < i) → M.Free (X i) (C ⊔ F.sup X))
    (F : Finset ℕ) :
    M.Probe C (F.sup X) ∧ M.Joint C (F.biUnion G) ∧
      ∀ i ∈ F, ∀ j ∈ F, i ≠ j → Disjoint (G i) (G j) := by
  have hs' (F : Finset ℕ) : (↑(F.biUnion G) : Set (Pack Ω)) ⊆ M.region C (F.sup X) := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp hx
    exact M.region_mono C (Finset.le_sup hi) (hs i hx)
  induction F using Finset.induction_on_max with
  | empty =>
    rw [Finset.sup_empty, Finset.biUnion_empty]
    exact ⟨.bot _ _, by rw [← indep_iff, Finset.coe_empty]; exact (M.geom C).empty_indep, by simp⟩
  | insert i F hm ih =>
    obtain ⟨hp, hj, hd⟩ := ih
    have ha := hf i F hm
    have he := hp.separate (h i) ha hj.indep (hi i).indep (hs' F) (hs i)
    have hh (j) (hj : j ∈ F) : Disjoint (G j) (G i) := by
      have hd' : Disjoint (F.biUnion G) (G i) := Finset.disjoint_left.mpr fun _ hj hk => Set.disjoint_left.mp he.disj hj hk
      exact hd'.mono_left (fun _ e => Finset.mem_biUnion.mpr ⟨j, hj, e⟩)
    rw [Finset.sup_insert, sup_comm, Finset.biUnion_insert]
    refine ⟨hp.product (h i) ha, ?_, ?_⟩
    · rw [← indep_iff, Finset.coe_union]; exact he.symm.indep
    intro j hj k hk hne
    rcases Finset.mem_insert.mp hj with h₁|h₁ <;> rcases Finset.mem_insert.mp hk with h₂|h₂
    · exact (hne (h₁.trans h₂.symm)).elim
    · rw [h₁]; exact (hh _ h₂).symm
    · rw [h₂]; exact hh _ h₁
    exact hd j h₁ k h₂ hne

end Home

end

/-! ## Simultaneous indiscernibilization and adding a free tuple to the base -/

section
variable {L : Language.{0, 0}} {Ω α ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a : Pack Ω}
    {M : Home L Ω} {B C : Pack Ω}

namespace Home

variable {r : ℕ} {q v w z : Pack Ω}

variable [Countable α] [Countable ι] {X : ι → ℕ → α → Ω}

theorem align_rows [LinearOrder ι] {B : ι → Pack Ω}
    (h : ∀ i, Indisc L (M.dom ∪ (B i : Set Ω)) (X i)) (hb : ∀ i, B i ≤ C) :
    ∃ Y : ι → ℕ → α → Ω, Rows L (M.dom ∪ (C : Set Ω)) Y ∧
      ∀ i, ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f (B i) ∧ ∀ j, f ∘ X i j = Y i j := by
  let Z (j : ℕ) (z : ι × α) := X z.1 j z.2
  obtain ⟨U, w, hu⟩ := M.stretch C Z (ι ×ₗ ℕ)
  let Y (i : ι) (j : ℕ) (x : α) := U (toLex (i, j)) (i, x)
  refine ⟨Y, ?_, fun i => ?_⟩
  · intro e he
    let q (z : ι ×ₗ ℕ) := toLex ((ofLex z).1, e (ofLex z).1 (ofLex z).2)
    have hq : StrictMono q := by
      intro x y hxy
      rcases Prod.Lex.lt_iff.mp hxy with hxy|⟨h₁, h₂⟩
      · exact Prod.Lex.lt_iff.mpr (.inl hxy)
      apply Prod.Lex.lt_iff.mpr
      refine .inr ⟨h₁, ?_⟩
      change e (ofLex x).1 _ < e (ofLex y).1 _
      rw [h₁]
      exact he _ h₂
    obtain ⟨f, hf, hc, eq⟩ := Indisc.shift hu.indisc q hq
    exact ⟨f, hf.union hc, fun i j => funext fun x => congrFun (eq (toLex (i, j))) (i, x)⟩
  exact hu.row (hb i) (fun x => (i, x)) (h i) strictMono_id (Run.strict_fiber i)

theorem rows_free (h : Rows L (M.dom ∪ (C : Set Ω)) X)
    (hv : M.Free v (C ⊔ arr (Function.uncurry X))) :
    Rows L (M.dom ∪ ((C ⊔ v : Pack Ω) : Set Ω)) X := by
  intro e he
  obtain ⟨f, hf, eq⟩ := h e he
  obtain ⟨g, hg, hc, eg⟩ := free_shift (e := fun z : ι × ℕ => (z.1, e z.1 z.2))
    hv hf.left hf.right (fun i => eq i.1 i.2)
  exact ⟨g, hg.union hc, fun i j => eg (i, j)⟩

theorem rows_bound [Nonempty Ω] [Fintype ι] (h : Rows L (M.dom ∪ (C : Set Ω)) X)
    (hv : M.Free v (C ⊔ w)) (hr : Low L r a)
    (h₀ : ∀ i, Pack.of (X i 0) ≤ w) (h₁ : ∀ i, Pack.of (X i 1) ≤ w)
    (hb : ∀ i, Broken L (M.dom ∪ ((C ⊔ v : Pack Ω) : Set Ω)) a (X i 0) (X i 1)) :
    Fintype.card ι ≤ r := by
  obtain ⟨f, hf, hc, he⟩ := hv.extend_right (arr (Function.uncurry X))
  let Y (i j) := f ∘ X i j
  have hy : Rows L (M.dom ∪ (C : Set Ω)) Y := by
    intro e hn
    obtain ⟨g, hg, eg⟩ := h e hn
    have hh := hf.union (hc.le le_sup_left)
    refine ⟨_, hh.symm.trans (hg.trans hh), fun i j => ?_⟩
    funext x
    simpa [Y] using congrArg f (congrFun (eg i j) x)
  have hv' : M.Free v (C ⊔ arr (Function.uncurry Y)) := by
    rw [arr_act] at he
    exact he.right (sup_le_sup le_sup_left le_rfl)
  apply (rows_free hy hv').bound hr
  intro i
  have hz : Fix f w := hc.le le_sup_right
  have eq₀ : Y i 0 = X i 0 := (hz.le (h₀ i)).comp
  have eq₁ : Y i 1 = X i 1 := (hz.le (h₁ i)).comp
  rw [eq₀, eq₁]
  exact hb i

end Home

end

/-! ## An array of triples over disjoint parts of an independent set -/

section
variable {L : Language.{0, 0}} {Ω α ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a b : Pack Ω}
    {M : Home L Ω} {A B C : Pack Ω}

namespace Home

variable {n : ℕ} {F G : Finset (Pack Ω)} {U : Pack Ω → Pack Ω}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]

structure Panel (M : Home L Ω) (C o : Pack Ω) (ι α : Type) [Countable α] where
  R : Finset (Pack Ω)
  B : ι → Finset (Pack Ω)
  F : ι → Finset (Pack Ω)
  x : ι → Pack Ω
  y : ι → Pack Ω
  X : ι → ℕ → α → Ω
  joint : M.Joint C R
  root : o ∈ R
  roots : ∀ i, o ∉ B i
  sub : ∀ i, B i ⊆ R
  disj : Pairwise fun i j => Disjoint (B i) (B j)
  shape : ∀ i, (B i : Set (Pack Ω)) = insert (x i) (insert (y i) (F i : Set (Pack Ω)))
  first : ∀ i, M.Linked C (x i) o
  second : ∀ i, M.Linked C (x i) (y i)
  rows : Rows L (M.dom ∪ ((C ⊔ R.sup id : Pack Ω) : Set Ω)) X
  triangles : ∀ i, Triangle (M.geom C) (F i) (x i) (y i) (Pack.of (X i 0)) (Pack.of (X i 1))

omit [Nonempty Ω] [Countable L.Symbols] in
theorem fix_image (hf : Fix f (F.sup id : Pack Ω)) :
    Pack.rot f '' (F : Set (Pack Ω)) = (F : Set (Pack Ω)) := by
  apply (Set.image_congr (g := id) (fun i hi => (hf.le (show i ≤ F.sup id from Finset.le_sup (f := id) hi)).act)).trans
  exact Set.image_id _

theorem Scene.change [Countable α] {X Y : ℕ → α → Ω} (h : M.Scene C G F a b X)
    (hf : Fix f M.dom) (hc : Fix f (C ⊔ G.sup id : Pack Ω)) (he : ∀ i, f ∘ X i = Y i) :
    Triangle (M.geom C) F a b (Pack.of (Y 0)) (Pack.of (Y 1)) := by
  have ha : a ∈ G := by change a ∈ (G : Set (Pack Ω)); rw [h.shape]; exact .inl rfl
  have hb : b ∈ G := by change b ∈ (G : Set (Pack Ω)); rw [h.shape]; exact .inr (.inl rfl)
  have hs : F ⊆ G := by
    rw [← Finset.coe_subset, h.shape]
    exact fun _ hi => .inr (.inr hi)
  have hg := hc.le le_sup_right
  have eq := triangle_act hf (hc.le le_sup_left) h.face
  rwa [fix_image (hg.le (Finset.sup_mono hs)), (hg.le (show a ≤ G.sup id from Finset.le_sup (f := id) ha)).act,
    (hg.le (show b ≤ G.sup id from Finset.le_sup (f := id) hb)).act, Pack.act_of, Pack.act_of, he, he] at eq

theorem Scene.panel [Countable α] {X : ℕ → α → Ω}
    (h : M.Scene C G F a b X) (n : ℕ) :
    ∃ o : Pack Ω, M.Orbit C a o ∧ Nonempty (M.Panel C o (Fin n) α) := by
  obtain ⟨U, hu⟩ := h.joint
  obtain ⟨g, hg, hc, hl, hf⟩ := hu.probe.free.copies a
  let B (i : ℕ) := G.image (Pack.rot (g i))
  let A (i : ℕ) := F.image (Pack.rot (g i))
  let Z (i j : ℕ) := g i ∘ X j
  have hs (i) : M.Scene C (B i) (A i) (g i • a) (g i • b) (Z i) := h.act (hg i) (hc i)
  have hb (i) : (B i : Set (Pack Ω)) ⊆ M.region C (g i • G.sup U) := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := Finset.mem_image.mp hx
    exact region_fix (hg i) (hc i) (hu.inside hy)
  let R := (Finset.range (n+1)).biUnion B
  obtain ⟨_, hr, hd⟩ := join_blocks (fun i => hu.probe.fix (hg i) (hc i)) hb
    (fun i => (hs i).joint) hf (Finset.range (n+1))
  have hsub (i) (hi : i < n+1) : B i ⊆ R := fun _ e =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_range.mpr hi, e⟩
  let e (i : Fin n) := i.val + 1
  have he (i : Fin n) : e i < n+1 := Nat.succ_lt_succ i.isLt
  have ho : g 0 • a ∈ B 0 := by
    change g 0 • a ∈ (B 0 : Set (Pack Ω))
    rw [(hs 0).shape]; exact .inl rfl
  obtain ⟨Y, hY, hY'⟩ := align_rows (C := C ⊔ R.sup id) (fun i : Fin n => (hs (e i)).tail)
    (fun i => sup_le_sup le_rfl (Finset.sup_mono (hsub _ (he i))))
  refine ⟨_, ⟨g 0, hg 0, hc 0, rfl⟩, ⟨⟨R, B ∘ e, A ∘ e, fun i => g (e i) • a, fun i => g (e i) • b, Y,
    hr, hsub _ (Nat.zero_lt_succ _) ho, ?_, fun i => hsub _ (he i), ?_,
    fun i => (hs _).shape, fun i => hl _ _, fun i => (hs _).link, hY, ?_⟩⟩⟩
  · intro i
    exact Finset.disjoint_left.mp (hd _ (Finset.mem_range.mpr (Nat.zero_lt_succ _)) _
      (Finset.mem_range.mpr (he i)) (Nat.succ_ne_zero _).symm) ho
  · intro i j hij
    exact hd _ (Finset.mem_range.mpr (he i)) _ (Finset.mem_range.mpr (he j))
      (fun h => hij (Fin.ext (Nat.succ.inj h)))
  intro i
  obtain ⟨f, hf, hc, eq⟩ := hY' i
  exact (hs _).change hf hc eq

end Home

end

/-! ## Two independent replacements in each block -/

section
variable {L : Language.{0, 0}} {Ω α ι : Type} [L.Structure Ω] {M : Home L Ω} {B C : Pack Ω}

namespace Home

variable {F : Finset (Pack Ω)}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]

namespace Panel
variable [Countable α] {o : Pack Ω} (P : M.Panel C o ι α) (i : ι)

def d := Pack.of (P.X i 0)
def alt := Pack.of (P.X i 1)
noncomputable def rest := P.R \ P.B i

theorem xm : P.x i ∈ P.B i := by
  change P.x i ∈ (P.B i : Set (Pack Ω)); rw [P.shape]; exact .inl rfl
theorem ym : P.y i ∈ P.B i := by
  change P.y i ∈ (P.B i : Set (Pack Ω)); rw [P.shape]; exact .inr (.inl rfl)
theorem fs : P.F i ⊆ P.B i := by
  rw [← Finset.coe_subset, P.shape]; exact fun _ hi => .inr (.inr hi)
theorem ds : P.d i ∈ (M.geom C).closure (P.B i) := by
  rw [P.shape]; exact (P.triangles i).span
theorem alts : P.alt i ∈ (M.geom C).closure (P.B i) := by
  rw [P.shape]; exact (P.triangles i).span'
theorem os : o ∈ P.rest i := Finset.mem_sdiff.mpr ⟨P.root, P.roots i⟩
theorem other {i j : ι} (hne : i ≠ j) : P.B j ⊆ P.rest i :=
  fun _ hj => Finset.mem_sdiff.mpr ⟨P.sub _ hj, Finset.disjoint_right.mp (P.disj hne) hj⟩

theorem dg : P.d i ∈ (M.geom C).E := Matroid.mem_ground_of_mem_closure (P.ds i)
theorem eg : P.alt i ∈ (M.geom C).E := Matroid.mem_ground_of_mem_closure (P.alts i)
theorem bg : (P.B i : Set (Pack Ω)) ⊆ (M.geom C).E :=
  (P.joint.sub (P.sub i)).indep.subset_ground

variable {Q : Set (Pack Ω)}

theorem split (h : Direct (M.geom C) Q P.R) :
    Direct (M.geom C) (Q ∪ ↑(P.rest i)) (P.B i) := by
  have he : (↑(P.rest i) ∪ ↑(P.B i) : Set (Pack Ω)) = P.R := by
    rw [← Finset.coe_union, rest, Finset.sdiff_union_of_subset (P.sub i)]
  have hd : Disjoint (P.rest i : Set (Pack Ω)) (P.B i) :=
    Set.disjoint_left.mpr fun _ he => (Finset.mem_sdiff.mp he).2
  exact (show Direct (M.geom C) Q (↑(P.rest i) ∪ ↑(P.B i)) from he.symm ▸ h).unassoc hd

theorem start (h : Direct (M.geom C) Q P.R) :
    Direct (M.geom C) (Q ∪ ↑(P.rest i) ∪ {P.x i}) (insert (P.d i) (P.F i : Set (Pack Ω))) := by
  have ht := P.triangles i
  have hg := P.bg i
  have hh := P.split i h
  rw [P.shape] at hg hh
  exact (hh.replace_right ht.left.indep (ht.first hg)).unassoc ht.left.disj

theorem avoid (h : Direct (M.geom C) Q P.R) :
    P.d i ∉ (M.geom C).closure (Q ∪ ↑(P.rest i) ∪ insert (P.alt i) (P.F i : Set (Pack Ω))) := by
  have ht := P.triangles i
  have hg := P.bg i
  have hh := P.split i h
  rw [P.shape] at hg hh
  have he := hh.replace_right ht.right.indep (ht.second hg)
  rw [Set.union_comm {Pack.of (P.X i 0)}] at he
  exact (he.unassoc ht.right.disj.symm).out_left rfl

end Panel

end Home

end

end
end VC
