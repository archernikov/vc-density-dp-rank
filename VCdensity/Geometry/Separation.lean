module

public import VCdensity.Geometry.Formulas
public import VCdensity.Geometry.Propagation

/-! # Deleting labels and excluding free endpoints -/

namespace VC
@[expose] public section

/-! ## Rows and a block of remaining labels -/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {a d t : Pack Ω} {M : Home L Ω}
    {C D : Pack Ω}

namespace Home

variable {F G : Finset ι} {U V : ι → Pack Ω} {i j : ι} {r : ℕ}

variable {X Y Z R : Pack Ω}

structure Bundle (M : Home L Ω) (C X : Pack Ω) (F : Finset ι) (U : ι → Pack Ω) : Prop where
  cross : M.Cross C F U
  probe : ∀ i ∈ F, M.Probe C (U i)
  fail : ∀ i ∈ F, ¬M.Free (U i) (C ⊔ X)

namespace Bundle

theorem total (h : M.Bundle C X F U) : M.Probe C (F.sup U) := h.cross.probe h.probe

theorem append [DecidableEq ι] (h : M.Bundle C X F U) (hi : i ∉ F)
    (hd : M.Witness C X d) (ha : M.Apart C (F.sup U) d) :
    M.Bundle C X (insert i F) (Function.update U i d) := by
  have e (j) (hj : j ∈ F) : Function.update U i d j = U j :=
    Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) _ _
  constructor
  · apply (h.cross.congr e).insert hi
    · rw [Function.update_self, Finset.sup_congr rfl e]; exact ha.snd
    intro j hj
    rw [e _ hj, Function.update_self]
    exact ha.dist.left (Finset.le_sup hj)
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [Function.update_self]; exact hd.probe
    rw [e _ hj]; exact h.probe j hj
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · rw [Function.update_self]; exact hd.fail
  rw [e _ hj]; exact h.fail j hj

theorem bound [Nonempty Ω] {F : Finset ℕ} {U : ℕ → Pack Ω}
    (h : M.Bundle C X F U) (hr : Low L r X) (hd : M.Witness C X d)
    (ha : M.Apart C (F.sup U) d) : F.card + 1 ≤ r := by
  obtain ⟨i, hi⟩ := fresh_index F
  have hh := h.append hi hd ha
  simpa only [Finset.card_insert_of_notMem hi] using hh.cross.bound hr hh.fail

end Bundle

theorem running_append (h : M.Apart C D t) (hd : M.Free d (C ⊔ (D ⊔ t)))
    (he : M.Distant d (D ⊔ t)) :
    M.Apart C (D ⊔ d) t := by
  have hs := h.snd
  have hh := hd
  rw [sup_comm D t, ← sup_assoc] at hh
  exact ⟨h.fst.product hh, by
    rw [← sup_assoc]
    exact hs.swap (by rw [sup_right_comm]; exact hh) ((he.right le_sup_right).symm hs.inv)⟩

theorem Apart.total (h : M.Apart C D t) : M.Free (D ⊔ t) C :=
  (h.fst.right le_sup_left).product h.snd

variable [Nonempty Ω] [Countable L.Symbols] {I : Finset (Pack Ω)}

theorem Frame.add_row {F : Finset ℕ} {U : ℕ → Pack Ω}
    (h : M.Frame C X I) (hx : M.Probe C X)
    (hf : M.Bundle C X F U) (ht : M.Probe C t) (ha : M.Apart C (F.sup U) t)
    (hs : ¬(I : Set (Pack Ω)) ⊆ M.region C (F.sup U ⊔ t)) :
    ∃ (G : Finset ℕ) (V : ℕ → Pack Ω), M.Bundle C X G V ∧
      M.Apart C (G.sup V) t ∧ G.card = F.card+1 := by
  obtain ⟨a, hi, hn⟩ := Set.not_subset.mp hs
  have hp := h.inside hi
  obtain ⟨d, hd, he⟩ := hp.1.escape hn
  obtain ⟨e, hw, hd', he'⟩ := hd.fresh hp.1.tame (hx.tame.sup (hf.total.tame.sup ht.tame)) he
  have hg := hw.retarget hx.free (hd'.right le_sup_left) (hp.2 hw)
  have hap := Apart.of_free hf.total.free (he'.right (sup_le_sup le_rfl le_sup_left))
    ((hd'.right (le_sup_of_le_right le_sup_left)).symm hf.total.free.inv)
  obtain ⟨i, hi'⟩ := fresh_index F
  refine ⟨_, _, hf.append hi' hg hap, ?_, Finset.card_insert_of_notMem hi'⟩
  have eq (j) (hj : j ∈ F) : Function.update U i e j = U j :=
    Function.update_of_ne (show j ≠ i from fun e => hi' (e ▸ hj)) _ _
  rw [Finset.sup_insert, Function.update_self, Finset.sup_congr rfl eq, sup_comm e]
  exact running_append ha he' (hd'.right le_sup_right)

end Home

end

/-! ## Deleting label positions until the frame is controlled -/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω β : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {S : Set Ω}
    {M : Home L Ω} {C D : Pack Ω}

namespace Home

variable {F G H : Finset ℕ} {U V : ℕ → Pack Ω} {i j n r : ℕ} {X : Pack Ω}

variable {I : Finset (Pack Ω)} {S H : Finset β} {p : β → Pack Ω}

theorem Witness.restrict (h : M.Witness C X (S.sup p))
    (he : ∀ i ∈ S, ¬M.Free (p i) (C ⊔ X)) (hh : H ⊆ S) (hn : H.Nonempty) :
    M.Witness C X (H.sup p) := by
  have hs := Finset.sup_mono (f := p) hh
  obtain ⟨i, hi⟩ := hn
  exact ⟨h.fin.mono hs, h.tame.mono hs, h.free.left hs, h.dist.left hs,
    fun hf => he i (hh hi) (hf.left (Finset.le_sup hi))⟩

variable [Nonempty Ω] [Countable L.Symbols]
open scoped Classical

theorem delete (hr : Low L r X) (hx : M.Probe C X) (h : M.Frame C X I)
    (hf : M.Bundle C X F U) (hw : M.Witness C X (S.sup p))
    (he : ∀ i ∈ S, ¬M.Free (p i) (C ⊔ X))
    (ha : M.Apart C (F.sup U) (S.sup p)) (hn : S.Nonempty) (hsize : F.card + S.card = r+1) :
    ∃ (D : Pack Ω) (H : Finset β), H ⊆ S ∧ 2 ≤ H.card ∧ M.Probe C D ∧
      M.Witness C X (H.sup p) ∧ M.Apart C D (H.sup p) ∧
      ∀ i : β, (I : Set (Pack Ω)) ⊆ M.region C (D ⊔ (H.erase i).sup p) := by
  let Q (n : ℕ) := ∃ (G : Finset ℕ) (V : ℕ → Pack Ω) (H : Finset β), H ⊆ S ∧ H.Nonempty ∧
    M.Bundle C X G V ∧ M.Apart C (G.sup V) (H.sup p) ∧ G.card = n ∧ n + H.card = r+1
  have h₀ : Q F.card := ⟨F, U, S, Finset.Subset.refl _, hn, hf, ha, rfl, hsize⟩
  have hb (n : ℕ) (h : Q n) : n ≤ r+1 := by
    obtain ⟨_, _, _, _, _, _, _, _, he⟩ := h
    omega
  obtain ⟨_, ⟨G, V, H, hs, hH, hg, hA, rfl, eq⟩, hm⟩ := greatest (P := Q) ⟨_, h₀⟩ hb
  have hw' := hw.restrict he hs hH
  have hh : 2 ≤ H.card := by
    have := hg.bound hr hw' hA
    omega
  refine ⟨_, H, hs, hh, hg.total, hw', hA, ?_⟩
  have all (i) (hi : i ∈ H) :
      (I : Set (Pack Ω)) ⊆ M.region C (G.sup V ⊔ (H.erase i).sup p) := by
    by_contra hn'
    have hs' := Finset.sup_mono (f := p) (Finset.erase_subset i H)
    obtain ⟨G', V', hg', ha', eq'⟩ := h.add_row hx hg (hw'.probe.sub hs') (hA.mono le_rfl hs') hn'
    have hc := Finset.card_erase_add_one hi
    have e := hm G'.card ⟨G', V', H.erase i, (Finset.erase_subset i H).trans hs,
      Finset.card_pos.mp (by omega), hg', ha', rfl, by omega⟩
    omega
  intro i
  by_cases hi : i ∈ H
  · exact all i hi
  rw [Finset.erase_eq_of_notMem hi]
  obtain ⟨j, hj⟩ := hH
  exact (all j hj).trans (M.region_mono C (sup_le_sup le_rfl
    (Finset.sup_mono (Finset.erase_subset _ _))))

end Home

end

/-! ## No path to a free tuple -/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω α ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {t : Pack Ω}
    {M : Home L Ω} {C D : Pack Ω}

namespace Home

variable {n r : ℕ} {H I J : Finset (Pack Ω)}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]
variable {x y : ι × α → Ω} {v : Pack Ω} {H : Finset ι} {X : Pack Ω} [Countable α] [Countable ι]

theorem Path.copies (h : Path L M.dom t x y) (hc : M.Free C t)
    (hx : M.Probe C X) (ha : M.Frame C X I)
    (hu : M.Probe C (part x H)) (hn : H.Nonempty)
    (hd : M.Probe C D) (hd' : M.Free D (C ⊔ part x H)) (hi : M.Inside C D H x I)
    (hy : M.Free (part y H) (C ⊔ X)) (n : ℕ) :
    ∃ (v : Pack Ω) (J : Finset (Pack Ω)), M.Probe C v ∧ M.Free v (C ⊔ part x H) ∧
      M.Joint C J ∧ M.Inside C v H x J ∧ M.Copies C (part x H) I J n := by
  induction n with
  | zero =>
    exact ⟨_, ∅, hd, hd', by rw [← indep_iff, Finset.coe_empty]; exact (M.geom C).empty_indep,
      fun i => by simp, Copies.zero _ _ _ _ _⟩
  | succ n ih =>
    obtain ⟨v, J, hv, hv', hj, hi', hj'⟩ := ih
    obtain ⟨f, hf, hb, he⟩ := hv'.extend (t ⊔ X ⊔ D)
    have hc' := hb.le le_sup_left
    have hp := hv.fix hf hc'
    have hf' := he.right (sup_le_sup le_sup_left (le_sup_left.trans le_sup_left) :
      C ⊔ t ≤ C ⊔ part x H ⊔ (t ⊔ X ⊔ D))
    have hm := hi'.act hf hb
    have hmy := h.propagate hc hp hf' hu hm
    have h₀ := h.probe hc hu
    have h₁ : M.Free (f • v) (C ⊔ X ⊔ part y H) := by
      rw [sup_right_comm]
      exact he.right (by
        rw [sup_assoc]
        exact sup_le_sup le_sup_left
          ((sup_le_sup ((part_le y H).trans h.ends.2) le_rfl).trans le_sup_left))
    have h₂ := h₀.product hp (h₁.right (sup_le_sup le_sup_left le_rfl))
    have h₃ := hx.separate h₂ (hy.product h₁)
    obtain ⟨i, _⟩ := hn
    have hh := hj.act hf hc'
    have hj₀ := h₃ ha.joint.indep hh.indep ha.inside
      ((hmy i).trans (M.region_mono C (by
        rw [sup_comm (part y H)]
        exact sup_le_sup le_rfl (part_mono (Finset.erase_subset i H)))))
    have hg := he.right (sup_le_sup le_rfl le_sup_right :
      C ⊔ part x H ⊔ D ≤ C ⊔ part x H ⊔ (t ⊔ X ⊔ D))
    refine ⟨_, _, hd.product hp (hg.right (sup_le_sup le_sup_left le_rfl)),
      hd'.product hg, ?_, ?_, (hj'.act hf hb).more hj₀.disj⟩
    · rw [← indep_iff, Finset.coe_union]; exact hj₀.indep
    intro i
    rw [Finset.coe_union]
    exact Set.union_subset ((hi i).trans (M.region_mono C (sup_le_sup le_sup_left le_rfl)))
      ((hm i).trans (M.region_mono C (sup_le_sup le_sup_right le_rfl)))

theorem Path.transmit (h : Path L M.dom t x y) (hc : M.Free C t) (ht : Tame L C)
    (hx : M.Probe C X) (ha : M.Frame C X I)
    (hu : M.Witness C X (part x H)) (hn : H.Nonempty)
    (hd : M.Probe C D) (hd' : M.Free D (C ⊔ part x H)) (hi : M.Inside C D H x I) :
    ¬M.Free (part y H) (C ⊔ X) := by
  intro hy
  obtain ⟨r, hr⟩ := hu.probe.low
  obtain ⟨_, _, _, _, hj, _, hn⟩ := h.copies hc hx ha hu.probe hn hd hd' hi hy (r+1)
  exact Nat.not_succ_le_self _ (hn.bound hj ha (ht.sup hx.tame) hu hr)

end Home

end

/-! ## Exclusion of every free endpoint at the selected type -/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω α ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {S : Set Ω}
    {a b t : Pack Ω} {M : Home L Ω} {C D : Pack Ω}

namespace Home

variable {p : Pack Ω} {r : ℕ} {F H I : Finset (Pack Ω)}

open scoped Classical
variable [Nonempty Ω] [Countable L.Symbols]
variable {x y : ι × α → Ω} {H : Finset ι} {X : Pack Ω} [Countable α] [Countable ι]

/-- The local hypotheses needed from the choice of the parameters,
object, and labels. They do not require NIP of the ambient theory. -/
structure Picked (M : Home L Ω) (r : ℕ) (X : Pack Ω) (x : ι × α → Ω)
    [Fintype ι] : Prop where
  low : Low L r X
  inv : M.Inv X
  fin : (Pack.of x).Fin
  tame : Tame L (Pack.of x)
  dist : M.Distant (Pack.of x) X
  fail : ∀ i, ¬M.Free (entry x i) X
  rows : ∃ (F : Finset ℕ) (R : ℕ → Pack Ω), F.card + Fintype.card ι = r+1 ∧
    M.Bundle ⊥ X F R ∧ M.Apart ⊥ (F.sup R) (Pack.of x)

omit [Nonempty Ω] [Countable L.Symbols] in
theorem Apart.rebase (h : M.Apart ⊥ a b) (hf : M.Free (a ⊔ b) C) : M.Apart C a b := by
  have h₁ := h.fst.right le_sup_right
  have h₂ := h.snd.right le_sup_right
  exact ⟨(show M.Free (b ⊔ a) C from sup_comm a b ▸ hf).split h₁, hf.split h₂⟩

variable [Fintype ι]

theorem Picked.no_path (h : M.Picked r X x) (hp : Path L M.dom t x y) : ¬M.Free (Pack.of y) X := by
  intro he
  obtain ⟨F, R, hn, hr, ha⟩ := h.rows
  have hne : (Finset.univ : Finset ι).Nonempty := by
    apply Finset.card_pos.mp
    have hb := hr.cross.bound h.low hr.fail
    rw [Finset.card_univ]; omega
  obtain ⟨C, I, hc, hi, hf⟩ := decompose_over h.inv h.low (hr.total.tame.sup h.tame)
    ((F.sup R ⊔ Pack.of x) ⊔ t)
  have ht := hf.right (le_sup_of_le_right le_sup_right : t ≤ X ⊔ (F.sup R ⊔ Pack.of x ⊔ t))
  have hd := hc.fresh.symm ha.total.inv
  have hh := ha.rebase (hd.flip (hf.right (le_sup_of_le_right le_sup_left)))
  have hr' : M.Bundle C X F R := by
    refine ⟨hr.cross.restore (hh.fst.right le_sup_left), fun j hj => ?_, fun j hj hf => ?_⟩
    · have hle := Finset.le_sup (f := R) hj
      exact ⟨⟨(hr.probe j hj).tame, hh.fst.mono hle le_sup_left,
        hd.left (hle.trans le_sup_left)⟩, (hr.probe j hj).fin⟩
    exact hr.fail j hj (hf.right (sup_le_sup bot_le le_rfl))
  have hxd : M.Distant (Pack.of x) C := hd.left le_sup_right
  have hw : M.Witness C X (part x Finset.univ) := by
    rw [part_top]
    refine ⟨h.fin, h.tame, hh.snd.right le_sup_left, ?_, ?_⟩
    · rw [sup_comm]; exact h.dist.add hc.prod.snd hxd
    intro h'
    obtain ⟨i, _⟩ := hne
    exact h.fail i (h'.mono (Pack.of_le.mpr fun j => ⟨(i, j), rfl⟩) le_sup_right)
  have h₁ : M.Apart C (F.sup R) (part x Finset.univ) := by rw [part_top]; exact hh
  obtain ⟨D, H, _, hh', hd', hw', ha', hI⟩ :=
    delete (S := Finset.univ) (p := entry x) h.low (hc.probe h.low.fin h.low.tame) hi
      hr' hw (fun i _ h' => h.fail i (h'.right le_sup_right)) h₁ hne
      (by rw [Finset.card_univ]; exact hn)
  have h₂ : H.Nonempty := Finset.card_pos.mp (by omega)
  apply hp.transmit ht hc.tame (hc.probe h.low.fin h.low.tame) hi hw' h₂ hd' ha'.fst hI
  obtain ⟨f, hf', _, eq⟩ := hp.move ht
  have hy := hxd.act_left hf'
  rw [Pack.act_of, eq] at hy
  rw [sup_comm]
  exact (he.swap (hf.right (sup_le_sup le_rfl (hp.ends.2.trans le_sup_right))) hy).left
    (part_le _ _)

end Home

end

/-! ## Separation at the selected tuple -/

section

open Finset Filter
open scoped BigOperators Classical

variable {α ι : Type} {m k r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}}

variable {Ω : Type} [L.Structure Ω]

open Home
variable {M : Home L Ω} {S : Set Ω} {u : ι × α ≃ Fin k} {x y z : Fin k → Ω} {B : Tests L S (ι × α)}

/-- Replacing all constants from the distinguished tuple by variables. -/
theorem name_tuple (a : Fin m → Ω) (χ : L.Formula (Fin k ⊕ ↥(S ∪ (Pack.of a : Set Ω)))) :
    ∃ ψ : L.Formula (Fin m ⊕ (Fin k ⊕ ↥S)), ∀ y : Fin k → Ω,
      Test ψ a (Sum.elim y Subtype.val) ↔ Test χ y Subtype.val := by
  have he (i : ↥(S ∪ (Pack.of a : Set Ω))) :
      ∃ j : Fin m ⊕ ↥S, Sum.elim a Subtype.val j = i.val := by
    rcases i.property with h|⟨j, hj⟩
    · exact ⟨.inr ⟨i.val, h⟩, rfl⟩
    exact ⟨.inl j, hj⟩
  choose g hg using he
  let f : Fin k ⊕ ↥(S ∪ (Pack.of a : Set Ω)) → Fin m ⊕ (Fin k ⊕ ↥S) :=
    Sum.elim (Sum.inr ∘ Sum.inl) (Sum.map id Sum.inr ∘ g)
  refine ⟨χ.relabel f, fun y => ?_⟩
  rw [Test, Formula.realize_relabel, Test]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with i|i
  · rfl
  refine Eq.trans ?_ (hg i)
  simp only [f, Function.comp_apply, Sum.elim_inr]
  cases g i <;> rfl

theorem Home.Picked.separator [Nonempty Ω] [Countable L.Symbols] [Fintype ι] [Finite α]
    {a : Fin m → Ω} (h : M.Picked r (Pack.of a) (x ∘ u))
    {A : Pack Ω} (ha : M.In A) {Y : Set (Fin k → Ω)} (hy : ∀ y ∈ Y, ∀ i, y i ∈ A)
    (l : ℕ) :
    ∃ (B : Tests L M.dom (ι × α)) (ψ : L.Formula (Fin m ⊕ (Fin k ⊕ ↥M.dom))),
      (∀ z, Route (Arc u B) l x z → Test ψ a (Sum.elim z Subtype.val)) ∧
        ∀ y ∈ Y, ¬ Test ψ a (Sum.elim y Subtype.val) := by
  have hn (z : Fin k → Ω) (hz : ∀ B : Tests L M.dom (ι × α), Route (Arc u B) l x z) :
      ¬Approx L (M.dom ∪ (Pack.of a : Set Ω)) z Y := by
    obtain ⟨t, ht⟩ := Arc.closed l hz
    exact fun he => h.no_path ht ((he.free ha hy).left (Pack.of_le.mpr fun i => ⟨u i, rfl⟩))
  obtain ⟨B, χ, hχ, hχ'⟩ := M.separate (fun B => Route (Arc u B) l)
    (fun B => (Arc.stated _ _).power l)
    (fun _ _ h _ _ hr => hr.lift fun _ _ he => he.mono h) x (Pack.of a) Y hn
  obtain ⟨ψ, hψ⟩ := name_tuple (S := M.dom) a χ
  exact ⟨B, ψ, fun z hz => (hψ z).mpr (hχ z hz), fun y h => mt (hψ y).mp (hχ' y h)⟩

end

end
end VC
