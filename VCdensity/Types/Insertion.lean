module

public import VCdensity.Types.Words

/-! # Inserting a marked block -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## Maximizing the number of marked pairs

Every mark is a single adjacent comparison with all the other marked
pairs omitted from its parameters. A new comparison can be enlarged
to a whole row without losing either of its neighbors.
-/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {T : Set Ω}
    {a b : Pack Ω}
namespace Home.Law
open Run
variable {M : Home L Ω} [Countable α] {P : Law M α} {U V W : Run Ω α} {x y z : α → Ω}
    {A D F : Pack Ω} {m n r : ℕ}

theorem Read.keep (h : P.Read A U) (ha : P.base ≤ A) (b : Pack Ω) :
    ∃ f : Ω ≃[L] Ω, Fix f A ∧ P.Read (A ⊔ f • b) U := by
  obtain ⟨Z, hZ⟩ := P.read (A ⊔ b) U.I
  obtain ⟨f, hf, he⟩ := M.move_small (Seq.same (hZ.mono le_sup_left) h)
  have he' : f • word Z = U := by
    change word (fun i => f ∘ Z i) = word U.val
    congr 1
    exact funext fun i => funext fun j => congrFun he (i, j)
  have h' := hZ.act (hf.le ha)
  rw [he', Pack.act_sup, hf.act] at h'
  exact ⟨f, hf, h'⟩

theorem Read.stretch (ha : P.base ≤ A) (h : P.Read A (one x ++ one y ++ W)) :
    ∃ Z : ℕ → α → Ω, Z 0 = x ∧ Z 1 = y ∧ P.Read A (word Z ++ W) := by
  have hx := read_one.mp h.left.left
  have hy := read_one.mp h.left.right
  rw [pts_one] at hy
  have hw := h.right
  rw [pts_append, pts_one, pts_one, ← sup_assoc] at hw
  let D := A ⊔ Pack.of x ⊔ Pack.of y
  have hd : P.base ≤ D := ha.trans ((le_sup_left : A ≤ A ⊔ Pack.of x).trans le_sup_left)
  obtain ⟨z, hz⟩ := P.read D ℕ
  obtain ⟨f, hf, hpost⟩ := hw.keep hd (arr z)
  let R := fun i => f ∘ z i
  have hR : P.Seq (D : Set Ω) R := Seq.fix hz (hf.le hd) hf
  let Z (n : ℕ) : α → Ω := Nat.casesOn n x (fun i => Nat.casesOn i y R)
  have hZ : P.Read A (word Z) := Seq.cons (Seq.cons hR hy) hx
  have hs : A ⊔ (word Z).pts ≤ D ⊔ f • arr z := by
    rw [pts_word, arr_act]
    refine sup_le (le_sup_of_le_left (le_sup_of_le_left le_sup_left)) (arr_le ?_)
    rintro (_|_|i)
    · exact le_sup_of_le_left (le_sup_of_le_left le_sup_right)
    · exact le_sup_of_le_left le_sup_right
    exact le_sup_of_le_right (le_arr R i)
  exact ⟨Z, rfl, rfl, hZ.cat (hpost.mono hs)⟩

theorem Marked.more (h : P.Marked A U y m) (V W : Run Ω α) (Z : ℕ → α → Ω)
    (hb : Broken L ((A ⊔ V.pts ⊔ W.pts : Pack Ω) : Set Ω) (Pack.of y) (Z 0) (Z 1)) :
    P.Marked A (U ++ V ++ word Z ++ W) y (m+1) := by
  obtain ⟨F, T, he, ht⟩ := h
  refine ⟨_, _, (((he.append V).new_row Z).append W), ?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero]
    apply hb.mono _ le_rfl
    exact SetLike.coe_subset_coe.mpr
      (by rw [sup_assoc]; exact sup_le_sup le_rfl (sup_le_sup le_sup_right le_rfl))
  | succ i =>
    rw [Fin.cons_succ]
    exact (ht i).mono (SetLike.coe_subset_coe.mpr
      (sup_le_sup le_rfl (le_sup_of_le_left le_sup_left))) le_rfl

def Config (P : Law M α) (A : Pack Ω) (m : ℕ) : Prop :=
  ∃ (l : ℚ → α → Ω) (U : Run Ω α) (r : ℚ → α → Ω) (y : α → Ω),
    P.Read A (word l ++ U ++ word r) ∧
    P.Gen ((A ⊔ arr l ⊔ arr r : Pack Ω) : Set Ω) y ∧ P.Marked A U y m

theorem Config.bound [Nonempty Ω] (h : P.Config A m) (ha : P.base ≤ A)
    (hr : Low L r (Pack.of P.pt)) : m ≤ r := by
  obtain ⟨l, U, r, y, h, hy, hm⟩ := h
  exact hm.bound ha h.left.tail (hy.low hr)

theorem Config.zero (P : Law M α) (A : Pack Ω) : P.Config A 0 := by
  obtain ⟨l, hl⟩ := P.read A ℚ
  obtain ⟨r, hr⟩ := P.read (A ⊔ arr l) ℚ
  obtain ⟨y, hy⟩ := P.draw (A ⊔ arr l ⊔ arr r)
  refine ⟨l, empty, r, y, ?_, hy.mono Set.subset_union_right, Marked.zero _ _ _ _⟩
  exact (hl.cat read_empty).cat (by simpa using hr)

theorem maximal [Nonempty Ω] (ha : P.base ≤ A) (hr : Low L r (Pack.of P.pt)) :
    ∃ m, P.Config A m ∧ ¬P.Config A (m+1) := by
  classical
  let F := (Finset.range (r+1)).filter (fun i => P.Config A i)
  have hn : F.Nonempty := ⟨0, Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), Config.zero _ _⟩⟩
  let n := F.max' hn
  refine ⟨n, (Finset.mem_filter.mp (F.max'_mem hn)).2, fun h => ?_⟩
  have he : n+1 ∈ F := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (h.bound ha hr)), h⟩
  exact Nat.not_succ_le_self n (F.le_max' _ he)

/-- Maximality forces every new adjacent comparison to have the same answer. -/
theorem Marked.quiet {l r : ℚ → α → Ω} {a b : α → Ω}
    (h : P.Marked A U y m) (ha : P.base ≤ A) (hm : ¬P.Config A (m+1))
    (hy : P.Gen ((A ⊔ arr l ⊔ arr r : Pack Ω) : Set Ω) y)
    (hw : P.Read A (word l ++ U ++ V ++ (one a ++ one b ++ (W ++ word r)))) :
    SameAt L ((A ⊔ V.pts ⊔ W.pts ⊔ Pack.of y : Pack Ω) : Set Ω) a b := by
  by_contra hn
  have hx := hw.right
  obtain ⟨Z, h₀, h₁, hZ⟩ := hx.stretch (ha.trans le_sup_left)
  apply hm
  refine ⟨l, _, r, y, ?_, hy, h.more V W Z ?_⟩
  · have hg := hw.left.cat hZ
    simp only [read_append, pts_append, ← sup_assoc] at hg ⊢
    tauto
  · rw [h₀, h₁]
    exact hn

end Home.Law

end

/-! ## Two insertions into an ordered word

Only one insertion at a time has to preserve the sequence. The same
automorphism realizes both prescribed positions, thereby keeping their
joint type over A.
-/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {d u : Pack Ω}
namespace Home.Law
open Run
variable {M : Home L Ω} [Countable α] {P : Law M α} {U V W X : Run Ω α} {y z : α → Ω} {A : Pack Ω}
    {r : ℕ}

omit [Countable α] in
theorem move_piece {I : Type} [LinearOrder I] [Countable I] {u v : I → α → Ω}
    (he : ∀ i j, f (u i j) = v i j) : f • word u = word v := by
  change word (fun i => f ∘ u i) = word v
  congr 1
  exact funext fun i => funext (he i)

theorem Read.match_three {u : U.I → α → Ω} {v : V.I → α → Ω} {w : W.I → α → Ω}
    (h : P.Read A (U ++ V ++ W)) (h' : P.Read A (word u ++ word v ++ word w)) :
    ∃ f : Ω ≃[L] Ω, Fix f A ∧ f • word u = U ∧ f • word v = V ∧ f • word w = W := by
  obtain ⟨f, hf, he⟩ := M.move_small (Seq.same h' h)
  refine ⟨f, hf, move_piece (v := U.val) ?_, move_piece (v := V.val) ?_, move_piece (v := W.val) ?_⟩
  · exact fun i j => congrFun he (toLex (.inl (toLex (.inl i))), j)
  · exact fun i j => congrFun he (toLex (.inl (toLex (.inr i))), j)
  exact fun i j => congrFun he (toLex (.inr i), j)

theorem restrict_run {I : Type} [LinearOrder I] [Countable I] {u : ℚ → α → Ω}
    (h : P.Read A (word u)) (e : I ↪o ℚ) :
    P.Read A (word (u ∘ e)) ∧ arr (u ∘ e) ≤ arr u :=
  ⟨(read_word.mp h).comp e.strictMono, arr_le fun i => le_arr u (e i)⟩

theorem Read.shrink {l r : ℚ → α → Ω} (h : P.Read A (word l ++ U ++ word r))
    (hy : P.Gen ((A ⊔ arr l ⊔ arr r : Pack Ω) : Set Ω) y)
    {I J : Type} [LinearOrder I] [LinearOrder J] [Countable I] [Countable J]
    (e : I ↪o ℚ) (d : J ↪o ℚ) :
    P.Read A (word (l ∘ e) ++ U ++ word (r ∘ d)) ∧
      P.Gen ((A ⊔ arr (l ∘ e) ⊔ arr (r ∘ d) : Pack Ω) : Set Ω) y := by
  obtain ⟨hl, hel⟩ := restrict_run h.left.left e
  obtain ⟨hr, her⟩ := restrict_run h.right d
  have hx : P.Read A (word (l ∘ e) ++ U) :=
    hl.cat (h.left.right.mono (sup_le_sup le_rfl hel))
  exact ⟨hx.cat (hr.mono (by
    rw [pts_append, pts_append, pts_word, pts_word]
    exact sup_le_sup le_rfl (sup_le_sup hel le_rfl))),
    hy.mono (SetLike.coe_subset_coe.mpr (sup_le_sup (sup_le_sup le_rfl hel) her))⟩

theorem Read.insertions {l r : ℚ → α → Ω} (h : P.Read A (word l ++ U ++ word r))
    (ha : P.base ≤ A) (hy : P.Gen ((A ⊔ arr l ⊔ arr r : Pack Ω) : Set Ω) y)
    (h' : P.Read A (V ++ W ++ X)) :
    ∃ f : Ω ≃[L] Ω, Fix f A ∧
      P.Read A (V ++ f • U ++ W ++ X) ∧ P.Read A (V ++ W ++ one (f ∘ y) ++ X) := by
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense V.I ℚ
  obtain ⟨d⟩ := Order.embedding_from_countable_to_dense W.I ℚ
  obtain ⟨h₀, h₁⟩ := h.shrink hy e d
  let v := word (l ∘ e)
  let w := word (r ∘ d)
  obtain ⟨z, hz⟩ := P.read (A ⊔ (v ++ U ++ w).pts ⊔ Pack.of y) X.I
  have h₂ : P.Read A (v ++ w) := h₀.left.left.cat
    (h₀.right.mono (by rw [pts_append]; exact sup_le_sup le_rfl le_sup_left))
  have he : (v ++ w).pts ≤ (v ++ U ++ w).pts := by
    simp only [pts_append]; exact sup_le_sup le_sup_left le_rfl
  obtain ⟨f, hf, hv, hw, hx⟩ := h'.match_three (w := z)
    (h₂.cat (hz.mono (le_sup_of_le_left (sup_le_sup le_rfl he))))
  have h₃ : P.Read A (v ++ U ++ w ++ word z) := h₀.cat (hz.mono le_sup_left)
  have h₄ : P.Read A (v ++ w ++ one y ++ word z) := by
    apply Read.cat
    · apply h₂.cat
      rw [read_one, pts_append, ← sup_assoc]
      exact h₁
    apply hz.mono
    rw [pts_append (v ++ w), pts_one, ← sup_assoc]
    exact sup_le_sup (sup_le_sup le_rfl he) le_rfl
  refine ⟨f, hf, ?_, ?_⟩
  · simpa only [act_append, hv, hw, hx, v, w] using h₃.fix (hf.le ha) hf
  simpa only [act_append, act_one, hv, hw, hx, v, w] using h₄.fix (hf.le ha) hf

end Home.Law

end

/-! ## Controlling insertions by shattering

We count how many arbitrary Boolean choices can be made inside a
given support by moving a single list of blocks. Two blocks with
opposite answers, each generic over that support, raise this count.
-/

section
variable {L : Language.{0, 0}} {Ω α β : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {S : Set Ω}
    {d u : Pack Ω}
namespace Home.Law
open Run
variable {M : Home L Ω} [Countable α] {P : Law M α} {X Y : Run Ω α} {A B C F : Pack Ω} {m n : ℕ}

variable {K : Type} [LinearOrder K] [Countable K] {H : (K → α → Ω) → Prop}

def cap (P : Law M α) (A : Pack Ω) (H : (K → α → Ω) → Prop) (B : Pack Ω) (n : ℕ) :=
  ∃ X : Fin n → K → α → Ω,
    (∀ i, arr (X i) ≤ B) ∧ (∀ i, P.Read A (word (X i))) ∧
    ∀ v : Fin n → Prop, ∃ f : Ω ≃[L] Ω, Fix f A ∧
      ∀ i, f • arr (X i) ≤ B ∧ (H (fun j => f ∘ X i j) ↔ v i)

def Limited (P : Law M α) (A : Pack Ω) (H : (K → α → Ω) → Prop) :=
  ∃ N : ℕ, ∀ B n, P.cap A H B n → n ≤ N

theorem cap.zero : P.cap A H B 0 :=
  ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0,
    fun _ => ⟨_, Fix.refl L _, fun i => i.elim0⟩⟩

theorem cap.mono (h : P.cap A H B n) (hb : B ≤ C) : P.cap A H C n := by
  obtain ⟨X, hX, hr, he⟩ := h
  refine ⟨X, fun i => (hX i).trans hb, hr, fun v => ?_⟩
  obtain ⟨f, hf, h⟩ := he v
  exact ⟨f, hf, fun i => ⟨(h i).1.trans hb, (h i).2⟩⟩

theorem cap.more {R S : K → α → Ω} (h : P.cap A H B n) (ha : P.base ≤ A)
    (hR : P.Read (A ⊔ B) (word R)) (hS : P.Read (A ⊔ B) (word S))
    (hC : B ≤ C) (hr : arr R ≤ C) (hs : arr S ≤ C)
    (hRS : ¬(H R ↔ H S)) : P.cap A H C (n+1) := by
  classical
  obtain ⟨X, hX, hx, he⟩ := h
  refine ⟨Fin.cons R X, ?_, ?_, ?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact hr
    | succ i => rw [Fin.cons_succ]; exact (hX i).trans hC
  · intro i
    cases i using Fin.cases with
    | zero => exact hR.mono le_sup_left
    | succ i => rw [Fin.cons_succ]; exact hx i
  intro v
  obtain ⟨f, hf, hv⟩ := he (fun i => v i.succ)
  have hY : ∃ Y : K → α → Ω, arr Y ≤ C ∧ P.Seq (A ⊔ B : Pack Ω) Y ∧ (H Y ↔ v 0) := by
    by_cases h : H R ↔ v 0
    · exact ⟨R, hr, hR, h⟩
    exact ⟨S, hs, hS, by tauto⟩
  obtain ⟨Y, hy, hy', hy''⟩ := hY
  let d := Pack.join fun i => f • arr (X i)
  have hd : d ≤ B := Pack.join_le.mpr fun i => (hv i).1
  have hg : P.Seq (A ⊔ d : Pack Ω) (fun i => f ∘ R i) := by
    apply Seq.mono (hR.act (hf.le ha))
    rw [Pack.act_sup, hf.act]
    exact SetLike.coe_subset_coe.mpr (sup_le_sup le_rfl (Pack.join_le.mpr
      (fun i => Pack.act_le (hX i) f)))
  have hy₀ : P.Seq (A ⊔ d : Pack Ω) Y :=
    hy'.mono (SetLike.coe_subset_coe.mpr (sup_le_sup le_rfl hd))
  obtain ⟨g, hg', eg⟩ := M.move_small (hg.same hy₀)
  refine ⟨g.comp f, hf.trans (hg'.le le_sup_left), ?_⟩
  intro i
  cases i using Fin.cases with
  | zero =>
    have e : (fun i => (g.comp f) ∘ R i) = Y := funext fun i => funext fun j => congrFun eg (i, j)
    rw [Fin.cons_zero, arr_act, e]
    exact ⟨hy, hy''⟩
  | succ i =>
    have e : Fix g (f • arr (X i) : Pack Ω) :=
      hg'.le (le_sup_of_le_right (Pack.le_join (fun i => f • arr (X i)) i))
    have ee : (fun j => (g.comp f) ∘ X i j) = (fun j => f ∘ X i j) := by
      funext j l
      exact e _ ⟨X i j l, ⟨(j, l), rfl⟩, rfl⟩
    rw [Fin.cons_succ, Pack.act_trans, e.act, ee]
    exact ⟨(hv i).1.trans hC, (hv i).2⟩

theorem limited [Nonempty Ω] (P : Law M α) (A : Pack Ω) (ht : Tame L (Pack.of P.pt))
    (φ : L.Formula ((K × α) ⊕ β)) (q : β → Ω) :
    P.Limited A (fun X : K → α → Ω => Test φ (Function.uncurry X) q) := by
  classical
  obtain ⟨X, hX⟩ := P.read A K
  obtain ⟨n, hn⟩ := (Seq.tame hX ht).dual φ
  refine ⟨n, fun B m h => ?_⟩
  by_contra! he
  obtain ⟨Y, _, hY, hv⟩ := h
  choose F hF hF' using fun i => M.move_small (Seq.same hX (hY i))
  let j := Fin.castLE he.le
  apply hn (fun i => F (j i))
  intro v
  let u := Function.extend j v (fun _ => False)
  obtain ⟨f, _, hf⟩ := hv u
  refine ⟨f.symm ∘ q, fun i => ?_⟩
  have e : u (j i) = v i := (Fin.castLE_injective _).extend_apply _ _ _
  rw [hF']
  change Test φ (Function.uncurry (Y (j i))) (f.symm ∘ q) ↔ v i
  rw [← test_pull f]
  exact ((hf (j i)).2).trans (iff_of_eq e)

theorem limited_one [Nonempty Ω] (P : Law M α) (A : Pack Ω) (ht : Tame L (Pack.of P.pt))
    (φ : L.Formula (α ⊕ β)) (q : β → Ω) :
    P.Limited A (fun X : Unit → α → Ω => Test φ (X ()) q) := by
  let ψ := φ.relabel (Sum.map (fun i => ((), i)) id)
  have he : (fun X : Unit → α → Ω => Test ψ (Function.uncurry X) q) =
      (fun X : Unit → α → Ω => Test φ (X ()) q) := by
    funext X
    unfold Test ψ
    rw [Formula.realize_relabel, Sum.elim_comp_map]
    rfl
  exact he ▸ P.limited A ht ψ q

end Home.Law

end

/-! ## Prescribing two marginal tests simultaneously

Keep two infinite reserves of blocks on which the desired tests hold.
If both prescriptions cannot hold, one insertion fails. The preceding
block in the same reserve has the correct answer. Hence the sum of the
two shattering counts can be increased indefinitely.
-/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {S : Set Ω}
namespace Home.Law
open Run
variable {M : Home L Ω} [Countable α] {P : Law M α} {U V X Y : Run Ω α} {y : α → Ω} {A : Pack Ω}
    {m n k r : ℕ}

variable {K : Type} [LinearOrder K] [Countable K] {H : (K → α → Ω) → Prop}
    {J : (Unit → α → Ω) → Prop}

theorem Read.peel {X : ℕ → K → α → Ω}
    (h : P.Read A (U ++ stream X ++ V)) :
    P.Read A (U ++ word (X 0) ++ stream (X ∘ Nat.succ) ++ V) := by
  have h₀ := h.left.left.cat h.left.right.stream_next
  apply h₀.unassoc.cat
  apply h.right.mono
  simp only [pts_append, pts_word, sup_assoc]
  exact sup_le_sup le_rfl (sup_le_sup le_rfl
    (sup_le (block_le X 0) (stream_comp_le X Nat.succ)))

def Stage (P : Law M α) (A : Pack Ω) (H : (K → α → Ω) → Prop)
    (J : (Unit → α → Ω) → Prop) (n : ℕ) :=
  ∃ (U V : Run Ω α) (X : ℕ → K → α → Ω) (Y : ℕ → Unit → α → Ω) (i j : ℕ),
    i+j = n ∧ P.cap A H U.pts i ∧ P.cap A J V.pts j ∧
    P.Read A (U ++ stream X ++ V ++ stream Y) ∧ (∀ k, H (X k)) ∧ (∀ k, J (Y k))

theorem Stage.step {l r : ℚ → α → Ω} {Z : K → α → Ω}
    (ha : P.base ≤ A) (h : P.Read A (word l ++ word Z ++ word r))
    (hy : P.Gen ((A ⊔ arr l ⊔ arr r : Pack Ω) : Set Ω) y)
    (hn : ¬∃ f : Ω ≃[L] Ω, Fix f A ∧ H (fun i => f ∘ Z i) ∧ J (fun _ => f ∘ y))
    (st : P.Stage A H J n) : P.Stage A H J (n+1) := by
  obtain ⟨U, V, X, Y, i, j, rfl, hU, hV, hX, hx, hy'⟩ := st
  let U' := U ++ word (X 0)
  let V' := V ++ word (Y 0)
  let X' := X ∘ Nat.succ
  let Y' := Y ∘ Nat.succ
  have hp := hX.assoc.peel
  have ht := hp.unassoc.left
  have hq := ht.cat (hp.unassoc.right.stream_next)
  have hs : P.Read A (U' ++ (stream X' ++ V') ++ stream Y') := by
    simp only [read_append, pts_append, U', V', X', Y', ← sup_assoc] at hq ⊢
    tauto
  obtain ⟨f, hf, h₁, h₂⟩ := h.insertions ha hy hs
  by_cases hh : H (fun k => f ∘ Z k)
  · have hj : ¬ J (fun _ => f ∘ y) := fun e => hn ⟨f, hf, hh, e⟩
    have h₂' : P.Read A (U' ++ stream X' ++ (V' ++ one (f ∘ y)) ++ stream Y') := by
      simp only [read_append, pts_append, ← sup_assoc] at h₂ ⊢
      tauto
    have hv := h₂'.left.tail
    refine ⟨U', V' ++ one (f ∘ y), X', Y', i, j+1, by omega,
      hU.mono (by rw [show U' = U ++ word (X 0) from rfl, pts_append]; exact le_sup_left),
      ?_, h₂', fun i => hx _, fun i => hy' _⟩
    apply hV.more (R := Y 0) (S := fun _ => f ∘ y) ha hv.left.right
    · exact hv.right.mono (sup_le_sup le_rfl (by simp only [V', pts_append]; exact le_sup_left))
    · simp only [V', pts_append]; exact le_sup_of_le_left le_sup_left
    · simp only [V', pts_append, pts_word]; exact le_sup_of_le_left le_sup_right
    · rw [pts_append]; exact le_sup_right
    exact fun e => hj (e.mp (hy' _))
  · have h₁' : P.Read A ((U' ++ f • word Z) ++ stream X' ++ V' ++ stream Y') := by
      simp only [read_append, pts_append, ← sup_assoc] at h₁ ⊢
      tauto
    have hu := h₁'.left.left.left
    refine ⟨U' ++ f • word Z, V', X', Y', i+1, j, by omega, ?_,
      hV.mono (by simp only [V', pts_append]; exact le_sup_left),
      h₁', fun i => hx _, fun i => hy' _⟩
    apply hU.more (R := X 0) (S := fun k => f ∘ Z k) ha hu.left.right
    · exact hu.right.mono (sup_le_sup le_rfl (by simp only [U', pts_append]; exact le_sup_left))
    · simp only [U', pts_append]; exact le_sup_of_le_left le_sup_left
    · simp only [U', pts_append, pts_word]; exact le_sup_of_le_left le_sup_right
    · rw [pts_append]; exact le_sup_right
    exact fun e => hh (e.mp (hx _))

theorem splice {l r : ℚ → α → Ω} {Z : K → α → Ω}
    (ha : P.base ≤ A) (h : P.Read A (word l ++ word Z ++ word r))
    (hy : P.Gen ((A ⊔ arr l ⊔ arr r : Pack Ω) : Set Ω) y)
    (hl : P.Limited A H) (hr : P.Limited A J)
    {X : ℕ → K → α → Ω} {Y : ℕ → Unit → α → Ω}
    (hw : P.Read A (stream X ++ stream Y)) (hx : ∀ k, H (X k)) (hy' : ∀ k, J (Y k)) :
    ∃ f : Ω ≃[L] Ω, Fix f A ∧ H (fun i => f ∘ Z i) ∧ J (fun _ => f ∘ y) := by
  by_contra hn
  have all (n : ℕ) : P.Stage A H J n := by
    induction n with
    | zero =>
      refine ⟨empty, empty, X, Y, 0, 0, rfl, cap.zero, cap.zero, ?_, hx, hy'⟩
      simpa using hw
    | succ n ih => exact ih.step ha h hy hn
  obtain ⟨m, hm⟩ := hl
  obtain ⟨k, hk⟩ := hr
  obtain ⟨U, V, X, Y, i, j, eq, hi, hj, _⟩ := all (m+k+1)
  have := hm _ _ hi
  have := hk _ _ hj
  omega

end Home.Law

end

/-! ## Transport of a buffered configuration

A positive formula about a limit block holds on infinitely many
blocks of the stream. On the right, use any new sequence over M and
the extra parameters. Splicing and compactness now prescribe both
marginals while preserving the entire joint type over A.
-/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {S : Set Ω}
    {d t : Pack Ω}
namespace Home.Law
open Run
variable {M : Home L Ω} [Countable α] {P : Law M α} {U X Y : Run Ω α} {y z : α → Ω}
    {A B D F : Pack Ω} {k r : ℕ}

variable [Nonempty Ω]
variable {K : Type} [LinearOrder K] [Countable K] {l r : ℚ → α → Ω} {Z : K → α → Ω}

theorem Read.marginal_pair (h : P.Read A (word l ++ word Z ++ word r))
    (hy : P.Gen ((A ⊔ arr l ⊔ arr r : Pack Ω) : Set Ω) y)
    (ha : P.base ≤ A) (hi : M.In A) (ht : Tame L (Pack.of P.pt))
    (hw : M.Free (Pack.of P.pt) B)
    {X : ℕ → K → α → Ω} (hX : P.Read A (stream X)) (hI : M.In (stream X).pts)
    {p : K × α → Ω} (hl : LimOver L (M.dom ∪ (B : Set Ω)) tailU
      (fun i => Function.uncurry (X i)) p) :
    ∃ f : Ω ≃[L] Ω, Fix f A ∧ f ∘ y = P.pt ∧
      LimOver L (M.dom ∪ (B : Set Ω)) tailU (fun i => Function.uncurry (X i))
        (f ∘ Function.uncurry Z) := by
  let S := M.dom ∪ (B : Set Ω)
  let s : ↥S → Ω := Subtype.val
  have hh : ∃ f : Ω ≃[L] Ω, Fix f A ∧ SameAt L S p (f ∘ Function.uncurry Z) ∧
      SameAt L S P.pt (f ∘ y) := by
    apply marginals (M.size_over B) (hi.over B)
    intro φ ψ hφ hψ
    obtain ⟨e, he, he'⟩ := tail_pick ((hl φ).mp hφ)
    obtain ⟨Y, hY⟩ := P.sequence B ℕ
    have hy' : P.Read (A ⊔ (stream (X ∘ e)).pts) (word Y) :=
      hY.mono ((hi.sup (hI.mono (stream_comp_le X e))).over _)
    exact splice ha h hy (P.limited A ht φ s) (P.limited_one A ht ψ s)
      ((hX.stream_comp he).cat hy'.singles) he'
      (fun i => (Same.swap ((P.principal hw).same (hY.gen i)) ψ).mp hψ)
  obtain ⟨f, hf, hp, hq⟩ := hh
  obtain ⟨g, hg, hgb, eg⟩ := M.move hq.symm
  exact ⟨g.comp f, hf.trans (hg.mono hi), eg, hl.congr
    (hp.trans (SameAt.move (hg.union hgb) _))⟩

/-- Hypothesis for a proof by contradiction in the replacement lemma. -/
def Closed (M : Home L Ω) (B F t : Pack Ω) : Prop :=
  ∀ d : Pack Ω, d.Fin → Tame L d → M.Free d B → M.Distant d F → M.Free d t

theorem Read.transport [Countable L.Symbols]
    (h : P.Read A (word l ++ U ++ word r))
    (hy : P.Gen ((A ⊔ arr l ⊔ arr r : Pack Ω) : Set Ω) y)
    (ha : P.base ≤ A) (hi : M.In A) (ht : Tame L (Pack.of P.pt))
    (hw : M.Free (Pack.of P.pt) B) (hd : M.Distant (Pack.of P.pt) t)
    (ht' : Tame L F) (hc : Closed M B F t) :
    ∃ f : Ω ≃[L] Ω, Fix f A ∧ f ∘ y = P.pt ∧ P.Read (A ⊔ t) (f • U) := by
  obtain ⟨X, p, hX, hI, hp, hd'⟩ := cut_block ha hi ht hd ht' U.I
  let D := fun i => Function.uncurry (X i)
  have hle : ∀ᶠ i in tailU, Pack.of (D i) ≤ (stream X).pts :=
    Eventually.of_forall (block_le X)
  obtain ⟨q, hq⟩ := M.lim tailU D B
  obtain ⟨f, hf, ef, hl⟩ := Read.marginal_pair (Z := U.val) h hy ha hi ht hw
    (hX.mono le_sup_left) hI hq
  let z := f ∘ Function.uncurry U.val
  have hz : M.Free (Pack.of z) B :=
    (hl.approx (Y := {w | Pack.of w ≤ (stream X).pts}) hle).free hI
      (fun _ hy => Pack.of_le.mp hy)
  have h₀ : LimOver L M.dom tailU D z := hl.mono Set.subset_union_left
  have hz' := (hX.mono le_sup_left).limit_tame ht (h₀.mono hi)
  obtain ⟨g, hg, eg⟩ := M.move_base (hp.same h₀)
  have hdz : M.Distant (Pack.of z) F := by
    rw [← eg, ← Pack.act_of]
    exact hd'.act_left hg
  have hzt : M.Free (Pack.of z) t :=
    Free.finite_left fun d hfin hdz' => hc d hfin (hz'.mono hdz') (hz.left hdz') (hdz.left hdz')
  have hl' := hzt.limit h₀ hI hle
  have he := hX.limit_eq (hl'.mono ((hi.over _).sup (M.over t)))
  obtain ⟨k, hk, ek⟩ := M.move_small he
  have eq : k • word (X 0) = f • U :=
    move_piece (v := (f • U).val) (fun i j => congrFun ek (i, j))
  exact ⟨f, hf, ef, eq ▸ (hX.block 0).fix (hk.le (ha.trans le_sup_left)) hk⟩

end Home.Law

end

/-! ## Placing the marked block at a prescribed gap -/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {d t u : Pack Ω}
namespace Home.Law
open Run
variable {M : Home L Ω} [Countable α] {P : Law M α} {U V W : Run Ω α} {y : α → Ω} {A B F : Pack Ω}
    {m r : ℕ}

theorem Read.bisect {l : ℚ → α → Ω} (h : P.Read A (word l)) :
    ∃ u v : ℚ → α → Ω, P.Read A (word u ++ word v) ∧ arr u ⊔ arr v ≤ arr l := by
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense (ℚ ⊕ₗ ℚ) ℚ
  obtain ⟨hr, he⟩ := restrict_run h e
  let u := fun i : ℚ => l (e (toLex (.inl i)))
  let v := fun i : ℚ => l (e (toLex (.inr i)))
  have eq : l ∘ e = VC.cat u v := by
    funext i
    rcases toLex.surjective i with ⟨j|j, rfl⟩ <;> rfl
  rw [eq] at hr he
  rw [arr_cat] at he
  exact ⟨u, v, hr, he⟩

theorem Read.bisect_left {l : ℚ → α → Ω} (h : P.Read A (word l ++ U)) :
    ∃ u v : ℚ → α → Ω, P.Read A (word u ++ word v ++ U) ∧ arr u ⊔ arr v ≤ arr l := by
  obtain ⟨u, v, hr, he⟩ := h.left.bisect
  exact ⟨u, v, hr.cat (h.right.mono (by rw [pts_append]; exact sup_le_sup le_rfl he)), he⟩

theorem Gen.on_pair (h : P.Gen (A ⊔ U.pts ⊔ V.pts : Pack Ω) y)
    (ha : P.base ≤ A) (hf : Fix f A) :
    P.Gen (A ⊔ (f • U).pts ⊔ (f • V).pts : Pack Ω) (f ∘ y) := by
  have he : P.Gen (f • (A ⊔ U.pts ⊔ V.pts) : Pack Ω) (f ∘ y) := h.act (hf.le ha)
  simpa only [Pack.act_sup, hf.act, pts_act] using he

def Buffered (P : Law M α) (A t : Pack Ω) (U : Run Ω α) (m : ℕ) :=
  ∃ l r : ℚ → α → Ω, P.Read (A ⊔ t) (word l ++ U ++ word r) ∧
    P.Gen ((A ⊔ arr l ⊔ arr r : Pack Ω) : Set Ω) P.pt ∧ P.Marked A U P.pt m

theorem Config.buffered [Nonempty Ω] [Countable L.Symbols] (h : P.Config A m)
    (ha : P.base ≤ A) (hi : M.In A) (ht : Tame L (Pack.of P.pt))
    (hw : M.Free (Pack.of P.pt) B) (hd : M.Distant (Pack.of P.pt) t)
    (ht' : Tame L F) (hc : Closed M B F t) :
    ∃ U, P.Buffered A t U m := by
  obtain ⟨l, U, r, y, h, hy, hm⟩ := h
  obtain ⟨l₁, l₂, h₁, hl⟩ := h.assoc.bisect_left
  obtain ⟨r₂, r₁, h₂, hr⟩ := h₁.unassoc.right.bisect
  have he : P.Read A (word l₁ ++ (word l₂ ++ U ++ word r₂) ++ word r₁) := by
    have h' := h₁.unassoc.left.cat h₂
    simp only [read_append, pts_append, ← sup_assoc] at h' ⊢
    tauto
  have hy' : P.Gen (A ⊔ arr l₁ ⊔ arr r₁ : Pack Ω) y :=
    hy.mono (SetLike.coe_subset_coe.mpr
      (sup_le_sup (sup_le_sup le_rfl (le_sup_left.trans hl)) (le_sup_right.trans hr)))
  obtain ⟨f, hf, ey, hh⟩ := he.transport hy' ha hi ht hw hd ht' hc
  have hy'' : P.Gen (A ⊔ (word l₂).pts ⊔ (word r₂).pts : Pack Ω) y :=
    hy.mono (SetLike.coe_subset_coe.mpr
      (sup_le_sup (sup_le_sup le_rfl (le_sup_right.trans hl)) (le_sup_left.trans hr)))
  rw [act_append, act_append] at hh
  refine ⟨f • U, fun i => f ∘ l₂ i, fun i => f ∘ r₂ i, hh, ?_, ?_⟩
  · exact ey ▸ (Gen.on_pair (U := word l₂) (V := word r₂) hy'' ha hf)
  exact ey ▸ hm.act ha hf

theorem Buffered.place (h : P.Buffered A t U m) (ha : P.base ≤ A)
    {Z : U.I → α → Ω} (hs : P.Read (A ⊔ t) (V ++ word Z ++ W)) :
    ∃ f : Ω ≃[L] Ω, Fix f (A ⊔ t : Pack Ω) ∧
      P.Gen (A ⊔ V.pts ⊔ W.pts : Pack Ω) (f ∘ P.pt) ∧ P.Marked A (word Z) (f ∘ P.pt) m := by
  obtain ⟨l, r, h, hy, hm⟩ := h
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense V.I ℚ
  obtain ⟨d⟩ := Order.embedding_from_countable_to_dense W.I ℚ
  obtain ⟨hl, hel⟩ := restrict_run h.left.left e
  obtain ⟨hr, her⟩ := restrict_run h.right d
  have hx := hl.cat (h.left.right.mono (sup_le_sup le_rfl hel))
  have hx' := hx.cat (hr.mono (by
    rw [pts_append, pts_append, pts_word, pts_word]
    exact sup_le_sup le_rfl (sup_le_sup hel le_rfl)))
  obtain ⟨f, hf, hv, hu, hw⟩ := hs.match_three (V := word Z) (u := l ∘ e) (v := U.val) (w := r ∘ d) hx'
  have hfa := hf.le le_sup_left
  refine ⟨f, hf, ?_, ?_⟩
  · have hg : P.Gen (A ⊔ arr (l ∘ e) ⊔ arr (r ∘ d) : Pack Ω) P.pt :=
      hy.mono (SetLike.coe_subset_coe.mpr (sup_le_sup (sup_le_sup le_rfl hel) her))
    have hh := Gen.on_pair (U := word (l ∘ e)) (V := word (r ∘ d)) hg ha hfa
    rwa [hv, hw] at hh
  change f • U = word Z at hu
  exact hu ▸ hm.act ha hfa

end Home.Law

end

end
end VC
