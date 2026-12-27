module

public import VCdensity.Types.Insertion

/-! # Replacing witnesses by fresh types -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## Adding a point after an infinite sequence

Maximality makes a comparison with this point invisible over any
finite initial segment. Take a directed union of the initial segments.
-/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f : Ω ≃[L] Ω}
namespace Home.Law
open Run
variable {M : Home L Ω} [Countable α] {P : Law M α} {U V W : Run Ω α} {x y z : α → Ω} {A : Pack Ω}
    {m n r : ℕ}

def seg (J : ℕ → α → Ω) (n : ℕ) : Fin n → α → Ω := J ∘ Fin.val

variable {J : ℕ → α → Ω}

theorem seg_le (J : ℕ → α → Ω) (n : ℕ) : arr (seg J n) ≤ arr J :=
  arr_le fun i => le_arr J i.val

theorem Read.seg (h : P.Read A (word J)) (n : ℕ) :
    P.Read A (word (Law.seg J n) ++ one (J n)) := by
  have he : StrictMono (fun _ : Unit => n) := by
    intro i j h
    exact ((lt_irrefl j) (Subsingleton.elim i j ▸ h)).elim
  have h' := (read_word.mp h).comp
    (strict_cat (show StrictMono (Fin.val : Fin n → ℕ) from fun _ _ h => h) he (fun i _ => i.isLt))
  have eq : J ∘ (fun i : Fin n ⊕ₗ Unit => Sum.elim Fin.val (fun _ => n) (ofLex i)) =
      VC.cat (Law.seg J n) (fun _ => J n) := by
    funext i
    rcases toLex.surjective i with ⟨j|j, rfl⟩ <;> rfl
  rw [eq] at h'
  exact h'

theorem Read.trim (h : P.Read A (U ++ word J ++ V)) (n : ℕ) :
    P.Read A (U ++ word (Law.seg J n) ++ one (J n) ++ V) := by
  apply (h.left.left.cat (h.left.right.seg n)).unassoc.cat
  apply h.right.mono
  simp only [pts_append, pts_one, pts_word, sup_assoc]
  exact sup_le_sup le_rfl (sup_le_sup le_rfl (sup_le (seg_le J n) (le_arr J n)))

theorem Gen.adjoin (h : P.Gen (A ⊔ arr J : Pack Ω) y) (ha : P.base ≤ A)
    (he : ∀ n, SameAt L (A ⊔ arr (seg J n) ⊔ Pack.of y : Pack Ω) (J n) x) :
    P.Gen (A ⊔ arr J ⊔ Pack.of x : Pack Ω) y := by
  have hx (n : ℕ) : P.Gen (A ⊔ arr (seg J n) ⊔ Pack.of x : Pack Ω) y := by
    obtain ⟨f, hf, hx⟩ := M.move_small (he n)
    have hh := h.mono (SetLike.coe_subset_coe.mpr (show
        A ⊔ arr (seg J n) ⊔ Pack.of (J n) ≤ A ⊔ arr J by
      rw [sup_assoc]; exact sup_le_sup le_rfl (sup_le (seg_le J n) (le_arr J n))))
    have hy : f ∘ y = y := (hf.le le_sup_right).comp
    have hg : P.Gen (f • (A ⊔ arr (seg J n) ⊔ Pack.of (J n)) : Pack Ω) (f ∘ y) :=
      hh.act (hf.le (le_sup_of_le_left (ha.trans le_sup_left)))
    rwa [Pack.act_sup, (hf.le le_sup_left).act, Pack.act_of, hx, hy] at hg
  apply Gen.directed (l := atTop) (Eventually.of_forall hx)
  rintro z ((hz|hz)|hz)
  · exact Eventually.of_forall fun _ => Or.inl (Or.inl hz)
  · obtain ⟨i, j, rfl⟩ := mem_arr.mp hz
    exact (eventually_gt_atTop i).mono fun n hn => Or.inl (Or.inr
      (mem_arr.mpr ⟨⟨i, hn⟩, j, rfl⟩))
  exact Eventually.of_forall fun _ => Or.inr hz

theorem Marked.adjoin {l r : ℚ → α → Ω} (h : P.Marked A U y m)
    (ha : P.base ≤ A) (hm : ¬P.Config A (m+1))
    (hy : P.Gen (A ⊔ arr l ⊔ arr r : Pack Ω) y)
    (hw : P.Read A (word l ++ U ++ V ++ word J ++ one x ++ W ++ word r))
    (hg : P.Gen (A ⊔ V.pts ⊔ arr J ⊔ W.pts : Pack Ω) y) :
    P.Gen (A ⊔ V.pts ⊔ arr J ⊔ Pack.of x ⊔ W.pts : Pack Ω) y := by
  have hg' : P.Gen (A ⊔ V.pts ⊔ W.pts ⊔ arr J : Pack Ω) y := by
    simpa only [sup_assoc, sup_left_comm, sup_comm] using hg
  suffices hh : P.Gen (A ⊔ V.pts ⊔ W.pts ⊔ arr J ⊔ Pack.of x : Pack Ω) y by
    simpa only [sup_assoc, sup_left_comm, sup_comm] using hh
  apply hg'.adjoin (le_sup_of_le_left (ha.trans le_sup_left))
  intro n
  have ht := hw.assoc.assoc.trim n
  have ht' : P.Read A (word l ++ U ++ (V ++ word (seg J n)) ++
      (one (J n) ++ one x ++ (W ++ word r))) := by
    simp only [read_append, pts_append, ← sup_assoc] at ht ⊢
    tauto
  simpa only [pts_append, pts_word, sup_assoc, sup_left_comm, sup_comm] using
    h.quiet ha hm hy ht'

end Home.Law

end

/-! ## Iterating the quiet comparison

An arbitrary finite number of previously added points can be ignored
when testing the indicated genericity. The last insertion is preceded
by a fresh infinite sequence, to which the comparison lemma applies.
-/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {S : Set Ω}
namespace Home.Law
open Run
variable {M : Home L Ω} [Countable α] {P : Law M α} {U V W X Y : Run Ω α} {x y : α → Ω}
    {A B : Pack Ω} {m n k r : ℕ}

def Silent (P : Law M α) (A : Pack Ω) (m : ℕ) (X Y : Run Ω α) :=
  ∀ (l r : ℚ → α → Ω) (U V W : Run Ω α) (y : α → Ω),
    P.Marked A U y m → P.Gen (A ⊔ arr l ⊔ arr r : Pack Ω) y →
    P.Read A (word l ++ U ++ V ++ Y ++ W ++ word r) →
    P.Gen (A ⊔ V.pts ⊔ X.pts ⊔ W.pts : Pack Ω) y →
    P.Gen (A ⊔ V.pts ⊔ Y.pts ⊔ W.pts : Pack Ω) y

theorem Silent.refl (P : Law M α) (A : Pack Ω) (m : ℕ) (X : Run Ω α) : P.Silent A m X X :=
  fun _ _ _ _ _ _ _ _ _ h => h

theorem Silent.step (h : P.Silent A m X Y) (ha : P.base ≤ A) (hm : ¬P.Config A (m+1))
    (J : ℕ → α → Ω) (x : α → Ω) : P.Silent A m (X ++ word J) (Y ++ word J ++ one x) := by
  intro l r U V W y hu hy hw hg
  have hw' : P.Read A (word l ++ U ++ (V ++ Y) ++ word J ++ one x ++ W ++ word r) := by
    simp only [read_append, pts_append, ← sup_assoc] at hw ⊢
    tauto
  have hs : P.Read A (word l ++ U ++ V ++ Y ++ (word J ++ W) ++ word r) := by
    have hx := hw'.left.left.left
    have hh := hx.cat (hw'.left.right.mono
      (by rw [pts_append _ (one x)]; exact sup_le_sup le_rfl le_sup_left))
    have hz := hh.cat (hw'.right.mono (by
      rw [pts_append _ W, pts_append _ W, pts_append _ (one x)]
      exact sup_le_sup le_rfl (sup_le_sup le_sup_left le_rfl)))
    simp only [read_append, pts_append, ← sup_assoc] at hz ⊢
    tauto
  have hg' := h l r U V (word J ++ W) y hu hy hs
    (by simpa only [pts_append, ← sup_assoc] using hg)
  have hh := hu.adjoin ha hm hy hw'
    (by simpa only [pts_append, pts_word, ← sup_assoc] using hg')
  simpa only [pts_append, pts_word, pts_one, ← sup_assoc] using hh

/-- One dense initial interval suffices for the entire supply of blocks. -/
theorem split_supply (l : ℚ → α → Ω) (U : Run Ω α) :
    ∃ (p q : ℚ → α → Ω) (Z : U.I → α → Ω),
      ∀ (B : Pack Ω) (X : Run Ω α), P.Read B (word l ++ X) →
        P.Read B (word p ++ word Z ++ word q ++ X) := by
  obtain ⟨e⟩ := Order.embedding_from_countable_to_dense ((ℚ ⊕ₗ U.I) ⊕ₗ ℚ) ℚ
  let p := fun i : ℚ => l (e (toLex (.inl (toLex (.inl i)))))
  let Z := fun i : U.I => l (e (toLex (.inl (toLex (.inr i)))))
  let q := fun i : ℚ => l (e (toLex (.inr i)))
  refine ⟨p, q, Z, fun B X h => ?_⟩
  obtain ⟨hr, he⟩ := restrict_run h.left e
  have eq : l ∘ e = VC.cat (VC.cat p Z) q := by
    funext i
    rcases toLex.surjective i with ⟨j|j, rfl⟩
    · rcases toLex.surjective j with ⟨k|k, rfl⟩ <;> rfl
    rfl
  rw [eq] at hr he
  exact Read.cat (U := word p ++ word Z ++ word q) hr
    (h.right.mono (sup_le_sup le_rfl he))

variable {H : (Unit → α → Ω) → Prop}

theorem cap.step (h : P.cap A H Y.pts n) (ha : P.base ≤ A)
    {J : ℕ → α → Ω} (hw : P.Read A (Y ++ word J ++ one x))
    (hJ : ¬H (fun _ => J 0)) (hx : H (fun _ => x)) :
    P.cap A H (Y ++ word J ++ one x).pts (n+1) := by
  apply h.more (R := fun _ => J 0) (S := fun _ => x) ha
  · exact read_one.mpr ((read_word.mp hw.left.right).gen 0)
  · exact hw.right.mono (by rw [pts_append]; exact sup_le_sup le_rfl le_sup_left)
  · simp only [pts_append]; exact le_sup_of_le_left le_sup_left
  · simp only [pts_append]; exact le_sup_of_le_left (le_sup_of_le_right
      (arr_le (fun _ => le_arr J 0)))
  · rw [pts_append]; exact le_sup_right
  exact fun he => hJ (he.mpr hx)

end Home.Law

end

/-! ## Forcing unbounded shattering from failure of replacement -/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {t : Pack Ω}
namespace Home.Law
open Run
variable {M : Home L Ω} [Countable α] {P : Law M α} {U X Y : Run Ω α} {x z : α → Ω} {A : Pack Ω}
    {m n r : ℕ}

theorem Read.extend_pair (h : P.Read (A ⊔ t) X) (h' : P.Read A Y) :
    ∃ (J : ℕ → α → Ω) (r : ℚ → α → Ω),
      P.Read (A ⊔ t) (X ++ word J ++ word r) ∧ P.Read A (Y ++ word J ++ word r) := by
  obtain ⟨J, hJ⟩ := P.read (A ⊔ t ⊔ X.pts ⊔ Y.pts) ℕ
  have hx := h.cat (hJ.mono le_sup_left)
  have hy := h'.cat (hJ.mono (sup_le_sup (le_sup_of_le_left le_sup_left) le_rfl))
  obtain ⟨r, hr⟩ := P.read (A ⊔ t ⊔ (X ++ word J).pts ⊔ (Y ++ word J).pts) ℚ
  exact ⟨J, r, hx.cat (hr.mono le_sup_left),
    hy.cat (hr.mono (sup_le_sup (le_sup_of_le_left le_sup_left) le_rfl))⟩

variable {H : (Unit → α → Ω) → Prop}

def Record (P : Law M α) (A t : Pack Ω) (m : ℕ) (H : (Unit → α → Ω) → Prop) (n : ℕ) :=
  ∃ (l : ℚ → α → Ω) (X Y : Run Ω α),
    P.Read (A ⊔ t) (word l ++ X) ∧ P.Read A (word l ++ Y) ∧
      P.Silent A m X Y ∧ P.cap A H Y.pts n

theorem Record.zero (P : Law M α) (A t : Pack Ω) (m : ℕ) (H : (Unit → α → Ω) → Prop) :
    P.Record A t m H 0 := by
  obtain ⟨l, hl⟩ := P.read (A ⊔ t) ℚ
  exact ⟨l, empty, empty, hl.cat read_empty, (hl.mono le_sup_left).cat read_empty,
    Silent.refl _ _ _ _, cap.zero⟩

theorem Record.step (h : P.Record A t m H n) (ha : P.base ≤ A)
    (hm : ¬P.Config A (m+1)) (hu : P.Buffered A t U m)
    (hx : ∀ f : Ω ≃[L] Ω, Fix f (A ⊔ t : Pack Ω) → H (fun _ => f ∘ P.pt))
    (hz : ∀ x, P.Gen (A ⊔ t : Pack Ω) x → ¬H (fun _ => x)) :
    P.Record A t m H (n+1) := by
  obtain ⟨l, X, Y, hX, hY, hs, hc⟩ := h
  obtain ⟨p, q, Z, hsplit⟩ := split_supply (P := P) l U
  obtain ⟨J, r, hL, hR⟩ := (hsplit _ _ hX).extend_pair (hsplit _ _ hY)
  have hL' : P.Read (A ⊔ t) (word p ++ word Z ++
      (word q ++ X ++ word J ++ word r)) := by
    simp only [read_append, pts_append, ← sup_assoc] at hL ⊢
    tauto
  obtain ⟨f, hf, hg, hmark⟩ := hu.place ha hL'
  have hgen := hs p r (word Z) (word q) (word J) (f ∘ P.pt) hmark (hg.mono (by
    intro z hz
    simp only [pts_append, pts_word, Pack.coe_sup, Set.mem_union] at hz ⊢
    tauto)) hR (hg.mono (by
      intro z hz
      simp only [pts_append, Pack.coe_sup, Set.mem_union] at hz ⊢
      tauto))
  have hR' : P.Read A (word q ++ Y ++ word J ++ one (f ∘ P.pt)) := by
    apply hR.left.assoc.assoc.tail.unassoc.cat
    rw [read_one, pts_append, pts_append, ← sup_assoc, ← sup_assoc]
    exact hgen
  have hf' := hR'.assoc.assoc
  have hr' := hf'.left.cat hf'.right.unassoc
  refine ⟨q, X ++ word J, Y ++ word J ++ one (f ∘ P.pt), hL'.tail.left.assoc,
    hr', hs.step ha hm J _, hc.step ha hr'.tail ?_ (hx f hf)⟩
  exact hz _ ((read_word.mp hL.left.tail).gen 0)

theorem Buffered.contra (hu : P.Buffered A t U m) (ha : P.base ≤ A)
    (hm : ¬P.Config A (m+1)) (hl : P.Limited A H)
    (hx : ∀ f : Ω ≃[L] Ω, Fix f (A ⊔ t : Pack Ω) → H (fun _ => f ∘ P.pt))
    (hz : ∀ x, P.Gen (A ⊔ t : Pack Ω) x → ¬H (fun _ => x)) : False := by
  obtain ⟨N, hN⟩ := hl
  have hall (n : ℕ) : P.Record A t m H n := by
    induction n with
    | zero => exact Record.zero _ _ _ _ _
    | succ n ih => exact ih.step ha hm hu hx hz
  obtain ⟨_, _, _, _, _, _, hc⟩ := hall (N+1)
  exact Nat.not_succ_le_self N (hN _ _ hc)

end Home.Law

end

/-! ## Replacement of a witness by one of fresh type

Freshness is specified by distance from an arbitrary countable tame
tuple. A single such request can include a countable list of requests.
-/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b d t : Pack Ω}
    {M : Home L Ω} {A B C : Pack Ω}

namespace Home

namespace Law
variable [Countable α] {P : Law M α} [Nonempty Ω]

theorem detect (ht : Tame L (Pack.of P.pt)) (hn : ¬M.Free (Pack.of P.pt) t) :
    ∃ (A : Pack Ω) (H : (Unit → α → Ω) → Prop),
      P.base ≤ A ∧ M.In A ∧ P.Limited A H ∧
      (∀ f : Ω ≃[L] Ω, Fix f (A ⊔ t : Pack Ω) → H (fun _ => f ∘ P.pt)) ∧
      (∀ x, P.Gen (A ⊔ t : Pack Ω) x → ¬H (fun _ => x)) := by
  obtain ⟨y, hy⟩ := P.draw t
  by_contra h
  apply hn
  have he : SameAt L (M.dom ∪ (t : Set Ω)) P.pt y := by
    apply SameAt.of_finite
    intro b _ hb
    apply Same.swap
    apply Same.of_pos
    intro φ hφ
    by_contra hφ'
    let A := P.base ⊔ b.sub M.dom
    have hi := P.inside.sup (M.in_sub b)
    have hb' : b ≤ A ⊔ t :=
      (Over.le (M := M) (a := b) (t := t) hb).trans (sup_le_sup le_sup_right le_rfl)
    apply h
    refine ⟨A, _, le_sup_left, hi, P.limited_one A ht φ Subtype.val, ?_, ?_⟩
    · intro f hf
      exact (Same.swap (SameAt.move (hf.le hb') P.pt) φ).mp hφ
    intro x hx hh
    have hg : P.Gen (A ⊔ t : Pack Ω) y := hy.mono ((hi.over t).sup (M.over t))
    exact hφ' ((Same.swap ((hx.same hg).mono hb') φ).mp hh)
  obtain ⟨f, hf, hft, ef⟩ := M.move he.symm
  have hg := hy.over.1.act_left hf hft
  rwa [Pack.act_of, ef] at hg

theorem replace [Countable L.Symbols] (hfin : (Pack.of P.pt).Fin)
    (ht : Tame L (Pack.of P.pt)) (hw : M.Free (Pack.of P.pt) B)
    (hd : M.Distant (Pack.of P.pt) t) (hn : ¬M.Free (Pack.of P.pt) t)
    (hc : Tame L C) : ¬Closed M B C t := by
  intro hh
  obtain ⟨A, H, ha, hi, hl, hx, hz⟩ := detect ht hn
  obtain ⟨_, hr⟩ := ht.low hfin
  obtain ⟨_, h, hm⟩ := maximal ha hr
  obtain ⟨_, hu⟩ := h.buffered ha hi ht hw hd hc hh
  exact hu.contra ha hm hl hx hz

end Law

theorem strong [Nonempty Ω] [Countable L.Symbols] (hfin : a.Fin)
    (ht : Tame L a) (hw : M.Free a B) (hd : M.Distant a t) (hn : ¬M.Free a t)
    (hc : Tame L C) :
    ∃ d : Pack Ω, d.Fin ∧ Tame L d ∧ M.Free d B ∧ M.Distant d C ∧ ¬M.Free d t := by
  have hi : M.Inv (Pack.of (Subtype.val : ↥a → Ω)) := by rw [Pack.of_val]; exact hw.inv
  obtain ⟨P, hP⟩ := hi.law
  have eq : Pack.of P.pt = a := by rw [hP, Pack.of_val]
  have he := Law.replace (P := P) (eq.symm ▸ hfin) (eq.symm ▸ ht)
    (B := B) (t := t) (eq.symm ▸ hw) (eq.symm ▸ hd) (eq.symm ▸ hn) hc
  unfold Law.Closed at he
  push Not at he
  exact he

end Home

end

/-! ## Lists of independent witnesses -/

section
variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {S : Set Ω}
    {a b t : Pack Ω}

variable {F G H : Finset ι} {U V : ι → Pack Ω} {i j : ι}

theorem Pack.fin_sup (h : ∀ i ∈ F, (U i).Fin) : (F.sup U).Fin := by
  classical
  induction F using Finset.induction_on with
  | empty => exact fin_bot
  | insert i F hi ih =>
    rw [Finset.sup_insert]
    exact (h _ (Finset.mem_insert_self _ _)).sup (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem Tame.fin_sup (h : ∀ i ∈ F, Tame L (U i)) : Tame L (F.sup U) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact (Low.bot L Ω).tame
  | insert i F hi ih =>
    rw [Finset.sup_insert]
    exact (h _ (Finset.mem_insert_self _ _)).sup (ih fun j hj => h _ (Finset.mem_insert_of_mem hj))

theorem greatest {P : ℕ → Prop} {n : ℕ} (h : ∃ n, P n) (hh : ∀ m, P m → m ≤ n) :
    ∃ m, P m ∧ ∀ k, P k → k ≤ m := by
  classical
  let S := (Finset.range (n+1)).filter P
  have he (k : ℕ) (hk : P k) : k ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (hh k hk)), hk⟩
  obtain ⟨k, hk⟩ := h
  have hs : S.Nonempty := ⟨k, he _ hk⟩
  exact ⟨_, (Finset.mem_filter.mp (S.max'_mem hs)).2, fun i hi => S.le_max' i (he i hi)⟩

theorem fresh_index (F : Finset ℕ) : ∃ i, i ∉ F :=
  Set.Finite.exists_notMem F.finite_toSet

namespace Home
variable {M : Home L Ω} {s : Pack Ω} {r : ℕ}

theorem Free.undo (h : M.Free (f • a) (f • b)) (hf : Fix f M.dom) : M.Free a b := by
  simpa only [Pack.act_symm] using h.act hf.symm

theorem Cross.restore (h : M.Cross s F U) (ht : M.Free (F.sup U) t) : M.Cross t F U := by
  intro i hi G hg hn
  have hh := ht.left (sup_le (Finset.sup_mono hg) (Finset.le_sup hi))
  exact hh.split ((h i hi G hg hn).right le_sup_right)

theorem Cross.fix (h : M.Cross t F U) (hf : Fix f M.dom) (ht : Fix f t) :
    M.Cross t F (fun i => f • U i) := by simpa only [ht.act] using h.act hf

theorem Cross.together (h : M.Cross t F U) (hg : M.Cross (t ⊔ F.sup U) G U)
    (hd : ∀ i ∈ F, M.Distant (U i) (G.sup U)) [DecidableEq ι] :
    M.Cross t (F ∪ G) U := by
  have hp := h.extend hg.free hd
  intro i hi H hh hn
  rcases Finset.mem_union.mp hi with hi|hi
  · apply (hp i hi (H ∩ F) Finset.inter_subset_right
      (fun e => hn (Finset.mem_inter.mp e).1)).right
    refine sup_le (le_sup_of_le_left le_sup_left) (Finset.sup_le fun j hj => ?_)
    rcases Finset.mem_union.mp (hh hj) with h'|h'
    · exact le_sup_of_le_right (Finset.le_sup (Finset.mem_inter.mpr ⟨hj, h'⟩))
    exact le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup h'))
  apply (hg i hi (H ∩ G) Finset.inter_subset_right
    (fun e => hn (Finset.mem_inter.mp e).1)).right
  refine sup_le (le_sup_of_le_left le_sup_left) (Finset.sup_le fun j hj => ?_)
  rcases Finset.mem_union.mp (hh hj) with h'|h'
  · exact le_sup_of_le_left (le_sup_of_le_right (Finset.le_sup h'))
  exact le_sup_of_le_right (Finset.le_sup (Finset.mem_inter.mpr ⟨hj, h'⟩))

/-- A family over s all of whose members are distant from the target
tuple t but fail to be generic over it. The target may already contain s. -/
structure Family (M : Home L Ω) (s t : Pack Ω) (F : Finset ι) (U : ι → Pack Ω) : Prop where
  cross : M.Cross s F U
  fin : ∀ i ∈ F, (U i).Fin
  tame : ∀ i ∈ F, Tame L (U i)
  dist : ∀ i ∈ F, M.Distant (U i) t
  fail : ∀ i ∈ F, ¬M.Free (U i) t

namespace Family

theorem empty (M : Home L Ω) (s t : Pack Ω) (U : ι → Pack Ω) : M.Family s t ∅ U :=
  ⟨Cross.empty _ _ _, by simp, by simp, by simp, by simp⟩

theorem sub (h : M.Family s t F U) (hg : G ⊆ F) : M.Family s t G U :=
  ⟨h.cross.sub hg, fun _ e => h.fin _ (hg e), fun _ e => h.tame _ (hg e),
    fun _ e => h.dist _ (hg e), fun _ e => h.fail _ (hg e)⟩

theorem congr (h : M.Family s t F U) (he : ∀ i ∈ F, V i = U i) :
    M.Family s t F V :=
  ⟨h.cross.congr he, fun i e => he i e ▸ h.fin i e, fun i e => he i e ▸ h.tame i e,
    fun i e => he i e ▸ h.dist i e, fun i e => he i e ▸ h.fail i e⟩

theorem insert [DecidableEq ι] (h : M.Family s t F U) (hi : i ∉ F)
    (ha : a.Fin) (ht : Tame L a) (hd : M.Distant a t) (hn : ¬M.Free a t)
    (hs : M.Free a (s ⊔ F.sup U)) (hc : M.Distant a (F.sup U)) :
    M.Family s t (insert i F) (Function.update U i a) := by
  have e (j) (hj : j ∈ F) : Function.update U i a j = U j :=
    Function.update_of_ne (show j ≠ i from fun h => hi (h ▸ hj)) _ _
  have h' := h.congr e
  constructor
  · apply h'.cross.insert hi
    · rwa [Function.update_self, Finset.sup_congr rfl e]
    intro j hj
    rw [Function.update_self, e _ hj]
    exact (hc.right (Finset.le_sup hj)).symm (h.cross.single hj).inv
  all_goals
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rwa [Function.update_self]
    rw [e _ hj]
    first | exact h.fin _ hj | exact h.tame _ hj | exact h.dist _ hj | exact h.fail _ hj

theorem bound [Nonempty Ω] (h : M.Family s t F U) (hr : Low L r a)
    (ht : t ≤ s ⊔ a) : F.card ≤ r :=
  h.cross.bound hr (fun i hi hh => h.fail i hi (hh.right ht))

end Family
end Home

end

end
end VC
