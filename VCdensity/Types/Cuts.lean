module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Order.CountableDenseLinearOrder
public import Mathlib.Order.Sum.Order
public import VCdensity.Types.Powers

/-! # Finite character and fresh cuts -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## Uniform decisions over a countable part of the model

If both answers persist, prescribe the answer independently at each
member of a finite Morley sequence. This contradicts local NIP.
-/

section
variable {L : Language.{0, 0}} {Ω α β : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {M : Home L Ω}
    {B : Pack Ω}

namespace Home

variable {n k : ℕ} {p v z : Pack Ω}

variable [Countable α] {x : α → Ω} {y : β → Ω}

theorem Law.decisions (P : Law M α) {θ : (α → Ω) → Prop}
    (h : ∀ B, M.In B → ∀ v : Prop, ∃ f : Ω ≃[L] Ω, Fix f B ∧ M.In (f • Pack.of P.pt) ∧
      (θ (f ∘ P.pt) ↔ v)) {X : Fin n → α → Ω}
    (hx : P.Seq (M.dom ∪ ((⊥ : Pack Ω) : Set Ω)) X) (v : Fin n → Prop) (F : Finset (Fin n)) :
    ∃ f : Ω ≃[L] Ω, Fix f P.base ∧
      ∀ i ∈ F, M.In (Pack.of (f ∘ X i)) ∧ (θ (f ∘ X i) ↔ v i) := by
  induction F using Finset.induction_on_max with
  | empty => exact ⟨_, Fix.refl L _, by simp⟩
  | insert i F hm ih =>
    obtain ⟨f, hf, he⟩ := ih
    let B := arr (fun j : ↥F => X j.val)
    have hb : (B : Set Ω) ⊆ (M.dom ∪ ((⊥ : Pack Ω) : Set Ω)) ∪ prev X i := by
      intro z hz
      obtain ⟨j, l, rfl⟩ := mem_arr.mp hz
      exact .inr (mem_prev.mpr ⟨j.val, hm _ j.property, l, rfl⟩)
    have hi : M.In (f • B) := by
      rintro _ ⟨z, hz, rfl⟩
      obtain ⟨j, l, rfl⟩ := mem_arr.mp hz
      exact (he j j.property).1 ⟨l, rfl⟩
    obtain ⟨g, hg, eg, eq⟩ := hx i _ hb f hf hi
    obtain ⟨k, hk, hk', ek⟩ := h _ (P.inside.sup hi) (v i)
    refine ⟨k.comp g, hg.trans (hk.le le_sup_left), fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl|hj
    · have e : (k.comp g) ∘ X j = k ∘ P.pt := by rw [← eq]; rfl
      rw [e]
      exact ⟨by rw [← Pack.act_of]; exact hk', ek⟩
    have e : (k.comp g) ∘ X j = f ∘ X j := by
      funext l
      have hh : X j l ∈ B := ⟨(⟨j, hj⟩, l), rfl⟩
      change k (g (X j l)) = f (X j l)
      rw [eg hh]
      exact hk _ (.inr ⟨_, hh, rfl⟩)
    rw [e]; exact he j hj

theorem Inv.force [Nonempty Ω] {φ : L.Formula (α ⊕ β)}
    (hx : M.Inv (Pack.of x)) (ht : Tame L (Pack.of x))
    (h : ∀ B, M.In B → ∃ f : Ω ≃[L] Ω, Fix f B ∧ M.In (f • Pack.of x) ∧
      (Test φ (f ∘ x) y ↔ Test φ x y)) :
    ∃ B, M.In B ∧ ∀ f : Ω ≃[L] Ω, Fix f B → M.In (f • Pack.of x) →
      (Test φ (f ∘ x) y ↔ Test φ x y) := by
  classical
  obtain ⟨P, rfl⟩ := hx.law
  by_contra hn
  push Not at hn
  have hh (B) (hB : M.In B) (v : Prop) :
      ∃ f : Ω ≃[L] Ω, Fix f B ∧ M.In (f • Pack.of P.pt) ∧ (Test φ (f ∘ P.pt) y ↔ v) := by
    by_cases he : Test φ P.pt y ↔ v
    · obtain ⟨f, hf, hi, hg⟩ := h B hB
      exact ⟨f, hf, hi, hg.trans he⟩
    obtain ⟨f, hf, hi, hg⟩ := hn B hB
    exact ⟨f, hf, hi, by tauto⟩
  obtain ⟨n, hn⟩ := ht.dual φ
  obtain ⟨X, hX⟩ := P.sequence ⊥ (Fin n)
  choose g hg he using fun i => (hX.gen i).image
  apply hn g
  intro v
  obtain ⟨f, _, hf⟩ := P.decisions (θ := fun p => Test φ p y) hh hX v Finset.univ
  exact ⟨f.symm ∘ y, fun i => by rw [he i, ← test_pull]; exact (hf i (Finset.mem_univ _)).2⟩

end Home

end

/-! ## Finite character of distance for arbitrary targets

Only this step uses countability of the language in the product rules.
For every test we force its correct decision over one countable base.
The union of these bases is still countable.
-/

section
variable {L : Language.{0, 0}} {Ω α β ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω}
    {a b c t u : Pack Ω} {M : Home L Ω} {A B : Pack Ω}

namespace Home

theorem Co.inside (h : M.Co t a) (hB : M.In B) : M.Co (B ⊔ t) a := by
  intro A hA
  obtain ⟨f, hf, ht, hi⟩ := h _ (hA.sup hB)
  exact ⟨f, hf.le le_sup_left, (hf.le le_sup_right).sup ht, hi⟩

theorem Co.over (h : M.Co t a) (hb : M.Over t b) : M.Co b a :=
  (h.inside (M.in_sub b)).left hb.le

theorem Co.one_test (h : ∀ b u : Pack Ω, b.Fin → u.Fin → b ≤ a → u ≤ t → M.Co u b)
    {p : α → Ω} {q : β → Ω} (hp : ∀ i, p i ∈ a)
    (hq : ∀ i, q i ∈ M.dom ∪ (t : Set Ω)) (φ : L.Formula (α ⊕ β)) (hA : M.In A) :
    ∃ f : Ω ≃[L] Ω, Fix f A ∧ M.In (f • a) ∧
      (Test φ (f ∘ p) q ↔ Test φ p q) := by
  obtain ⟨m, k, l, r, ψ, hψ⟩ := test_finite φ
  let b := Pack.of (p ∘ l)
  let c := Pack.of (q ∘ r)
  have hb : b ≤ a := Pack.of_le.mpr fun i => hp (l i)
  have hc : M.Over t c := Set.range_subset_iff.mpr fun i => hq (r i)
  have ht := h b (c.sub t) (Pack.fin_of _) (Pack.fin_sub (Pack.fin_of _) _) hb
    Set.inter_subset_right
  have hct : M.Over (c.sub t) c := fun z hz => (hc hz).imp id fun he => ⟨hz, he⟩
  obtain ⟨g, hg, hc', hi⟩ := ht.over hct _ hA
  obtain ⟨f, hf, ha⟩ := realize (hA.sup hi) (g • a)
  refine ⟨f.comp g, hg.trans (hf.le le_sup_left), by rw [Pack.act_trans]; exact ha, ?_⟩
  have e₁ : (f.comp g) ∘ p ∘ l = g ∘ p ∘ l := by
    funext i
    exact hf _ (.inr ⟨p (l i), ⟨i, rfl⟩, rfl⟩)
  have e₂ : g ∘ (q ∘ r) = q ∘ r := funext fun i => hc' _ ⟨i, rfl⟩
  rw [hψ, hψ, Function.comp_assoc, e₁]
  simpa only [e₂] using holds_act (φ := ψ) (x := p ∘ l) (b := q ∘ r) g

variable [Nonempty Ω] [Countable L.Symbols]

theorem Co.finite (ha : M.Inv a) (hta : Tame L a)
    (h : ∀ b u : Pack Ω, b.Fin → u.Fin → b ≤ a → u ≤ t → M.Co u b) : M.Co t a := by
  classical
  intro A hA
  let s := A ⊔ t
  let p := (Subtype.val : ↥a → Ω)
  let q := (Subtype.val : ↥s → Ω)
  have ep : Pack.of p = a := Pack.of_val _
  have eq : Pack.of q = s := Pack.of_val _
  have hq (i : ↥s) : q i ∈ M.dom ∪ (t : Set Ω) := ((hA.over _).sup (M.over t)) i.property
  have get (φ : L.Formula (↥a ⊕ ↥s)) :
      ∃ B, M.In B ∧ ∀ f : Ω ≃[L] Ω, Fix f B → M.In (f • Pack.of p) →
        (Test φ (f ∘ p) q ↔ Test φ p q) := by
    apply Inv.force (by rwa [ep]) (by rwa [ep])
    intro B hB
    rw [ep]
    exact Co.one_test h (fun i => i.property) hq φ hB
  choose B hB he using get
  obtain ⟨f, hf, hi⟩ := realize (in_join hB) a
  have hs : SameAt L (s : Set Ω) p (f ∘ p) := by
    rw [← eq, Pack.coe_of]
    apply SameAt.iff_swap.mpr
    exact fun φ => (he φ f (hf.le (Pack.le_join _ _)) (by rw [ep]; exact hi)).symm
  obtain ⟨g, hg, hg'⟩ := M.move_small hs
  refine ⟨g, hg.le le_sup_left, hg.le le_sup_right, ?_⟩
  rw [Fix.agree (Fix.agree_of_eq hg')]
  exact hi

theorem Distant.finite (hta : Tame L a)
    (h : ∀ b u : Pack Ω, b.Fin → u.Fin → b ≤ a → u ≤ t → M.Distant b u) :
    M.Distant a t := by
  have ha := Inv.finite fun b hb hba => (h b ⊥ hb Pack.fin_bot hba bot_le).inv
  obtain ⟨f, hf, hg⟩ := ha.draw t
  refine ⟨f, hf, hg, Co.finite hg.inv (hta.act f) ?_⟩
  intro b u hb hu hba hut
  have he := Pack.act_le hba f.symm
  rw [Pack.act_symm] at he
  have hd := (h _ _ (hb.act f.symm) hu he hut).act_left hf
  rw [Pack.symm_act] at hd
  exact hd.co (hg.mono hba hut)

theorem Distant.finite_left (hta : Tame L a)
    (h : ∀ b : Pack Ω, b.Fin → b ≤ a → M.Distant b t) : M.Distant a t :=
  Distant.finite hta fun b _ hb _ hba hut => (h b hb hba).right hut

theorem Distant.finite_right (hta : Tame L a)
    (h : ∀ u : Pack Ω, u.Fin → u ≤ t → M.Distant a u) : M.Distant a t :=
  Distant.finite hta fun _ u _ hu hba hut => (h u hu hut).left hba

theorem Law.Seq.distant [Countable α] [LinearOrder ι] [Countable ι]
    {P : Law M α} {X : ι → α → Ω} (h : P.Seq (M.dom ∪ (t : Set Ω)) X)
    (hp : Tame L (Pack.of P.pt)) (hd : M.Distant (Pack.of P.pt) b) :
    M.Distant (arr X) b := by
  apply Distant.finite_left (h.tame hp)
  rw [arr_eq_join]
  intro u hu hux
  obtain ⟨F, hF⟩ := Pack.join_finite hu hux
  exact (h.distant_finite F hd).left hF

end Home

end

/-! ## Exceptional types in a commuting family

When testing distance we work over a countable base which already
witnesses all the failures. Pulling the parameter back by a single map
then permits use of the row bound over the entire model.
-/

section
variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a b t : Pack Ω}
    {M : Home L Ω} {A : Pack Ω}

namespace Home

variable {F G : Finset ι} {U : ι → Pack Ω} {i j : ι}

theorem not_distant (ha : M.Inv a) (hn : ¬M.Distant a t) :
    ∃ A, M.In A ∧ ∀ f : Ω ≃[L] Ω, Fix f A → M.In (f • a) → ¬M.Free a (f.symm • t) := by
  classical
  have hi : M.Inv (Pack.of (Subtype.val : ↥a → Ω)) := by rw [Pack.of_val]; exact ha
  obtain ⟨P, hP⟩ := hi.law
  have eq : Pack.of P.pt = a := by rw [hP, Pack.of_val]
  obtain ⟨g, hg, ht⟩ := ha.draw t
  have hbad : ¬M.Co t (g • a) := fun h => hn ⟨g, hg, ht, h⟩
  unfold Co at hbad
  push Not at hbad
  obtain ⟨A, hA, hA'⟩ := hbad
  refine ⟨P.base ⊔ A, P.inside.sup hA, ?_⟩
  intro f hf hx hy
  have h₁ := P.principal (t := f.symm • t) (by rwa [eq])
  have h₂ := P.gen_of_free hg (t := t) (by rwa [eq])
  have hfa := hf.le le_sup_right
  obtain ⟨k, _, he, hk⟩ := h₁.matching h₂ (hf.le le_sup_left) (b := A ⊔ f.symm • t)
    ((hA.over _).sup (M.over _)) (by
      rw [Pack.act_sup, hfa.act, Pack.symm_act]
      exact (hA.over _).sup (M.over _))
  have hea : k • a = g • a := by
    rw [← eq, Pack.act_of, Pack.act_of, hk]
  have hk' : Fix k A := fun z hz =>
    (he (show z ∈ A ⊔ f.symm • t from .inl hz)).trans (hfa z hz)
  apply hA' (f.comp k.symm) (hk'.symm.trans hfa)
  · intro z hz
    have ee : k (f.symm z) = z :=
      (he (show f.symm z ∈ A ⊔ f.symm • t from .inr ⟨z, hz, rfl⟩)).trans (f.apply_symm_apply z)
    have ek : k.symm z = f.symm z := by rw [← ee, k.symm_apply_apply, ee]
    exact (congrArg f ek).trans (f.apply_symm_apply _)
  · rw [← hea, Pack.act_trans, Pack.act_symm]
    exact hx

theorem cross_draw (t : Pack Ω) (hi : ∀ i ∈ F, M.Inv (U i))
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → M.Distant (U i) (U j)) :
    ∃ f : ι → Ω ≃[L] Ω, (∀ i, Fix (f i) M.dom) ∧ M.Cross t F (fun i => f i • U i) := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨fun _ => Language.Equiv.refl _ _, fun i => Fix.refl L _, Cross.empty _ _ _⟩
  | insert i F hnot ih =>
    have hs := Finset.subset_insert i F
    have h₀ := Finset.mem_insert_self i F
    obtain ⟨f, hf, hc⟩ := ih (fun j hj => hi _ (hs hj)) (fun j hj k hk => hd j (hs hj) k (hs hk))
    obtain ⟨g, hg, hg'⟩ := (hi _ h₀).draw (t ⊔ F.sup (fun j => f j • U j))
    let k := Function.update f i g
    have ek : k i = g := Function.update_self _ _ _
    have e (j) (hj : j ∈ F) : k j = f j :=
      Function.update_of_ne (show j ≠ i from fun h => hnot (h ▸ hj)) _ _
    have he : ∀ j ∈ F, k j • U j = f j • U j := fun j hj => by rw [e j hj]
    refine ⟨k, fun j => ?_, Cross.insert (hc.congr he) hnot ?_ ?_⟩
    · by_cases h : j = i
      · subst j; rw [ek]; exact hg
      rw [show k j = f j from Function.update_of_ne h _ _]; exact hf j
    · rw [ek, Finset.sup_congr rfl he]; exact hg'
    intro j hj
    rw [ek, e j hj]
    exact ((hd j (hs hj) i h₀ (fun h => hnot (h ▸ hj))).act_left (hf j)).act_right hg

variable [Nonempty Ω]

theorem Cross.distance_bound {r : ℕ} (h : M.Cross ⊥ F U) (hr : Low L r t)
    (hn : ∀ i ∈ F, ¬M.Distant (U i) t) : F.card ≤ r := by
  choose A hA he using fun i : ↥F => not_distant (h.single i.property).inv (hn _ i.property)
  obtain ⟨f, hf, hi⟩ := realize (in_join hA) (F.sup U)
  apply h.bound (hr.act f.symm)
  intro i hi'
  simpa only [bot_sup_eq] using he ⟨i, hi'⟩ f (hf.le (Pack.le_join _ _))
    (hi.mono (Pack.act_le (Finset.le_sup hi') _))

theorem exceptional_bound {r : ℕ} (hr : Low L r t) (hi : ∀ i ∈ F, M.Inv (U i))
    (hd : ∀ i ∈ F, ∀ j ∈ F, i ≠ j → M.Distant (U i) (U j))
    (hn : ∀ i ∈ F, ¬M.Distant (U i) t) : F.card ≤ r := by
  obtain ⟨f, hf, h⟩ := cross_draw ⊥ hi hd
  apply h.distance_bound hr
  intro i h' hx
  have he := hx.act_left (hf i).symm
  rw [Pack.act_symm] at he
  exact hn i h' he

theorem exceptional_finite {r : ℕ} (hr : Low L r t) (hi : ∀ i, M.Inv (U i))
    (hd : Pairwise fun i j => M.Distant (U i) (U j)) :
    {i | ¬ M.Distant (U i) t}.Finite := by
  by_contra hn
  obtain ⟨F, hF, hc⟩ := Set.Infinite.exists_subset_card_eq hn (r+1)
  have he := exceptional_bound (F := F) hr (fun i _ => hi i)
    (fun _ _ _ _ e => hd e) (fun _ h => hF h)
  omega

variable [Countable L.Symbols]

theorem exceptional_countable (ht : Tame L t) (hi : ∀ i, M.Inv (U i))
    (hu : ∀ i, Tame L (U i)) (hd : Pairwise fun i j => M.Distant (U i) (U j)) :
    {i | ¬ M.Distant (U i) t}.Countable := by
  have hfin (G : Finset ↥t) : {i | ¬M.Distant (U i) (t.face G)}.Countable := by
    obtain ⟨r, hr⟩ := (ht.mono (t.face_le G)).low (t.face_fin G)
    exact (exceptional_finite hr hi hd).countable
  refine (Set.countable_iUnion hfin).mono ?_
  intro i h
  by_contra he
  apply h
  apply Distant.finite_right (hu i)
  intro b hb hbt
  obtain ⟨G, hG⟩ := Pack.covered hb hbt
  have hh : M.Distant (U i) (t.face G) := by
    by_contra hh
    exact he (Set.mem_iUnion.mpr ⟨G, hh⟩)
  exact hh.right hG

theorem fresh [Uncountable ι] (ht : Tame L t) (hi : ∀ i, M.Inv (U i))
    (hu : ∀ i, Tame L (U i)) (hd : Pairwise fun i j => M.Distant (U i) (U j)) :
    ∃ i, M.Distant (U i) t := by
  by_contra! h
  have hh := exceptional_countable ht hi hu hd
  have he : {i | ¬M.Distant (U i) t} = Set.univ := Set.eq_univ_of_forall h
  rw [he] at hh
  exact not_countable_iff.mpr (inferInstance : Uncountable ι)
    (Set.countable_univ_iff.mp hh)

end Home

end

/-! ## Fresh cut limits

We allow the entries of the indiscernible sequence to be countable
blocks. This will let us take a limit of a whole buffered sequence in
a single step, without a choice of order for an iterated limit.
-/

section
variable {L : Language.{0, 0}} {Ω α β : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {T : Set Ω}
    {a b c d t : Pack Ω}

instance {α : Type} [Countable α] : Countable (Lex α) :=
  ofLex.injective.countable

namespace Cut

theorem approach (x : ℝ) :
    ∃ p : ℕ → ℚ, StrictMono p ∧ (∀ n, (p n : ℝ) < x) ∧
      ∀ y : ℝ, y < x → ∃ n, y < (p n : ℝ) := by
  obtain ⟨a, ha⟩ := exists_rat_lt x
  let T := {r : ℚ // (r : ℝ) < x}
  have h (n : ℕ) (a : T) : ∃ b : T, a.val < b.val ∧ x - 1 / ((n:ℝ)+1) < (b.val : ℝ) := by
    have ht : max (a.val : ℝ) (x - 1 / ((n:ℝ)+1)) < x :=
      max_lt a.property (sub_lt_self _ (by positivity))
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn ht
    have h₁ := lt_of_le_of_lt (le_max_left _ _) hb
    exact ⟨⟨b, hb'⟩, by exact_mod_cast h₁, lt_of_le_of_lt (le_max_right _ _) hb⟩
  choose r hr hr' using h
  let p : ℕ → T := Nat.rec ⟨a, ha⟩ r
  refine ⟨fun n => (p n).val, strictMono_nat_of_lt_succ (fun n => hr n (p n)),
    fun n => (p n).property, fun y hy => ?_⟩
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (sub_pos.mpr hy)
  exact ⟨n+1, lt_trans (show y < x - 1 / ((n:ℝ)+1) by linarith) (hr' n (p n))⟩

noncomputable def seq (x : ℝ) : ℕ → ℚ := (approach x).choose
theorem strict (x : ℝ) : StrictMono (seq x) := (approach x).choose_spec.1

theorem separate {x y : ℝ} (h : x < y) :
    ∃ N, ∀ i j : ℕ, N ≤ j → seq x i < seq y j := by
  obtain ⟨N, hN⟩ := (approach y).choose_spec.2.2 x h
  refine ⟨N, fun i j hj => lt_of_lt_of_le ?_ ((strict y).monotone hj)⟩
  have e : (seq x i : ℝ) < (seq y N : ℝ) :=
    ((approach x).choose_spec.2.1 i).trans hN
  exact_mod_cast e

end Cut

theorem Aligned.symm {X : ℕ → α → Ω} {Y : ℕ → β → Ω} (h : Aligned L X Y) :
    Aligned L Y X := by
  obtain ⟨N, h⟩ := h
  refine ⟨N, fun e d he hd he' hd' => ?_⟩
  obtain ⟨f, hf⟩ := h d e hd he hd' he'
  refine ⟨f, fun i => ?_⟩
  funext j
  cases j with
  | inl j => exact congrFun (hf i) (.inr j)
  | inr j => exact congrFun (hf i) (.inl j)

namespace Home
variable {M : Home L Ω} [Countable α] {X : ℚ → α → Ω}

omit [Countable α] in
theorem aligned_of_order
    (h : ∀ e d : (ℕ ⊕ₗ ℕ) → ℚ, StrictMono e → StrictMono d →
      ∃ f : Ω ≃[L] Ω, ∀ i, f ∘ X (e i) = X (d i)) {x y : ℝ} (hxy : x < y) :
    Aligned L (X ∘ Cut.seq x) (X ∘ Cut.seq y) := by
  obtain ⟨N, hN⟩ := Cut.separate hxy
  let z (e d : ℕ → ℕ) (i : ℕ ⊕ₗ ℕ) :=
    Sum.elim (Cut.seq x ∘ e) (Cut.seq y ∘ d) (ofLex i)
  have hz (e d) (he : StrictMono e) (hd : StrictMono d) (hd' : N ≤ d 0) :
      StrictMono (z e d) := by
    intro i j hij
    cases hij with
    | inl h => exact Cut.strict x (he h)
    | inr h => exact Cut.strict y (hd h)
    | sep i j => exact hN _ _ (hd'.trans (hd.monotone (Nat.zero_le _)))
  let s := fun j => N+j
  have hs : StrictMono s := fun _ _ he => Nat.add_lt_add_left he _
  refine ⟨N, fun e d he hd _ hd' => ?_⟩
  obtain ⟨f, hf⟩ := h _ _ (hz s s hs hs le_rfl) (hz e d he hd hd')
  refine ⟨f, fun i => ?_⟩
  funext j
  cases j with
  | inl j => exact congrFun (hf (toLex (.inl i))) j
  | inr j => exact congrFun (hf (toLex (.inr i))) j

variable [Nonempty Ω] [Countable L.Symbols]

/-- A single cut for all prescribed distances. A countable list of
tuples can be combined into one countable parameter set t. -/
theorem fresh_cut (hX : M.In (arr X)) (ht : ∀ i, Tame L (Pack.of (X i)))
    (h : ∀ e d : (ℕ ⊕ₗ ℕ) → ℚ, StrictMono e → StrictMono d →
      ∃ f : Ω ≃[L] Ω, ∀ i, f ∘ X (e i) = X (d i))
    (ht' : Tame L t) :
    ∃ (c : ℝ) (p : α → Ω), LimOver L M.dom tailU (X ∘ Cut.seq c) p ∧
      M.Distant (Pack.of p) t := by
  classical
  have hle (c : ℝ) : M.In (arr (X ∘ Cut.seq c)) :=
    hX.mono (arr_le fun i => le_arr X _)
  choose p hp hi using fun c : ℝ => M.lim_inv tailU _ (hle c)
    (Eventually.of_forall (le_arr (X ∘ Cut.seq c)))
  have tame (c : ℝ) : Tame L (Pack.of (p c)) := by
    have hh : Same L (X (Cut.seq c 0)) (p c) := by
      have ha : ∀ i, Same L (X (Cut.seq c 0)) (X (Cut.seq c i)) := by
        intro i
        have e (v : ℚ) : ∃ k : (ℕ ⊕ₗ ℕ) → ℚ, StrictMono k ∧ k (toLex (.inl 0)) = v := by
          obtain ⟨j⟩ := Order.embedding_from_countable_to_dense (ℕ ⊕ₗ ℕ) ℚ
          exact ⟨fun i => j i - j (toLex (.inl 0)) + v,
            fun _ _ e => add_lt_add_left (sub_lt_sub_right (j.strictMono e) _) _, by simp⟩
        obtain ⟨d, hd, hd'⟩ := e (Cut.seq c 0)
        obtain ⟨k, hk, hk'⟩ := e (Cut.seq c i)
        obtain ⟨f, hf⟩ := h d k hd hk
        have he := hf (toLex (.inl 0))
        rw [hd', hk'] at he
        exact he ▸ Same.equiv f _
      intro φ
      have hm := hp c (φ.relabel Sum.inl)
      simp only [Formula.realize_relabel, Sum.elim_comp_inl, Function.comp_apply] at hm
      exact (eventually_const.symm.trans (eventually_congr
        (Eventually.of_forall fun i => ha i φ))).trans hm.symm
    obtain ⟨f, he⟩ := M.large.hom (M.small _) _ _ hh
    rw [← he, ← Pack.act_of]
    exact (ht _).act f
  have hc : Pairwise fun x y => M.Distant (Pack.of (p x)) (Pack.of (p y)) := by
    intro x y hxy
    have he : Aligned L (X ∘ Cut.seq x) (X ∘ Cut.seq y) := by
      rcases lt_or_gt_of_ne hxy with hxy|hxy
      · exact aligned_of_order h hxy
      exact (aligned_of_order h hxy).symm
    exact he.commute (fun i => ht _) (fun i => ht _) (hle x) (hle y) (hp x) (hp y)
  obtain ⟨c, hc⟩ := fresh ht' hi tame hc
  exact ⟨c, p c, hp c, hc⟩

end Home

end

end
end VC
