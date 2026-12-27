module

public import VCdensity.Geometry.Placement
public import VCdensity.Types.Lifting

/-! # Dependence detected by points -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## Concatenating failures of lifting -/

section
variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a b t u : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {F : Finset ι} {U V : ι → Pack Ω} {i j : ι} {p q z : Pack Ω} {n r : ℕ}

structure Snag (M : Home L Ω) (C x y v : Pack Ω) : Prop where
  probe : M.Probe C v
  left : M.Free v (C ⊔ x)
  right : M.Free v (C ⊔ y)
  link : M.Linked C x y
  bad : ¬M.Linked (C ⊔ v) x y

theorem Snag.fix {v : Pack Ω} (h : M.Snag C a b v) (hf : Fix f M.dom) (hc : Fix f C) :
    M.Snag C (f • a) (f • b) (f • v) := by
  refine ⟨h.probe.fix hf hc, ?_, ?_, h.link.fix hf hc, ?_⟩
  · simpa only [Pack.act_sup, hc.act] using h.left.act hf
  · simpa only [Pack.act_sup, hc.act] using h.right.act hf
  exact fun he => h.bad (by
    simpa only [Pack.act_sup, hc.symm.act, Pack.act_symm] using he.act hf.symm)

theorem Snag.move {v : Pack Ω} (h : M.Snag C a b v) (ho : M.Orbit C a q) (t : Pack Ω) :
    ∃ y u, M.Snag C q y u ∧ M.Orbit C v u ∧ M.Free u (C ⊔ q ⊔ t) := by
  obtain ⟨f, hf, hc, rfl⟩ := ho
  have hh := h.fix hf hc
  obtain ⟨g, hg, hg', he⟩ := hh.left.extend t
  have hx := hh.fix hg (hg'.le le_sup_left)
  rw [(hg'.le le_sup_right).act] at hx
  exact ⟨_, _, hx, ⟨_, hf.trans hg, hc.trans (hg'.le le_sup_left), Pack.act_trans _ _ _⟩, he⟩

/-- One simultaneous failure for every index in F. -/
structure Chain (M : Home L Ω) (C p q : Pack Ω) (F : Finset ι) (U : ι → Pack Ω) : Prop where
  link : M.Linked C p q
  left : M.Cross (C ⊔ p) F U
  right : M.Cross (C ⊔ q) F U
  tame : ∀ i ∈ F, Tame L (U i)
  bad : ∀ i ∈ F, ¬M.Linked (C ⊔ U i) p q

theorem Chain.bound [Nonempty Ω] (h : M.Chain C p q F U) (hr : Low L r p) :
    F.card ≤ r+r :=
  (h.left.base le_sup_left).bound (hr.sup (h.link.orbit.low hr))
    (fun i hi he => h.bad _ hi (h.link.lift (by rwa [sup_assoc])))

theorem Chain.stitch (h : M.Chain C p q F U) (hs : M.Snag C a b u)
    (ho : M.Orbit C a q) (hd : M.Distant u (F.sup U)) :
    ∃ y v, M.Snag C q y v ∧ M.Linked (C ⊔ v) p q ∧ M.Distant v (F.sup U) ∧
      M.Free v (C ⊔ p ⊔ F.sup U) ∧ M.Free (F.sup U) (C ⊔ q ⊔ v ⊔ y) := by
  obtain ⟨y, v, hv, ⟨f, hf, _, ef⟩, he⟩ := hs.move ho (p ⊔ F.sup U)
  have hd' : M.Distant v (F.sup U) := ef ▸ hd.act_left hf
  have hh := h.right.free.swap (he.right (sup_le_sup le_rfl le_sup_right))
    (hd'.symm h.right.free.inv)
  obtain ⟨g, hg, hg', hh'⟩ := hh.extend_right y
  have hv' := hv.fix hg (hg'.le (le_sup_of_le_left le_sup_left))
  rw [(hg'.le (le_sup_of_le_left le_sup_right)).act, (hg'.le le_sup_right).act] at hv'
  refine ⟨_, v, hv', h.link.lift (by
    rw [sup_right_comm]; exact he.right (sup_le_sup le_rfl le_sup_left)), hd', ?_, hh'⟩
  rw [sup_assoc]
  exact he.right (sup_le_sup le_sup_left le_rfl)

theorem Chain.more [DecidableEq ι] (h : M.Chain C p q F U) (hs : M.Snag C a b u)
    (ho : M.Orbit C a q) (hd : M.Distant u (F.sup U)) (hi : i ∉ F) :
    ∃ y V, M.Chain C p y (insert i F) V := by
  obtain ⟨y, v, hv, hp, hd', hf, hg⟩ := h.stitch hs ho hd
  let V := Function.update U i v
  have e : V i = v := Function.update_self _ _ _
  have e' (j) (hj : j ∈ F) : V j = U j :=
    Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) _ _
  have eq := Finset.sup_congr rfl e'
  have he (j) (hj : j ∈ F) : M.Distant (V j) (V i) := by
    rw [e, e' j hj]
    exact (hd'.right (Finset.le_sup hj)).symm (h.left.single hj).inv
  have hu : M.Free (F.sup U) (C ⊔ y ⊔ v) := by
    rw [sup_right_comm]
    exact hg.right (sup_le_sup (sup_le_sup le_sup_left le_rfl) le_rfl)
  refine ⟨y, V, h.link.trans hv.link, ?_, ?_, ?_, ?_⟩
  · exact (h.left.congr e').insert hi (by rwa [e, eq]) he
  · apply ((h.right.restore (hu.right le_sup_left)).congr e').insert hi _ he
    rw [e, eq]; exact hv.right.swap hu hd'
  · intro j hj
    rcases Finset.mem_insert.mp hj with rfl|hj
    · rw [e]; exact hv.probe.tame
    rw [e' _ hj]; exact h.tame _ hj
  intro j hj hh
  rcases Finset.mem_insert.mp hj with rfl|hj
  · rw [e] at hh
    exact hv.bad (hp.symm.trans hh)
  rw [e' _ hj] at hh
  have h₀ := hv.link.lift ((hg.left (Finset.le_sup hj)).right
    (sup_le_sup le_sup_left le_rfl))
  exact h.bad _ hj (hh.trans h₀.symm)

theorem lift_fresh [Nonempty Ω] (M : Home L Ω) (C : Pack Ω) (hr : Low L r a) :
    ∃ z, Tame L z ∧ ∀ ⦃v p q⦄, M.Orbit C a p → M.Linked C p q → M.Probe C v →
      M.Distant v z → M.Free v (C ⊔ p) → M.Free v (C ⊔ q) → M.Linked (C ⊔ v) p q := by
  let P (n : ℕ) := ∃ (b : Pack Ω) (F : Finset ℕ) (U : ℕ → Pack Ω),
    M.Chain C a b F U ∧ F.card = n
  have h₀ : P 0 :=
    ⟨a, ∅, fun _ => ⊥, ⟨.refl _, Cross.empty _ _ _, Cross.empty _ _ _, by simp, by simp⟩, rfl⟩
  have hh (n) (hn : P n) : n ≤ r+r := by
    obtain ⟨_, _, _, h, rfl⟩ := hn
    exact h.bound hr
  obtain ⟨_, ⟨b, F, U, h, rfl⟩, hm⟩ := greatest (P := P) ⟨_, h₀⟩ hh
  refine ⟨_, Tame.fin_sup h.tame, fun v p q ho hl hv hd hp hq => ?_⟩
  by_contra he
  obtain ⟨i, hi⟩ := fresh_index F
  have hs : M.Snag C p q v := ⟨hv, hp, hq, hl, he⟩
  obtain ⟨y, V, hy⟩ := h.more hs (ho.symm.trans h.link.orbit) hd hi
  exact Nat.not_succ_le_self F.card (hm _ ⟨y, _, V, hy, Finset.card_insert_of_notMem hi⟩)

end Home

end

/-! ## A countable base absorbing failures

Maximize at each stage the number of independent blocks with a
failure at the current base. A witness over the union would increase
one of those earlier maxima. Only downward closure and closure under
increasing countable unions of admissible increments are needed.
-/

section
variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b c t u : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {G : Finset ι} {U V : ι → Pack Ω} {i j : ι} {p q w : Pack Ω} {n r : ℕ}

theorem Distant.directed [Nonempty Ω] [Countable L.Symbols] {l : Filter ι} [l.NeBot]
    (ht : Tame L a) (h : ∀ᶠ i in l, M.Distant (U i) t) (ha : ∀ x ∈ a, ∀ᶠ i in l, x ∈ U i) :
    M.Distant a t := by
  apply Distant.finite_left ht
  intro b hb hba
  obtain ⟨i, hi, hb'⟩ := (h.and (Pack.eventually_le hb (fun x hx => ha x (hba hx)))).exists
  exact hi.left hb'

variable {P : Pack Ω → Prop}

def Absorbs (M : Home L Ω) (C c : Pack Ω) (P : Pack Ω → Prop) (v : Pack Ω) :=
  ∀ ⦃u⦄, M.Ext (C ⊔ v) u → P (v ⊔ u) → M.Free u (C ⊔ v ⊔ c)

theorem absorb_step [Nonempty Ω] (M : Home L Ω) (C : Pack Ω) (hr : Low L r c) (hp : P t) :
    ∃ v, t ≤ v ∧ P v ∧
      ∀ ⦃u⦄, M.Ext (C ⊔ v) u → P (v ⊔ u) → M.Free u (C ⊔ t ⊔ c) := by
  let Q (n : ℕ) := ∃ (G : Finset ℕ) (V : ℕ → Pack Ω), M.Cross (C ⊔ t) G V ∧
    P (t ⊔ G.sup V) ∧ (∀ i ∈ G, ¬ M.Free (V i) (C ⊔ t ⊔ c)) ∧ G.card = n
  have h₀ : Q 0 := ⟨∅, fun _ => ⊥, Cross.empty _ _ _, by simpa, by simp, rfl⟩
  have h₁ (n) (hn : Q n) : n ≤ r := by
    obtain ⟨_, _, h, _, hf, rfl⟩ := hn
    exact h.bound hr hf
  obtain ⟨_, ⟨G, V, hg, hv, hf, rfl⟩, hm⟩ := greatest (P := Q) ⟨_, h₀⟩ h₁
  refine ⟨_, le_sup_left, hv, fun u hu hpu => ?_⟩
  by_contra hn
  obtain ⟨i, hi⟩ := fresh_index G
  let W := Function.update V i u
  have hw (j) (hj : j ∈ G) : W j = V j :=
    Function.update_of_ne (show j ≠ i from fun he => hi (he ▸ hj)) _ _
  have he : W i = u := Function.update_self _ _ _
  have eq := Finset.sup_congr rfl hw
  have ha : M.Cross (C ⊔ t) (insert i G) W := by
    apply (hg.congr hw).insert hi
    · rw [he, eq, sup_assoc]; exact hu.free
    intro j hj
    rw [he, hw j hj]
    exact (hu.dist.right (le_sup_of_le_right (le_sup_of_le_right (Finset.le_sup hj)))).symm
      (hg.single hj).inv
  apply Nat.not_succ_le_self G.card
  apply hm
  refine ⟨_, _, ha, ?_, ?_, Finset.card_insert_of_notMem hi⟩
  · rw [Finset.sup_insert, eq, he, sup_comm u, ← sup_assoc]
    exact hpu
  intro j hj
  rcases Finset.mem_insert.mp hj with rfl|hj
  · rwa [he]
  rw [hw _ hj]
  exact hf _ hj

theorem mem_chain {v : ℕ → Pack Ω} (hv : Monotone v) (x) (hx : x ∈ Pack.join v) :
    ∀ᶠ n in atTop, x ∈ v n := by
  obtain ⟨k, hk⟩ := Pack.mem_join.mp hx
  exact (eventually_ge_atTop k).mono fun _ e => hv e hk

theorem absorb [Nonempty Ω] (M : Home L Ω) (C : Pack Ω) (hr : Low L r c)
    (hp : P ⊥) (hsub : ∀ ⦃u v⦄, P v → u ≤ v → P u)
    (hjoin : ∀ v : ℕ → Pack Ω, Monotone v → (∀ n, P (v n)) → P (Pack.join v)) :
    ∃ v, P v ∧ M.Absorbs C c P v := by
  let I := {v : Pack Ω // P v}
  have step (v : I) : ∃ w : I, v.val ≤ w.val ∧
      ∀ ⦃u⦄, M.Ext (C ⊔ w.val) u → P (w.val ⊔ u) → M.Free u (C ⊔ v.val ⊔ c) := by
    obtain ⟨w, h, h', he⟩ := M.absorb_step C hr v.property
    exact ⟨⟨w, h'⟩, h, he⟩
  choose next hn he using step
  let f : ℕ → I := Nat.rec ⟨⊥, hp⟩ fun _ w => next w
  let v (n) := (f n).val
  have hv : Monotone v := monotone_nat_of_le_succ (fun n => hn (f n))
  refine ⟨Pack.join v, hjoin v hv (fun n => (f n).property), fun u hu h => ?_⟩
  have he' (n) : M.Free u (C ⊔ v n ⊔ c) :=
    he (f n) (hu.base (sup_le_sup le_rfl (Pack.le_join v (n+1))))
      (hsub h (sup_le_sup (Pack.le_join v (n+1)) le_rfl))
  apply Free.directed (l := atTop) (p := fun _ => u) (q := fun n => C ⊔ v n ⊔ c)
    (Eventually.of_forall he') (fun _ e => Eventually.of_forall fun _ => e)
  rintro x ((hx|hx)|hx)
  · exact Eventually.of_forall fun _ => Or.inl (Or.inl hx)
  · exact (mem_chain hv x hx).mono fun _ e => Or.inl (Or.inr e)
  exact Eventually.of_forall fun _ => Or.inr hx

end Home

end

/-! ## Admissible increments in the decomposition -/

section
variable {L : Language.{0, 0}} {Ω ι : Type} [L.Structure Ω] {a b c t u : Pack Ω} {M : Home L Ω}
    {C D : Pack Ω}

namespace Home

variable {U : ι → Pack Ω} {i : ι} {p q z : Pack Ω} {n r : ℕ}

variable {X Y Z R : Pack Ω}

structure Allowed (M : Home L Ω) (X Z C : Pack Ω) : Prop where
  tame : Tame L C
  prod : M.Indep X C
  fresh : M.Distant C Z

theorem Allowed.bot (h : M.Inv X) (Z : Pack Ω) : M.Allowed X Z ⊥ :=
  ⟨(Low.bot L Ω).tame, h.indep_bot, M.bot_distant _⟩

theorem Allowed.probe (h : M.Allowed X Z C) (hx : X.Fin) (ht : Tame L X) : M.Probe C X :=
  ⟨⟨ht, h.prod.fst, h.prod.distant⟩, hx⟩

structure Admissible (M : Home L Ω) (C X D c Z u : Pack Ω) : Prop where
  ext : M.Ext C u
  fresh : M.Distant u Z
  obj : M.Apart C X u
  rest : M.Apart C D u
  keep : M.Free D (C ⊔ u ⊔ c)

theorem Apart.bot (h : M.Free a C) : M.Apart C a ⊥ :=
  ⟨by simpa, M.bot_free _⟩

namespace Admissible

theorem bot (hx : M.Free X C) (hd : M.Free D (C ⊔ c)) (Z : Pack Ω) :
    M.Admissible C X D c Z ⊥ :=
  ⟨Ext.bot _ _, M.bot_distant _, Apart.bot hx, Apart.bot (hd.right le_sup_left), by simpa⟩

theorem sub (h : M.Admissible C X D c Z u) (ht : t ≤ u) : M.Admissible C X D c Z t :=
  ⟨h.ext.sub ht, h.fresh.left ht, h.obj.mono le_rfl ht, h.rest.mono le_rfl ht,
    h.keep.right (sup_le_sup (sup_le_sup le_rfl ht) le_rfl)⟩

theorem add (h : M.Admissible C X D c Z u) (ht : M.Admissible (C ⊔ u) X D c Z t) :
    M.Admissible C X D c Z (u ⊔ t) :=
  ⟨h.ext.add ht.ext, h.fresh.product ht.fresh (ht.ext.free.right le_sup_right),
    h.obj.add ht.obj, h.rest.add ht.rest, by rw [← sup_assoc]; exact ht.keep⟩

theorem allowed (h : M.Admissible C X D c Z u) (hc : M.Allowed X z C) (hz : z ≤ Z) :
    M.Allowed X z (C ⊔ u) :=
  ⟨hc.tame.sup h.ext.tame, ⟨h.obj.fst,
    hc.prod.snd.product (by rw [sup_comm X]; exact h.obj.snd)⟩,
    hc.fresh.product (h.fresh.right hz) h.ext.free⟩

theorem chain [Nonempty Ω] [Countable L.Symbols] (v : ℕ → Pack Ω) (hv : Monotone v)
    (h : ∀ n, M.Admissible C X D c Z (v n)) :
    M.Admissible C X D c Z (Pack.join v) := by
  have ht := Tame.join (p := v) fun n => (h n).ext.tame
  have h₁ {a : Pack Ω} (hf : ∀ n, M.Free (v n) a) : M.Free (Pack.join v) a :=
    Free.directed (l := atTop) (p := v) (q := fun _ => a) (Eventually.of_forall hf)
      (mem_chain hv) (fun _ e => Eventually.of_forall fun _ => e)
  have h₂ {a : Pack Ω} (hf : ∀ n, M.Distant (v n) a) : M.Distant (Pack.join v) a :=
    Distant.directed (l := atTop) (U := v) ht (Eventually.of_forall hf) (mem_chain hv)
  have h₃ {a b : Pack Ω} (hf : ∀ n, M.Free b (a ⊔ v n)) : M.Free b (a ⊔ Pack.join v) := by
    apply Free.directed (l := atTop) (p := fun _ => b) (q := fun i => a ⊔ v i)
      (Eventually.of_forall hf) (fun _ e => Eventually.of_forall fun _ => e)
    rintro x (hx|hx)
    · exact Eventually.of_forall fun _ => Or.inl hx
    exact (mem_chain hv x hx).mono fun _ e => Or.inr e
  refine ⟨⟨ht, h₁ fun n => (h n).ext.free, h₂ fun n => (h n).ext.dist⟩,
    h₂ fun n => (h n).fresh, ⟨h₃ fun n => (h n).obj.fst, h₁ fun n => (h n).obj.snd⟩,
    ⟨h₃ fun n => (h n).rest.fst, h₁ fun n => (h n).rest.snd⟩, ?_⟩
  rw [sup_right_comm]
  exact h₃ fun n => by rw [sup_right_comm]; exact (h n).keep

theorem stabilize [Nonempty Ω] [Countable L.Symbols] (hx : M.Free X C)
    (hd : M.Free D (C ⊔ c)) (hr : Low L r c) (Z : Pack Ω) :
    ∃ v, M.Admissible C X D c Z v ∧
      ∀ ⦃u⦄, M.Admissible (C ⊔ v) X D c Z u → M.Free u (C ⊔ v ⊔ c) := by
  obtain ⟨v, hv, he⟩ := M.absorb C hr (bot hx hd Z) (fun _ _ h => h.sub) chain
  exact ⟨v, hv, fun u hu => he hu.ext (hv.add hu)⟩

end Admissible
end Home

end

/-! ## Independent pairs of fresh witnesses -/

section
variable {L : Language.{0, 0}} {Ω : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b c d : Pack Ω}
    {M : Home L Ω} {C D : Pack Ω}

namespace Home

variable {X Y Z R : Pack Ω}

def Tight (M : Home L Ω) (C X D : Pack Ω) :=
  ∀ ⦃a b⦄, M.Witness C X a → M.Witness C X b → M.Apart C a b → M.Apart C D (a ⊔ b) → False

theorem Apart.fix (h : M.Apart C a b) (hf : Fix f M.dom) (hc : Fix f C) :
    M.Apart C (f • a) (f • b) := hc.act ▸ h.act hf

theorem Apart.shift (h : M.Apart C a b) (hd : M.Apart C D (a ⊔ b)) :
    M.Apart C a (D ⊔ b) := by
  have hf := hd.snd.split' h.indep.fst
  have hg := hd.fst
  rw [← sup_assoc] at hg
  exact ⟨by rw [← sup_assoc]; exact hf, by rw [sup_comm D b]; exact h.snd.product hg⟩

theorem Apart.extend_left (h : M.Apart C a b) (hd : M.Apart C D (a ⊔ b)) :
    M.Apart (C ⊔ D) a b := by
  have he := hd.snd.split h.indep.snd
  exact ⟨hd.snd.split' h.indep.fst, he⟩

theorem Witness.retarget (h : M.Witness C a d) (hx : M.Free X C)
    (hd : M.Distant d X) (hn : ¬M.Free d (C ⊔ X)) : M.Witness C X d :=
  ⟨h.fin, h.tame, h.free, h.probe.dist.add hx hd, hn⟩

variable [Nonempty Ω] [Countable L.Symbols]

theorem not_narrow_fresh (h : ¬M.Narrow C c) (ht : Tame L (C ⊔ c)) (hz : Tame L Z) :
    ∃ a b, M.Witness C c a ∧ M.Witness C c b ∧ M.Apart C a b ∧ M.Distant (a ⊔ b) Z := by
  unfold Narrow at h
  push Not at h
  obtain ⟨d, e, hd, he, h, _⟩ := h
  obtain ⟨a, ha, ha', hf⟩ := hd.fresh ht (hz.sup he.tame) h.fst
  have h₁ := Apart.of_free he.free hf ((ha'.right le_sup_right).symm he.free.inv)
  obtain ⟨b, hb, hb', hg⟩ := he.fresh ht (hz.sup ha.tame) h₁.fst
  exact ⟨a, b, ha, hb, Apart.of_free ha.free hg ((hb'.right le_sup_right).symm ha.free.inv),
    (ha'.right le_sup_left).product (hb'.right le_sup_left) (hg.right le_sup_right)⟩

theorem not_narrow_place (h : ¬M.Narrow C c) (ht : Tame L (C ⊔ c))
    (hz : Tame L Z) (hd : Tame L D) (hf : M.Free D (C ⊔ c)) :
    ∃ a b, M.Witness C c a ∧ M.Witness C c b ∧ M.Apart C a b ∧
      M.Distant (a ⊔ b) Z ∧ M.Apart C D (a ⊔ b) ∧ M.Free D (C ⊔ c ⊔ (a ⊔ b)) := by
  obtain ⟨a, b, ha, hb, he, hz'⟩ := not_narrow_fresh h ht (hz.sup hd)
  obtain ⟨f, hf', hfc, hg⟩ := hf.extend_right (a ⊔ b)
  rw [Pack.act_sup] at hg
  have h' := hz'.act_left hf'
  rw [Pack.act_sup] at h'
  have hh := he.fix hf' (hfc.le le_sup_left)
  have h₁ := (ha.fix hf' hfc).free.product hh.snd
  exact ⟨_, _, ha.fix hf' hfc, hb.fix hf' hfc, hh, h'.right le_sup_left,
    (Apart.of_free h₁ (hg.right (sup_le_sup le_sup_left le_rfl)) (h'.right le_sup_right)).symm, hg⟩

theorem Tight.next (h : M.Tight C X D) (hn : ¬M.Narrow C c) (ht : Tame L (C ⊔ c))
    (hz : Tame L Z) (hd : Tame L D) (hf : M.Free D (C ⊔ c)) (hx : M.Probe C X) :
    ∃ d, M.Admissible C X D c Z d ∧ ¬M.Free d (C ⊔ c) := by
  obtain ⟨a, b, ha, hb, he, hz', hD, hg⟩ := not_narrow_place hn ht (hz.sup hx.tame) hd hf
  have step (d : Pack Ω) (hw : M.Witness C c d) (hle : d ≤ a ⊔ b)
      (hh : M.Free d (C ⊔ X)) : M.Admissible C X D c Z d := by
    have h' := hz'.left hle
    refine ⟨hw.probe.toExt, h'.right le_sup_left, Apart.of_free hx.free hh
      ((h'.right le_sup_right).symm hx.free.inv), hD.mono le_rfl hle, ?_⟩
    rw [sup_right_comm]
    exact hg.right (sup_le_sup le_rfl hle)
  by_cases h₁ : M.Free a (C ⊔ X)
  · exact ⟨a, step a ha le_sup_left h₁, ha.fail⟩
  by_cases h₂ : M.Free b (C ⊔ X)
  · exact ⟨b, step b hb le_sup_right h₂, hb.fail⟩
  exact (h (ha.retarget hx.free (hz'.mono le_sup_left le_sup_right) h₁)
    (hb.retarget hx.free (hz'.mono le_sup_right le_sup_right) h₂) he hD).elim

end Home

end

/-! ## The remaining dependence is controlled by a point -/

section
variable {L : Language.{0, 0}} {Ω : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {a b c d t u : Pack Ω}
    {M : Home L Ω} {C D : Pack Ω}

namespace Home

variable {X Y Z R : Pack Ω}

structure Regular (M : Home L Ω) (C X D c Z : Pack Ω) : Prop where
  tame : Tame L (C ⊔ c)
  requests : Tame L Z
  obj : M.Probe C X
  rest : M.Probe C D
  hold : M.Free D (C ⊔ c)
  absorbs : ∀ ⦃u⦄, M.Admissible C X D c Z u → M.Free u (C ⊔ c)
  tight : ∀ ⦃u⦄, M.Admissible C X D c Z u → M.Tight (C ⊔ u) X D

namespace Regular

theorem move (h : M.Regular C X D c Z) (hu : M.Ext (C ⊔ c) u)
    (hd : M.Distant u (Z ⊔ X ⊔ D)) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f (C ⊔ c : Pack Ω) ∧
      M.Admissible C X D c Z (f • u) := by
  obtain ⟨f, hf, hfc, he⟩ := hu.free.extend (X ⊔ D)
  have hx := hd.act_left hf
  have h₁ := (hx.right (le_sup_of_le_left le_sup_right)).symm h.obj.free.inv
  have h₂ := (hx.right le_sup_right).symm h.rest.free.inv
  refine ⟨f, hf, hfc, (hu.fix hf hfc).base le_sup_left, hx.right (le_sup_of_le_left le_sup_left),
    Apart.of_free h.obj.free (he.right (sup_le_sup le_sup_left le_sup_left)) h₁,
    Apart.of_free h.rest.free (he.right (sup_le_sup le_sup_left le_sup_right)) h₂, ?_⟩
  rw [sup_right_comm]
  exact h.hold.swap (he.right (sup_le_sup le_rfl le_sup_right)) h₂

variable [Nonempty Ω] [Countable L.Symbols]

theorem narrow (h : M.Regular C X D c Z) (hu : M.Admissible C X D c Z u) :
    M.Narrow (C ⊔ u) c := by
  by_contra hn
  obtain ⟨d, hd, hn'⟩ := (h.tight hu).next hn (by
      rw [sup_right_comm]; exact h.tame.sup hu.ext.tame)
    h.requests h.rest.tame hu.keep (h.obj.extend hu.ext hu.obj)
  have hh := (h.absorbs (hu.add hd)).split (hd.ext.free.right le_sup_right)
  rw [sup_right_comm C u c] at hn'
  exact hn' hh

theorem safe (h : M.Regular C X D c Z) : M.Safe C c (Z ⊔ X ⊔ D) := by
  intro u hu hd
  obtain ⟨f, hf, hfc, he⟩ := h.move hu hd
  have hc := hfc.symm.le le_sup_left
  have hc' := hfc.symm.le le_sup_right
  simpa only [Pack.act_sup, hc.act, hc'.act, Pack.act_symm] using (h.narrow he).act hf.symm

theorem force (h : M.Regular C X D c Z)
    (ht : t ≤ C ⊔ c) (hd : M.Distant X t) (hn : ¬M.Free X t)
    (hu : Tame L u) (hf : M.Free X (C ⊔ u)) :
    ∃ a, M.Witness C c a ∧ M.Free a (C ⊔ u) ∧ M.Distant a u := by
  obtain ⟨a, ha, ha', hg, he, h'⟩ := strong h.obj.fin h.obj.tame hf hd hn (h.tame.sup hu)
  exact ⟨a, ⟨ha, ha', hg.right le_sup_left, he.right le_sup_left,
    fun h => h' (h.right ht)⟩, hg, he.right le_sup_right⟩

theorem inside (h : M.Regular C X D c Z) (hc : c.Fin)
    (ht : t ≤ C ⊔ c) (hd : M.Distant X t) (hn : ¬M.Free X t) :
    c ∈ M.region C X := by
  obtain ⟨a, ha, _⟩ := h.force ht hd hn (Low.bot L Ω).tame (by simpa using h.obj.free)
  have hp : M.Point C c := ⟨hc, h.tame, ⟨a, ha⟩,
    ⟨_, (h.requests.sup h.obj.tame).sup h.rest.tame, h.safe⟩⟩
  refine ⟨hp, fun d hw hf => ?_⟩
  obtain ⟨e, he, hd', hf'⟩ := hw.fresh h.tame h.obj.tame hf
  have hx := h.obj.free.swap hf' (hd'.symm h.obj.free.inv)
  obtain ⟨b, hb, hb', hb''⟩ := h.force ht hd hn he.tame hx
  exact hp.narrow he hb (Apart.of_free he.free hb' (hb''.symm he.free.inv))

theorem mark (h : M.Regular C X D c Z) (hc : c.Fin)
    (ht : t ≤ C ⊔ c) (hd : M.Distant X t) (hn : ¬M.Free X t) :
    ∃ d, M.Witness C X d ∧ M.Apart C D d ∧ c ∈ M.region C X ∧ M.Witness C c d := by
  have hp := h.inside hc ht hd hn
  obtain ⟨d, hw, he⟩ := hp.1.fresh (h.obj.tame.sup h.rest.tame)
  obtain ⟨f, hf, hfc, hg⟩ := h.hold.extend_right d
  have hw' := hw.fix hf hfc
  have he' := he.act_left hf
  exact ⟨_, hw'.retarget h.obj.free (he'.right le_sup_left) (hp.2 hw'),
    (Apart.of_free hw'.free (hg.right (sup_le_sup le_sup_left le_rfl))
      (he'.right le_sup_right)).symm, hp, hw'⟩

end Regular
end Home

end

end
end VC
