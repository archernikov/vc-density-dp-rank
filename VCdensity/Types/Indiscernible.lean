module

public import Mathlib.Data.Finset.Sort
public import VCdensity.Types.Limits

/-! # Indiscernible pairs and changes of base -/

namespace VC
@[expose] public section

/-! ## Indiscernibles on countable index orders -/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω α β : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {S T : Set Ω}
    {a d : Pack Ω}
variable {M : Home L Ω} {C : Pack Ω} {n k : ℕ} {I J K : Type} [LinearOrder I] [LinearOrder J]
    [LinearOrder K]

namespace Indisc
variable {X : I → α → Ω}

theorem mono (h : Indisc L S X) (ht : T ⊆ S) : Indisc L T X :=
  fun _ _ hp hq => (h _ _ hp hq).mono ht
theorem comp (h : Indisc L S X) {e : J → I} (he : StrictMono e) : Indisc L S (X ∘ e) :=
  fun _ _ hp hq => h _ _ (he.comp hp) (he.comp hq)

theorem proj (h : Indisc L S X) (e : β → α) :
    Indisc L S (fun i => X i ∘ e) :=
  fun _ _ hp hq => (h _ _ hp hq).comp (Prod.map id e)

theorem same (h : Indisc L S X) {p q : J → I}
    (hp : StrictMono p) (hq : StrictMono q) :
    SameAt L S (Function.uncurry (X ∘ p)) (Function.uncurry (X ∘ q)) := by
  apply Same.of_fin
  intro n e
  classical
  let a : Fin n → Option J := fun i => Sum.elim (fun _ => none) (fun j => some j.1) (e i)
  let F := (Finset.univ.image a).eraseNone
  let f : ↥F → J := Subtype.val
  have hf : StrictMono f := fun _ _ h => h
  apply Same.of_rel (h _ _ (hp.comp hf) (hq.comp hf))
  intro i
  simp only [Function.comp_apply]
  cases h' : e i with
  | inl z => exact ⟨.inl z, rfl, rfl⟩
  | inr z =>
    have hz : z.1 ∈ F := by
      simp only [F, Finset.mem_eraseNone, Finset.mem_image, Finset.mem_univ, true_and]
      exact ⟨i, by simp [a, h']⟩
    exact ⟨.inr (⟨z.1, hz⟩, z.2), rfl, rfl⟩

theorem move [Countable α] [Countable J] (h : Indisc L (M.dom ∪ (C : Set Ω)) X)
    {p q : J → I} (hp : StrictMono p) (hq : StrictMono q) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f C ∧ ∀ j, f ∘ X (p j) = X (q j) := by
  obtain ⟨f, hf, hc, he⟩ := M.move (h.same hp hq)
  exact ⟨f, hf, hc, fun i => funext fun j => congrFun he (i, j)⟩

theorem shift [Countable I] [Countable α] (h : Indisc L (M.dom ∪ (C : Set Ω)) X)
    (e : I → I) (he : StrictMono e) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f C ∧ ∀ j, f ∘ X j = X (e j) :=
  h.move strictMono_id he

theorem pair [Countable α] (h : Indisc L (M.dom ∪ (C : Set Ω)) X)
    {i j k l : I} (hi : i < j) (hk : k < l) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f C ∧ f ∘ X i = X k ∧ f ∘ X j = X l := by
  let e (i j : I) : Fin 2 → I := fun n => if n = 0 then i else j
  have he {i j} (h : i < j) : StrictMono (e i j) := by
    intro x y hxy
    have h₁ : x = 0 := by omega
    have h₂ : y ≠ 0 := by omega
    simpa [e, h₁, h₂]
  obtain ⟨f, hf, hc, he⟩ := h.move (he hi) (he hk)
  exact ⟨f, hf, hc, he 0, he 1⟩

theorem of_shift {Z : ℕ → α → Ω}
    (h : ∀ e : ℕ → ℕ, StrictMono e →
      ∃ f : Ω ≃[L] Ω, Fix f S ∧ ∀ j, f ∘ Z j = Z (e j)) : Indisc L S Z := by
  intro δ _ _ p q hp hq
  let := Fintype.ofFinite δ
  let d := Fintype.orderIsoFinOfCardEq δ rfl
  have ext (p : δ → ℕ) (hp : StrictMono p) :
      ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ i, e (d.symm i).val = p i := by
    let n := Fintype.card δ
    let k := Finset.univ.sup p
    let e := fun i : ℕ => if hi : i < n then p (d ⟨i, hi⟩) else k+i
    refine ⟨e, ?_, fun i => ?_⟩
    · intro i j hij
      unfold e
      split_ifs with hi hj hj
      · exact hp (d.strictMono (show (⟨i, hi⟩ : Fin n) < ⟨j, hj⟩ from hij))
      · exact lt_of_le_of_lt (Finset.le_sup (f := p) (Finset.mem_univ _)) (by omega)
      · omega
      omega
    simp [e, n, (d.symm i).isLt]
  have he (p : δ → ℕ) (hp : StrictMono p) :
      SameAt L S (Function.uncurry (fun i => Z (d.symm i).val)) (Function.uncurry (Z ∘ p)) := by
    obtain ⟨e, he, he'⟩ := ext p hp
    obtain ⟨f, hf, hf'⟩ := h _ he
    have eq : f ∘ Function.uncurry (fun i => Z (d.symm i).val) = Function.uncurry (Z ∘ p) := by
      funext i
      exact congrFun ((hf' _).trans (congrArg Z (he' i.1))) i.2
    exact eq ▸ SameAt.move hf _
  exact (he p hp).symm.trans (he q hq)

end Indisc

end

/-! ## A universal Ramsey thinning

This ultrafilter simultaneously makes every Boolean test homogeneous
and allows any prescribed linear order as the target order.
-/

section

open Filter

namespace Thin

abbrev Color := Σ n : ℕ, (Fin n → ℕ) → Prop

def Solid (e : ℕ → ℕ) (c : Color) :=
  ∀ p q : Fin c.1 → ℕ, StrictMono p → StrictMono q → (c.2 (e ∘ p) ↔ c.2 (e ∘ q))

theorem thin (F : Finset Color) :
    ∃ e : ℕ → ℕ, StrictMono e ∧ ∀ c ∈ F, Solid e c := by
  classical
  induction F using Finset.induction_on with
  | empty => exact ⟨id, strictMono_id, by simp⟩
  | insert c F _ ih =>
    obtain ⟨e, he, hh⟩ := ih
    obtain ⟨f, b, hf, hb⟩ := infiniteRamsey_increasing c.1 (fun p => decide (c.2 (e ∘ p)))
    refine ⟨e ∘ f, he.comp hf, fun d hd p q hp hq => ?_⟩
    rcases Finset.mem_insert.mp hd with rfl|hd
    · exact ⟨fun h => of_decide_eq_true (((hb q hq).trans (hb p hp).symm).trans (decide_eq_true h)),
        fun h => of_decide_eq_true (((hb p hp).trans (hb q hq).symm).trans (decide_eq_true h))⟩
    exact hh _ hd _ _ (hf.comp hp) (hf.comp hq)

variable {ι δ : Type} [LinearOrder ι] [LinearOrder δ] {w : Ultrafilter (ι → ℕ)}

def number (F : Finset ι) (i : ι) := (F.sort).idxOf i

theorem inc {F : Finset ι} {i j : ι} (hi : i ∈ F) (hj : j ∈ F) (hij : i < j) :
    number F i < number F j := by
  have hh : ((F.orderIsoOfFin rfl).symm ⟨i, hi⟩).val <
      ((F.orderIsoOfFin rfl).symm ⟨j, hj⟩).val :=
    (F.orderIsoOfFin rfl).symm.strictMono (show (⟨i, hi⟩ : ↥F) < ⟨j, hj⟩ from hij)
  simpa only [number, Finset.orderIsoOfFin_symm_apply] using hh

structure Good (w : Ultrafilter (ι → ℕ)) : Prop where
  inc : ∀ ⦃i j : ι⦄, i < j → ∀ᶠ e : ι → ℕ in w, e i < e j
  homo : ∀ n (c : (Fin n → ℕ) → Prop) (p q : Fin n → ι), StrictMono p → StrictMono q →
    ∀ᶠ e : ι → ℕ in w, c (e ∘ p) ↔ c (e ∘ q)

theorem exists_good (ι : Type) [LinearOrder ι] : ∃ w : Ultrafilter (ι → ℕ), Good w := by
  classical
  choose e he hh using thin
  let I := Finset ι × Finset Color
  let z := Ultrafilter.of (atTop : Filter I)
  let f := fun i : I => e i.2 ∘ number i.1
  refine ⟨z.map f, ?_, ?_⟩
  · intro i j hij
    have h : ∀ᶠ k : I in z, (({i, j}, ∅) : I) ≤ k :=
      (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
    exact h.mono fun k hk => he _ (inc (hk.1 (by simp)) (hk.1 (by simp)) hij)
  intro n c p q hp hq
  let S := Finset.univ.image p ∪ Finset.univ.image q
  have h : ∀ᶠ k : I in z, ((S, {⟨n, c⟩}) : I) ≤ k :=
    (eventually_ge_atTop _).filter_mono (Ultrafilter.of_le _)
  apply h.mono
  intro k hk
  have h₁ (i) : p i ∈ k.1 := hk.1 (Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  have h₂ (i) : q i ∈ k.1 := hk.1 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
  exact hh _ ⟨n, c⟩ (hk.2 (Finset.mem_singleton_self _)) (number k.1 ∘ p) (number k.1 ∘ q)
    (fun _ _ h => inc (h₁ _) (h₁ _) (hp h)) (fun _ _ h => inc (h₂ _) (h₂ _) (hq h))

theorem Good.same [Finite δ] (h : Good w) (c : (δ → ℕ) → Prop) {p q : δ → ι}
    (hp : StrictMono p) (hq : StrictMono q) :
    ∀ᶠ e : ι → ℕ in w, c (e ∘ p) ↔ c (e ∘ q) := by
  let := Fintype.ofFinite δ
  let d := Fintype.orderIsoFinOfCardEq δ rfl
  have hh := h.homo _ (fun x => c (x ∘ d.symm)) _ _
    (hp.comp d.strictMono) (hq.comp d.strictMono)
  simpa only [Function.comp_assoc, show (⇑d ∘ ⇑d.symm) = id from funext d.apply_symm_apply, Function.comp_id] using hh

theorem Good.strict [Finite δ] (h : Good w) {p : δ → ι} (hp : StrictMono p) :
    ∀ᶠ e : ι → ℕ in w, StrictMono (e ∘ p) := by
  have hh : ∀ᶠ e : ι → ℕ in w, ∀ i j : δ, i < j → e (p i) < e (p j) := by
    apply eventually_all.mpr
    intro i
    apply eventually_all.mpr
    intro j
    by_cases he : i < j
    · exact (h.inc (hp he)).mono fun _ he _ => he
    exact Eventually.of_forall fun _ h' => (he h').elim
  exact hh.mono fun _ h _ _ => h _ _

end Thin

end

/-! ## Stretching an arbitrary sequence

The rule for transferring information is stated for projections of
the entire array. It works for parameters in any subset of the base.
-/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω α β : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {S : Set Ω}
    {b : Pack Ω}
variable {M : Home L Ω} {B C : Pack Ω} {r : ℕ} {I J K : Type} [LinearOrder I] [LinearOrder J]
    [LinearOrder K]

namespace Home

structure Stretch (M : Home L Ω) (C : Pack Ω) (X : ℕ → α → Ω)
    (Y : I → α → Ω) (w : Ultrafilter (I → ℕ)) : Prop where
  thin : Thin.Good w
  lim : TypeLimit L w (fun e => Sum.elim (Subtype.val : ↥(M.dom ∪ (C : Set Ω)) → Ω)
    (Function.uncurry (X ∘ e))) (Sum.elim Subtype.val (Function.uncurry Y))

variable {X : ℕ → α → Ω} {Y : I → α → Ω} {w : Ultrafilter (I → ℕ)}

theorem stretch (M : Home L Ω) (C : Pack Ω) [Countable α] (X : ℕ → α → Ω)
    (I : Type) [LinearOrder I] [Countable I] :
    ∃ Y w, M.Stretch (I := I) C X Y w := by
  obtain ⟨w, hw⟩ := Thin.exists_good I
  obtain ⟨p, hp⟩ := M.limit C w fun e => Function.uncurry (X ∘ e)
  exact ⟨Function.curry p, w, hw, hp Subtype.val fun i => i.property⟩

theorem Stretch.indisc (h : M.Stretch C X Y w) :
    Indisc L (M.dom ∪ (C : Set Ω)) Y := by
  intro δ _ _ p q hp hq
  let s : ↥(M.dom ∪ (C : Set Ω)) → Ω := Subtype.val
  intro φ
  let color (f : δ → ℕ) := φ.Realize (Sum.elim s (Function.uncurry (X ∘ f)))
  exact (h.lim.elim id (Prod.map p id) φ).trans
    ((eventually_congr (h.thin.same color hp hq)).trans
      (h.lim.elim id (Prod.map q id) φ).symm)

theorem Stretch.transfer (h : M.Stretch C X Y w) (hs : S ⊆ M.dom ∪ (C : Set Ω))
    (p : β → I × α) (x : β → Ω)
    (he : ∀ᶠ e : I → ℕ in w, SameAt L S x (Function.uncurry (X ∘ e) ∘ p)) :
    SameAt L S x (Function.uncurry Y ∘ p) :=
  TypeLimit.eq (TypeLimit.const _) (h.lim.elim (Set.inclusion hs) p) he

theorem Stretch.single [Countable α] (h : M.Stretch C X Y w)
    {x : α → Ω} (he : ∀ i, SameAt L (M.dom ∪ (C : Set Ω)) x (X i)) (j : I) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f C ∧ f ∘ x = Y j :=
  M.move (h.transfer Set.Subset.rfl (fun i => (j, i)) x
    (Eventually.of_forall fun e => he (e j)))

theorem Stretch.row [Countable J] (h : M.Stretch C X Y w)
    (hb : B ≤ C) (e : β → α) [Countable β]
    (he : Indisc L (M.dom ∪ (B : Set Ω)) (fun i => X i ∘ e)) {p : J → ℕ} (hp : StrictMono p)
    {q : J → I} (hq : StrictMono q) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f B ∧ ∀ i, f ∘ X (p i) ∘ e = Y (q i) ∘ e := by
  have hs : M.dom ∪ (B : Set Ω) ⊆ M.dom ∪ (C : Set Ω) :=
    Set.union_subset_union_right _ hb
  have hh : SameAt L (M.dom ∪ (B : Set Ω))
      (Function.uncurry (fun i => X (p i) ∘ e)) (Function.uncurry (fun i => Y (q i) ∘ e)) := by
    apply SameAt.uncurry
    intro b hb' F
    let r : ↥F → J := Subtype.val
    have hr : StrictMono r := fun _ _ h => h
    let g : ↥F × β → I × α := Prod.map (q ∘ r) e
    have ht := h.transfer hs g (Function.uncurry (fun j => X (p (r j)) ∘ e))
      ((h.thin.strict (hq.comp hr)).mono fun _ hf => he _ _ (hp.comp hr) hf)
    obtain ⟨f, hf, hfb, eq⟩ := M.move ht
    exact ⟨f, (hf.union hfb).mono hb', fun i hi => funext fun j => congrFun eq (⟨i, hi⟩, j)⟩
  obtain ⟨f, hf, hb, eq⟩ := M.move hh
  exact ⟨f, hf, hb, fun i => funext fun j => congrFun eq (i, j)⟩

end Home

end

/-! ## Limits with coordinates and constants -/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω α β γ ι : Type} [L.Structure Ω] {S T : Set Ω}
variable {D : Pack Ω} {x y : α → Ω} {w : Ultrafilter ι} {X Y : ι → α → Ω} {p q : β → Ω}
    {Z : ℕ → α → Ω}

theorem TypeLimit.finite {D : Finset (L.Formula α)} (h : TypeLimit L w X x) :
    ∀ᶠ i in w, ∀ φ ∈ D, φ.Realize (X i) ↔ φ.Realize x := by
  apply (Set.Finite.eventually_all (I := (D : Set (L.Formula α))) D.finite_toSet).mpr
  intro φ _
  by_cases he : φ.Realize x
  · exact ((h φ).mp he).mono fun _ hi => iff_of_true hi he
  exact (Ultrafilter.eventually_not.mpr (mt (h φ).mpr he)).mono fun _ hi => iff_of_false hi he

namespace LimOver

theorem comp (h : LimOver L S w X x) (e : β → α) :
    LimOver L S w (fun i => X i ∘ e) (x ∘ e) := TypeLimit.elim h e id

theorem pair (h : LimOver L S w X x) (l : β → α) (r : γ → α) :
    LimOver L S w (fun i => Sum.elim (X i ∘ l) (X i ∘ r)) (Sum.elim (x ∘ l) (x ∘ r)) := by
  simpa only [comp_elim] using h.comp (Sum.elim l r)

theorem right (h : LimOver L S w X x) (ht : T ⊆ S) (hp : ∀ i, p i ∈ S) :
    LimOver L T w (fun i => Sum.elim (X i) p) (Sum.elim x p) := by
  let e : (α ⊕ β) ⊕ ↥T → α ⊕ ↥S :=
    Sum.elim (Sum.elim Sum.inl (fun i => .inr ⟨p i, hp i⟩)) (Sum.inr ∘ Set.inclusion ht)
  have he (x : α → Ω) : Sum.elim x (Subtype.val : ↥S → Ω) ∘ e =
      Sum.elim (Sum.elim x p) (Subtype.val : ↥T → Ω) := by
    funext i; rcases i with (i | i) | i <;> rfl
  simpa only [he, LimOver] using TypeLimit.comp h e

theorem swap (h : LimOver L S w X x) :
    TypeLimit L w (fun i => Sum.elim (Subtype.val : ↥S → Ω) (X i))
      (Sum.elim Subtype.val x) := by
  have e (x) : Sum.elim x (Subtype.val : ↥S → Ω) ∘ (Sum.swap : ↥S ⊕ α → α ⊕ ↥S) =
      Sum.elim Subtype.val x := by funext i; cases i <;> rfl
  simpa only [e] using TypeLimit.comp h Sum.swap

theorem transfer (h : LimOver L S w X x) (h' : LimOver L S w Y y)
    (he : ∀ᶠ i in w, SameAt L S (X i) (Y i)) : SameAt L S x y :=
  TypeLimit.eq h.swap h'.swap he

theorem same_of (h : LimOver L S w X x) (he : ∀ᶠ i in w, SameAt L S y (X i)) :
    SameAt L S y x :=
  TypeLimit.eq (TypeLimit.const _) h.swap he

theorem indisc {U : ι → ℕ → α → Ω}
    (h : LimOver L S w (fun i => Function.uncurry (U i)) (Function.uncurry Z))
    (he : ∀ᶠ i in w, Indisc L S (U i)) : Indisc L S Z := by
  intro δ _ _ p q hp hq
  exact (h.comp (Prod.map p id)).transfer (h.comp (Prod.map q id))
    (he.mono fun _ hi => hi _ _ hp hq)

end LimOver

end

/-! ## Chains of indiscernible pairs over the base model and a tuple

We need only the action on finite invariant partitions. This lets us
work directly with chains, without constructing elementary submodels
for the individual steps.
-/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a b c : Pack Ω}
    {M : Home L Ω} {C D : Pack Ω}

namespace Home

variable {r : ℕ}

def Orbit (M : Home L Ω) (C a b : Pack Ω) :=
  ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f C ∧ f • a = b

namespace Orbit

@[refl] theorem refl : M.Orbit C a a := ⟨_, Fix.refl L _, Fix.refl L _, Pack.act_refl _⟩
@[symm] theorem symm (h : M.Orbit C a b) : M.Orbit C b a := by
  obtain ⟨f, hf, hc, rfl⟩ := h
  exact ⟨f.symm, hf.symm, hc.symm, Pack.act_symm _ _⟩
@[trans] theorem trans (h : M.Orbit C a b) (h' : M.Orbit C b c) : M.Orbit C a c := by
  obtain ⟨f, hf, hc, rfl⟩ := h
  obtain ⟨g, hg, hd, rfl⟩ := h'
  exact ⟨_, hf.trans hg, hc.trans hd, Pack.act_trans _ _ _⟩

theorem mono (h : M.Orbit C a b) (hd : D ≤ C) : M.Orbit D a b := by
  obtain ⟨f, hf, hc, rfl⟩ := h
  exact ⟨f, hf, hc.le hd, rfl⟩
theorem low (h : M.Orbit C a b) (hr : Low L r a) : Low L r b := by
  obtain ⟨f, _, _, rfl⟩ := h
  exact hr.act _

end Orbit

inductive Linked (M : Home L Ω) (C : Pack Ω) : Pack Ω → Pack Ω → Prop
  | refl (a : Pack Ω) : Linked M C a a
  | step {α : Type} [Countable α] (X : ℕ → α → Ω) (h : Indisc L (M.dom ∪ (C : Set Ω)) X) :
      Linked M C (Pack.of (X 0)) (Pack.of (X 1))
  | rev {a b : Pack Ω} : Linked M C a b → Linked M C b a
  | chain {a b c : Pack Ω} : Linked M C a b → Linked M C b c → Linked M C a c

namespace Linked
@[symm] theorem symm (h : M.Linked C a b) : M.Linked C b a := .rev h
@[trans] theorem trans (h : M.Linked C a b) (g : M.Linked C b c) : M.Linked C a c := .chain h g

theorem orbit (h : M.Linked C a b) : M.Orbit C a b := by
  induction h with
  | refl => exact .refl
  | step X h =>
    obtain ⟨f, hf, hc, he⟩ := h.shift Nat.succ (fun _ _ => Nat.succ_lt_succ)
    exact ⟨f, hf, hc, by rw [Pack.act_of, he]⟩
  | rev _ ih => exact ih.symm
  | chain _ _ hi hj => exact hi.trans hj

theorem mono (h : M.Linked C a b) (hd : D ≤ C) : M.Linked D a b := by
  induction h with
  | refl => exact .refl _
  | step X h => exact .step X (h.mono (Set.union_subset_union_right _ hd))
  | rev _ ih => exact ih.symm
  | chain _ _ hi hj => exact hi.trans hj

theorem act (h : M.Linked C a b) (hf : Fix f M.dom) :
    M.Linked (f • C) (f • a) (f • b) := by
  induction h with
  | refl => exact .refl _
  | step X h =>
    rw [Pack.act_of, Pack.act_of]
    apply Linked.step (fun i => f ∘ X i)
    apply Indisc.of_shift
    intro e he
    obtain ⟨g, hg, hc, hh⟩ := h.shift e he
    exact ⟨_, (hf.symm.trans (hg.trans hf)).union (hc.conj f), fun i => by
      funext j
      simpa using congrArg f (congrFun (hh i) j)⟩
  | rev _ ih => exact ih.symm
  | chain _ _ hi hj => exact hi.trans hj

theorem fix (h : M.Linked C a b) (hf : Fix f M.dom) (hc : Fix f C) :
    M.Linked C (f • a) (f • b) := hc.act ▸ h.act hf

theorem pair [Countable α] {X : ℕ → α → Ω} (h : Indisc L (M.dom ∪ (C : Set Ω)) X)
    (i j : ℕ) : M.Linked C (Pack.of (X i)) (Pack.of (X j)) := by
  have hh (i j) (hi : i < j) : M.Linked C (Pack.of (X i)) (Pack.of (X j)) := by
    obtain ⟨f, hf, hc, he, he'⟩ := h.pair (Nat.zero_lt_one) hi
    have hm := (Linked.step X h).fix hf hc
    rwa [Pack.act_of, Pack.act_of, he, he'] at hm
  rcases lt_trichotomy i j with hi|rfl|hi
  · exact hh _ _ hi
  · exact .refl _
  exact (hh _ _ hi).symm

end Linked
end Home

end

/-! ## Changing coordinates and the base of an indiscernible sequence -/

section

open FirstOrder FirstOrder.Language Filter Cardinal

variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a b : Pack Ω}
variable {M : Home L Ω} {B C : Pack Ω} {n : ℕ} {I J K : Type} [LinearOrder I] [LinearOrder J]
    [LinearOrder K]

namespace Indisc
variable [Countable α] {X : ℕ → α → Ω}

theorem tail (h : Indisc L (M.dom ∪ (C : Set Ω)) X) (n : ℕ)
    (hb : ∀ x ∈ B, ∃ i < n, x ∈ Pack.of (X i)) :
    Indisc L (M.dom ∪ ((C ⊔ B : Pack Ω) : Set Ω)) (fun i => X (n + i)) := by
  apply Indisc.of_shift
  intro e he
  let p (i : ℕ) := if i < n then i else n + e (i-n)
  have hp : StrictMono p := by
    intro i j hij
    unfold p
    split_ifs with a b b
    · exact hij
    · omega
    · omega
    exact Nat.add_lt_add_left (he (show i-n < j-n by omega)) n
  obtain ⟨f, hf, hc, he'⟩ := h.shift _ hp
  have hB : Fix f B := by
    intro x hx
    obtain ⟨i, hi, hx⟩ := hb x hx
    have hh := he' i
    simp only [p, ite_eq_left hi] at hh
    exact Fix.of_comp hh _ hx
  exact ⟨f, hf.union (hc.sup hB), fun j => by simpa [p] using he' (n+j)⟩

theorem rotate (h : Indisc L (M.dom ∪ (C : Set Ω)) X) (hf : Fix f M.dom) :
    Indisc L (M.dom ∪ ((f • C : Pack Ω) : Set Ω)) (fun i => f ∘ X i) := by
  apply Indisc.of_shift
  intro e he
  obtain ⟨g, hg, hc, hh⟩ := h.shift e he
  exact ⟨_, (hf.symm.trans (hg.trans hf)).union (hc.conj f), fun i => by
    funext j
    simpa using congrArg f (congrFun (hh i) j)⟩

end Indisc

end

end
end VC
