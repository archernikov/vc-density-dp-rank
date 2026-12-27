module

public import VCdensity.Types.Indiscernible

/-! # Lifting pairs and paths through deletion fibers -/

namespace VC
@[expose] public section

open FirstOrder FirstOrder.Language Filter Cardinal

/-! ## Finite tests for an indiscernible pair

The tests are directed. A common earlier neighbor suffices for a
two-step chain, so symmetry of a single test is unnecessary.
-/

section
variable {L : Language.{0, 0}} {Ω α β ι : Type} [L.Structure Ω] {f : Ω ≃[L] Ω} {S T : Set Ω}
variable {M : Home L Ω} {C D : Pack Ω} {x y : α → Ω} {w : Ultrafilter ι} {X Y : ι → α → Ω}
    {q : β → Ω} {Z : ℕ → α → Ω}

def Step (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω] (S : Set Ω) (x y : α → Ω) :=
  ∃ X : ℕ → α → Ω, Indisc L S X ∧ X 0 = x ∧ X 1 = y

abbrev Tests (L : Language.{0, 0}) {Ω : Type} (S : Set Ω) (α : Type) :=
  Finset (L.Formula ((α ⊕ α) ⊕ ↥S))

def Near (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω] (S : Set Ω)
    (F : Tests L S α) (x y : α → Ω) : Prop :=
  ∃ X : ℕ → α → Ω, Indisc L S X ∧
    ∀ φ ∈ F, Test φ (Sum.elim x y) Subtype.val ↔ Test φ (Sum.elim (X 0) (X 1)) Subtype.val

namespace Near
variable {F : Tests L S α}

theorem of_step (h : Step L S x y) (F : Tests L S α) : Near L S F x y := by
  obtain ⟨X, hx, rfl, rfl⟩ := h
  exact ⟨X, hx, fun _ _ => Iff.rfl⟩

theorem mono (h : Near L S F x y) {G : Tests L S α} (hg : G ⊆ F) :
    Near L S G x y :=
  h.imp fun _ he => ⟨he.1, fun _ hi => he.2 _ (hg hi)⟩

theorem act (h : Near L S F x y) (hf : Fix f S) : Near L S F (f ∘ x) (f ∘ y) := by
  obtain ⟨X, hx, hh⟩ := h
  refine ⟨X, hx, fun φ he => ?_⟩
  have eq := (Same.swap (SameAt.move hf (Sum.elim x y))) φ
  rw [comp_elim] at eq
  exact eq.symm.trans (hh _ he)

theorem limit [Countable α] {F : ι → Tests L (M.dom ∪ (C : Set Ω)) α}
    (hl : LimOver L (M.dom ∪ (C : Set Ω)) w (fun i => Sum.elim (X i) (Y i)) (Sum.elim x y))
    (hn : ∀ i, Near L (M.dom ∪ (C : Set Ω)) (F i) (X i) (Y i))
    (hf : ∀ φ, ∀ᶠ i in w, φ ∈ F i) :
    Step L (M.dom ∪ (C : Set Ω)) x y := by
  choose U hu hh using hn
  obtain ⟨q, hq⟩ := M.lim w (fun i => Function.uncurry (U i)) C
  let Z := Function.curry q
  have hz : Indisc L (M.dom ∪ (C : Set Ω)) Z :=
    LimOver.indisc (U := U) hq (Eventually.of_forall hu)
  have ht := hq.pair (fun i => (0, i)) (fun i => (1, i))
  have he : SameAt L (M.dom ∪ (C : Set Ω)) (Sum.elim (Z 0) (Z 1)) (Sum.elim x y) := by
    apply Same.swap
    intro φ
    exact (ht φ).trans ((eventually_congr ((hf φ).mono fun i hi => (hh i φ hi).symm)).trans
      (hl φ).symm)
  obtain ⟨f, hf, hc, eq⟩ := M.move he
  have hi : Indisc L (M.dom ∪ (C : Set Ω)) (fun i => f ∘ Z i) := by
    have h' : Indisc L (M.dom ∪ ((f • C : Pack Ω) : Set Ω)) (fun i => f ∘ Z i) :=
      Indisc.rotate hz hf
    rw [hc.act] at h'
    exact @h'
  exact ⟨_, hi, funext fun i => congrFun eq (.inl i), funext fun i => congrFun eq (.inr i)⟩

theorem thick [Countable α] (M : Home L Ω) (C : Pack Ω)
    (F : Tests L (M.dom ∪ (C : Set Ω)) α) (Z : ℕ → α → Ω) :
    ∃ i j, i < j ∧ Near L (M.dom ∪ (C : Set Ω)) F (Z i) (Z j) := by
  let T := M.dom ∪ (C : Set Ω)
  obtain ⟨Y, w, hy⟩ := M.stretch C Z ℕ
  have hl : LimOver L T w (fun e => Function.uncurry (Z ∘ e)) (Function.uncurry Y) := by
    have eq (q : ℕ × α → Ω) : Sum.elim (Subtype.val : ↥T → Ω) q ∘ Sum.swap =
        Sum.elim q Subtype.val := by funext i; cases i <;> rfl
    simpa only [eq, T, LimOver] using hy.lim.comp Sum.swap
  have hh := TypeLimit.finite (D := F) (hl.pair (fun i => (0, i)) (fun i => (1, i)))
  obtain ⟨e, he, hf⟩ := ((hy.thin.inc Nat.zero_lt_one).and hh).exists
  exact ⟨_, _, he, Y, hy.indisc, hf⟩

end Near

end

/-! ## Bounded lists of centers for finite tests -/

section
variable {L : Language.{0, 0}} {Ω α β ι : Type} [L.Structure Ω] {S : Set Ω} {a : Pack Ω}
variable {M : Home L Ω} {C D : Pack Ω} {x y z : α → Ω} {w : Ultrafilter ι} {X Y : ι → α → Ω}
    {p q : β → Ω} {Z : ℕ → α → Ω}

theorem Step.refl (L : Language.{0, 0}) [L.Structure Ω] (S : Set Ω) (x : α → Ω) :
    Step L S x x := by
  refine ⟨fun _ => x, ?_, rfl, rfl⟩
  intro δ _ _ p q _ _
  exact SameAt.refl

theorem Near.bound [Countable α] (M : Home L Ω) (C : Pack Ω)
    (F : Tests L (M.dom ∪ (C : Set Ω)) α) :
    ∃ n : ℕ, ∀ X : Fin n → α → Ω, ∃ i j, i < j ∧ Near L (M.dom ∪ (C : Set Ω)) F (X i) (X j) := by
  classical
  by_contra! hn
  choose U hu using hn
  let Y (n i : ℕ) := if h : i < n then U n ⟨i, h⟩ else U 1 0
  let w := Ultrafilter.of (atTop : Filter ℕ)
  obtain ⟨p, hp⟩ := M.lim w (fun n => Function.uncurry (Y n)) C
  obtain ⟨i, j, hij, Z, hz, he⟩ := Near.thick M C F (Function.curry p)
  have hh := TypeLimit.finite (D := F) (hp.pair (fun a => (i, a)) (fun a => (j, a)))
  obtain ⟨n, hj, hh'⟩ := (((eventually_gt_atTop j).filter_mono (Ultrafilter.of_le _)).and hh).exists
  have he' : Near L (M.dom ∪ (C : Set Ω)) F (Y n i) (Y n j) :=
    ⟨Z, hz, fun φ hφ => (hh' φ hφ).trans (he φ hφ)⟩
  rw [show Y n i = U n ⟨i, hij.trans hj⟩ from dite_eq_left (hij.trans hj), show Y n j = U n ⟨j, hj⟩ from dite_eq_left hj] at he'
  exact hu n _ _ hij he'

theorem centers {n : ℕ} {R : α → α → Prop}
    (h : ∀ X : Fin n → α, ∃ i j, i < j ∧ R (X i) (X j)) (Y : Set α) :
    ∃ s : Finset α, s.card ≤ n ∧ (s : Set α) ⊆ Y ∧ ∀ y ∈ Y, ∃ z ∈ s, R z y := by
  classical
  by_contra hn
  have hb (s : Finset α) (hs : s.card ≤ n) (hy : (s : Set α) ⊆ Y) :
      ∃ y ∈ Y, ∀ z ∈ s, ¬R z y := by
    by_contra! hh
    exact hn ⟨s, hs, hy, hh⟩
  have aux (m : ℕ) (hm : m ≤ n) :
      ∃ X : Fin m → α, (∀ i, X i ∈ Y) ∧ ∀ i j, i < j → ¬R (X i) (X j) := by
    induction m with
    | zero => exact ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩
    | succ m ih =>
      obtain ⟨X, hX, hX'⟩ := ih (by omega)
      let s := Finset.univ.image X
      have hs : s.card ≤ n := Finset.card_image_le.trans (by simpa using Nat.le_of_succ_le hm)
      have hy : (s : Set α) ⊆ Y := by
        intro x hx
        obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
        exact hX _
      obtain ⟨x, hx, he⟩ := hb s hs hy
      refine ⟨Fin.snoc X x, ?_, ?_⟩
      · intro i
        cases i using Fin.lastCases
        · rw [Fin.snoc_last]; exact hx
        rw [Fin.snoc_castSucc]; exact hX _
      intro i j hij
      cases i using Fin.lastCases
      · exact (not_lt.mpr (Fin.le_last _) hij).elim
      rename_i i
      rw [Fin.snoc_castSucc]
      cases j using Fin.lastCases
      · rw [Fin.snoc_last]; exact he _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      rw [Fin.snoc_castSucc]; exact hX' _ _ hij
  obtain ⟨X, _, hX⟩ := aux n le_rfl
  obtain ⟨i, j, he, hij⟩ := h X
  exact hX i j he hij

theorem Near.global [Countable α] (M : Home L Ω) (C : Pack Ω)
    (F : Tests L (M.dom ∪ (C : Set Ω)) α) :
    ∃ s : Finset (α → Ω), ∀ x, ∃ z ∈ s, Near L (M.dom ∪ (C : Set Ω)) F z x := by
  obtain ⟨_, h⟩ := Near.bound M C F
  obtain ⟨s, _, _, hs⟩ := centers (R := Near L _ F) h Set.univ
  exact ⟨s, fun x => hs x trivial⟩

end

/-! ## Lifting an indiscernible pair with auxiliary coordinates

Color each entry by the finite set of centers available to copies of
the auxiliary tuple over it. A repeated color gives two finite tests
with one common center. Taking a limit gives genuine steps.
-/

section
variable {L : Language.{0, 0}} {Ω α β ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {S : Set Ω}
    {a u : Pack Ω}
variable {M : Home L Ω} {B C : Pack Ω} {x y z : α → Ω} {w : Ultrafilter ι} {X : ι → α → Ω}
    {p q : β → Ω}

namespace Step
variable [Countable α] [Countable β]

theorem match_test (h : Step L (M.dom ∪ (C : Set Ω)) x y) (p : β → Ω)
    (F : Tests L (M.dom ∪ (C : Set Ω)) β) :
    ∃ (f : Ω ≃[L] Ω) (z : β → Ω), Fix f M.dom ∧ Fix f C ∧ f ∘ x = y ∧
      Near L (M.dom ∪ (C : Set Ω)) F z p ∧ Near L (M.dom ∪ (C : Set Ω)) F z (f ∘ p) := by
  classical
  obtain ⟨X, hX, rfl, rfl⟩ := h
  obtain ⟨s, hs⟩ := Near.global M C F
  let col (i : ℕ) : Set ↥s := {z | ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f C ∧ f ∘ X 0 = X i ∧
    Near L (M.dom ∪ (C : Set Ω)) F z.val (f ∘ p)}
  have hc : ∃ i j, i < j ∧ col i = col j := by
    by_contra! hn
    apply not_injective_infinite_finite col
    intro i j eq
    exact le_antisymm (le_of_not_gt (fun e => hn j i e eq.symm)) (le_of_not_gt (fun e => hn i j e eq))
  obtain ⟨i, j, hij, eq⟩ := hc
  obtain ⟨f, hf, hb, hi, hj⟩ := Indisc.pair hX Nat.zero_lt_one hij
  obtain ⟨z, hz, he⟩ := hs (f ∘ p)
  have hmem : (⟨z, hz⟩ : ↥s) ∈ col j := eq ▸ (show (⟨z, hz⟩ : ↥s) ∈ col i from ⟨f, hf, hb, hi, he⟩)
  obtain ⟨g, hg, hg', eg, hg''⟩ := hmem
  have hh := (hf.union hb).symm
  refine ⟨f.symm.comp g, f.symm ∘ z, hg.trans hf.symm, hg'.trans hb.symm, ?_, ?_, hg''.act hh⟩
  · funext a
    exact (congrArg f.symm (congrFun (eg.trans hj.symm) a)).trans (f.symm_apply_apply _)
  simpa only [show f.symm ∘ f ∘ p = p from funext fun _ => f.symm_apply_apply _] using he.act hh

theorem lift (h : Step L (M.dom ∪ (C : Set Ω)) x y) (p : β → Ω) :
    ∃ (f : Ω ≃[L] Ω) (z : β → Ω), Fix f M.dom ∧ Fix f C ∧ f ∘ x = y ∧
      Step L (M.dom ∪ (C : Set Ω)) z p ∧ Step L (M.dom ∪ (C : Set Ω)) z (f ∘ p) := by
  classical
  let I := Tests L (M.dom ∪ (C : Set Ω)) β
  let w := Ultrafilter.of (atTop : Filter I)
  have hw : ∀ φ, ∀ᶠ F : I in w, φ ∈ F :=
    fun φ => ((eventually_ge_atTop ({φ} : I)).filter_mono (Ultrafilter.of_le _)).mono
      fun _ h => h (Finset.mem_singleton_self _)
  choose f z hf hc he hn hn' using h.match_test p
  let B := C ⊔ Pack.of p ⊔ Pack.of y
  let S := M.dom ∪ (C : Set Ω)
  have hs : S ⊆ M.dom ∪ (B : Set Ω) := Set.union_subset_union_right _ (le_sup_left.trans le_sup_left : C ≤ B)
  obtain ⟨q, hq⟩ := M.lim w (fun F => Sum.elim (z F) (f F ∘ p)) B
  let u := q ∘ Sum.inl
  let v := q ∘ Sum.inr
  have h₀ : Step L S u p := Near.limit
    ((hq.comp Sum.inl).right hs (fun i => .inr (.inl (.inr ⟨i, rfl⟩)))) hn hw
  have h₁ : Step L S u v := Near.limit ((hq.pair Sum.inl Sum.inr).mono hs) hn' hw
  have hh : SameAt L S (Sum.elim p x) (Sum.elim v y) := by
    apply ((hq.comp Sum.inr).right hs (fun i => .inr (.inr ⟨i, rfl⟩))).same_of
    apply Eventually.of_forall
    intro F
    have hh := SameAt.move ((hf F).union (hc F)) (Sum.elim p x)
    rw [comp_elim, he] at hh
    exact hh
  obtain ⟨g, hg, hg', eq⟩ := M.move hh
  have eq₀ : g ∘ p = v := funext fun i => congrFun eq (.inl i)
  exact ⟨g, u, hg, hg', funext fun i => congrFun eq (.inr i), h₀, eq₀.symm ▸ h₁⟩

theorem move (h : Step L (M.dom ∪ (C : Set Ω)) x y) (a : Pack Ω) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f C ∧ f ∘ x = y ∧ M.Linked C a (f • a) := by
  obtain ⟨f, z, hf, hc, eq, h₀, h₁⟩ := h.lift (Subtype.val : ↥a → Ω)
  have aux {x y : ↥a → Ω} (h : Step L (M.dom ∪ (C : Set Ω)) x y) :
      M.Linked C (Pack.of x) (Pack.of y) := by
    obtain ⟨X, hx, rfl, rfl⟩ := h
    exact .step _ hx
  have hh := (aux h₀).symm.trans (aux h₁)
  rw [← Pack.act_of, Pack.of_val] at hh
  exact ⟨f, hf, hc, eq, hh⟩

end Step

end

/-! ## Enlarging the base along a chain -/

section
variable {L : Language.{0, 0}} {Ω α : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a b c : Pack Ω}
    {M : Home L Ω} {C : Pack Ω}

namespace Home

variable {k : ℕ} {v : Pack Ω}

theorem free_shift {I : Type} [Countable I] [Countable α] {X : I → α → Ω} {e : I → I}
    (hv : M.Free v (C ⊔ arr X)) (hf : Fix f M.dom) (hc : Fix f C)
    (he : ∀ i, f ∘ X i = X (e i)) :
    ∃ g : Ω ≃[L] Ω, Fix g M.dom ∧ Fix g (C ⊔ v : Pack Ω) ∧ ∀ i, g ∘ X i = X (e i) := by
  have h' : M.Free v (f • (C ⊔ arr X)) := by
    rw [Pack.act_sup, hc.act, arr_act]
    exact hv.right (sup_le_sup le_rfl (arr_le fun i => by rw [he]; exact le_arr X _))
  obtain ⟨g, hg, hv', eg⟩ := hv.hold hf h'
  have hc' : Fix g C := fun x hx => (eg (show x ∈ C ⊔ arr X from Or.inl hx)).trans (hc _ hx)
  exact ⟨g, hg, hc'.sup hv', fun i => funext fun j =>
    (eg (show X i j ∈ C ⊔ arr X from Or.inr ⟨(i, j), rfl⟩)).trans (congrFun (he i) j)⟩

theorem Linked.pull (h : M.Linked (C ⊔ f • v) a b)
    (hf : Fix f M.dom) (hc : Fix f (C ⊔ a ⊔ b : Pack Ω)) : M.Linked (C ⊔ v) a b := by
  have h' := h.act hf.symm
  rwa [Pack.act_sup, (hc.symm.le (le_sup_of_le_left le_sup_left)).act, Pack.act_symm,
    (hc.symm.le (le_sup_of_le_left le_sup_right)).act, (hc.symm.le le_sup_right).act] at h'

theorem Linked.lift (h : M.Linked C a b) (hv : M.Free v (C ⊔ a ⊔ b)) :
    M.Linked (C ⊔ v) a b := by
  induction h generalizing v with
  | refl => exact .refl _
  | step X h =>
    obtain ⟨f, hf, hc, he⟩ := hv.extend (arr X)
    apply Linked.pull _ hf hc
    apply Linked.step X
    apply Indisc.of_shift
    intro e he'
    obtain ⟨g, hg, hb, eg⟩ := h.shift e he'
    obtain ⟨k, hk, hk', ek⟩ := free_shift
      (he.right (sup_le_sup (le_sup_of_le_left le_sup_left) le_rfl)) hg hb eg
    exact ⟨k, hk.union hk', ek⟩
  | rev _ ih =>
    rw [sup_right_comm] at hv
    exact (ih hv).symm
  | @chain a b c _ _ hi hj =>
    obtain ⟨f, hf, hc, he⟩ := hv.extend b
    apply Linked.pull _ hf hc
    apply (hi (he.right (sup_le_sup le_sup_left le_rfl))).trans
    exact hj (he.right (by
      rw [sup_right_comm C b c]
      exact sup_le_sup (sup_le_sup le_sup_left le_rfl) le_rfl))

end Home

end

/-! ## Enlarging the base of a single step -/

section
variable {L : Language.{0, 0}} {Ω α ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {a : Pack Ω}
variable {M : Home L Ω} {B C : Pack Ω} {x y z : α → Ω} {X : ι → α → Ω}

namespace Step
variable [Countable α]

theorem act (h : Step L (M.dom ∪ (C : Set Ω)) x y) (hf : Fix f M.dom) :
    Step L (M.dom ∪ ((f • C : Pack Ω) : Set Ω)) (f ∘ x) (f ∘ y) := by
  obtain ⟨X, hX, rfl, rfl⟩ := h
  exact ⟨_, Indisc.rotate hX hf, rfl, rfl⟩

theorem shared (h : Step L (M.dom ∪ (C : Set Ω)) x y)
    (hx : B ≤ Pack.of x) (hy : B ≤ Pack.of y) :
    Step L (M.dom ∪ ((C ⊔ B : Pack Ω) : Set Ω)) x y := by
  obtain ⟨X, hX, rfl, rfl⟩ := h
  refine ⟨X, Indisc.of_shift ?_, rfl, rfl⟩
  intro e he
  obtain ⟨f, hf, hc, eq⟩ := Indisc.shift hX e he
  refine ⟨f, hf.union (hc.sup ?_), eq⟩
  intro z hz
  obtain ⟨i, hi⟩ := Pack.mem_of.mp (hx hz)
  obtain ⟨j, hj⟩ := Pack.mem_of.mp (hy hz)
  have hpair {k l : ℕ} (hk : k < l) : X k i = X l j := by
    obtain ⟨g, _, _, h₀, h₁⟩ := Indisc.pair hX Nat.zero_lt_one hk
    exact (congrFun h₀ i).symm.trans ((congrArg g (hi.trans hj.symm)).trans (congrFun h₁ j))
  exact (congrArg f hi.symm).trans ((congrFun (eq 0) i).trans
    ((hpair (Nat.lt_succ_self _)).trans ((hpair (Nat.zero_lt_succ _)).symm.trans hi)))

theorem widen (h : Step L (M.dom ∪ (C : Set Ω)) x y)
    (ha : M.Free a (C ⊔ Pack.of x ⊔ Pack.of y)) :
    Step L (M.dom ∪ ((C ⊔ a : Pack Ω) : Set Ω)) x y := by
  obtain ⟨X, hX, rfl, rfl⟩ := h
  obtain ⟨f, hf, hc, he⟩ := ha.extend (arr X)
  have hh : Step L (M.dom ∪ ((C ⊔ f • a : Pack Ω) : Set Ω)) (X 0) (X 1) := by
    refine ⟨X, Indisc.of_shift ?_, rfl, rfl⟩
    intro e hen
    obtain ⟨g, hg, hg', eg⟩ := Indisc.shift hX e hen
    obtain ⟨k, hk, hk', ek⟩ := Home.free_shift
      (he.right (sup_le_sup (le_sup_of_le_left le_sup_left) le_rfl)) hg hg' eg
    exact ⟨k, hk.union hk', ek⟩
  have hi := hh.act hf.symm
  rwa [Pack.act_sup, (hc.symm.le (le_sup_of_le_left le_sup_left)).act, Pack.act_symm,
    (hc.symm.le (le_sup_of_le_left le_sup_right)).comp, (hc.symm.le le_sup_right).comp] at hi

theorem free (h : Step L M.dom x y) (ha : M.Free C (Pack.of x ⊔ Pack.of y)) :
    Step L (M.dom ∪ (C : Set Ω)) x y := by
  have hh : Step L (M.dom ∪ ((⊥ : Pack Ω) : Set Ω)) x y := by simpa using h
  simpa only [bot_sup_eq] using hh.widen (a := C) (by simpa using ha)

theorem image (h : Step L (M.dom ∪ (C : Set Ω)) x y) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f C ∧ f ∘ x = y := by
  obtain ⟨f, hf, hc, eq, _⟩ := h.move ⊥
  exact ⟨f, hf, hc, eq⟩

end Step

end

/-! ## Paths in deletion fibers -/

section
variable {L : Language.{0, 0}} {Ω α β ι : Type} [L.Structure Ω] {f g : Ω ≃[L] Ω} {S : Set Ω}
    {a b t : Pack Ω}

namespace Home
variable {M : Home L Ω} {C : Pack Ω} [Countable α] [Countable ι] {x y z : ι × α → Ω} {H : Finset ι}
open scoped Classical

def entry (x : ι × α → Ω) (i : ι) := Pack.of (x ∘ Prod.mk i)
def part (x : ι × α → Ω) (H : Finset ι) := H.sup (entry x)

omit [Countable ι] in
theorem part_act (f : Ω ≃[L] Ω) (x : ι × α → Ω) (H : Finset ι) :
    f • part x H = part (f ∘ x) H := by
  unfold part
  rw [act_sup_finset]
  exact Finset.sup_congr rfl fun i _ => by rw [entry, Pack.act_of]; rfl

omit [Countable ι] in
theorem part_mono {G : Finset ι} (h : H ⊆ G) : part x H ≤ part x G := Finset.sup_mono h
theorem part_le (x : ι × α → Ω) (H : Finset ι) : part x H ≤ Pack.of x :=
  Finset.sup_le fun _ _ => Pack.of_le.mpr fun _ => ⟨_, rfl⟩

theorem part_top [Fintype ι] (x : ι × α → Ω) : part x Finset.univ = Pack.of x := by
  apply le_antisymm (part_le _ _)
  apply Pack.of_le.mpr
  rintro ⟨i, j⟩
  exact (show entry x i ≤ part x Finset.univ from
    Finset.le_sup (f := entry x) (Finset.mem_univ i)) (show x (i, j) ∈ entry x i from ⟨j, rfl⟩)

def Share (x y : ι × α → Ω) (i : ι) : Prop := ∀ j, j ≠ i → ∀ a, x (j, a) = y (j, a)

omit [Countable ι] in
theorem Share.part_eq {i : ι} (h : Share x y i) (H : Finset ι) :
    part x (H.erase i) = part y (H.erase i) := by
  apply Finset.sup_congr rfl
  intro j hj
  unfold entry
  exact congrArg Pack.of (funext fun a => h j (Finset.mem_erase.mp hj).1 a)

inductive Path (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω] (S : Set Ω) (t : Pack Ω) :
    (ι × α → Ω) → (ι × α → Ω) → Prop
  | refl (x : ι × α → Ω) (hx : Pack.of x ≤ t) : Path L S t x x
  | edge {x y : ι × α → Ω} (i : ι) (hx : Pack.of x ≤ t) (hy : Pack.of y ≤ t)
      (hs : Share x y i) (he : Step L S x y ∨ Step L S y x) : Path L S t x y
  | trans {x y z : ι × α → Ω} : Path L S t x y → Path L S t y z → Path L S t x z

theorem step_aut {β : Type} [Countable β] {x y : β → Ω}
    (h : Step L M.dom x y ∨ Step L M.dom y x) (hf : M.Free C (Pack.of x ⊔ Pack.of y))
    (ha : a ≤ Pack.of x) (hb : a ≤ Pack.of y) (b : Pack Ω) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f (C ⊔ a : Pack Ω) ∧ f ∘ x = y ∧
      M.Linked (C ⊔ a) b (f • b) := by
  rcases h with h|h
  · exact ((h.free hf).shared ha hb).move b
  rw [sup_comm] at hf
  obtain ⟨f, hf, hc, eq, hl⟩ := ((h.free hf).shared hb ha).move b
  have hh := hl.symm.fix hf.symm hc.symm
  rw [Pack.act_symm] at hh
  exact ⟨_, hf.symm, hc.symm, funext fun i =>
    (congrArg f.symm (congrFun eq i).symm).trans (f.symm_apply_apply _), hh⟩

namespace Path

theorem ends (h : Path L S t x y) : Pack.of x ≤ t ∧ Pack.of y ≤ t := by
  induction h with
  | refl x hx => exact ⟨hx, hx⟩
  | edge _ hx hy => exact ⟨hx, hy⟩
  | trans _ _ hi hj => exact ⟨hi.1, hj.2⟩

theorem move (h : Path L M.dom t x y) (hc : M.Free C t) :
    ∃ f : Ω ≃[L] Ω, Fix f M.dom ∧ Fix f C ∧ f ∘ x = y := by
  induction h with
  | refl x hx => exact ⟨_, Fix.refl L _, Fix.refl L _, rfl⟩
  | edge i hx hy hs he =>
    obtain ⟨f, hf, hc, eq, _⟩ := step_aut he (hc.right (sup_le hx hy)) bot_le bot_le ⊥
    exact ⟨f, hf, hc.le le_sup_left, eq⟩
  | trans _ _ hi hj =>
    obtain ⟨f, hf, hb, ef⟩ := hi
    obtain ⟨g, hg, hc, eg⟩ := hj
    exact ⟨_, hf.trans hg, hb.trans hc, by rw [← eg, ← ef]; rfl⟩

end Path

end Home

end

end
end VC
