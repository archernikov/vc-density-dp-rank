module

public import VCdensity.Selection.Support

/-! # Deciding the type on the base model -/

namespace VC
@[expose] public section

open Finset Filter
open FirstOrder FirstOrder.Language
open scoped BigOperators Classical

/-! ## Turning a tuple of constants into a block of variables -/

section
variable {α β γ : Type} {m k r : ℕ}

variable {L : Language.{0, 0}}

variable {Ω : Type} [L.Structure Ω]

theorem joint_test {S : Set Ω} [Countable α] (x : α → Ω)
    (φ : L.Formula (β ⊕ ↥(S ∪ (Pack.of x : Set Ω)))) :
    ∃ (γ : Type) (_ : Finite γ) (c : γ → Ω) (ψ : L.Formula (α ⊕ (β ⊕ γ))),
      (∀ j, c j ∈ S) ∧ ∀ y, Test φ y Subtype.val ↔ Test ψ x (Sum.elim y c) := by
  obtain ⟨m, k, e, f, χ, hχ⟩ := test_finite φ
  let γ := {j : Fin k // (f j).val ∈ S}
  let c := fun j : γ => (f j.val).val
  have hg (i : Fin k) : ∃ a, Sum.elim x c a = (f i).val := by
    rcases (f i).property with h|⟨j, hj⟩
    · exact ⟨.inr ⟨i, h⟩, rfl⟩
    exact ⟨.inl j, hj⟩
  choose g hg using hg
  let r : Fin m ⊕ Fin k → α ⊕ (β ⊕ γ) :=
    Sum.elim (Sum.inr ∘ Sum.inl ∘ e) (Sum.map id Sum.inr ∘ g)
  refine ⟨γ, inferInstance, c, χ.relabel r, fun j => j.property, fun y => ?_⟩
  rw [hχ, Holds, Test, Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext i
  rcases i with i|i
  · rfl
  refine Eq.trans (hg i).symm ?_
  simp only [r, Function.comp_apply, Sum.elim_inr]
  cases g i <;> rfl

theorem approx_joint {S : Set Ω} [Countable α] {x : α → Ω} {y : β → Ω} {Y : Set (β → Ω)}
    (h : ∀ {γ : Type} [Finite γ] (φ : L.Formula (α ⊕ (β ⊕ γ))) (c : γ → Ω),
      (∀ i, c i ∈ S) → Test φ x (Sum.elim y c) → ∃ y' ∈ Y, Test φ x (Sum.elim y' c)) :
    Approx L (S ∪ (Pack.of x : Set Ω)) y Y := by
  intro φ hφ
  obtain ⟨γ, _, c, ψ, hc, he⟩ := joint_test x φ
  obtain ⟨y', hy, h'⟩ := h ψ c hc ((he _).mp hφ)
  exact ⟨y', hy, (he _).mpr h'⟩

end

/-! ## A local NIP test allowing a varying parameter from a bounded type -/

section
variable {α γ : Type} {m n d k r : ℕ}

variable {L : Language.{0, 0}} {F : Ultrafilter ℕ}

variable {Ω : Type} [L.Structure Ω]

variable {A : Pack Ω} {I : ℕ → α → Ω} {Y : Set (Fin k → Ω)} {y : Fin k → Ω}

def Limited (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω] (Y : Set (Fin k → Ω)) :=
  ∃ (q : Set (L.Formula (Fin k))) (d : ℕ),
    ¬Depth (L.completeTheory Ω) q (d+1) ∧ ∀ y ∈ Y, Realizes q y

def Movable (L : Language.{0, 0}) {Ω : Type} [L.Structure Ω]
    (A : Pack Ω) (I : ℕ → α → Ω) :=
  ∀ g : ℕ → ℕ, StrictMono g → ∃ f : Ω ≃[L] Ω, Fix f A ∧ ∀ i, f ∘ I i = I (g i)

theorem Tame.dual_pairs [Nonempty Ω] [Countable α] {u : α → Ω}
    (h : Tame L (Pack.of u)) (hY : Limited L Y) (φ : L.Formula (α ⊕ (Fin k ⊕ γ))) :
    ∃ n : ℕ, ∀ (F : Fin n → Ω ≃[L] Ω) (a : Fin n → Fin k → Ω), (∀ i, a i ∈ Y) →
      ¬∀ v : Fin n → Prop, ∃ c : γ → Ω, ∀ i, Test φ (F i ∘ u) (Sum.elim (a i) c) ↔ v i := by
  obtain ⟨q, d, hq, hy⟩ := hY
  obtain ⟨m, b, r, z, p, e, ψ, hp, hd, he⟩ := h.factor φ
  let R : Fin m ⊕ Fin b → Fin (m+k) ⊕ γ :=
    Sum.elim (Sum.inl ∘ Fin.castAdd k) (Sum.map (Fin.natAdd m) id ∘ e)
  let χ := ψ.relabel R
  have hr (f : Ω ≃[L] Ω) (a : Fin k → Ω) (c : γ → Ω) :
      Test χ (Fin.append (f ∘ z) a) c ↔ Test φ (f ∘ u) (Sum.elim a c) := by
    rw [he, Test, Formula.realize_relabel, Holds]
    apply iff_of_eq
    congr 1
    funext i
    rcases i with i|i
    · exact Fin.append_left _ _ _
    simp only [R, Function.comp_apply, Sum.elim_inr]
    cases e i <;> simp
  obtain ⟨j, g, θ, hθ⟩ := test_left_fin χ
  obtain ⟨n, hn⟩ := no_dualFull (tensor_bound hd hq) θ
  refine ⟨n, fun F a ha hv => hn (Theory.ModelType.of _ Ω)
    (fun i => Fin.append (F i ∘ z) (a i)) ⟨fun i =>
      realizes_tensor.mpr ⟨hp.act (F i), hy _ (ha i)⟩, fun v => ?_⟩⟩
  obtain ⟨c, hc⟩ := hv v
  exact ⟨c ∘ g, fun i => (hθ Ω _ c).symm.trans ((hr _ _ _).trans (hc i))⟩

end

/-! ## Eventual uniformity over the fixed set of labels -/

section
variable {α γ : Type} {n k r : ℕ}

variable {L : Language.{0, 0}} {F : Ultrafilter ℕ}

variable {Ω : Type} [L.Structure Ω]

variable {A : Pack Ω} {I : ℕ → α → Ω} {Y : Set (Fin k → Ω)} {y : Fin k → Ω}

variable {w : Ultrafilter ℕ}

theorem Movable.uniform [Nonempty Ω] [Countable α] (h : Movable L A I)
    (ht : Tame L (Pack.of (I 0))) (hY : Limited L Y) (ha : ∀ y ∈ Y, ∀ j, y j ∈ A)
    (hw : w.toFilter ≤ atTop) (φ : L.Formula (α ⊕ (Fin k ⊕ γ))) (c : γ → Ω)
    (hp : ∀ y ∈ Y, ∀ᶠ i in w, ¬Test φ (I i) (Sum.elim y c)) :
    ∀ᶠ i in w, ∀ y ∈ Y, ¬Test φ (I i) (Sum.elim y c) := by
  by_contra! he
  have pairs (l : ℕ) : ∃ (i j : ℕ) (a : Fin k → Ω), l < i ∧ i < j ∧ a ∈ Y ∧
      Test φ (I i) (Sum.elim a c) ∧ ¬ Test φ (I j) (Sum.elim a c) := by
    obtain ⟨i, hi, a, ha', ht'⟩ := (((eventually_gt_atTop l).filter_mono hw).and he).exists
    obtain ⟨j, hj, hj'⟩ := (((eventually_gt_atTop i).filter_mono hw).and (hp _ ha')).exists
    exact ⟨i, j, a, hi, hj, ha', ht', hj'⟩
  choose p q a h₁ h₂ h₃ h₄ h₅ using pairs
  let r : ℕ → ℕ := Nat.rec 0 fun _ i => q i
  obtain ⟨n, hn⟩ := ht.dual_pairs hY φ
  have shift (i : ℕ) : ∃ f : Ω ≃[L] Ω, f ∘ I 0 = I i := by
    obtain ⟨f, _, hf⟩ := h (fun j => i+j) (fun _ _ hij => Nat.add_lt_add_left hij _)
    exact ⟨f, hf 0⟩
  choose F hF using shift
  apply hn (fun i => F i.val) (fun i => a (r i.val)) (fun _ => h₃ _)
  intro v
  let b (i : ℕ) : Prop := ∃ hi : i < n, v ⟨i, hi⟩
  let g (i : ℕ) := if b i then p (r i) else q (r i)
  have hg : StrictMono g := by
    apply strictMono_nat_of_lt_succ
    intro i
    have hu : g i ≤ q (r i) := by unfold g; split; exact (h₂ _).le; exact le_rfl
    apply lt_of_le_of_lt hu
    change r (i+1) < g (i+1)
    unfold g; split; exact h₁ _; exact (h₁ _).trans (h₂ _)
  obtain ⟨f, hf, hf'⟩ := h g hg
  refine ⟨f.symm ∘ c, fun i => ?_⟩
  have eq : f.symm ∘ a (r i.val) = a (r i.val) :=
    funext fun j => hf.symm _ (ha _ (h₃ _) j)
  rw [hF, ← show f.symm ∘ Sum.elim (a (r i.val)) c =
      Sum.elim (a (r i.val)) (f.symm ∘ c) by rw [comp_elim, eq],
      ← test_pull, hf']
  have hb : b i.val ↔ v i := ⟨fun ⟨_, h⟩ => h, fun h => ⟨i.isLt, h⟩⟩
  unfold g
  split
  · exact iff_of_true (h₄ _) (hb.mp (by assumption))
  exact iff_of_false (h₅ _) (mt hb.mpr (by assumption))

end

/-! ## Representing decisions on the base by a limit along the sequence -/

section
variable {α β γ : Type} {d k r : ℕ}

variable {L : Language.{0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {M : Home L Ω} {I : ℕ → α → Ω} {Y : Set (Fin k → Ω)} {x : β → Ω} {y : Fin k → Ω}

variable {w : Ultrafilter ℕ}

def Predicts (M : Home L Ω) (w : Ultrafilter ℕ) (I : ℕ → α → Ω) (x : β → Ω) :=
  ∀ {γ : Type} [Countable γ] (φ : L.Formula (β ⊕ γ)), ∃ (δ : Type) (_ : Countable δ)
    (η : L.Formula (α ⊕ (γ ⊕ δ))) (c : δ → Ω), (∀ i, c i ∈ M.dom) ∧
    ∀ b : γ → Ω, (∀ i, b i ∈ M.dom) →
    (Test φ x b ↔ ∀ᶠ i in w, Test η (I i) (Sum.elim b c))

theorem Predicts.act {f : Ω ≃[L] Ω}
    (h : Predicts M w I x) (hf : Fix f M.dom) : Predicts M w I (f ∘ x) := by
  intro γ _ φ
  obtain ⟨δ, _, η, c, hc, he⟩ := h φ
  refine ⟨δ, inferInstance, η, c, hc, fun b hb => ?_⟩
  have eq : f.symm ∘ b = b := funext fun i => hf.symm _ (hb i)
  rw [test_pull, eq]
  exact he b hb

theorem Predicts.single (h : Predicts M w I x) [Finite γ]
    (φ : L.Formula (β ⊕ (Fin k ⊕ γ))) {c : γ → Ω} (hc : ∀ i, c i ∈ M.dom) :
    ∃ (δ : Type) (_ : Countable δ) (η : L.Formula (α ⊕ (Fin k ⊕ δ))) (d : δ → Ω),
      (∀ i, d i ∈ M.dom) ∧ ∀ y : Fin k → Ω, (∀ i, y i ∈ M.dom) →
      (Test φ x (Sum.elim y c) ↔ ∀ᶠ i in w, Test η (I i) (Sum.elim y d)) := by
  obtain ⟨δ, _, η, d, hd, he⟩ := h φ
  let r := Sum.map (id : α → α) (Equiv.sumAssoc (Fin k) γ δ)
  refine ⟨γ ⊕ δ, inferInstance, η.relabel r, Sum.elim c d,
    by rintro (i|i); exact hc i; exact hd i, fun z hz => ?_⟩
  rw [he _ (by rintro (i|i); exact hz i; exact hc i)]
  apply eventually_congr
  refine Eventually.of_forall fun i => ?_
  rw [Test, Test, Formula.realize_relabel]
  apply iff_of_eq
  congr 1
  funext j
  rcases j with j|((j|j)|j) <;> rfl

theorem LimOver.predicts {g : β → α} (h : LimOver L M.dom w (fun i => I i ∘ g) x) :
    Predicts M w I x := by
  intro γ _ φ
  refine ⟨Fin 0, inferInstance, φ.relabel (Sum.map g Sum.inl), Fin.elim0,
    fun i => i.elim0, fun b hb => ?_⟩
  rw [h.test φ hb]
  simp only [Test, Formula.realize_relabel, Sum.elim_comp_map, Sum.elim_comp_inl]

theorem Approx.at_parameter (h : Approx L M.dom y Y)
    (φ : L.Formula (α ⊕ (Fin k ⊕ γ))) {a : α → Ω} {c : γ → Ω}
    (ha : ∀ i, a i ∈ M.dom) (hc : ∀ i, c i ∈ M.dom) (hh : Test φ a (Sum.elim y c)) :
    ∃ z ∈ Y, Test φ a (Sum.elim z c) := by
  let r : α ⊕ (Fin k ⊕ γ) → Fin k ⊕ (α ⊕ γ) :=
    Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  have he (z) : Test (φ.relabel r) z (Sum.elim a c) ↔ Test φ a (Sum.elim z c) := by
    rw [Test, Formula.realize_relabel, Test]
    apply iff_of_eq
    congr 1
    funext i
    rcases i with i|i|i <;> rfl
  obtain ⟨z, hz, h'⟩ := h.test (b := Sum.elim a c)
    (by rintro (i|i); exact ha i; exact hc i) ((he _).mpr hh)
  exact ⟨_, hz, (he z).mp h'⟩

end

/-! ## One decision rule for all parameters, and finite satisfiability -/

section
variable {α β : Type} {m n d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {P : Port F N Ω}

namespace Slice
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]

variable {U : Ultrafilter (Space X)} {x : Fin m → Ω}

variable {p : Set (L.Formula (Fin m))} {A : Album T p} {W : ∀ (_ : ℕ) (n), X n → Obj p (N n)}
    {I : ∀ (_ : ℕ) (n), α → N n}

theorem Shows.predict (hw : Shows A W I)
    (h : Solid F U (draw W)) (hx : Figure P U (draw W) x) :
    Predicts P.M F (fun i => P.read (I i)) x := by
  intro β _ ψ
  obtain ⟨k, j, φ, hφ⟩ := test_left_fin ψ
  obtain ⟨ε, d, c, r, hε, hh⟩ := h.threshold hx φ
  obtain ⟨e, he⟩ := exists_nat_one_div_lt hε
  obtain ⟨g, hg⟩ := hw
  let η := classifier φ (g ∘ A.page φ (d+1) e) j r ε
  let t := fun n => Function.uncurry (fun i => c i n)
  refine ⟨_, inferInstance, η, P.read t, P.mem t, fun b hb => ?_⟩
  have h₀ := hh (fun n => P.put b n ∘ j)
  rw [hφ, ← P.read_put hb]
  refine (eventually_const (f := F.toFilter)).symm.trans (eventually_congr ?_)
  filter_upwards [h₀] with i hi
  rw [← P.read_elim, P.test]
  refine (eventually_const (f := F.toFilter)).symm.trans (eventually_congr ?_)
  filter_upwards [hi] with n hn
  exact (classify φ j r (W i n) (I i n) g (hg i n) (P.put b n)
    (fun l => c l n) he.le hn.1 hn.2).symm

theorem Shows.inv [Countable α] (hw : Shows A W I)
    (h : Usual F U) (hx : Figure P U (draw W) x) : P.M.Inv (Pack.of x) := by
  let a := arr (fun i => P.read (I i))
  have ha : P.M.In a := by
    rintro _ ⟨⟨i, j⟩, rfl⟩
    exact P.mem (I i) j
  apply Approx.inv (Y := {y | Pack.of y ≤ a}) _ ha (fun _ hy => Pack.of_le.mp hy)
  intro ψ hψ
  obtain ⟨k, j, φ, hφ⟩ := test_left_fin ψ
  let b := P.put ((Subtype.val : ↥P.M.dom → Ω) ∘ j)
  have hb : P.read b = Subtype.val ∘ j := P.read_put fun i => (j i).property
  have hp : Test φ x (P.read b) := by rw [hb]; exact (hφ _ _ _).mp hψ
  obtain ⟨c, hc, hh⟩ := h _ ((hx _ b).mp hp)
  obtain ⟨i, hi⟩ := (twice.mp hh).exists
  obtain ⟨e, he⟩ := exists_nat_one_div_lt hc
  obtain ⟨g, hg⟩ := hw
  let f (l : Fin (A.length φ 1 e)) n := I i n ∘ g (A.page φ 1 e l)
  have hit : ∀ᶠ n in F, ∃ l, Test φ (f l n) (b n) := by
    filter_upwards [hi] with n hn
    apply pr_positive
    have ht := A.bound φ 1 e (W i n) (fun _ => b n) (fun q => q 0)
    have hh' : |pr (fun l => Test φ (f l n) (b n)) -
        rate (fun z => Test φ (draw W z) (b z.1.2)) (i, n)| ≤ 1/((e:ℝ)+1) := by
      simp only [f, hg]
      exact ht
    linarith [(abs_le.mp hh').1]
  obtain ⟨l, hl⟩ := Ultrafilter.eventually_exists_iff.mp hit
  refine ⟨P.read (f l), Pack.of_le.mpr (fun j => le_arr (fun i => P.read (I i)) i
    ⟨g (A.page φ 1 e l) j, rfl⟩), (hφ _ _ _).mpr ?_⟩
  rw [← hb]
  exact (P.test _ _ _).mpr hl
end Slice

end

end
end VC
