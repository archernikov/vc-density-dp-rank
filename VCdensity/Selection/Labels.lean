module

public import VCdensity.Graph.Conclusion
public import VCdensity.Selection.Prediction

/-! # Finite avoidance and commutation with the labels -/

namespace VC
@[expose] public section

open Finset Filter
open FirstOrder FirstOrder.Language
open scoped BigOperators Classical

/-! ## A formula saying that the entire section is covered -/

section
variable {β γ : Type} {m k : ℕ}

variable {L : Language.{0, 0}}

variable {Ω : Type} [L.Structure Ω]

noncomputable def shield (φ : Relator L k β) (χ : L.Formula (Fin m ⊕ (Fin k ⊕ γ))) :
    L.Formula ((Fin m ⊕ Fin k) ⊕ (β ⊕ γ)) :=
  (Formula.iExs (Fin k) ((φ.relabel
    (Sum.elim (fun i => .inl (.inl (.inr i)))
      (Sum.elim (fun i => .inl (.inr (.inl i))) Sum.inr))) ⊓
    (χ.relabel (Sum.elim (fun i => .inl (.inl (.inl i)))
      (Sum.elim Sum.inr (fun i => .inl (.inr (.inr i)))))).not)).not

theorem test_shield (φ : Relator L k β) (χ : L.Formula (Fin m ⊕ (Fin k ⊕ γ)))
    (a : Fin m → Ω) (x : Fin k → Ω) (C : β → Ω) (D : γ → Ω) :
    Test (shield φ χ) (Sum.elim a x) (Sum.elim C D) ↔
    ∀ y, Edge φ C x y → Test χ a (Sum.elim y D) := by
  unfold Test shield Edge
  simp only [Formula.realize_not, Formula.realize_iExs, Formula.realize_inf,
    Formula.realize_relabel, not_exists, not_and, not_not]
  apply forall_congr'
  intro y
  apply imp_congr <;> apply iff_of_eq <;> congr 1 <;> funext i <;>
    rcases i with i|i|i <;> rfl

end

/-! ## From support on records to finite avoidance -/

section
variable {m n k : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {P : Port F N Ω}

namespace Slice
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]

variable {U : Ultrafilter (Space X)} {v : ∀ z : Space X, Fin m → N z.1.2} {x : Fin m → Ω}

omit [∀ (n : ℕ), Nonempty (X n)] in
theorem Solid.protect (h : Solid F U v) {Z : ∀ n, X n → Fin k → N n} {y : Fin k → Ω}
    (hh : Figure P U (fun z : Space X => Sum.elim (v z) (Z z.1.2 z.2)) (Sum.elim x y))
    (Y : Set (∀ n, X n)) : Protected P Z Y y x := by
  intro j φ C χ hall hy
  let D := P.put (Subtype.val : ↥P.M.dom → Ω)
  have hd : P.read D = Subtype.val := P.read_put fun i => i.property
  let E := fun z : Space X => ∀ b, Edge φ (C z.1.2) (Z z.1.2 z.2) b →
    Test χ (v z) (Sum.elim b (D z.1.2))
  have he : ∀ᶠ z in U, E z := by
    have hs := hh (shield φ χ) (fun n => Sum.elim (C n) (D n))
    rw [P.read_elim, hd, test_shield] at hs
    exact (hs.mp hall).mono fun z hz => (test_shield _ _ _ _ _ _).mp hz
  have hx : Figure P U v x := hh.comp Sum.inl
  obtain ⟨c, hc, hs⟩ := h.support hx he χ
  refine ⟨c, hc, fun t b hb => ?_⟩
  let b' := fun (i : Fin t) n => Sum.elim (Z n (b i n)) (D n)
  have h' (i) : ¬Test χ x (P.read (b' i)) := by
    unfold b'
    rw [P.read_elim, hd]
    exact hy _ (hb i)
  obtain ⟨i, hi⟩ := (hs t b').exists
  filter_upwards [hi] with n hn
  apply hn.trans
  apply pr_split
  rintro z ⟨he, hz⟩ i h
  exact h' i ((hz i).mp (he _ h))
end Slice

end

/-! ## The label type is approximated over all selected row parameters -/

section
variable {α β γ : Type} {n k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {P : Port F N Ω}

namespace Slice
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)]

variable {U : Ultrafilter (Space X)} {v : ∀ z : Space X, α → N z.1.2} {x : α → Ω}

omit [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] in
theorem Figure.pair {b : ∀ z : Space X, β → N z.1.2} {y : β → Ω}
    (h : Figure P U (fun z => Sum.elim (v z) (b z)) (Sum.elim x y))
    (φ : L.Formula (α ⊕ (β ⊕ γ))) (c : ∀ n, γ → N n) :
    Test φ x (Sum.elim y (P.read c)) ↔
      ∀ᶠ z in U, Test φ (v z) (Sum.elim (b z) (c z.1.2)) := by
  let r := (Equiv.sumAssoc α β γ).symm
  have he (M : Type) [L.Structure M] (x : α → M) (y : β → M) (z : γ → M) :
      Test (φ.relabel r) (Sum.elim x y) z ↔ Test φ x (Sum.elim y z) := by
    rw [Test, Formula.realize_relabel, Test]
    apply iff_of_eq
    congr 1
    funext i
    rcases i with i|i|i <;> rfl
  simpa only [he] using h (φ.relabel r) c

omit [∀ n, Nonempty (X n)] in
theorem Usual.labels [Countable α] {Z : ∀ n, X n → Fin k → N n}
    {Y : Set (∀ n, X n)} (h : Usual F U) (hy : Stock N Z Y)
    {a : ∀ (_ : ℕ) (n), α → N n} {y : Fin k → Ω}
    (hh : Figure P U (fun z => Sum.elim (a z.1.1 z.1.2) (Z z.1.2 z.2)) (Sum.elim x y)) :
    Approx L (P.M.dom ∪ (Pack.of x : Set Ω)) y (P.label Z '' Y) := by
  apply approx_joint
  intro γ _ φ c hc ht
  let b := P.put c
  have he : P.read b = c := P.read_put hc
  rw [← he] at ht ⊢
  have hv : ∀ᶠ z : Space X in U,
      Test φ (a z.1.1 z.1.2) (Sum.elim (Z z.1.2 z.2) (b z.1.2)) :=
    (Figure.pair (v := fun z => a z.1.1 z.1.2) (b := fun z => Z z.1.2 z.2) hh φ b).mp ht
  obtain ⟨ε, hε, h'⟩ := h _ hv
  let r : α ⊕ (Fin k ⊕ γ) → Fin k ⊕ (α ⊕ γ) :=
    Sum.elim (Sum.inr ∘ Sum.inl) (Sum.elim Sum.inl (Sum.inr ∘ Sum.inr))
  have hr (n : ℕ) (y : Fin k → N n) (i : ℕ) :
      Test (φ.relabel r) y (Sum.elim (a i n) (b n)) ↔
      Test φ (a i n) (Sum.elim y (b n)) := by
    rw [Test, Formula.realize_relabel, Test]
    apply iff_of_eq
    congr 1
    funext j
    rcases j with j|j|j <;> rfl
  obtain ⟨t, f, hf, hh'⟩ := hy.2 (φ.relabel r) (half_pos hε)
  have he' : ∀ᶠ i in F, ∃ j : Fin t, ∀ᶠ n in F,
      Test φ (a i n) (Sum.elim (Z n (f j n)) (b n)) := by
    filter_upwards [twice.mp h'] with i hi
    apply Ultrafilter.eventually_exists_iff.mp
    filter_upwards [hi] with n hn
    specialize hh' n (Sum.elim (a i n) (b n))
    simp only [hr] at hh'
    exact hh' ((half_lt_self hε).trans_le hn)
  obtain ⟨j, hj⟩ := Ultrafilter.eventually_exists_iff.mp he'
  refine ⟨_, ⟨f j, hf j, rfl⟩, ?_⟩
  have hx : Figure P U (fun z => a z.1.1 z.1.2) x := hh.comp Sum.inl
  unfold Port.label
  rw [← P.read_elim, hx, h.project (fun i n =>
    Test φ (a i n) (Sum.elim (Z n (f j n)) (b n)))]
  exact hj
end Slice

end

/-! ## A test at the selected tuple excluded at every approximation -/

section
variable {α β γ : Type} {m n : ℕ}

variable {L : Language.{0, 0}} {F : Ultrafilter ℕ}

variable {Ω : Type} [L.Structure Ω]

theorem Approx.dependent {M : Home L Ω} [Countable α] [Countable β] [Countable γ]
    {x : β → Ω} {y : α → Ω} {Y : Set (α → Ω)}
    (h : Approx L M.dom y Y) {A : Pack Ω} (ha : M.In A) (hY : ∀ z ∈ Y, ∀ i, z i ∈ A)
    (g : γ → α) (φ : L.Formula (β ⊕ γ))
    (hh : Test φ x (y ∘ g)) (hn : ∀ z ∈ Y, ¬Test φ x (z ∘ g)) :
    ¬M.Free (Pack.of (y ∘ g)) (Pack.of x) := by
  intro hf
  obtain ⟨f, hf, hf', hx⟩ := hf.co A ha
  let ψ := φ.relabel (Sum.elim Sum.inr (Sum.inl ∘ g))
  have he (z : α → Ω) : Test ψ z (f ∘ x) ↔ Test φ (f ∘ x) (z ∘ g) := by
    rw [Test, Formula.realize_relabel, Test]
    apply iff_of_eq
    congr 1
    funext i
    cases i <;> rfl
  have ht := (test_act (φ := φ) f).mpr hh
  rw [show f ∘ (y ∘ g) = y ∘ g from hf'.comp] at ht
  obtain ⟨z, hz, h'⟩ := h.test (b := f ∘ x) (fun j => hx ⟨x j, ⟨j, rfl⟩, rfl⟩) ((he _).mpr ht)
  apply hn z hz
  rw [← test_act f, show f ∘ (z ∘ g) = z ∘ g from funext fun i => hf _ (hY z hz (g i))]
  exact (he _).mp h'

namespace Slice
variable {X : ℕ → Type} [∀ n, Fintype (X n)] {U : Ultrafilter (Space X)}

theorem Usual.error (h : Usual F U) (hf : F.toFilter ≤ atTop) {E : Space X → Prop}
    (he : ∀ i n, pr (fun y : X n => E ⟨(i, n), y⟩) ≤ 1 / ((n:ℝ)+1)) : ∀ᶠ z in U, ¬E z := by
  apply h.avoid
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  refine Eventually.of_forall fun i => ?_
  filter_upwards [(eventually_ge_atTop m).filter_mono hf] with n hn
  exact lt_of_le_of_lt (he i n) (lt_of_le_of_lt
    (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hn 1)) hm)

end Slice

end

/-! ## Commutation with the type of the labels -/

section
variable {α β γ : Type} {d k : ℕ}

variable {L : Language.{0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {A : Pack Ω} {M : Home L Ω} {I : ℕ → α → Ω} {Y : Set (Fin k → Ω)} {x : β → Ω}
    {y : Fin k → Ω}

variable {w : Ultrafilter ℕ}

variable [Nonempty Ω] [Countable α] [Countable β]

theorem Predicts.approx (hp : Predicts M w I x) (hx : M.Free (Pack.of x) (Pack.of y))
    (hw : w.toFilter ≤ atTop) (hI : M.In (arr I)) (hm : Movable L A I)
    (ht : Tame L (Pack.of (I 0))) (hY : Limited L Y)
    (hA : M.In A) (ha : ∀ y ∈ Y, ∀ j, y j ∈ A) (hy : Approx L M.dom y Y) :
    Approx L (M.dom ∪ (Pack.of x : Set Ω)) y Y := by
  apply approx_joint
  intro γ _ φ c hc he
  obtain ⟨δ, _, η, d, hd, h⟩ := hp.single φ hc
  have hc' : M.In (Pack.of c) := by rintro _ ⟨i, rfl⟩; exact hc i
  have hd' : M.In (Pack.of d) := by rintro _ ⟨i, rfl⟩; exact hd i
  obtain ⟨f, hf, hx', hy'⟩ := hx.co _ (hI.sup (hc'.sup hd'))
  have hg : ∀ i, f ∘ I i = I i := fun i => (hf.left.le (le_arr _ i)).comp
  have hx'' : f ∘ x = x := hx'.comp
  have h₁ : f ∘ c = c := hf.right.left.comp
  have h₂ : f ∘ d = d := hf.right.right.comp
  have he' := (test_act (φ := φ) f).mpr he
  rw [hx'', comp_elim, h₁] at he'
  have h₃ : ∀ᶠ i in w, Test η (I i) (Sum.elim y d) := by
    filter_upwards [(h (f ∘ y) (fun i => hy' ⟨y i, ⟨i, rfl⟩, rfl⟩)).mp he'] with i hi
    rw [← test_act f, hg, comp_elim, h₂]
    exact hi
  by_contra! hn
  have hb (z) (hz : z ∈ Y) : ∀ᶠ i in w, ¬ Test η (I i) (Sum.elim z d) :=
    Ultrafilter.eventually_not.mpr (mt (h z (fun j => hA (ha _ hz j))).mpr (hn z hz))
  obtain ⟨i, hi, hi'⟩ := (h₃.and (hm.uniform ht hY ha hw η d hb)).exists
  obtain ⟨z, hz, he'⟩ := hy.at_parameter η (fun j => hI (le_arr I i ⟨j, rfl⟩)) hd hi
  exact hi' _ hz he'

theorem Predicts.commute (hp : Predicts M w I x) (hx : M.Inv (Pack.of x))
    (hw : w.toFilter ≤ atTop) (hI : M.In (arr I)) (hm : Movable L A I)
    (ht : Tame L (Pack.of (I 0))) (hY : Limited L Y)
    (hA : M.In A) (ha : ∀ y ∈ Y, ∀ j, y j ∈ A) (hy : Approx L M.dom y Y) :
    M.Distant (Pack.of x) (Pack.of y) := by
  obtain ⟨f, hf, hf'⟩ := hx.draw (Pack.of y)
  refine ⟨f, hf, hf', ?_⟩
  rw [Pack.act_of] at hf' ⊢
  have h : Predicts M w I (f ∘ x) := hp.act hf
  exact ((Predicts.approx h hf' hw hI hm ht hY hA ha hy).free hA ha).co

end

end
end VC
