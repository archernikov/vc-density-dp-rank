module

public import VCdensity.Selection.Avoidance
public import VCdensity.Selection.Labels

/-! # Combining all the choices -/

namespace VC
@[expose] public section

open Finset Filter
open FirstOrder FirstOrder.Language
open scoped BigOperators Classical

/-! ## The selected tuple and its separate marginals -/

section
variable {β ι : Type} {m n k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {s : ℕ}
    {p : Set (L.Formula (Fin m))} {φ : L.Formula (Fin m ⊕ Fin k)}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m}

variable [Fintype ι] {Ω : Type} [L.Structure Ω] {F : Ultrafilter ℕ}
namespace Samples
variable {S : Samples T p ψ θ ι}

open ArrayChoice Slice
variable {P : Port F S.N Ω} {A : Album T p} {x : Stream s} {u : ι × Piece ψ ≃ Fin k}
    {U : Ultrafilter (Space S.V)}

def rowsAt (S : Samples T p ψ θ ι) (x : Stream s) (i n : ℕ) := S.row n (diag (x n) i)

noncomputable def preview (P : Port F S.N Ω) (x : Stream s) (i : ℕ) :=
  P.read (S.rowsAt x i)

abbrev Items (θ : Fin s → Scheme L m) (k : ℕ) := Fin m ⊕ (Index θ ⊕ Fin k)

def assembly (S : Samples T p ψ θ ι) (u : ι × Piece ψ ≃ Fin k) (x : Stream s)
    (z : Space S.V) : Items θ k → S.N z.1.2 :=
  Sum.elim (draw (S.data x) z) (Sum.elim (S.rowsAt x z.1.1 z.1.2) (S.Z u z.1.2 z.2))

structure Cast (P : Port F S.N Ω) (u : ι × Piece ψ ≃ Fin k) (A : Album T p)
    (D : Pack Ω) (x : Stream s) (U : Ultrafilter (Space S.V))
    (a : Fin m → Ω) (R : Index θ → Ω) (y : Fin k → Ω) : Prop where
  sep : ArrayChoice.Separated x F
  mobile : Mobile P (S.panel A) D x
  solid : Solid F U (draw (S.data x))
  fig : Figure P U (S.assembly u x) (Sum.elim a (Sum.elim R y))

theorem cast_exists [Countable L.Symbols] (hr : ¬Depth T p r)
    {D : Pack Ω} (hD : P.M.In D) (u : ι × Piece ψ ≃ Fin k) :
    ∃ A x U a R y, Cast (S := S) P u A D x U a R y := by
  obtain ⟨A⟩ := album hr
  obtain ⟨x, U, hx, hm, hs⟩ := prepare hr A hD
  have hU := Solid.usual hs
  obtain ⟨z, hz⟩ := hU.figure P (S.assembly u x)
  let a := z ∘ Sum.inl
  let R := z ∘ Sum.inr ∘ Sum.inl
  let y := z ∘ Sum.inr ∘ Sum.inr
  have eq : z = Sum.elim a (Sum.elim R y) := by
    funext i; rcases i with i|i|i <;> rfl
  exact ⟨A, x, U, a, R, y, hx, hm, hs, eq ▸ hz⟩

namespace Cast
variable {D : Pack Ω} {a : Fin m → Ω} {R : Index θ → Ω} {y : Fin k → Ω} {Y : Set (∀ n, S.V n)}
    (h : Cast (S := S) P u A D x U a R y)
include h

theorem usual : Usual F U := Solid.usual h.solid

theorem obj : Figure P U (draw (S.data x)) a :=
  Figure.comp h.fig Sum.inl

theorem rows : Figure P U (fun z => S.rowsAt x z.1.1 z.1.2) R :=
  Figure.comp h.fig (Sum.inr ∘ Sum.inl)

theorem labels : Figure P U (fun z => S.Z u z.1.2 z.2) y :=
  Figure.comp h.fig (Sum.inr ∘ Sum.inr)

theorem row_lim : LimOver L P.M.dom F (preview P x) R :=
  Figure.fixed (a := S.rowsAt x) h.usual h.rows

theorem protects (Y : Set (∀ n, S.V n)) : Protected P (S.Z u) Y y a := by
  refine Solid.protect (P := P) (Z := S.Z u) (x := a) (y := y) h.solid ?_ Y
  intro β φ b
  simpa only [assembly, Sum.elim_comp_map, Function.comp_id, Sum.elim_comp_inr] using
    Figure.comp h.fig (Sum.map id Sum.inr) φ b

theorem approx (hy : Stock S.N (S.Z u) Y) :
    Approx L (P.M.dom ∪ (Pack.of R : Set Ω)) y (P.label (S.Z u) '' Y) := by
  apply h.usual.labels (a := S.rowsAt x) hy
  exact Figure.comp h.fig Sum.inr

theorem low [Ω ⊨ T] (hr : ¬Depth T p (r+1)) : Low L r (Pack.of a) := by
  have ha : Realizes p a := fun φ hφ =>
    (Figure.realize h.obj φ).mpr (Eventually.of_forall fun z => (S.data x z.1.1 z.1.2 z.2).property φ hφ)
  exact ha.low hr

theorem inv [Nonempty ι] [Countable L.Symbols] : P.M.Inv (Pack.of a) :=
  (S.exhibits A x).inv h.usual h.obj

theorem predicts [Nonempty ι] : Predicts P.M F (line P A x) a :=
  (S.exhibits A x).predict h.solid h.obj

end Cast
end Samples

end

/-! ## The selected row tests are false at each fixed approximation -/

section
variable {ι : Type} {m n k : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {l s : ℕ}
    {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g : ℕ}

variable [Fintype ι] {Ω : Type} [L.Structure Ω] {F : Ultrafilter ℕ}
namespace Samples
variable {S : Samples T p ψ θ ι}

open ArrayChoice Slice
variable {P : Port F S.N Ω} {A : Album T p} {x : Stream s} {u : ι × Piece ψ ≃ Fin k}
    {U : Ultrafilter (Space S.V)}

namespace Cast
variable {D : Pack Ω} {a : Fin m → Ω} {R : Index θ → Ω} {y : Fin k → Ω} {Y : Set (∀ n, S.V n)}
    (h : Cast (S := S) P u A D x U a R y)
include h

def slot (θ : Fin s → Scheme L m) (j : Fin s) (a : (θ j).ix × Fin m) : Index θ := ⟨j, a⟩

theorem hit_row (j : Fin s) : Test (θ j).body a (R ∘ slot θ j) := by
  let g : (θ j).ix × Fin m → Items θ k := Sum.inr ∘ Sum.inl ∘ slot θ j
  have hh := Figure.realize h.fig ((θ j).body.relabel (Sum.elim Sum.inl g))
  simp only [Formula.realize_relabel, comp_elim, Sum.elim_comp_inl] at hh
  apply hh.mpr
  refine Eventually.of_forall fun z => ?_
  exact ((S.S z.1.2).hit (diag (x z.1.2) z.1.1) z.2 j _).mpr rfl

theorem miss_row (j : Fin s) (i : ℕ) :
    ¬ Test (θ j).body a (preview P x i ∘ slot θ j) := by
  let c := fun n => S.rowsAt x i n ∘ slot θ j
  change ¬Test (θ j).body a (P.read c)
  rw [h.obj (θ j).body c]
  apply Ultrafilter.eventually_not.mp
  have he : ∀ᶠ l in F, ∀ᶠ n in F, x n j l ≠ x n j i :=
    ((eventually_gt_atTop i).filter_mono P.hf).mono fun _ hl => h.sep j _ _ (ne_of_gt hl)
  filter_upwards [(h.usual.project (fun l n => x n j l ≠ x n j i)).mpr he] with z hz
  exact fun ht => hz (((S.S z.1.2).hit (diag (x z.1.2) z.1.1) z.2 j (x z.1.2 j i)).mp ht)

omit h in
theorem row_inside : P.M.In (arr (preview P x)) := by
  rintro _ ⟨⟨i, j⟩, rfl⟩
  exact P.mem (S.rowsAt x i) j

theorem row_fails (j : Fin s) :
    ¬P.M.Free (Pack.of (R ∘ slot θ j)) (Pack.of a) := by
  have ha := h.row_lim.approx (Y := Set.range (preview P x))
    (Eventually.of_forall fun i => ⟨i, rfl⟩)
  apply ha.dependent (row_inside (S := S) (P := P) (x := x)) _ (slot θ j) (θ j).body (h.hit_row j)
  · rintro _ ⟨i, rfl⟩
    exact h.miss_row j i
  rintro _ ⟨i, rfl⟩ j'
  exact le_arr _ _ ⟨j', rfl⟩
end Cast
end Samples

end

/-! ## Each coordinate group is free of the others in the diagonal limit -/

section
variable {α β γ : Type} {n d : ℕ}

variable {L : Language.{0, 0}}

variable {Ω : Type} [L.Structure Ω]

theorem Aligned.free [Nonempty Ω] [Countable α] [Countable β] {M : Home L Ω}
    {Y : ℕ → β → Ω} {X : ℕ → α → Ω}
    {x : α → Ω} {y : β → Ω} {W : Ultrafilter ℕ} (hw : W.toFilter ≤ atTop)
    (h : Aligned L Y X) (ht : ∀ i, Tame L (Pack.of (Y i))) (hu : ∀ i, Tame L (Pack.of (X i)))
    (ha : M.In (arr X))
    (hl : LimOver L M.dom W (fun i => Sum.elim (Y i) (X i)) (Sum.elim y x)) :
    M.Free (Pack.of x) (Pack.of y) := by
  have hy : LimOver L M.dom W Y y := hl.comp Sum.inl
  apply Approx.free (Y := Set.range X) _ ha (by rintro _ ⟨i, rfl⟩ j; exact le_arr X i ⟨j, rfl⟩)
  apply approx_joint
  intro γ _ φ c hc hφ
  let ψ := φ.relabel (Equiv.sumAssoc β α γ).symm
  have he (a b) : Test ψ (Sum.elim a b) c ↔ Test φ a (Sum.elim b c) := by
    rw [Test, Formula.realize_relabel, Test]
    apply iff_of_eq
    congr 1
    funext i
    rcases i with i|i|i <;> rfl
  obtain ⟨n, d, hd⟩ := h.stable ht hu ψ c
  have hn := (eventually_ge_atTop n).filter_mono hw
  obtain ⟨i, hi, h'⟩ := (hn.and ((hl.test ψ hc).mp ((he _ _).mpr hφ))).exists
  have h₀ := (hd i i hi hi).mp h'
  have hx : ∀ j, X i j ∈ M.dom := fun j => ha (le_arr _ _ ⟨j, rfl⟩)
  exact ⟨X i, ⟨i, rfl⟩, (he _ _).mp ((hy.left_test hx hc ψ).mpr
    (hn.mono fun j hj => (hd j i hj hi).mpr h₀))⟩

end

/-! ## Freedom over the entire complementary collection of rows -/

section
variable {ι : Type} {m n d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {e l s : ℕ}
    {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g : ℕ}

variable [Fintype ι] {Ω : Type} [L.Structure Ω] {F : Ultrafilter ℕ}
namespace Samples
variable {S : Samples T p ψ θ ι}

open ArrayChoice Slice
variable {P : Port F S.N Ω} {A : Album T p} {x : Stream s} {u : ι × Piece ψ ≃ Fin k}
    {U : Ultrafilter (Space S.V)}

namespace Cast
variable {D : Pack Ω} {a : Fin m → Ω} {R : Index θ → Ω} {y : Fin k → Ω}
    (h : Cast (S := S) P u A D x U a R y)
include h

abbrev Others (θ : Fin s → Scheme L m) (i : Fin s) := {j : Index θ // j.1 ≠ i}

theorem aligned (i : Fin s) :
    Aligned L (fun n => preview P x n ∘ (Subtype.val : Others θ i → Index θ))
      (fun n => preview P x n ∘ slot θ i) := by
  refine ⟨0, fun e d he hd _ _ => ?_⟩
  let g : Fin s → ℕ → ℕ := fun j => if j = i then d else e
  have hg (j) : StrictMono (g j) := by unfold g; split; exact hd; exact he
  obtain ⟨f, hf, hf'⟩ := h.mobile g hg
  refine ⟨f, fun n => ?_⟩
  rw [zero_add]
  funext l
  rcases l with ⟨⟨j, a⟩, hj⟩|a
  · have he' : g j = e := ite_eq_right (show j ≠ i from hj)
    have ht := congrFun (hf' n) (Sum.inl ⟨j, a⟩)
    apply ht.trans
    apply congrArg P.e
    apply Quotient.sound (s := F.toFilter.productSetoid (fun n => (S.N n).Carrier))
    refine Eventually.of_forall fun l => ?_
    change points Subtype.val ((S.D l).R j (x l j (g j n))) a =
      points Subtype.val ((S.D l).R j (x l j (e n))) a
    rw [he']
  have ht := congrFun (hf' n) (Sum.inl ⟨i, a⟩)
  apply ht.trans
  apply congrArg P.e
  apply Quotient.sound (s := F.toFilter.productSetoid (fun n => (S.N n).Carrier))
  refine Eventually.of_forall fun l => ?_
  change points Subtype.val ((S.D l).R i (x l i (g i n))) a =
    points Subtype.val ((S.D l).R i (x l i (d n))) a
  rw [show g i = d from ite_eq_left rfl]

variable [Countable L.Symbols] [Nonempty Ω] [Ω ⊨ T]

omit h [Nonempty Ω] in
theorem tame_row (A : Album T p) (hr : ¬Depth T p (r+1)) (n : ℕ) :
    Tame L (Pack.of (preview P x n)) :=
  (line_tame hr P A x n).mono (Pack.of_le.mpr fun i => ⟨.inl i, rfl⟩)

theorem independent (hr : ¬Depth T p (r+1)) (i : Fin s) :
    P.M.Free (Pack.of (R ∘ slot θ i))
      (Pack.of (R ∘ (Subtype.val : Others θ i → Index θ))) := by
  let g : Others θ i → Index θ := Subtype.val
  have hl := h.row_lim.pair g (slot θ i)
  refine (h.aligned i).free P.hf
    (fun j => (tame_row (S := S) (P := P) (x := x) A hr j).mono (Pack.of_le.mpr fun z => ⟨g z, rfl⟩))
    (fun j => (tame_row (S := S) (P := P) (x := x) A hr j).mono (Pack.of_le.mpr fun z => ⟨slot θ i z, rfl⟩))
    ?_ hl
  apply (row_inside (S := S) (P := P) (x := x)).mono
  exact Pack.of_le.mpr fun z => ⟨(z.1, slot θ i z.2), rfl⟩

end Cast
end Samples

end

/-! ## Turning the product of row parameters into a bundle -/

section
variable {ι : Type} {m k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {l t s : ℕ}
    {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g : ℕ}

variable [Fintype ι] {Ω : Type} [L.Structure Ω] {F : Ultrafilter ℕ}
namespace Samples
variable {S : Samples T p ψ θ ι}

open ArrayChoice Slice
variable {P : Port F S.N Ω} {A : Album T p} {x : Stream s} {u : ι × Piece ψ ≃ Fin k}
    {U : Ultrafilter (Space S.V)}

namespace Cast
variable {D : Pack Ω} {a : Fin m → Ω} {R : Index θ → Ω} {y : Fin k → Ω}
    (h : Cast (S := S) P u A D x U a R y)
include h

variable [Countable L.Symbols] [Nonempty Ω] [Ω ⊨ T]

omit [Countable L.Symbols] [Nonempty Ω] in
theorem row_tame (hr : ¬Depth T p (r+1)) : Tame L (Pack.of R) := by
  rintro _ ⟨⟨j, l, b⟩, rfl⟩
  let g := fun t : Fin m => (⟨j, l, t⟩ : Index θ)
  have hx : Realizes p (R ∘ g) := by
    intro χ hχ
    rw [← Formula.realize_relabel]
    apply (Figure.realize h.rows _).mpr
    refine Eventually.of_forall fun z => ?_
    rw [Formula.realize_relabel]
    exact ((S.D z.1.2).R j (x z.1.2 j z.1.1) l).property χ hχ
  exact (hx.low hr).tame _ ⟨b, rfl⟩

theorem bundle (hr : ¬Depth T p (r+1)) :
    ∃ U : ℕ → Pack Ω, P.M.Bundle ⊥ (Pack.of a) (range s) U ∧ (range s).sup U ≤ Pack.of R := by
  let V (i : ℕ) := if h : i < s then Pack.of (R ∘ slot θ ⟨i, h⟩) else ⊥
  have hv (i : ℕ) (hi : i ∈ range s) :
      V i = Pack.of (R ∘ slot θ ⟨i, mem_range.mp hi⟩) := dite_eq_left (mem_range.mp hi)
  have hs : (range s).sup V ≤ Pack.of R := by
    apply Finset.sup_le
    intro i hi
    rw [hv i hi]
    exact Pack.of_le.mpr fun z => ⟨_, rfl⟩
  have hc : P.M.Cross ⊥ (range s) V := by
    intro i hi G hg h'
    let j : Fin s := ⟨i, mem_range.mp hi⟩
    rw [hv _ hi, bot_sup_eq]
    apply (h.independent hr j).right
    apply Finset.sup_le
    intro l hl
    rw [hv l (hg hl)]
    let k : Fin s := ⟨l, mem_range.mp (hg hl)⟩
    have he : k ≠ j := fun he => h' ((show l = i from congrArg Fin.val he) ▸ hl)
    exact Pack.of_le.mpr fun z => ⟨⟨slot θ k z, he⟩, rfl⟩
  refine ⟨V, ⟨hc, fun i hi => ?_, fun i hi => ?_⟩, hs⟩
  · have hf := hc.single hi
    refine ⟨⟨(h.row_tame hr).mono ((Finset.le_sup (f := V) hi).trans hs),
      hf, hf.inv.distant_bot⟩, ?_⟩
    rw [hv i hi]
    exact Pack.fin_of _
  rw [hv _ hi, bot_sup_eq]
  exact h.row_fails _
end Cast
end Samples

end

/-! ## The label dependencies at the selected tuple -/

section
variable {ι : Type} {m n k : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {s : ℕ}
    {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g : ℕ}

variable [Fintype ι] {Ω : Type} [L.Structure Ω] {F : Ultrafilter ℕ}
namespace Samples
variable {S : Samples T p ψ θ ι}

open ArrayChoice Slice
variable {P : Port F S.N Ω} {A : Album T p} {x : Stream s} {u : ι × Piece ψ ≃ Fin k}
    {U : Ultrafilter (Space S.V)}

namespace Cast
variable {D : Pack Ω} {a : Fin m → Ω} {R : Index θ → Ω} {y : Fin k → Ω} {Y : Set (∀ n, S.V n)}
    (h : Cast (S := S) P u A D x U a R y)
include h

theorem hit_label (j : ι) : Test ψ.xor.body a (y ∘ u ∘ Prod.mk j) := by
  let g : Piece ψ → Items θ k := Sum.inr ∘ Sum.inr ∘ u ∘ Prod.mk j
  have hh := Figure.realize h.fig (ψ.xor.body.relabel (Sum.elim Sum.inl g))
  simp only [Formula.realize_relabel, comp_elim, Sum.elim_comp_inl] at hh
  apply hh.mpr
  have hs : ∀ᶠ z : Space S.V in U, ¬ ¬ψ.xor.check
      (S.data x z.1.1 z.1.2 z.2) (S.tags z.1.2 z.2 j) :=
    h.usual.error P.hf (fun i n => by
      rw [← Nat.cast_succ]; exact (S.S n).success (diag (x n) i) j)
  filter_upwards [hs] with z hz
  change Test ψ.xor.body (S.data x z.1.1 z.1.2 z.2).val (S.Z u z.1.2 z.2 ∘ u ∘ Prod.mk j)
  rw [z_part]
  exact not_not.mp hz

theorem miss_label (j : ι) (b : ∀ n, S.V n) :
    ¬Test ψ.xor.body a (P.label (S.Z u) b ∘ u ∘ Prod.mk j) := by
  let c (n) := S.Z u n (b n) ∘ u ∘ Prod.mk j
  change ¬Test ψ.xor.body a (P.read c)
  rw [h.obj ψ.xor.body c]
  apply Ultrafilter.eventually_not.mp
  apply h.usual.error P.hf
  intro i n
  change pr (fun v : S.V n => Test ψ.xor.body (S.data x i n v).val (c n)) ≤ _
  unfold c
  rw [z_part]
  rw [← Nat.cast_succ]; exact (S.S n).failure (diag (x n) i) j (b n)

theorem label_fails (hy : Stock S.N (S.Z u) Y) (j : ι) :
    ¬ P.M.Free (Home.entry (y ∘ u) j) (Pack.of a) := by
  have ha := (h.approx hy).mono Set.subset_union_left (Set.Subset.refl _)
  apply ha.dependent (hy.inside P) _ (u ∘ Prod.mk j) ψ.xor.body (h.hit_label j)
  · rintro _ ⟨v, _, rfl⟩
    exact h.miss_label j v
  rintro _ ⟨v, hv, rfl⟩
  exact hy.mem hv

end Cast
end Samples

end

/-! ## Commutation for the selected object and complete row tuple -/

section
variable {β ι : Type} {m n d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {s : ℕ}
    {p : Set (L.Formula (Fin m))} {φ : L.Formula (Fin m ⊕ Fin k)}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g : ℕ}

variable [Fintype ι] {Ω : Type} [L.Structure Ω] {F : Ultrafilter ℕ}
namespace Samples
variable {S : Samples T p ψ θ ι}

open ArrayChoice Slice
variable {P : Port F S.N Ω} {A : Album T p} {x : Stream s} {u : ι × Piece ψ ≃ Fin k}
    {U : Ultrafilter (Space S.V)}

namespace Cast
variable {a : Fin m → Ω} {R : Index θ → Ω} {y : Fin k → Ω} {Y : Set (∀ n, S.V n)}
    (hy : Stock S.N (S.Z u) Y) (h : Cast (S := S) P u A (hy.base P) x U a R y) [Nonempty Ω]
    [Countable L.Symbols] [Ω ⊨ T]
include h

omit [Nonempty Ω] [Countable L.Symbols] in
theorem bounded (hr : ¬Depth T p (r+1)) :
    Limited L (P.label (S.Z u) '' Y) ∧ Tame L (Pack.of y) := by
  obtain ⟨q, d, hq, hz⟩ := S.labels_rank u hr
  have hd : ¬Depth T q (d+1) := fun h' => hq (h'.mono (Nat.le_succ _))
  have ht : Realizes q y := fun φ hφ =>
    (Figure.realize h.labels φ).mpr (Eventually.of_forall fun z => hz _ _ φ hφ)
  refine ⟨⟨q, d, fun h' => hd (h'.weaken fun _ hφ => Theory.realize_sentence_of_mem T hφ), ?_⟩,
    (ht.low hd).tame⟩
  rintro _ ⟨b, _, rfl⟩
  exact P.on_type (fun n => hz n (b n))

theorem commute {β : Type} [Countable β] {z : β → Ω} (hr : ¬Depth T p (r+1))
    (hp : Predicts P.M F (line P A x) z) (hi : P.M.Inv (Pack.of z)) :
    P.M.Distant (Pack.of z) (Pack.of y) := by
  have hY := h.approx hy
  refine Predicts.commute hp hi P.hf (line_inside _ _ _) (line_mobile h.mobile)
    (line_tame hr _ _ _ 0) (h.bounded hy hr).1 (hy.inside P) ?_
    (hY.mono Set.subset_union_left (Set.Subset.refl _))
  rintro _ ⟨b, hb, rfl⟩
  exact hy.mem hb

theorem apart (hr : ¬Depth T p (r+1)) : P.M.Apart ⊥ (Pack.of R) (Pack.of y) := by
  have hi : P.M.Inv (Pack.of R) :=
    (h.row_lim.approx (Y := Set.range (preview P x)) (Eventually.of_forall fun i => ⟨i, rfl⟩)).inv
      (row_inside (S := S) (P := P) (x := x)) (by rintro _ ⟨i, rfl⟩ j; exact le_arr _ i ⟨j, rfl⟩)
  have hp : Predicts P.M F (line P A x) R :=
    LimOver.predicts (g := Sum.inl) h.row_lim
  apply Home.Apart.of_free hi.free_bot _ (h.commute hy hr hp hi)
  rw [bot_sup_eq]
  apply (h.approx hy).free (hy.inside P)
  rintro _ ⟨b, hb, rfl⟩
  exact hy.mem hb

end Cast
end Samples

end

/-! ## Combining selection and the graph argument -/

section
variable {ι : Type} {m n d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {s : ℕ}
    {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m}

variable [Fintype ι] {Ω : Type} [L.Structure Ω] {F : Ultrafilter ℕ}
namespace Samples
variable {S : Samples T p ψ θ ι}

open ArrayChoice Slice
variable {P : Port F S.N Ω} {A : Album T p} {x : Stream s} {u : ι × Piece ψ ≃ Fin k}
    {U : Ultrafilter (Space S.V)}

namespace Cast
variable {a : Fin m → Ω} {R : Index θ → Ω} {y : Fin k → Ω} {Y : Set (∀ n, S.V n)}
    (hy : Stock S.N (S.Z u) Y) (h : Cast (S := S) P u A (hy.base P) x U a R y) [Nonempty Ω]
    [Countable L.Symbols] [Ω ⊨ T]
include h

theorem picked [Nonempty ι] (hr : ¬Depth T p (r+1)) (hc : s + Fintype.card ι = r+1) :
    P.M.Picked r (Pack.of a) (y ∘ u) := by
  obtain ⟨V, hV, hs⟩ := h.bundle hr
  have he : Pack.of (y ∘ u) ≤ Pack.of y := Pack.of_le.mpr fun i => ⟨u i, rfl⟩
  have hd := h.commute hy hr h.predicts h.inv
  exact ⟨h.low hr, h.inv, Pack.fin_of _, (h.bounded hy hr).2.mono he,
    (hd.symm (h.apart hy hr).snd.inv).left he, h.label_fails hy,
    range s, V, by simpa using hc, hV, (h.apart hy hr).mono hs he⟩
end Cast

/-- In a countable language the simultaneous choice of rows and object
forces the smoothed graph contradiction. -/
theorem exclude [Nonempty ι] [Countable L.Symbols] (hr : ¬Depth T p (r+1))
    (hc : s + Fintype.card ι = r+1) (S : Samples T p ψ θ ι) : False := by
  obtain ⟨k, ⟨u⟩⟩ := Finite.exists_equiv_fin (ι × Piece ψ)
  obtain ⟨q, d, hq, hz⟩ := S.labels_rank u hr
  obtain ⟨Y, hy⟩ := stock hq hz
  obtain ⟨Ω, st, hn, ht, ⟨P⟩⟩ := port (show tailU.toFilter ≤ atTop from Ultrafilter.of_le _) S.N
  obtain ⟨A, x, U, a, R, y, h⟩ := cast_exists hr (hy.inside P) u
  exact finish (S.retain u) ⟨S.ha, S.ha', S.hb, S.hb', S.hC⟩
    (Eventually.of_forall S.improve) hq hz hy (h.picked hy hr hc) (h.protects Y)

end Samples

end

end
end VC
