module

public import VCdensity.Model.Ultraproduct
public import VCdensity.Samples.Boxes

/-! # Uniform approximations by finite lists of parameters -/

namespace VC
@[expose] public section

open Finset Filter
open FirstOrder FirstOrder.Language
open scoped BigOperators Classical

/-! ## Polynomial trace bounds for finite Boolean combinations -/

section
variable {α β ι : Type} {m n d r : ℕ}

variable {L : Language.{0, 0}} {t s : ℕ} {p : Set (L.Formula (Fin m))}

variable {g : ℕ}

noncomputable def tableDegree (ι : Type) [Fintype ι] (d : ℕ) :=
  d * Fintype.card ι + Fintype.card ((ι → Prop) → Prop)

theorem table_charts [Fintype ι] {R : ι → α → β → Prop} (h : ∀ i, Charts (R i) d) :
    Charts (fun (x : α) (a : (ι → β) × ((ι → Prop) → Prop)) =>
      a.2 (fun i => R i x (a.1 i))) (tableDegree ι d) := by
  intro n hn x
  choose t ht he using fun i => h i hn x
  let U := ((i : ι) → ↥(t i)) × ((ι → Prop) → Prop)
  let r (p : U) (j : Fin n) := p.2 (fun i => (p.1 i).val j)
  refine ⟨univ.image r, card_image_le.trans ?_, fun a => mem_image.mpr
    ⟨(fun i => ⟨_, he i (a.1 i)⟩, a.2), mem_univ _, rfl⟩⟩
  rw [card_univ, Fintype.card_prod, Fintype.card_pi, tableDegree, pow_add, pow_mul]
  apply Nat.mul_le_mul
  · simpa using (prod_le_prod (s := univ) (f := fun i => (t i).card)
      (g := fun _ => (2*n)^d) (fun i _ => ht i))
  exact (Nat.lt_two_pow_self (n := _)).le.trans (Nat.pow_le_pow_left (by omega) _)

theorem accurate_le (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t, Accurate d t ∧ 2/(t:ℝ) ≤ ε := by
  obtain ⟨m, hm⟩ := exists_nat_gt (2/ε)
  obtain ⟨t, ht, he⟩ := ((accurate d).and (eventually_ge_atTop m)).exists
  have hs : 0 < t := ht.1
  refine ⟨t, ht, ?_⟩
  rw [div_le_iff₀ (by positivity), mul_comm]
  exact (div_le_iff₀ hε).mp (hm.le.trans (by exact_mod_cast he))

end

/-! ## Uniform lists approximating every union of truth cells -/

section
variable {m d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {e l t : ℕ} {p : Set (L.Formula (Fin m))}
    {φ : L.Formula (Fin m ⊕ Fin k)}

abbrev Question (L : Language.{0, 0}) (m : ℕ) := Σ k : ℕ, L.Formula (Fin m ⊕ Fin k)

structure Album (T : L.Theory) (p : Set (L.Formula (Fin m))) where
  length : ∀ {k : ℕ}, L.Formula (Fin m ⊕ Fin k) → ℕ → ℕ → ℕ
  pos : ∀ {k} (φ : L.Formula (Fin m ⊕ Fin k)) (t e), 0 < length φ t e
  list : ∀ {k} (φ : L.Formula (Fin m ⊕ Fin k)) (t e) {N : T.ModelType.{0, 0, 0}}
    {X : Type} [Fintype X] [Nonempty X], (X → Obj p N) → Fin (length φ t e) → X
  bound : ∀ {k} (φ : L.Formula (Fin m ⊕ Fin k)) (t e) {N : T.ModelType.{0, 0, 0}}
    {X : Type} [Fintype X] [Nonempty X] (w : X → Obj p N) (y : Fin t → Fin k → N)
    (Q : (Fin t → Prop) → Prop),
    |pr (fun i => Q (answers φ y (w (list φ t e w i)))) - pr (fun x => Q (answers φ y (w x)))|
      ≤ 1 / ((e:ℝ)+1)

theorem album (hr : ¬Depth T p r) : Nonempty (Album T p) := by
  have h (k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k)) (t e : ℕ) :
      ∃ l : ℕ, 0 < l ∧ ∀ (N : T.ModelType.{0, 0, 0}) (X : Type)
        [Fintype X] [Nonempty X] (w : X → Obj p N), ∃ v : Fin l → X,
        ∀ (y : Fin t → Fin k → N) (Q : (Fin t → Prop) → Prop),
        |pr (fun i => Q (answers φ y (w (v i)))) - pr (fun x => Q (answers φ y (w x)))|
          ≤ 1 / ((e:ℝ)+1) := by
    obtain ⟨d, _, hd⟩ := cutoffs hr φ
    obtain ⟨l, hl, he⟩ := accurate_le (tableDegree (Fin t) d)
      (show (0:ℝ) < 1 / ((e:ℝ)+1) by positivity)
    refine ⟨l^3, pow_pos hl.1 _, fun N X _ _ w => ?_⟩
    obtain ⟨v, hv⟩ := hl.2 (table_charts
      (R := fun (_ : Fin t) x y => Holds φ (w x).val y)
      (fun _ => (hd N).1.charts.pull w id))
    exact ⟨v, fun y Q => (hv (y, Q)).trans he⟩
  choose l hl hs using h
  refine ⟨fun {k} φ t e => l k φ t e, fun {k} φ => hl k φ,
    fun {k} φ t e {N} {X} _ _ w => (hs k φ t e N X w).choose, ?_⟩
  exact fun {k} φ t e {N} {X} _ _ w => (hs k φ t e N X w).choose_spec

namespace Album
variable (A : Album T p)

abbrev Page (A : Album T p) := Σ (q : Question L m) (t e : ℕ), Fin (A.length q.2 t e)

def page (φ : L.Formula (Fin m ⊕ Fin k)) (t e : ℕ) (i : Fin (A.length φ t e)) :
    A.Page := ⟨⟨_, φ⟩, t, e, i⟩

def pick (z : A.Page) {N : T.ModelType.{0, 0, 0}} {X : Type} [Fintype X] [Nonempty X]
    (w : X → Obj p N) : X :=
  A.list z.1.2 z.2.1 z.2.2.1 w z.2.2.2

end Album

end

/-! ## A countable supply of labels meeting every large definable set -/

section
variable {β : Type} {n k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {P : Port F N Ω}

variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {Z : ∀ n, X n → Fin k → N n}
    {Y : Set (∀ n, X n)} {q : Set (L.Formula (Fin k))}

def Stock (N : ℕ → T.ModelType.{0, 0, 0}) (Z : ∀ n, X n → Fin k → N n)
    (Y : Set (∀ n, X n)) :=
  Y.Countable ∧ ∀ {β : Type} (φ : L.Formula (Fin k ⊕ β)) {ε : ℝ}, 0 < ε →
    ∃ t : ℕ, ∃ v : Fin t → (∀ n, X n), (∀ i, v i ∈ Y) ∧
      ∀ n (b : β → N n), ε < pr (fun x => Test φ (Z n x) b) →
        ∃ i, Test φ (Z n (v i n)) b

theorem stock [Countable L.Symbols] (hr : ¬Depth T q r) (hz : ∀ n x, Realizes q (Z n x)) :
    ∃ Y, Stock N Z Y := by
  obtain ⟨A⟩ := album hr
  let w := fun n (x : X n) => (⟨Z n x, hz n x⟩ : Obj q (N n))
  let f := fun z : A.Page => fun n => A.pick z (w n)
  refine ⟨Set.range f, Set.countable_range f, ?_⟩
  intro β φ ε hε
  obtain ⟨j, g, ψ, hψ⟩ := test_left_fin φ
  obtain ⟨e, he⟩ := exists_nat_one_div_lt hε
  let v := f ∘ A.page ψ 1 e
  refine ⟨_, v, fun i => ⟨_, rfl⟩, fun n b h => ?_⟩
  simp only [hψ] at h ⊢
  have ht : |pr (fun i => Holds ψ (Z n (v i n)) (b ∘ g)) -
      pr (fun x => Holds ψ (Z n x) (b ∘ g))| ≤ 1/((e:ℝ)+1) :=
    A.bound ψ 1 e (w n) (fun _ => b ∘ g) (fun a => a 0)
  by_contra! hh
  have he' := (abs_le.mp ht).1
  have hz' : pr (fun i => Holds ψ (Z n (v i n)) (b ∘ g)) = 0 := by simp [hh, pr, freq]
  rw [hz'] at he'
  linarith

noncomputable def Port.label (P : Port F N Ω) (Z : ∀ n, X n → Fin k → N n)
    (y : ∀ n, X n) := P.read fun n => Z n (y n)

noncomputable def Stock.base (h : Stock N Z Y) (P : Port F N Ω) : Pack Ω :=
  ⟨⋃ y ∈ Y, Set.range (P.label Z y), h.1.biUnion (fun _ _ => Set.countable_range _)⟩

omit [∀ n, Nonempty (X n)] in
theorem Stock.mem (h : Stock N Z Y) {y} (hy : y ∈ Y) (j) :
    P.label Z y j ∈ h.base P :=
  Set.mem_iUnion.mpr ⟨y, Set.mem_iUnion.mpr ⟨hy, j, rfl⟩⟩

omit [∀ n, Nonempty (X n)] in
theorem Stock.inside (h : Stock N Z Y) (P : Port F N Ω) : P.M.In (h.base P) := by
  intro z hz
  obtain ⟨y, hy⟩ := Set.mem_iUnion.mp hz
  obtain ⟨_, i, rfl⟩ := Set.mem_iUnion.mp hy
  exact P.mem _ i

end

end
end VC
