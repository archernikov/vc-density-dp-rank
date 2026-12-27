module

public import VCdensity.Geometry.Separation
public import VCdensity.Graph.Rows
public import VCdensity.Samples.Lists

/-! # From small balls to an excluded grid -/

namespace VC
@[expose] public section

open Finset Filter
open FirstOrder FirstOrder.Language
open scoped BigOperators Classical

/-! ## Arbitrarily many choices on a bounded-multiplicity array -/

section
variable {α : Type} {m n d : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {M : Type} [L.Structure M] {p : Set (L.Formula (Fin m))}

open Limit
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {Z : ∀ n, X n → Fin m → N n}
    {V W : ∀ n, Finset (X n)} {C : ∀ n, α → N n} {φ : Relator L m α}

variable {x : ∀ n, Fin m → N n}

open Real
variable {U : ∀ n, Finset (X n)}

variable [Countable L.Symbols] [Countable α] {A : Fin d → TestRow L (model F N) m} {b o : ℕ}
    {P : ℕ → ℕ → ℝ}

def Jointly (A : Fin d → TestRow L M m) (p : Set (L.Formula (Fin m))) :=
  ∀ j : Fin d → ℕ, ∃ x, Realizes p x ∧ ∀ i, (A i).holds x (j i)

theorem Schedule.rows (hf : F.toFilter ≤ atTop) (hr : ¬ Depth T p b)
    (hs : Schedule F (fun n => Edge φ (C n)) Z W V b (reachRadius b) o P)
    (hg : ∀ᶠ n in F.toFilter, Graph (Edge φ (C n))) (hp : OnType F N p Z) :
    ∃ A : Fin b → TestRow L (model F N) m, (∀ i, (A i).bounded p) ∧ Jointly A p := by
  have hh (i) (hi : i ≤ b) :
      Prepared F N p (fun n => Edge φ (C n)) Z V o i (P (b-i)) := by
    induction i with
    | zero =>
      obtain ⟨η, hη, hV⟩ := hs.sets
      refine ⟨α, inferInstance, C, φ, Fin.elim0, V, fun _ => rfl,
        Pool.first hη (hs.grows _ (by omega)) (hV.mono fun n hn => hn.2),
        (fun i => Fin.elim0 i), fun x _ j => ⟨_, hp x, rfl, fun i => Fin.elim0 i⟩⟩
    | succ i ih => exact (ih (by omega)).succ hf hr hs hg hi
  obtain ⟨_, _, _, _, A, U, _, hU, hA, h⟩ := hh b le_rfl
  obtain ⟨x, hx⟩ := hU.member
  refine ⟨A, fun i => (hA i).2, fun j => ?_⟩
  obtain ⟨z, hz, _, hh⟩ := h x hx j
  exact ⟨z, hz, hh⟩

end

/-! ## Thinning to exact singleton rows by independent sampling -/

section
variable {m n d k : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {N : ℕ → T.ModelType.{0, 0, 0}}

open Function
variable {p : Set (L.Formula (Fin m))} {M : T.ModelType.{0, 0, 0}} {A : Fin d → TestRow L M m}

theorem Jointly.depth (h : Jointly A p) (hb : ∀ i, (A i).bounded p) : Depth T p d := by
  choose k hk using hb
  choose w hw ht using h
  refine ⟨fun i => (A i).k, fun i => (A i).φ, fun n => ?_⟩
  let I := {u : (Fin d → Fin n) × Fin d × Fin n // u.1 u.2.1 ≠ u.2.2}
  let K := univ.sup k
  let N := Fintype.card I * K + 1
  let L (e : Fin (d*n) → Fin N) (i : Fin d) (j : Fin n) := (e (finProdFinEquiv (i, j))).val
  let S e (f : Fin d → Fin n) := fun i => L e i (f i)
  let B (u : I) e := (A u.val.2.1).holds (w (S e u.val.1)) (L e u.val.2.1 u.val.2.2)
  have he (u : I) : ∃ j : Fin (d*n), ∀ e : Fin (d*n) → Fin N,
      (univ.filter (fun x => B u (update e j x))).card ≤ K := by
    rcases u with ⟨⟨f, i, j⟩, hne⟩
    change f i ≠ j at hne
    refine ⟨finProdFinEquiv (i, j), fun e => ?_⟩
    let t := univ.filter fun x : Fin N => B ⟨(f, i, j), hne⟩ (update e (finProdFinEquiv (i, j)) x)
    have hs (x : Fin N) : S (update e (finProdFinEquiv (i, j)) x) f = S e f := by
      ext a
      have hne' : finProdFinEquiv (a, f a) ≠ finProdFinEquiv (i, j) := by
        intro h'
        have h₀ := finProdFinEquiv.injective h'
        simp at h₀
        exact hne (h₀.1 ▸ h₀.2)
      simp [S, L, hne']
    have hh (a : ℕ) (ha : a ∈ t.image Fin.val) : (A i).holds (w (S e f)) a := by
      obtain ⟨x, hx, rfl⟩ := mem_image.mp ha
      have h₁ := (mem_filter.mp hx).2
      change (A i).holds (w (S (update e (finProdFinEquiv (i, j)) x) f))
        (L (update e (finProdFinEquiv (i, j)) x) i j) at h₁
      rw [hs] at h₁
      simpa only [L, update_self] using h₁
    have h₂ := (hk i _ (hw _) _ hh).trans (le_sup (f := k) (mem_univ i))
    rw [card_image_of_injective _ Fin.val_injective] at h₂
    exact h₂
  obtain ⟨e, h₀⟩ := avoid_coords B (Nat.lt_succ_self _) he
  refine ⟨M, fun i j => (A i).b (L e i j), fun f => ⟨w (S e f), hw _, fun i j => ?_⟩⟩
  exact ⟨fun h' => Classical.byContradiction fun hn => h₀ ⟨(f, i, j), hn⟩ h', fun he => he ▸ ht _ i⟩

end

/-! ## A uniform power with positive mass on a large colored sample -/

section
variable {α ι : Type} {m n r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {p : Set (L.Formula (Fin m))}

open Limit
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {Z : ∀ n, X n → Fin m → N n}
    {V W : ∀ n, Finset (X n)} {C : ∀ n, α → N n} {φ : Relator L m α} {H : ℕ → ℝ}

variable [Countable L.Symbols] [Fintype ι] [Nonempty ι] {σ : ℕ → ι → Type}
    {f : ∀ n, (i : ι) → X n → σ n i} {a b K : ℝ}

/-- The radius is fixed before the parameters, the relation or the large subset. -/
theorem graph_theorem (hf : F.toFilter ≤ atTop) (H : Exponents a b K)
    (hs : ∀ᶠ n in F.toFilter, Spread a b K (f n)) (hr : ¬Depth T p r)
    (hp : OnType F N p Z) :
    ∃ l : ℕ, ∀ {α : Type} [Countable α] (φ : Relator L m α) (C : ∀ n, α → N n)
      (W : ∀ n, Finset (X n)) {c : ℝ}, 0 < c →
      (∀ᶠ n in F.toFilter, c ≤ mass (W n) ∧ Graph (Edge φ (C n)) ∧
        Colored (f n) (Edge φ (C n)) (Z n) (W n)) →
      ¬Vanishes F (fun n => Edge φ (C n)) Z W l := by
  obtain ⟨l, hl⟩ := H.schedule ι r (reachRadius r)
  refine ⟨l, ?_⟩
  intro α _ φ C W c hc he hv
  have hh : ∀ᶠ n in F.toFilter, GraphData a b K (f n) (Edge φ (C n)) (Z n) (W n) c :=
    hs.and he
  obtain ⟨V, o, P, hP⟩ := hl hc hh (hp.balls hr φ C) hv
  obtain ⟨A, hb, ha⟩ := hP.rows hf hr (he.mono fun n hn => hn.2.1) hp
  exact hr (ha.depth hb)

end

/-! ## A thick relation contained in any fixed finite collection of path tests -/

section
variable {α β ι : Type} {n d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {P : Port F N Ω}

open Home
variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {Z : ∀ n, X n → Fin k → N n}
    {C : ∀ n, β → N n} {φ : Relator L k β} {u : ι × α ≃ Fin k} {σ : ℕ → ι → Type}
    {f : ∀ n, (i : ι) → X n → σ n i}

def Light (F : Ultrafilter ℕ) (Z : ∀ n, X n → Fin k → N n)
    (φ : Relator L k β) (C : ∀ n, β → N n) :=
  ∃ c : ℝ, 0 < c ∧ ∀ ε : ℝ, 0 < ε → ∀ᶠ n in F.toFilter,
    c ≤ pr (fun x => pr (fun y => Edge φ (C n) (Z n x) (Z n y)) ≤ ε)

theorem Retains.heavy [Fintype ι] [Nonempty ι] [Finite α] [Countable L.Symbols]
    {q : Set (L.Formula (Fin k))} {a b K : ℝ} (P : Port F N Ω)
    (h : Retains f Z u) (H : Exponents a b K) (hs : ∀ᶠ n in F.toFilter, Spread a b K (f n))
    (hr : ¬Depth T q r) (hp : OnType F N q Z) :
    ∃ l : ℕ, ∀ B : Tests L P.M.dom (ι × α), ∃ (j : ℕ) (φ : Relator L k (Fin j))
      (C : ∀ n, Fin j → N n),
      (∀ x y, Edge φ (P.read C) x y → Route (Arc u B) l x y) ∧ ¬Light F Z φ C := by
  obtain ⟨l, hl⟩ := graph_theorem P.hf H hs hr hp
  refine ⟨2*l, fun B => ?_⟩
  obtain ⟨j, ψ, c, hc, he⟩ := Arc.stated u B
  let C := P.put c
  have eq : Arc u B = Edge ψ (P.read C) := by rw [show P.read C = c from P.read_put hc, he]
  refine ⟨j, (ψ.power 2).power l, C, fun x y => ?_, fun hL => ?_⟩
  · rw [Relator.power_edge, Relator.power_edge, ← eq]
    exact Route.expand
  obtain ⟨d, hd⟩ := h.bound B eq
  have hg : ∀ᶠ n in F.toFilter, Graph (Edge ψ (C n)) :=
    P.graph (by rw [← eq]; exact Arc.graph _ _)
  have hb : SparseBalls F (fun n => Edge (ψ.power 2) (C n)) Z l := by
    simpa only [Light, SparseBalls, Relator.power_edge] using hL
  obtain ⟨V, δ, hδ, hV, hv⟩ := hb.large P.hf
  let e := (Fintype.card (ι → Fin (d+1)) : ℝ)
  have ep : 0 < e := Nat.cast_pos.mpr Fintype.card_pos
  have hh : ∀ᶠ n in F.toFilter, ∃ W ⊆ V n, δ/e ≤ mass W ∧
      Colored (f n) (Edge (ψ.power 2) (C n)) (Z n) W := by
    filter_upwards [hg, hV, hd] with n hn hV' hd'
    obtain ⟨W, hW, hδ', he'⟩ := color_all hn (f n) (Z n) hd' (V n)
    rw [Relator.power_edge]
    exact ⟨W, hW, (div_le_div_of_nonneg_right hV' ep.le).trans hδ', he'⟩
  obtain ⟨W, hW⟩ := eventual_choice hh
  apply hl (ψ.power 2) C W (div_pos hδ ep) _ (hv.sub (hW.mono fun _ h => h.1))
  filter_upwards [hg, hW] with n hn h'
  exact ⟨h'.2.1, by rw [Relator.power_edge]; exact hn.power _, h'.2.2⟩

end

/-! ## Combining the finite graph theorem with exclusion of free endpoints -/

section
variable {α β ι : Type} {m n d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {P : Port F N Ω}

variable {X : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] {Z : ∀ n, X n → Fin k → N n}
    {Y : Set (∀ n, X n)} {q : Set (L.Formula (Fin k))}

variable {x : Fin k → Ω} {a : Fin m → Ω}

def Avoids (F : Ultrafilter ℕ) (Z : ∀ n, X n → Fin k → N n)
    (φ : Relator L k β) (C : ∀ n, β → N n) (Y : Set (∀ n, X n)) :=
  ∃ c : ℝ, 0 < c ∧ ∀ (t : ℕ) (v : Fin t → ∀ n, X n), (∀ i, v i ∈ Y) →
    ∀ᶠ n in F.toFilter, c ≤ pr (fun x => ∀ i, ¬ Edge φ (C n) (Z n x) (Z n (v i n)))

def Protected (P : Port F N Ω) (Z : ∀ n, X n → Fin k → N n)
    (Y : Set (∀ n, X n)) (x : Fin k → Ω) (a : Fin m → Ω) :=
  ∀ {j : ℕ} (φ : Relator L k (Fin j)) (C : ∀ n, Fin j → N n)
    (χ : L.Formula (Fin m ⊕ (Fin k ⊕ ↥P.M.dom))),
    (∀ y, Edge φ (P.read C) x y → Test χ a (Sum.elim y Subtype.val)) →
    (∀ v ∈ Y, ¬ Test χ a (Sum.elim (P.label Z v) Subtype.val)) → Avoids F Z φ C Y

omit [∀ n, Nonempty (X n)] in
theorem Avoids.light {φ : Relator L k β} {C : ∀ n, β → N n}
    (h : Avoids F Z φ C Y) (hy : Stock N Z Y) : Light F Z φ C := by
  obtain ⟨c, hc, h⟩ := h
  refine ⟨c, hc, fun ε hε => ?_⟩
  let ψ := φ.relabel (Sum.elim (Sum.inr ∘ Sum.inl)
    (Sum.elim (Sum.inr ∘ Sum.inr) Sum.inl))
  have he (n) (x y : Fin k → N n) :
      Edge φ (C n) x y ↔ Test ψ y (Sum.elim x (C n)) := by
    rw [Test, Formula.realize_relabel, Edge, Test]
    apply iff_of_eq
    congr 1
    funext i
    rcases i with i|i|i <;> rfl
  obtain ⟨t, v, hv, hv'⟩ := hy.2 ψ hε
  filter_upwards [h t v hv] with n hn
  apply hn.trans
  apply pr_split
  intro x hx
  simp only [he] at hx ⊢
  exact le_of_not_gt fun hh => (hv' n _ hh).elim fun i hi => hx i hi

theorem finish [Fintype ι] [Nonempty ι] [Finite α] [Nonempty Ω] [Countable L.Symbols]
    {u : ι × α ≃ Fin k} {σ : ℕ → ι → Type} {f : ∀ n, (i : ι) → X n → σ n i}
    {b d K : ℝ} {s : ℕ}
    (h : Retains f Z u) (H : Exponents b d K) (hs : ∀ᶠ n in F.toFilter, Spread b d K (f n))
    (hr : ¬Depth T q s) (hz : ∀ n x, Realizes q (Z n x))
    (hy : Stock N Z Y) (hp : P.M.Picked r (Pack.of a) (x ∘ u))
    (hsup : Protected P Z Y x a) : False := by
  have ht : OnType F N q Z := fun v φ hφ =>
    (Limit.realize F N _ _).mpr (Eventually.of_forall fun n => hz n (v n) φ hφ)
  obtain ⟨l, hl⟩ := h.heavy P H hs hr ht
  have ha : ∀ y ∈ P.label Z '' Y, ∀ i, y i ∈ hy.base P := by
    rintro _ ⟨v, hv, rfl⟩ i
    exact hy.mem hv i
  obtain ⟨B, χ, hχ, he⟩ := hp.separator (hy.inside P) ha l
  obtain ⟨j, φ, C, hh, hb⟩ := hl B
  exact hb ((hsup φ C χ (fun y h => hχ y (hh _ _ h))
    (fun v hv => he _ ⟨v, hv, rfl⟩)).light hy)

end

/-! ## The label sort, including the common representatives -/

section
variable {ι : Type} {m n d k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {l s : ℕ} {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m}

variable [Fintype ι]
namespace Samples
variable {S : Samples T p ψ θ ι}

abbrev Piece (ψ : Scheme L m) := ψ.xor.ix × Fin m
abbrev Index (θ : Fin s → Scheme L m) := Σ j, (θ j).ix × Fin m
variable {u : ι × Piece ψ ≃ Fin k}

abbrev N (S : Samples T p ψ θ ι) (n : ℕ) := (S.D n).N
abbrev V (S : Samples T p ψ θ ι) (n : ℕ) := (S.D n).V

def tags (S : Samples T p ψ θ ι) (n : ℕ) (v : S.V n) (i : ι) :=
  (S.D n).labels (S.S n).rep v i

def Z (S : Samples T p ψ θ ι) (u : ι × Piece ψ ≃ Fin k)
    (n : ℕ) (v : S.V n) (a : Fin k) : S.N n :=
  points Subtype.val (S.tags n v (u.symm a).1) (u.symm a).2

theorem z_part (S : Samples T p ψ θ ι) (u : ι × Piece ψ ≃ Fin k)
    (n : ℕ) (v : S.V n) (i : ι) :
    S.Z u n v ∘ u ∘ Prod.mk i = points Subtype.val (S.tags n v i) := by
  funext a; simp [Z]

theorem retain (S : Samples T p ψ θ ι) (u : ι × Piece ψ ≃ Fin k) :
    Retains (fun n => (S.D n).drop) (S.Z u) u := by
  intro n i v w hv j hj a
  have he : (S.D n).A v j = (S.D n).A w j := congrFun hv ⟨j, hj⟩
  have ht : S.tags n v j = S.tags n w j := by unfold tags Rack.labels; rw [he]
  exact congrFun ((S.z_part u n v j).trans
    (ht.symm ▸ (S.z_part u n w j).symm)) a

def block (u : ι × Piece ψ ≃ Fin k) (x : (ι × ψ.xor.ix) × Fin m) :=
  u (x.1.1, x.1.2, x.2)

theorem labels_rank (S : Samples T p ψ θ ι) (u : ι × Piece ψ ≃ Fin k)
    (hr : ¬Depth T p (r+1)) :
    ∃ (q : Set (L.Formula (Fin k))) (d : ℕ),
      ¬Depth T q d ∧ ∀ n x, Realizes q (S.Z u n x) := by
  have hs : Function.Surjective (block u) := by
    intro a
    obtain ⟨⟨i, j, l⟩, rfl⟩ := u.surjective a
    exact ⟨((i, j), l), rfl⟩
  obtain ⟨d, hd⟩ := blocks_bound hr hs
  refine ⟨_, _, hd, fun n x => from_blocks.mpr ?_⟩
  rintro ⟨i, j⟩
  have he : S.Z u n x ∘ block u ∘ Prod.mk (i, j) = (S.tags n x i j).val := by
    funext a; exact congrFun (S.z_part u n x i) (j, a)
  rw [he]
  exact (S.tags n x i j).property
end Samples

end

end
end VC
