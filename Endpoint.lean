module

public import VCdensity
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Tactic.Ring

/-!
# VC density at the endpoint

For every h ≥ 1 of subpolynomial growth, a countably infinite graph
with ω-stable dp-minimal theory has adjacency shatter function growing
faster than n h(n). See the final statements in Solution.lean.

The graph is a disjoint union of finite regular graphs. A product of
integral reflections distinguishes reduced words, and reduction modulo
a sufficiently large integer gives finite models with no short cycles.
Two marked layers let a sample distinguish all the vertices of a component.

The graph construction, ω-stability, dp-rank and lower bound are proved
without the general VC-density upper bound. Solution.lean applies the
bound to adjacency. The language has one binary relation.
-/

open FirstOrder FirstOrder.Language Finset Filter
open scoped Classical ENNReal

namespace VC.Endpoint
@[expose] public section

/-! ## Short distances in graphs which locally look like trees -/

section

/-- A simple graph. For a vertex of height h, we can use at least h
neighbors and the tree rule for pairs of branches of total length ≤ h.
There are only finitely many vertices below each prescribed height.
The distance predicate is empty for vertices in different components. -/
structure Forest (X : Type) where
  dist : X → X → ℕ → Prop
  ht : X → ℕ
  zero : ∀ {x y}, dist x y 0 ↔ x = y
  sym : ∀ {x y m}, dist x y m → dist y x m
  uniq : ∀ {x y m n}, dist x y m → dist x y n → m = n
  tri : ∀ {x y z m n}, dist x y m → dist y z n → ∃ l ≤ m+n, dist x z l
  next : ∀ {x y m}, dist x y (m+1) → ∃ z, dist x z 1 ∧ dist z y m
  height : ∀ {x y m}, dist x y m → ht x = ht y
  branch : ∀ {x a b v w m n}, dist x a (m+1) → dist x b (n+1) →
    dist x v 1 → dist v a m → dist x w 1 → dist w b n → v ≠ w →
    m+1+(n+1) ≤ ht x → dist a b (m+1+(n+1))
  rich : ∀ x, ∃ f : Fin (ht x) ↪ X, ∀ j, dist x (f j) 1
  few : ∀ h, Set.Finite {x | ht x < h}
  above : ∀ h, ∃ x, h ≤ ht x

namespace Forest

variable {X : Type} (G : Forest X)
variable {x a b u v w z a₀ a₁ b₀ b₁ : X} {d m n k l : ℕ}

theorem refl (x : X) : G.dist x x 0 := G.zero.mpr rfl

theorem short (hx : G.dist x a m) (hy : G.dist x b n) (h : G.dist a b d) :
    d ≤ m+n := by
  obtain ⟨k, hk, he⟩ := G.tri (G.sym hx) hy
  exact G.uniq h he ▸ hk

/-- If going through x would be too long, the geodesics start together. -/
theorem together (ha : G.dist x a (m+1)) (hb : G.dist x b n) (hd : G.dist a b d)
    (hv : G.dist x v 1) (he : G.dist v a m) (hr : m+1+n ≤ G.ht x) (hlt : d < m+1+n) :
    ∃ k, n = k+1 ∧ G.dist v b k := by
  cases n with
  | zero =>
    obtain rfl := G.zero.mp hb
    have := G.uniq hd (G.sym ha)
    omega
  | succ n =>
    obtain ⟨w, hw, hh⟩ := G.next hb
    by_cases h : v = w
    · exact ⟨_, rfl, h.symm ▸ hh⟩
    exact (hlt.ne (G.uniq hd (G.branch ha hb hv he hw hh h hr))).elim

/-- Two pairs with constant cross-distance cannot both distinguish x.
For a shortest counterexample all four geodesics start with the
same edge, so we can move x one step and shorten all four. -/
theorem rectangle (ha : G.dist x a₀ m) (ha' : G.dist x a₁ k)
    (hb : G.dist x b₀ n) (hb' : G.dist x b₁ l)
    (h₀₀ : G.dist a₀ b₀ d) (h₀₁ : G.dist a₀ b₁ d)
    (h₁₀ : G.dist a₁ b₀ d) (h₁₁ : G.dist a₁ b₁ d)
    (hm : m < k) (hn : n < l) (hr : k+l ≤ G.ht x) : False := by
  induction k generalizing x m n l with
  | zero => omega
  | succ k ih =>
    have ht := G.short ha hb h₀₀
    obtain ⟨v, hv, hv'⟩ := G.next ha'
    obtain ⟨n', rfl, hw⟩ := G.together ha' hb h₁₀ hv hv' (by omega) (by omega)
    obtain ⟨l', rfl, hw'⟩ := G.together ha' hb' h₁₁ hv hv' hr (by omega)
    obtain ⟨m', rfl, hu⟩ := G.together hb' ha (G.sym h₀₁) hv hw' (by omega) (by omega)
    exact ih hu hv' hw hw' (by omega) (by omega) (by rw [← G.height hv]; omega)

end Forest

end

/-! ## Transferring a single edge relative to a finite tuple -/

section

namespace Forest

variable {X I : Type} {G : Forest X}
variable {x y a b u v w z : X} {r s m n l : ℕ} {p q : I → X}

def Match (G : Forest X) (r : ℕ) (p q : I → X) (x y : X) :=
  ∀ i, ∀ k ≤ r, G.dist x (p i) k ↔ G.dist y (q i) k

def Table (G : Forest X) (r : ℕ) (p q : I → X) :=
  ∀ i, G.Match r p q (p i) (q i)

theorem Match.symm (h : G.Match r p q x y) : G.Match r q p y x :=
  fun i k hk => (h i k hk).symm

theorem Match.mono (h : G.Match s p q x y) (hr : r ≤ s) : G.Match r p q x y :=
  fun i k hk => h i k (hk.trans hr)

theorem Table.mono (h : G.Table s p q) (hr : r ≤ s) : G.Table r p q :=
  fun i => (h i).mono hr

theorem Table.symm (h : G.Table r p q) : G.Table r q p :=
  fun i => (h i).symm

/-- From x the indicated neighbor is either one step nearer a, or one
step farther away. -/
theorem away (G : Forest X) (h : G.dist x a (m+1)) (hv : G.dist x v 1)
    (hh : m+2 ≤ G.ht x) (hn : ¬G.dist v a m) : G.dist v a (m+2) := by
  obtain ⟨u, hu, hu'⟩ := G.next h
  exact G.sym (G.branch h hv hu hu' hv (G.refl _) (fun e => hn (e ▸ hu')) hh)

theorem send (ha : G.dist x a (m+1)) (hb : G.dist y b (m+1))
    (hv : G.dist x v 1) (hw : G.dist y w 1) (hz : G.dist v a m) (he : G.dist w b m)
    (hr : m ≤ r) (hx : 2*(r+1) ≤ G.ht x) (hy : 2*(r+1) ≤ G.ht y)
    (h : G.Match (r+1) p q x y) (h' : G.Match (2*(r+1)) p q a b)
    (i : I) (hn : n ≤ r) (hi : G.dist x (p i) (n+1)) :
    G.dist v (p i) n ↔ G.dist w (q i) n := by
  have hj := (h i (n+1) (by omega)).mp hi
  constructor
  · intro ht
    obtain ⟨d, hd, hd'⟩ := G.tri (G.sym hz) ht
    obtain ⟨k, hk, hk'⟩ := G.together hb hj ((h' i d (by omega)).mp hd') hw he
      (by omega) (by omega)
    rwa [Nat.succ.inj hk]
  · intro ht
    obtain ⟨d, hd, hd'⟩ := G.tri (G.sym he) ht
    obtain ⟨k, hk, hk'⟩ := G.together ha hi ((h' i d (by omega)).mpr hd') hv hz
      (by omega) (by omega)
    rwa [Nat.succ.inj hk]

def Aligned (G : Forest X) (r : ℕ) (p q : I → X) (x _y v w : X) :=
  ∀ i, ∀ n ≤ r, G.dist x (p i) (n+1) → (G.dist v (p i) n ↔ G.dist w (q i) n)

theorem Aligned.symm (he : G.Aligned r p q x y v w) (h : G.Match (r+1) p q x y) :
    G.Aligned r q p y x w v :=
  fun i n hn ht => (he i n hn ((h i (n+1) (by omega)).mpr ht)).symm

theorem Aligned.transfer (he : G.Aligned r p q x y v w)
    (hv : G.dist x v 1) (hw : G.dist y w 1)
    (hx : 2*(r+1) ≤ G.ht x) (hy : 2*(r+1) ≤ G.ht y)
    (h : G.Match (r+1) p q x y) (i : I) (hn : n ≤ r) (hi : G.dist v (p i) n) :
    G.dist w (q i) n := by
  obtain ⟨k, hk, ht⟩ := G.tri hv hi
  have hu := (h i k (by omega)).mp ht
  cases k with
  | zero =>
    rw [G.zero.mp ht] at hv
    rw [G.uniq hi (G.sym hv), ← G.zero.mp hu]
    exact G.sym hw
  | succ k =>
    have hf := he i k (by omega) ht
    by_cases h₀ : G.dist v (p i) k
    · rw [G.uniq hi h₀]; exact hf.mp h₀
    rw [G.uniq hi (G.away ht hv (by omega) h₀)]
    exact G.away hu hw (by omega) (mt hf.mpr h₀)

theorem outside [Fintype I] (G : Forest X) (q : I → X)
    (h : Fintype.card I < G.ht y) : ∃ w, G.dist y w 1 ∧ ∀ i, w ≠ q i := by
  obtain ⟨f, hf⟩ := G.rich y
  have hc : (univ.image q).card < (univ.image f).card := by
    rw [card_image_of_injective _ f.injective, card_univ, Fintype.card_fin]
    exact card_image_le.trans_lt (by simpa only [card_univ] using h)
  obtain ⟨w, hw, hq⟩ := exists_mem_notMem_of_card_lt_card hc
  obtain ⟨j, _, rfl⟩ := mem_image.mp hw
  exact ⟨_, hf j, fun i e => hq (mem_image.mpr ⟨i, mem_univ _, e.symm⟩)⟩

theorem fresh [Fintype I] (G : Forest X) (q : I → X)
    (h : Fintype.card I < G.ht y) (hy : 2*(r+1) ≤ G.ht y) :
    ∃ w, G.dist y w 1 ∧ ∀ i, ∀ n ≤ r, G.dist y (q i) (n+1) → ¬G.dist w (q i) n := by
  let P (i : I) (u : X) := G.dist y u 1 ∧
    ∃ n ≤ r, G.dist y (q i) (n+1) ∧ G.dist u (q i) n
  let f (i : I) := if h : ∃ u, P i u then h.choose else y
  obtain ⟨w, hw, he⟩ := G.outside f h
  refine ⟨w, hw, fun i n hn hd ht => ?_⟩
  have hp : ∃ u, P i u := ⟨w, hw, n, hn, hd, ht⟩
  have hh : P i (f i) := by rw [show f i = hp.choose by simp [f, hp] ]; exact hp.choose_spec
  obtain ⟨hu, k, _, hk, hk'⟩ := hh
  obtain rfl : n = k := Nat.succ.inj (G.uniq hd hk)
  have := G.branch hd hd hw ht hu hk' (he i) (by omega)
  have := G.uniq this (G.refl _)
  omega

/-- An old tuple sees a new neighbor either through a branch already
specified by some old entry, or in an unused branch. -/
theorem step [Fintype I] (ht : G.Table (2*(r+1)) p q) (h : G.Match (r+1) p q x y)
    (hx : 2*(r+1) ≤ G.ht x) (hy : 2*(r+1) ≤ G.ht y)
    (hc : Fintype.card I < G.ht y) (hv : G.dist x v 1) :
    ∃ w, G.dist y w 1 ∧ G.Match r p q v w := by
  have claim : ∃ w, G.dist y w 1 ∧ G.Aligned r p q x y v w := by
    by_cases hp : ∃ i, ∃ m ≤ r, G.dist x (p i) (m+1) ∧ G.dist v (p i) m
    · obtain ⟨i, m, hm, ha, he⟩ := hp
      have hb := (h i _ (by omega)).mp ha
      obtain ⟨w, hw, hw'⟩ := G.next hb
      exact ⟨_, hw, fun j n hn hi => send ha hb hv hw he hw' hm hx hy h (ht i) j hn hi⟩
    obtain ⟨w, hw, he⟩ := G.fresh q hc hy
    refine ⟨w, hw, fun i n hn hd => iff_of_false (fun hu => hp ⟨i, n, hn, hd, hu⟩) ?_⟩
    exact he i n hn ((h i _ (by omega)).mp hd)
  obtain ⟨w, hw, he⟩ := claim
  exact ⟨w, hw, fun i n hn => ⟨he.transfer hv hw hx hy h i hn,
    (he.symm h).transfer hw hv hy hx h.symm i hn⟩⟩

end Forest

end

/-! ## A bounded back-and-forth test -/

section

namespace Forest

variable {X I : Type} {G : Forest X}
variable {x y a b u v w z : X} {r s m n l : ℕ} {p q : I → X}

def LowEq (G : Forest X) (r : ℕ) (x y : X) :=
  G.ht x < r ∨ G.ht y < r → x = y

structure Compare (G : Forest X) (r : ℕ) (p q : I → X) : Prop where
  low : ∀ i, G.LowEq r (p i) (q i)
  table : G.Table r p q

theorem LowEq.symm (h : G.LowEq r x y) : G.LowEq r y x :=
  fun e => (h e.symm).symm

theorem LowEq.mono (h : G.LowEq s x y) (hr : r ≤ s) : G.LowEq r x y :=
  fun e => h (e.imp (fun h => h.trans_le hr) (fun h => h.trans_le hr))

theorem LowEq.large (h : G.LowEq r x y) (hx : r ≤ G.ht x) : r ≤ G.ht y := by
  by_contra! hh
  exact (not_lt_of_ge hx) (by rwa [← h (.inr hh)] at hh)

theorem Compare.mono (h : G.Compare s p q) (hr : r ≤ s) : G.Compare r p q :=
  ⟨fun i => (h.low i).mono hr, h.table.mono hr⟩

theorem Compare.symm (h : G.Compare r p q) : G.Compare r q p :=
  ⟨fun i => (h.low i).symm, h.table.symm⟩

theorem Compare.comp {J : Type} (h : G.Compare r p q) (f : J → I) :
    G.Compare r (p ∘ f) (q ∘ f) :=
  ⟨fun i => h.low (f i), fun i j => h.table (f i) (f j)⟩

theorem Compare.congr {p' q' : I → X} (h : G.Compare r p q) (he : p = p') (hf : q = q') :
    G.Compare r p' q' := he ▸ hf ▸ h

theorem Compare.cons (h : G.Compare r p q) (he : G.LowEq r x y) (ht : G.Match r p q x y) :
    G.Compare r (fun a : Option I => a.elim x p) (fun a : Option I => a.elim y q) := by
  constructor
  · rintro (_|i)
    · exact he
    · exact h.low i
  · rintro (_|i) (_|j) k hk
    · exact ⟨fun hn => (G.uniq (G.refl _) hn) ▸ G.refl y, fun hn => (G.uniq (G.refl _) hn) ▸ G.refl x⟩
    · exact ht j k hk
    · exact ⟨fun e => G.sym ((ht i k hk).mp (G.sym e)),
        fun e => G.sym ((ht i k hk).mpr (G.sym e))⟩
    · exact h.table i j k hk

variable [Fintype I]

theorem follow (i : I) (hp : G.dist x (p i) n) (h : G.Table s p q)
    (hr : 2*(r+n+1) ≤ s) (hx : s ≤ G.ht x) (hy : s ≤ G.ht (q i))
    (hc : Fintype.card I < s) :
    ∃ y, s ≤ G.ht y ∧ G.Match r p q x y := by
  induction n generalizing r x with
  | zero =>
    rw [G.zero.mp hp]
    exact ⟨q i, hy, (h i).mono (by omega)⟩
  | succ n ih =>
    obtain ⟨v, hv, hh⟩ := G.next hp
    obtain ⟨w, hw, hw'⟩ := ih (r := r+1) hh (by omega) ((G.height hv) ▸ hx)
    obtain ⟨y, he, hf⟩ := step (h.mono (by omega)) hw'
      (by rw [← G.height hv]; omega) (by omega) (by omega) (G.sym hv)
    exact ⟨y, (G.height he) ▸ hw, hf⟩

def threshold (I : Type) [Fintype I] (r : ℕ) := 4*r + 2 + Fintype.card I

theorem Compare.extend (h : G.Compare (threshold I r) p q) (x : X) :
    ∃ y, G.LowEq r x y ∧ G.Match r p q x y := by
  let s := threshold I r
  have hs : 4*r+2 ≤ s := by unfold s threshold; omega
  have hc : Fintype.card I < s := by unfold s threshold; omega
  change G.Compare s p q at h
  by_cases hx : G.ht x < s
  · refine ⟨x, fun _ => rfl, fun i k _ => ⟨fun he => ?_, fun he => ?_⟩⟩
    · have heq := h.low i (.inl (by rwa [← G.height he]))
      exact heq ▸ he
    · have heq := h.low i (.inr (by rwa [← G.height he]))
      exact heq.symm ▸ he
  replace hx := le_of_not_gt hx
  by_cases ht : ∃ i, ∃ n ≤ r, G.dist x (p i) n
  · obtain ⟨i, n, hn, he⟩ := ht
    have hy := (h.low i).large (show s ≤ G.ht (p i) by rwa [← G.height he])
    obtain ⟨y, hy', hh⟩ := follow (r := r) i he h.table (by omega) hx hy hc
    exact ⟨y, fun _ => by omega, hh⟩
  obtain ⟨y, hy⟩ := G.above (s + (univ.sup (G.ht ∘ q)) + 1)
  refine ⟨y, fun _ => by omega, fun i n hn => iff_of_false (fun hd => ht ⟨i, n, hn, hd⟩) ?_⟩
  intro hd
  have hh : G.ht (q i) ≤ univ.sup (G.ht ∘ q) := le_sup (f := G.ht ∘ q) (mem_univ i)
  rw [G.height hd] at hy
  omega

theorem Compare.extend_cons (h : G.Compare (threshold I r) p q) (x : X) :
    ∃ y, G.Compare r (fun a : Option I => a.elim x p) (fun a : Option I => a.elim y q) := by
  obtain ⟨y, hy, he⟩ := h.extend x
  exact ⟨_, (h.mono (by unfold threshold; omega)).cons hy he⟩

end Forest

end

/-! ## Every first-order test reduces to a bounded distance profile -/

section

/-- There is just one binary relation, and no function symbols. -/
inductive Symbol : ℕ → Type
  | adj : Symbol 2

def language : Language.{0, 0} := ⟨fun _ => Empty, Symbol⟩

abbrev edge : language.Relations 2 := Symbol.adj

def adjacency : language.Formula (Fin 1 ⊕ Fin 1) :=
  edge.formula ![.var (.inl 0), .var (.inr 0)]

theorem isVar {I : Type} (t : language.Term I) : ∃ i, t = .var i := by
  cases t with
  | var i => exact ⟨_, rfl⟩
  | func f _ => exact Empty.elim f

namespace Forest

variable {X I : Type} {G : Forest X}
variable {x y a b u v w z : X} {r s m n l : ℕ} {p q : I → X}

@[instance_reducible] def model (G : Forest X) : language.Structure X where
  funMap f := Empty.elim f
  RelMap
    | .adj => fun a => G.dist (a 0) (a 1) 1

def Interprets (G : Forest X) [language.Structure X] :=
  ∀ a : Fin 2 → X, Structure.RelMap edge a ↔ G.dist (a 0) (a 1) 1

theorem interprets_model (G : Forest X) : @Interprets X G G.model := fun _ => Iff.rfl

variable {a b : I → X} {v w : Fin n → X}

/-- Extend the assignment under the next binder. -/
theorem Compare.snoc [Fintype I]
    (h : G.Compare (threshold (I ⊕ Fin n) r) (Sum.elim a v) (Sum.elim b w)) (x : X) :
    ∃ y, G.Compare r (Sum.elim a (Fin.snoc v x)) (Sum.elim b (Fin.snoc w y)) := by
  obtain ⟨y, hy⟩ := h.extend_cons x
  let f : I ⊕ Fin (n+1) → Option (I ⊕ Fin n) :=
    Sum.elim (some ∘ Sum.inl) (Fin.snoc (some ∘ Sum.inr) none)
  have eq (a : I → X) (v : Fin n → X) (x : X) :
      (fun i : Option (I ⊕ Fin n) => i.elim x (Sum.elim a v)) ∘ f =
        Sum.elim a (Fin.snoc v x) := by
    funext i
    rcases i with i|i
    · rfl
    · cases i using Fin.lastCases <;> simp [f]
  exact ⟨y, (hy.comp f).congr (eq a v x) (eq b w y)⟩

variable [language.Structure X]

theorem adj_iff (hG : G.Interprets) (x y : Fin 1 → X) :
    Holds adjacency x y ↔ G.dist (x 0) (y 0) 1 := by
  rw [Holds, adjacency, Formula.realize_rel, hG]
  rfl

theorem bounded [Fintype I] (hG : G.Interprets) (φ : language.BoundedFormula I n) :
    ∃ r, ∀ (a b : I → X) (v w : Fin n → X), G.Compare r (Sum.elim a v) (Sum.elim b w) →
      (φ.Realize a v ↔ φ.Realize b w) := by
  induction φ with
  | falsum => exact ⟨0, fun _ _ _ _ _ => Iff.rfl⟩
  | equal t t' =>
    obtain ⟨i, rfl⟩ := isVar t
    obtain ⟨j, rfl⟩ := isVar t'
    refine ⟨0, fun a b v w h => ?_⟩
    have he := h.table i j 0 le_rfl
    rw [G.zero, G.zero] at he
    exact he
  | rel R t =>
    change Symbol _ at R
    cases R
    obtain ⟨i, hi⟩ := isVar (t 0)
    obtain ⟨j, hj⟩ := isVar (t 1)
    refine ⟨1, fun a b v w h => ?_⟩
    simp only [BoundedFormula.Realize]
    change Structure.RelMap edge _ ↔ Structure.RelMap edge _
    rw [hG, hG]
    simp only [hi, hj]
    exact h.table i j 1 le_rfl
  | imp φ ψ ih jh =>
    obtain ⟨r, hr⟩ := ih
    obtain ⟨s, hs⟩ := jh
    refine ⟨max r s, fun a b v w h => ?_⟩
    exact imp_congr (hr _ _ _ _ (h.mono (le_max_left _ _)))
      (hs _ _ _ _ (h.mono (le_max_right _ _)))
  | @all n φ ih =>
    obtain ⟨r, hr⟩ := ih
    refine ⟨threshold (I ⊕ Fin n) r, fun a b v w h => ?_⟩
    rw [BoundedFormula.realize_all, BoundedFormula.realize_all]
    constructor
    · intro ha y
      obtain ⟨x, hx⟩ := h.symm.snoc y
      exact (hr _ _ _ _ hx).mpr (ha x)
    · intro hb x
      obtain ⟨y, hy⟩ := h.snoc x
      exact (hr _ _ _ _ hy).mpr (hb y)

theorem local_form [Fintype I] (hG : G.Interprets) (φ : language.Formula I) :
    ∃ r, ∀ (a b : I → X), G.Compare r a b → (φ.Realize a ↔ φ.Realize b) := by
  obtain ⟨r, hr⟩ := bounded hG φ
  refine ⟨r, fun a b h => ?_⟩
  let f := Sum.elim (id : I → I) (Fin.elim0 : Fin 0 → I)
  have he (a : I → X) : a ∘ f = Sum.elim a (default : Fin 0 → X) := by
    ext i
    cases i with
    | inl => rfl
    | inr j => exact Fin.elim0 j
  exact hr _ _ _ _ ((h.comp f).congr (he a) (he b))

end Forest

end

/-! ## Approximation of models of a complete theory in one fixed structure -/

section

variable {L : Language.{0, 0}} {X A I : Type} [L.Structure X] [L.Structure A]
  [Nonempty X] [Nonempty A]

/-- Choose simultaneous approximate realizations in the original model.
We use the same ultrafilter for all tuples and formulas. -/
theorem diagram (L : Language.{0, 0}) (X A : Type) [L.Structure X] [L.Structure A]
    [Nonempty X] [Nonempty A] [A ⊨ L.completeTheory X] :
    ∃ u : Ultrafilter (A → X), ∀ {I : Type} (φ : L.Formula I) (a : I → A),
      ∀ᶠ f in u.toFilter, φ.Realize (f ∘ a) ↔ φ.Realize a := by
  let F := {φ : L.Formula A // φ.Realize id}
  have finite (s : Finset F) : ∃ f : A → X, ∀ ψ ∈ s, ψ.val.Realize f := by
    let θ := Formula.iInf fun i : ↥s => i.val.val
    have ht : θ.Realize id := Formula.realize_iInf.mpr fun i => i.val.property
    let a : Empty → A := default
    let b : Empty → X := default
    have he : Same L a b := Same.empty (completeTheory.isComplete L X)
    have hh : Test (θ.relabel (Sum.inr : A → Empty ⊕ A)) a id := by
      rw [Test, Formula.realize_relabel]
      exact ht
    obtain ⟨f, hf⟩ := he.obtain_test hh
    rw [Test, Formula.realize_relabel] at hf
    exact ⟨f, fun ψ hψ => Formula.realize_iInf.mp hf ⟨ψ, hψ⟩⟩
  choose f hf using finite
  let w := Ultrafilter.of (atTop : Filter (Finset F))
  have pos (ψ : L.Formula A) (hψ : ψ.Realize id) :
      ∀ᶠ t in w.toFilter, ψ.Realize (f t) := by
    let i : F := ⟨ψ, hψ⟩
    have hs : ∀ᶠ t : Finset F in w, {i} ⊆ t :=
      (eventually_ge_atTop ({i} : Finset F)).filter_mono (Ultrafilter.of_le _)
    exact hs.mono fun t ht => hf _ i (ht (mem_singleton_self _))
  refine ⟨w.map f, fun {I} φ a => ?_⟩
  change ∀ᶠ e in Filter.map f w.toFilter, φ.Realize (e ∘ a) ↔ φ.Realize a
  rw [eventually_map]
  by_cases h : φ.Realize a
  · have ht : (φ.relabel a).Realize id := by rw [Formula.realize_relabel]; exact h
    filter_upwards [pos _ ht] with t hh
    rw [Formula.realize_relabel] at hh
    exact iff_of_true hh h
  · have ht : (φ.relabel a).not.Realize id := by
      rw [Formula.realize_not, Formula.realize_relabel]; exact h
    filter_upwards [pos _ ht] with t hh
    rw [Formula.realize_not, Formula.realize_relabel] at hh
    exact iff_of_false hh h

theorem original_grid {k n r : ℕ} (X : Type) [L.Structure X] [Nonempty X]
    {φ : L.Formula (Fin 1 ⊕ Fin k)} (h : Grid (L.completeTheory X) ∅ φ r n) :
    ∃ b : Fin r → Fin n → Fin k → X, ∀ g : Fin r → Fin n,
      ∃ x : Fin 1 → X, ∀ i j, Holds φ x (b i j) ↔ g i = j := by
  obtain ⟨A, b, hb⟩ := h
  choose x _ hx using hb
  obtain ⟨u, hu⟩ := diagram L X A
  have done : ∀ᶠ f in u.toFilter, ∀ (g : Fin r → Fin n) i j,
      Holds φ (f ∘ x g) (f ∘ b i j) ↔ g i = j := by
    refine eventually_all.mpr fun g => eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
    filter_upwards [hu φ (Sum.elim (x g) (b i j))] with f hf
    have e := comp_elim f (x g) (b i j)
    rw [e] at hf
    exact hf.trans (hx _ _ _)
  obtain ⟨f, hf⟩ := done.exists
  exact ⟨fun i j => f ∘ b i j, fun g => ⟨f ∘ x g, hf g⟩⟩

end

/-! ## Two independent rows would force a forbidden rectangle -/

section

namespace Forest

variable {X I : Type} {G : Forest X}
variable {x y a b u v w z : X} {r s m n l : ℕ} {p q : I → X}

/-- A finite color records the low vertices and the distances up to r. -/
def Color (G : Forest X) (I : Type) (r : ℕ) :=
  (I → Option {x // G.ht x < r}) × (I → I → Fin (r+1) → Prop)

instance colorFinite [Finite I] : Finite (G.Color I r) := by
  have : Finite {x // G.ht x < r} := G.few r
  unfold Color
  infer_instance

instance colorInhabited : Nonempty (G.Color I r) :=
  ⟨fun _ => none, fun _ _ _ => True⟩

noncomputable def color (G : Forest X) (r : ℕ) (p : I → X) : G.Color I r :=
  (fun i => if h : G.ht (p i) < r then some ⟨_, h⟩ else none,
    fun i j k => G.dist (p i) (p j) k)

theorem of_color (h : G.color r p = G.color r q) : G.Compare r p q := by
  unfold color at h
  obtain ⟨he, hf⟩ := Prod.mk.inj h
  refine ⟨fun i hi => ?_, fun i j k hk => ?_⟩
  · have hh := congrFun he i
    split at hh <;> split at hh
    · exact congrArg Subtype.val (Option.some.inj hh)
    · contradiction
    · contradiction
    · omega
  · exact iff_of_eq (congrFun (congrFun (congrFun hf i) j) ⟨k, by omega⟩)

variable [language.Structure X] {k : ℕ}

omit [language.Structure X] in
theorem Compare.obj (h : G.Compare r p q) {a : Fin 1 → X} (hm : G.Match r p q (a 0) (a 0)) :
    G.Compare r (Sum.elim a p) (Sum.elim a q) := by
  let f : Fin 1 ⊕ I → Option I := Sum.elim (fun _ => none) some
  have he (p : I → X) : (fun i : Option I => i.elim (a 0) p) ∘ f = Sum.elim a p := by
    funext i
    cases i with
    | inl j => rw [Subsingleton.elim j 0]; rfl
    | inr => rfl
  exact ((h.cons (fun _ => rfl) hm).comp f).congr (he p) (he q)

theorem change_distance (φ : language.Formula (Fin 1 ⊕ Fin k))
    (hr : ∀ u v, G.Compare r u v → (φ.Realize u ↔ φ.Realize v))
    (a : Fin 1 → X) (b : Fin 2 → Fin k → X) (ht : Holds φ a (b 0)) (hf : ¬Holds φ a (b 1))
    (hc : G.Compare r (b 0) (b 1)) :
    ∃ i j : Fin 2, ∃ z, ∃ m ≤ r, G.dist (a 0) (b i z) m ∧ ¬G.dist (a 0) (b j z) m := by
  by_contra! hn
  exact hf ((hr _ _ (hc.obj (a := a) fun z m hm => ⟨hn 0 1 z m hm, hn 1 0 z m hm⟩)).mp ht)

omit [language.Structure X] in
theorem forbid {a a' b b' : X}
    (ha : G.dist x a m) (ha' : ¬G.dist x a' m) (hb : G.dist x b n) (hb' : ¬G.dist x b' n)
    (he : G.LowEq (6*r) a a') (hm : m ≤ r) (hn : n ≤ r)
    (hd : ∀ d ≤ 6*r, G.dist a b d → G.dist a b' d ∧ G.dist a' b d ∧ G.dist a' b' d) :
    False := by
  have hx : 6*r ≤ G.ht x := by
    by_contra! hx
    apply ha'
    rw [← he (.inl (by rwa [← G.height ha]))]
    exact ha
  obtain ⟨d, hd', h₀₀⟩ := G.tri (G.sym ha) hb
  obtain ⟨h₀₁, h₁₀, h₁₁⟩ := hd _ (by omega) h₀₀
  obtain ⟨u, hu, hu'⟩ := G.tri hb (G.sym h₁₀)
  obtain ⟨v, hv, hv'⟩ := G.tri ha h₀₁
  have hne : m ≠ u := by rintro rfl; contradiction
  have hne' : n ≠ v := by rintro rfl; contradiction
  rcases hne.lt_or_gt with h|h <;> rcases hne'.lt_or_gt with e|e
  · exact G.rectangle ha hu' hb hv' h₀₀ h₀₁ h₁₀ h₁₁ h e (by omega)
  · exact G.rectangle ha hu' hv' hb h₀₁ h₀₀ h₁₁ h₁₀ h e (by omega)
  · exact G.rectangle hu' ha hb hv' h₁₀ h₁₁ h₀₀ h₀₁ h e (by omega)
  · exact G.rectangle hu' ha hv' hb h₁₁ h₁₀ h₀₁ h₀₀ h e (by omega)

/-- The index tuples of a rectangle have the same profile. -/
theorem choose_rows (φ : language.Formula (Fin 1 ⊕ Fin k)) (r : ℕ) (G : Forest X)
    [Nonempty X] (hg : ∀ n, Grid (language.completeTheory X) ∅ φ 2 n) :
    ∃ (a : Fin 1 → X) (b : Fin 2 → Fin 2 → Fin k → X),
      (∀ i, Holds φ a (b i 0) ∧ ¬Holds φ a (b i 1)) ∧
      ∀ f g : Fin 2 → Fin 2, G.Compare r (fun t : Fin 2 × Fin k => b t.1 (f t.1) t.2)
        (fun t : Fin 2 × Fin k => b t.1 (g t.1) t.2) := by
  obtain ⟨N, hN⟩ := Block.ramsey_rect (G.Color (Fin 2 × Fin k) r) 2 1 2
  obtain ⟨c, hc⟩ := original_grid X (hg N)
  obtain ⟨u, h, hu, hh⟩ := hN (fun v => G.color r
    (fun t : Fin 2 × Fin k => c t.1 (v t.1 0) t.2))
  obtain ⟨a, ha⟩ := hc (fun i => u i 0)
  refine ⟨a, fun i j => c i (u i j), fun i => ?_, fun f g => ?_⟩
  · exact ⟨(ha i _).mpr rfl, fun h => Fin.zero_ne_one ((hu i).injective ((ha i _).mp h))⟩
  have eq (f : Fin 2 → Fin 2) :
      G.color r (fun t : Fin 2 × Fin k => c t.1 (u t.1 (f t.1)) t.2) = h :=
    hh (fun i _ => f i) (fun _ _ _ he => (he.ne (Subsingleton.elim _ _)).elim)
  exact of_color ((eq f).trans (eq g).symm)

/-- Every depth-two ICT pattern would give a forbidden rectangle on
a finite set of vertices of the original graph. -/
theorem no_two [Nonempty X] (hG : G.Interprets) :
    ¬Depth (language.completeTheory X) (∅ : Set (language.Formula (Fin 1))) 2 := by
  intro hd
  obtain ⟨k, φ, hg⟩ := hd.uniform (by decide)
  obtain ⟨r, hr⟩ := local_form hG φ
  obtain ⟨a, b, hb, h⟩ := choose_rows φ (6*r) G hg
  have subj (i j j' : Fin 2) : G.Compare (6*r) (b i j) (b i j') :=
    (h (fun _ => j) (fun _ => j')).comp (Prod.mk i)
  have choose (i : Fin 2) := change_distance φ hr a (b i)
    (hb i).1 (hb i).2 ((subj i 0 1).mono (by omega))
  obtain ⟨i, i', t, m, hm, ha, ha'⟩ := choose 0
  obtain ⟨j, j', s, n, hn, hb, hb'⟩ := choose 1
  apply forbid ha ha' hb hb' ((subj 0 i i').low t) hm hn
  intro d hl he
  have each (u v : Fin 2) : G.dist (b 0 u t) (b 1 v s) d :=
    ((h ![i, j] ![u, v]).table (0, t) (1, s) d hl).mp he
  exact ⟨each i j',each i' j, each i' j'⟩

omit [language.Structure X] in
theorem infinite (G : Forest X) : Infinite X := by
  refine ⟨fun h => ?_⟩
  let _ := Fintype.ofFinite X
  obtain ⟨x, hx⟩ := G.above (univ.sup G.ht + 1)
  have := le_sup (f := G.ht) (mem_univ x)
  omega

theorem rank [Nonempty X] (hG : G.Interprets) :
    HasRank (language.completeTheory X) (∅ : Set (language.Formula (Fin 1))) 1 :=
  ⟨depth_one_full ⟨Theory.ModelType.of _ X, G.infinite⟩, no_two hG⟩

end Forest

end

/-! ## Distances and branches in an ultralimit -/

section

namespace Forest

variable {X J I : Type} {G : Forest X} {u : Ultrafilter J}
  {x y v w a b : J → X} {p : I → J → X} {m n r : ℕ}

def Far (G : Forest X) (u : Ultrafilter J) (x : J → X) :=
  ∀ h, ∀ᶠ j in u, h ≤ G.ht (x j)

def At (G : Forest X) (u : Ultrafilter J) (x y : J → X) (m : ℕ) :=
  ∀ᶠ j in u, G.dist (x j) (y j) m

def profile (G : Forest X) (u : Ultrafilter J) (p : I → J → X) (x : J → X) : Set (I × ℕ) :=
  {t | G.At u x (p t.1) t.2}

theorem At.symm (h : G.At u x y n) : G.At u y x n := h.mono fun _ hj => G.sym hj

theorem At.far (h : G.At u x y n) (hx : G.Far u x) : G.Far u y := by
  intro r
  filter_upwards [h, hx r] with j hj hr
  rwa [← G.height hj]

theorem At.first [Nonempty X] (h : G.At u x y (n+1)) :
    ∃ z, G.At u x z 1 ∧ G.At u z y n := by
  obtain ⟨z, hz⟩ := eventual_choice (h.mono fun _ hj => G.next hj)
  exact ⟨z, hz.mono fun _ hj => hj.1, hz.mono fun _ hj => hj.2⟩

theorem prof {x y : J → X} (h : G.profile u p x = G.profile u p y) (i : I) (n : ℕ) :
    G.At u x (p i) n ↔ G.At u y (p i) n :=
  Set.ext_iff.mp h (i, n)

theorem pf_eq (h : ∀ᶠ j in u, x j = y j) :
    G.profile u p x = G.profile u p y := by
  ext ⟨i, n⟩
  exact eventually_congr (h.mono fun j he =>
    show G.dist (x j) (p i j) n ↔ G.dist (y j) (p i j) n by rw [he])

/-- A step towards one anchor is also towards another just when the two
geodesics have a common first edge. Both anchors are fixed parameters. -/
theorem enter (h : G.profile u p x = G.profile u p y) (hy : G.Far u y)
    (hw : G.At u y w 1) {i j : I}
    (hi : G.At u x (p i) (m+1)) (hi' : G.At u v (p i) m)
    (hi'' : G.At u w (p i) m) (hj : G.At u x (p j) (n+1))
    (hj' : G.At u v (p j) n) : G.At u w (p j) n := by
  have h₁ := (prof h i _).mp hi
  have h₂ := (prof h j _).mp hj
  filter_upwards [h₁, h₂, hi',hi'',hj',hw, hy (m+1+(n+1))] with t ha hb ht he hz hw' hr
  obtain ⟨d, hd, hh⟩ := G.tri (G.sym ht) hz
  obtain ⟨k, hk, hk'⟩ := G.together ha hb hh hw' he hr (by omega)
  rwa [Nat.succ.inj hk]

/-- A tag is either the index and distance of one anchor approached by
the step, or none if the step is away from all anchors. -/
def Closer (G : Forest X) (u : Ultrafilter J) (p : I → J → X) (x v : J → X) (t : I × ℕ) :=
  G.At u x (p t.1) (t.2+1) ∧ G.At u v (p t.1) t.2

noncomputable def tag (G : Forest X) (u : Ultrafilter J) (p : I → J → X) (x v : J → X) :=
  if h : ∃ t, G.Closer u p x v t then some h.choose else none

theorem common (h : G.profile u p x = G.profile u p y)
    (ht : G.tag u p x v = G.tag u p y w) (hy : G.Far u y)
    (hw : G.At u y w 1) (i : I)
    (hi : G.At u x (p i) (n+1)) (he : G.At u v (p i) n) :
    G.At u w (p i) n := by
  have hh : ∃ t, G.Closer u p x v t := ⟨(i, n), hi, he⟩
  unfold tag at ht
  rw [dite_eq_left hh] at ht
  split at ht
  · rename_i ht'
    have hz := hh.choose_spec
    have hs := ht'.choose_spec
    rw [← Option.some.inj ht] at hs
    exact enter h hy hw hz.1 hz.2 hs.2 hi he
  · contradiction

theorem At.tri (h : G.At u x v m) (h' : G.At u v y n) :
    ∃ k ≤ m+n, G.At u x y k := by
  have he : ∀ᶠ j in u, ∃ k ∈ Set.Iic (m+n), G.dist (x j) (y j) k :=
    (h.and h').mono fun j hj => G.tri hj.1 hj.2
  exact (Ultrafilter.eventually_exists_mem_iff (Set.finite_Iic _)).mp he

theorem At.uniq (h : G.At u x v m) (h' : G.At u x v n) : m = n :=
  let ⟨_, hv, hv'⟩ := (h.and h').exists
  G.uniq hv hv'

theorem At.away (h : G.At u x a (m+1)) (hv : G.At u x v 1) (hx : G.Far u x)
    (he : ¬G.At u v a m) : G.At u v a (m+2) := by
  have ht : ∀ᶠ j in u, ¬G.dist (v j) (a j) m := Ultrafilter.eventually_not.mpr he
  filter_upwards [h, hv, hx (m+2), ht] with j ha hb hc hd
  exact G.away ha hb hc hd

theorem child_one (h : G.profile u p x = G.profile u p y)
    (ht : G.tag u p x v = G.tag u p y w) (hx : G.Far u x) (hy : G.Far u y)
    (hv : G.At u x v 1) (hw : G.At u y w 1) (i : I)
    (hd : G.At u v (p i) n) : G.At u w (p i) n := by
  obtain ⟨k, _, he⟩ := hv.tri hd
  have hi := (prof h _ _).mp he
  cases k with
  | zero =>
    have hu : G.At u v (p i) 1 := by
      filter_upwards [he, hv] with j hj hv'
      rw [← G.zero.mp hj]
      exact G.sym hv'
    rw [hd.uniq hu]
    filter_upwards [hi, hw] with j hj hw'
    rw [← G.zero.mp hj]
    exact G.sym hw'
  | succ k =>
    by_cases hn : G.At u v (p i) k
    · rw [hd.uniq hn]
      exact common h ht hy hw i he hn
    rw [hd.uniq (he.away hv hx hn)]
    exact hi.away hw hy (fun he' => hn (common h.symm ht.symm hx hv i hi he'))

theorem child (h : G.profile u p x = G.profile u p y)
    (ht : G.tag u p x v = G.tag u p y w) (hx : G.Far u x) (hy : G.Far u y)
    (hv : G.At u x v 1) (hw : G.At u y w 1) : G.profile u p v = G.profile u p w := by
  ext ⟨i, n⟩
  exact ⟨fun hd => child_one h ht hx hy hv hw i hd,
    fun hd => child_one h.symm ht.symm hy hx hw hv i hd⟩

end Forest

end

/-! ## Countably many possible distance profiles -/

section

/-- Count the image of g by a set of codes. -/
theorem by_code {A B C : Type} {g : A → B} {f : A → C} {S : Set A} {T : Set C}
    (ht : T.Countable) (hf : ∀ x ∈ S, f x ∈ T)
    (he : ∀ x ∈ S, ∀ y ∈ S, f x = f y → g x = g y) : (g '' S).Countable := by
  have : Countable T := ht
  have ex (b : ↥(g '' S)) : ∃ x ∈ S, g x = b.val := b.property
  choose a ha ea using ex
  let u : ↥(g '' S) → T := fun i => ⟨f (a i), hf _ (ha i)⟩
  have inj : Function.Injective u := by
    intro i j h
    have e := he _ (ha i) _ (ha j) (congrArg Subtype.val h)
    exact Subtype.ext ((ea i).symm.trans (e.trans (ea j)))
  exact inj.countable

namespace Forest

variable {X J I : Type} {G : Forest X} {u : Ultrafilter J}
  {x y v w a b : J → X} {p : I → J → X} {m n r : ℕ}

def profiles (G : Forest X) (u : Ultrafilter J) (p : I → J → X) (a : J → X) (n : ℕ) :=
  G.profile u p '' {x | G.Far u x ∧ G.At u x a n}

theorem profiles_count [Countable I] [Nonempty X] (G : Forest X) (u : Ultrafilter J)
    (p : I → J → X) (a : J → X) (n : ℕ) : (G.profiles u p a n).Countable := by
  induction n with
  | zero =>
    apply (Set.countable_singleton (G.profile u p a)).mono
    rintro _ ⟨x, ⟨_, he⟩, rfl⟩
    exact pf_eq (he.mono fun _ hj => G.zero.mp hj)
  | succ n ih =>
    let S := {z : (J → X) × (J → X) | G.Far u z.1 ∧ G.At u z.1 a n ∧ G.At u z.1 z.2 1}
    let f := fun z : (J → X) × (J → X) => (G.profile u p z.1, G.tag u p z.1 z.2)
    let g := fun z : (J → X) × (J → X) => G.profile u p z.2
    have ht := ih.prod (Set.countable_univ (α := Option (I × ℕ)))
    have hc : (g '' S).Countable := by
      apply by_code (f := f) ht
      · exact fun z hz => ⟨⟨_, ⟨hz.1, hz.2.1⟩, rfl⟩, Set.mem_univ _⟩
      intro z hz z' hz' he
      exact child (congrArg Prod.fst he) (congrArg Prod.snd he) hz.1 hz'.1 hz.2.2 hz'.2.2
    apply hc.mono
    rintro _ ⟨x, ⟨hx, he⟩, rfl⟩
    obtain ⟨v, hv, hv'⟩ := he.first
    exact ⟨(v, x), ⟨hv.far hx, hv',hv.symm⟩, rfl⟩

/-- A nonempty profile has a coordinate with a finite distance. -/
theorem profiles_all [Countable I] [Nonempty X] (G : Forest X) (u : Ultrafilter J)
    (p : I → J → X) : (G.profile u p '' {x | G.Far u x}).Countable := by
  have hc : (⋃ i, ⋃ n, G.profiles u p (p i) n).Countable :=
    Set.countable_iUnion fun i => Set.countable_iUnion fun n => G.profiles_count u p _ n
  apply (hc.insert ∅).mono
  rintro _ ⟨x, hx, rfl⟩
  by_cases he : G.profile u p x = ∅
  · exact .inl he
  obtain ⟨⟨i, n⟩, hi⟩ := Set.nonempty_iff_ne_empty.mpr he
  exact .inr (Set.mem_iUnion.mpr ⟨i, Set.mem_iUnion.mpr ⟨n, x, ⟨hx, hi⟩, rfl⟩⟩)

theorem countable (G : Forest X) : Countable X := by
  rw [← Set.countable_univ_iff]
  exact (Set.countable_iUnion (fun i => (G.few i).countable)).mono
    (fun x _ => Set.mem_iUnion.mpr ⟨G.ht x+1, Nat.lt_succ_self _⟩)

theorem standard (hx : ¬G.Far u x) : ∃ v : X, ∀ᶠ j in u, x j = v := by
  unfold Far at hx
  push Not at hx
  obtain ⟨h, he⟩ := hx
  have hh : ∀ᶠ j in u, ∃ a ∈ {z | G.ht z < h}, x j = a :=
    he.mono fun j hj => ⟨_, hj, rfl⟩
  obtain ⟨a, _, ha⟩ := (Ultrafilter.eventually_exists_mem_iff (G.few h)).mp hh
  exact ⟨a, ha⟩

noncomputable def address (G : Forest X) (u : Ultrafilter J) (p : I → J → X) (x : J → X) :
    X ⊕ Set (I × ℕ) :=
  if hx : G.Far u x then .inr (G.profile u p x) else .inl (standard hx).choose

theorem count_addresses [Countable I] [Nonempty X] (G : Forest X) (u : Ultrafilter J)
    (p : I → J → X) : (Set.range (G.address u p)).Countable := by
  have := G.countable
  have hi := Set.countable_range (Sum.inl : X → X ⊕ Set (I × ℕ))
  have hj := (G.profiles_all u p).image (Sum.inr : Set (I × ℕ) → X ⊕ Set (I × ℕ))
  apply (hi.union hj).mono
  rintro _ ⟨x, rfl⟩
  unfold address
  split
  · rename_i hx; exact Or.inr ⟨_, ⟨x, hx, rfl⟩, rfl⟩
  · exact Or.inl ⟨_, rfl⟩

theorem address_eq (he : G.address u p x = G.address u p y) :
    G.profile u p x = G.profile u p y ∧ ∀ r, ∀ᶠ j in u, G.LowEq r (x j) (y j) := by
  unfold address at he
  split at he <;> split at he
  · rename_i hx hy
    refine ⟨Sum.inr.inj he, fun r => ?_⟩
    filter_upwards [hx r, hy r] with j hj hj'
    exact fun h => (h.elim (not_lt_of_ge hj) (not_lt_of_ge hj')).elim
  · contradiction
  · contradiction
  · rename_i hx hy
    have hh : ∀ᶠ j in u, x j = y j := by
      filter_upwards [(standard hx).choose_spec, (standard hy).choose_spec] with j hi hj
      exact hi.trans ((Sum.inl.inj he).trans hj.symm)
    exact ⟨pf_eq hh, fun _ => hh.mono fun _ hj _ => hj⟩

end Forest

end

/-! ## Omega-stability over every countable set of parameters -/

section

def oneType {L : Language.{0, 0}} {A I : Type} [L.Structure A] (a : I → A) (x : A) :
    Set (L.Formula (I ⊕ Unit)) :=
  {φ | φ.Realize (Sum.elim a fun _ => x)}

/-- All complete one-types over an arbitrary countable parameter set,
allowing witnesses in any elementary extension. -/
def OmegaStable {L : Language.{0, 0}} (T : L.Theory) : Prop :=
  ∀ (A : T.ModelType.{0, 0, 0}) (I : Type) [Countable I] (a : I → A),
    {t | ∃ (B : T.ModelType.{0, 0, 0}) (e : A ↪ₑ[L] B) (x : B), oneType (L := L) (e ∘ a) x = t}.Countable

theorem omegaStable_of_realized {L : Language.{0, 0}} {T : L.Theory} (hc : T.IsComplete)
    (h : ∀ (A : T.ModelType.{0, 0, 0}) (I : Type) [Countable I] (a : I → A),
      (Set.range (oneType (L := L) a)).Countable) : OmegaStable T := by
  obtain ⟨U, hU⟩ := has_common_model hc
  intro A I _ a
  obtain ⟨b, hb⟩ := hU.copy hc a
  apply (h U I b).mono
  rintro _ ⟨B, e, x, rfl⟩
  obtain ⟨z, hz⟩ := hU.copy_over ((Same.map e a).symm.trans hb) (fun _ : Unit => x)
  refine ⟨z (),?_⟩
  ext φ
  have he : (fun _ : Unit => z ()) = z := by funext i; cases i; rfl
  exact (show φ.Realize (Sum.elim b fun _ : Unit => z ()) ↔
    φ.Realize (Sum.elim (e ∘ a) fun _ : Unit => x) by rw [he]; exact (hz φ).symm)

theorem event_iff {J : Type} {u : Ultrafilter J} {P Q : J → Prop}
    (h : (∀ᶠ i in u, P i) ↔ ∀ᶠ i in u, Q i) : ∀ᶠ i in u, P i ↔ Q i := by
  by_cases he : ∀ᶠ i in u, P i
  · exact (he.and (h.mp he)).mono fun _ hi => iff_of_true hi.1 hi.2
  exact ((Ultrafilter.eventually_not.mpr he).and (Ultrafilter.eventually_not.mpr (mt h.mpr he))).mono
    fun _ hi => iff_of_false hi.1 hi.2

namespace Forest

variable {X J I : Type} {G : Forest X} {u : Ultrafilter J}
  {x y v w a b : J → X} {p : I → J → X} {m n r : ℕ}

def adjoin (p : I → J → X) (x : J → X) (j : J) :=
  Sum.elim (fun i => p i j) (fun _ : Unit => x j)

theorem agree (he : G.address u p x = G.address u p y) (r : ℕ)
    {B : Type} [Finite B] (f : B → I ⊕ Unit) :
    ∀ᶠ j in u, G.Compare r (adjoin p x j ∘ f) (adjoin p y j ∘ f) := by
  obtain ⟨hp, hl⟩ := address_eq he
  have hab (b c : I ⊕ Unit) (n : ℕ) :
      ∀ᶠ j in u, G.dist (adjoin p x j b) (adjoin p x j c) n ↔
        G.dist (adjoin p y j b) (adjoin p y j c) n := by
    cases b with
    | inl i =>
      cases c with
      | inl k => exact Eventually.of_forall fun _ => Iff.rfl
      | inr =>
        have hv : G.At u x (p i) n ↔ G.At u y (p i) n := prof hp i n
        apply event_iff
        exact ⟨fun hj => (hv.mp (At.symm hj)).symm, fun hj => (hv.mpr (At.symm hj)).symm⟩
    | inr =>
      cases c with
      | inl i => exact event_iff (prof hp i n)
      | inr =>
        exact Eventually.of_forall fun j =>
          ⟨fun hn => G.uniq (G.refl _) hn ▸ G.refl _, fun hn => G.uniq (G.refl _) hn ▸ G.refl _⟩
  have hh : ∀ᶠ j in u, ∀ b c : B, ∀ n : Fin (r+1),
      G.dist (adjoin p x j (f b)) (adjoin p x j (f c)) n ↔
      G.dist (adjoin p y j (f b)) (adjoin p y j (f c)) n :=
    eventually_all.mpr fun b => eventually_all.mpr fun c => eventually_all.mpr fun n => hab _ _ _
  filter_upwards [hh, hl r] with j hj hj'
  refine ⟨fun i => ?_, fun b c n hn => hj b c ⟨n, by omega⟩⟩
  simp only [Function.comp_apply]
  cases f i with
  | inl => exact fun _ => rfl
  | inr => exact hj'

/-- The approximations in the standard graph see every formula. In a
model of its complete theory the address therefore determines the type. -/
theorem stable [language.Structure X] [Nonempty X] (hG : G.Interprets) :
    OmegaStable (language.completeTheory X) := by
  apply omegaStable_of_realized (completeTheory.isComplete _ _)
  intro A I _ a
  obtain ⟨u, hu⟩ := diagram language X A
  let val (z : A) (f : A → X) := f z
  let P := val ∘ a
  let code (z : A) := G.address u P (val z)
  rw [← Set.image_univ]
  apply by_code (f := code) (G.count_addresses u P) (fun z _ => ⟨val z, rfl⟩)
  intro x _ y _ he
  let c (x : A) := Sum.elim a (fun _ : Unit => x)
  have hc : Same language (c x) (c y) := by
    apply Same.of_finite
    intro B inst f φ
    let _ := Fintype.ofFinite B
    obtain ⟨r, hr⟩ := local_form hG φ
    have ht := agree (x := val x) (y := val y) (p := P) he r f
    obtain ⟨e, he', hx, hy⟩ := (ht.and ((hu φ (c x ∘ f)).and (hu φ (c y ∘ f)))).exists
    have hcomp (z : A) : e ∘ c z ∘ f = adjoin P (val z) e ∘ f := by
      funext i
      simp only [Function.comp_apply]
      cases f i <;> rfl
    rw [hcomp] at hx hy
    exact hx.symm.trans ((hr _ _ he').trans hy)
  ext φ
  exact hc φ

end Forest

end

/-! ## Shortest paths in graphs generated by involutions -/

section

def run {X : Type} (f : ℕ → X → X) (x : X) : List ℕ → X
  | [] => x
  | i :: l => run f (f i x) l

theorem run_append {X : Type} (f : ℕ → X → X) (x : X) (l t : List ℕ) :
    run f x (l ++ t) = run f (run f x l) t := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => exact ih (f i x)

theorem run_reverse {X : Type} (f : ℕ → X → X) (hf : ∀ i, Function.Involutive (f i))
    (x : X) (l : List ℕ) : run f (run f x l) l.reverse = x := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih =>
    rw [List.reverse_cons, run_append, show run f x (i :: l) = run f (f i x) l by rfl, ih]
    exact hf _ x

def Valid (d : ℕ) (l : List ℕ) := ∀ i ∈ l, i < d
abbrev Reduced (l : List ℕ) := l.IsChain (· ≠ ·)

structure Moves (X : Type) where
  f : ℕ → X → X
  deg : X → ℕ
  ht : X → ℕ
  inv : ∀ i, Function.Involutive (f i)
  height : ∀ i x, ht (f i x) = ht x
  degree : ∀ i x, deg (f i x) = deg x
  size : ∀ x, ht x ≤ deg x
  pos : ∀ x, 1 ≤ ht x
  free : ∀ (x : X) (l t : List ℕ), Valid (deg x) l → Valid (deg x) t →
    Reduced l → Reduced t → l.length ≤ ht x → t.length ≤ ht x →
    run f x l = run f x t → l = t
  few : ∀ h, Set.Finite {x | ht x < h}
  above : ∀ h, ∃ x, h ≤ ht x

namespace Moves

variable {X : Type} (G : Moves X) {x y z a b v w : X} {d m n : ℕ} {l t : List ℕ}

def Walk (x y : X) (n : ℕ) := ∃ l : List ℕ, Valid (G.deg x) l ∧ run G.f x l = y ∧ l.length = n

def Geo (x y : X) (n : ℕ) := G.Walk x y n ∧ ∀ k, G.Walk x y k → n ≤ k

theorem same (x : X) (l : List ℕ) :
    G.deg (run G.f x l) = G.deg x ∧ G.ht (run G.f x l) = G.ht x := by
  induction l generalizing x with
  | nil => exact ⟨rfl, rfl⟩
  | cons i t ih => simpa only [run, G.degree, G.height] using ih (G.f i x)

theorem reverse (h : G.Walk x y n) : G.Walk y x n := by
  obtain ⟨l, hl, rfl, rfl⟩ := h
  refine ⟨l.reverse, fun i hi => ?_, run_reverse _ G.inv _ _, List.length_reverse⟩
  rw [(G.same x l).1]
  exact hl i (List.mem_reverse.mp hi)

theorem append (h : G.Walk x y n) (h' : G.Walk y z m) : G.Walk x z (n+m) := by
  obtain ⟨l, hl, rfl, rfl⟩ := h
  obtain ⟨t, ht, rfl, rfl⟩ := h'
  rw [(G.same x l).1] at ht
  exact ⟨l ++ t, fun i hi => (List.mem_append.mp hi).elim (hl i) (ht i),
    run_append _ _ _ _, List.length_append⟩

theorem shorten (h : G.Walk x y n) : ∃ k ≤ n, G.Geo x y k := by
  have e : ∃ k, G.Walk x y k := ⟨_, h⟩
  exact ⟨Nat.find e, Nat.find_min' e h, Nat.find_spec e, fun _ => Nat.find_min' e⟩

theorem rev (h : G.Geo x y n) : G.Geo y x n :=
  ⟨G.reverse h.1, fun k w => h.2 k (G.reverse w)⟩

theorem zero : G.Geo x y 0 ↔ x = y := by
  constructor
  · rintro ⟨⟨l, _, e, he⟩, _⟩
    rw [List.length_eq_zero_iff.mp he] at e
    exact e
  · rintro rfl
    exact ⟨⟨[], by simp [Valid], rfl, rfl⟩, fun _ _ => Nat.zero_le _⟩

theorem one (h : G.Geo x y 1) : ∃ i < G.deg x, G.f i x = y := by
  obtain ⟨l, hl, rfl, he⟩ := h.1
  obtain ⟨i, rfl⟩ := List.length_eq_one_iff.mp he
  exact ⟨i, hl _ (by simp), rfl⟩

theorem reduced (h : Valid (G.deg x) l) (hg : G.Geo x (run G.f x l) l.length) : Reduced l := by
  induction l generalizing x with
  | nil => simp [Reduced]
  | cons i l ih =>
    have hv : Valid (G.deg (G.f i x)) l := by
      rw [G.degree]; exact fun j hj => h j (List.mem_cons_of_mem _ hj)
    have tail : G.Geo (G.f i x) (run G.f (G.f i x) l) l.length := by
      refine ⟨⟨l, hv, rfl, rfl⟩, fun k hk => ?_⟩
      have hw : G.Walk x (G.f i x) 1 := ⟨[i], by
        simpa only [Valid, List.mem_singleton, forall_eq] using h i (List.mem_cons_self), rfl, rfl⟩
      have := hg.2 _ (G.append hw hk)
      simp only [List.length_cons] at this
      omega
    have ht := ih hv tail
    cases l with
    | nil => simp [Reduced]
    | cons j l =>
      refine List.isChain_cons_cons.mpr ⟨?_, ht⟩
      rintro rfl
      have h₀ : Valid (G.deg x) l := fun k hk => h k (by simp [hk])
      have hh := hg.2 l.length ⟨l, h₀, by simp only [run, G.inv i x], rfl⟩
      simp at hh

theorem minimal (h : Valid (G.deg x) l) (hc : Reduced l) (hh : l.length ≤ G.ht x) :
    G.Geo x (run G.f x l) l.length := by
  have hw : G.Walk x (run G.f x l) l.length := ⟨l, h, rfl, rfl⟩
  obtain ⟨k, hk, hg⟩ := G.shorten hw
  obtain ⟨t, ht, he, rfl⟩ := hg.1
  have hred := G.reduced ht (he.symm ▸ hg)
  rw [G.free x l t h ht hc hred hh (hk.trans hh) he.symm]
  rwa [he]

theorem unit (hx : d < G.deg x) : G.Geo x (G.f d x) 1 :=
  G.minimal (l := [d]) (by simpa [Valid] using hx) (by simp [Reduced]) (G.pos x)

theorem first (h : G.Geo x y (n+1)) : ∃ z, G.Geo x z 1 ∧ G.Geo z y n := by
  obtain ⟨l, hl, rfl, he⟩ := h.1
  cases l with
  | nil => simp at he
  | cons i l =>
    have ht := G.unit (hl i List.mem_cons_self)
    obtain rfl : l.length = n := Nat.succ.inj he
    refine ⟨_, ht, ⟨l, ?_, rfl, rfl⟩, fun k hk => ?_⟩
    · rw [G.degree]; exact fun j hj => hl j (List.mem_cons_of_mem _ hj)
    · have := h.2 _ (G.append ht.1 hk); omega

theorem split (ha : G.Geo x a (m+1)) (hb : G.Geo x b (n+1))
    (hv : G.Geo x v 1) (hv' : G.Geo v a m)
    (hw : G.Geo x w 1) (hw' : G.Geo w b n)
    (hne : v ≠ w) (hr : m+1+(n+1) ≤ G.ht x) : G.Geo a b (m+1+(n+1)) := by
  obtain ⟨i, hi, rfl⟩ := G.one hv
  obtain ⟨j, hj, rfl⟩ := G.one hw
  obtain ⟨s, hs, rfl, rfl⟩ := hv'.1
  obtain ⟨t, ht, rfl, rfl⟩ := hw'.1
  rw [G.degree] at hs ht
  have vs : Valid (G.deg x) (i :: s) :=
    fun k hk => (List.mem_cons.mp hk).elim (fun e => e ▸ hi) (hs k)
  have vt : Valid (G.deg x) (j :: t) :=
    fun k hk => (List.mem_cons.mp hk).elim (fun e => e ▸ hj) (ht k)
  have hc : Reduced ((i :: s).reverse ++ (j :: t)) := by
    refine List.IsChain.append (List.isChain_reverse.mpr ?_) (G.reduced vt hb) ?_
    · exact (G.reduced vs ha).imp fun _ _ h => Ne.symm h
    · have hn : i ≠ j := fun e => hne (e ▸ rfl)
      simpa using hn
  have hv : Valid (G.deg (run G.f x (i :: s))) ((i :: s).reverse ++ (j :: t)) := by
    rw [(G.same _ _).1]
    exact fun k h => (List.mem_append.mp h).elim (fun hk => vs k (List.mem_reverse.mp hk)) (vt k)
  have hm := G.minimal hv hc (by
    rw [(G.same _ _).2, List.length_append, List.length_reverse, List.length_cons, List.length_cons]
    exact hr)
  rw [run_append, run_reverse _ G.inv, List.length_append, List.length_reverse] at hm
  exact hm

def forest : Forest X where
  dist := G.Geo
  ht := G.ht
  zero := G.zero
  sym := G.rev
  uniq h h' := le_antisymm (h.2 _ h'.1) (h'.2 _ h.1)
  tri h h' := G.shorten (G.append h.1 h'.1)
  next := G.first
  height := by
    intro x y n h
    obtain ⟨l, _, rfl, _⟩ := h.1
    exact (G.same _ _).2.symm
  branch := G.split
  rich x := by
    let f (i : Fin (G.ht x)) := G.f i x
    have hf (i : Fin (G.ht x)) : i.val < G.deg x := i.isLt.trans_le (G.size x)
    have hi : Function.Injective f := by
      intro i j h
      have eq := G.free x [i.val] [j.val] (by simpa [Valid] using hf i)
        (by simpa [Valid] using hf j) (by simp [Reduced]) (by simp [Reduced])
        (G.pos _) (G.pos _) h
      exact Fin.ext (List.cons.inj eq).1
    exact ⟨⟨f, hi⟩, fun i => G.unit (hf i)⟩
  few := G.few
  above := G.above

end Moves

end

/-! ## An explicit finite family of high-girth regular graphs -/

section

namespace Reflection

abbrev Vec (R : Type) := R × R

variable {R : Type} [CommRing R] {i j d h : ℕ} {x y : Vec ℤ} {l t : List ℕ}

def turn (i : ℕ) (x : Vec R) : Vec R :=
  let a : R := 4*i
  let b := x.1 - a*x.2
  (x.2 + a*b, b)

theorem involution (i : ℕ) : Function.Involutive (turn (R := R) i) := by
  rintro ⟨a, b⟩
  ext <;> simp [turn]

/-- The slope is within one unit of the center of the interval. -/
def Cone (i : ℕ) (x : Vec ℤ) :=
  0 < |x.2| ∧ |x.1 - 4*(i:ℤ)*x.2| ≤ |x.2|

theorem Cone.separate (h : Cone i x) (he : j ≠ i) :
    2*|x.2| < |x.1 - 4*(j:ℤ)*x.2| := by
  have hd : (1:ℤ) ≤ |(i:ℤ)-j| := by
    have : 0 < |(i:ℤ)-j| := abs_pos.mpr (sub_ne_zero.mpr (by exact_mod_cast he.symm))
    omega
  have hl := abs_sub (x.1 - 4*(j:ℤ)*x.2) (x.1 - 4*(i:ℤ)*x.2)
  rw [show x.1 - 4*(j:ℤ)*x.2 - (x.1 - 4*(i:ℤ)*x.2) = 4*((i:ℤ)-j)*x.2 by ring,
    abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℤ)<4)] at hl
  linarith [h.1, h.2, mul_le_mul_of_nonneg_right hd (abs_nonneg x.2)]

theorem Cone.disjoint (h : Cone i x) (h' : Cone j x) : i = j := by
  by_contra hne
  linarith [h.separate (Ne.symm hne), h'.2, h.1]

theorem Cone.next (h : Cone i x) (he : j ≠ i) : Cone j (turn j x) := by
  have hh := h.separate he
  unfold Cone turn
  dsimp
  rw [add_sub_cancel_right]
  constructor <;> linarith [h.1]

def code (l : List ℕ) := run (turn (R := ℤ)) (1, 0) l.reverse

theorem code_cons (i : ℕ) (l : List ℕ) : code (i :: l) = turn i (code l) := by
  unfold code
  rw [List.reverse_cons, run_append]
  rfl

theorem cone (h : Reduced (i :: l)) : Cone i (code (i :: l)) := by
  induction l generalizing i with
  | nil => simp [code, run, Cone, turn]
  | cons j l ih =>
    obtain ⟨he, ht⟩ := List.isChain_cons_cons.mp h
    rw [code_cons]
    exact (ih ht).next he

theorem nonempty_code (h : Reduced (i :: l)) : code (i :: l) ≠ code [] := by
  intro he
  have hh := (cone h).1
  rw [he] at hh
  simp [code, run] at hh

theorem inject (hl : Reduced l) (ht : Reduced t) (he : code l = code t) : l = t := by
  induction l generalizing t with
  | nil =>
    cases t with
    | nil => rfl
    | cons i l => exact (nonempty_code ht he.symm).elim
  | cons i l ih =>
    cases t with
    | nil => exact (nonempty_code hl he).elim
    | cons j t =>
      have hs := cone hl
      rw [he] at hs
      obtain rfl := hs.disjoint (cone ht)
      rw [code_cons, code_cons] at he
      exact congrArg (List.cons i)
        (ih hl.tail ht.tail ((involution i).injective he))

def growth (d : ℕ) := (4*d+2)^2

def modulus (d h : ℕ) := 2*growth d ^ h + 1

instance modulus_ne (d h : ℕ) : NeZero (modulus d h) := ⟨by unfold modulus; omega⟩

theorem norm_bound (hi : i < d) {b : ℕ} (hx : |x.1| ≤ (b:ℤ)) (hy : |x.2| ≤ (b:ℤ)) :
    |(turn i x).1| ≤ (growth d:ℤ)*b ∧ |(turn i x).2| ≤ (growth d:ℤ)*b := by
  have hc : |4*(i:ℤ)| ≤ 4*(d:ℤ) := by rw [abs_of_nonneg (by positivity)]; omega
  have hs : |x.1 - 4*(i:ℤ)*x.2| ≤ (4*(d:ℤ)+1)*b := by
    apply (abs_sub _ _).trans
    rw [abs_mul]
    have hh := mul_le_mul hc hy (abs_nonneg _) (by positivity)
    linarith
  have ht := mul_le_mul hc hs (abs_nonneg _) (by positivity)
  have h₁ : (0:ℤ) ≤ d*b := by positivity
  have h₂ : (0:ℤ) ≤ (d:ℤ)^2*b := by positivity
  have h₃ : (0:ℤ) ≤ b := by positivity
  simp only [growth, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, turn]
  constructor
  · apply (abs_add_le _ _).trans
    rw [abs_mul]; linarith
  · linarith

theorem code_bound (hv : Valid d l) :
    |(code l).1| ≤ ((growth d ^ l.length : ℕ):ℤ) ∧
    |(code l).2| ≤ ((growth d ^ l.length : ℕ):ℤ) := by
  induction l with
  | nil => simp [code, run]
  | cons i l ih =>
    obtain ⟨hx, hy⟩ := ih fun j hj => hv j (List.mem_cons_of_mem _ hj)
    rw [code_cons, List.length_cons, pow_succ',Nat.cast_mul]
    exact norm_bound (hv _ List.mem_cons_self) hx hy

def reduce (R : Type) [CommRing R] (x : Vec ℤ) : Vec R := (x.1, x.2)

theorem reduce_code (R : Type) [CommRing R] (l : List ℕ) :
    reduce R (code l) = run (turn (R := R)) (1, 0) l.reverse := by
  induction l with
  | nil => simp [reduce, code, run]
  | cons i l ih =>
    rw [List.reverse_cons, run_append,← ih, code_cons]
    simp [reduce, run, turn]

theorem small_cast {a b : ℤ} (ha : |a| ≤ ((growth d ^ h : ℕ) : ℤ))
    (hb : |b| ≤ ((growth d ^ h : ℕ) : ℤ))
    (he : (a : ZMod (modulus d h)) = (b : ZMod (modulus d h))) : a = b := by
  have hd := (ZMod.intCast_eq_intCast_iff_dvd_sub _ _ _).mp he
  have hl : |b-a| < (modulus d h : ℤ) := by
    rw [modulus, Nat.cast_add, Nat.cast_mul, Nat.cast_one, Nat.cast_ofNat]
    linarith [abs_sub b a]
  exact (sub_eq_zero.mp (Int.eq_zero_of_abs_lt_dvd hd hl)).symm

theorem limited (hv : Valid d l) (hh : l.length ≤ h) :
    |(code l).1| ≤ ((growth d ^ h : ℕ) : ℤ) ∧ |(code l).2| ≤ ((growth d ^ h : ℕ) : ℤ) := by
  have hg : 1 ≤ growth d := by
    unfold growth; exact one_le_pow₀ (by omega)
  have hi := Int.ofNat_le.mpr (pow_le_pow_right₀ hg hh)
  exact ⟨(code_bound hv).1.trans hi, (code_bound hv).2.trans hi⟩

theorem separate_mod (hl : Valid d l) (ht : Valid d t) (cl : Reduced l) (ct : Reduced t)
    (bl : l.length ≤ h) (bt : t.length ≤ h)
    (he : run (turn (R := ZMod (modulus d h))) (1, 0) l = run turn (1, 0) t) :
    l = t := by
  have rev {u : List ℕ} (hu : Reduced u) : Reduced (u.reverse) :=
    List.isChain_reverse.mpr (hu.imp fun _ _ h => Ne.symm h)
  have hr {u : List ℕ} (hu : Valid d u) (hb : u.length ≤ h) :=
    limited (l := u.reverse) (d := d) (h := h)
      (fun i hi => hu i (List.mem_reverse.mp hi)) (by simpa using hb)
  have eq : reduce (ZMod (modulus d h)) (code l.reverse) =
      reduce (ZMod (modulus d h)) (code t.reverse) := by
    simpa only [reduce_code, List.reverse_reverse] using he
  apply List.reverse_injective
  apply inject (rev cl) (rev ct)
  exact Prod.ext (small_cast (hr hl bl).1 (hr ht bt).1 (congrArg Prod.fst eq))
    (small_cast (hr hl bl).2 (hr ht bt).2 (congrArg Prod.snd eq))

end Reflection

end

/-! ## The finite action and two layers of marked vertices -/

section

namespace Reflection

variable {R : Type} [CommRing R] {i j d h : ℕ} {l t : List ℕ}

def combine (p : Vec R × Vec R) (a b : R) : Vec R :=
  (a*p.1.1 + b*p.2.1, a*p.1.2 + b*p.2.2)

abbrev Frame (R : Type) [CommRing R] :=
  {p : Vec R × Vec R // ∀ x : Vec R, ∃ a b, combine p a b = x}

instance frameNonempty : Nonempty (Frame R) := by
  refine ⟨⟨((1, 0), (0, 1)), ?_⟩⟩
  rintro ⟨a, b⟩
  exact ⟨a, b, by simp [combine]⟩

theorem linear (i : ℕ) (p : Vec R × Vec R) (a b : R) :
    combine (turn i p.1, turn i p.2) a b = turn i (combine p a b) := by
  ext <;> simp only [combine, turn] <;> ring

/-- The action on spanning pairs is free for short reduced words. -/
def act (i : ℕ) (p : Frame R) : Frame R := by
  refine ⟨(turn i p.val.1, turn i p.val.2), fun x => ?_⟩
  obtain ⟨a, b, he⟩ := p.property (turn i x)
  exact ⟨a, b, by rw [linear, he, involution i x]⟩

theorem act_inv (i : ℕ) : Function.Involutive (act (R := R) i) := by
  intro p
  exact Subtype.ext (Prod.ext (involution i _) (involution i _))

theorem run_act (p : Frame R) (a b : R) (l : List ℕ) :
    combine (run act p l).val a b = run turn (combine p.val a b) l := by
  induction l generalizing p with
  | nil => rfl
  | cons i l ih =>
    rw [run, ih]
    change run turn (combine (turn i p.val.1, turn i p.val.2) a b) l = _
    rw [linear]
    rfl

abbrev Bases (d h : ℕ) := Frame (ZMod (modulus (d+2) (h+2)))

theorem group_size (d h : ℕ) :
    Fintype.card (Bases d h) ≤ modulus (d+2) (h+2) ^ 4 := by
  apply (Fintype.card_subtype_le _).trans
  unfold Vec
  simp only [Fintype.card_prod, ZMod.card]
  exact le_of_eq (by ring)

abbrev Site (d h : ℕ) := Bases d h × Fin (d+2)

def flip (i : ℕ) (x : Site d h) : Site d h :=
  (act i x.1, Fin.ofNat (d+2) i - x.2)

theorem flip_inv (i : ℕ) : Function.Involutive (@flip d h i) := by
  intro x
  exact Prod.ext (act_inv i _) (sub_sub_cancel _ _)

theorem layer (x : Site d h) (b : Fin (d+2)) :
    ∃ i < d+2, (flip i x).2 = b := by
  refine ⟨(b+x.2).val, (b+x.2).isLt,?_⟩
  have he (a : Fin (d+2)) : Fin.ofNat (d+2) a.val = a := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt a.isLt
  simp only [flip, he, add_sub_cancel_right]

theorem action (x : Site d h) (l : List ℕ) : (run flip x l).1 = run act x.1 l := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => exact ih (flip i x)

theorem short_free (x : Site d h) (hl : Valid (d+2) l) (ht : Valid (d+2) t)
    (cl : Reduced l) (ct : Reduced t) (bl : l.length ≤ h+2) (bt : t.length ≤ h+2)
    (he : run flip x l = run flip x t) : l = t := by
  obtain ⟨a, b, hx⟩ := x.1.property (1, 0)
  have he' := congrArg Prod.fst he
  rw [action, action] at he'
  apply separate_mod hl ht cl ct bl bt
  rw [← hx,← run_act,← run_act, he']

end Reflection

end

/-! ## The disjoint union and its adjacency traces -/

section

open Reflection

/-- At stage n we use n+1 disjoint copies. The radius and degree are
both shifted by 2 to supply distinct marked layers at every stage. -/
structure Stages where
  d : ℕ → ℕ
  r : ℕ → ℕ
  le : ∀ n, r n ≤ d n
  high : Tendsto r atTop atTop

namespace Stages

abbrev Piece (S : Stages) (n : ℕ) := Site (S.d n) (S.r n)
abbrev Base (S : Stages) (n : ℕ) := Reflection.Bases (S.d n) (S.r n)
abbrev Nodes (S : Stages) := Σ n, Fin (n+1) × S.Piece n

variable (S : Stages)

instance nodesNonempty : Nonempty S.Nodes :=
  ⟨⟨0, 0, Classical.arbitrary _, 0⟩⟩

theorem level_finite (h : ℕ) : Set.Finite {x : S.Nodes | S.r x.1 + 2 < h} := by
  obtain ⟨m, hm⟩ := eventually_atTop.1 (S.high.eventually (eventually_ge_atTop h))
  let D := Σ n : Fin m, Fin (n.val+1) × S.Piece n
  let f : D → S.Nodes := fun v => ⟨v.1.val, v.2⟩
  refine (Set.finite_range f).subset ?_
  rintro ⟨n, x⟩ hx
  change S.r n + 2 < h at hx
  have hn : n < m := by
    by_contra! hn
    have := hm n hn
    omega
  exact ⟨⟨⟨n, hn⟩, x⟩, rfl⟩

def advance (i : ℕ) (x : S.Nodes) : S.Nodes :=
  ⟨x.1, x.2.1, flip i x.2.2⟩

theorem travel (n : ℕ) (k : Fin (n+1)) (x : S.Piece n) (l : List ℕ) :
    run S.advance ⟨n, k, x⟩ l = ⟨n, k, run flip x l⟩ := by
  induction l generalizing x with
  | nil => rfl
  | cons i l ih => exact ih (flip i x)

def moves : Moves S.Nodes where
  f := S.advance
  deg x := S.d x.1 + 2
  ht x := S.r x.1 + 2
  inv := by
    rintro i ⟨n, k, x⟩
    exact congrArg (fun y : S.Piece n => (⟨n, k, y⟩ : S.Nodes)) (flip_inv i x)
  height _ _ := rfl
  degree _ _ := rfl
  size x := Nat.add_le_add_right (S.le _) _
  pos _ := le_trans (by decide : 1 ≤ 2) (Nat.le_add_left _ _)
  free := by
    rintro ⟨n, k, x⟩ l t hl ht cl ct bl bt he
    rw [S.travel, S.travel] at he
    apply short_free x hl ht cl ct bl bt
    exact congrArg Prod.snd (eq_of_heq (Sigma.mk.inj_iff.mp he).2)
  few := S.level_finite
  above h := by
    obtain ⟨n, hn⟩ := (S.high.eventually (eventually_ge_atTop h)).exists
    exact ⟨⟨n, 0, Classical.arbitrary _, 0⟩, hn.trans (Nat.le_add_right _ _)⟩

abbrev graph := S.moves.forest

theorem advance_edge (x : S.Nodes) {i : ℕ} (hi : i < S.d x.1 + 2) :
    S.graph.dist x (S.advance i x) 1 :=
  S.moves.unit hi

theorem unique {x v w y : S.Nodes} (hv : S.graph.dist x v 1) (hw : S.graph.dist x w 1)
    (hv' : S.graph.dist y v 1) (hw' : S.graph.dist y w 1) (hne : v ≠ w) : x = y := by
  by_contra he
  let G := S.moves
  obtain ⟨i, hi, ei⟩ := G.one hv
  obtain ⟨j, hj, ej⟩ := G.one hw
  obtain ⟨i',hi',ei'⟩ := G.one (G.rev hv')
  obtain ⟨j',hj',ej'⟩ := G.one (G.rev hw')
  rw [← ei, G.degree] at hi'
  rw [← ej, G.degree] at hj'
  have h₀ : i ≠ i' := by
    rintro rfl
    rw [← ei, G.inv i x] at ei'
    exact he ei'
  have h₁ : j ≠ j' := by
    rintro rfl
    rw [← ej, G.inv j x] at ej'
    exact he ej'
  have hh : 2 ≤ G.ht x := Nat.le_add_left _ _
  have eq := G.free x [i, i'] [j, j'] (by simp [Valid, hi, hi']) (by simp [Valid, hj, hj'])
    (by simp [Reduced, h₀]) (by simp [Reduced, h₁]) hh hh
    (by simp only [run, ei, ej, ei',ej'])
  exact hne (ei.symm.trans ((congrArg (fun c => G.f c x) (List.cons.inj eq).1).trans ej))

end Stages

end

/-! ## Many traces on a pair of layers -/

section

open Reflection

namespace Stages

variable (S : Stages) {n m : ℕ}

abbrev Objects (n m : ℕ) := Fin m × S.Piece n
abbrev Marks (n m : ℕ) := Fin m × S.Base n × Fin 2

def obj (h : m ≤ n+1) (a : S.Objects n m) : S.Nodes :=
  ⟨n, Fin.castLE h a.1, a.2⟩

def mark (h : m ≤ n+1) (a : S.Marks n m) : S.Nodes :=
  ⟨n, Fin.castLE h a.1, a.2.1, Fin.castLE (by omega : 2 ≤ S.d n + 2) a.2.2⟩

theorem obj_inj (h : m ≤ n+1) : Function.Injective (S.obj h) := by
  rintro ⟨i, x⟩ ⟨j, y⟩ e
  have he := eq_of_heq (Sigma.mk.inj e).2
  have e₂ := congrArg Prod.snd he
  exact Prod.ext (Fin.castLE_injective h (congrArg Prod.fst he)) e₂

theorem mark_layer (h : m ≤ n+1) (a : S.Objects n m) (i : Fin 2) :
    ∃ b : S.Marks n m, b.2.2 = i ∧ S.graph.dist (S.obj h a) (S.mark h b) 1 := by
  obtain ⟨c, hc, he⟩ := layer a.2 (Fin.castLE (by omega : 2 ≤ S.d n + 2) i)
  refine ⟨(a.1, (flip c a.2).1, i), rfl,?_⟩
  have eq : S.mark h (a.1, (flip c a.2).1, i) = S.advance c (S.obj h a) := by
    simp only [mark, advance, obj,← he]
  exact eq.symm ▸ S.advance_edge _ hc

theorem determined (h : m ≤ n+1) (a a' : S.Objects n m)
    (he : ∀ b, S.graph.dist (S.obj h a) (S.mark h b) 1 ↔
      S.graph.dist (S.obj h a') (S.mark h b) 1) : a = a' := by
  obtain ⟨b, hb, h₀⟩ := S.mark_layer h a 0
  obtain ⟨c, hc, h₁⟩ := S.mark_layer h a 1
  refine S.obj_inj h (S.unique h₀ h₁ ((he b).mp h₀) ((he c).mp h₁) ?_)
  intro hne
  have eq := congrArg (fun z : Fin (n+1) × S.Piece n => z.2.2)
    (eq_of_heq (Sigma.mk.inj hne).2)
  have eq' : b.2.2 = c.2.2 :=
    Fin.castLE_injective (show 2 ≤ S.d n + 2 by omega) eq
  exact Fin.zero_ne_one (hb.symm.trans (eq'.trans hc))

/-- A sample can be padded to the requested length without losing traces. -/
theorem trace_bound [language.Structure S.Nodes] (hG : S.graph.Interprets) (h : m ≤ n+1)
    (hc : m * (2 * Fintype.card (S.Base n)) ≤ n) :
    ∃ b : Fin n → Fin 1 → S.Nodes, m * Fintype.card (S.Base n) * (S.d n + 2) ≤
      (traces ∅ adjacency b).card := by
  have he : Fintype.card (S.Marks n m) ≤ n := by
    simpa only [Marks, Fintype.card_prod, Fintype.card_fin, mul_comm 2] using hc
  let e := Fin.castLE he ∘ Fintype.equivFin (S.Marks n m)
  have hi : Function.Injective e := (Fin.castLE_injective he).comp (Fintype.equivFin _).injective
  let f := Function.extend e (S.mark h) (fun _ => Classical.arbitrary S.Nodes)
  have hf (a) : f (e a) = S.mark h a := hi.extend_apply (S.mark h) _ a
  let b : Fin n → Fin 1 → S.Nodes := fun i _ => f i
  let P (a : S.Objects n m) := univ.filter (fun i : Fin n => S.graph.dist (S.obj h a) (f i) 1)
  have hp (a) : P a ∈ traces ∅ adjacency b := by
    refine mem_traces.mpr ⟨fun _ => S.obj h a, by simp [Realizes], fun i => ?_⟩
    rw [Forest.adj_iff hG]
    exact (mem_filter.trans (and_iff_right (mem_univ i)))
  have hj : Function.Injective P := by
    intro a a' heq
    apply S.determined h
    intro u
    have hh : e u ∈ P a ↔ e u ∈ P a' := by rw [heq]
    simpa only [P, mem_filter, mem_univ, true_and, hf] using hh
  have hk := Fintype.card_le_of_injective (fun a => (⟨P a, hp a⟩ : ↥(traces ∅ adjacency b)))
    (fun _ _ heq => hj (congrArg Subtype.val heq))
  refine ⟨b,?_⟩
  simpa only [Objects, Piece, Site, Base, Fintype.card_prod, Fintype.card_fin,
    mul_assoc, Fintype.card_coe] using hk

end Stages

end

/-! ## Subpolynomial growth and the choice of degrees -/

section

/-- For h ≥ 1 this is h(n) = n^{o(1)}, written without logarithms. -/
structure Subpower (h : ℕ → ℝ) : Prop where
  one : ∀ n, 1 ≤ h n
  small : ∀ k : ℕ, ∀ᶠ n in atTop, h n ^ k ≤ (n : ℝ)

namespace Subpower

open Reflection

variable {h : ℕ → ℝ} (h₀ : Subpower h)

include h₀ in
theorem scaled (k : ℕ) (c : ℝ) (hc : 0 ≤ c) :
    ∀ᶠ n in atTop, (c * h n) ^ k ≤ (n : ℝ) := by
  obtain ⟨N, hN⟩ := exists_nat_gt (c^(k*2))
  filter_upwards [eventually_ge_atTop N, h₀.small (k*2)] with n hn hs
  have he := hN.le.trans (Nat.cast_le.mpr hn)
  rw [pow_mul, sq] at he hs
  rw [mul_pow]
  have hh : 0 ≤ h n := zero_le_one.trans (h₀.one n)
  rcases le_total (c^k) (h n ^ k) with hl|hl
  · exact (mul_le_mul_of_nonneg_right hl (pow_nonneg hh k)).trans hs
  · exact (mul_le_mul_of_nonneg_left hl (pow_nonneg hc k)).trans he

noncomputable def degree (h : ℕ → ℝ) (b n : ℕ) := ⌈4*((b:ℝ)+1)*h n⌉₊

def fits (h : ℕ → ℝ) (b n : ℕ) :=
  2 * modulus (degree h b n+2) (b+2) ^ 4 ≤ n

theorem poly (d b : ℕ) :
    2 * modulus (d+2) (b+2) ^ 4 ≤ (4*(d+2)+2)^((2*(b+2)+1)*4+1) := by
  let c := 4*(d+2)+2
  have h : 3 ≤ c := by unfold c; omega
  have ht : modulus (d+2) (b+2) ≤ c^(2*(b+2)+1) := by
    change 2*(c^2)^(b+2)+1 ≤ _
    rw [pow_succ c (2*(b+2)), pow_mul]
    have hu : 1 ≤ (c^2)^(b+2) := one_le_pow₀ (one_le_pow₀ (by omega))
    have := Nat.mul_le_mul_left ((c^2)^(b+2)) h
    omega
  change _ ≤ c ^ _
  rw [pow_succ' c ((2*(b+2)+1)*4), pow_mul]
  exact Nat.mul_le_mul (by omega) (Nat.pow_le_pow_left ht _)

include h₀ in
theorem fits_eventually (b : ℕ) : ∀ᶠ n in atTop, fits h b n := by
  let k := (2*(b+2)+1)*4+1
  let c : ℝ := 16*((b:ℝ)+1)+14
  have hc : 0 ≤ c := by unfold c; positivity
  filter_upwards [h₀.scaled k c hc] with n hn
  apply (poly _ _).trans
  have h1 := h₀.one n
  have h2 : 0 ≤ 4*((b:ℝ)+1)*h n := mul_nonneg (by positivity) (zero_le_one.trans h1)
  have hd : ((4*(degree h b n+2)+2:ℕ):ℝ) ≤ c * h n := by
    unfold c degree
    push_cast
    linarith [Nat.ceil_lt_add_one h2]
  have hh := (pow_le_pow_left₀ (by positivity) hd k).trans hn
  exact_mod_cast hh

noncomputable def radius (h : ℕ → ℝ) (n : ℕ) :=
  Nat.findGreatest (fun b => fits h b n) n

include h₀ in
theorem radius_high : Tendsto (radius h) atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [eventually_ge_atTop b, h₀.fits_eventually b] with n hn he
  exact Nat.le_findGreatest hn he

include h₀ in
theorem chosen : ∀ᶠ n in atTop, fits h (radius h n) n := by
  filter_upwards [h₀.fits_eventually 0] with n hn
  exact Nat.findGreatest_spec (P := fun b => fits h b n) (Nat.zero_le n) hn

noncomputable def stages : Stages where
  d n := degree h (radius h n) n
  r := radius h
  le n := by
    have hv := h₀.one n
    have hl := Nat.le_ceil (4*((radius h n:ℝ)+1)*h n)
    have ht : (radius h n:ℝ) ≤ (degree h (radius h n) n:ℝ) :=
      le_trans (by nlinarith [Nat.cast_nonneg (α := ℝ) (radius h n)]) hl
    exact_mod_cast ht
  high := h₀.radius_high

include h₀ in
theorem room : ∀ᶠ n in atTop, 2 * Fintype.card (h₀.stages.Base n) ≤ n := by
  filter_upwards [h₀.chosen] with n hn
  exact (Nat.mul_le_mul_left _ (group_size (degree h (radius h n) n) (radius h n))).trans hn

end Subpower

end

/-! ## One sequence of samples witnessing divergence -/

section

namespace Subpower

variable {h : ℕ → ℝ} (h₀ : Subpower h)

theorem pack (n B : ℕ) (hb : 0 < B) (hn : 2*B ≤ n) :
    n ≤ 4*((n/(2*B))*B) := by
  let k := n / (2*B)
  have hk : 1 ≤ k := (Nat.le_div_iff_mul_le (by omega : 0 < 2*B)).mpr (by simpa)
  have hh : n < (k+1)*(2*B) := by
    by_contra! he
    exact (Nat.not_succ_le_self k) ((Nat.le_div_iff_mul_le (by omega : 0 < 2*B)).mpr he)
  have : B ≤ k*B := by simpa using Nat.mul_le_mul_right B hk
  change n ≤ 4*(k*B)
  linarith

theorem many_traces [language.Structure h₀.stages.Nodes] (hm : h₀.stages.graph.Interprets) :
    ∃ b : ∀ n : ℕ, Fin n → Fin 1 → h₀.stages.Nodes,
      ∀ᶠ n in atTop, ((radius h n:ℝ)+1) * ((n:ℝ)*h n) ≤ (traces ∅ adjacency (b n)).card := by
  let S := h₀.stages
  let B (n : ℕ) := Fintype.card (S.Base n)
  let k (n : ℕ) := n / (2*B n)
  have hc (n) : k n ≤ n+1 := (Nat.div_le_self _ _).trans (Nat.le_succ _)
  have ht (n) : k n * (2*B n) ≤ n := Nat.div_mul_le_self _ _
  choose b hb using fun n => S.trace_bound hm (hc n) (ht n)
  refine ⟨b, ?_⟩
  filter_upwards [h₀.room] with n hn
  let N := k n * B n
  have hp : 0 < B n := Fintype.card_pos
  have hh : n ≤ 4*N := pack n (B n) hp hn
  have hd : 4*((radius h n:ℝ)+1)*h n ≤ (S.d n:ℝ)+2 :=
    (Nat.le_ceil _).trans (le_add_of_nonneg_right (by norm_num))
  have hn' : (n:ℝ) ≤ 4*(N:ℝ) := by exact_mod_cast hh
  have hv := h₀.one n
  have h' : 0 ≤ h n := zero_le_one.trans hv
  calc
    ((radius h n:ℝ)+1) * ((n:ℝ)*h n) ≤ ((radius h n:ℝ)+1) * (4*N*h n) := by gcongr
    _ = N * (4*((radius h n:ℝ)+1)*h n) := by ring
    _ ≤ N * ((S.d n:ℝ)+2) := mul_le_mul_of_nonneg_left hd (by positivity)
    _ ≤ (traces ∅ adjacency (b n)).card := by exact_mod_cast hb n

theorem diverges [language.Structure h₀.stages.Nodes] (hm : h₀.stages.graph.Interprets) :
    ∃ b : ∀ n : ℕ, Fin n → Fin 1 → h₀.stages.Nodes,
      Tendsto (fun n => ((traces ∅ adjacency (b n)).card:ℝ) / (n * h n)) atTop atTop := by
  obtain ⟨b, hb⟩ := h₀.many_traces hm
  refine ⟨b, tendsto_atTop.2 (fun c => ?_)⟩
  obtain ⟨N, hN⟩ := exists_nat_gt c
  filter_upwards [eventually_ge_atTop 1, hb, h₀.radius_high.eventually (eventually_ge_atTop N)]
    with n hn ht he
  have hp := h₀.one n
  have hpos : 0 < (n:ℝ)*h n :=
    mul_pos (by exact_mod_cast hn : (0:ℝ) < n) (lt_of_lt_of_le zero_lt_one hp)
  have hne : (N:ℝ) ≤ radius h n := by exact_mod_cast he
  have hn' := (le_div_iff₀ hpos).mpr ht
  exact (hN.le.trans (hne.trans (le_add_of_nonneg_right zero_le_one))).trans hn'

end Subpower

end

/-! ## Sharpness of the numerical exponent -/

section

theorem subpower_of_rpow {h : ℕ → ℝ} (h₁ : ∀ n, 1 ≤ h n)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, h n ≤ (n:ℝ)^ε) : Subpower h := by
  refine ⟨h₁, fun k => ?_⟩
  cases k with
  | zero =>
    filter_upwards [eventually_ge_atTop 1] with n hn
    simpa only [pow_zero, Nat.one_le_cast] using hn
  | succ k =>
    let ε := 1/((k+1:ℕ):ℝ)
    have hp : 0 < ε := by unfold ε; positivity
    filter_upwards [h₂ ε hp] with n hn
    have he : ε * ((k+1:ℕ):ℝ) = 1 := one_div_mul_cancel (by positivity)
    apply (pow_le_pow_left₀ (zero_le_one.trans (h₁ n)) hn (k+1)).trans
    rw [← Real.rpow_mul_natCast (Nat.cast_nonneg n), he, Real.rpow_one]

/-- The shatter function in one fixed graph. Samples of length n may
repeat entries. -/
noncomputable def shatter (X : Type) [language.Structure X] (n : ℕ) : ℕ :=
  sSup (Set.range fun b : Fin n → Fin 1 → X => (traces ∅ adjacency b).card)

theorem shatter_le_iff {X : Type} [language.Structure X] [Nonempty X] (n k : ℕ) :
    shatter X n ≤ k ↔ ∀ b : Fin n → Fin 1 → X, (traces ∅ adjacency b).card ≤ k := by
  let f := fun b : Fin n → Fin 1 → X => (traces ∅ adjacency b).card
  have hh : BddAbove (Set.range f) := by
    refine ⟨Fintype.card (Finset (Fin n)), ?_⟩
    rintro _ ⟨b, rfl⟩
    exact card_le_univ _
  refine ⟨fun h b => (le_csSup hh (Set.mem_range_self b)).trans h, fun h => ?_⟩
  exact csSup_le (Set.range_nonempty f) (by rintro _ ⟨b, rfl⟩; exact h b)

theorem limits {X : Type} [language.Structure X] [Nonempty X]
    {h : ℕ → ℝ} (h₁ : ∀ n, 1 ≤ h n) (b : ∀ n : ℕ, Fin n → Fin 1 → X)
    (hb : Tendsto (fun n => ((traces ∅ adjacency (b n)).card:ℝ) / (n * h n)) atTop atTop) :
    Tendsto (fun n => (shatter X n:ℝ)/(n*h n)) atTop atTop ∧
      ¬Growth (language.completeTheory X) ∅ adjacency 1 := by
  constructor
  · apply tendsto_atTop_mono _ hb
    intro n
    apply div_le_div_of_nonneg_right _ (mul_nonneg (by positivity) (zero_le_one.trans (h₁ n)))
    exact Nat.cast_le.mpr ((shatter_le_iff n _).mp le_rfl _)
  rintro ⟨C, hC, hc⟩
  obtain ⟨n, hn, he⟩ := ((eventually_ge_atTop (1:ℕ)).and (hb.eventually (eventually_gt_atTop C))).exists
  have hn' : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n from hn)
  have ht := (lt_div_iff₀ (mul_pos hn' (zero_lt_one.trans_le (h₁ n)))).mp he
  have hu := hc n hn (Theory.ModelType.of _ X) (b n)
  rw [Real.rpow_one] at hu
  exact ht.not_ge (hu.trans (mul_le_mul_of_nonneg_left (le_mul_of_one_le_right hn'.le (h₁ n)) hC.le))

/-- The rank, stability and growth conclusions follow from the graph alone. -/
theorem construction (h : ℕ → ℝ) (h₁ : ∀ n, 1 ≤ h n)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, h n ≤ (n:ℝ)^ε) :
    ∃ (X : Type) (_ : language.Structure X),
      Infinite X ∧ Countable X ∧
      (∀ a : Fin 1 → X, ¬Holds adjacency a a) ∧
      (∀ a b : Fin 1 → X, Holds adjacency a b → Holds adjacency b a) ∧
      (language.completeTheory X).IsComplete ∧ OmegaStable (language.completeTheory X) ∧
      HasRank (language.completeTheory X) (∅ : Set (language.Formula (Fin 1))) 1 ∧
      ¬Growth (language.completeTheory X) ∅ adjacency 1 ∧
      Tendsto (fun n => (shatter X n:ℝ)/(n*h n)) atTop atTop := by
  let H := subpower_of_rpow h₁ h₂
  let S := H.stages
  let G := S.graph
  let _ : language.Structure S.Nodes := G.model
  have hG : G.Interprets := G.interprets_model
  obtain ⟨b, hb⟩ := H.diverges hG
  obtain ⟨hl, hn⟩ := limits h₁ b hb
  have hr := Forest.rank hG
  refine ⟨S.Nodes, G.model, G.infinite, G.countable, ?_, ?_, completeTheory.isComplete _ _,
    Forest.stable hG, hr, hn, hl⟩
  · intro a ha
    exact Nat.zero_ne_one (G.uniq (G.refl _) ((Forest.adj_iff hG _ _).mp ha))
  · intro a b ha
    exact (Forest.adj_iff hG _ _).mpr (G.sym ((Forest.adj_iff hG _ _).mp ha))

end

end
end VC.Endpoint
