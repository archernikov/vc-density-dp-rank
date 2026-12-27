module

public import VCdensity.Equivalences

/-!
# dp-rank via mutually indiscernible rows

The base is named in the language. A finite number of rows of finite tuples
is mutually indiscernible if the type of any selection of coordinates
depends only on the order of the positions within each row. To lose
indiscernibility over a given tuple one may need to compare whole blocks.
-/

open FirstOrder FirstOrder.Language Finset Filter Cardinal
open scoped Classical

namespace VC
@[expose] public section

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M]
    {m r k l : ℕ} {p : Set (L.Formula (Fin m))}

/-- The equality of joint types is unchanged if finitely many coordinates
are required instead, by `Same.of_finite`. -/
def Mutual (L : Language.{0, 0}) {M : Type} [L.Structure M] {a : Fin r → ℕ}
    (b : ∀ i, ℕ → Fin (a i) → M) : Prop :=
  ∀ (I : Type) (row : I → Fin r) (pos : ∀ i, Fin (a (row i))) (s t : I → ℕ),
    (∀ i j, row i = row j → (s i < s j ↔ t i < t j)) →
    Same L (fun i => b (row i) (s i) (pos i)) (fun i => b (row i) (t i) (pos i))

def block (u : Fin l → ℕ) (b : ℕ → Fin k → M) : Fin l × Fin k → M :=
  fun w => b (u w.1) w.2

/-- Two increasing subsequences of equal finite length have different
types over x. The subsequences are allowed to overlap. -/
def Interrupt (L : Language.{0, 0}) {M : Type} [L.Structure M] (x : Fin m → M)
    (b : ℕ → Fin k → M) : Prop :=
  ∃ (l : ℕ) (u v : Fin l → ℕ), StrictMono u ∧ StrictMono v ∧
    ¬Same L (Sum.elim x (block u b)) (Sum.elim x (block v b))

/-- Factor two lists of the same order type through a common finite
linear order. The lists may be unsorted and may repeat entries. -/
theorem order_factor {α I : Type} [LinearOrder α] [Finite I] {s t : I → α}
    (hs : ∀ i j, s i < s j ↔ t i < t j) :
    ∃ (D : Finset α) (a : I → ↥D) (v : ↥D → α), StrictMono v ∧
      (Subtype.val : ↥D → α) ∘ a = s ∧ v ∘ a = t := by
  let := Fintype.ofFinite I
  let D := univ.image s
  let a (i : I) : ↥D := ⟨s i, mem_image_of_mem s (mem_univ i)⟩
  choose g hg using fun z : ↥D => (show ∃ i, s i = z.val from
    (mem_image.mp z.property).imp fun _ hi => hi.2)
  have hm : StrictMono (t ∘ g) := by
    intro i j hij
    exact (hs _ _).mp (by rw [hg, hg]; exact hij)
  have ht : (t ∘ g) ∘ a = t := by
    funext i
    apply le_antisymm <;> apply le_of_not_gt
    · rw [Function.comp_apply, Function.comp_apply, ← hs, hg]
      exact lt_irrefl _
    · rw [Function.comp_apply, Function.comp_apply, ← hs, hg]
      exact lt_irrefl _
  exact ⟨D, a, _, hm, rfl, ht⟩

theorem Thin.Good.compare {α I : Type} [LinearOrder α] [Finite I] {w : Ultrafilter (α → ℕ)}
    (h : Thin.Good w) {s t : I → α} (hs : ∀ i j, s i < s j ↔ t i < t j)
    (c : (I → ℕ) → Prop) : ∀ᶠ e in w, c (e ∘ s) ↔ c (e ∘ t) := by
  obtain ⟨D, a, v, hv, rfl, rfl⟩ := order_factor hs
  exact h.same (fun f => c (f ∘ a)) (show StrictMono (Subtype.val : ↥D → α)
    from fun _ _ e => e) hv

/-- Apply a single Ramsey thinning to the lexicographic sum of the rows. -/
theorem mutual_limit {a : Fin r → ℕ} (N : T.ModelType.{0, 0, 0})
    (b : ∀ i, ℕ → Fin (a i) → N) {w : Ultrafilter ((Fin r ×ₗ ℕ) → ℕ)} (hw : Thin.Good w) :
    Mutual L (fun i j => Limit.tuple w (fun _ => N) (fun e => b i (e (toLex (i, j))))) := by
  intro I row pos s t hs
  apply Same.of_finite
  intro J hJ u φ
  let f (v : I → ℕ) (j : J) := toLex (row (u j), v (u j))
  have he (i j : J) : f s i < f s j ↔ f t i < f t j := by
    simp only [f, Prod.Lex.lt_iff]
    exact or_congr Iff.rfl (and_congr_right (hs _ _))
  let c (v : J → ℕ) := φ.Realize (fun j => b (row (u j)) (v j) (pos (u j)))
  let z (v : I → ℕ) (e : (Fin r ×ₗ ℕ) → ℕ) (j : J) :=
    b (row (u j)) (e (f v j)) (pos (u j))
  exact (Limit.realize w (fun _ => N) φ (z s)).trans
    ((eventually_congr (hw.compare he c)).trans (Limit.realize w (fun _ => N) φ (z t)).symm)

theorem Depth.mutual (h : Depth T p r) :
    ∃ (N : T.ModelType.{0, 0, 0}) (x : Fin m → N) (a : Fin r → ℕ)
      (b : ∀ i, ℕ → Fin (a i) → N), Realizes p x ∧ Mutual L b ∧ ∀ i, Interrupt L x (b i) := by
  obtain ⟨N, a, φ, b, hb⟩ := depth_iff_ict.mp h
  obtain ⟨w, hw⟩ := Thin.exists_good (Fin r ×ₗ ℕ)
  let D := fun _ : (Fin r ×ₗ ℕ) → ℕ => N
  choose x hx hy using fun e : (Fin r ×ₗ ℕ) → ℕ => hb (fun i => e (toLex (i, 0)))
  let B (i : Fin r) (j : ℕ) := Limit.tuple w D (fun e => b i (e (toLex (i, j))))
  refine ⟨Limit.model w D, Limit.tuple w D x, a, B, ?_, mutual_limit N b hw, ?_⟩
  · intro θ hθ
    exact (Limit.realize w D θ x).mpr (Eventually.of_forall fun e => hx e θ hθ)
  intro i
  have hn (n : ℕ) : StrictMono (fun _ : Fin 1 => n) :=
    fun j l h => (h.ne (Subsingleton.elim j l)).elim
  refine ⟨1, _, _, hn 0, hn 1, fun he => ?_⟩
  have h0 : Holds (φ i) (Limit.tuple w D x) (B i 0) :=
    (Limit.holds w D (φ i) x _).mpr (Eventually.of_forall fun e => (hy e i _).mpr rfl)
  have h1 : Holds (φ i) (Limit.tuple w D x) (B i 1) :=
    (he.reindex id (fun j => (0, j)) (φ i)).mp h0
  have ht : toLex (i, (0 : ℕ)) < toLex (i, (1 : ℕ)) :=
    Prod.Lex.lt_iff.mpr (.inr ⟨rfl, zero_lt_one⟩)
  obtain ⟨e, he₁, he₂⟩ := ((hw.inc ht).and
    ((Limit.holds w D (φ i) x (fun e => b i (e (toLex (i, 1))))).mp h1)).exists
  exact he₁.ne ((hy e i _).mp he₂)

/-- To get disjoint witnesses, compare both offending blocks with the same
later block. The retained earlier block, then the later block and its
successive translates, give a whole sequence of disjoint blocks. -/
theorem Interrupt.disjoint {x : Fin m → M} {b : ℕ → Fin k → M} (h : Interrupt L x b) :
    ∃ (l : ℕ) (c : ℕ → Fin l → ℕ),
      (∀ n n' i j, c n i < c n' j ↔ n < n' ∨ n = n' ∧ i < j) ∧
      ¬Same L (Sum.elim x (block (c 0) b)) (Sum.elim x (block (c 1) b)) := by
  obtain ⟨l, u, v, hu, hv, hne⟩ := h
  let C := max (univ.sup u) (univ.sup v) + 1
  let w (i : Fin l) := C + i.val
  have hz : ∃ z : Fin l → ℕ, StrictMono z ∧ (∀ i, z i < C) ∧
      ¬Same L (Sum.elim x (block z b)) (Sum.elim x (block w b)) := by
    by_cases hh : Same L (Sum.elim x (block u b)) (Sum.elim x (block w b))
    · exact ⟨v, hv, fun i => Nat.lt_succ_of_le ((le_sup (f := v) (mem_univ i)).trans
        (le_max_right _ _)), fun e => hne (hh.trans e.symm)⟩
    exact ⟨u, hu, fun i => Nat.lt_succ_of_le ((le_sup (f := u) (mem_univ i)).trans
      (le_max_left _ _)), hh⟩
  obtain ⟨z, hm, hz, hh⟩ := hz
  let c : ℕ → Fin l → ℕ
    | 0 => z
    | n+1 => fun i => C + n*l + i.val
  have sep {n n' : ℕ} (h : n < n') (i j : Fin l) : c n i < c n' j := by
    cases n' with
    | zero => omega
    | succ n' =>
      cases n with
      | zero =>
        change z i < C + n'*l + j.val
        exact (hz i).trans_le (by omega)
      | succ n =>
        change C + n*l + i.val < C + n'*l + j.val
        have he := Nat.mul_le_mul_right l (show n+1 ≤ n' by omega)
        rw [Nat.succ_mul] at he
        omega
  refine ⟨l, c, ?_, ?_⟩
  · intro n n' i j
    rcases lt_trichotomy n n' with h|rfl|h
    · exact iff_of_true (sep h i j) (.inl h)
    · simp only [lt_self_iff_false, false_or, true_and]
      cases n with
      | zero => exact hm.lt_iff_lt
      | succ n =>
        change C + n*l + i.val < C + n*l + j.val ↔ i < j
        exact Nat.add_lt_add_iff_left
    exact iff_of_false (sep h j i).not_gt (by omega)
  · have he : c 1 = w := funext fun i => by simp [c, w]
    rw [he]
    exact hh

/-- Simultaneously shift the disjoint blocks in an elementary extension
homogeneous for countable tuples. The broken-pair lemma then supplies
a single formula per row which works at every finite length. -/
theorem Mutual.depth {N : T.ModelType.{0, 0, 0}} {x : Fin m → N} {a : Fin r → ℕ}
    {b : ∀ i, ℕ → Fin (a i) → N} (h : Mutual L b) (hx : Realizes p x)
    (hi : ∀ i, Interrupt L x (b i)) : Depth T p r := by
  choose l c hc hb using fun i => (hi i).disjoint
  obtain ⟨Ω, st, hn, ⟨f⟩, hΩ⟩ := large_extension L N ℕ
  have := (Same.map f id).model T
  let y := f ∘ x
  have hy : Realizes p y := fun φ hφ => (Same.map f x φ).mp (hx φ hφ)
  let Z (i : Fin r) (n : ℕ) := f ∘ block (c i n) (b i)
  have hr : Rows L ∅ Z := by
    intro e he
    let I := Σ i : Fin r, ℕ × Fin (l i) × Fin (a i)
    let u (w : I) := c w.1 w.2.1 w.2.2.1
    let v (w : I) := c w.1 (e w.1 w.2.1) w.2.2.1
    have ho (w w' : I) (hw : w.1 = w'.1) : u w < u w' ↔ v w < v w' := by
      rcases w with ⟨i, j, d, z⟩
      rcases w' with ⟨i', j', d', z'⟩
      change i = i' at hw
      subst i'
      simp only [u, v, hc, (he i).lt_iff_lt, (he i).injective.eq_iff]
    have ha := h I Sigma.fst (fun w => w.2.2.2) u v ho
    have hs := (Same.map f _).symm.trans (ha.trans (Same.map f _))
    obtain ⟨g, hg⟩ := hΩ.hom (mk_le_aleph0.trans (aleph0_le_mk _)) _ _ hs
    exact ⟨g, fun _ h' => h'.elim, fun i j => funext fun d => congrFun hg ⟨i, j, d⟩⟩
  apply hr.pattern (le_refl (Pack.of y)) hy
  intro i hs
  have hh := SameAt.with_params hs y (fun j => Or.inr ⟨j, rfl⟩)
  exact hb i ((Same.map_elim f _ _).trans (hh.trans (Same.map_elim f _ _).symm))

theorem depth_iff_mutual :
    Depth T p r ↔ ∃ (N : T.ModelType.{0, 0, 0}) (x : Fin m → N) (a : Fin r → ℕ)
      (b : ∀ i, ℕ → Fin (a i) → N), Realizes p x ∧ Mutual L b ∧ ∀ i, Interrupt L x (b i) := by
  refine ⟨Depth.mutual, ?_⟩
  rintro ⟨N, x, a, b, hx, h, hi⟩
  exact Mutual.depth (N := N) h hx hi


/-! ## The equivalent formulation one row at a time -/

section
variable {a : Fin r → ℕ} {b : ∀ i, ℕ → Fin (a i) → M}

def others (b : ∀ i, ℕ → Fin (a i) → M) (i : Fin r) : Set M :=
  {z | ∃ j, j ≠ i ∧ ∃ n d, b j n d = z}

theorem Mutual.indisc (h : Mutual L b) (i : Fin r) : Indisc L (others b i) (b i) := by
  intro δ hδ hd u v hu hv
  let J := ↥(others b i)
  choose j hj n d hy using fun y : J => y.property
  let row : J ⊕ δ × Fin (a i) → Fin r := Sum.elim j (fun _ => i)
  let pos : ∀ w, Fin (a (row w))
    | .inl y => d y
    | .inr e => e.2
  let s (q : δ → ℕ) : J ⊕ δ × Fin (a i) → ℕ := Sum.elim n (q ∘ Prod.fst)
  have he (q : δ → ℕ) : (fun w => b (row w) (s q w) (pos w)) =
      Sum.elim Subtype.val (Function.uncurry (b i ∘ q)) := by
    funext w
    cases w with
    | inl y => exact hy y
    | inr e => rfl
  have ho (w w') (e : row w = row w') : s u w < s u w' ↔ s v w < s v w' := by
    rcases w with w|w <;> rcases w' with w'|w'
    · exact Iff.rfl
    · exact (hj w e).elim
    · exact (hj w' e.symm).elim
    · exact hu.lt_iff_lt.trans hv.lt_iff_lt.symm
  have ht := h _ row pos _ _ ho
  rw [he, he] at ht
  exact ht

theorem change_row {i : Fin r} (h : Indisc L (others b i) (b i))
    {I : Type} [Finite I] (row : I → Fin r) (pos : ∀ j, Fin (a (row j))) (s t : I → ℕ)
    (hs : ∀ j k, row j = i → row k = i → (s j < s k ↔ t j < t k))
    (ht : ∀ j, row j ≠ i → s j = t j) :
    Same L (fun j => b (row j) (s j) (pos j)) (fun j => b (row j) (t j) (pos j)) := by
  let J := {j // row j = i}
  obtain ⟨D, e, v, hv, hu, hv'⟩ := order_factor
    (s := fun j : J => s j.val) (t := fun j : J => t j.val)
    (fun j k => hs _ _ j.property k.property)
  have he := h (Subtype.val : ↥D → ℕ) v (fun _ _ h' => h') hv
  apply Same.of_rel he
  intro j
  by_cases hj : row j = i
  · subst i
    let d := e ⟨j, rfl⟩
    have h₁ : d.val = s j := congrFun hu ⟨j, rfl⟩
    have h₂ : v d = t j := congrFun hv' ⟨j, rfl⟩
    rw [← h₁, ← h₂]
    exact ⟨.inr (d, pos j), rfl, rfl⟩
  rw [← ht j hj]
  exact ⟨.inl ⟨_, row j, hj, s j, pos j, rfl⟩, rfl, rfl⟩

theorem mutual_iff_indisc : Mutual L b ↔ ∀ i, Indisc L (others b i) (b i) := by
  refine ⟨Mutual.indisc, ?_⟩
  intro h I row pos s t hs
  apply Same.of_finite
  intro J hJ f
  let q (F : Finset (Fin r)) (j : J) := if row (f j) ∈ F then t (f j) else s (f j)
  have move (F : Finset (Fin r)) :
      Same L (fun j => b (row (f j)) (s (f j)) (pos (f j)))
        (fun j => b (row (f j)) (q F j) (pos (f j))) := by
    induction F using Finset.induction_on with
    | empty =>
      simp only [q, notMem_empty, ite_false]
      exact Same.refl _
    | @insert i F hi ih =>
      apply ih.trans
      refine change_row (h i) (row ∘ f) (fun j => pos (f j)) (q F) (q (insert i F)) ?_ ?_
      · intro j k hj hk
        change row (f j) = i at hj
        change row (f k) = i at hk
        simpa only [q, hj, hk, hi, ite_false, mem_insert_self, ite_true] using
          hs (f j) (f k) (hj.trans hk.symm)
      intro j hj
      change row (f j) ≠ i at hj
      simp only [q, mem_insert, hj, false_or]
  simpa only [q, mem_univ, ite_true, Function.comp_def] using move univ

theorem interrupt_iff {x : Fin m → M} {z : ℕ → Fin k → M} :
    Interrupt L x z ↔ ¬Indisc L (Set.range x) z := by
  constructor
  · rintro ⟨l, u, v, hu, hv, hn⟩ h
    exact hn ((h u v hu hv).with_params x (fun i => ⟨i, rfl⟩))
  intro hn
  by_contra H
  apply hn
  intro δ hδ hd u v hu hv
  let := Fintype.ofFinite δ
  let d := Fintype.orderIsoFinOfCardEq δ rfl
  have he : Same L (Sum.elim x (block (u ∘ d) z)) (Sum.elim x (block (v ∘ d) z)) := by
    by_contra h
    exact H ⟨_, _, _, hu.comp d.strictMono, hv.comp d.strictMono, h⟩
  have e (w : δ → ℕ) : block (w ∘ d) z ∘ Prod.map d.symm id = Function.uncurry (z ∘ w) := by
    funext j
    simp only [block, Function.comp_apply, Prod.map_fst, Prod.map_snd, OrderIso.apply_symm_apply,
      id_eq, Function.uncurry]
  simpa only [e] using (SameAt.range_pair he).comp (Prod.map d.symm id)

end

open scoped ENNReal

/-- Among any r + 1 mutually indiscernible sequences one remains
indiscernible over the realization. This characterizes the density bound. -/
theorem density_le_iff_indisc :
    density T p ≤ (r : ℝ≥0∞) ↔
      ∀ (N : T.ModelType.{0, 0, 0}) (x : Fin m → N) (a : Fin (r+1) → ℕ)
        (b : ∀ i, ℕ → Fin (a i) → N), Realizes p x →
          (∀ i, Indisc L (others b i) (b i)) → ∃ i, Indisc L (Set.range x) (b i) := by
  rw [density_le_nat_iff, depth_iff_mutual]
  constructor
  · intro h N x a b hx hb
    by_contra! he
    exact h ⟨N, x, a, b, hx, mutual_iff_indisc.mpr hb, fun i => interrupt_iff.mpr (he i)⟩
  rintro h ⟨N, x, a, b, hx, hb, he⟩
  obtain ⟨i, hi⟩ := h N x a b hx hb.indisc
  exact interrupt_iff.mp (he i) hi

end
end VC
