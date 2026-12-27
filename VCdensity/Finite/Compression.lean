module

public import Mathlib.Combinatorics.SetFamily.Shadow
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import VCdensity.Density

/-! # Compressing an independent family and finding a productive degree -/

namespace VC
@[expose] public section

/-! ## A monomial basis by down-compression

Compress the *rows* of the evaluation matrix. The final rows form a lower
set, so the containment matrix on them is triangular. Independence of any
selected columns survives reversing one compression. Subtracting the rows
of each surviving pair first kills the coefficients of columns containing
the compressed coordinate. The other coefficients see only the projection.
-/

section

open Finset
open scoped FinsetFamily

variable {α : Type} [DecidableEq α] {K : Type} [Ring K] {A B D : Finset (Finset α)} {i j : α}

/-- Evaluation of a square-free monomial with support s at a trace u. -/
def monomial (K : Type) [Ring K] (s u : Finset α) : K := if s ⊆ u then 1 else 0

/-- The supports in B index independent columns on the rows in A. -/
def Independent (K : Type) [Ring K] (A B : Finset (Finset α)) : Prop :=
  LinearIndependent K (fun s : ↥B => fun t : ↥A => monomial K s.val t.val)

theorem independent_iff : Independent K A B ↔
    ∀ c : ↥B → K, (∀ t ∈ A, (∑ s : ↥B, if s.val ⊆ t then c s else 0) = 0) →
      ∀ s, c s = 0 := by
  classical
  rw [Independent, Fintype.linearIndependent_iff]
  simp only [funext_iff, Finset.sum_apply, Pi.smul_apply, Pi.zero_apply,
    monomial, smul_eq_mul, mul_ite, mul_one, mul_zero]
  simp [Subtype.forall]

theorem Independent.restrict (h : Independent K A B) (hd : D ⊆ B) :
    Independent K A D := by
  unfold Independent at h ⊢
  let f : ↥D → ↥B := fun a => ⟨a.val, hd a.property⟩
  exact h.comp f (fun _ _ e => Subtype.ext (congrArg (fun v : ↥B => v.val) e))

/-- The containment matrix on any family of distinct sets is unitriangular. -/
theorem independent_self (K : Type) [Ring K] (A : Finset (Finset α)) :
    Independent K A A := by
  classical
  rw [independent_iff]
  intro c h s
  suffices H : ∀ t : Finset α, ∀ ht : t ∈ A, c ⟨t, ht⟩ = 0 from H s.val s.property
  intro t
  induction t using Finset.strongInductionOn with
  | _ t ih =>
    intro ht
    have he := h t ht
    rw [Finset.sum_eq_single (⟨t, ht⟩ : ↥A)] at he
    · simpa only [ite_eq_left (Subset.refl t)] using he
    · intro v _ hv
      by_cases hv' : v.val ⊆ t
      · have hlt := Finset.ssubset_iff_subset_ne.mpr ⟨hv', fun hvt => hv (Subtype.ext hvt)⟩
        rw [ite_eq_left hv']
        exact ih v.val hlt v.property
      · exact ite_eq_right hv'
    · simp

theorem Independent.of_compression (h : Independent K (𝓓 i A) B) : Independent K A B := by
  classical
  rw [independent_iff] at h ⊢
  intro c hc
  let d : ↥B → K := fun s => if i ∈ s.val then c s else 0
  have hd : ∀ s, d s = 0 := by
    apply h
    intro t ht
    by_cases hit : i ∈ t
    · have ha : t ∈ A ∧ t.erase i ∈ A := by
        rcases Down.mem_compression.mp ht with h' | ⟨hn, hi⟩
        · exact h'
        · rw [insert_eq_of_mem hit] at hi
          exact (hn hi).elim
      have eq := congrArg₂ (fun u v : K => u - v) (hc t ha.1) (hc (t.erase i) ha.2)
      rw [← sum_sub_distrib, sub_zero] at eq
      refine Eq.trans (sum_congr rfl fun s _ => ?_) eq
      by_cases hs : s.val ⊆ t <;> by_cases his : i ∈ s.val <;>
        simp [d, subset_erase, hs, his]
    · apply sum_eq_zero
      intro s _
      by_cases hs : s.val ⊆ t
      · have hsi : i ∉ s.val := fun hi => hit (hs hi)
        simp [d, hsi]
      · simp [hs]
  apply h
  intro t ht
  rcases Down.mem_compression.mp ht with ⟨ha, _⟩ | ⟨_, ha⟩
  · exact hc t ha
  refine Eq.trans (sum_congr rfl fun s _ => ?_) (hc _ ha)
  by_cases hs : i ∈ s.val
  · have hz : c s = 0 := by simpa [d, hs] using hd s
    simp [hz]
  · simp only [subset_insert_iff_of_notMem hs]

/-- Down-compression preserves closure under a previously used deletion. -/
theorem erase_closed_compress (h : ∀ s ∈ A, s.erase j ∈ A) :
    ∀ s ∈ 𝓓 i A, s.erase j ∈ 𝓓 i A := by
  intro s hs
  by_cases hij : i = j
  · subst j
    exact Down.erase_mem_compression_of_mem_compression hs
  apply Down.mem_compression.mpr
  rcases Down.mem_compression.mp hs with ⟨ha, hb⟩ | ⟨ha, hb⟩
  · left
    have he : (s.erase j).erase i = (s.erase i).erase j := by
      ext
      simp [and_left_comm]
    exact ⟨h s ha, he.symm ▸ h _ hb⟩
  · have hi : i ∉ s := by
      intro hi
      rw [insert_eq_of_mem hi] at hb
      exact ha hb
    by_cases hd : s.erase j ∈ A
    · have hni : i ∉ s.erase j := fun hh => hi (mem_erase.mp hh).2
      exact Or.inl ⟨hd, by rwa [erase_eq_of_notMem hni]⟩
    · exact Or.inr ⟨hd, by simpa only [erase_insert_of_ne hij] using h _ hb⟩

/-- A compressed family of supports gives an independent basis of the
same cardinality as the original trace family. All supports are shattered. -/
theorem compression_basis [Fintype α] (A : Finset (Finset α)) :
    ∃ B : Finset (Finset α), B.card = A.card ∧ IsLowerSet (B : Set (Finset α)) ∧
      (∀ s ∈ B, A.Shatters s) ∧ ∀ (K : Type) [Ring K], Independent K A B := by
  classical
  have aux (u : Finset α) :
      ∃ B : Finset (Finset α), B.card = A.card ∧
      (∀ i ∈ u, ∀ s ∈ B, s.erase i ∈ B) ∧ (∀ s, B.Shatters s → A.Shatters s) ∧
      ∀ (K : Type) [Ring K] (D : Finset (Finset α)), Independent K B D → Independent K A D := by
    induction u using Finset.induction_on with
    | empty => exact ⟨A, rfl, by simp, fun _ h => h, fun _ _ _ h => h⟩
    | @insert i u _ ih =>
      obtain ⟨B, hB, he, hs, h⟩ := ih
      refine ⟨𝓓 i B, (Down.card_compression _ _).trans hB, ?_,
        fun _ hh => hs _ hh.of_compression, fun _ _ _ hh => h _ _ hh.of_compression⟩
      intro j hj
      rcases mem_insert.mp hj with rfl | hj
      · exact fun _ hh => Down.erase_mem_compression_of_mem_compression hh
      · exact erase_closed_compress (he _ hj)
  obtain ⟨B, hB, he, hs, h⟩ := aux univ
  have hl : IsLowerSet (B : Set (Finset α)) := by
    intro t s hst ht
    change t ∈ B at ht
    change s ⊆ t at hst
    induction t using Finset.strongInductionOn with
    | _ t ih =>
      by_cases e : s = t
      · exact e.symm ▸ ht
      obtain ⟨a, ha, ha'⟩ := exists_of_ssubset (Finset.ssubset_iff_subset_ne.mpr ⟨hst, e⟩)
      exact ih (t.erase a) (erase_ssubset ha) (he a (mem_univ _) t ht)
        (subset_erase.mpr ⟨hst, ha'⟩)
  exact ⟨B, hB, hl, fun s hmem => hs s (shatters_of_forall_subset
    (fun _ hsub => hl hsub hmem)), fun K _ => h K B (independent_self K B)⟩

end

/-! ## Reduction to one degree

A shadow counts each distinct result of deleting a position just once.
For a family of t-sets, count incidences by summing over the t possible
choices of a distinguished element. This transfers a shadow estimate
on degree k to every higher layer, with no loss in its constant.
-/

section

open Finset
open scoped FinsetFamily

variable {α : Type} [DecidableEq α] {n r d t k C : ℕ} {B H : Finset (Finset α)}

theorem link_size (i : α) (hs : (H : Set (Finset α)).Sized (t+1)) :
    (H.memberSubfamily i : Set (Finset α)).Sized t := by
  intro s h
  obtain ⟨hs', hi⟩ := mem_memberSubfamily.mp h
  exact Nat.succ.inj ((card_insert_of_notMem hi).symm.trans (hs hs'))

theorem link_subset (i : α) (hl : IsLowerSet (B : Set (Finset α))) (h : H ⊆ B) :
    H.memberSubfamily i ⊆ B := by
  intro s hs
  exact hl (subset_insert i s) (h (mem_memberSubfamily.mp hs).1)

theorem link_shadow (i : α) (H : Finset (Finset α)) :
    ∂ (H.memberSubfamily i) ⊆ (∂ H).memberSubfamily i := by
  intro t ht
  obtain ⟨s, hs, a, ha, rfl⟩ := mem_shadow_iff.mp ht
  obtain ⟨hs', hi⟩ := mem_memberSubfamily.mp hs
  have hia : i ≠ a := ne_of_mem_of_not_mem ha hi |>.symm
  refine mem_memberSubfamily.mpr ⟨?_, fun h => hi (mem_erase.mp h).2⟩
  rw [← erase_insert_of_ne hia]
  exact erase_mem_shadow hs' (mem_insert_of_mem ha)

theorem sum_card_links [Fintype α] (hs : (H : Set (Finset α)).Sized t) :
    ∑ i, (H.memberSubfamily i).card = t * H.card := by
  have eq (i : α) : (H.memberSubfamily i).card = ∑ s ∈ H, if i ∈ s then 1 else 0 := by
    rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
    exact Nat.add_right_cancel ((card_memberSubfamily_add_card_nonMemberSubfamily i H).trans
      (card_filter_add_card_filter_not (s := H) (fun s => i ∈ s)).symm)
  simp_rw [eq]
  rw [sum_comm]
  calc
    _ = ∑ _s ∈ H, t := by
      refine sum_congr rfl fun s h => ?_
      rw [← sum_filter, sum_const, smul_eq_mul, mul_one]
      simpa using hs h
    _ = _ := by simp [Nat.mul_comm]

/-- Bounds for all subfamilies at degree k propagate to all degrees ≥ k. -/
theorem propagate_shadow [Fintype α] (hl : IsLowerSet (B : Set (Finset α)))
    (hbase : ∀ U ⊆ B, (U : Set (Finset α)).Sized k → U.card ≤ C * (∂ U).card)
    (ht : k ≤ t) (h : H ⊆ B) (hs : (H : Set (Finset α)).Sized t) :
    H.card ≤ C * (∂ H).card := by
  induction ht generalizing H with
  | refl => exact hbase H h hs
  | @step t _ ih =>
    apply Nat.le_of_mul_le_mul_left _ (Nat.succ_pos t)
    calc
      _ = ∑ i, (H.memberSubfamily i).card := (sum_card_links hs).symm
      _ ≤ ∑ i, C * ((∂ H).memberSubfamily i).card := by
        apply sum_le_sum
        intro i _
        exact (ih (link_subset i hl h) (link_size i hs)).trans
          (Nat.mul_le_mul_left _ (card_le_card (link_shadow i H)))
      _ = C * (t * (∂ H).card) := by
        rw [← mul_sum, sum_card_links hs.shadow, Nat.succ_sub_one]
      _ ≤ (t+1) * (C * (∂ H).card) := by
        rw [Nat.mul_left_comm C t]
        exact Nat.mul_le_mul_right _ (Nat.le_succ t)

theorem lower_set_layer_bound {B : Finset (Finset (Fin n))} (hn : 0 < n) (hc : 0 < C)
    (hl : IsLowerSet (B : Set (Finset (Fin n))))
    (hbase : ∀ U ⊆ B, (U : Set (Finset (Fin n))).Sized (r+1) → U.card ≤ C * (∂ U).card)
    (t : ℕ) : (B.slice t).card ≤ n^r*C^t := by
  induction t with
  | zero =>
    have h := (sized_slice (𝒜 := B) (r := 0)).card_le
    have h' : (B.slice 0).card ≤ 1 := by simpa using h
    simpa using h'.trans (show 1 ≤ n^r from Nat.pow_pos hn)
  | succ t ih =>
    by_cases ht : t+1 ≤ r
    · have hchoose := (sized_slice (𝒜 := B) (r := t+1)).card_le
      rw [Fintype.card_fin] at hchoose
      exact hchoose.trans (((Nat.choose_le_pow _ _).trans (Nat.pow_le_pow_right hn ht)).trans
        (Nat.le_mul_of_pos_right _ (Nat.pow_pos hc)))
    have hsub : ∂ (B.slice (t+1)) ⊆ B.slice t := by
      intro s hs
      obtain ⟨u, hu, hsu, hcard⟩ := mem_shadow_iff_exists_mem_card_add_one.mp hs
      obtain ⟨hu', he⟩ := mem_slice.mp hu
      exact mem_slice.mpr ⟨hl hsu hu', by omega⟩
    have hstep := propagate_shadow hl hbase (show r+1 ≤ t+1 by omega)
      (slice_subset (𝒜 := B) (r := t+1)) sized_slice
    refine hstep.trans ((Nat.mul_le_mul_left _ ((card_le_card hsub).trans ih)).trans ?_)
    rw [pow_succ', Nat.mul_left_comm C]

theorem lower_set_bound {B : Finset (Finset (Fin n))} (hn : 0 < n) (hc : 0 < C)
    (hl : IsLowerSet (B : Set (Finset (Fin n)))) (hd : ∀ s ∈ B, s.card ≤ d)
    (hbase : ∀ U ⊆ B, (U : Set (Finset (Fin n))).Sized (r+1) → U.card ≤ C * (∂ U).card) :
    B.card ≤ (d+1)*(n^r*C^d) := by
  have eq : B.card = ∑ t ∈ Iic d, (B.slice t).card :=
    card_eq_sum_card_fiberwise (f := Finset.card) (fun s hs => mem_Iic.mpr (hd s hs))
  calc
    _ = _ := eq
    _ ≤ ∑ _t ∈ Iic d, n^r*C^d := by
      apply sum_le_sum
      intro t ht
      exact (lower_set_layer_bound hn hc hl hbase t).trans
        (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right hc (mem_Iic.mp ht)))
    _ = _ := by simp

/-- If the trace count is too large, independent products of degree exactly
r+1 outnumber their shadow by the chosen factor. -/
theorem independent_obstruction {A : Finset (Finset (Fin n))}
    (hn : 0 < n) (hc : 0 < C) (hd : A.vcDim ≤ d)
    (h : (d+1)*(n^r*C^d) < A.card) :
    ∃ H : Finset (Finset (Fin n)), (H : Set (Finset (Fin n))).Sized (r+1) ∧
      C * (∂ H).card < H.card ∧ ∀ (K : Type) [Ring K], Independent K A H := by
  obtain ⟨B, hB, hl, hsh, hind⟩ := compression_basis A
  by_contra! hh
  apply Nat.not_le_of_gt h
  rw [← hB]
  refine lower_set_bound hn hc hl (fun s hs => (hsh s hs).card_le_vcDim.trans hd) ?_
  intro U hU hs
  by_contra! hlt
  obtain ⟨K, hK, hbad⟩ := hh U hs hlt
  exact hbad ((hind K).restrict hU)

end

/-! ## From failure of a numerical estimate to a fixed-degree obstruction

A family H of t-subsets is measured against the number of all of its
distinct one-element deletions. Everything in the reduction, including
the conversion of asymptotic bounds to uniform bounds, is quantitative.
-/

section

open FirstOrder FirstOrder.Language Finset
open scoped FinsetFamily ENNReal

variable {L : Language.{0, 0}} {m k r d n : ℕ} {T : L.Theory} {p : Set (L.Formula (Fin m))}
    {φ : L.Formula (Fin m ⊕ Fin k)} {M : Type} [L.Structure M] {b : Fin n → Fin k → M}

/-- A column indexed by a support s is the indicator of the conjunction
of exactly those positive instances. -/
noncomputable def column (K : Type) [Ring K] (φ : L.Formula (Fin m ⊕ Fin k))
    (b : Fin n → Fin k → M) (s : Finset (Fin n)) (x : Fin m → M) : K := by
  classical
  exact if ∀ i ∈ s, Holds φ x (b i) then 1 else 0

theorem column_eq_monomial (K : Type) [Ring K] {x : Fin m → M} {u s : Finset (Fin n)}
    (h : ∀ j, j ∈ u ↔ Holds φ x (b j)) :
    column K φ b s x = monomial K s u := by
  classical
  have hiff : (∀ i ∈ s, Holds φ x (b i)) ↔ s ⊆ u :=
    ⟨fun hh i hi => (h i).mpr (hh _ hi), fun hh i hi => (h i).mp (hh hi)⟩
  simp only [column, monomial, hiff]

theorem Independent.on_realizations {K : Type} [Ring K] {H : Finset (Finset (Fin n))}
    (h : Independent K (traces p φ b) H) :
    LinearIndependent K (fun s : ↥H => fun x : {x : Fin m → M // Realizes p x} =>
      column K φ b s.val x.val) := by
  apply Fintype.linearIndependent_iff.mpr
  intro c hc
  apply Fintype.linearIndependent_iff.mp h c
  funext u
  obtain ⟨x, hx, hu⟩ := mem_traces.mp u.property
  have he := congrFun hc ⟨x, hx⟩
  rw [Finset.sum_apply] at he ⊢
  simp only [Pi.smul_apply, Pi.zero_apply, column_eq_monomial K hu] at he ⊢
  exact he

/-- Traces of small samples never obstruct a bound above a fixed threshold. -/
theorem Growth.of_tail {e C : ℝ} (he : 0 ≤ e) (n₀ : ℕ)
    (h : ∀ n : ℕ, n₀ ≤ n → 0 < n →
      ∀ (N : T.ModelType.{0, 0, 0}) (b : Fin n → Fin k → N),
        ((traces p φ b).card : ℝ) ≤ C * (n:ℝ)^e) : Growth T p φ e := by
  refine ⟨max C ((2:ℝ)^n₀), lt_max_of_lt_right (by positivity), fun n hn N b => ?_⟩
  rcases le_total n₀ n with h₁ | h₁
  · exact (h n h₁ hn N b).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have h2 : (traces p φ b).card ≤ 2^n := by
      simpa using (traces p φ b).card_le_univ
    have h3 : ((traces p φ b).card : ℝ) ≤ (2:ℝ)^n₀ := by
      exact_mod_cast h2.trans (Nat.pow_le_pow_right (by decide : 0 < 2) h₁)
    exact (h3.trans (le_max_right _ _)).trans (le_mul_of_one_le_right
      (le_max_of_le_right (by positivity)) (Real.one_le_rpow (by exact_mod_cast hn) he))

/-- A power gain on the shadow at degree t, for arbitrarily large samples.
The rows are actual realizations of p in the model of the sample. -/
def ManyProducts (T : L.Theory) (p : Set (L.Formula (Fin m)))
    (φ : L.Formula (Fin m ⊕ Fin k)) (t : ℕ) (a : ℝ) : Prop :=
  ∀ n₀ : ℕ, ∃ n : ℕ, n₀ ≤ n ∧ 0 < n ∧
    ∃ (N : T.ModelType.{0, 0, 0}) (b : Fin n → Fin k → N) (H : Finset (Finset (Fin n))),
      (H : Set (Finset (Fin n))).Sized t ∧
      (n:ℝ)^a * ((∂ H).card : ℝ) < (H.card : ℝ) ∧
      LinearIndependent ℝ (fun s : ↥H => fun x : {x : Fin m → N // Realizes p x} =>
        column ℝ φ b s.val x.val)

/-- The real-variable estimate used with the integer threshold ⌈n^a⌉. -/
theorem ceil_bound (hn : 0 < n) {ε : ℝ} (hε : 0 < ε) (r d : ℕ) :
    let a := ε/((d:ℝ)+1)
    (((d+1)*(n^r*⌈(n:ℝ)^a⌉₊^d) : ℕ) : ℝ) ≤
      (((d:ℝ)+1)*2^d)*(n:ℝ)^((r:ℝ)+ε) := by
  intro a
  have hpos : 0 < (n:ℝ) := by exact_mod_cast hn
  have hn1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  have ha : 0 < a := by unfold a; positivity
  have ha1 : 1 ≤ (n:ℝ)^a := Real.one_le_rpow hn1 ha.le
  have hc : (⌈(n:ℝ)^a⌉₊:ℝ) ≤ 2*(n:ℝ)^a := by
    have h := Nat.ceil_lt_add_one (a := (n:ℝ)^a) (by positivity)
    linarith
  have hle : a * (d:ℝ) ≤ ε := by
    have eq : a * ((d:ℝ)+1) = ε := div_mul_cancel₀ _ (by positivity)
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) ha.le).trans_eq eq
  push_cast
  calc
    _ ≤ ((d:ℝ)+1)*((n:ℝ)^r*(2*(n:ℝ)^a)^d) := by gcongr
    _ = ((d:ℝ)+1)*2^d*((n:ℝ)^r*((n:ℝ)^a)^d) := by rw [mul_pow]; ring
    _ ≤ _ := by
      rw [← Real.rpow_mul_natCast hpos.le, Real.rpow_add hpos, Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn1 hle)
          (by positivity)) (by positivity)

/-- The fixed-degree reduction in Section 2, with no assumptions on label rank. -/
theorem manyProducts_of_not_growth (hr : ¬Depth T p (r+1)) {ε : ℝ} (hε : 0 < ε)
    (h : ¬Growth T p φ ((r:ℝ)+ε)) :
    ∃ a : ℝ, 0 < a ∧ ManyProducts T p φ (r+1) a := by
  obtain ⟨d, hd⟩ := vcDim_bound hr φ
  let a := ε/((d:ℝ)+1)
  refine ⟨a, by unfold a; positivity, fun n₀ => ?_⟩
  let C := ((d:ℝ)+1)*2^d
  have htail := mt (Growth.of_tail (e := (r:ℝ)+ε) (C := C) (by positivity) n₀) h
  push Not at htail
  obtain ⟨n, hn₀, hn, N, b, hb⟩ := htail
  let z := (n:ℝ)^a
  have hz : 0 < z := by unfold z; positivity
  have hh : (d+1)*(n^r*⌈z⌉₊^d) < (traces p φ b).card := by
    apply (Nat.cast_lt (α := ℝ)).mp
    exact lt_of_le_of_lt (ceil_bound hn hε r d) hb
  obtain ⟨H, hs, hH, hi⟩ := independent_obstruction hn (Nat.ceil_pos.mpr hz) (hd n N b) hh
  refine ⟨n, hn₀, hn, N, b, H, hs, ?_, (hi ℝ).on_realizations⟩
  exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.le_ceil z) (by positivity))
    (by exact_mod_cast hH)

end

end
end VC
