module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Combinatorics.Pigeonhole
public import Mathlib.Data.Fintype.Sets
public import VCdensity.Finite.Sampling

/-! # A bounded majority representation of every trace -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Forcing bits by a pattern -/

section
variable {α : Type} {n d : ℕ}

namespace Teaching

abbrev Class (α : Type) := Finset (α → Prop)

def Omit (s : Class α) (d : ℕ) : Prop :=
  ∀ x : Fin d → α, ¬ ∀ p : Fin d → Prop, ∃ c ∈ s, ∀ i, c (x i) ↔ p i

noncomputable def cost (d : ℕ) := Fintype.card (Fin d → Prop) * d

noncomputable def budget : ℕ → ℕ
| 0 => 0
| d+1 => cost d + budget d

noncomputable def cell (s : Class α) (c : α → Prop) (t : Finset α) :=
  s.filter fun z => ∀ a ∈ t, z a ↔ c a

variable {s : Class α} {c : α → Prop} {t : Finset α}

@[simp] theorem mem_cell {z : α → Prop} :
    z ∈ cell s c t ↔ z ∈ s ∧ ∀ a ∈ t, z a ↔ c a := mem_filter

theorem forced (hs : Omit s (d+1)) {x : Fin d → α}
    (hx : ∀ p : Fin d → Prop, ∃ z ∈ cell s c t, ∀ i, z (x i) ↔ p i)
    (a : α) (ha : a ∈ t) :
    ∃ p : Fin d → Prop, ∀ z ∈ s, (∀ i, z (x i) ↔ p i) → (z a ↔ c a) := by
  by_contra! hh
  apply hs (Fin.cons a x)
  intro p
  let q := fun i : Fin d => p i.succ
  suffices ∃ z ∈ s, (z a ↔ p 0) ∧ ∀ i, z (x i) ↔ q i by
    obtain ⟨z, hz, he, hq⟩ := this
    refine ⟨z, hz, ?_⟩
    intro i
    cases i using Fin.cases with
    | zero => simpa using he
    | succ i => simpa [q] using hq i
  by_cases hp : c a ↔ p 0
  · obtain ⟨z, hz, he⟩ := hx q
    exact ⟨z, (mem_cell.mp hz).1, ((mem_cell.mp hz).2 a ha).trans hp, he⟩
  obtain ⟨z, hz, he, hh⟩ := hh q
  exact ⟨z, hz, by tauto, he⟩

theorem replacement (hs : Omit s (d+1)) {x : Fin d → α}
    (hx : ∀ p : Fin d → Prop, ∃ z ∈ cell s c t, ∀ i, z (x i) ↔ p i)
    (ht : t.card = cost d) :
    ∃ y ∈ s, ∃ u : Finset α, u.card ≤ cost d ∧ cell s y u ⊆ cell s c t ∧
        univ.image x ⊆ u := by
  choose! f hf using forced hs hx
  obtain ⟨p, _, hp⟩ := exists_le_card_fiber_of_mul_le_card_of_maps_to
    (s := t) (t := univ) (n := d) (f := f) (fun _ _ => mem_univ _) univ_nonempty
    (by rw [card_univ]; exact ht.ge)
  let v := t.filter fun a => f a = p
  have hv : v ⊆ t := filter_subset _ _
  obtain ⟨y, hy, hp'⟩ := hx p
  obtain ⟨hs', ht'⟩ := mem_cell.mp hy
  refine ⟨y, hs', (t \ v) ∪ univ.image x, ?_, ?_, subset_union_right⟩
  · refine card_union_le _ _ |>.trans ?_
    rw [card_sdiff_of_subset hv]
    have hu : (univ.image x).card ≤ d := card_image_le.trans (by simp)
    change d ≤ v.card at hp
    have := card_le_card hv
    omega
  intro z hz
  obtain ⟨hz, hzu⟩ := mem_cell.mp hz
  refine mem_cell.mpr ⟨hz, fun a ha => ?_⟩
  by_cases h : f a = p
  · apply hf a ha z hz
    intro i
    rw [h]
    exact (hzu _ (mem_union_right _ (mem_image_of_mem _ (mem_univ i)))).trans (hp' i)
  exact (hzu _ (mem_union_left _ (mem_sdiff.mpr
    ⟨ha, fun hh => h (mem_filter.mp hh).2⟩))).trans (ht' _ ha)

end Teaching

end

/-! ## A bounded teaching set for some concept in every subclass -/

section
variable {α β : Type} {n d k : ℕ}

namespace Teaching
variable {s : Class α} [Fintype α]

theorem smaller (hs : Omit s (d+1)) (h : s.Nonempty) (hd : 0 < d) :
    ∃ c ∈ s, ∃ t : Finset α, t.card ≤ cost d ∧ Omit (cell s c t) d := by
  let P := s ×ˢ (univ : Finset (Finset α)).filter (fun t => t.card ≤ cost d)
  have hP : P.Nonempty := by
    obtain ⟨z, hz⟩ := h
    exact ⟨(z, ∅), mem_product.mpr ⟨hz, by simp⟩⟩
  obtain ⟨⟨c, t⟩, hp, hmin⟩ := exists_min_image P (fun p => (cell s p.1 p.2).card) hP
  have hc : c ∈ s := (mem_product.mp hp).1
  have ht : t.card ≤ cost d := (mem_filter.mp (mem_product.mp hp).2).2
  refine ⟨c, hc, t, ht, fun x hx => ?_⟩
  let i : Fin d := ⟨0, hd⟩
  have shrink (y : α → Prop) (hy : y ∈ s) (u : Finset α)
      (hu : u.card ≤ cost d) (hs' : cell s y u ⊆ cell s c t) (hi : x i ∈ u) : False := by
    have he : cell s y u = cell s c t := eq_of_subset_of_card_le hs'
      (hmin (y, u) (mem_product.mpr ⟨hy, mem_filter.mpr ⟨mem_univ _, hu⟩⟩))
    obtain ⟨z, hz, hzi⟩ := hx (fun _ => ¬ y (x i))
    rw [← he] at hz
    exact iff_not_self (((mem_cell.mp hz).2 _ hi).symm.trans (hzi i))
  rcases ht.eq_or_lt with he|hlt
  · obtain ⟨y, hy, u, hu, hs', hi⟩ := replacement hs hx he
    exact shrink y hy u hu hs' (hi (mem_image_of_mem x (mem_univ i)))
  apply shrink c hc (insert (x i) t) ((card_insert_le _ _).trans hlt) _ (mem_insert_self _ _)
  exact fun z hz => mem_cell.mpr ⟨(mem_cell.mp hz).1, fun a ha =>
    (mem_cell.mp hz).2 a (mem_insert_of_mem ha)⟩

omit [Fintype α] in
theorem same (hs : Omit s 1) {c z : α → Prop} (hc : c ∈ s) (hz : z ∈ s) : z = c := by
  funext a
  apply propext
  by_contra he
  apply hs (fun _ => a)
  intro p
  by_cases h : z a ↔ p 0
  · exact ⟨z, hz, fun i => by rw [Subsingleton.elim i 0]; exact h⟩
  refine ⟨c, hc, fun i => ?_⟩
  rw [Subsingleton.elim i 0]
  tauto

theorem isolate (hs : Omit s d) (h : s.Nonempty) :
    ∃ c ∈ s, ∃ t : Finset α, t.card ≤ budget d ∧
      ∀ z ∈ s, (∀ a ∈ t, z a ↔ c a) → z = c := by
  induction d generalizing s with
  | zero =>
    obtain ⟨c, hc⟩ := h
    exact False.elim (hs Fin.elim0 (fun _ => ⟨c, hc, fun i => Fin.elim0 i⟩))
  | succ d ih =>
    rcases d.eq_zero_or_pos with rfl|hd
    · obtain ⟨c, hc⟩ := h
      exact ⟨c, hc, ∅, by simp, fun _ hz _ => same hs hc hz⟩
    obtain ⟨c, hc, t, ht, h'⟩ := smaller hs h hd
    obtain ⟨y, hy, u, hu, he⟩ := ih h' ⟨c, by simp [hc]⟩
    obtain ⟨hy, hyt⟩ := mem_cell.mp hy
    refine ⟨y, hy, t ∪ u, ?_, fun z hz hzu => he z ?_ (fun a ha => hzu _ (mem_union_right _ ha))⟩
    · rw [budget]
      exact (card_union_le _ _).trans (Nat.add_le_add ht hu)
    exact mem_cell.mpr ⟨hz, fun a ha => (hzu a (mem_union_left _ ha)).trans (hyt _ ha)⟩

end Teaching

def Isolated (R : α → β → Prop) (k : ℕ) (y : β) : Prop :=
  ∃ t : Finset α, t.card ≤ k ∧ ∀ z, (∀ a ∈ t, R a z ↔ R a y) → ∀ a, R a z ↔ R a y

theorem Cutoff.restricted [Fintype α] {R : α → β → Prop} (h : Cutoff R d)
    (b : β) (x : Fin n → α) :
    ∃ y, Isolated R (n+Teaching.budget d) y ∧ ∀ i, R (x i) y ↔ R (x i) b := by
  let s : Teaching.Class α := univ.filter fun z =>
    ∃ y, (∀ i, R (x i) y ↔ R (x i) b) ∧ z = fun a => R a y
  have hs : Teaching.Omit s d := by
    intro u hu
    apply h u
    intro p
    obtain ⟨c, hc, he⟩ := hu p
    obtain ⟨y, _, rfl⟩ := (mem_filter.mp hc).2
    exact ⟨y, he⟩
  have hs' : s.Nonempty := ⟨_, mem_filter.mpr ⟨mem_univ _, b, fun _ => Iff.rfl, rfl⟩⟩
  obtain ⟨c, hc, t, ht, he⟩ := Teaching.isolate hs hs'
  obtain ⟨y, hy, rfl⟩ := (mem_filter.mp hc).2
  refine ⟨y, ⟨univ.image x ∪ t, ?_, fun z hzt => ?_⟩, hy⟩
  · exact (card_union_le _ _).trans (Nat.add_le_add (card_image_le.trans (by simp)) ht)
  have hz (i) : R (x i) z ↔ R (x i) b :=
    (hzt _ (mem_union_left _ (mem_image_of_mem x (mem_univ i)))).trans (hy i)
  have eq := he (fun a => R a z) (mem_filter.mpr ⟨mem_univ _, z, hz, rfl⟩)
    (fun a ha => hzt _ (mem_union_right _ ha))
  exact fun a => Iff.of_eq (congrFun eq a)

end

/-! ## Doubling weights on errors -/

section
variable {α β ι : Type} {n k : ℕ}

namespace Boost
variable [Fintype α] [Nonempty α]

omit [Nonempty α] in
theorem replicate (w : α → ℕ) (f : α → ℝ) :
    (∑ i : Σ a, Fin (w a), f i.1) = ∑ a, (w a:ℝ) * f a := by
  rw [Fintype.sum_sigma]
  simp

theorem weighted {E : α → β → Prop}
    (h : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → α),
      ∃ y, pr (fun i => E (f i) y) ≤ 1/10)
    (w : α → ℕ) (hp : ∀ a, 0 < w a) :
    ∃ b, (∑ a, (w a:ℝ) * bit (E a b)) ≤ 1/10 * ∑ a, (w a:ℝ) := by
  let a : α := Classical.arbitrary α
  let : Nonempty (Σ a, Fin (w a)) := ⟨⟨a, ⟨0, hp a⟩⟩⟩
  obtain ⟨b, hb⟩ := h (fun i : Σ a, Fin (w a) => i.1)
  refine ⟨b, ?_⟩
  rw [pr, freq, Fintype.expect_eq_sum_div_card] at hb
  have hh := (div_le_iff₀ (Nat.cast_pos.mpr Fintype.card_pos : (0:ℝ) < Fintype.card (Σ a, Fin (w a)))).mp hb
  rwa [replicate w (fun a => bit (E a b)), Fintype.card_sigma,
    Nat.cast_sum, show (fun a => (Fintype.card (Fin (w a)) : ℝ)) =
      (fun a => (w a:ℝ)) by simp] at hh

noncomputable def mistakes (E : α → β → Prop) (y : Fin n → β) (a : α) :=
  (univ.filter fun i => E a (y i)).card

omit [Fintype α] [Nonempty α] in
theorem cons (E : α → β → Prop) (b : β) (y : Fin n → β) (a : α) :
    (2:ℝ)^mistakes E (Fin.cons b y : Fin (n+1) → β) a =
    2^mistakes E y a + 2^mistakes E y a * bit (E a b) := by
  have he : mistakes E (Fin.cons b y : Fin (n+1) → β) a =
      (if E a b then 1 else 0) + mistakes E y a := by
    unfold mistakes
    simp only [Finset.card_filter, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ]
  rw [he, pow_add]
  by_cases h : E a b <;> simp [h, two_mul]

theorem iterate {E : α → β → Prop}
    (h : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → α),
      ∃ y, pr (fun i => E (f i) y) ≤ 1/10) (n : ℕ) :
    ∃ y : Fin n → β, ∑ a : α, (2:ℝ)^mistakes E y a ≤ (11/10)^n * Fintype.card α := by
  induction n with
  | zero => exact ⟨Fin.elim0, by simp [mistakes]⟩
  | succ n ih =>
    obtain ⟨y, hy⟩ := ih
    obtain ⟨b, hb⟩ := weighted h (fun a => 2^mistakes E y a) (fun _ => by positivity)
    push_cast at hb
    refine ⟨Fin.cons b y, ?_⟩
    simp_rw [cons]
    rw [sum_add_distrib, pow_succ]
    linarith

theorem ensemble {E : α → β → Prop}
    (h : ∀ {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → α),
      ∃ y, pr (fun i => E (f i) y) ≤ 1/10) :
    ∃ n : ℕ, 0 < n ∧ ∃ y : Fin n → β, ∀ a, pr (fun i => E a (y i)) < 1/4 := by
  have hd := tendsto_pow_atTop_atTop_of_one_lt (show (1:ℝ) < 2/(11/10)^4 by norm_num)
  obtain ⟨k, hk, hp⟩ := ((hd.eventually (eventually_gt_atTop (Fintype.card α:ℝ))).and
    (eventually_gt_atTop 0)).exists
  change _ < ((2:ℝ)/(11/10)^4)^k at hk
  rw [div_pow, ← pow_mul, lt_div_iff₀ (by positivity), mul_comm] at hk
  obtain ⟨y, hy⟩ := iterate h (4*k)
  refine ⟨4*k, by omega, y, fun a => ?_⟩
  have ht := (single_le_sum (f := fun a => (2:ℝ)^mistakes E y a)
    (fun _ _ => by positivity) (mem_univ a)).trans_lt (hy.trans_lt hk)
  have hm : mistakes E y a < k :=
    (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp ht
  rw [pr, freq_eq, card_univ, Fintype.card_fin, div_lt_iff₀ (by positivity)]
  push_cast
  change (mistakes E y a:ℝ) < _
  linarith [show (mistakes E y a:ℝ) < k by exact_mod_cast hm]

end Boost

end

/-! ## Uniform majority representation by isolated traces -/

section
variable {α β ι : Type} {m n d k r : ℕ}

theorem Isolated.list [Nonempty α] {R : α → β → Prop} {b : β}
    (h : Isolated R k b) :
    ∃ x : Fin k → α, ∀ y, (∀ i, R (x i) y ↔ R (x i) b) → ∀ a, R a y ↔ R a b := by
  obtain ⟨t, ht, he⟩ := h
  let e : ↥t ↪ Fin k := (t.equivFin.toEmbedding).trans (Fin.castLEEmb ht)
  let x := Function.extend e Subtype.val (fun _ => Classical.arbitrary α)
  refine ⟨x, fun y hy => he y fun a ha => ?_⟩
  have eq : x (e ⟨a, ha⟩) = a := e.injective.extend_apply _ _ _
  simpa only [eq] using hy (e ⟨a, ha⟩)

theorem majority_correct [Fintype α] [Nonempty α] {p : Prop} {f : α → Prop}
    (h : pr (fun i => ¬ (f i ↔ p)) < 1/2) : (1/2 < pr f) ↔ p := by
  by_cases hp : p
  · simp only [hp, iff_true, pr, freq, bit_not, expect_sub_distrib, Fintype.expect_const] at h
    exact iff_of_true (by unfold pr freq; linarith) hp
  simp only [hp, iff_false, not_not] at h
  exact iff_of_false h.not_gt hp

theorem majority (d r : ℕ) :
    ∃ k n : ℕ, ∀ {α β : Type} [Fintype α] [Nonempty α] {R : α → β → Prop},
      Cutoff R d → Cutoff (fun y x => R x y) r → ∀ b : β, ∃ y : Fin n → β,
        (∀ i, Isolated R k (y i)) ∧ ∀ a, (1/2 < pr (fun i => R a (y i))) ↔ R a b := by
  obtain ⟨m, hm, he⟩ := accurate_const (d+d)
  obtain ⟨l, hl, hf⟩ := accurate_const (r+r)
  let k := m^3 + Teaching.budget d
  refine ⟨k, l^3, ?_⟩
  intro α β inst inst' R h h' b
  let Y := {y : β // Isolated R k y}
  let E (a : α) (y : Y) := ¬ (R a y.val ↔ R a b)
  have weak {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → α) :
      ∃ y, pr (fun i => E (f i) y) ≤ 1/10 := by
    obtain ⟨x, hx⟩ := (h.charts.pull f id).detect hm
    obtain ⟨y, hy, hs⟩ := h.restricted b (f ∘ x)
    exact ⟨⟨y, hy⟩, (hx y b hs).trans he⟩
  obtain ⟨n, hn, y, hy⟩ := Boost.ensemble (E := E) weak
  let : NeZero n := ⟨hn.ne'⟩
  let : NeZero (l^3) := ⟨(pow_pos hl.1 _).ne'⟩
  have hc : Charts (fun i a => E a (y i)) (r+r) :=
    ((h'.charts.pull (fun i => (y i).val) id).pair
      (h'.charts.pull (fun _ => b) id) (fun u v => ¬ (u ↔ v))).pull
      id (fun a => (a, a))
  obtain ⟨z, hz⟩ := hl.2 hc
  refine ⟨fun i => (y (z i)).val, fun i => (y (z i)).property, fun a =>
    majority_correct ?_⟩
  change pr (fun i => E a (y (z i))) < 1/2
  linarith [(abs_le.mp (hz a)).2, hy a]

end

end
end VC
