module

public import VCdensity.Graph.Volumes

/-! # Choosing a type with positive mass on each record -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Replacing the atom argument by a finite conditional estimate -/

section
variable {α γ : Type}

variable [Fintype α] {ε δ : ℝ}

theorem pr_parts (f g : α → Prop) :
    pr (fun x => f x ∧ g x) + pr (fun x => f x ∧ ¬g x) = pr f := by
  unfold pr freq
  rw [← expect_add_distrib]
  apply expect_congr rfl
  intro i _
  by_cases hg : g i <;> simp [hg]

theorem pr_disjoint {f g h : α → Prop} (hf : ∀ x, f x → h x) (hg : ∀ x, g x → h x)
    (he : ∀ x, f x → ¬g x) : pr f + pr g ≤ pr h := by
  rw [← pr_parts h f]
  exact add_le_add (pr_split fun x hx => ⟨hf _ hx, hx⟩)
    (pr_split fun x hx => ⟨hg _ hx, fun h => he _ h hx⟩)

/-- A set negligible inside every large cell has small total probability. -/
theorem rare_mass [Nonempty α] (f : α → γ) (E : α → Prop)
    (hε : 0 < ε) (h : ∀ y, δ < pr (fun x => f x = f y) →
      pr (fun x => E x ∧ f x = f y) < ε*δ) : pr E ≤ pr (Rare f δ) + ε := by
  apply le_trans _ (add_le_add le_rfl (ineligible f E True hε.le))
  refine le_trans ?_ (pr_or _ _)
  apply pr_split
  intro y hy
  by_cases he : Rare f δ y
  · exact Or.inl he
  refine Or.inr ⟨?_, propext (iff_true_intro hy)⟩
  have hb : δ < pr (fun x => f x = f y) := lt_of_not_ge he
  have hh := (h y hb).trans (mul_lt_mul_of_pos_left hb hε)
  have h₁ : pr (fun x => f x = f y) = mass (fib univ f y) := by simp [mass]
  have h₂ : pr (fun x => E x ∧ f x = f y) = mass ((fib univ f y).filter fun z => E z = True) := by
    simp [mass, and_comm]
  rw [h₁, h₂, mass_eq, mass_eq, ← mul_div_assoc] at hh
  rw [div_lt_div_iff_of_pos_right (Nat.cast_pos.mpr Fintype.card_pos)] at hh
  intro hc
  apply hh.not_ge
  unfold Eligible at hc
  refine hc.trans (le_of_eq ?_)
  congr 2
  ext; simp

end

/-! ## Negligible sets for a record and stability under finite unions -/

section
variable {β : Type}

namespace Slice

variable {J : Type} {D : J → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] {w : Ultrafilter J}
    {B : (Σ i, D i) → β → Prop} {c δ ε : ℝ} {E E' : (Σ i, D i) → Prop} {s t : Finset β}

noncomputable def rate (E : (Σ i, D i) → Prop) (i : J) := pr fun x => E ⟨i, x⟩

def Match (B : (Σ i, D i) → β → Prop) (p : β → Prop) (s : Finset β)
    (x : Σ i, D i) := ∀ b ∈ s, B x b ↔ p b

def Cuts (w : Ultrafilter J) (B : (Σ i, D i) → β → Prop) (δ c : ℝ) :=
  ∀ s : Finset β, ∀ᶠ i in w,
    pr (Rare (fun x : D i => fun b : ↥s => B ⟨i, x⟩ b.val) δ) ≤ c

def Tiny (w : Ultrafilter J) (B : (Σ i, D i) → β → Prop) (δ : ℝ)
    (E : (Σ i, D i) → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∃ s : Finset β, ∀ᶠ i in w, ∀ p,
    δ < rate (Match B p s) i → rate (fun z => E z ∧ Match B p s z) i < ε

omit [∀ i, Nonempty (D i)] in
theorem match_le {p : β → Prop} (h : s ⊆ t) (i : J) :
    rate (Match B p t) i ≤ rate (Match B p s) i :=
  pr_split fun _ he _ hb => he _ (h hb)

omit [∀ i, Nonempty (D i)] in
theorem Tiny.closed (h : Tiny w B δ E) (hε : 0 < ε) :
    ∃ s : Finset β, ∀ t, s ⊆ t → ∀ᶠ i in w, ∀ p,
      δ < rate (Match B p t) i → rate (fun z => E z ∧ Match B p t z) i < ε := by
  obtain ⟨s, hs⟩ := h ε hε
  refine ⟨s, fun t ht => hs.mono fun i hi p hp => ?_⟩
  exact lt_of_le_of_lt (pr_split (fun _ h => ⟨h.1, fun _ hb => h.2 _ (ht hb)⟩))
    (hi p (hp.trans_le (match_le ht _)))

omit [∀ i, Nonempty (D i)] in
theorem Tiny.union (h : Tiny w B δ E) (h' : Tiny w B δ E') :
    Tiny w B δ (fun z => E z ∨ E' z) := by
  intro ε hε
  obtain ⟨s, hs⟩ := h.closed (half_pos hε)
  obtain ⟨t, ht⟩ := h'.closed (half_pos hε)
  refine ⟨s ∪ t, ?_⟩
  filter_upwards [hs _ (subset_union_left (s₂ := t)), ht _ (subset_union_right (s₁ := s))]
    with i h₁ h₂
  intro p hp
  have hh := add_lt_add (h₁ p hp) (h₂ p hp)
  rw [add_halves] at hh
  apply lt_of_le_of_lt _ (lt_of_le_of_lt (pr_or _ _) hh)
  exact pr_split fun _ h => h.1.imp (fun h' => ⟨h', h.2⟩) (fun h' => ⟨h', h.2⟩)

theorem Tiny.bound (h : Tiny w B δ E) (hc : Cuts w B δ c) (hd : 0 < δ) (hε : 0 < ε) :
    ∀ᶠ i in w, rate E i ≤ c+ε := by
  obtain ⟨s, hs⟩ := h (ε*δ) (mul_pos hε hd)
  filter_upwards [hs, hc s] with i h' hR
  refine le_trans (rare_mass _ _ hε ?_) (add_le_add hR le_rfl)
  intro y
  have he (x : D i) :
      ((fun b : ↥s => B ⟨i, x⟩ b.val) = fun b : ↥s => B ⟨i, y⟩ b.val) ↔
      Match B (B ⟨i, y⟩) s ⟨i, x⟩ := by
    simp [funext_iff, Match]
  simp only [he]
  exact h' _

end Slice

end

/-! ## Simultaneous avoidance with a countable error budget -/

section
variable {α ι : Type} {n : ℕ}

theorem filter_choice (R : ι → α → Prop) (h : ∀ s : Finset ι, ∃ x, ∀ i ∈ s, R i x) :
    ∃ U : Ultrafilter α, ∀ i, ∀ᶠ x in U, R i x := by
  choose x hx using h
  let w := Ultrafilter.of (atTop : Filter (Finset ι))
  refine ⟨w.map x, fun i => ?_⟩
  change ∀ᶠ s in w, R i (x s)
  exact ((eventually_ge_atTop ({i} : Finset ι)).filter_mono (Ultrafilter.of_le _)).mono
    fun s hs => hx s _ (hs (mem_singleton_self _))

theorem allowance (ι : Type) [Countable ι] :
    ∃ c : ι → ℝ, (∀ i, 0 < c i) ∧ ∀ s : Finset ι, (∑ i ∈ s, (c i + c i)) < 1 := by
  obtain ⟨e, he⟩ := Countable.exists_injective_nat ι
  let f (n : ℕ) := (1/2:ℝ)^n
  refine ⟨fun i => f (e i)/4, fun i => by unfold f; positivity, fun s => ?_⟩
  let n := s.sup e + 1
  have hs : s.image e ⊆ range n := by
    intro j hj
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hj
    exact mem_range.mpr (Nat.lt_succ_of_le (le_sup (f := e) hi))
  have hb := sum_le_sum_of_subset_of_nonneg hs (f := f) (fun _ _ _ => by unfold f; positivity)
  rw [sum_image he.injOn] at hb
  have he' : ∑ i ∈ range n, f i < 2 := by
    unfold f
    linarith [geom_sum_mul (1/2:ℝ) n, show (0:ℝ) < (1/2)^n by positivity]
  rw [sum_add_distrib]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul]
  linarith

end

/-! ## Selecting an ultrafilter simultaneously for all records -/

section
variable {β ι : Type}

namespace Slice

variable {J : Type} {D : J → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] {w : Ultrafilter J}
    {U : Ultrafilter (Σ i, D i)} {B : (Σ i, D i) → β → Prop} {c δ ε : ℝ} {E : (Σ i, D i) → Prop}

omit [∀ i, Nonempty (D i)] in
theorem Tiny.empty : Tiny w B δ (fun _ => False) := by
  intro ε hε
  exact ⟨∅, Eventually.of_forall fun i p _ => by simpa [rate, pr, freq] using hε⟩

theorem spare (I : Finset ι) (E : ι → (Σ i, D i) → Prop) (c : ι → ℝ)
    (hc : ∑ a ∈ I, c a < 1)
    (h : ∀ a ∈ I, ∀ᶠ i in w, rate (E a) i ≤ c a) :
    ∃ z, ∀ a ∈ I, ¬ E a z := by
  obtain ⟨i, hi⟩ := (every_finite I h).exists
  have he := ((pr_union I (fun x a => E a ⟨i, x⟩)).trans (sum_le_sum hi)).trans_lt hc
  by_contra! hn
  have h' : ∀ x : D i, ∃ a ∈ I, E a ⟨i, x⟩ := fun x => hn ⟨i, x⟩
  simp [h', pr, freq] at he

def Selects (w : Ultrafilter J) (U : Ultrafilter (Σ i, D i))
    (B : (Σ i, D i) → β → Prop) (δ : ℝ) :=
  0 < δ ∧ ∀ E, (∀ᶠ z in U, E z) → ¬Tiny w B δ E

theorem select [Countable ι] {β : ι → Type} (A : (q : ι) → (Σ i, D i) → β q → Prop)
    (h : ∀ q, ∀ c : ℝ, 0 < c → ∃ δ : ℝ, 0 < δ ∧ Cuts w (A q) δ c) :
    ∃ U : Ultrafilter (Σ i, D i), ∀ q, ∃ δ, Selects w U (A q) δ := by
  obtain ⟨c, hc, hs⟩ := allowance ι
  choose δ hd hδ using fun q => h q (c q) (hc q)
  let Bad := Σ q, {E // Tiny w (A q) (δ q) E}
  have he (I : Finset Bad) : ∃ z, ∀ a ∈ I, ¬a.2.val z := by
    let E := fun q z => ∃ a ∈ I, a.1 = q ∧ a.2.val z
    have ht (q : ι) : Tiny w (A q) (δ q) (E q) := by
      unfold E
      induction I using Finset.induction_on with
      | empty => simpa using (Tiny.empty (w := w) (B := A q) (δ := δ q))
      | @insert a I _ ih =>
        by_cases ha : a.1 = q
        · subst q
          simp only [exists_mem_insert, true_and]
          exact a.2.property.union ih
        simpa only [exists_mem_insert, ha, false_and, false_or] using ih
    obtain ⟨z, hz⟩ := spare (w := w) (I.image Sigma.fst) E (fun q => c q + c q)
      (hs _) (fun q _ => (ht q).bound (hδ q) (hd q) (hc q))
    exact ⟨z, fun a ha h' => hz a.1 (mem_image_of_mem _ ha) ⟨a, ha, rfl, h'⟩⟩
  obtain ⟨U, hU⟩ := filter_choice (fun a : Bad => fun z => ¬a.2.val z) he
  refine ⟨U, fun q => ⟨δ q, hd q, fun E hE ht => ?_⟩⟩
  exact (Ultrafilter.eventually_not.mp (hU ⟨q, E, ht⟩)) hE
end Slice

end

/-! ## Positive mass and finite refinements of the selected record -/

section
variable {β : Type} {n : ℕ}

namespace Slice

variable {J : Type} {D : J → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] {w : Ultrafilter J}
    {U : Ultrafilter (Σ i, D i)} {B : (Σ i, D i) → β → Prop} {δ ε : ℝ} {E E' : (Σ i, D i) → Prop}
    {s t : Finset β}

def Positive (w : Ultrafilter J) (E : (Σ i, D i) → Prop) :=
  ∃ ε : ℝ, 0 < ε ∧ ∀ᶠ i in w, ε ≤ rate E i

def decision (U : Ultrafilter (Σ i, D i)) (B : (Σ i, D i) → β → Prop) (b : β) :=
  ∀ᶠ z in U, B z b

omit [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] in
theorem answer (U : Ultrafilter (Σ i, D i)) (B : (Σ i, D i) → β → Prop) (s : Finset β) :
    ∀ᶠ z in U, Match B (decision U B) s z := by
  apply every_finite s (R := fun b z => B z b ↔ decision U B b)
  intro b _
  by_cases h : decision U B b
  · exact (show ∀ᶠ z in U, B z b from h).mono (fun _ he => iff_of_true he h)
  exact (Ultrafilter.eventually_not.mpr h).mono (fun _ he => iff_of_false he h)

omit [∀ i, Nonempty (D i)] in
theorem Selects.heavy (h : Selects w U B δ) (he : ∀ᶠ z in U, E z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : Finset β, ∀ᶠ i in w,
      ∃ p, δ < rate (Match B p s) i ∧ ε ≤ rate (fun z => E z ∧ Match B p s z) i := by
  have hh := h.2 E he
  unfold Tiny at hh
  push Not at hh
  exact hh

omit [∀ i, Nonempty (D i)] in
theorem Selects.positive (h : Selects w U B δ) (he : ∀ᶠ z in U, E z) : Positive w E := by
  obtain ⟨ε, hε, hh⟩ := h.heavy he
  refine ⟨ε, hε, (hh ∅).mono fun i hi => ?_⟩
  obtain ⟨p, _, hh⟩ := hi
  exact hh.trans (pr_split fun _ h => h.1)

omit [∀ i, Nonempty (D i)] in
theorem Positive.mono (h : Positive w E) (he : ∀ z, E z → E' z) : Positive w E' := by
  obtain ⟨ε, hε, hh⟩ := h
  exact ⟨ε, hε, hh.mono fun _ hi => hi.trans (pr_split fun _ => he _)⟩

omit [∀ i, Nonempty (D i)] in
theorem minimal_section (w : Ultrafilter J) (B : (Σ i, D i) → β → Prop) (p : β → Prop)
    (hε : 0 < ε) :
    ∃ s : Finset β, ∀ t, s ⊆ t → ∀ᶠ i in w, rate (Match B p s) i < rate (Match B p t) i + ε := by
  by_contra hn
  have step (s : Finset β) : ∃ t, s ⊆ t ∧
      ∀ᶠ i in w, rate (Match B p t) i + ε ≤ rate (Match B p s) i := by
    by_contra! ht
    exact hn ⟨s, ht⟩
  have drop (n : ℕ) : ∃ s : Finset β, ∀ᶠ i in w, rate (Match B p s) i + n*ε ≤ 1 := by
    induction n with
    | zero => exact ⟨∅, Eventually.of_forall fun i => by simpa [rate] using
        (freq_le univ fun x : D i => Match B p ∅ ⟨i, x⟩)⟩
    | succ n ih =>
      obtain ⟨s, hs⟩ := ih
      obtain ⟨t, _, ht⟩ := step s
      refine ⟨t, ?_⟩
      filter_upwards [hs, ht] with i h₁ h₂
      push_cast; linarith
  obtain ⟨n, hn⟩ := exists_nat_gt (1/ε)
  obtain ⟨s, hs⟩ := drop n
  obtain ⟨i, hi⟩ := hs.exists
  have h₀ : 0 ≤ rate (Match B p s) i := freq_nonneg _ _
  linarith [(div_lt_iff₀ hε).mp hn]
end Slice

end

/-! ## Uniform positive mass within the record of each selected test -/

section
variable {β : Type}

namespace Slice

variable {J : Type} {D : J → Type} [∀ i, Fintype (D i)] [∀ i, Nonempty (D i)] {w : Ultrafilter J}
    {U : Ultrafilter (Σ i, D i)} {B : (Σ i, D i) → β → Prop} {δ ε : ℝ} {E : (Σ i, D i) → Prop}
    {s t : Finset β}

omit [∀ (i : J), Nonempty (D i)] in
/-- If only one large refinement remains possible, every selected event
has mass bounded away from zero on the entire prescribed record. -/
theorem Selects.support (h : Selects w U B δ) (he : ∀ᶠ z in U, E z) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ s : Finset β, ∀ᶠ i in w,
      ε ≤ rate (fun z => E z ∧ Match B (decision U B) s z) i := by
  let p := decision U B
  obtain ⟨s, hs⟩ := minimal_section w B p h.1
  obtain ⟨ε, hε, hh⟩ := h.heavy (he.and (answer U B s))
  refine ⟨ε, hε, fun t => ?_⟩
  let R := s ∪ t
  have h₁ : s ⊆ R := subset_union_left
  have h₂ : t ⊆ R := subset_union_right
  filter_upwards [hs R h₁, hh R] with i hi h'
  obtain ⟨q, hq, hq'⟩ := h'
  obtain ⟨x, ⟨_, hx⟩, hx'⟩ := pr_positive (hε.trans_le hq')
  have sub {z} (hz : Match B q R z) : Match B p s z :=
    fun j hj => (hz _ (h₁ hj)).trans (((hx' j (h₁ hj)).symm).trans (hx _ hj))
  have heq (b) (hb : b ∈ R) : q b ↔ p b := by
    by_contra hn
    have hsum : rate (Match B p R) i + rate (Match B q R) i ≤ rate (Match B p s) i :=
      pr_disjoint (fun _ h _ hj => h _ (h₁ hj)) (fun _ h => sub h)
        (fun _ h h' => hn ((h' _ hb).symm.trans (h _ hb)))
    linarith
  exact hq'.trans (pr_split fun z hz =>
    ⟨hz.1.1, fun j hj => (hz.2 j (h₂ hj)).trans (heq j (h₂ hj))⟩)

omit [∀ (i : J), Nonempty (D i)] in
theorem Selects.margin (h : Selects w U B δ) :
    ∃ (ε : ℝ) (s : Finset β), 0 < ε ∧ ∀ b, ∀ᶠ i in w,
      4*ε ≤ rate (fun z => Match B (decision U B) s z ∧ (B z b ↔ decision U B b)) i ∧
      rate (fun z => Match B (decision U B) s z ∧ ¬(B z b ↔ decision U B b)) i < ε := by
  let p := decision U B
  obtain ⟨a, ha, hh⟩ := h.support (E := fun _ => True) (Eventually.of_forall fun _ => trivial)
  obtain ⟨s, hs⟩ := minimal_section w B p (show 0 < a/4 by positivity)
  refine ⟨a/4, s, by positivity, fun b => ?_⟩
  let t := insert b s
  filter_upwards [hs t (subset_insert _ _), hh t] with i hi hi'
  have he : rate (Match B p t) i =
      rate (fun z => Match B p s z ∧ (B z b ↔ p b)) i := by
    simp [rate, Match, t, and_comm]
  have eq : rate (fun z => Match B p s z ∧ (B z b ↔ p b)) i +
      rate (fun z => Match B p s z ∧ ¬(B z b ↔ p b)) i = rate (Match B p s) i :=
    pr_parts _ _
  simp only [true_and] at hi'
  change a ≤ rate (Match B p t) i at hi'
  rw [he] at hi hi'
  constructor
  · exact le_trans (by linarith : 4*(a/4) ≤ a) hi'
  change rate (fun z => Match B p s z ∧ ¬(B z b ↔ p b)) i < a/4
  linarith
end Slice

end

end
end VC
