module

public import VCdensity.Model.Ultraproduct
public import VCdensity.Samples.Boxes

/-! # Simultaneous selection of the parameter rows -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Exchanging an arbitrary subtuple of independent draws -/

section
variable {α ι κ : Type}

namespace Draws
variable {e : ι → κ}

noncomputable def fill (e : ι → κ) (x : κ → α) (y : ι → α) (j : κ) :=
  if h : ∃ i, e i = j then y h.choose else x j

theorem on (he : Function.Injective e) (x : κ → α) (y : ι → α) (i : ι) :
    fill e x y (e i) = y i := by
  unfold fill
  rw [dite_eq_left (show ∃ j, e j = e i from ⟨_, rfl⟩)]
  exact congrArg y (he (Exists.choose_spec (show ∃ j, e j = e i from ⟨_, rfl⟩)))

theorem inv (he : Function.Injective e) :
    Function.Involutive (fun a : (κ → α) × (ι → α) => (fill e a.1 a.2, a.1 ∘ e)) := by
  rintro ⟨x, y⟩
  refine Prod.ext ?_ (funext fun i => on he x y i)
  change fill e (fill e x y) (x ∘ e) = x
  funext j
  by_cases hj : ∃ i, e i = j
  · obtain ⟨i, rfl⟩ := hj
    exact on he _ _ i
  simp [fill, hj]

variable [Fintype α] [Nonempty α] [Fintype ι] [Fintype κ]

theorem extract (he : Function.Injective e) (f : (κ → α) → (ι → α) → ℝ) :
    (𝔼 x, f x (x ∘ e)) = 𝔼 x, 𝔼 y, f (fill e x y) y := by
  have hh (x : κ → α) : f x (x ∘ e) = 𝔼 _ : ι → α, f x (x ∘ e) := (Fintype.expect_const _).symm
  conv_lhs => arg 2; ext x; rw [hh x]
  rw [← mean_prod, ← mean_prod]
  symm
  apply Fintype.expect_bijective _ (inv (α := α) he).bijective
  rintro ⟨x, y⟩
  exact congrArg (f (fill e x y)) (funext fun i => (on he x y i).symm)

theorem restrict (he : Function.Injective e) (R : (ι → α) → Prop) :
    pr (fun x : κ → α => R (x ∘ e)) = pr R := by
  simpa only [pr, freq, Fintype.expect_const] using extract he (fun _ y => bit (R y))

theorem outside (he : Function.Injective e) {j : κ} (hj : ¬∃ i, e i = j)
    (R : (ι → α) → α → Prop) :
    pr (fun x : κ → α => R (x ∘ e) (x j)) = 𝔼 y, pr (R y) := by
  rw [pr, freq, extract he (fun x y => bit (R y (x j))), expect_comm]
  exact expect_congr rfl fun y _ => by
    simp only [fill, hj, dite_false]
    exact mean_eval j (fun a => bit (R y a))
end Draws

end

/-! ## Comparing simultaneous hits to exact traces on a larger sample -/

section
variable {α β ι κ : Type}

namespace Draws
variable [Fintype α] [Nonempty α] [Nonempty β] [Fintype ι] [Fintype κ] {e : ι → κ}
    {R : α → β → Prop} {η : ℝ}

def AllHit (R : α → β → Prop) (x : ι → α) := ∃ b, ∀ i, R (x i) b

def Precise (R : α → β → Prop) (e : ι → κ) (x : κ → α) :=
  ∃ b, ∀ j, R (x j) b ↔ ∃ i, e i = j

theorem compare (he : Function.Injective e) (hη : 0 ≤ η)
    (h : ∀ b, pr (fun x => R x b) ≤ η) :
    pr (AllHit (ι := ι) R) ≤ pr (Precise R e) + Fintype.card κ * η := by
  let b (y : ι → α) := Classical.epsilon fun b => ∀ i, R (y i) b
  let E := fun (x : κ → α) j => (¬∃ i, e i = j) ∧ R (x j) (b (x ∘ e))
  have hh (j) : pr (fun x => E x j) ≤ η := by
    by_cases hj : ∃ i, e i = j
    · simpa [E, hj, pr, freq] using hη
    apply le_trans (pr_split fun _ h => h.2)
    rw [outside he hj (fun y a => R a (b y))]
    exact expect_le univ_nonempty fun _ _ => h _
  rw [← restrict he]
  refine le_trans ?_ ((pr_or (Precise R e) (fun x => ∃ j, E x j)).trans
    (add_le_add le_rfl (pr_bound_union E hh)))
  apply pr_split
  intro x hx
  by_cases hy : ∃ j, E x j
  · exact Or.inr hy
  have hb : ∀ i, R ((x ∘ e) i) (b (x ∘ e)) := Classical.epsilon_spec hx
  refine .inl ⟨b (x ∘ e), fun j => ⟨fun hj => ?_, ?_⟩⟩
  · by_contra hn
    exact hy ⟨j, hn, hj⟩
  rintro ⟨i, rfl⟩
  exact hb i
end Draws

end

/-! ## Counting the exact traces using one selected column per row -/

section
variable {α β γ ι κ : Type} {d : ℕ}

namespace Draws
variable [Fintype α] [Nonempty α] [Nonempty β] [Fintype ι] [Fintype κ] {e : ι → κ}
    {R : α → β → Prop} {η : ℝ}

omit [Fintype α] [Nonempty α] [Nonempty β] [Fintype ι] in
theorem precise_count [Nonempty κ] (h : Charts R d) (x : κ → α) (e : γ → ι → κ)
    [Fintype γ] (he : ∀ f g, (∀ j, (∃ i, e f i = j) ↔ ∃ i, e g i = j) → f = g) :
    (univ.filter fun f => Precise R (e f) x).card ≤ (2*Fintype.card κ)^d := by
  let a := (Fintype.equivFin κ).symm
  obtain ⟨s, hs, h'⟩ := h Fintype.card_pos (x ∘ a)
  refine le_trans (card_le_card_of_injOn (fun f j => ∃ i, e f i = a j) ?_ ?_) hs
  · intro f hf
    obtain ⟨b, hb⟩ := (mem_filter.mp hf).2
    have eq : (fun j => ∃ i, e f i = a j) = fun j => R ((x ∘ a) j) b :=
      funext fun j => propext (hb (a j)).symm
    change (fun j => ∃ i, e f i = a j) ∈ s
    rw [eq]
    exact h' b
  intro f _ g _ eq
  apply he
  intro j
  obtain ⟨j, rfl⟩ := a.surjective j
  exact Iff.of_eq (congrFun eq j)

theorem many_tests [Nonempty κ] [Fintype γ] [Nonempty γ]
    (h : Charts R d) (hη : 0 ≤ η) (hr : ∀ b, pr (fun x => R x b) ≤ η)
    (e : γ → ι → κ) (hin : ∀ f, Function.Injective (e f))
    (he : ∀ f g, (∀ j, (∃ i, e f i = j) ↔ ∃ i, e g i = j) → f = g) :
    pr (AllHit (ι := ι) R) ≤
      (2*(Fintype.card κ:ℝ))^d / Fintype.card γ + Fintype.card κ * η := by
  apply le_trans (b := 𝔼 f, (pr (Precise R (e f)) + Fintype.card κ * η))
  · exact le_expect univ_nonempty (fun f _ => compare (hin f) hη hr)
  rw [expect_add_distrib, Fintype.expect_const]
  refine add_le_add ?_ le_rfl
  unfold pr freq
  rw [expect_comm]
  apply expect_le univ_nonempty
  intro x _
  rw [← freq, freq_eq, card_univ]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast precise_count h x e he

theorem several (h : Charts R d) (hη : 0 ≤ η) (hr : ∀ b, pr (fun x => R x b) ≤ η)
    {l : ℕ} (hl : 0 < l) :
    pr (AllHit (ι := Fin (d+1)) R) ≤ (2*((d:ℝ)+1))^d / l + ((d:ℝ)+1)*l*η := by
  let : NeZero l := ⟨hl.ne'⟩
  let e := fun (f : Fin (d+1) → Fin l) (i : Fin (d+1)) => (i, f i)
  have he (f g) (h : ∀ j, (∃ i, e f i = j) ↔ ∃ i, e g i = j) : f = g := by
    funext i
    obtain ⟨j, hj⟩ := (h (e f i)).mp ⟨_, rfl⟩
    have eq : j = i := congrArg Prod.fst hj
    subst j
    exact congrArg Prod.snd hj.symm
  have hh := many_tests h hη hr e (fun _ _ _ he => congrArg Prod.fst he) he
  refine le_trans (le_of_eq ?_) (hh.trans_eq ?_)
  · exact congrArg (fun i => @pr (Fin (d+1) → α) i (AllHit R)) (Subsingleton.elim _ _)
  simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_fin, Nat.cast_mul,
    Nat.cast_add, Nat.cast_pow, Nat.cast_one]
  rw [← mul_assoc, mul_pow, pow_succ]
  have : (0:ℝ) < l := by positivity
  field_simp

end Draws

end

/-! ## Sparse tests cannot cover many independent choices -/

section
variable {ι : Type} {n d : ℕ}

variable {X Y : ℕ → Type} [∀ n, Fintype (X n)] [∀ n, Nonempty (X n)] [∀ n, Nonempty (Y n)]
    {B C : ∀ n, X n → Prop}

def Unlikely (B : ∀ n, X n → Prop) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, pr (B n) < ε

omit [∀ n, Nonempty (X n)] in
theorem Unlikely.mono (h : Unlikely B) (he : ∀ n x, C n x → B n x) : Unlikely C :=
  fun _ hε => (h _ hε).mono fun n hn => (pr_split (he n)).trans_lt hn

omit [∀ n, Nonempty (X n)] in
theorem Unlikely.union (h : Unlikely B) (h' : Unlikely C) :
    Unlikely (fun n x => B n x ∨ C n x) := by
  intro ε hε
  filter_upwards [h _ (half_pos hε), h' _ (half_pos hε)] with n hn hn'
  exact (pr_or _ _).trans_lt ((add_lt_add hn hn').trans_eq (add_halves _))

omit [∀ n, Nonempty (X n)] in
theorem Unlikely.some [Fintype ι] {R : ι → ∀ n, X n → Prop} (h : ∀ i, Unlikely (R i)) :
    Unlikely (fun n x => ∃ i, R i n x) := by
  intro ε hε
  let a := (Fintype.card ι : ℝ)
  have hp : 0 < a+1 := by unfold a; positivity
  have he := eventually_all.mpr fun i => h i _ (div_pos hε hp)
  filter_upwards [he] with n hn
  refine (pr_bound_union _ (fun i => (hn i).le)).trans_lt ?_
  rw [← mul_div_assoc, div_lt_iff₀ hp]
  unfold a; linarith

theorem Unlikely.avoid (h : Unlikely B) : ∀ᶠ n in atTop, ∃ x, ¬B n x := by
  filter_upwards [h 1 one_pos] with n hn
  apply pr_positive
  rw [pr_not]
  linarith

theorem Unlikely.overlap {R : ∀ n, X n → Y n → Prop}
    (hc : ∀ n, Charts (R n) d)
    (h : ∀ η : ℝ, 0 < η → ∀ᶠ n in atTop, ∀ y, pr (fun x => R n x y) < η) :
    Unlikely (fun n => Draws.AllHit (ι := Fin (d+1)) (R n)) := by
  intro ε hε
  obtain ⟨l, hl⟩ := exists_nat_gt ((2*((d:ℝ)+1))^d / (ε/2))
  have hp : (0:ℝ) < l := lt_trans (by positivity) hl
  have hb : (2*((d:ℝ)+1))^d / l < ε/2 := by
    rw [div_lt_iff₀ hp, mul_comm (ε/2)]; exact (div_lt_iff₀ (half_pos hε)).mp hl
  let a := ((d:ℝ)+1)*l
  have ha : 0 < a := by unfold a; positivity
  have hη := div_pos (half_pos hε) ha
  filter_upwards [h _ hη] with n hn
  apply (Draws.several (hc n) hη.le (fun y => (hn y).le) (Nat.cast_pos.mp hp)).trans_lt
  have he := mul_div_cancel₀ (ε/2) ha.ne'
  unfold a at he ⊢
  linarith

end

/-! ## Independent choices inside a fixed random grid -/

section
variable {α ι κ : Type} {m n d k : ℕ}

variable {s b : ℕ}

theorem pr_extract [Fintype ι] [Fintype κ] [Fintype α] [Nonempty α]
    {e : ι → κ} (he : Function.Injective e) (R : (ι → α) → Prop)
    {i : Fintype (ι → α)} {j : Fintype (κ → α)} :
    @pr _ j (fun x : κ → α => R (x ∘ e)) = @pr _ i R := by
  refine Eq.trans ?_ ((Draws.restrict he R).trans ?_)
  · exact congrArg (fun j => @pr _ j (fun x : κ → α => R (x ∘ e))) (Subsingleton.elim _ _)
  exact congrArg (fun i => @pr _ i R) (Subsingleton.elim _ _)

abbrev Matrix (s b n : ℕ) := Fin s × Fin b → Fin (n+1)

def submatrix (x : Matrix s b n) (f : Fin s → Fin d ↪ Fin b)
    (j : Fin d) : Choice s (n+1) := fun i => x (i, f i j)

theorem pr_submatrix (f : Fin s → Fin d ↪ Fin b)
    (R : (Fin d → Choice s (n+1)) → Prop) :
    pr (fun x : Matrix s b n => R (submatrix x f)) = pr R := by
  let e := fun p : Fin d × Fin s => (p.2, f p.2 p.1)
  have he : Function.Injective e := by
    rintro ⟨i, j⟩ ⟨k, l⟩ h
    obtain ⟨rfl, h⟩ := Prod.mk.inj h
    exact Prod.ext ((f j).injective h) rfl
  let a : (Fin d × Fin s → Fin (n+1)) ≃ (Fin d → Choice s (n+1)) :=
    ⟨Function.curry, Function.uncurry, fun _ => rfl, fun _ => rfl⟩
  refine Eq.trans (pr_extract (i := inferInstance) (j := inferInstance) he (R ∘ a)) ?_
  exact Fintype.expect_equiv a _ _ fun _ => rfl

theorem Unlikely.grid {R : ∀ n, (Fin d → Choice s (n+1)) → Prop}
    (h : Unlikely R) (b : ℕ) :
    Unlikely (fun n (x : Matrix s b n) => ∃ f, R n (submatrix x f)) := by
  apply Unlikely.some (R := fun (f : Fin s → Fin d ↪ Fin b) n x => R n (submatrix x f))
  intro f ε hε
  exact (h _ hε).mono fun n hn => (pr_submatrix f _).trans_lt hn

theorem Unlikely.repeats (s b : ℕ) :
    Unlikely (fun n (x : Matrix s b n) => ¬ Function.Injective x) := by
  let t := Fintype.card (Fin s × Fin b)
  let e := (Fintype.equivFin (Fin s × Fin b)).symm
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt ((t:ℝ)^2 / ε)
  filter_upwards [eventually_ge_atTop m] with n hn
  refine lt_of_le_of_lt ?_ (lt_of_le_of_lt (collision (α := Fin (n+1)) t) ?_)
  · rw [← pr_extract (e := e) (j := inferInstance) e.injective]
    apply pr_split
    intro x hx h'
    exact hx ((Function.Injective.of_comp_right h' e.surjective))
  rw [Fintype.card_fin, div_lt_iff₀ (by positivity), mul_comm ε]
  exact (div_lt_iff₀ hε).mp (hm.trans_le (Nat.cast_le.mpr (by omega)))

end

/-! ## Simultaneous product Ramsey with forbidden disjoint subgrids -/

section
variable {ι κ : Type} {m n d : ℕ}

namespace ArrayChoice
variable {s b : ℕ}

theorem several (s : ℕ) (a : ι → ℕ) (I : Finset ι) (l : ℕ) :
    ∃ b : ℕ, ∀ c : ∀ i, (Fin s → Fin (a i) → Fin b) → Prop,
      ∃ g : Fin s → Fin l → Fin b, (∀ j, StrictMono (g j)) ∧
        ∀ i ∈ I, ∀ p q : Fin s → Fin (a i) → Fin l, (∀ j, StrictMono (p j)) →
          (∀ j, StrictMono (q j)) →
          (c i (fun j => g j ∘ p j) ↔ c i (fun j => g j ∘ q j)) := by
  induction I using Finset.induction_on with
  | empty => exact ⟨l, fun _ => ⟨fun _ => id, fun _ => strictMono_id, by simp⟩⟩
  | @insert i I _ ih =>
    obtain ⟨b, hb⟩ := ih
    obtain ⟨m, hm⟩ := Block.ramsey_rect Prop s (a i) b
    refine ⟨m, fun c => ?_⟩
    obtain ⟨f, u, hf, hu⟩ := hm (c i)
    obtain ⟨g, hg, hg'⟩ := hb (fun i p => c i (fun j => f j ∘ p j))
    refine ⟨fun j => f j ∘ g j, fun j => (hf j).comp (hg j), fun j hj p q hp hq => ?_⟩
    rcases mem_insert.mp hj with rfl|hj
    · exact Iff.of_eq ((hu _ (fun j => (hg j).comp (hp j))).trans
        (hu _ (fun j => (hg j).comp (hq j))).symm)
    exact hg' j hj p q hp hq

def Fresh (d : κ → ℕ) (R : ∀ i n, (Fin (d i) → Choice s (n+1)) → Prop)
    (J : Finset κ) (x : Matrix s b n) :=
  Function.Injective x ∧ ∀ i ∈ J, ∀ f, ¬ R i n (submatrix x f)

theorem fresh (d : κ → ℕ) (R : ∀ i n, (Fin (d i) → Choice s (n+1)) → Prop)
    (h : ∀ i, Unlikely (R i)) (J : Finset κ) (b : ℕ) :
    ∀ᶠ n in atTop, ∃ x : Matrix s b n, Fresh d R J x := by
  have hu := Unlikely.some (fun i : ↥J => (h i.val).grid b)
  filter_upwards [((Unlikely.repeats s b).union hu).avoid] with n hn
  obtain ⟨x, hx⟩ := hn
  exact ⟨x, Classical.byContradiction fun he => hx (.inl he), fun i hi f he => hx (.inr ⟨⟨i, hi⟩, f, he⟩)⟩
end ArrayChoice

end

/-! ## Finite requirements for the array of choices -/

section
variable {ι κ : Type} {m n d k r : ℕ}

namespace ArrayChoice
variable {s b l : ℕ} {a : ι → ℕ} {d : κ → ℕ} {c : ∀ i n, (Fin s → Fin (a i) → Fin (n+1)) → Prop}
    {R : ∀ i n, (Fin (d i) → Choice s (n+1)) → Prop}

abbrev Rows (s n : ℕ) := Fin s → ℕ → Fin (n+1)

def diag (x : Rows s n) (i : ℕ) : Choice s (n+1) := fun j => x j i

def Pass (a : ι → ℕ) (c : ∀ i n, (Fin s → Fin (a i) → Fin (n+1)) → Prop)
    (d : κ → ℕ) (R : ∀ i n, (Fin (d i) → Choice s (n+1)) → Prop)
    (S : ℕ × Finset ι × Finset κ) (n : ℕ) (x : Rows s n) :=
  (∀ j, ∀ i < S.1, ∀ l < S.1, i ≠ l → x j i ≠ x j l) ∧
  (∀ i ∈ S.2.1, ∀ p q : Fin s → Fin (a i) → ℕ, (∀ j, StrictMono (p j)) →
    (∀ j, StrictMono (q j)) → (∀ j k, p j k < S.1) → (∀ j k, q j k < S.1) →
    (c i n (fun j => x j ∘ p j) ↔ c i n (fun j => x j ∘ q j))) ∧
  (∀ i ∈ S.2.2, ∀ f : Fin (d i) → ℕ, Function.Injective f →
    (∀ k, f k < S.1) → ¬R i n (diag x ∘ f))

theorem Pass.mono {x : Rows s n} {S T : ℕ × Finset ι × Finset κ}
    (h : Pass a c d R T n x) (hs : S ≤ T) : Pass a c d R S n x := by
  refine ⟨fun j i hi l hl => h.1 j i (hi.trans_le hs.1) l (hl.trans_le hs.1),
    fun i hi p q hp hq h₁ h₂ => h.2.1 i (hs.2.1 hi) p q hp hq
      (fun _ _ => (h₁ _ _).trans_le hs.1) (fun _ _ => (h₂ _ _).trans_le hs.1),
    fun i hi f hf h₁ => h.2.2 i (hs.2.2 hi) f hf (fun _ => (h₁ _).trans_le hs.1)⟩

theorem pass (a : ι → ℕ) (c : ∀ i n, (Fin s → Fin (a i) → Fin (n+1)) → Prop)
    (h : ∀ i, Unlikely (R i)) (S : ℕ × Finset ι × Finset κ) :
    ∀ᶠ n in atTop, ∃ x, Pass a c d R S n x := by
  obtain ⟨b, hb⟩ := several s a S.2.1 (S.1+1)
  filter_upwards [fresh d R h S.2.2 b] with n hn
  obtain ⟨y, hy, hR⟩ := hn
  obtain ⟨g, hg, hc⟩ := hb (fun i z => c i n (fun j t => y (j, z j t)))
  let r (i : ℕ) : Fin (S.1+1) := ⟨min i S.1, by omega⟩
  have he (i : ℕ) (hi : i < S.1) : (r i).val = i := min_eq_left hi.le
  have hm {m : ℕ} (f : Fin m → ℕ) (hf : StrictMono f) (h : ∀ i, f i < S.1) : StrictMono (r ∘ f) := by
    intro i j hij
    change (r (f i)).val < (r (f j)).val
    rw [he _ (h _), he _ (h _)]
    exact hf hij
  refine ⟨fun j i => y (j, g j (r i)), ?_, ?_, ?_⟩
  · intro j i hi l hl hn eq
    have h' := congrArg Fin.val ((hg j).injective (Prod.mk.inj (hy eq)).2)
    rw [he _ hi, he _ hl] at h'
    exact hn h'
  · exact fun i hi p q hp hq h₁ h₂ =>
      hc i hi _ _ (fun j => hm _ (hp j) (h₁ j)) (fun j => hm _ (hq j) (h₂ j))
  intro i hi f hf h'
  have ht : Function.Injective (r ∘ f) := by
    intro i j hij
    apply hf
    have h'' := congrArg Fin.val hij
    rwa [Function.comp_apply, Function.comp_apply, he _ (h' _), he _ (h' _)] at h''
  exact hR i hi (fun j => ⟨_, (hg j).injective.comp ht⟩)

theorem pass_all [Countable ι] [Countable κ] {F : Ultrafilter ℕ} (hf : F.toFilter ≤ atTop)
    (a : ι → ℕ) (c : ∀ i n, (Fin s → Fin (a i) → Fin (n+1)) → Prop)
    (h : ∀ i, Unlikely (R i)) : ∃ x : ∀ n, Rows s n,
      ∀ S, ∀ᶠ n in F.toFilter, Pass a c d R S n (x n) := by
  have hs (I : Finset (ℕ × Finset ι × Finset κ)) :
      ∀ᶠ n in F.toFilter, ∃ x, True ∧ ∀ S ∈ I, Pass a c d R S n x := by
    filter_upwards [(pass a c h (I.sup id)).filter_mono hf] with n hn
    obtain ⟨x, hx⟩ := hn
    exact ⟨x, trivial, fun _ hi => hx.mono (le_sup (f := id) hi)⟩
  obtain ⟨x, _, hx⟩ := diagonal hf (fun _ _ => True) (Pass a c d R) hs
  exact ⟨x, hx⟩

end ArrayChoice

end

/-! ## Moving independently along each row while fixing a countable set -/

section
variable {α β κ : Type} {n d k : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {P : Port F N Ω}

namespace ArrayChoice
variable {s : ℕ} {A : Pack Ω} {d : κ → ℕ} {R : ∀ i n, (Fin (d i) → Choice s (n+1)) → Prop}

abbrev Stream (s : ℕ) := ∀ n, Rows s n
abbrev Script (L : Language.{0, 0}) (α β : Type) := Σ t : ℕ, L.Formula (β ⊕ Fin t × α)

def paint (D : ∀ n, Choice s (n+1) → α → N n) (b : ∀ n, β → N n)
    (a : Script L α β) (n : ℕ) (v : Fin s → Fin a.1 → Fin (n+1)) :=
  Test a.2 (b n) (fun x => D n (fun j => v j x.1) x.2)

noncomputable def read (P : Port F N Ω) (D : ∀ n, Choice s (n+1) → α → N n)
    (x : Stream s) (i : ℕ) := P.read fun n => D n (diag (x n) i)

def along (x : Stream s) (e : Fin s → ℕ → ℕ) : Stream s := fun n j => x n j ∘ e j

def Mobile (P : Port F N Ω) (D : ∀ n, Choice s (n+1) → α → N n)
    (A : Pack Ω) (x : Stream s) :=
  ∀ e : Fin s → ℕ → ℕ, (∀ j, StrictMono (e j)) →
    ∃ f : Ω ≃[L] Ω, Fix f A ∧ ∀ i, f ∘ read P D x i = read P D (along x e) i

def Separated (x : Stream s) (F : Ultrafilter ℕ) :=
  ∀ j i l, i ≠ l → ∀ᶠ n in F.toFilter, x n j i ≠ x n j l

def Skips (x : Stream s) (F : Ultrafilter ℕ)
    (d : κ → ℕ) (R : ∀ i n, (Fin (d i) → Choice s (n+1)) → Prop) :=
  ∀ i, ∀ e : Fin (d i) → ℕ, Function.Injective e →
    ∀ᶠ n in F.toFilter, ¬ R i n (diag (x n) ∘ e)

theorem mobile_of_pass [Countable α] {D : ∀ n, Choice s (n+1) → α → N n} (ha : P.M.In A)
    {x : Stream s} (h : ∀ S, ∀ᶠ n in F.toFilter,
      Pass Sigma.fst (paint D (P.put (Subtype.val : ↥A → Ω))) d R S n (x n)) :
    Mobile P D A x := by
  intro e he
  let I := read P D x
  let J := read P D (along x e)
  let b := P.put (Subtype.val : ↥A → Ω)
  have hb : P.read b = Subtype.val := P.read_put fun i => ha i.property
  have hs (t : ℕ) : SameAt L (A : Set Ω)
      (fun z : Fin t × α => I z.1.val z.2) (fun z : Fin t × α => J z.1.val z.2) := by
    intro φ
    let a : Script L α ↥A := ⟨t, φ⟩
    let l := t + (univ.sup (fun j : Fin s => univ.sup (e j ∘ (@Fin.val t)))) + 1
    have h₁ (j : Fin s) (k : Fin t) : k.val < l := by unfold l; omega
    have h₂ (j : Fin s) (k : Fin t) : e j k.val < l :=
      lt_of_le_of_lt ((le_sup (f := e j ∘ (@Fin.val t)) (mem_univ k)).trans
        (le_sup (f := fun j => univ.sup (e j ∘ (@Fin.val t))) (mem_univ j))) (by unfold l; omega)
    let v := fun n (z : Fin t × α) => D n (diag (x n) z.1.val) z.2
    let v' := fun n (z : Fin t × α) => D n (diag (along x e n) z.1.val) z.2
    change Test a.2 (Subtype.val : ↥A → Ω) (P.read v) ↔ Test a.2 (Subtype.val : ↥A → Ω) (P.read v')
    rw [← hb, P.test, P.test]
    exact eventually_congr ((h (l, {a}, ∅)).mono fun _ hn =>
      hn.2.1 a (mem_singleton_self _) (fun _ => Fin.val) (fun j => e j ∘ Fin.val)
        (fun _ _ _ hh => hh) (fun j _ _ hh => he j hh) h₁ h₂)
  have hall : SameAt L (A : Set Ω) (Function.uncurry I) (Function.uncurry J) := by
    apply Same.of_fin
    intro t p
    let a : ↥A ⊕ ℕ × α → ℕ := Sum.elim (fun _ => 0) Prod.fst
    let l := univ.sup (a ∘ p) + 1
    apply Same.of_rel (hs l)
    intro i
    have hi : a (p i) < l := Nat.lt_succ_of_le (le_sup (f := a ∘ p) (mem_univ i))
    simp only [Function.comp_apply]
    rcases h' : p i with b|⟨j, k⟩
    · exact ⟨.inl b, rfl, rfl⟩
    rw [h'] at hi
    exact ⟨.inr (⟨j, hi⟩, k), rfl, rfl⟩
  obtain ⟨f, hf, hf'⟩ := P.M.move_small hall
  exact ⟨f, hf, fun i => funext fun j => congrFun hf' (i, j)⟩
end ArrayChoice

end

/-! ## Simultaneous avoidance along the diagonal -/

section
variable {α κ : Type} {n d : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {F : Ultrafilter ℕ} {N : ℕ → T.ModelType.{0, 0, 0}}

variable {Ω : Type} [L.Structure Ω]

variable {P : Port F N Ω}

namespace ArrayChoice
variable {s : ℕ} {A : Pack Ω} {d : κ → ℕ} {R : ∀ i n, (Fin (d i) → Choice s (n+1)) → Prop}

theorem mobile [Countable α] [Countable κ] [Countable L.Symbols]
    (ha : P.M.In A) (D : ∀ n, Choice s (n+1) → α → N n)
    (h : ∀ i, Unlikely (R i)) :
    ∃ x : Stream s, Separated x F ∧ Mobile P D A x ∧ Skips x F d R := by
  obtain ⟨x, hx⟩ := pass_all P.hf Sigma.fst (paint D (P.put (Subtype.val : ↥A → Ω))) h
  refine ⟨x, ?_, mobile_of_pass ha hx, ?_⟩
  · intro j i l he
    exact (hx (i+l+1, ∅, ∅)).mono (fun _ hn => hn.1 j i (by dsimp; omega) l (by dsimp; omega) he)
  intro i e he
  exact (hx (univ.sup e + 1, ∅, {i})).mono fun _ hn =>
    hn.2.2 i (mem_singleton_self i) e he fun j => Nat.lt_succ_of_le (le_sup (f := e) (mem_univ j))

theorem many {W : Ultrafilter ℕ} (hw : W.toFilter ≤ atTop) {R : ℕ → Prop}
    (h : ∀ᶠ i in W, R i) :
    ∃ g : ℕ → ℕ, StrictMono g ∧ ∀ i, R (g i) := by
  have he (n : ℕ) : ∃ i, n < i ∧ R i := (((eventually_gt_atTop n).filter_mono hw).and h).exists
  choose f hf hf' using he
  let a : ℕ → ℕ := Nat.rec 0 (fun _ i => f i)
  exact ⟨f ∘ a, strictMono_nat_of_lt_succ (fun i => hf _), fun i => hf' _⟩

theorem Skips.eventual {x : Stream s} (h : Skips x F d R)
    {W : Ultrafilter ℕ} (hw : W.toFilter ≤ atTop)
    (i : κ) (B : ∀ n, Choice s (n+1) → Prop)
    (hh : ∀ n y, (∀ j, B n (y j)) → R i n y) :
    ∀ᶠ l in W, ∀ᶠ n in F, ¬ B n (diag (x n) l) := by
  by_contra! he
  obtain ⟨g, hg, hg'⟩ := many hw he
  let e : Fin (d i) → ℕ := g ∘ Fin.val
  obtain ⟨n, hn, h'⟩ := ((h i e (hg.injective.comp Fin.val_injective)).and
    (eventually_all.mpr fun j : Fin (d i) => hg' j.val)).exists
  exact hn (hh n _ h')
end ArrayChoice

end

end
end VC
