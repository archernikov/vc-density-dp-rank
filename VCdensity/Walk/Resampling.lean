module

public import VCdensity.Finite.Averages

/-! # Restriction and expansion of resampling walks -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Uniform resampling in a fiber and symmetry -/

section
variable {α β γ ι : Type}

open Real
variable {s t : Finset α} {f g h : α → ℝ} {a c C : ℝ}

variable {A : α → β} {B : α → γ} {x : α} {z : β}

abbrev Tag (α : Type) := α → Finset α

noncomputable def canon [Fintype α] (A : α → β) : Tag α := fib univ A

@[simp] theorem canon_eq [Fintype α] {y : α} :
    canon A x = canon A y ↔ A x = A y := by
  constructor
  · intro h
    have hx : x ∈ canon A y := h ▸ self_mem_fib _ (mem_univ _)
    exact (mem_bucket.mp hx).2
  intro h
  simp only [canon, fib, h]

def Finer (A : α → β) (B : α → γ) : Prop :=
  ∀ ⦃x y⦄, A x = A y → B x = B y

theorem Finer.trans {C : α → ι} (h : Finer A B) (h' : Finer B C) : Finer A C :=
  fun _ _ he => h' (h he)

theorem Finer.sub (h : Finer A B) (s : Finset α) (x : α) : fib s A x ⊆ fib s B x :=
  fun _ hy => mem_bucket.mpr ⟨(mem_bucket.mp hy).1, h (mem_bucket.mp hy).2⟩

theorem Finer.localize (h : Finer A B) (s : Finset α) {v : γ} (hx : B x = v) :
    fib (bucket s B v) A x = fib s A x := by
  ext a
  simp only [fib, mem_bucket]
  exact ⟨fun he => ⟨he.1.1, he.2⟩, fun he => ⟨⟨he.1, (h he.2).trans hx⟩, he.2⟩⟩

theorem fib_congr {A : α → β} {B : α → γ}
    (h : ∀ x y, A x = A y ↔ B x = B y) (s : Finset α) (x : α) :
    fib s A x = fib s B x := by ext; simp only [fib, mem_bucket, h]

theorem fib_canon [Fintype α] (s : Finset α) (A : α → β) (x : α) :
    fib s (canon A) x = fib s A x :=
  fib_congr (fun _ _ => canon_eq) _ _

noncomputable def avg (s : Finset α) (A : α → β) (f : α → ℝ) (x : α) :=
  𝔼 y ∈ fib s A x, f y

theorem avg_eq (h : x ∈ bucket s A z) (f : α → ℝ) :
    avg s A f x = 𝔼 y ∈ bucket s A z, f y := by rw [avg, fib_eq h]

theorem avg_mono (A : α → β) (h : ∀ x ∈ s, f x ≤ g x) (x : α) :
    avg s A f x ≤ avg s A g x :=
  expect_le_expect fun y hy => h y (mem_bucket.mp hy).1

theorem avg_nn (A : α → β) (h : ∀ x ∈ s, 0 ≤ f x) (x : α) : 0 ≤ avg s A f x :=
  expect_nonneg fun y hy => h y (mem_bucket.mp hy).1

theorem avg_const (A : α → β) (c : ℝ) (hx : x ∈ s) :
    avg s A (fun _ => c) x = c :=
  expect_const ⟨x, self_mem_fib A hx⟩ _

theorem avg_inner (s : Finset α) (A : α → β) (f g : α → ℝ) :
    (𝔼 x ∈ s, f x * avg s A g x) = 𝔼 x ∈ s, avg s A f x * g x := by
  rw [expect_eq_sum_div_card, expect_eq_sum_div_card, ← sum_by s A, ← sum_by s A (fun x => avg s A f x * g x)]
  congr 1
  apply sum_congr rfl
  intro z _
  let t := bucket s A z
  calc
    _ = ∑ x ∈ t, f x * (𝔼 y ∈ t, g y) := sum_congr rfl fun x hx => by rw [avg_eq hx]
    _ = ∑ x ∈ t, (𝔼 y ∈ t, f y) * g x := by
      rw [← sum_mul, ← mul_sum, expect_eq_sum_div_card, expect_eq_sum_div_card]
      ring
    _ = _ := sum_congr rfl fun x hx => by rw [avg_eq hx]

theorem avg_stat (s : Finset α) (A : α → β) (f : α → ℝ) :
    (𝔼 x ∈ s, avg s A f x) = 𝔼 x ∈ s, f x := by
  have he := avg_inner s A (fun _ => 1) f
  simp only [one_mul] at he
  exact he.trans (expect_congr rfl fun x hx => by rw [avg_const A _ hx, one_mul])

end

/-! ## Stationary walks by resampling inside fibers -/

section
variable {α β : Type}

open Real
variable {s t : Finset α} {f g h : α → ℝ} {a c : ℝ}

variable {A : α → β} {x : α} {z : β}

variable {R S : List (Tag α)}

/-- Application to a function of the endpoint. -/
noncomputable def walk (s : Finset α) : List (Tag α) → (α → ℝ) → α → ℝ
  | [] => id
  | A :: D => avg s A ∘ walk s D

@[simp] theorem walk_nil (s : Finset α) (f : α → ℝ) : walk s [] f = f := rfl

theorem walk_cons (s : Finset α) (A : Tag α) (D : List (Tag α)) (f : α → ℝ) :
    walk s (A :: D) f = avg s A (walk s D f) := rfl

theorem walk_append (s : Finset α) (R S : List (Tag α)) (f : α → ℝ) :
    walk s (R ++ S) f = walk s R (walk s S f) := by
  induction R with
  | nil => rfl
  | cons A R ih => rw [List.cons_append, walk_cons, ih, walk_cons]

theorem walk_mono (R : List (Tag α)) (h : ∀ x ∈ s, f x ≤ g x) :
    ∀ x ∈ s, walk s R f x ≤ walk s R g x := by
  induction R with
  | nil => exact h
  | cons A R ih => exact fun x _ => avg_mono A ih x

theorem walk_congr (R : List (Tag α)) (h : ∀ x ∈ s, f x = g x) :
    ∀ x ∈ s, walk s R f x = walk s R g x :=
  fun x hx => le_antisymm (walk_mono R (fun y hy => (h y hy).le) x hx)
    (walk_mono R (fun y hy => (h y hy).ge) x hx)

theorem walk_const (R : List (Tag α)) (c : ℝ) :
    ∀ x ∈ s, walk s R (fun _ => c) x = c := by
  induction R with
  | nil => exact fun _ _ => rfl
  | cons A R ih =>
    intro x hx
    exact mean_const ⟨x, self_mem_fib A hx⟩ (fun y hy => ih _ (mem_bucket.mp hy).1)

theorem walk_nn (R : List (Tag α)) (hf : ∀ x ∈ s, 0 ≤ f x) :
    ∀ x ∈ s, 0 ≤ walk s R f x := fun x hx =>
  (walk_const R 0 _ hx).symm.le.trans (walk_mono R hf x hx)

theorem walk_stat (s : Finset α) (R : List (Tag α)) (f : α → ℝ) :
    (𝔼 x ∈ s, walk s R f x) = 𝔼 x ∈ s, f x := by
  induction R with
  | nil => rfl
  | cons A R ih => rw [walk_cons, avg_stat, ih]

theorem walk_inner (s : Finset α) (R : List (Tag α)) (f g : α → ℝ) :
    (𝔼 x ∈ s, f x * walk s R g x) = 𝔼 x ∈ s, walk s R.reverse f x * g x := by
  induction R generalizing f with
  | nil => rfl
  | cons A R ih => rw [walk_cons, avg_inner, ih, List.reverse_cons, walk_append]; rfl

theorem walk_mul (s : Finset α) (R : List (Tag α)) (c : ℝ) (f : α → ℝ) :
    walk s R (fun x => c * f x) = fun x => c * walk s R f x := by
  induction R with
  | nil => rfl
  | cons A R ih =>
    rw [walk_cons, walk_cons, ih]
    funext x
    exact (mul_expect _ _ _).symm

theorem walk_sum (s : Finset α) (R : List (Tag α)) (t : Finset β) (f : β → α → ℝ) :
    walk s R (fun x => ∑ y ∈ t, f y x) = fun x => ∑ y ∈ t, walk s R (f y) x := by
  induction R with
  | nil => rfl
  | cons A R ih =>
    rw [walk_cons, ih]
    funext x
    exact expect_sum_comm _ _ _

theorem walk_jensen (R : List (Tag α)) (hf : ∀ x ∈ s, 0 ≤ f x)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∀ x ∈ s, walk s R (fun y => f y^a) x ≤ (walk s R f x)^a := by
  induction R with
  | nil => exact fun _ _ => le_rfl
  | cons A R ih =>
    intro x hx
    exact (avg_mono A ih x).trans (jensen ⟨x, self_mem_fib A hx⟩
      (fun y hy => walk_nn R hf y (mem_bucket.mp hy).1) ha ha')

theorem walk_local (h : ∀ D ∈ R, Finer D A) :
    ∀ x ∈ bucket s A z, walk (bucket s A z) R f x = walk s R f x := by
  induction R with
  | nil => exact fun _ _ => rfl
  | cons D R ih =>
    intro x hx
    rw [walk_cons, walk_cons, avg, avg]
    have he := (h D (by simp)).localize s (mem_bucket.mp hx).2
    rw [← he]
    exact expect_congr rfl fun y hy => ih (fun E hE => h E (by simp [hE])) y (mem_bucket.mp hy).1

end

/-! ## A potential for removing small colored fibers -/

section
variable {α β γ : Type}

open Real
variable {s t u : Finset α} {h : α → ℝ} {b : ℝ}

variable {A : α → β} {x : α} {z : β}

variable {R : List (Tag α)}

variable {χ : α → γ} {D : Tag α}

noncomputable def bill (s : Finset α) (D : Tag α) (χ : α → γ) (t : Finset α) :=
  ∑ x ∈ s, (vals (fib t D x) χ).card

noncomputable def fuel (s : Finset α) (R : List (Tag α)) (χ : α → γ) (t : Finset α) :=
  (R.map fun D => bill s D χ t).sum

theorem fuel_cons (s : Finset α) (D : Tag α) (R : List (Tag α)) (χ : α → γ) (t : Finset α) :
    fuel s (D::R) χ t = bill s D χ t + fuel s R χ t := by simp [fuel]

theorem vals_mono (h : t ⊆ u) (D : Tag α) (χ : α → γ) (x : α) :
    vals (fib t D x) χ ⊆ vals (fib u D x) χ := by
  intro b hb
  obtain ⟨y, hy, rfl⟩ := mem_vals.mp hb
  exact val_mem _ (bucket_mono h _ _ hy)

theorem bill_le (s : Finset α) (D : Tag α) (χ : α → γ) (h : t ⊆ u) :
    bill s D χ t ≤ bill s D χ u :=
  sum_le_sum fun _ _ => card_le_card (vals_mono h _ _ _)

theorem fuel_le (s : Finset α) (R : List (Tag α)) (χ : α → γ) (h : t ⊆ u) :
    fuel s R χ t ≤ fuel s R χ u := by
  induction R with
  | nil => simp [fuel]
  | cons D R ih => rw [fuel_cons, fuel_cons]; exact Nat.add_le_add (bill_le s D χ h) ih

theorem fuel_max [Fintype γ] (s : Finset α) (R : List (Tag α)) (χ : α → γ) (t : Finset α) :
    fuel s R χ t ≤ R.length * s.card * Fintype.card γ := by
  induction R with
  | nil => simp [fuel]
  | cons D R ih =>
    have h : bill s D χ t ≤ s.card * Fintype.card γ := by
      apply (sum_le_sum fun x _ => (vals (fib t D x) χ).card_le_univ).trans
      rw [sum_const, smul_eq_mul]
    rw [fuel_cons, List.length_cons, Nat.succ_mul, add_mul, add_comm]
    exact Nat.add_le_add ih h

def colored (D : Tag α) (χ : α → γ) (x : α) := (D x, χ x)

theorem bill_save (s : Finset α) (D : Tag α) (χ : α → γ) (hx : x ∈ t) :
    bill s D χ (t \ fib t (colored D χ) x) + (fib s D x).card ≤ bill s D χ t := by
  let v := t \ fib t (colored D χ) x
  have hm (y) : vals (fib v D y) χ ⊆ vals (fib t D y) χ :=
    vals_mono sdiff_subset _ _ _
  have hh (y) (_ : y ∈ s) :
      (vals (fib v D y) χ).card + (if D y = D x then 1 else 0) ≤ (vals (fib t D y) χ).card := by
    split
    next h =>
      apply card_lt_card
      refine ⟨hm y, fun he => ?_⟩
      have ht : χ x ∈ vals (fib t D y) χ := val_mem _ (mem_bucket.mpr ⟨hx, h.symm⟩)
      obtain ⟨z, hz, hz'⟩ := mem_vals.mp (he ht)
      obtain ⟨hz, hD⟩ := mem_bucket.mp hz
      obtain ⟨hu, hout⟩ := mem_sdiff.mp hz
      exact hout (mem_bucket.mpr ⟨hu, Prod.ext (hD.trans h) hz'⟩)
    exact card_le_card (hm y)
  have hc := sum_le_sum hh
  rw [sum_add_distrib, ← card_filter] at hc
  have he : (s.filter fun i => D i = D x) = fib s D x := by ext; simp [fib]
  rw [he] at hc
  exact hc

theorem fuel_save (s : Finset α) (hD : D ∈ R) (χ : α → γ) (hx : x ∈ t) :
    fuel s R χ (t \ fib t (colored D χ) x) + (fib s D x).card ≤ fuel s R χ t := by
  induction R with
  | nil => simp at hD
  | cons A R ih =>
    rw [fuel_cons, fuel_cons]
    rcases List.mem_cons.mp hD with rfl|hD
    · have hh := bill_save s D χ hx
      have hu := fuel_le s R χ (t := t \ fib t (colored D χ) x) (u := t) sdiff_subset
      omega
    have hh := ih hD
    have hu := bill_le s A χ (t := t \ fib t (colored D χ) x) (u := t) sdiff_subset
    omega

end

/-! ## Trimming and comparing colored averages -/

section
variable {α γ : Type}

open Real
variable {s t u : Finset α} {f g h : α → ℝ} {K : ℝ}

variable {x : α}

variable {R : List (Tag α)}

variable {χ : α → γ} {D : Tag α}

def Thick (s : Finset α) (R : List (Tag α)) (χ : α → γ) (t : Finset α) (K : ℝ) :=
  ∀ D ∈ R, ∀ x ∈ t, ((fib s D x).card:ℝ) ≤ K * (fib t (colored D χ) x).card

theorem trim (hK : 0 < K) (hf : 2 * (fuel s R χ u:ℝ) ≤ K * u.card) :
    ∃ t ⊆ u, u.card ≤ 2*t.card ∧ Thick s R χ t K := by
  let F (t : Finset α) := K*t.card - (fuel s R χ t:ℝ)
  obtain ⟨t, ht, hm⟩ := exists_max_image u.powerset F ⟨u, mem_powerset.mpr Subset.rfl⟩
  have ht' := mem_powerset.mp ht
  refine ⟨t, ht', ?_, fun D hD x hx => ?_⟩
  · have h := hm u (mem_powerset.mpr Subset.rfl)
    unfold F at h
    have he : (u.card:ℝ) ≤ 2*t.card := by
      apply le_of_mul_le_mul_left _ hK
      linarith [Nat.cast_nonneg (α := ℝ) (fuel s R χ t)]
    exact_mod_cast he
  let E := fib t (colored D χ) x
  have he : E ⊆ t := bucket_sub _ _ _
  have h := hm (t \ E) (mem_powerset.mpr (sdiff_subset.trans ht'))
  have h₁ : (fuel s R χ (t \ E):ℝ) + (fib s D x).card ≤ fuel s R χ t := by
    exact_mod_cast fuel_save s hD χ hx
  have h₂ : ((t \ E).card : ℝ) + E.card = t.card := by
    exact_mod_cast card_sdiff_add_card_eq_card he
  change _ ≤ K * E.card
  unfold F at h
  linarith [congrArg (K * ·) h₂]

variable [Fintype α]

noncomputable def tint (χ : α → γ) (D : Tag α) : Tag α := canon (colored D χ)

@[simp] theorem tint_eq {y : α} :
    tint χ D x = tint χ D y ↔ D x = D y ∧ χ x = χ y := by
  simp [tint, colored]

theorem avg_compare (hst : t ⊆ s) (hx : x ∈ t)
    (he : ((fib s D x).card:ℝ) ≤ K * (fib t (colored D χ) x).card)
    (hn : ∀ y ∈ s, 0 ≤ g y) (h : ∀ y ∈ t, f y ≤ g y) :
    avg t (tint χ D) f x ≤ K * avg s D g x := by
  let U := fib t (colored D χ) x
  let V := fib s D x
  have hu : (0:ℝ) < U.card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x, self_mem_fib _ hx⟩)
  have hv : (0:ℝ) < V.card :=
    Nat.cast_pos.mpr (card_pos.mpr ⟨x, self_mem_fib _ (hst hx)⟩)
  have hh : U ⊆ V := by
    intro y hy
    exact mem_bucket.mpr ⟨hst (mem_bucket.mp hy).1, congrArg Prod.fst (mem_bucket.mp hy).2⟩
  have h₁ : (∑ y ∈ U, f y) ≤ ∑ y ∈ V, g y :=
    (sum_le_sum fun y hy => h y (mem_bucket.mp hy).1).trans
      (sum_le_sum_of_subset_of_nonneg hh (fun _ hy _ => hn _ (mem_bucket.mp hy).1))
  have h₂ : 0 ≤ ∑ y ∈ V, g y := sum_nonneg fun _ hy => hn _ (mem_bucket.mp hy).1
  rw [avg, avg, tint, fib_canon, expect_eq_sum_div_card, expect_eq_sum_div_card, ← mul_div_assoc,
    div_le_div_iff₀ hu hv]
  apply (mul_le_mul h₁ he hv.le h₂).trans_eq
  ring

end

/-! ## Certificates of improvement between reciprocal exponents -/

section
variable {α : Type} {k r : ℕ}

open Real
variable {s : Finset α} {f g h : α → ℝ} {p q a C K : ℝ}

variable {x : α}

variable {R S : List (Tag α)}

/-- In ordinary norm notation, a bound from exponent `1/p` to `1/q`.
The form below uses no conventions about infinite exponents. -/
def Improves (s : Finset α) (R : List (Tag α)) (p q C : ℝ) : Prop :=
  ∀ f : α → ℝ, (∀ x ∈ s, 0 ≤ f x) →
    ∃ g : α → ℝ, (∀ x ∈ s, 0 ≤ g x) ∧ (𝔼 x ∈ s, g x) ≤ (𝔼 x ∈ s, f x) ∧
      ∀ x ∈ s, walk s R (fun y => f y^p) x ≤ C * (𝔼 y ∈ s, f y)^(p-q) * g x^q

theorem Improves.weaken (h : Improves s R p q C) (he : C ≤ K) : Improves s R p q K := by
  intro f hf
  obtain ⟨g, hg, hg', he'⟩ := h _ hf
  refine ⟨g, hg, hg', fun x hx => (he' x hx).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
    (rpow_nonneg (expect_nonneg hf) _)) (rpow_nonneg (hg _ hx) _)

theorem improves_nil (s : Finset α) (p : ℝ) : Improves s [] p p 1 := by
  intro f hf
  exact ⟨f, hf, le_rfl, by simp⟩

theorem improves_trivial (s : Finset α) (R : List (Tag α)) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    Improves s R p p 1 := by
  intro f hf
  refine ⟨walk s R f, walk_nn R hf, (walk_stat _ _ _).le, ?_⟩
  simpa only [sub_self, rpow_zero, one_mul] using walk_jensen R hf hp hp'

theorem Improves.append {r : ℝ} (h : Improves s S p q C) (h' : Improves s R q r K)
    (hp : q ≤ p) (hq : r ≤ q) (hC : 0 ≤ C) (hK : 0 ≤ K) :
    Improves s (R ++ S) p r (C*K) := by
  intro f hf
  obtain ⟨g, hg, hg', hu⟩ := h _ hf
  obtain ⟨k, hk, hk', hv⟩ := h' _ hg
  have hF := expect_nonneg hf
  let F := 𝔼 x ∈ s, f x
  have hG := expect_nonneg hg
  refine ⟨k, hk, hk'.trans hg', fun x hx => ?_⟩
  rw [walk_append]
  apply (walk_mono R hu _ hx).trans
  rw [walk_mul]
  have he := rpow_le_rpow hG hg' (sub_nonneg.mpr hq)
  have ht := (hv _ hx).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left he hK)
    (rpow_nonneg (hk _ hx) _))
  apply (mul_le_mul_of_nonneg_left ht (mul_nonneg hC (rpow_nonneg hF (p-q)))).trans_eq
  have he' : F^(p-r) = F^(p-q)*F^(q-r) := by
    rw [← rpow_add_of_nonneg hF (sub_nonneg.mpr hp) (sub_nonneg.mpr hq),
      sub_add_sub_cancel]
  unfold F at he'
  rw [he']
  ring

theorem Improves.dilute (h : Improves s R p q C) (hC : 0 ≤ C)
    (ha : 0 ≤ a) (ha' : a ≤ 1) : Improves s R (p*a) (q*a) (C^a) := by
  intro f hf
  obtain ⟨g, hg, he, hh⟩ := h _ hf
  have hu (x) (hx : x ∈ s) := rpow_nonneg (hf x hx) p
  refine ⟨g, hg, he, fun x hx => ?_⟩
  have h₁ := walk_jensen R hu ha ha' _ hx
  have h₂ := rpow_le_rpow (walk_nn R hu _ hx) (hh _ hx) ha
  have h₃ (y) (hy : y ∈ s) : f y^(p*a) = (f y^p)^a := rpow_mul (hf y hy) _ _
  apply (walk_congr R h₃ x hx).le.trans
  apply (h₁.trans h₂).trans_eq
  have hF := expect_nonneg hf
  rw [mul_rpow (mul_nonneg hC (rpow_nonneg hF _)) (rpow_nonneg (hg x hx) _),
    mul_rpow hC (rpow_nonneg hF _), ← rpow_mul hF, ← rpow_mul (hg x hx), sub_mul]

end

/-! ## Restricting the walk to a dense subset -/

section
variable {α β γ : Type}

open Real
variable {s t : Finset α} {f g h : α → ℝ} {p q C K : ℝ}

variable {A : α → β} {x : α}

variable {R : List (Tag α)}

variable {χ : α → γ} {D : Tag α}

variable [Fintype α]

theorem Thick.compare (hh : Thick s R χ t K) (ht : t ⊆ s) (hk : 0 ≤ K)
    (hg : ∀ y ∈ s, 0 ≤ g y) (hf : ∀ y ∈ t, f y ≤ g y) :
    ∀ x ∈ t, walk t (R.map (tint χ)) f x ≤ K^R.length * walk s R g x := by
  induction R with
  | nil => simpa using hf
  | cons D R ih =>
    have h : Thick s R χ t K := fun A hA => hh A (List.mem_cons_of_mem _ hA)
    intro x hx
    have h₁ := avg_compare ht hx (hh D (by simp) x hx)
      (fun y hy => mul_nonneg (pow_nonneg hk R.length) (walk_nn R hg y hy)) (ih h)
    rw [List.map_cons, walk_cons, List.length_cons, pow_succ', walk_cons, mul_assoc]
    have eq : avg s D (fun y => K^R.length * walk s R g y) x =
        K^R.length * avg s D (walk s R g) x := (mul_expect _ _ _).symm
    rw [eq] at h₁
    exact h₁

noncomputable def zeroOut (t : Finset α) (f : α → ℝ) (x : α) :=
  if x ∈ t then f x else 0

omit [Fintype α] in
theorem zeroOut_nn (hf : ∀ x ∈ t, 0 ≤ f x) (x : α) : 0 ≤ zeroOut t f x := by
  unfold zeroOut
  split
  · exact hf _ ‹_›
  exact le_rfl

omit [Fintype α] in
theorem zeroOut_sum (ht : t ⊆ s) (f : α → ℝ) :
    (∑ x ∈ s, zeroOut t f x) = ∑ x ∈ t, f x := by
  have he : (s.filter (· ∈ t)) = t := by
    ext; rw [mem_filter]; exact and_iff_right_of_imp (ht ·)
  simp only [zeroOut, ← sum_filter, he]

omit [Fintype α] in
theorem zeroOut_le (ht : t ⊆ s) (hf : ∀ x ∈ t, 0 ≤ f x) :
    (𝔼 x ∈ s, zeroOut t f x) ≤ 𝔼 x ∈ t, f x := by
  rw [expect_eq_sum_div_card, zeroOut_sum ht, expect_eq_sum_div_card]
  rcases t.eq_empty_or_nonempty with rfl|h
  · simp
  exact div_le_div_of_nonneg_left (sum_nonneg hf) (Nat.cast_pos.mpr (card_pos.mpr h))
    (Nat.cast_le.mpr (card_le_card ht))

theorem Improves.trim (h : Improves s R p q C) (hh : Thick s R χ t K) (ht : t ⊆ s)
    (hk : 0 ≤ K) (hc : 0 ≤ C) (hp : q ≤ p) :
    Improves t (R.map (tint χ)) p q (K^R.length * C) := by
  intro f hf
  obtain ⟨g, hg, he, hu⟩ := h (zeroOut t f) (fun x _ => zeroOut_nn hf x)
  refine ⟨g, fun x hx => hg _ (ht hx), ?_, fun x hx => ?_⟩
  · rw [expect_eq_sum_div_card, expect_eq_sum_div_card, zeroOut_sum ht] at he
    rw [expect_eq_sum_div_card, expect_eq_sum_div_card]
    rcases t.eq_empty_or_nonempty with rfl|hne
    · simp
    have hs : (0:ℝ) < s.card := Nat.cast_pos.mpr (card_pos.mpr (hne.mono ht))
    exact div_le_div_of_nonneg_right
      ((sum_le_sum_of_subset_of_nonneg ht (fun _ hy _ => hg _ hy)).trans
      ((div_le_div_iff_of_pos_right hs).mp he)) (by positivity)
  have hh' := hh.compare ht hk (f := fun y => f y^p) (g := fun y => zeroOut t f y^p)
    (fun y _ => rpow_nonneg (zeroOut_nn hf y) _) (fun y hy => by simp [zeroOut, hy]) x hx
  have hr := rpow_le_rpow (expect_nonneg (fun x (_ : x ∈ s) => zeroOut_nn hf x))
    (zeroOut_le ht hf) (sub_nonneg.mpr hp)
  rw [mul_assoc (K^R.length), mul_assoc (K^R.length)]
  exact hh'.trans (mul_le_mul_of_nonneg_left ((hu x (ht hx)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hr hc)
      (rpow_nonneg (hg x (ht hx)) _))) (by positivity))

end

/-! ## Expansion from the probability of staying in a small set -/

section
variable {α γ : Type} {d : ℕ}

open Real
variable {s t u : Finset α} {f g h : α → ℝ} {p q C K : ℝ}

variable {x : α}

variable {R S : List (Tag α)}

variable {χ : α → γ}

theorem bit_pow (hp : 0 < p) (S : Prop) : bit S^p = bit S := by
  by_cases h : S <;> simp [h, zero_rpow hp.ne']

theorem Improves.retention (h : Improves s R p q C) (hs : s.Nonempty)
    (hp : 0 < p) (hq : 0 ≤ q) (hq' : q < 1) (hC : 0 ≤ C) (P : α → Prop) :
    (𝔼 x ∈ s, bit (P x) * walk s R (fun y => bit (P y)) x) ≤
      C * (freq s P)^(p-q) * freq s P := by
  obtain ⟨g, hg, he, hw⟩ := h (fun x => bit (P x)) (fun _ _ => bit_nonneg _)
  simp only [bit_pow hp] at hw
  let F := freq s P
  have hf : 0 ≤ F := freq_nonneg _ _
  have hh := (mean_event hs hg P hq hq').trans (mul_le_mul_of_nonneg_left
    (rpow_le_rpow (expect_nonneg hg) he hq) (rpow_nonneg hf _))
  have hh' : (𝔼 x ∈ s, bit (P x) * g x^q) ≤ F := by
    change _ ≤ F^(1-q)*F^q at hh
    rwa [← rpow_add_of_nonneg hf (sub_nonneg.mpr hq'.le) hq, sub_add_cancel, rpow_one] at hh
  apply le_trans _ (mul_le_mul_of_nonneg_left hh' (mul_nonneg hC (rpow_nonneg hf _)))
  rw [mul_expect]
  apply expect_le_expect
  intro x hx
  exact (mul_le_mul_of_nonneg_left (hw x hx) (bit_nonneg _)).trans_eq (by
    unfold F freq; ring)

theorem enough_space {x y : ℝ} {d : ℕ} (hx : 0 < x) (he : 0 < y)
    (hp : q < p) : ∃ δ : ℝ, 0 < δ ∧ x^d * (y * δ^(p-q)) < 1/2 := by
  have ht : 0 < p-q := by linarith
  let u := 1/(4*x^d*y)
  have hu : 0 < u := by unfold u; positivity
  refine ⟨u^((p-q)⁻¹), by positivity, ?_⟩
  rw [← rpow_mul hu.le, inv_mul_cancel₀ ht.ne', rpow_one]
  unfold u
  field_simp
  norm_num

variable [Fintype α]

theorem Thick.stay (hh : Thick s R χ t K) (ht : t ⊆ s) (hk : 0 ≤ K)
    {P : α → Prop} (hp : ∀ x ∈ t, P x) :
    (t.card:ℝ) / s.card ≤ K^R.length *
      (𝔼 x ∈ s, bit (P x) * walk s R (fun y => bit (P y)) x) := by
  have hc := hh.compare ht hk (f := fun _ => 1) (g := fun x => bit (P x))
    (fun _ _ => bit_nonneg _) (fun x hx => (bit_one (hp x hx)).symm.le)
  have he : freq s (· ∈ t) = (t.card:ℝ) / s.card := by
    rw [freq_eq]
    have h : (@Finset.filter α (· ∈ t) (fun _ => Classical.propDecidable _) s) = t := by
      ext; simp only [mem_filter]; exact and_iff_right_of_imp (ht ·)
    rw [h]
  rw [← he, mul_expect]
  apply expect_le_expect
  intro x hx
  by_cases ht' : x ∈ t
  · rw [bit_one ht', bit_one (hp _ ht'), one_mul]
    exact (walk_const _ 1 _ ht').symm.le.trans (hc x ht')
  rw [bit_zero ht']
  exact mul_nonneg (pow_nonneg hk _)
    (mul_nonneg (bit_nonneg _) (walk_nn _ (fun _ _ => bit_nonneg _) _ hx))

theorem expand (h : Improves s R p q C) (hs : s.Nonempty)
    (hp : 0 < p) (hq : 0 ≤ q) (hq' : q < 1) (hC : 0 ≤ C) (hp' : q < p)
    (hk : 0 ≤ K) (δ : ℝ) (hd : K^R.length * (C * δ^(p-q)) < 1/2)
    {P : α → Prop} (hu : 0 < freq s P) (hu' : freq s P ≤ δ)
    (ht : t ⊆ s.filter P) (ht' : (s.filter P).card ≤ 2*t.card)
    (hh : Thick s R χ t K) : False := by
  have hb : freq s P ≤ 2 * ((t.card:ℝ)/s.card) := by
    rw [freq_eq, ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by exact_mod_cast ht') (by positivity)
  have h₁ := hh.stay (ht.trans (filter_subset _ _)) hk
    (P := P) (fun _ hx => (mem_filter.mp (ht hx)).2)
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left (h.retention hs hp hq hq' hC P) (by positivity))
  have h₃ := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left
      (rpow_le_rpow hu.le hu' (sub_nonneg.mpr hp'.le)) hC) (pow_nonneg hk R.length)
  linarith only [hb, h₂, mul_lt_mul_of_pos_right (h₃.trans_lt hd) hu]

end

end
end VC
