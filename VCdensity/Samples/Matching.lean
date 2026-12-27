module

public import VCdensity.Samples.Boxes
public import VCdensity.Walk.Projections

/-! # Matching columns to objects while retaining expansion -/

namespace VC
@[expose] public section

open Finset Filter
open scoped BigOperators Classical

/-! ## Common representatives for all rows -/

section
variable {α β ι : Type} {m d k r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {l t s : ℕ} {p : Set (L.Formula (Fin m))}
    {φ : L.Formula (Fin m ⊕ Fin k)}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {B : ℕ}

theorem pr_slice [Fintype α] [Fintype β] (P : α × β → Prop) (a : α) :
    pr (fun b => P (a, b)) ≤ Fintype.card α * pr P := by
  rw [pr, pr, freq, freq, mean_prod (fun x y => bit (P (x, y))), Fintype.card_mul_expect]
  exact single_le_sum (f := fun x => 𝔼 y, bit (P (x, y)))
    (fun _ _ => expect_nonneg fun _ _ => bit_nonneg _) (mem_univ a)

theorem Scheme.bound (h : ¬Depth T p r) (ψ : Scheme L m) :
    ∃ d, ∀ N : T.ModelType.{0, 0, 0},
      Charts (fun (x : Obj p N) z => ψ.check x z) d := by
  obtain ⟨k, f, φ, hφ⟩ := test_left_fin ψ.body
  obtain ⟨d, _, hd⟩ := cutoffs h φ
  refine ⟨d, fun N => ?_⟩
  have he : (fun (x : Obj p N) z => ψ.check x z) =
      fun x z => Holds φ x.val (points Subtype.val z ∘ f) :=
    funext fun _ => funext fun _ => propext (hφ N _ _)
  rw [he]
  exact (hd N).1.charts.pull id (fun z => points Subtype.val z ∘ f)

namespace Rack
variable [Fintype ι] {D : Rack T p ψ θ ι l}

/-- A finite set of common representatives works in all rows at once. -/
theorem Survey.net (S : D.Survey) (hd : Charts (fun (x : D.X) z => ψ.check x z) d)
    (hl : 0 < l) (ht : Accurate (d+d) t)
    (he : (Fintype.card (Choice s l):ℝ) * (2/(t:ℝ)) ≤ 1/l) :
    ∃ f : (ψ.ix → D.X) → (ψ.ix → D.X), ∃ B : Finset (ψ.ix → D.X),
      B.card ≤ (2*t^3)^d ∧ (∀ z, f z ∈ B) ∧
      ∀ q z, pr (fun x => ¬(ψ.check (S.w q x) z ↔ ψ.check (S.w q x) (f z))) ≤ 1/l := by
  let : NeZero l := ⟨hl.ne'⟩
  let w (y : Choice s l × D.V) := S.w y.1 y.2
  let : Nonempty D.X := ⟨w (Classical.arbitrary _)⟩
  obtain ⟨f, B, hB, h⟩ := (hd.pull w id).net ht
  refine ⟨f, B, hB, fun z => (h z).1, fun q z => ?_⟩
  exact (pr_slice (fun y => ¬(ψ.check (w y) z ↔ ψ.check (w y) (f z))) q).trans
    ((mul_le_mul_of_nonneg_left (h z).2 (by positivity)).trans he)

end Rack

end

/-! ## Matching almost every column to a point of simultaneous disagreement -/

section
variable {ι : Type} {m : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {e l s : ℕ} {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g B : ℕ}

namespace Rack
variable [Fintype ι] {D : Rack T p ψ θ ι l}

def labels (D : Rack T p ψ θ ι l) (f : (ψ.ix → D.X) → ψ.ix → D.X)
    (x : D.V) (i : ι) := ψ.pair (D.A x i) (f (D.A x i))

structure Matched (D : Rack T p ψ θ ι l) extends D.Survey where
  rep : (ψ.ix → D.X) → ψ.ix → D.X
  success : ∀ q i, pr (fun x => ¬ ψ.xor.check (w q x) (D.labels rep x i)) ≤ 1/l
  failure : ∀ q i y, pr (fun x => ψ.xor.check (w q x) (D.labels rep y i)) ≤ 1/l

theorem Survey.matching (S : D.Survey) (hG : D.Gain (g^2))
    (hl : 0 < l) (hg : 0 < g) (f : (ψ.ix → D.X) → ψ.ix → D.X)
    {B : Finset (ψ.ix → D.X)} (hf : ∀ z, f z ∈ B)
    (hB : l * loss ι B.card ≤ g^2)
    (he : ∀ q z, pr (fun x => ¬(ψ.check (S.w q x) z ↔ ψ.check (S.w q x) (f z))) ≤ 1/l) :
    Nonempty D.Matched := by
  let F (q : Choice s l) (z : ψ.ix → D.X) (x : D.V) := bit (ψ.check (S.w q x) z)
  let C (q : Choice s l) (u : D.X → ℝ) (x : D.V) := u (S.w q x)
  have hi (q) := Minor.differ (A := D.A) (Z := D.Z q) (C := C q) (F := F q)
    hf (S.lin q) (g^2) (hG q)
  choose e hh using hi
  let S' : D.Survey :=
    ⟨fun q => S.w q ∘ e q, fun q => (S.inj q).comp (e q).injective, fun q x => S.hit q _,
      fun q => Minor.pull (f := fun z => D.col q z ∘ S.w q) (S.lin q) (e q).surjective⟩
  refine ⟨S', f, fun q i => ?_, fun q i y => ?_⟩
  · let E (x : D.V) := ∃ j, F q (D.A x j) (e q x) = F q (f (D.A x j)) (e q x)
    apply le_trans (b := pr E)
    · apply pr_split
      intro x hx
      exact ⟨i, congrArg bit (propext (of_not_not
        (mt (ψ.check_xor (D.A x i) (f (D.A x i)) (S.w q (e q x))).mpr hx)))⟩
    have ht : (univ.filter E).card * l ≤ Fintype.card D.V := by
      apply Nat.le_of_mul_le_mul_left _ (pow_pos hg 2)
      rw [← mul_assoc]
      refine (Nat.mul_le_mul_right _ (hh q)).trans ?_
      rw [mul_comm (loss _ _) _, mul_assoc, mul_comm (loss _ _), mul_comm (Fintype.card D.V)]
      exact Nat.mul_le_mul_right _ hB
    rw [pr, freq_eq, card_univ, div_le_div_iff₀ (Nat.cast_pos.mpr Fintype.card_pos)
      (Nat.cast_pos.mpr hl), one_mul]
    rw [← Nat.cast_mul, Nat.cast_le]
    convert ht using 2
    exact congrArg Finset.card (Finset.ext fun _ => by simp)
  refine le_trans (le_of_eq ?_) (he q (D.A y i))
  exact Fintype.expect_equiv (e q) _ _ (fun x =>
    congrArg bit (propext (ψ.check_xor _ _ _)))

end Rack

end

/-! ## Uniform matching after a sufficiently large gain -/

section
variable {ι : Type} {m d r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {l t s : ℕ} {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g B : ℕ}

theorem match_bound (hr : ¬Depth T p r) (ψ : Scheme L m) (s : ℕ)
    (ι : Type) [Fintype ι] (hl : 0 < l) :
    ∃ B : ℕ, ∀ (g : ℕ), B ≤ g → ∀ (θ : Fin s → Scheme L m)
      (D : Rack T p ψ θ ι l), D.Good → D.Gain (g^2) → Nonempty D.Matched := by
  obtain ⟨d, hd⟩ := ψ.bound hr
  obtain ⟨t, ht, he⟩ := ((accurate (d+d)).and (eventually_ge_atTop
    (Fintype.card (Choice s l) * 2 * l))).exists
  have h₁ : (Fintype.card (Choice s l):ℝ) * (2/(t:ℝ)) ≤ 1/l := by
    have hp : 0 < t := ht.1
    rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact_mod_cast he
  refine ⟨l * loss ι ((2*t^3)^d) + 1, fun g hg θ D h hG => ?_⟩
  obtain ⟨S⟩ := h.survey
  obtain ⟨f, B, hB, hf, he⟩ := S.net (hd D.N) hl ht h₁
  apply S.matching hG hl (by omega) f hf _ he
  have h' : loss ι B.card ≤ loss ι ((2*t^3)^d) :=
    Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hB)
  exact ((Nat.mul_le_mul_left l h').trans (by omega : _ ≤ g)).trans
    (Nat.le_self_pow (by decide) g)

end

/-! ## Restriction of independent columns to a set with a uniform walk estimate -/

section
variable {ι : Type} {m : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {l t s : ℕ} {p : Set (L.Formula (Fin m))}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g B K : ℕ}

namespace Rack

variable {D : Rack T p ψ θ ι l}

def keep (D : Rack T p ψ θ ι l) (t : Finset D.V) [Nonempty ↥t] : Rack T p ψ θ ι l :=
  ⟨D.N, ↥t, fun x => D.A x.val, D.R, fun q x => D.Z q x.val⟩

theorem keep_proj (t : Finset D.V) [Nonempty ↥t] (q : Choice s l) (i : ι) :
    countValues ((D.keep t).proj q i) = (vals t (D.proj q i)).card := by
  change countValues (fun x : ↥t => D.proj q i x.val) = _
  unfold countValues vals
  congr 1
  ext y
  simp

variable [Fintype ι]

theorem Good.keep (h : D.Good) (t : Finset D.V) [Nonempty ↥t] :
    (D.keep t).Good :=
  fun q => (h q).comp (fun x : ↥t => x.val) Subtype.val_injective

end Rack

theorem Rich.smooth [Fintype ι] [Nonempty ι] (h : Rich T p ψ θ ι) :
    ∃ (K : ℕ) (a b C : ℝ), 1/2 < a ∧ a < 1 ∧ 0 < b ∧ b < a ∧ 1 ≤ C ∧
      ∀ l B : ℕ, ∃ g, B ≤ g ∧ ∃ D : Rack T p ψ θ ι l,
        D.Good ∧ D.Gain (g^2) ∧ D.Size g K ∧ Spread a b C D.drop := by
  obtain ⟨K, hK⟩ := h 4
  obtain ⟨a, b, C, ha, ha', hb, hb', hC, hs⟩ := spread_select K ι
  refine ⟨K, a, b, C, ha, ha', hb, hb', hC, fun l B => ?_⟩
  let J := Choice s l × ι
  obtain ⟨g, hg, D, hd, hG, hS⟩ := hK l (B+2+8*Fintype.card J)
  let v (j : J) := D.proj j.1 j.2
  have hv (j : J) : ∃ i, Finer (v j) (D.drop i) :=
    ⟨j.2, fun _ _ he => congrArg Prod.fst he⟩
  obtain ⟨t, ht, hsm, hc⟩ := hs D.drop v (g := g) (by omega) (by omega) hS hv
    (fun j => hG j.1 j.2)
  let : Nonempty ↥t := ht.to_subtype
  refine ⟨g, by omega, D.keep t, hd.keep t, fun q i => ?_, ?_, hsm⟩
  · rw [Rack.keep_proj]
    change _ ≤ Fintype.card ↥t
    rw [Fintype.card_coe]
    exact hc (q, i)
  change Fintype.card ↥t ≤ _
  rw [Fintype.card_coe]
  exact t.card_le_univ.trans hS

end

/-! ## The uniform expansion estimate for small sets -/

section
variable {α ι : Type} {d : ℕ}

open Real
variable [Fintype α] [Nonempty α] [Fintype ι] {p q C : ℝ} {σ : ι → Type} {f : (i : ι) → α → σ i}
    {J : Type} [Fintype J]

omit [Nonempty α] in
theorem bill_cover {D : Tag α} {P S : α → Prop} (hp : ∀ x, S x → P x)
    (h : ∀ x y, D x = D y → P x → P y) :
    (bill univ D (fun _ => ()) (univ.filter S):ℝ) ≤ Fintype.card α * pr P := by
  rw [pr, freq, Fintype.card_mul_expect, bill, Nat.cast_sum]
  apply sum_le_sum
  intro x _
  by_cases he : P x
  · rw [bit_one he]
    exact_mod_cast ((vals (fib (univ.filter S) D x) (fun _ => ())).card_le_univ.trans
      (by simp : Fintype.card Unit ≤ 1))
  have ht : vals (fib (univ.filter S) D x) (fun _ => ()) = ∅ := by
    apply eq_empty_iff_forall_notMem.mpr
    intro u hu
    obtain ⟨y, hy, _⟩ := mem_vals.mp hu
    exact he (h _ _ (mem_bucket.mp hy).2 (hp y (mem_filter.mp (mem_bucket.mp hy).1).2))
  simp [ht, he]

omit [Nonempty α] in
theorem fuel_cover {R : List (Tag α)} (h : ∀ D ∈ R, ∃ i, Finer D (f i))
    {S : α → Prop} {P : ι → α → Prop}
    (hp : ∀ i x y, f i x = f i y → P i x → P i y)
    (hs : ∀ x, S x → ∀ i, P i x) :
    (fuel univ R (fun _ => ()) (univ.filter S) : ℝ) ≤
      R.length * ((Fintype.card α:ℝ) * ∑ i, pr (P i)) := by
  induction R with
  | nil => simp [fuel]
  | cons D R ih =>
    obtain ⟨i, hi⟩ := h D (by simp)
    have he := bill_cover (S := S) (P := P i) (D := D) (fun x hx => hs _ hx i)
      (fun x y he => hp i x y (hi he))
    have hh := he.trans (mul_le_mul_of_nonneg_left (single_le_sum
      (f := fun j => pr (P j)) (fun _ _ => freq_nonneg _ _) (mem_univ i)) (by positivity))
    rw [fuel_cons, Nat.cast_add, List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul, add_comm]
    exact add_le_add (ih (fun A ha => h A (by simp [ha]))) hh

theorem spread_sparse (ι : Type) [Fintype ι] [Nonempty ι]
    (hp : 0 < p) (hp' : p < 1) (hq : 0 < q) (hq' : q < p) (hC : 0 < C)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ {α : Type} [Fintype α] [Nonempty α] {σ : ι → Type}
      {f : (i : ι) → α → σ i}, Spread p q C f → Sparse f ε δ := by
  let K := 2 * (Fintype.card ι:ℝ) / ε
  have hk : 0 < K := div_pos (mul_pos (by norm_num) (Nat.cast_pos.mpr Fintype.card_pos)) hε
  obtain ⟨δ, hδ, hd⟩ := enough_space (d := Fintype.card ι) hk hC hq'
  refine ⟨δ, hδ, ?_⟩
  intro α inst na σ f h S P hh hs he
  by_contra! ht
  obtain ⟨R, hR, hf, hi⟩ := h
  have hu : 0 < pr S := lt_of_le_of_lt (mul_nonneg hε.le
    (sum_nonneg fun i _ => freq_nonneg _ _)) ht
  have ht' : 2 * (fuel univ R (fun _ => ()) (univ.filter S):ℝ) ≤ K * (univ.filter S).card := by
    have ho := fuel_cover hf hh hs
    rw [hR] at ho
    rw [pr, freq_eq, card_univ] at ht
    have hpos : (0:ℝ) < Fintype.card α := Nat.cast_pos.mpr Fintype.card_pos
    have h₁ := (lt_div_iff₀ hpos).mp ht
    apply (mul_le_mul_of_nonneg_left ho (by norm_num : (0:ℝ) ≤ 2)).trans
    unfold K
    rw [div_mul_eq_mul_div, le_div_iff₀ hε]
    linarith only [mul_le_mul_of_nonneg_left h₁.le (Nat.cast_nonneg (α := ℝ) (Fintype.card ι))]
  obtain ⟨t, ht, hcard, hth⟩ := trim hk ht'
  rw [← hR] at hd
  exact expand hi univ_nonempty hp hq.le (hq'.trans hp') hC.le hq' hk.le δ hd hu he ht hcard hth

end

/-! ## A single sequence of matched samples with all uniform estimates -/

section
variable {ι : Type} {m n k r : ℕ}

open FirstOrder FirstOrder.Language
variable {L : Language.{0, 0}} {T : L.Theory} {t s : ℕ} {p : Set (L.Formula (Fin m))}
    {φ : L.Formula (Fin m ⊕ Fin k)}

variable {ψ : Scheme L m} {θ : Fin s → Scheme L m} {g B K : ℕ}

variable [Fintype ι] [Nonempty ι]

structure Samples (T : L.Theory) (p : Set (L.Formula (Fin m))) (ψ : Scheme L m)
    (θ : Fin s → Scheme L m) (ι : Type) [Fintype ι] where
  a : ℝ
  b : ℝ
  C : ℝ
  ha : 1/2 < a
  ha' : a < 1
  hb : 0 < b
  hb' : b < a
  hC : 1 ≤ C
  D : ∀ n : ℕ, Rack T p ψ θ ι (n+1)
  S : ∀ n, (D n).Matched
  improve : ∀ n, Spread a b C (D n).drop
  small : ∀ {k} (φ : L.Formula (Fin m ⊕ Fin k)) {c : ℝ}, 0 < c →
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : ℕ) (c' : ℝ), 0 < c' →
      ∀ᶠ n : ℕ in atTop, ∀ y : Fin t → Fin k → (D n).N,
        pr ((S n).toSurvey.small φ y δ c) < c'

theorem Peak.samples (H : Peak T p ψ θ ι r) (hr : ¬Depth T p (r+1)) :
    Nonempty (Samples T p ψ θ ι) := by
  obtain ⟨K, a, b, C, ha, ha', hb, hb', hC, hs⟩ := H.rich.smooth
  have hex (n : ℕ) : ∃ (g : ℕ) (D : Rack T p ψ θ ι (n+1)),
      (n+1)^(n+1) ≤ g ∧ D.Gain (g^2) ∧ D.Size g K ∧ Spread a b C D.drop ∧
      Nonempty D.Matched := by
    obtain ⟨B, hB⟩ := match_bound hr ψ s ι (Nat.succ_pos n)
    obtain ⟨g, hg, D, hgood, hG, hK, hsp⟩ := hs (n+1) (max B ((n+1)^(n+1)))
    exact ⟨g, D, (max_le_iff.mp hg).2, hG, hK, hsp, hB _ (max_le_iff.mp hg).1 θ D hgood hG⟩
  choose g D hg hG hK hsp hS using hex
  let S (n) := (hS n).some
  refine ⟨a, b, C, ha, ha', hb, hb', hC, D, S, hsp, ?_⟩
  intro k φ c hc
  obtain ⟨ε, hε, he⟩ := H.small_cells hr K φ hc
  obtain ⟨δ, hδ, hd⟩ := spread_sparse ι (lt_trans (by norm_num) ha) ha' hb hb'
    (zero_lt_one.trans_le hC) hε
  refine ⟨δ, hδ, fun t c' hc' => ?_⟩
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (he δ hδ t c' hc')
  exact eventually_atTop.2 ⟨n₀, fun n hn =>
    hn₀ (n+1) (by omega) (g n) (hg n) (D n) (hG n) (hK n) (hd (hsp n)) (S n).toSurvey⟩

end

end
end VC
