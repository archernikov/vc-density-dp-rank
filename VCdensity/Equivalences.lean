module

public import VCdensity.DensityRank

/-! # Infinite ICT patterns and counting types in a single model -/

namespace VC
@[expose] public section

open Finset Filter
open FirstOrder FirstOrder.Language
open scoped BigOperators Classical

/-! ## The usual countably infinite ICT pattern in a single model -/

section
variable {γ : Type} {m n k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M]
    {p : Set (L.Formula (Fin m))} {φ : L.Formula (Fin m ⊕ Fin k)}

/-- An infinite ICT array in a fixed model. Each path is realized by
one tuple satisfying the whole partial type, including the negations
at every unselected position in every row. -/
def ICT (p : Set (L.Formula (Fin m))) (r : ℕ) (M : Type) [L.Structure M] : Prop :=
  ∃ (k : Fin r → ℕ) (φ : ∀ i, L.Formula (Fin m ⊕ Fin (k i)))
    (b : ∀ i, ℕ → Fin (k i) → M), ∀ f : Fin r → ℕ,
      ∃ x : Fin m → M, Realizes p x ∧ ∀ i j, Holds (φ i) x (b i j) ↔ f i = j

/-- One ultraproduct realizes all the paths. Every fixed column and
every chosen position are unchanged by truncation eventually. -/
theorem depth_iff_ict :
    Depth T p r ↔ ∃ N : T.ModelType.{0, 0, 0}, ICT p r N := by
  constructor
  · rintro ⟨a, ψ, h⟩
    choose N b hb using fun n => h (n+1)
    choose x hx hx' using hb
    let u := Ultrafilter.of (atTop : Filter ℕ)
    let cut (n j : ℕ) : Fin (n+1) := ⟨min j n, Nat.lt_succ_of_le (min_le_right j n)⟩
    refine ⟨Limit.model u N, a, ψ, fun i j => Limit.tuple u N (fun n => b n i (cut n j)), ?_⟩
    intro f
    refine ⟨Limit.tuple u N (fun n => x n (cut n ∘ f)), ?_, ?_⟩
    · intro γ hγ
      exact (Limit.realize u N γ _).mpr (Eventually.of_forall fun n => hx n _ γ hγ)
    intro i j
    rw [Limit.holds]
    refine (eventually_congr ?_).trans eventually_const
    apply Eventually.filter_mono (Ultrafilter.of_le _)
    filter_upwards [eventually_ge_atTop (f i), eventually_ge_atTop j] with n hn hj
    rw [hx', Fin.ext_iff]
    simp only [Function.comp_apply, cut, min_eq_left hn, min_eq_left hj]
  · rintro ⟨N, a, ψ, b, hb⟩
    refine ⟨a, ψ, fun n => ⟨N, fun i j => b i j.val, fun f => ?_⟩⟩
    obtain ⟨x, hx, he⟩ := hb (Fin.val ∘ f)
    exact ⟨x, hx, fun i j => (he i j.val).trans Fin.val_injective.eq_iff⟩

end

/-! ## Computing the invariants in a single sufficiently saturated model -/

section
variable {α β : Type} {m k : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {M : Type} [L.Structure M] {e t s : ℕ}
    {p : Set (L.Formula (Fin m))} {φ : L.Formula (Fin m ⊕ Fin k)}

variable {Ω : Type} [L.Structure Ω] [Nonempty Ω]

open Cardinal

theorem has_common_model (hc : T.IsComplete) :
    ∃ N : T.ModelType.{0, 0, 0}, RealizesLimits L ℕ N := by
  obtain ⟨Ω, st, hn, ⟨e⟩, hΩ⟩ := large_extension L hc.1.some ℕ
  have := (Same.map e id).model T
  exact ⟨Theory.ModelType.of T Ω, hΩ.sat⟩

/-- A tuple may be copied over countably many specified parameters.
The ultrafilter is on finite pieces of the complete type, with no size
restriction on the set of formulas. -/
theorem RealizesLimits.copy_over [Countable α] [Countable β] (hΩ : RealizesLimits L ℕ Ω)
    {a : α → M} {b : α → Ω} (h : Same L a b) (x : β → M) :
    ∃ y : β → Ω, Same L (Sum.elim a x) (Sum.elim b y) := by
  let I := {φ : L.Formula (α ⊕ β) // Test φ a x}
  have ht (s : Finset I) : ∃ y : β → Ω, ∀ i ∈ s, Test i.val b y := by
    let ψ := Formula.iInf fun i : ↥s => i.val.val
    have he : Test ψ a x := Formula.realize_iInf.mpr (fun i => i.val.property)
    obtain ⟨y, hy⟩ := h.obtain_test he
    exact ⟨y, fun i hi => Formula.realize_iInf.mp hy ⟨i, hi⟩⟩
  choose z hz using ht
  let u := Ultrafilter.of (atTop : Filter (Finset I))
  obtain ⟨y, hy⟩ := hΩ (mk_le_aleph0.trans (aleph0_le_mk _))
    (mk_le_aleph0.trans (aleph0_le_mk _)) b u z
  refine ⟨y, Same.of_pos (fun φ hφ => (hy φ).mpr ?_)⟩
  let i : I := ⟨φ, hφ⟩
  exact ((eventually_ge_atTop ({i} : Finset I)).filter_mono (Ultrafilter.of_le _)).mono
    fun s hs => hz s i (hs (mem_singleton_self _))

theorem RealizesLimits.copy [Countable β] [Nonempty M] [M ⊨ T] [Ω ⊨ T]
    (hΩ : RealizesLimits L ℕ Ω) (hc : T.IsComplete) (x : β → M) :
    ∃ y : β → Ω, Same L x y := by
  have h : Same L (Empty.elim : Empty → M) (Empty.elim : Empty → Ω) := Same.empty hc
  obtain ⟨y, hy⟩ := hΩ.copy_over h x
  exact ⟨y, hy.right⟩

theorem Same.transfer_object [Countable α] {a : α → M} {b : α → Ω}
    (h : Same L a b) (hΩ : RealizesLimits L ℕ Ω) {x : Fin m → M} (hx : Realizes p x) :
    ∃ y : Fin m → Ω, Realizes p y ∧
      ∀ (k : ℕ) (ψ : L.Formula (Fin m ⊕ Fin k)) (w : Fin k → α),
        Holds ψ x (a ∘ w) ↔ Holds ψ y (b ∘ w) := by
  obtain ⟨y, he⟩ := hΩ.copy_over h x
  refine ⟨y, fun ψ hψ => (he.right ψ).mp (hx ψ hψ), fun k ψ w => ?_⟩
  have e (A : Type) (t : α → A) (z : Fin m → A) :
      Sum.elim t z ∘ Sum.elim Sum.inr (Sum.inl ∘ w) = Sum.elim z (t ∘ w) := by
    funext i
    cases i <;> rfl
  simpa only [e, Holds] using he.comp (Sum.elim Sum.inr (Sum.inl ∘ w)) ψ

end

/-! ## From indexed samples to types over finite sets -/

section
variable {m n k : ℕ}

variable {L : Language.{0, 0}} {M : Type} [L.Structure M] {e t : ℕ} {p : Set (L.Formula (Fin m))}
    {φ : L.Formula (Fin m ⊕ Fin k)}

variable {Ω : Type} [L.Structure Ω] [Nonempty Ω]

/-- Complete assignments of signs to the instances over a finite set
B, restricted to p. We record the set of positive instances. -/
noncomputable def patterns (p : Set (L.Formula (Fin m)))
    (φ : L.Formula (Fin m ⊕ Fin k)) (B : Finset (Fin k → M)) :
    Finset (Finset (Fin k → M)) :=
  B.powerset.filter fun S => ∃ x : Fin m → M, Realizes p x ∧
    ∀ b ∈ B, b ∈ S ↔ Holds φ x b

variable {B S : Finset (Fin k → M)}

theorem mem_patterns : S ∈ patterns p φ B ↔ S ⊆ B ∧
    ∃ x : Fin m → M, Realizes p x ∧ ∀ b ∈ B, b ∈ S ↔ Holds φ x b := by
  simp only [patterns, mem_filter, mem_powerset]

/-- In a sufficiently saturated model this counts all possible types,
even if one allows a different elementary extension for each type. -/
theorem RealizesLimits.mem_patterns_iff (hΩ : RealizesLimits L ℕ Ω)
    {B S : Finset (Fin k → Ω)} :
    S ∈ patterns p φ B ↔ S ⊆ B ∧
      ∃ (N : Type) (_ : L.Structure N) (e : Ω ↪ₑ[L] N) (x : Fin m → N),
        Realizes p x ∧ ∀ b ∈ B, b ∈ S ↔ Holds φ x (e ∘ b) := by
  rw [mem_patterns]
  refine and_congr_right fun _ => ⟨?_, ?_⟩
  · rintro ⟨x, hx, h⟩
    exact ⟨Ω, inferInstance, ElementaryEmbedding.refl L Ω, x, hx, h⟩
  · rintro ⟨N, st, e, x, hx, h⟩
    let a : ↥B × Fin k → Ω := fun w => w.1.val w.2
    obtain ⟨y, hy, hy'⟩ := (Same.map e a).symm.transfer_object hΩ hx
    exact ⟨y, hy, fun b hb => (h b hb).trans (hy' k φ (Prod.mk ⟨b, hb⟩))⟩

theorem traces_le_patterns (p : Set (L.Formula (Fin m))) (φ : L.Formula (Fin m ⊕ Fin k))
    (b : Fin n → Fin k → M) :
    (traces p φ b).card ≤ (patterns p φ (univ.image b)).card := by
  let B := univ.image b
  let code (S : Finset (Fin k → M)) := univ.filter fun i => b i ∈ S
  refine le_trans (card_le_card (t := (patterns p φ B).image code) ?_) card_image_le
  intro u hu
  obtain ⟨x, hx, he⟩ := mem_traces.mp hu
  let S := B.filter fun v => Holds φ x v
  have hs (v) (hv : v ∈ B) : v ∈ S ↔ Holds φ x v := (mem_filter.trans (and_iff_right hv))
  refine mem_image.mpr ⟨S, mem_patterns.mpr ⟨filter_subset _ _, x, hx, hs⟩, ?_⟩
  ext i
  exact (mem_filter.trans (and_iff_right (mem_univ i))).trans
    ((hs _ (mem_image_of_mem _ (mem_univ i))).trans (he i).symm)

theorem patterns_le_traces (p : Set (L.Formula (Fin m))) (φ : L.Formula (Fin m ⊕ Fin k))
    (b : Fin n → Fin k → M) (hB : ∀ v ∈ B, ∃ i, b i = v) :
    (patterns p φ B).card ≤ (traces p φ b).card := by
  let restrict (u : Finset (Fin n)) := u.image b ∩ B
  refine le_trans (card_le_card (t := (traces p φ b).image restrict) ?_) card_image_le
  intro S hS
  obtain ⟨hs, x, hx, he⟩ := mem_patterns.mp hS
  let u := univ.filter fun i => Holds φ x (b i)
  have hu (i) : i ∈ u ↔ Holds φ x (b i) := mem_filter.trans (and_iff_right (mem_univ i))
  refine mem_image.mpr ⟨u, mem_traces.mpr ⟨x, hx, hu⟩, ?_⟩
  ext v
  simp only [restrict, mem_inter, mem_image]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, hv⟩
    exact (he _ hv).mpr ((hu i).mp hi)
  · intro hv
    obtain ⟨i, rfl⟩ := hB _ (hs hv)
    exact ⟨⟨i, (hu i).mpr ((he _ (hs hv)).mp hv), rfl⟩, hs hv⟩

end

/-! ## Transporting whole patterns and finite trace families to the common model -/

section
variable {m n k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {s : ℕ} {p : Set (L.Formula (Fin m))}
    {φ : L.Formula (Fin m ⊕ Fin k)}

variable {Ω : Type} [L.Structure Ω] [Nonempty Ω]

variable [Ω ⊨ T]

theorem RealizesLimits.depth_iff (hΩ : RealizesLimits L ℕ Ω) (hc : T.IsComplete) :
    Depth T p r ↔ ICT p r Ω := by
  rw [depth_iff_ict]
  refine ⟨?_, fun h => ⟨Theory.ModelType.of T Ω, h⟩⟩
  rintro ⟨N, a, ψ, B, hB⟩
  let J := Σ i : Fin r, ℕ × Fin (a i)
  let u (i : Fin r) (j : ℕ) (z : Fin (a i)) : J := ⟨i, j, z⟩
  let b : J → N := fun w => B w.1 w.2.1 w.2.2
  obtain ⟨c, he⟩ := hΩ.copy hc b
  refine ⟨a, ψ, fun i j => c ∘ u i j, fun f => ?_⟩
  obtain ⟨x, hx, h⟩ := hB f
  obtain ⟨y, hy, hy'⟩ := he.transfer_object hΩ hx
  exact ⟨y, hy, fun i j => (hy' _ (ψ i) (u i j)).symm.trans (h i j)⟩

theorem RealizesLimits.include_traces (hΩ : RealizesLimits L ℕ Ω) (hc : T.IsComplete)
    (N : T.ModelType.{0, 0, 0}) (p : Set (L.Formula (Fin m)))
    (φ : L.Formula (Fin m ⊕ Fin k)) (B : Fin n → Fin k → N) :
    ∃ C : Fin n → Fin k → Ω, traces p φ B ⊆ traces p φ C := by
  let b : Fin n × Fin k → N := fun w => B w.1 w.2
  obtain ⟨c, he⟩ := hΩ.copy hc b
  refine ⟨fun i j => c (i, j), fun s hs => ?_⟩
  obtain ⟨x, hx, h⟩ := mem_traces.mp hs
  obtain ⟨y, hy, hy'⟩ := he.transfer_object hΩ hx
  exact mem_traces.mpr ⟨y, hy, fun i => (h i).trans (hy' _ φ (Prod.mk i))⟩

/-- Uniformity over all models is equivalent to a bound in just one
model realizing limits over countable sets. The constant is unchanged. -/
theorem RealizesLimits.growth_iff (hΩ : RealizesLimits L ℕ Ω) (hc : T.IsComplete)
    {a : ℝ} :
    Growth T p φ a ↔
      ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n → ∀ b : Fin n → Fin k → Ω,
        ((traces p φ b).card : ℝ) ≤ C * (n : ℝ)^a := by
  constructor
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, fun n hn b => h n hn (Theory.ModelType.of T Ω) b⟩
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun n hn N b => ?_⟩
    obtain ⟨c, hs⟩ := hΩ.include_traces hc N p φ b
    exact (Nat.cast_le.mpr (card_le_card hs)).trans (h n hn c)

end

/-! ## Agreement with asymptotic counting over sets in one ambient model -/

section
variable {m n d k : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {p : Set (L.Formula (Fin m))}
    {φ : L.Formula (Fin m ⊕ Fin k)}

variable {Ω : Type} [L.Structure Ω] [Nonempty Ω]

open scoped ENNReal

/-- A polynomial bound for all sufficiently large n, over sets of at most
n parameters. The empty set and empty parameter tuples are allowed. -/
def TypeGrowth (p : Set (L.Formula (Fin m))) (φ : L.Formula (Fin m ⊕ Fin k))
    (Ω : Type) [L.Structure Ω] (a : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ᶠ n : ℕ in atTop, ∀ B : Finset (Fin k → Ω), B.card ≤ n →
    ((patterns p φ B).card : ℝ) ≤ C * (n:ℝ)^a

noncomputable def typeDensity (p : Set (L.Formula (Fin m)))
    (Ω : Type) [L.Structure Ω] : ℝ≥0∞ :=
  ⨆ (k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k)),
    ⨅ (a : ℝ) (_ : 0 ≤ a) (_ : TypeGrowth p φ Ω a), ENNReal.ofReal a

theorem cover_by_sample (B : Finset (Fin k → Ω)) (hB : B.card ≤ n) :
    ∃ b : Fin n → Fin k → Ω, ∀ v ∈ B, ∃ i, b i = v := by
  let i := Fin.castLE hB ∘ B.equivFin
  let d : Fin n → Fin k → Ω := fun _ _ => Classical.arbitrary Ω
  refine ⟨Function.extend i Subtype.val d, fun v hv => ⟨i ⟨v, hv⟩, ?_⟩⟩
  exact ((Fin.castLE_injective hB).comp B.equivFin.injective).extend_apply
    (Subtype.val : ↥B → _) d ⟨v, hv⟩

variable [Ω ⊨ T]

theorem RealizesLimits.typeGrowth_iff (hΩ : RealizesLimits L ℕ Ω) (hc : T.IsComplete)
    {a : ℝ} (ha : 0 ≤ a) : TypeGrowth p φ Ω a ↔ Growth T p φ a := by
  constructor
  · rintro ⟨C, _, h⟩
    obtain ⟨n₀, hs⟩ := eventually_atTop.1 h
    apply Growth.of_tail (C := C) ha n₀
    intro n hn _ N b
    obtain ⟨c, he⟩ := hΩ.include_traces hc N p φ b
    have h' : (univ.image c).card ≤ n := card_image_le.trans (by simp)
    exact (Nat.cast_le.mpr ((card_le_card he).trans (traces_le_patterns p φ c))).trans
      (hs n hn _ h')
  · intro h
    obtain ⟨C, hC, hb⟩ := (hΩ.growth_iff hc).mp h
    refine ⟨C, hC, ?_⟩
    filter_upwards [eventually_gt_atTop 0] with n hn B hB
    obtain ⟨b, hb'⟩ := cover_by_sample B hB
    exact (Nat.cast_le.mpr (patterns_le_traces p φ b hb')).trans (hb n hn b)

theorem RealizesLimits.typeDensity_eq (hΩ : RealizesLimits L ℕ Ω) (hc : T.IsComplete) :
    typeDensity p Ω = density T p := by
  unfold typeDensity density dualDensity
  refine iSup_congr fun k => iSup_congr fun ψ => iInf_congr fun a => iInf_congr fun ha => ?_
  rw [hΩ.typeGrowth_iff hc ha]

end

/-! ## Numerical rank and density in the usual single-model formulation -/

section
variable {m k r : ℕ}

variable {L : Language.{0, 0}} {T : L.Theory} {e : ℕ} {p : Set (L.Formula (Fin m))}
    {φ : L.Formula (Fin m ⊕ Fin k)}

variable {Ω : Type} [L.Structure Ω] [Nonempty Ω]

open scoped ENNReal

/-- A single formula attains the supremum at finite rank. This refers
to the supremum over formulas, independently of whether the infimum
of admissible growth exponents for that formula is attained. -/
theorem density_attained (hp : HasRank T p r) :
    ∃ (k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k)), dualDensity T p φ = (r : ℝ≥0∞) := by
  have hle (k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k)) : dualDensity T p φ ≤ (r : ℝ≥0∞) :=
    (dualDensity_le T p φ).trans_eq (density_of_rank hp)
  rcases r.eq_zero_or_pos with rfl | hr
  · exact ⟨0, ⊥, le_antisymm (hle _ _) (by simp)⟩
  obtain ⟨k, φ, hφ⟩ := positive_depth_witness hp.1 hr
  exact ⟨k, φ, le_antisymm (hle _ _) hφ⟩

/-- The numerical convention collapses all infinite ranks to infinity.
An inconsistent type has empty supremum, hence value zero. -/
theorem density_eq_depth_sup (T : L.Theory) (p : Set (L.Formula (Fin m))) :
    density T p = ⨆ r : ℕ, ⨆ _ : Depth T p r, (r : ℝ≥0∞) := by
  refine le_antisymm ?_ (iSup_le fun _ => iSup_le fun h => h.le_density)
  by_cases h : ∀ r, Depth T p r
  · rw [density_top_of_unbounded_depth h, ← ENNReal.iSup_natCast]
    exact iSup_mono fun r => le_iSup (fun _ : Depth T p r => (r : ℝ≥0∞)) (h r)
  have e := not_forall.mp h
  have he := Nat.find_spec e
  cases heq : Nat.find e with
  | zero =>
    rw [heq] at he
    rw [density_zero (fun hd => he (hd.mono (Nat.zero_le 1)))]
    exact bot_le
  | succ r =>
    rw [heq] at he
    have hd : Depth T p r := not_not.mp (Nat.find_min e (show r < Nat.find e by omega))
    rw [density_of_rank (show HasRank T p r from ⟨hd, he⟩)]
    exact le_iSup_of_le r (le_iSup (fun _ : Depth T p r => (r : ℝ≥0∞)) hd)

variable [Ω ⊨ T]

theorem RealizesLimits.density_eq_ict_sup (hΩ : RealizesLimits L ℕ Ω) (hc : T.IsComplete)
    (p : Set (L.Formula (Fin m))) :
    typeDensity p Ω = ⨆ r : ℕ, ⨆ _ : ICT p r Ω, (r : ℝ≥0∞) := by
  rw [hΩ.typeDensity_eq hc, density_eq_depth_sup]
  refine iSup_congr fun r => ?_
  rw [hΩ.depth_iff hc]

theorem RealizesLimits.density_of_ict (hΩ : RealizesLimits L ℕ Ω) (hc : T.IsComplete)
    (hp : ICT p r Ω) (hn : ¬ICT p (r+1) Ω) : typeDensity p Ω = (r : ℝ≥0∞) := by
  rw [hΩ.typeDensity_eq hc]
  exact density_of_rank ⟨(hΩ.depth_iff hc).mpr hp, mt (hΩ.depth_iff hc).mp hn⟩

end

end
end VC
