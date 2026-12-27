module

public import VCdensity.Reduct
public import VCdensity.Selection.Object

/-!
# Equality at finite dp-rank

Given excess growth, `manyProducts_of_not_growth` finds independent products
in degree `r + 1`. Maximize the number of rows and use the matched samples
from `Peak.samples`. In a countable language `Samples.exclude` rules these out.
For the general case `Reduct.preserve` keeps the test and the upper rank bound.
-/

open FirstOrder FirstOrder.Language
open scoped ENNReal

namespace VC
@[expose] public section

variable {L : Language.{0, 0}} {T : L.Theory} {m k r : ℕ} {p : Set (L.Formula (Fin m))}

theorem countable_growth [Countable L.Symbols] (hr : ¬Depth T p (r + 1))
    (φ : L.Formula (Fin m ⊕ Fin k)) {ε : ℝ} (hε : 0 < ε) :
    Growth T p φ ((r : ℝ) + ε) := by
  by_contra h
  obtain ⟨a, ha, H⟩ := manyProducts_of_not_growth hr hε h
  obtain ⟨ψ, s, θ, ι, fi, hn, hp⟩ := H.peak ha hr
  obtain ⟨S⟩ := hp.samples hr
  exact S.exclude hr hp.total

/-- An upper bound on dp-rank suffices for all the uniform growth
estimates. We reduce the language separately for each formula. -/
theorem growth_of_rank (hr : ¬Depth T p (r + 1)) (φ : L.Formula (Fin m ⊕ Fin k))
    {ε : ℝ} (hε : 0 < ε) : Growth T p φ ((r : ℝ) + ε) := by
  obtain ⟨s, hc, ⟨ψ, rfl⟩, hs⟩ := Reduct.preserve hr φ
  have := Reduct.countable hc
  exact Reduct.lift_growth (Reduct.incl s) (countable_growth hs ψ hε)

/-- The numerical density is at most r precisely when an ICT pattern
of depth r + 1 is excluded. This also covers inconsistent types. -/
theorem density_le_nat_iff :
    density T p ≤ (r : ℝ≥0∞) ↔ ¬Depth T p (r + 1) := by
  refine ⟨fun h hd => ?_, fun hn => density_le_iff.mpr fun _ ψ _ hε => growth_of_rank hn ψ hε⟩
  exact (Nat.cast_lt.mpr (Nat.lt_succ_self r) : (r : ℝ≥0∞) < ↑(r + 1)).not_ge
    (hd.le_density.trans h)

/-- Equality holds even if the models range over all completions of T,
with the uniform finite-configuration conventions in the definitions. -/
theorem density_of_rank (hp : HasRank T p r) : density T p = (r : ℝ≥0∞) :=
  le_antisymm (density_le_nat_iff.mpr hp.2) hp.1.le_density

/-- Equality to a variable parameter supplies one row in an infinite model. -/
theorem depth_one_full (hi : ∃ N : T.ModelType.{0, 0, 0}, Infinite N) :
    Depth T (∅ : Set (L.Formula (Fin 1))) 1 := by
  obtain ⟨N, hN⟩ := hi
  let e := Infinite.natEmbedding N
  refine depth_one_of_injections fun n => ⟨N, fun i _ => e i.val, ?_, by simp [Realizes]⟩
  exact fun _ _ h => Fin.ext (e.injective (congrFun h 0))

/-- The density function in the dp-minimal case. -/
theorem density_dpMinimal (hi : ∃ N : T.ModelType.{0, 0, 0}, Infinite N)
    (hr : ¬Depth T (∅ : Set (L.Formula (Fin 1))) 2) (hm : 1 ≤ m) :
    density T (∅ : Set (L.Formula (Fin m))) = (m : ℝ≥0∞) := by
  have h : HasRank T (∅ : Set (L.Formula (Fin 1))) 1 := ⟨depth_one_full hi, hr⟩
  simpa only [Nat.mul_one] using density_of_rank (home_rank h m hm)

end
end VC
