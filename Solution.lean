module

public import VCdensity

/-!
# VC-density and dp-rank

The two statements in Challenge.lean. The uniform estimates proved in
VCdensity.DensityRank also apply to incomplete theories and finite models.
-/

open FirstOrder FirstOrder.Language
open scoped ENNReal

namespace VC
@[expose] public section

/-- In a complete theory the supremal numerical dual VC-density on a
consistent partial type of finite dp-rank equals that rank. Consistency
is included in the positive depth witness even for r = 0. -/
theorem main (L : Language.{0,0}) (T : L.Theory) (_hT : T.IsComplete)
    (m : ℕ) (p : Set (L.Formula (Fin m))) (r : ℕ) (hr : HasRank T p r) :
    density T p = (r : ℝ≥0∞) := by
  exact density_of_rank hr

/-- The VC-density function of an infinite one-sorted theory of finite
unary dp-rank r is m ↦ m*r. -/
theorem home (L : Language.{0,0}) (T : L.Theory) (hT : T.IsComplete)
    (_hi : ∃ M : T.ModelType.{0,0,0}, Infinite M) (r : ℕ)
    (hr : HasRank T (∅ : Set (L.Formula (Fin 1))) r) (m : ℕ) (hm : 1 ≤ m) :
    density T (∅ : Set (L.Formula (Fin m))) = ((m*r : ℕ) : ℝ≥0∞) := by
  exact main L T hT m ∅ (m*r) (home_rank hr m hm)

end
end VC
