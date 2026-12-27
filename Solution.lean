module

public import Endpoint

/-!
# VC-density and dp-rank

The two rank identities and the failure of the endpoint bound.
The estimates in VCdensity.DensityRank also apply to incomplete
theories and finite models.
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

namespace Endpoint
open Filter

/-- Numerical density of adjacency in a unary rank-one theory in which
adjacency fails the linear bound. -/
theorem equality {X : Type} [language.Structure X]
    (hr : HasRank (language.completeTheory X) (∅ : Set (language.Formula (Fin 1))) 1)
    (hn : ¬Growth (language.completeTheory X) ∅ adjacency 1) :
    dualDensity (language.completeTheory X) ∅ adjacency = 1 := by
  have hh := density_of_rank hr
  rw [Nat.cast_one] at hh
  refine le_antisymm ((dualDensity_le _ _ _).trans hh.le) (le_of_not_gt fun h => hn ?_)
  exact growth_of_dualDensity_lt (by rwa [ENNReal.ofReal_one]) zero_lt_one

/-- The endpoint proposition. The language and the formula are fixed for
all functions h. The graph and hence its complete theory can depend on h. -/
theorem sharp (h : ℕ → ℝ) (h₁ : ∀ n, 1 ≤ h n)
    (h₂ : ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, h n ≤ (n:ℝ)^ε) :
    ∃ (X : Type) (_ : language.Structure X),
      Infinite X ∧ Countable X ∧
      (∀ a : Fin 1 → X, ¬Holds adjacency a a) ∧
      (∀ a b : Fin 1 → X, Holds adjacency a b → Holds adjacency b a) ∧
      (language.completeTheory X).IsComplete ∧ OmegaStable (language.completeTheory X) ∧
      HasRank (language.completeTheory X) (∅ : Set (language.Formula (Fin 1))) 1 ∧
      dualDensity (language.completeTheory X) ∅ adjacency = 1 ∧
      ¬Growth (language.completeTheory X) ∅ adjacency 1 ∧
      Tendsto (fun n => (shatter X n:ℝ)/(n*h n)) atTop atTop := by
  obtain ⟨X, st, hi, hc, ha, hs, hT, hω, hr, hn, hl⟩ := construction h h₁ h₂
  exact ⟨X, st, hi, hc, ha, hs, hT, hω, hr, equality hr hn, hn, hl⟩

/-- Already at unary rank one the least integer exponent across all
formulas can be two, while the numerical VC-density is one. -/
theorem not_linear :
    ∃ T : language.Theory, T.IsComplete ∧ OmegaStable T ∧
      HasRank T (∅ : Set (language.Formula (Fin 1))) 1 ∧
      density T (∅ : Set (language.Formula (Fin 1))) = 1 ∧
      dualDensity T ∅ adjacency = 1 ∧ ¬Growth T ∅ adjacency 1 ∧
      IsLeast {d | IntegerBound T (∅ : Set (language.Formula (Fin 1))) d} 2 := by
  have h : ∀ ε : ℝ, 0 < ε → ∀ᶠ n : ℕ in atTop, (1:ℝ) ≤ (n:ℝ)^ε := by
    intro ε hε
    filter_upwards [eventually_ge_atTop (1:ℕ)] with n hn
    exact Real.one_le_rpow (by exact_mod_cast hn) hε.le
  obtain ⟨X, st, _, _, _, _, hc, hs, hr, he, hg, _⟩ := sharp (fun _ => 1) (fun _ => le_rfl) h
  refine ⟨_, hc, hs, hr, by simpa using density_of_rank hr, he, hg,?_⟩
  obtain ⟨d, hd, hk⟩ := least_integer_bound hr
  rcases hk with rfl|rfl
  · have hh : IntegerBound (language.completeTheory X) (∅ : Set (language.Formula (Fin 1))) 1 := hd.1
    exact (hg (by simpa using hh 1 adjacency)).elim
  · exact hd

end Endpoint

end
end VC
