module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.ModelTheory.Satisfiability

/-! # Partial types, finite ICT arrays and numerical VC-density -/

namespace VC
@[expose] public section

/-! ## Semantic definitions for partial types and finite ICT arrays -/

section
open FirstOrder FirstOrder.Language

variable {L : Language.{0,0}} {m k n : ℕ} {M : Type} [L.Structure M]

/-- The base is named in the language. All formulas of the partial type
must hold together, including when the partial type is infinite. -/
def Realizes (p : Set (L.Formula (Fin m))) (x : Fin m → M) : Prop :=
  ∀ φ ∈ p, φ.Realize x

/-- Evaluation of a partitioned formula on an object and a parameter. -/
def Holds (φ : L.Formula (Fin m ⊕ Fin k)) (x : Fin m → M) (b : Fin k → M) : Prop :=
  φ.Realize (Sum.elim x b)

/-- The family of distinct traces on the positions of a sample.
Repeated parameters are allowed. -/
noncomputable def traces (p : Set (L.Formula (Fin m))) (φ : L.Formula (Fin m ⊕ Fin k))
    (b : Fin n → Fin k → M) : Finset (Finset (Fin n)) := by
  classical
  exact Finset.univ.filter fun u =>
    ∃ x : Fin m → M, Realizes p x ∧ ∀ j, j ∈ u ↔ Holds φ x (b j)

/-- An ICT pattern of depth r. One formula per row is fixed for all
lengths. A single array must work for all choices at each length. -/
def Depth (T : L.Theory) (p : Set (L.Formula (Fin m))) (r : ℕ) : Prop :=
  ∃ (k : Fin r → ℕ) (φ : ∀ i, L.Formula (Fin m ⊕ Fin (k i))),
    ∀ n : ℕ, ∃ (M : T.ModelType.{0,0,0}) (b : ∀ i, Fin n → Fin (k i) → M),
      ∀ f : Fin r → Fin n, ∃ x : Fin m → M, Realizes p x ∧
        ∀ i j, Holds (φ i) x (b i j) ↔ f i = j

/-- Exact finite dp-rank by the ICT characterization. -/
def HasRank (T : L.Theory) (p : Set (L.Formula (Fin m))) (r : ℕ) : Prop :=
  Depth T p r ∧ ¬Depth T p (r+1)

end

/-! ## Numerical VC-density. All bounds are uniform in the model and sample -/

section
open FirstOrder FirstOrder.Language
open scoped ENNReal

variable {L : Language.{0,0}} {m k : ℕ}

/-- A single bound for the specified formula. Quantifying over positive
sample sizes gives the usual big-O condition, since there are at most
2^n truth vectors at each smaller size. -/
def Growth (T : L.Theory) (p : Set (L.Formula (Fin m)))
    (φ : L.Formula (Fin m ⊕ Fin k)) (e : ℝ) : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
    ∀ (M : T.ModelType.{0,0,0}) (b : Fin n → Fin k → M),
      ((traces p φ b).card : ℝ) ≤ C * (n : ℝ) ^ e

/-- Dual VC-density on p. The empty infimum is infinity.
The infimum need not be attained. -/
noncomputable def dualDensity (T : L.Theory) (p : Set (L.Formula (Fin m)))
    (φ : L.Formula (Fin m ⊕ Fin k)) : ℝ≥0∞ :=
  ⨅ (e : ℝ) (_ : 0 ≤ e) (_ : Growth T p φ e), ENNReal.ofReal e

/-- Supremum over all parameter arities and formulas, after taking
each formula's own infimum. -/
noncomputable def density (T : L.Theory) (p : Set (L.Formula (Fin m))) : ℝ≥0∞ :=
  ⨆ (k : ℕ) (φ : L.Formula (Fin m ⊕ Fin k)), dualDensity T p φ

end

end
end VC
