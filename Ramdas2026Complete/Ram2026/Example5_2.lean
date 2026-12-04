/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Sequential two-sample testing

[Ram26, Example 5.2]: for paired observations with law `P ⊗ Q` and a countable measure-determining
class, the scores `± (𝟙_{A_j}(x) - 𝟙_{A_j}(y))` separate every pair of unequal marginals from the
null of equal marginals.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Sequential two-sample testing** [Ram26, Example 5.2]: if countably many measurable sets
determine the probability measures on `𝓧`, finite-block certificates exist on `𝓧 × 𝓧` for the null
`{R ⊗ R}` against the alternatives `{P ⊗ Q | P ≠ Q}`. -/
theorem example_5_2 (hdet : ∃ A : ℕ → Set 𝓧, (∀ j, MeasurableSet (A j)) ∧
      ∀ P Q : Measure 𝓧, IsProbabilityMeasure P → IsProbabilityMeasure Q →
        (∀ j, P (A j) = Q (A j)) → P = Q) :
    HasFiniteBlockCertificates {R' | ∃ R : Measure 𝓧, IsProbabilityMeasure R ∧ R' = R.prod R}
      {R' | ∃ P Q : Measure 𝓧, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≠ Q ∧
        R' = P.prod Q} := by
  sorry

end Ramdas2026Complete
