/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Universal sequential goodness-of-fit

[Ram26, Example 5.1]: on a countably generated space, one-observation scores separate every
probability measure from a fixed `P₀`, so that one power-one sequential test, and one change
detector, work against every alternative `Q ≠ P₀`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Universal sequential goodness-of-fit** [Ram26, Example 5.1]: on a countably generated space,
finite-block certificates exist for the null `{P₀}` against all probability measures `Q ≠ P₀`. -/
theorem example_5_1 [MeasurableSpace.CountablyGenerated 𝓧] (P₀ : Measure 𝓧)
    [IsProbabilityMeasure P₀] :
    HasFiniteBlockCertificates {P₀} {Q | IsProbabilityMeasure Q ∧ Q ≠ P₀} := by
  sorry

end Ramdas2026Complete
