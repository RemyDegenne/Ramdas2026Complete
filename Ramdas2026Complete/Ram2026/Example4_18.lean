/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# A bare comparison with robust ARL can be vacuous

[Ram26, Example 4.18]: for the point masses on `[0, 1]`, the alarm at the first time two consecutive
observations differ never rings under the null, so its robust average run length is infinite, while
its robust Lorden delay is at most `2 / β_Q` under every alternative that is not a point mass.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **A bare comparison with robust ARL can be vacuous** [Ram26, Example 4.18]: for the null of the
point masses on `[0, 1]` and `T = inf {t ≥ 2 | X_t ≠ X_{t-1}}`, the robust average run length is
infinite, and every probability measure `Q` that is not a point mass has
`β_Q = Q²(X_1 ≠ X_2) > 0` and `J_Q(T) ≤ 2 / β_Q`. -/
theorem example_4_18 :
    let Pcal : Set (Measure unitInterval) := Set.range fun x ↦ Measure.dirac x
    let T : (ℕ → unitInterval) → WithTop ℕ :=
      hittingAfter (fun t ω ↦ (ω (t - 1), ω (t - 2))) {p | p.1 ≠ p.2} 2
    robustARL Pcal T = ⊤ ∧
    ∀ (Q : Measure unitInterval) [IsProbabilityMeasure Q], (∀ x, Q ≠ Measure.dirac x) →
      0 < (Q.prod Q) {p | p.1 ≠ p.2} ∧
        lordenDelay Pcal Q T ≤ 2 / (Q.prod Q) {p | p.1 ≠ p.2} := by
  sorry

end Ramdas2026Complete
