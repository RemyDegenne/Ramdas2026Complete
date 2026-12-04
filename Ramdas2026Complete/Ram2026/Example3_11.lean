/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Two observations can create testability

[Ram26, Example 3.11]: on `[0, 1]`, the point masses against the laws that are not point masses.
No randomized test of one observation separates any alternative, while the event that two
observations differ has null probability `0` and positive probability under every alternative;
the separation is not uniform.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Two observations can create testability** [Ram26, Example 3.11]: for the null of the point
masses on `[0, 1]` and the alternatives that are not point masses,
* every randomized test of one observation has `𝔼_Q φ ≤ size(φ)`;
* the event `B = {x₁ ≠ x₂}` of two observations has `π_2(B) = 0` and `Q²(B) > 0` for every
  alternative, so that finite-block certificates exist;
* `Q_ε²(B) = 2 ε (1 - ε)` for `Q_ε = (1 - ε) δ_0 + ε δ_1`: the separation is not uniform. -/
theorem example_3_11 :
    let Pcal : Set (Measure unitInterval) := Set.range fun x ↦ Measure.dirac x
    let Qcal : Set (Measure unitInterval) :=
      {Q | IsProbabilityMeasure Q ∧ ∀ x, Q ≠ Measure.dirac x}
    let B : Set (Fin 2 → unitInterval) := {x | x 0 ≠ x 1}
    (∀ φ : (Fin 1 → unitInterval) → ℝ, Measurable φ → (∀ x, φ x ∈ Icc (0 : ℝ) 1) →
      ∀ Q ∈ Qcal, ((∫ x, φ x ∂Measure.pi (fun _ : Fin 1 ↦ Q) : ℝ) : EReal) ≤ testSize Pcal 1 φ) ∧
    nullSize Pcal 2 B = 0 ∧ (∀ Q ∈ Qcal, 0 < Measure.pi (fun _ : Fin 2 ↦ Q) B) ∧
    HasFiniteBlockCertificates Pcal Qcal ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      Measure.pi (fun _ : Fin 2 ↦ (ENNReal.ofReal
          (1 - ε) • Measure.dirac 0 + ENNReal.ofReal ε • Measure.dirac 1)) B =
        ENNReal.ofReal (2 * ε * (1 - ε)) := by
  sorry

end Ramdas2026Complete
