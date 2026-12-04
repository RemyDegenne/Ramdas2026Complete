/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Testing at attainable rate profiles

[Ram26, Corollary 3.28]: a profile `0 < r ≤ Γ` is attainable exactly when level-`α` power-one tests
have `limsup 𝔼_Q τ_α / log (1/α) ≤ 1 / r(Q)` at every alternative, and the tests can then be the
threshold family of one e-process.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Testing at attainable rate profiles** [Ram26, Corollary 3.28]: for a profile with
`0 < r(Q) ≤ Γ(Q)` on `𝒬` (infinite values allowed), the following are equivalent: `r` is
attainable; some level-`α` sequential tests `τ α` have
`limsup_{α → 0} 𝔼_{Q^∞} τ α / log (1/α) ≤ 1 / r(Q)` for every `Q ∈ 𝒬`; and the threshold tests of
one e-process do. -/
theorem corollary_3_28 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) {r : Measure 𝓧 → EReal}
    (hr : ∀ Q ∈ Qcal, 0 < r Q ∧ r Q ≤ bipolarRate Q Pcal) :
    List.TFAE [
      IsAttainableProfile Pcal Qcal r,
      ∃ τ : ℝ → (ℕ → 𝓧) → WithTop ℕ, (∀ α : ℝ, 0 < α → α < 1 →
        IsLevelStoppingTime (τ α) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)
            (ENNReal.ofReal α)) ∧
        ∀ Q ∈ Qcal, limsup (fun α : ℝ ↦
          (∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / ENNReal.ofReal
              (Real.log (1 / α))) (nhdsWithin 0 (Ioi 0)) ≤
            (r Q).toENNReal⁻¹,
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧
        ∀ Q ∈ Qcal, limsup (fun α : ℝ ↦
          (∫⁻ ω, ENat.toENNReal (hittingAfter E (Ici
              (ENNReal.ofReal α)⁻¹) 1 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / ENNReal.ofReal
                  (Real.log (1 / α)))
            (nhdsWithin 0 (Ioi 0)) ≤ (r Q).toENNReal⁻¹] := by
  sorry

end Ramdas2026Complete
