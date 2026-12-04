/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Attainment of the raw KL projection

[Ram26, Corollary 3.26]: one e-process attains the KL projection `Φ(Q)` at every alternative,
almost surely and in expectation, exactly when `Γ = Φ` on the alternatives and countable rate
recovery holds.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Attainment of the raw KL projection** [Ram26, Corollary 3.26]: some e-process for `𝒫` has
`(1/n) log E_n → Φ(Q)` almost surely and `(1/n) 𝔼 log E_n → Φ(Q)` under every `Q ∈ 𝒬` exactly when
`Γ(Q) = Φ(Q)` throughout `𝒬` and countable rate recovery holds. -/
theorem corollary_3_26 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) :
    (∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧
      ∀ Q ∈ Qcal,
        (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun n : ℕ ↦ ENNReal.log (E n ω) /
            (n : EReal)) atTop
          (nhds (klInf Q Pcal))) ∧
        Tendsto (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (E n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) /
            (n : EReal)) atTop
          (nhds (klInf Q Pcal))) ↔
      (∀ Q ∈ Qcal, bipolarRate Q Pcal = klInf Q Pcal) ∧ HasRateRecovery Pcal Qcal := by
  sorry

end Ramdas2026Complete
