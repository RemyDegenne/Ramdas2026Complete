/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Sufficient conditions for sharp detection benchmarks

[Ram26, Corollary 4.10]: for alternatives separable in total variation with positive rates, and on a
Polish space for alternatives where the KL projection is weakly lower semicontinuous and positive,
in particular outside a weakly compact null, one calibrated e-detector attains the sharp delay.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Sharp detection for separable alternatives** [Ram26, Corollary 4.10]: if `𝒬` is separable in
total variation and `Γ(Q) > 0` on `𝒬`, then for every `η > 0` one calibrated e-detector attains
`J_Q(T_γ) / log γ → 1 / Γ(Q)` at every `Q ∈ 𝒬`. -/
theorem corollary_4_10 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hsep : IsTVSeparable Qcal)
    (hpos : ∀ Q ∈ Qcal, 0 < bipolarRate Q Pcal) (η : ℝ) (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
        (iidNull Pcal) ∧ (∀ ω, D 0 ω = 0) ∧
      (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1)) ∧
      IsCalibratedARL Pcal η (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ∧
      ∀ Q ∈ Qcal, Tendsto (fun γ : ℝ ↦ lordenDelay Pcal Q (hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1) / ENNReal.ofReal (Real.log γ)) atTop
        (nhds (bipolarRate Q Pcal).toENNReal⁻¹) := by
  sorry

/-- **Sharp detection at the KL projection** [Ram26, Corollary 4.10]: on a Polish space with its
Borel σ-algebra, if `Φ` is weakly lower semicontinuous and positive at every `Q ∈ 𝒬`, then for every
`η > 0` one calibrated e-detector attains `J_Q(T_γ) / log γ → 1 / Φ(Q)` at every `Q ∈ 𝒬`; this holds
in particular for every `𝒬` outside a weakly compact null. -/
theorem corollary_4_10_klInf [TopologicalSpace 𝓧] [PolishSpace 𝓧] [BorelSpace 𝓧]
    {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal,
        IsProbabilityMeasure Q)
    (hcond : (∀ Q : ProbabilityMeasure 𝓧, (Q : Measure 𝓧) ∈ Qcal →
        LowerSemicontinuousAt (fun μ : ProbabilityMeasure 𝓧 ↦ klInf (μ : Measure 𝓧) Pcal) Q ∧
          0 < klInf (Q : Measure 𝓧) Pcal) ∨
      (IsCompact {μ : ProbabilityMeasure 𝓧 | (μ : Measure 𝓧) ∈ Pcal} ∧ Disjoint Qcal Pcal))
    (η : ℝ) (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
        (iidNull Pcal) ∧ (∀ ω, D 0 ω = 0) ∧
      (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1)) ∧
      IsCalibratedARL Pcal η (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ∧
      ∀ Q ∈ Qcal, Tendsto (fun γ : ℝ ↦ lordenDelay Pcal Q (hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1) / ENNReal.ofReal (Real.log γ)) atTop
        (nhds (klInf Q Pcal).toENNReal⁻¹) := by
  sorry

end Ramdas2026Complete
