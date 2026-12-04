/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Uniform post-change classes

[Ram26, Corollary 4.15]: one randomized block test with a uniform power-size gap exists exactly when
calibrated optionally ARL-valid families have delay `O(log γ)` uniformly over the alternatives,
exactly when a fixed-horizon ARL-valid family has delay `o(γ)` uniformly; the family can then be the
threshold family of one e-detector, with delays below the average run length from a common
scale on.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Uniform post-change class** [Ram26, Corollary 4.15]: for a nonempty null and nonempty
alternatives, the following are equivalent: (i) for some `n ≥ 1`, a randomized test has
`inf_{Q ∈ 𝒬} 𝔼_{Q^n} φ > sup_{P ∈ 𝒫} 𝔼_{P^n} φ`; (ii) for every `η > 0`, an optionally ARL-valid
calibrated family has `sup_{Q ∈ 𝒬} J_Q(T_γ) ≤ C (1 + log γ)`; (iii) a fixed-horizon ARL-valid family
has `sup_{Q ∈ 𝒬} J_Q(T_γ) / γ → 0`. -/
theorem corollary_4_15 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hPne : Pcal.Nonempty) (hQne : Qcal.Nonempty) :
    List.TFAE [
      ∃ n : ℕ, 1 ≤ n ∧ ∃ φ : (Fin n → 𝓧) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
        testSize Pcal n φ < ⨅ Q ∈ Qcal, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal),
      ∀ η : ℝ, 0 < η → ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ, (∀ γ : ℝ, 1 ≤ γ →
          IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (T γ)) ∧ IsCalibratedARL Pcal η T ∧
        ∃ C : ℝ, ∀ γ : ℝ, 1 ≤ γ →
          ⨆ Q ∈ Qcal, lordenDelay Pcal Q (T γ) ≤ ENNReal.ofReal (C * (1 + Real.log γ)),
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ, (∀ γ : ℝ, 1 ≤ γ → IsFixedHorizonARLValid Pcal
          (ENNReal.ofReal γ) (T γ)) ∧
        Tendsto (fun γ : ℝ ↦ (⨆ Q ∈ Qcal, lordenDelay Pcal Q (T γ)) / ENNReal.ofReal γ) atTop
          (nhds 0)] := by
  sorry

/-- **One e-detector for a uniform class** [Ram26, Corollary 4.15]: under the conditions of
`corollary_4_15`, for every `η > 0` the family of (ii) can be the threshold family of one
e-detector,
with one common scale `γ₀` from which `J_Q(T_γ) < ARL_𝒫(T_γ)` for every `Q ∈ 𝒬`. -/
theorem corollary_4_15_detector {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal,
    IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hPne : Pcal.Nonempty)
        (hQne : Qcal.Nonempty)
    (h : ∃ n : ℕ, 1 ≤ n ∧ ∃ φ : (Fin n → 𝓧) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      testSize Pcal n φ < ⨅ Q ∈ Qcal, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal))
    (η : ℝ) (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
        (iidNull Pcal) ∧ (∀ ω, D 0 ω = 0) ∧
      (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1)) ∧
      IsCalibratedARL Pcal η (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ∧
      (∃ C : ℝ, ∀ γ : ℝ, 1 ≤ γ ->
        ⨆ Q ∈ Qcal, lordenDelay Pcal Q (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ≤
            ENNReal.ofReal (C * (1 + Real.log γ))) ∧
      ∃ γ₀ : ℝ, ∀ γ : ℝ, γ₀ ≤ γ → ∀ Q ∈ Qcal,
        lordenDelay Pcal Q (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) < robustARL Pcal
            (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) := by
  sorry

end Ramdas2026Complete
