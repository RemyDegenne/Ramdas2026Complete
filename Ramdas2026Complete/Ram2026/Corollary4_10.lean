/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Proposition3_25
public import Ramdas2026Complete.Ram2026.Theorem4_8
public import Ramdas2026Complete.ForLMLExplore.EValues.BipolarRate.WeakSemicontinuity

/-!
# Sufficient conditions for sharp detection benchmarks

[Ram26, Corollary 4.10]: for alternatives separable in total variation with positive rates, and on a
Polish space for alternatives where the KL projection is weakly lower semicontinuous and positive,
in particular outside a weakly compact null, one calibrated e-detector attains the sharp delay.

## Main statements

* `Ramdas2026Complete.corollary_4_10`: [Ram26, Corollary 4.10], for alternatives separable in
  total variation.
* `Ramdas2026Complete.corollary_4_10_klInf`: [Ram26, Corollary 4.10], at the KL projection.

## Implementation notes

Both follow from [Ram26, Proposition 3.25], which gives countable rate recovery (and `Γ = Φ` in
the second case), and from [Ram26, Theorem 4.8]. Outside a weakly compact null, `Φ` is positive
by `ProbabilityTheory.klInf_pos_of_isCompact`.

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
  have h := (theorem_4_8 hP hQ hpos).out 1 3
  exact h.1 (proposition_3_25_a hP hQ hsep) η hη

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
  -- `Γ = Φ` on `𝒬`, countable rate recovery and `Φ > 0` on `𝒬`
  have key : (∀ Q ∈ Qcal, bipolarRate Q Pcal = klInf Q Pcal) ∧ HasRateRecovery Pcal Qcal ∧
      ∀ Q ∈ Qcal, 0 < klInf Q Pcal := by
    rcases hcond with h | ⟨hcpt, hdisj⟩
    · obtain ⟨heq, hrec⟩ := proposition_3_25_b hP hQ fun Q hQm ↦ (h Q hQm).1
      exact ⟨heq, hrec, fun Q hQm ↦ (h ⟨Q, hQ Q hQm⟩ hQm).2⟩
    · obtain ⟨heq, hrec⟩ := proposition_3_25_compact hP hQ hcpt
      refine ⟨heq, hrec, fun Q hQm ↦ ?_⟩
      have := hQ Q hQm
      exact klInf_pos_of_isCompact hP hcpt (Set.disjoint_left.1 hdisj hQm)
  obtain ⟨heq, hrec, hpos⟩ := key
  have h := (theorem_4_8 hP hQ fun Q hQm ↦ (heq Q hQm).symm ▸ hpos Q hQm).out 1 3
  obtain ⟨D, hD, hD0, hvalid, hcal, hlim⟩ := h.1 hrec η hη
  refine ⟨D, hD, hD0, hvalid, hcal, fun Q hQm ↦ ?_⟩
  rw [← heq Q hQm]
  exact hlim Q hQm

end Ramdas2026Complete
