/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Power-one testing and i.i.d. change detectability

[Ram26, Theorem 4.6]: finite-block certificates exist exactly when, for every `η > 0`, an optionally
ARL-valid family with calibrated average run lengths has robust Lorden delay `O_Q(log γ)`, exactly
when some fixed-horizon ARL-valid family has delay `o(γ)`, exactly when some such family has delay
below `γ / 2` at one scale for every alternative; and then the families can be the threshold
families of one e-detector, with delays eventually below the average run length.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Power-one testing and i.i.d. change detectability** [Ram26, Theorem 4.6]: the following are
equivalent.
* (i) Finite-block certificates exist (the conditions of [Ram26, Theorem 3.1]).
* (ii) For some `B_Q` and every `η > 0`, an optionally ARL-valid family with calibrated average
  run lengths [Ram26, (4.7)] has `J_Q(T_γ) ≤ A_{Q,η} + B_Q log γ` for `γ ≥ 2` [Ram26, (4.8)].
* (iii) A fixed-horizon ARL-valid family has `J_Q(T_γ) / γ → 0` for every `Q ∈ 𝒬` [Ram26, (4.9)].
* (iv) A fixed-horizon ARL-valid family has, for every `Q ∈ 𝒬`, `J_Q(T_γ) < γ / 2` at some integer
  `γ ≥ 3` [Ram26, (4.10)]. -/
theorem theorem_4_6 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) :
    List.TFAE [
      HasFiniteBlockCertificates Pcal Qcal,
      ∃ B : Measure 𝓧 → ℝ, ∀ η : ℝ, 0 < η → ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
        (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (T γ)) ∧
            IsCalibratedARL Pcal η T ∧
        ∀ Q ∈ Qcal, ∃ A : ℝ, ∀ γ : ℝ, 2 ≤ γ →
          lordenDelay Pcal Q (T γ) ≤ ENNReal.ofReal (A + B Q * Real.log γ),
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ, (∀ γ : ℝ, 1 ≤ γ → IsFixedHorizonARLValid Pcal
          (ENNReal.ofReal γ) (T γ)) ∧
        ∀ Q ∈ Qcal, Tendsto (fun γ : ℝ ↦ lordenDelay Pcal Q (T γ) / ENNReal.ofReal γ) atTop
          (nhds 0),
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ, (∀ γ : ℝ, 1 ≤ γ → IsFixedHorizonARLValid Pcal
          (ENNReal.ofReal γ) (T γ)) ∧
        ∀ Q ∈ Qcal, ∃ γ : ℕ, 3 ≤ γ ∧ lordenDelay Pcal Q (T γ) < (γ : ℝ≥0∞) / 2] := by
  sorry

/-- **One common e-detector** [Ram26, Theorem 4.6]: if finite-block certificates exist, then for
every `η > 0` the family of (ii) can be the threshold family `T_γ = inf {t ≥ 1 | D_t ≥ γ}` of one
e-detector `D`, with finite null-law average run lengths and `J_Q(T_γ) < ARL_𝒫(T_γ)` for every
`Q ∈ 𝒬` and all large enough `γ`. -/
theorem theorem_4_6_detector {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal,
    IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
        (h : HasFiniteBlockCertificates Pcal Qcal) :
    ∃ B : Measure 𝓧 → ℝ, ∀ η : ℝ, 0 < η → ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D
        (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧ (∀ ω, D 0 ω = 0) ∧
      (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1)) ∧
      IsCalibratedARL Pcal η (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ∧
      (∀ γ : ℝ, 1 ≤ γ → ∀ P ∈ Pcal, ∫⁻ ω, ENat.toENNReal ((hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1) ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≠ ⊤) ∧
      ∀ Q ∈ Qcal, (∃ A : ℝ, ∀ γ : ℝ, 2 ≤ γ →
          lordenDelay Pcal Q (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ≤ ENNReal.ofReal
              (A + B Q * Real.log γ)) ∧
        ∀ᶠ γ in atTop, lordenDelay Pcal Q (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) <
            robustARL Pcal (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) := by
  sorry

end Ramdas2026Complete
