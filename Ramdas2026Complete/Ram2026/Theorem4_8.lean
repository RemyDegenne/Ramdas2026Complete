/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Countable recovery and optimal change detection

[Ram26, Theorem 4.8]: when every alternative has a positive rate, countable rate recovery holds
exactly when some fixed-horizon ARL-valid family has delay at most `(1 + o(1)) log γ / Γ(Q)`, and
exactly when, for every `η > 0`, one e-detector with calibrated average run lengths has delay
`~ log γ / Γ(Q)` at every alternative.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Countable recovery and optimal change detection** [Ram26, Theorem 4.8]: if `Γ(Q) > 0` for
every `Q ∈ 𝒬`, the following are equivalent: countable rate recovery; a fixed-horizon ARL-valid
family with `limsup J_Q(T_γ) / log γ ≤ 1 / Γ(Q)` for every `Q ∈ 𝒬`; and, for every `η > 0`, one
e-detector whose threshold family is optionally ARL-valid with calibrated average run lengths and
has `J_Q(T_γ) / log γ → 1 / Γ(Q)` for every `Q ∈ 𝒬` [Ram26, (4.29)] (`1 / ∞ = 0`). -/
theorem theorem_4_8 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hpos : ∀ Q ∈ Qcal, 0 < bipolarRate Q Pcal) :
    List.TFAE [
      HasRateRecovery Pcal Qcal,
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ, (∀ γ : ℝ, 1 ≤ γ → IsFixedHorizonARLValid Pcal
          (ENNReal.ofReal γ) (T γ)) ∧
        ∀ Q ∈ Qcal, limsup (fun γ : ℝ ↦ lordenDelay Pcal Q (T γ) / ENNReal.ofReal
            (Real.log γ)) atTop ≤
          (bipolarRate Q Pcal).toENNReal⁻¹,
      ∀ η : ℝ, 0 < η → ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D (Filtration.piLT (X :=
          fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧ (∀ ω, D 0 ω = 0) ∧
        (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (hittingAfter D (Ici
            (ENNReal.ofReal γ)) 1)) ∧
        IsCalibratedARL Pcal η (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ∧
        ∀ Q ∈ Qcal, Tendsto (fun γ : ℝ ↦ lordenDelay Pcal Q (hittingAfter D (Ici
            (ENNReal.ofReal γ)) 1) / ENNReal.ofReal (Real.log γ)) atTop
          (nhds (bipolarRate Q Pcal).toENNReal⁻¹)] := by
  sorry

end Ramdas2026Complete
