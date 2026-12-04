/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# One-sided mean changes

[Ram26, Example 4.14]: on `[0, 1]`, the laws with mean at most `m` against those with mean above
`m`. The one-observation score `x - m` separates every alternative; the bets `1 + λ (x - m)` have
log
drift at least `3 δ_Q² / 16`, giving calibrated detectors with delay `C_{Q,η} + C δ_Q⁻² log γ`, and
`C_η Δ⁻² (1 + log γ)` uniformly over the alternatives with mean at least `m + Δ`; no uniform bound
holds over all alternatives, since `Q_ε = (1 - ε) δ_m + ε δ_1` has `d_TV(Q_ε^n, δ_m^n) → 0`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **One-sided mean changes** [Ram26, Example 4.14]: for `m ∈ (0, 1)`, the null of the laws on
`[0, 1]` with mean at most `m` and the alternatives with mean `m + δ_Q > m`:
* finite-block certificates exist;
* `𝔼_Q log (1 + λ (x - m)) ≥ λ δ_Q - λ²` for `0 < λ ≤ 1/2`, and `≥ 3 δ_Q² / 16` for
  `δ_Q / 4 ≤ λ ≤ δ_Q / 2`;
* for a universal `C` and every `η > 0`, a calibrated optionally ARL-valid family has
  `J_Q(T_γ) ≤ C_{Q,η} + C δ_Q⁻² log γ` for `γ ≥ 2`;
* for every `η > 0` there is `C_η` such that for every `Δ ∈ (0, 1 - m]` a calibrated optionally
  ARL-valid family has `J_Q(T_γ) ≤ C_η Δ⁻² (1 + log γ)` for every alternative with mean at least
  `m + Δ`;
* `Q_ε = (1 - ε) δ_m + ε δ_1` is an alternative for `ε ∈ (0, 1]`, and
  `sup_A (Q_ε^n(A) - δ_m^n(A)) = 1 - (1 - ε)^n`. -/
theorem example_4_14 {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    let Pcal : Set (Measure unitInterval) :=
      {P | IsProbabilityMeasure P ∧ ∫ x, (x : ℝ) ∂P ≤ m}
    let Qcal : Set (Measure unitInterval) :=
      {Q | IsProbabilityMeasure Q ∧ m < ∫ x, (x : ℝ) ∂Q}
    HasFiniteBlockCertificates Pcal Qcal ∧
    (∀ Q ∈ Qcal, ∀ l : ℝ, 0 < l → l ≤ 1 / 2 →
      l * (∫ x, (x : ℝ) ∂Q - m) - l ^ 2 ≤ ∫ x, Real.log (1 + l * ((x : ℝ) - m)) ∂Q) ∧
    (∀ Q ∈ Qcal, ∀ l : ℝ, (∫ x, (x : ℝ) ∂Q - m) / 4 ≤ l → l ≤ (∫ x, (x : ℝ) ∂Q - m) / 2 →
      3 / 16 * (∫ x, (x : ℝ) ∂Q - m) ^ 2 ≤ ∫ x, Real.log (1 + l * ((x : ℝ) - m)) ∂Q) ∧
    (∃ C : ℝ, ∀ η : ℝ, 0 < η → ∃ T : ℝ → (ℕ → unitInterval) → WithTop ℕ,
      (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (T γ)) ∧
          IsCalibratedARL Pcal η T ∧ ∀ Q ∈ Qcal, ∃ A : ℝ, ∀ γ : ℝ, 2 ≤ γ →
        lordenDelay Pcal Q (T γ) ≤
          ENNReal.ofReal (A + C * ((∫ x, (x : ℝ) ∂Q - m) ^ 2)⁻¹ * Real.log γ)) ∧
    (∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 - m →
      ∃ T : ℝ → (ℕ → unitInterval) → WithTop ℕ, (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal
          (ENNReal.ofReal γ) (T γ)) ∧ IsCalibratedARL Pcal η T ∧
        ∀ γ : ℝ, 2 ≤ γ → ⨆ Q ∈ {Q : Measure unitInterval | IsProbabilityMeasure Q ∧
          m + Δ ≤ ∫ x, (x : ℝ) ∂Q}, lordenDelay Pcal Q (T γ) ≤
            ENNReal.ofReal (C * (Δ ^ 2)⁻¹ * (1 + Real.log γ))) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (ENNReal.ofReal (1 - ε) • Measure.dirac (⟨m, hm0.le, hm1.le⟩ : unitInterval) +
        ENNReal.ofReal ε • Measure.dirac 1) ∈ Qcal ∧
      ∀ n : ℕ, (⨆ A : Set (Fin n → unitInterval), ⨆ (_ : MeasurableSet A),
        Measure.pi (fun _ : Fin n ↦ ENNReal.ofReal (1 - ε) •
          Measure.dirac (⟨m, hm0.le, hm1.le⟩ : unitInterval) +
            ENNReal.ofReal ε • Measure.dirac 1) A -
        Measure.pi (fun _ : Fin n ↦ Measure.dirac (⟨m, hm0.le, hm1.le⟩ : unitInterval)) A) =
          ENNReal.ofReal (1 - (1 - ε) ^ n) := by
  sorry

end Ramdas2026Complete
