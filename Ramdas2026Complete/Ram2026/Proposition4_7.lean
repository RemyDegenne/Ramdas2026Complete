/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# A finite-scale information lower bound

[Ram26, Proposition 4.7]: an alarm with fixed-time false-alarm bounds at scale `γ` and finite mean
`μ` under `Q^∞` has `Γ(Q) μ + H_geom(μ) ≥ log γ`; hence `J_Q(T_γ) / log γ` has `liminf ≥ 1 / Γ(Q)`
for every family with these bounds. Alarms with auxiliary randomization are not covered.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **A finite-scale information lower bound** [Ram26, Proposition 4.7, (4.23), (4.24)]: for
`γ ≥ 1` and an alarm `T` with `P^∞(T ≤ n) ≤ n / γ` for every `P ∈ 𝒫` and `n ≥ 1`, and `Q` with
`μ = 𝔼_{Q^∞} T < ∞` and `Γ(Q) < ∞`,
`Γ(Q) μ + μ log μ - (μ - 1) log (μ - 1) ≥ log γ`, and in particular `Γ(Q) μ + log μ + 1 ≥ log γ`. -/
theorem proposition_4_7 {Pcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    {γ : ℝ} (hγ : 1 ≤ γ)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsAlarmTime T)
    (hfix : ∀ n : ℕ, 1 ≤ n → ∀ P ∈ Pcal,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ)
    {Q : Measure 𝓧} [IsProbabilityMeasure Q]
    (hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ⊤)
        (hΓ : bipolarRate Q Pcal ≠ ⊤) :
    Real.log γ ≤ (bipolarRate Q Pcal).toReal * (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi
        (fun _ : ℕ ↦ Q)).toReal +
      ((∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal *
          Real.log (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal -
        ((∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal - 1) *
          Real.log ((∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal - 1)) ∧
    Real.log γ ≤ (bipolarRate Q Pcal).toReal * (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi
        (fun _ : ℕ ↦ Q)).toReal +
      Real.log (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal + 1 := by
  sorry

/-- **The sharp detection lower bound** [Ram26, Proposition 4.7, (4.25)]: every family with
`P^∞(T_γ ≤ n) ≤ n / γ` for every `P ∈ 𝒫`, `n ≥ 1` and `γ ≥ 1` has
`liminf_{γ → ∞} J_Q(T_γ) / log γ ≥ 1 / Γ(Q)` when `0 < Γ(Q) < ∞`. -/
theorem proposition_4_7_asymptotic {Pcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal,
    IsProbabilityMeasure P)
    {T : ℝ → (ℕ → 𝓧) → WithTop ℕ} (hT : ∀ γ : ℝ, 1 ≤ γ → IsAlarmTime (T γ))
    (hfix : ∀ γ : ℝ, 1 ≤ γ → ∀ n : ℕ, 1 ≤ n → ∀ P ∈ Pcal,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T γ ω ≤ n} ≤ n / ENNReal.ofReal γ)
    {Q : Measure 𝓧} [IsProbabilityMeasure Q] (hΓ0 : 0 < bipolarRate Q Pcal)
    (hΓ : bipolarRate Q Pcal < ⊤) :
    (bipolarRate Q Pcal).toENNReal⁻¹ ≤
      liminf (fun γ : ℝ ↦ lordenDelay Pcal Q (T γ) / ENNReal.ofReal (Real.log γ)) atTop := by
  sorry

end Ramdas2026Complete
