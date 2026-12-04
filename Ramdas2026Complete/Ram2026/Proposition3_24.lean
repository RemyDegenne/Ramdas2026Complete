/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Sharp expected stopping times

[Ram26, Proposition 3.24]: a level-`α` test with finite expected sample size `L_Q` under `Q` has
`Γ(Q) L_Q ≥ log (1/α)`; under countable rate recovery, the threshold tests of one e-process have
`𝔼_Q τ_α ~ log (1/α) / Γ(Q)` at every alternative of positive rate; and conversely, tests attaining
this bound at every alternative give countable rate recovery.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **The information lower bound** [Ram26, Proposition 3.24, (3.17)]: a level-`α` sequential test
`τ` with `L_Q = 𝔼_{Q^∞} τ < ∞` has `Γ(Q) L_Q ≥ log (1/α)`. -/
theorem proposition_3_24 {Pcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)
        (ENNReal.ofReal α))
    {Q : Measure 𝓧} [IsProbabilityMeasure Q]
    (hL : ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ⊤) :
    ((Real.log (1 / α) : ℝ) : EReal) ≤
      bipolarRate Q Pcal * ((∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi
          (fun _ : ℕ ↦ Q) : ℝ≥0∞) : EReal) := by
  sorry

/-- **Sharp expected stopping times** [Ram26, Proposition 3.24, (3.18)]: under countable rate
recovery, some e-process `E` for `𝒫` has threshold tests `τ_α = inf {n ≥ 1 | E_n ≥ 1/α}` with
finite expectation and `𝔼_{Q^∞} τ_α / log (1/α) → 1 / Γ(Q)` as `α → 0`, for every `Q ∈ 𝒬` with
`Γ(Q) > 0` (`1 / ∞ = 0`). -/
theorem proposition_3_24_sharp {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal,
    IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
        (h : HasRateRecovery Pcal Qcal) :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧
      ∀ Q ∈ Qcal, 0 < bipolarRate Q Pcal →
        (∀ α : ℝ, 0 < α → α < 1 → ∫⁻ ω, ENat.toENNReal (hittingAfter E (Ici
            (ENNReal.ofReal α)⁻¹) 1 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ⊤) ∧
        Tendsto (fun α : ℝ ↦ (∫⁻ ω, ENat.toENNReal (hittingAfter E (Ici
            (ENNReal.ofReal α)⁻¹) 1 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / ENNReal.ofReal
                (Real.log (1 / α)))
          (nhdsWithin 0 (Ioi 0)) (nhds (bipolarRate Q Pcal).toENNReal⁻¹) := by
  sorry

/-- **The converse** [Ram26, Proposition 3.24]: if `Γ(Q) > 0` for every `Q ∈ 𝒬` and level-`α`
sequential tests `τ α` have `limsup_{α → 0} 𝔼_{Q^∞} τ α / log (1/α) ≤ 1 / Γ(Q)` for every
`Q ∈ 𝒬`, then countable rate recovery holds. -/
theorem proposition_3_24_converse {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal,
    IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hpos : ∀ Q ∈ Qcal, 0 <
        bipolarRate Q Pcal)
    {τ : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hτ : ∀ α : ℝ, 0 < α → α < 1 →
      IsLevelStoppingTime (τ α) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)
          (ENNReal.ofReal α))
    (hrate : ∀ Q ∈ Qcal, limsup (fun α : ℝ ↦
      (∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / ENNReal.ofReal
          (Real.log (1 / α))) (nhdsWithin 0 (Ioi 0)) ≤
        (bipolarRate Q Pcal).toENNReal⁻¹) :
    HasRateRecovery Pcal Qcal := by
  sorry

end Ramdas2026Complete
