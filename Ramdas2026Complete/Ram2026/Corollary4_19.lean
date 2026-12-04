/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Sure certificates

[Ram26, Corollary 4.19]: certificates whose events have null probability zero yield calibrated
detectors whose delay is bounded uniformly in the scale at every alternative.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Sure certificates yield threshold-uniform delay** [Ram26, Corollary 4.19]: if countably many
events `B m` of `n m ≥ 1` observations have `π_{n m}(B m) = 0` and every `Q ∈ 𝒬` has
`Q^{n m}(B m) > 0` for some `m`, then for every `η > 0` an optionally ARL-valid calibrated family
has
`sup_{γ ≥ 2} J_Q(T_γ) < ∞` for every `Q ∈ 𝒬`. -/
theorem corollary_4_19 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) {n : ℕ → ℕ} {B : (m : ℕ) → Set (Fin (n m) → 𝓧)}
    (hn : ∀ m, 1 ≤ n m) (hB : ∀ m, MeasurableSet (B m)) (hnull : ∀ m, nullSize Pcal (n m) (B m) = 0)
    (halt : ∀ Q ∈ Qcal, ∃ m, 0 < Measure.pi (fun _ : Fin (n m) ↦ Q) (B m)) (η : ℝ) (hη : 0 < η) :
    ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ, (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal
        (ENNReal.ofReal γ) (T γ)) ∧ IsCalibratedARL Pcal η T ∧
      ∀ Q ∈ Qcal, ⨆ γ : ℝ, ⨆ (_ : 2 ≤ γ), lordenDelay Pcal Q (T γ) < ⊤ := by
  sorry

end Ramdas2026Complete
