/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Logarithmic expected sample size

[Ram26, Corollary 3.2]: under the conditions of [Ram26, Theorem 3.1], the level-`α` tests can be
chosen with `𝔼_{Q^∞} τ_α ≤ A_Q + B_Q log (1/α)` for every alternative `Q`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Logarithmic expected sample size** [Ram26, Corollary 3.2]: if finite-block certificates exist,
there are level-`α` sequential tests `τ α`, `α ∈ (0, 1)`, and for every `Q ∈ 𝒬` finite constants
`A, B` with `𝔼_{Q^∞} τ α ≤ A + B log (1/α)`; in particular they have power one. -/
theorem corollary_3_2 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (h : HasFiniteBlockCertificates Pcal Qcal) :
    ∃ τ : ℝ → (ℕ → 𝓧) → WithTop ℕ,
      (∀ α : ℝ, 0 < α → α < 1 →
        IsLevelStoppingTime (τ α) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)
            (ENNReal.ofReal α) ∧ ∀ ω, 1 ≤ τ α ω) ∧
      ∀ Q ∈ Qcal, ∃ A B : ℝ, ∀ α : ℝ, 0 < α → α < 1 →
        ∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
          ENNReal.ofReal (A + B * Real.log (1 / α)) := by
  sorry

end Ramdas2026Complete
