/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Automatic assembly from continuous certificates

[Ram26, Proposition 3.15]: on a Polish space, if every alternative is separated by a bounded
continuous finite-block score, then finite-block certificates exist.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Automatic assembly from continuous certificates** [Ram26, Proposition 3.15]: on a Polish
space with its Borel σ-algebra, if every `Q ∈ 𝒬` has `n ≥ 1` and a bounded continuous `h` with
`sup_{P ∈ 𝒫} 𝔼_{P^n} h ≤ 0 < 𝔼_{Q^n} h`, then finite-block certificates exist. -/
theorem proposition_3_15 [TopologicalSpace 𝓧] [PolishSpace 𝓧] [BorelSpace 𝓧] {Pcal Qcal : Set
    (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (hcert : ∀ Q ∈ Qcal, ∃ n : ℕ, 1 ≤ n ∧ ∃ h : (Fin n → 𝓧) → ℝ, Continuous h ∧
      (∃ C, ∀ x, |h x| ≤ C) ∧ (∀ P ∈ Pcal, ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ P) ≤ 0) ∧
      0 < ∫ x, h x ∂Measure.pi (fun _ : Fin n ↦ Q)) :
    HasFiniteBlockCertificates Pcal Qcal := by
  sorry

end Ramdas2026Complete
