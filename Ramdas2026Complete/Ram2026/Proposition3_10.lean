/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Uniform sequential testability

[Ram26, Proposition 3.10]: one randomized test of `n` observations with a uniform power-size gap,
a positive distance between the block hulls, power-one tests with a uniform logarithmic bound on
the expected sample size, and a level-`α` test that stops uniformly fast under the alternatives,
are equivalent. The closing remark on exponential tails is not formalized.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Uniform sequential testability** [Ram26, Proposition 3.10]: for a nonempty null and nonempty
alternatives, the following are equivalent:
* (i) for some `n ≥ 1`, a randomized test `φ` has `inf_{Q ∈ 𝒬} 𝔼_{Q^n} φ > sup_{P ∈ 𝒫} 𝔼_{P^n} φ`;
* (ii) for some `n ≥ 1`, `d_TV(𝒞_n, 𝒟_n(𝒬)) > 0`;
* (iii) finite `A, B` and level-`α` power-one tests `τ_α` with
  `sup_{Q ∈ 𝒬} 𝔼_{Q^∞} τ_α ≤ A + B log (1/α)` for every `α ∈ (0, 1)`;
* (iv) for some `α ∈ (0, 1)`, a level-`α` test with `sup_{Q ∈ 𝒬} Q^∞(τ > k) → 0`. -/
theorem proposition_3_10 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hPne : Pcal.Nonempty) (hQne : Qcal.Nonempty) :
    List.TFAE [
      ∃ n : ℕ, 1 ≤ n ∧ ∃ φ : (Fin n → 𝓧) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
        testSize Pcal n φ < ⨅ Q ∈ Qcal, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal),
      ∃ n : ℕ, 1 ≤ n ∧ 0 < hullTVDist (blockHull Pcal n) (blockHull Qcal n),
      ∃ A B : ℝ, ∀ α : ℝ, 0 < α → α < 1 → ∃ τ : (ℕ → 𝓧) → WithTop ℕ,
        IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)
            (ENNReal.ofReal α) ∧ (∀ ω, 1 ≤ τ ω) ∧
        ∀ Q ∈ Qcal, ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
          ENNReal.ofReal (A + B * Real.log (1 / α)),
      ∃ α : ℝ≥0∞, 0 < α ∧ α < 1 ∧ ∃ τ : (ℕ → 𝓧) → WithTop ℕ,
        IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) α ∧ (∀ ω,
            1 ≤ τ ω) ∧
        Tendsto (fun k : ℕ ↦ ⨆ Q ∈ Qcal, Measure.infinitePi (fun _ : ℕ ↦ Q) {ω |
            (k : WithTop ℕ) < τ ω})
          atTop (nhds 0)] := by
  sorry

end Ramdas2026Complete
