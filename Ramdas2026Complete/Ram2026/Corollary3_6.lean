/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# A simple null

[Ram26, Corollary 3.6]: for a simple null `{P₀}`, power-one testing against `𝒬` is possible exactly
when countably many events separate every alternative from `P₀`, and one-observation scores then
suffice.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Complete characterization for a simple null** [Ram26, Corollary 3.6]: for a probability
measure `P₀`, the following are equivalent: the conditions of [Ram26, Theorem 3.1] for `{P₀}`;
countably many measurable sets `A j` such that every `Q ∈ 𝒬` has `Q (A j) ≠ P₀ (A j)` for some `j`;
and countably many one-observation scores `± (𝟙_{A j} - P₀ (A j))` such that every `Q ∈ 𝒬` gives
one of them positive expectation. -/
theorem corollary_3_6 {P₀ : Measure 𝓧} [IsProbabilityMeasure P₀] {Qcal : Set (Measure 𝓧)}
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) :
    List.TFAE [
      HasFiniteBlockCertificates {P₀} Qcal,
      ∃ A : ℕ → Set 𝓧, (∀ j, MeasurableSet (A j)) ∧ ∀ Q ∈ Qcal, ∃ j, Q (A j) ≠ P₀ (A j),
      ∃ (A : ℕ → Set 𝓧) (s : ℕ → ℝ), (∀ j, MeasurableSet (A j)) ∧ (∀ j, s j = 1 ∨ s j = -1) ∧
        ∀ Q ∈ Qcal, ∃ j, 0 < ∫ x, s j * ((A j).indicator 1 x - (P₀ (A j)).toReal) ∂Q] := by
  sorry

end Ramdas2026Complete
