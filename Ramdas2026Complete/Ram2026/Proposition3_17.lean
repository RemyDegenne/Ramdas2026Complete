/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Countable discrete sample spaces

[Ram26, Proposition 3.17]: on a countable discrete sample space, finite-block certificates exist
exactly when every alternative lies outside the `ℓ¹`-closure of the null, and bounded symmetric
two-observation scores then suffice.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Complete characterization on countable discrete sample spaces** [Ram26, Proposition 3.17]:
on a countable space with the discrete σ-algebra, finite-block certificates exist exactly when
every `Q ∈ 𝒬` is at positive `ℓ¹` distance `∑_x |P {x} - Q {x}|` from the null; and then countably
many bounded symmetric scores of two observations witness [Ram26, Theorem 3.1 (vi)]. -/
theorem proposition_3_17 [Countable 𝓧] [DiscreteMeasurableSpace 𝓧] {Pcal Qcal : Set
    (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal,
        IsProbabilityMeasure Q) :
    (HasFiniteBlockCertificates Pcal Qcal ↔
      ∀ Q ∈ Qcal, ∃ ε : ℝ, 0 < ε ∧ ∀ P ∈ Pcal, ε ≤ ∑' x, |(P {x}).toReal - (Q {x}).toReal|) ∧
    (HasFiniteBlockCertificates Pcal Qcal →
      ∃ h : ℕ → 𝓧 → 𝓧 → ℝ, (∀ m, Measurable (Function.uncurry (h m))) ∧
        (∀ m, ∃ C, ∀ x y, |h m x y| ≤ C) ∧ (∀ m x y, h m x y = h m y x) ∧
        (∀ m, ∀ P ∈ Pcal, ∫ p, h m p.1 p.2 ∂(P.prod P) ≤ 0) ∧
        ∀ Q ∈ Qcal, ∃ m, 0 < ∫ p, h m p.1 p.2 ∂(Q.prod Q)) := by
  sorry

end Ramdas2026Complete
