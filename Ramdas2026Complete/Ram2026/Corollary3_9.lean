/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Geometric characterization of power-one testing

[Ram26, Corollary 3.9]: the conditions of [Ram26, Theorem 3.1] hold exactly when the alternatives
are covered by countably many subfamilies whose block hulls, for some block length each, are at
positive total-variation distance from the hull of the null.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Geometric characterization of power-one testing** [Ram26, Corollary 3.9]: finite-block
certificates exist exactly when `𝒬` is a countable union of nonempty subfamilies `𝒜 m` with
`d_TV(𝒞_{n m}, 𝒟_{n m}(𝒜 m)) > 0` for some `n m ≥ 1` [Ram26, (3.3)]. -/
theorem corollary_3_9 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hPne : Pcal.Nonempty) (hQne : Qcal.Nonempty) :
    HasFiniteBlockCertificates Pcal Qcal ↔
      ∃ (A : ℕ → Set (Measure 𝓧)) (n : ℕ → ℕ), (∀ m, (A m).Nonempty ∧ A m ⊆ Qcal) ∧
        Qcal = ⋃ m, A m ∧ (∀ m, 1 ≤ n m) ∧
        ∀ m, 0 < hullTVDist (blockHull Pcal (n m)) (blockHull (A m) (n m)) := by
  sorry

end Ramdas2026Complete
