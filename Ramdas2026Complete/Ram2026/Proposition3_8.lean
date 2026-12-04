/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# The fixed-block minimax identity

[Ram26, Proposition 3.8]: the best uniform power-size gap of a randomized test of `n` observations
against a subfamily `𝒜` of alternatives is the total-variation distance between the weak-* closed
convex hulls of the block laws of the null and of `𝒜`, and that distance is attained.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **The fixed-block minimax identity** [Ram26, Proposition 3.8]: for a nonempty null and a
nonempty `𝒜 ⊆ 𝒬`,
`sup_{0 ≤ φ ≤ 1} (inf_{Q ∈ 𝒜} 𝔼_{Q^n} φ - sup_{P ∈ 𝒫} 𝔼_{P^n} φ) = d_TV(𝒞_n, 𝒟_n(𝒜))`, and the
infimum defining the distance is attained by a pair of the two hulls. -/
theorem proposition_3_8 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hPne : Pcal.Nonempty) {A : Set (Measure 𝓧)}
    (hA : A ⊆ Qcal) (hAne : A.Nonempty) (n : ℕ) :
    (⨆ φ : (Fin n → 𝓧) → ℝ, ⨆ (_ : Measurable φ ∧ ∀ x, φ x ∈ Icc (0 : ℝ) 1),
      (⨅ Q ∈ A, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal)) -
        testSize Pcal n φ) = hullTVDist (blockHull Pcal n) (blockHull A n) ∧
    ∃ μ ∈ blockHull Pcal n, ∃ ν ∈ blockHull A n,
      hullTVDist (blockHull Pcal n) (blockHull A n) =
        ⨆ f : (Fin n → 𝓧) → ℝ, ⨆ (_ : Measurable f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1),
          ((μ f - ν f : ℝ) : EReal) := by
  sorry

end Ramdas2026Complete
