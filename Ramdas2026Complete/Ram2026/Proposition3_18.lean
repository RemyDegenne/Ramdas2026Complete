/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Degree two for weakly compact nulls

[Ram26, Proposition 3.18]: on a Polish space, every law outside a weakly compact null is separated
by a bounded continuous symmetric score of two observations; hence finite-block certificates, of
degree two, exist against every set of alternatives outside the null.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Degree two for weakly compact nulls** [Ram26, Proposition 3.18]: on a Polish space with its
Borel σ-algebra, for a weakly compact null `𝒫`, every probability measure `Q ∉ 𝒫` has a bounded
continuous symmetric `h` on pairs with `𝔼_{P²} h ≤ 0` for every `P ∈ 𝒫` and `𝔼_{Q²} h > 0`; and
finite-block certificates exist for every set of alternatives outside `𝒫`. -/
theorem proposition_3_18 [TopologicalSpace 𝓧] [PolishSpace 𝓧] [BorelSpace 𝓧]
    {Pcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hcpt : IsCompact {μ : ProbabilityMeasure 𝓧 | (μ : Measure 𝓧) ∈ Pcal}) :
    (∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q], Q ∉ Pcal →
      ∃ h : 𝓧 → 𝓧 → ℝ, Continuous (Function.uncurry h) ∧ (∃ C, ∀ x y, |h x y| ≤ C) ∧
        (∀ x y, h x y = h y x) ∧ (∀ P ∈ Pcal, ∫ p, h p.1 p.2 ∂(P.prod P) ≤ 0) ∧
        0 < ∫ p, h p.1 p.2 ∂(Q.prod Q)) ∧
    ∀ Qcal : Set (Measure 𝓧), (∀ Q ∈ Qcal, IsProbabilityMeasure Q) → Disjoint Qcal Pcal →
      HasFiniteBlockCertificates Pcal Qcal := by
  sorry

end Ramdas2026Complete
