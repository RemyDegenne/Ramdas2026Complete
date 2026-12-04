/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# A two-observation kernel certificate

[Ram26, Lemma 3.16]: for a bounded measurable symmetric positive definite kernel `k`, an
alternative `Q` at positive maximum mean discrepancy `r_Q` from every law of the null has the
two-observation certificate `r_Q² - k_Q`, continuous when `k` is.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **A general two-observation kernel certificate** [Ram26, Lemma 3.16]: let `k` be bounded,
measurable, symmetric and positive definite, `Q` a probability measure and
`r_Q = inf_{P ∈ 𝒫} MMD_k(P, Q) > 0`. Then `h_Q(x, y) = r_Q² - k_Q(x, y)` has
`𝔼_{P²} h_Q ≤ 0` for every `P ∈ 𝒫` and `𝔼_{Q²} h_Q = r_Q² > 0`; it is continuous when `𝓧` is
metrizable and `k` continuous. -/
theorem lemma_3_16 {Pcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) {k : 𝓧 →
    𝓧 → ℝ}
    (hk : Measurable (Function.uncurry k)) (hkb : ∃ C, ∀ x y, |k x y| ≤ C)
    (hks : ∀ x y, k x y = k y x)
    (hkpd : ∀ (m : ℕ) (x : Fin m → 𝓧) (c : Fin m → ℝ), 0 ≤ ∑ i, ∑ j, c i * c j * k (x i) (x j))
    {Q : Measure 𝓧} [IsProbabilityMeasure Q]
    (hr : 0 < sInf ((fun P ↦ √(mmdSq k P Q)) '' Pcal)) :
    (∀ P ∈ Pcal, ∫ p, (sInf ((fun P ↦ √(mmdSq k P Q)) '' Pcal) ^ 2 -
      centeredKernel k Q p.1 p.2) ∂(P.prod P) ≤ 0) ∧
    ∫ p, (sInf ((fun P ↦ √(mmdSq k P Q)) '' Pcal) ^ 2 - centeredKernel k Q p.1 p.2) ∂(Q.prod Q) =
      sInf ((fun P ↦ √(mmdSq k P Q)) '' Pcal) ^ 2 ∧
    (∀ [TopologicalSpace 𝓧] [TopologicalSpace.MetrizableSpace 𝓧], Continuous (Function.uncurry k) →
      Continuous fun p : 𝓧 × 𝓧 ↦
        sInf ((fun P ↦ √(mmdSq k P Q)) '' Pcal) ^ 2 - centeredKernel k Q p.1 p.2) := by
  sorry

end Ramdas2026Complete
