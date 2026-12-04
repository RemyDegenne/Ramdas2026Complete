/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Sequential independence testing

[Ram26, Example 5.3]: with countable generating π-systems, the two-observation scores
`h_{j,k}(Z_1, Z_2) = (𝟙_{A_j}(X_1) - 𝟙_{A_j}(X_2)) (𝟙_{B_k}(Y_1) - 𝟙_{B_k}(Y_2)) / 2` have
expectation `Q(A_j × B_k) - Q_X(A_j) Q_Y(B_k)`, which separates every law that is not a product
from the null of product laws.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Sequential independence testing** [Ram26, Example 5.3]: let `A j` and `B k` be countable
π-systems generating the σ-algebras of `𝓧` and `𝓨` and containing the whole spaces. The score
`h_{j,k}` has expectation `R(A j × B k) - R_X(A j) R_Y(B k)` under `R²` for every probability
measure
`R` on `𝓧 × 𝓨`, and finite-block certificates exist for the null of the product laws against the
laws that are not products. -/
theorem example_5_3 {𝓨 : Type*} [MeasurableSpace 𝓨] {A : ℕ → Set 𝓧} {B : ℕ → Set 𝓨}
    (hA : IsPiSystem (Set.range A)) (hAgen : MeasurableSpace.generateFrom (Set.range A) =
      ‹MeasurableSpace 𝓧›) (hAuniv : Set.univ ∈ Set.range A)
    (hB : IsPiSystem (Set.range B)) (hBgen : MeasurableSpace.generateFrom (Set.range B) =
      ‹MeasurableSpace 𝓨›) (hBuniv : Set.univ ∈ Set.range B) :
    (∀ (R : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure R] (j k : ℕ),
      ∫ z, (1 / 2 : ℝ) * ((A j).indicator 1 (z 0).1 - (A j).indicator 1 (z 1).1) *
          ((B k).indicator 1 (z 0).2 - (B k).indicator 1 (z 1).2)
        ∂Measure.pi (fun _ : Fin 2 ↦ R) =
        (R (A j ×ˢ B k)).toReal - (R.map Prod.fst (A j)).toReal * (R.map Prod.snd (B k)).toReal) ∧
    HasFiniteBlockCertificates
      {R | ∃ (P : Measure 𝓧) (Q : Measure 𝓨), IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧
        R = P.prod Q}
      {R | IsProbabilityMeasure R ∧ R ≠ (R.map Prod.fst).prod (R.map Prod.snd)} := by
  sorry

end Ramdas2026Complete
