/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Example5_2

/-!
# Sequential independence testing

[Ram26, Example 5.3]: with countable generating π-systems, the two-observation scores
`h_{j,k}(Z_1, Z_2) = (𝟙_{A_j}(X_1) - 𝟙_{A_j}(X_2)) (𝟙_{B_k}(Y_1) - 𝟙_{B_k}(Y_2)) / 2` have
expectation `Q(A_j × B_k) - Q_X(A_j) Q_Y(B_k)`, which separates every law that is not a product
from the null of product laws.

The expectation is computed on `R ⊗ R` by expanding the product: the two diagonal terms give
`R(A × B)` each and the two cross terms `R_X(A) R_Y(B)` each. It vanishes for product laws. If it
vanished for every `j, k` at some `R`, then `R` and `R_X ⊗ R_Y` would agree on the π-system of the
rectangles `A_j × B_k`, which generates the product σ-algebra, so `R` would be a product.

## Main statements

* `integral_independenceScore`: the expectation of the score `h_{j,k}` [Ram26, Example 5.3].
* `example_5_3`: [Ram26, Example 5.3].

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **The expectation of the independence score** [Ram26, Example 5.3]: for a probability measure
`R` on `𝓧 × 𝓨` and measurable `A`, `B`, the score
`(𝟙_A(X_1) - 𝟙_A(X_2)) (𝟙_B(Y_1) - 𝟙_B(Y_2)) / 2` of two observations has expectation
`R(A × B) - R_X(A) R_Y(B)` under `R²`. -/
lemma integral_independenceScore {𝓨 : Type*} [MeasurableSpace 𝓨] (R : Measure (𝓧 × 𝓨))
    [IsProbabilityMeasure R] {A : Set 𝓧} {B : Set 𝓨} (hA : MeasurableSet A)
    (hB : MeasurableSet B) :
    ∫ z, (1 / 2 : ℝ) * (A.indicator 1 (z 0).1 - A.indicator 1 (z 1).1) *
        (B.indicator 1 (z 0).2 - B.indicator 1 (z 1).2) ∂Measure.pi (fun _ : Fin 2 ↦ R) =
      (R (A ×ˢ B)).toReal - (R.map Prod.fst A).toReal * (R.map Prod.snd B).toReal := by
  set a : 𝓧 × 𝓨 → ℝ := fun w ↦ A.indicator 1 w.1
  set b : 𝓧 × 𝓨 → ℝ := fun w ↦ B.indicator 1 w.2
  have ha : Integrable a R := (integrable_const (1 : ℝ)).indicator (measurable_fst hA)
  have hb : Integrable b R := (integrable_const (1 : ℝ)).indicator (measurable_snd hB)
  have hab : Integrable (fun w ↦ a w * b w) R := by
    refine Integrable.of_bound ?_ 1 (ae_of_all _ fun w ↦ ?_)
    · exact (ha.aestronglyMeasurable.mul hb.aestronglyMeasurable)
    · simp only [a, b, indicator]; split_ifs <;> simp
  have h_eq : (fun p : (𝓧 × 𝓨) × (𝓧 × 𝓨) ↦ (1 / 2 : ℝ) * (a p.1 - a p.2) * (b p.1 - b p.2)) =
      fun p ↦ (1 / 2 : ℝ) *
        ((a p.1 * b p.1 + a p.2 * b p.2) - (a p.1 * b p.2 + b p.1 * a p.2)) := by
    ext p; ring
  refine ((measurePreserving_finTwoArrow R).integral_comp'
    (fun p ↦ (1 / 2 : ℝ) * (a p.1 - a p.2) * (b p.1 - b p.2))).trans ?_
  rw [h_eq, integral_const_mul, integral_sub, integral_add, integral_add,
    integral_fun_fst (f := fun w ↦ a w * b w), integral_fun_snd (f := fun w ↦ a w * b w),
    integral_prod_mul a b, integral_prod_mul b a]
  · have h1 : ∫ w, a w * b w ∂R = (R (A ×ˢ B)).toReal := by
      have : (fun w ↦ a w * b w) = (A ×ˢ B).indicator 1 := by
        ext w; simp only [a, b, ← Set.indicator_prod_one]
      rw [this, integral_indicator_one (hA.prod hB), measureReal_def]
    have h2 : ∫ w, a w ∂R = (R.map Prod.fst A).toReal := by
      rw [Measure.map_apply measurable_fst hA]
      exact integral_indicator_one (measurable_fst hA)
    have h3 : ∫ w, b w ∂R = (R.map Prod.snd B).toReal := by
      rw [Measure.map_apply measurable_snd hB]
      exact integral_indicator_one (measurable_snd hB)
    simp only [probReal_univ, one_smul, h1, h2, h3]
    ring
  · exact ha.mul_prod hb
  · exact hb.mul_prod ha
  · exact hab.comp_fst R
  · exact hab.comp_snd R
  · exact (hab.comp_fst R).add (hab.comp_snd R)
  · exact (ha.mul_prod hb).add (hb.mul_prod ha)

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
  have hAm (j : ℕ) : MeasurableSet (A j) := by
    rw [← hAgen]; exact MeasurableSpace.measurableSet_generateFrom (mem_range_self j)
  have hBm (k : ℕ) : MeasurableSet (B k) := by
    rw [← hBgen]; exact MeasurableSpace.measurableSet_generateFrom (mem_range_self k)
  have key (R : Measure (𝓧 × 𝓨)) [IsProbabilityMeasure R] (j k : ℕ) :=
    integral_independenceScore R (hAm j) (hBm k)
  refine ⟨fun R _ j k ↦ key R j k, ?_⟩
  refine hasFiniteBlockCertificates_of_integral_ne_zero ?_ ?_ (n := fun _ ↦ 2) (fun _ ↦ by norm_num)
    (h := fun m z ↦ (1 / 2 : ℝ) * ((A m.unpair.1).indicator 1 (z 0).1 -
      (A m.unpair.1).indicator 1 (z 1).1) * ((B m.unpair.2).indicator 1 (z 0).2 -
      (B m.unpair.2).indicator 1 (z 1).2)) (fun m ↦ ?_) (fun m ↦ ⟨1, fun z ↦ ?_⟩) ?_ ?_
  · rintro _ ⟨P, Q, hP, hQ, rfl⟩; infer_instance
  · exact fun R hR ↦ hR.1
  · fun_prop (disch := measurability)
  · simp only [indicator, Pi.one_apply]
    split_ifs <;> norm_num
  · rintro m _ ⟨P, Q, hP, hQ, rfl⟩
    rw [key]
    simp [Measure.prod_prod, ENNReal.toReal_mul]
  · rintro R ⟨hR, hne⟩
    by_contra! h
    refine hne (ext_of_generate_finite (image2 (· ×ˢ ·) (range A) (range B))
      (generateFrom_eq_prod hAgen hBgen ⟨fun _ ↦ univ, fun _ ↦ hAuniv, iUnion_const _⟩
        ⟨fun _ ↦ univ, fun _ ↦ hBuniv, iUnion_const _⟩).symm (hA.prod hB) ?_ (by simp))
    rintro _ ⟨_, ⟨j, rfl⟩, _, ⟨k, rfl⟩, rfl⟩
    have := h (Nat.pair j k)
    simp only [Nat.unpair_pair] at this
    rw [key, sub_eq_zero, ← ENNReal.toReal_mul, ENNReal.toReal_eq_toReal_iff'
      (measure_ne_top _ _) (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))] at this
    rw [this, Measure.prod_prod]

end Ramdas2026Complete
