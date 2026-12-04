/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Products of measures over a one-element index type

Over an index type with exactly one element `i`, the product measure `Measure.pi fun _ ↦ μ` is the
law of a single coordinate: a function of `x i` has the same integral under it as under `μ`. This
is Mathlib's `MeasureTheory.measurePreserving_funUnique`, read at any element `i`.

## Main statements

* `MeasureTheory.integral_comp_apply_pi_of_unique`,
  `MeasureTheory.lintegral_comp_apply_pi_of_unique`: `∫ x, f (x i) ∂μ^ι = ∫ x, f x ∂μ`.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

variable {ι α : Type*} [Fintype ι] [Unique ι] {mα : MeasurableSpace α}

/-- Over a one-element index type, the integral of a function of the coordinate `i` under the
product measure `μ ^ ι` is its integral under `μ`. -/
lemma integral_comp_apply_pi_of_unique {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (μ : Measure α) (i : ι) (f : α → E) :
    ∫ x, f (x i) ∂Measure.pi (fun _ : ι ↦ μ) = ∫ x, f x ∂μ := by
  obtain rfl : i = default := Subsingleton.elim _ _
  obtain rfl : ‹Fintype ι› = Unique.fintype := Subsingleton.elim _ _
  exact (measurePreserving_funUnique μ ι).integral_comp' f

/-- Over a one-element index type, the lower integral of a function of the coordinate `i` under
the product measure `μ ^ ι` is its lower integral under `μ`. -/
lemma lintegral_comp_apply_pi_of_unique (μ : Measure α) (i : ι) (f : α → ℝ≥0∞) :
    ∫⁻ x, f (x i) ∂Measure.pi (fun _ : ι ↦ μ) = ∫⁻ x, f x ∂μ := by
  obtain rfl : i = default := Subsingleton.elim _ _
  obtain rfl : ‹Fintype ι› = Unique.fintype := Subsingleton.elim _ _
  exact (measurePreserving_funUnique μ ι).lintegral_comp_emb
    (MeasurableEquiv.measurableEmbedding _) f

end MeasureTheory
