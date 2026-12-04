/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.Analysis.InnerProductSpace.Orthonormal

/-!
# Pairwise independent events are asymptotically independent of every event

Let `E k` be pairwise independent events of a probability space, all of probability
`p ∈ (0, 1)`. The normalized centred indicators `(𝟙_{E k} - p) / √(p - p²)` are orthonormal in
`L²(μ)`, so Bessel's inequality makes the inner products
`⟪𝟙_A, 𝟙_{E k} - p⟫ = μ(A ∩ E k) - p μ(A)` square-summable, and they tend to `0`: every
measurable event `A` is asymptotically independent of the events `E k`.

## Main statements

* `ProbabilityTheory.tendsto_measureReal_inter_of_pairwise`: `μ(A ∩ E k) → p μ(A)`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory Filter Set
open scoped ENNReal Topology InnerProductSpace

namespace ProbabilityTheory

/-- **Pairwise independent events are asymptotically independent of every event**: if the
events `E k` have probability `p ∈ (0, 1)` and are pairwise independent, then
`μ(A ∩ E k) → p μ(A)` for every measurable `A`. The centred indicators of the `E k`, normalized,
are orthonormal in `L²(μ)`, and Bessel's inequality makes the coefficients of `1_A`
square-summable. This gives the setwise convergence `P_k^n → Q^n` in Example 4.21 of [Ram26]. -/
lemma tendsto_measureReal_inter_of_pairwise {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {E : ℕ → Set Ω} (hE : ∀ k, MeasurableSet (E k)) {p : ℝ}
    (hp0 : 0 < p) (hp1 : p < 1) (hp : ∀ k, μ.real (E k) = p)
    (hpair : ∀ j k, j ≠ k → μ.real (E j ∩ E k) = p ^ 2) {A : Set Ω} (hA : MeasurableSet A) :
    Tendsto (fun k ↦ μ.real (A ∩ E k)) atTop (𝓝 (p * μ.real A)) := by
  -- the centred indicators `(1_{E k} - p) / √(p - p²)` are orthonormal in `L²(μ)`
  set c : ℝ := (Real.sqrt (p - p ^ 2))⁻¹ with hc
  have hpp : 0 < p - p ^ 2 := by nlinarith
  have hc2 : c * c = (p - p ^ 2)⁻¹ := by
    rw [hc, ← mul_inv, Real.mul_self_sqrt hpp.le]
  let ind : (s : Set Ω) → MeasurableSet s → Lp ℝ 2 μ := fun s hs ↦
    indicatorConstLp 2 hs (measure_ne_top μ s) (1 : ℝ)
  have hinner : ∀ s t (hs : MeasurableSet s) (ht : MeasurableSet t),
      ⟪ind s hs, ind t ht⟫_ℝ = μ.real (s ∩ t) := fun s t hs ht ↦
    L2.real_inner_indicatorConstLp_one_indicatorConstLp_one hs ht
  let v : ℕ → Lp ℝ 2 μ := fun k ↦ c • (ind (E k) (hE k) - p • ind univ .univ)
  have hv : Orthonormal ℝ v := by
    refine orthonormal_iff_ite.2 fun i j ↦ ?_
    simp only [v, real_inner_smul_left, real_inner_smul_right, inner_sub_left, inner_sub_right,
      hinner, inter_univ, univ_inter, probReal_univ, hp]
    split_ifs with hij
    · subst hij
      rw [inter_self, hp]
      calc c * (c * (p - p * p) - p * (c * (p - p * 1))) = c * c * (p - p ^ 2) := by ring
        _ = 1 := by rw [hc2, inv_mul_cancel₀ hpp.ne']
    · rw [hpair i j hij]
      ring
  have hvA : ∀ k, ⟪v k, ind A hA⟫_ℝ = c * (μ.real (A ∩ E k) - p * μ.real A) := fun k ↦ by
    simp only [v, real_inner_smul_left, inner_sub_left, hinner, univ_inter, inter_comm (E k)]
  -- Bessel's inequality: the coefficients of `1_A` are square-summable, hence tend to `0`
  have h0 : Tendsto (fun k ↦ ⟪v k, ind A hA⟫_ℝ) atTop (𝓝 0) := by
    have h := ((hv.inner_products_summable (ind A hA)).tendsto_atTop_zero).sqrt
    simp only [Real.sqrt_zero, Real.sqrt_sq (norm_nonneg _)] at h
    exact tendsto_zero_iff_norm_tendsto_zero.2 h
  have h1 : Tendsto (fun k ↦ μ.real (A ∩ E k) - p * μ.real A) atTop (𝓝 0) := by
    have hcne : c ≠ 0 := inv_ne_zero (Real.sqrt_pos.2 hpp).ne'
    have := h0.const_mul c⁻¹
    simp only [hvA, mul_zero, ← mul_assoc, inv_mul_cancel₀ hcne, one_mul] at this
    exact this
  simpa using h1.add_const (p * μ.real A)

end ProbabilityTheory
