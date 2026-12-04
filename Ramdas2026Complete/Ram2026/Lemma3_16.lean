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

/-- The kernel centered at `Q` of a measurable kernel is measurable. -/
lemma measurable_centeredKernel {k : 𝓧 → 𝓧 → ℝ} {Q : Measure 𝓧} [SFinite Q]
    (hk : Measurable (Function.uncurry k)) :
    Measurable (Function.uncurry (centeredKernel k Q)) := by
  have h1 : Measurable fun x ↦ ∫ z, k x z ∂Q :=
    hk.stronglyMeasurable.integral_prod_right.measurable
  have h2 : Measurable fun y ↦ ∫ z, k z y ∂Q :=
    hk.stronglyMeasurable.integral_prod_left.measurable
  exact ((hk.sub (h1.comp measurable_fst)).sub (h2.comp measurable_snd)).add_const _

/-- The kernel centered at a probability measure of a kernel bounded by `C` is bounded by
`4 C`. -/
lemma abs_centeredKernel_le {k : 𝓧 → 𝓧 → ℝ} {Q : Measure 𝓧} [IsProbabilityMeasure Q] {C : ℝ}
    (hC : ∀ x y, |k x y| ≤ C) (x y : 𝓧) : |centeredKernel k Q x y| ≤ 4 * C := by
  have hb {μ : Measure 𝓧} [IsProbabilityMeasure μ] (f : 𝓧 → ℝ) (hf : ∀ z, |f z| ≤ C) :
      |∫ z, f z ∂μ| ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ)
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs (f z)).le.trans (hf z))
  have h3 : |∫ p, k p.1 p.2 ∂(Q.prod Q)| ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := Q.prod Q)
      (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).le.trans (hC p.1 p.2))
  have h1 := abs_le.1 (hb (μ := Q) (fun z ↦ k x z) fun z ↦ hC x z)
  have h2 := abs_le.1 (hb (μ := Q) (fun z ↦ k z y) fun z ↦ hC z y)
  have h0 := abs_le.1 (hC x y)
  have h3' := abs_le.1 h3
  rw [centeredKernel]
  exact abs_le.2 ⟨by linarith, by linarith⟩

/-- The kernel centered at a probability measure `Q` has mean zero under `Q²`. -/
lemma integral_centeredKernel_prod_self {k : 𝓧 → 𝓧 → ℝ} {Q : Measure 𝓧} [IsProbabilityMeasure Q]
    (hk : Measurable (Function.uncurry k)) (hkb : ∃ C, ∀ x y, |k x y| ≤ C) :
    ∫ p, centeredKernel k Q p.1 p.2 ∂(Q.prod Q) = 0 := by
  obtain ⟨C, hC⟩ := hkb
  have hki : Integrable (fun p : 𝓧 × 𝓧 ↦ k p.1 p.2) (Q.prod Q) :=
    Integrable.of_bound hk.aestronglyMeasurable C
      (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).le.trans (hC p.1 p.2))
  have hb {μ : Measure 𝓧} [IsProbabilityMeasure μ] (f : 𝓧 → ℝ) (hf : ∀ z, |f z| ≤ C) :
      |∫ z, f z ∂μ| ≤ C := by
    simpa using norm_integral_le_of_norm_le_const (μ := μ)
      (ae_of_all _ fun z ↦ (Real.norm_eq_abs (f z)).le.trans (hf z))
  have h1 : Measurable fun x ↦ ∫ z, k x z ∂Q :=
    hk.stronglyMeasurable.integral_prod_right.measurable
  have h2 : Measurable fun y ↦ ∫ z, k z y ∂Q :=
    hk.stronglyMeasurable.integral_prod_left.measurable
  have hi1 : Integrable (fun p : 𝓧 × 𝓧 ↦ ∫ z, k p.1 z ∂Q) (Q.prod Q) :=
    Integrable.of_bound (h1.comp measurable_fst).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).le.trans (hb _ fun z ↦ hC p.1 z))
  have hi2 : Integrable (fun p : 𝓧 × 𝓧 ↦ ∫ z, k z p.2 ∂Q) (Q.prod Q) :=
    Integrable.of_bound (h2.comp measurable_snd).aestronglyMeasurable C
      (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).le.trans (hb _ fun z ↦ hC z p.2))
  simp only [centeredKernel]
  rw [integral_add (f := fun p : 𝓧 × 𝓧 ↦ k p.1 p.2 - ∫ z, k p.1 z ∂Q - ∫ z, k z p.2 ∂Q)
    ((hki.sub hi1).sub hi2) (integrable_const _),
    integral_sub (f := fun p : 𝓧 × 𝓧 ↦ k p.1 p.2 - ∫ z, k p.1 z ∂Q) (hki.sub hi1) hi2,
    integral_sub hki hi1, integral_const, integral_fun_fst (fun x ↦ ∫ z, k x z ∂Q),
    integral_fun_snd (fun y ↦ ∫ z, k z y ∂Q), ← integral_prod _ hki, ← integral_prod_symm _ hki]
  simp

set_option linter.unusedVariables false in
/-- **A general two-observation kernel certificate** [Ram26, Lemma 3.16]: let `k` be bounded,
measurable, symmetric and positive definite, `Q` a probability measure and
`r_Q = inf_{P ∈ 𝒫} MMD_k(P, Q) > 0`. Then `h_Q(x, y) = r_Q² - k_Q(x, y)` has
`𝔼_{P²} h_Q ≤ 0` for every `P ∈ 𝒫` and `𝔼_{Q²} h_Q = r_Q² > 0`; it is continuous when `𝓧` is
metrizable and `k` continuous.

The proof uses neither the symmetry `hks` nor the positive definiteness `hkpd` of `k`: since
`r_Q > 0`, `r_Q ≤ MMD_k(P, Q)` already forces `MMD_k²(P, Q) ≥ r_Q²`. The statement keeps them, as
the paper does. -/
@[nolint unusedArguments]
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
  set r := sInf ((fun P ↦ √(mmdSq k P Q)) '' Pcal) with hr_def
  obtain ⟨C, hC⟩ := hkb
  have hexp (μ : Measure (𝓧 × 𝓧)) [IsProbabilityMeasure μ] :
      ∫ p, (r ^ 2 - centeredKernel k Q p.1 p.2) ∂μ =
        r ^ 2 - ∫ p, centeredKernel k Q p.1 p.2 ∂μ := by
    have hint : Integrable (fun p : 𝓧 × 𝓧 ↦ centeredKernel k Q p.1 p.2) μ :=
      Integrable.of_bound (measurable_centeredKernel hk).aestronglyMeasurable (4 * C)
        (ae_of_all _ fun p ↦ (Real.norm_eq_abs _).le.trans (abs_centeredKernel_le hC p.1 p.2))
    rw [integral_sub (integrable_const _) hint, integral_const, probReal_univ, one_smul]
  refine ⟨fun P hP' ↦ ?_, ?_, fun hkc ↦ ?_⟩
  · -- `0 < r_Q ≤ MMD_k(P, Q)` gives `r_Q² ≤ MMD_k²(P, Q) = 𝔼_{P²} k_Q`
    have := hP P hP'
    rw [hexp]
    have hle : r ≤ √(mmdSq k P Q) :=
      csInf_le ⟨0, by rintro _ ⟨P', -, rfl⟩; exact Real.sqrt_nonneg _⟩ ⟨P, hP', rfl⟩
    have hpos : 0 < mmdSq k P Q := Real.sqrt_pos.1 (hr.trans_le hle)
    have hsq : r ^ 2 ≤ mmdSq k P Q :=
      (pow_le_pow_left₀ hr.le hle 2).trans_eq (Real.sq_sqrt hpos.le)
    rw [mmdSq] at hsq
    linarith
  · rw [hexp, integral_centeredKernel_prod_self hk ⟨C, hC⟩, sub_zero]
  · -- the partial integrals of `k` are continuous, by dominated convergence
    have hg : Continuous fun x ↦ ∫ z, k x z ∂Q :=
      continuous_of_dominated (fun x ↦ (hk.comp measurable_prodMk_left).aestronglyMeasurable)
        (fun x ↦ ae_of_all _ fun z ↦ (Real.norm_eq_abs _).le.trans (hC x z))
        (integrable_const C)
        (ae_of_all _ fun z ↦ hkc.comp (continuous_id.prodMk continuous_const))
    have hg' : Continuous fun y ↦ ∫ z, k z y ∂Q :=
      continuous_of_dominated (fun y ↦ (hk.comp measurable_prodMk_right).aestronglyMeasurable)
        (fun y ↦ ae_of_all _ fun z ↦ (Real.norm_eq_abs _).le.trans (hC z y))
        (integrable_const C)
        (ae_of_all _ fun z ↦ hkc.comp (continuous_const.prodMk continuous_id))
    simp only [centeredKernel]
    exact continuous_const.sub
      (((hkc.sub (hg.comp continuous_fst)).sub (hg'.comp continuous_snd)).add continuous_const)

end Ramdas2026Complete
