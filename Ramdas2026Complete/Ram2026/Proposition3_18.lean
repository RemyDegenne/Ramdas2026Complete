/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Proposition3_15
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Degree two for weakly compact nulls

[Ram26, Proposition 3.18]: on a Polish space, every law outside a weakly compact null is separated
by a bounded continuous symmetric score of two observations; hence finite-block certificates, of
degree two, exist against every set of alternatives outside the null.

The score is not built from a characteristic kernel, as in the paper, but from finitely many
bounded continuous functions: each law of the null differs from `Q` on some bounded continuous
`f`, which keeps differing on a weak neighbourhood; compactness gives finitely many `f`, and
`c - ∑_f (f x - 𝔼_Q f) (f y - 𝔼_Q f)` has mean `c - ∑_f (𝔼_P f - 𝔼_Q f)²` under `P²`, for `c > 0`
the minimum of the sum over the null. The second claim is then Proposition 3.15 of [Ram26].

## Main statements

* `Ramdas2026Complete.exists_certificate_two_of_isCompact`: [Ram26, Proposition 3.18], the
  degree-two certificate, on any pseudo-metrizable Borel space.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **A continuous degree-two certificate against a weakly compact null** [Ram26, Proposition 3.18]:
on a pseudo-metrizable space with its Borel σ-algebra, every probability measure `Q` outside a
weakly compact null `𝒫` of probability measures has a bounded continuous symmetric score `h` of two
observations with `𝔼_{P²} h ≤ 0` for every `P ∈ 𝒫` and `𝔼_{Q²} h > 0`. -/
lemma exists_certificate_two_of_isCompact [TopologicalSpace 𝓧]
    [TopologicalSpace.PseudoMetrizableSpace 𝓧] [BorelSpace 𝓧] {Pcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hcpt : IsCompact {μ : ProbabilityMeasure 𝓧 | (μ : Measure 𝓧) ∈ Pcal})
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] (hQ : Q ∉ Pcal) :
    ∃ h : 𝓧 → 𝓧 → ℝ, Continuous (Function.uncurry h) ∧ (∃ C, ∀ x y, |h x y| ≤ C) ∧
      (∀ x y, h x y = h y x) ∧ (∀ P ∈ Pcal, ∫ p, h p.1 p.2 ∂(P.prod P) ≤ 0) ∧
      0 < ∫ p, h p.1 p.2 ∂(Q.prod Q) := by
  set K := {μ : ProbabilityMeasure 𝓧 | (μ : Measure 𝓧) ∈ Pcal}
  -- every law of the null differs from `Q` on a bounded continuous function, on a weak
  -- neighbourhood
  let V : BoundedContinuousFunction 𝓧 ℝ → Set (ProbabilityMeasure 𝓧) :=
    fun f ↦ {μ | ∫ x, f x ∂(μ : Measure 𝓧) ≠ ∫ x, f x ∂Q}
  have hVo (f : BoundedContinuousFunction 𝓧 ℝ) : IsOpen (V f) :=
    isOpen_ne_fun (ProbabilityMeasure.continuous_integral_boundedContinuousFunction f)
      continuous_const
  have hKV : K ⊆ ⋃ f, V f := by
    intro μ hμ
    by_contra hcon
    simp only [mem_iUnion, not_exists, V, mem_ofPred_eq, not_not] at hcon
    exact hQ (ext_of_forall_integral_eq_of_IsFiniteMeasure hcon ▸ hμ)
  -- finitely many of them suffice, by compactness
  obtain ⟨t, ht⟩ := hcpt.elim_finite_subcover V hVo hKV
  let S : ProbabilityMeasure 𝓧 → ℝ :=
    fun μ ↦ ∑ f ∈ t, (∫ x, f x ∂(μ : Measure 𝓧) - ∫ x, f x ∂Q) ^ 2
  have hS : Continuous S := continuous_finsetSum _ fun f _ ↦
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction f).sub
      continuous_const).pow 2
  have hSpos (μ : ProbabilityMeasure 𝓧) (hμ : μ ∈ K) : 0 < S μ := by
    obtain ⟨f, hf, hμf⟩ := mem_iUnion₂.1 (ht hμ)
    have hne := sub_ne_zero.2 hμf
    exact Finset.sum_pos' (fun g _ ↦ sq_nonneg _) ⟨f, hf, by positivity⟩
  -- a positive lower bound of the sum on the compact null
  obtain ⟨c, hc, hcS⟩ : ∃ c : ℝ, 0 < c ∧ ∀ μ ∈ K, c ≤ S μ := by
    rcases K.eq_empty_or_nonempty with hK | hK
    · exact ⟨1, one_pos, by simp [hK]⟩
    · obtain ⟨μ₀, hμ₀, hmin⟩ := hcpt.exists_isMinOn hK hS.continuousOn
      exact ⟨S μ₀, hSpos μ₀ hμ₀, fun μ hμ ↦ hmin hμ⟩
  -- the score and its mean under `R²`
  have hint (R : Measure 𝓧) [IsProbabilityMeasure R] :
      ∫ p, (c - ∑ f ∈ t, (f p.1 - ∫ z, f z ∂Q) * (f p.2 - ∫ z, f z ∂Q)) ∂(R.prod R) =
        c - ∑ f ∈ t, (∫ x, f x ∂R - ∫ x, f x ∂Q) ^ 2 := by
    have hg (f : BoundedContinuousFunction 𝓧 ℝ) : Integrable (fun x ↦ f x - ∫ z, f z ∂Q) R :=
      (f.integrable R).sub (integrable_const _)
    have hg' (f : BoundedContinuousFunction 𝓧 ℝ) :
        ∫ x, (f x - ∫ z, f z ∂Q) ∂R = ∫ x, f x ∂R - ∫ x, f x ∂Q := by
      rw [integral_sub (f.integrable R) (integrable_const _), integral_const, probReal_univ,
        one_smul]
    rw [integral_sub (integrable_const _)
      (integrable_finsetSum _ fun f _ ↦ (hg f).mul_prod (hg f)), integral_const, probReal_univ,
      one_smul, integral_finsetSum _ fun f _ ↦ (hg f).mul_prod (hg f)]
    congr 1
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    rw [integral_prod_mul (fun x ↦ f x - ∫ z, f z ∂Q) (fun x ↦ f x - ∫ z, f z ∂Q), hg', sq]
  refine ⟨fun x y ↦ c - ∑ f ∈ t, (f x - ∫ z, f z ∂Q) * (f y - ∫ z, f z ∂Q), ?_, ?_, ?_,
    fun P hP' ↦ ?_, ?_⟩
  · exact continuous_const.sub (continuous_finsetSum _ fun f _ ↦
      ((f.continuous.comp continuous_fst).sub continuous_const).mul
        ((f.continuous.comp continuous_snd).sub continuous_const))
  · -- each factor is bounded by `2 ‖f‖`
    have hb (f : BoundedContinuousFunction 𝓧 ℝ) (x : 𝓧) : |f x - ∫ z, f z ∂Q| ≤ 2 * ‖f‖ := by
      have h1 := f.norm_coe_le_norm x
      have h2 := f.norm_integral_le_norm (μ := Q)
      rw [Real.norm_eq_abs] at h1 h2
      calc |f x - ∫ z, f z ∂Q| ≤ |f x| + |∫ z, f z ∂Q| := abs_sub _ _
        _ ≤ 2 * ‖f‖ := by linarith
    refine ⟨|c| + ∑ f ∈ t, (2 * ‖f‖) ^ 2, fun x y ↦ ?_⟩
    calc |c - ∑ f ∈ t, (f x - ∫ z, f z ∂Q) * (f y - ∫ z, f z ∂Q)|
        ≤ |c| + |∑ f ∈ t, (f x - ∫ z, f z ∂Q) * (f y - ∫ z, f z ∂Q)| := abs_sub _ _
      _ ≤ |c| + ∑ f ∈ t, |(f x - ∫ z, f z ∂Q) * (f y - ∫ z, f z ∂Q)| := by
        gcongr; exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ |c| + ∑ f ∈ t, (2 * ‖f‖) ^ 2 := by
        gcongr with f hf
        rw [abs_mul, sq]
        exact mul_le_mul (hb f x) (hb f y) (abs_nonneg _) (by positivity)
  · intro x y
    exact congrArg (c - ·) (Finset.sum_congr rfl fun f _ ↦ mul_comm _ _)
  · have := hP P hP'
    rw [hint P]
    exact sub_nonpos.2 (hcS ⟨P, this⟩ hP')
  · rw [hint Q]
    simpa using hc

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
  refine ⟨fun Q _ hQ ↦ exists_certificate_two_of_isCompact hP hcpt Q hQ,
    fun Qcal hQ hdisj ↦ proposition_3_15 hP hQ fun Q hQ' ↦ ?_⟩
  -- the degree-two certificate of `Q`, as a score of two observations
  have := hQ Q hQ'
  obtain ⟨h, hc, ⟨C, hC⟩, -, hnull, hpos⟩ :=
    exists_certificate_two_of_isCompact hP hcpt Q (Set.disjoint_left.1 hdisj hQ')
  have hfin (R : Measure 𝓧) [IsProbabilityMeasure R] :
      ∫ x, h (x 0) (x 1) ∂Measure.pi (fun _ : Fin 2 ↦ R) = ∫ p, h p.1 p.2 ∂(R.prod R) :=
    (measurePreserving_finTwoArrow R).integral_comp' (fun p ↦ h p.1 p.2)
  refine ⟨2, by norm_num, fun x ↦ h (x 0) (x 1),
    hc.comp ((continuous_apply (0 : Fin 2)).prodMk (continuous_apply 1) :
      Continuous fun x : Fin 2 → 𝓧 ↦ (x 0, x 1)), ⟨C, fun x ↦ hC _ _⟩,
    fun P hP' ↦ ?_, by rw [hfin]; exact hpos⟩
  have := hP P hP'
  rw [hfin]
  exact hnull P hP'

end Ramdas2026Complete
