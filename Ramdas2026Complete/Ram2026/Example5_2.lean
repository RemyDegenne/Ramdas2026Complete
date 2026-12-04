/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Theorem3_1

/-!
# Sequential two-sample testing

[Ram26, Example 5.2]: for paired observations with law `P ⊗ Q` and a countable measure-determining
class, the scores `± (𝟙_{A_j}(x) - 𝟙_{A_j}(y))` separate every pair of unequal marginals from the
null of equal marginals.

The examples of Section 5 of [Ram26] exhibit bounded scores, and condition (vi) of Theorem 3.1 of
[Ram26] turns them into finite-block certificates. `hasFiniteBlockCertificates_of_integral_ne_zero`
packages this step for scores with zero null expectation, together with their negatives.

## Main statements

* `hasFiniteBlockCertificates_of_integral_ne_zero`: bounded scores with zero expectation under every
  null and nonzero expectation under some score for every alternative give finite-block
  certificates.
* `example_5_2`: [Ram26, Example 5.2].

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Certificates from centered scores.** Countably many bounded measurable scores `h m` of `n m`
observations, with `𝔼_{P^{n m}} h m = 0` for every `P ∈ 𝒫` and, for every `Q ∈ 𝒬`, some `m` with
`𝔼_{Q^{n m}} h m ≠ 0`, give finite-block certificates: the scores `h m` and `-h m` satisfy condition
(vi) of Theorem 3.1 of [Ram26]. -/
lemma hasFiniteBlockCertificates_of_integral_ne_zero {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    {n : ℕ → ℕ} (hn : ∀ m, 1 ≤ n m) {h : (m : ℕ) → (Fin (n m) → 𝓧) → ℝ}
    (hmeas : ∀ m, Measurable (h m)) (hbdd : ∀ m, ∃ C, ∀ x, |h m x| ≤ C)
    (hnull : ∀ m, ∀ P ∈ Pcal, ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ P) = 0)
    (hsep : ∀ Q ∈ Qcal, ∃ m, ∫ x, h m x ∂Measure.pi (fun _ : Fin (n m) ↦ Q) ≠ 0) :
    HasFiniteBlockCertificates Pcal Qcal := by
  let s : ℕ → ℝ := fun m ↦ if Even m then 1 else -1
  refine ((theorem_3_1 hP hQ).out 8 5).1 ?_
  refine ⟨fun m ↦ n (m / 2), fun m x ↦ s m * h (m / 2) x, fun m ↦ hn _,
    fun m ↦ ⟨measurable_const.mul (hmeas _), ?_⟩, fun m P hP' ↦ ?_, fun Q hQ' ↦ ?_⟩
  · obtain ⟨C, hC⟩ := hbdd (m / 2)
    refine ⟨C, fun x ↦ ?_⟩
    simp only [s, abs_mul]
    split_ifs <;> simpa using hC x
  · simp [integral_const_mul, hnull _ P hP']
  · obtain ⟨j, hj⟩ := hsep Q hQ'
    have key (k : ℕ) (hk : k = j) : ∫ x, h j x ∂Measure.pi (fun _ : Fin (n j) ↦ Q) =
        ∫ x, h k x ∂Measure.pi (fun _ : Fin (n k) ↦ Q) := by
      subst hk; rfl
    rcases hj.lt_or_gt with hlt | hlt
    · refine ⟨2 * j + 1, ?_⟩
      have h1 : ¬ Even (2 * j + 1) := by simp
      simp only [integral_const_mul, s, h1, ite_false]
      exact lt_of_lt_of_eq (by linarith) (congrArg _ (key _ (by omega)))
    · refine ⟨2 * j, ?_⟩
      simp only [s, even_two_mul, ite_true, one_mul]
      exact lt_of_lt_of_eq hlt (key _ (by omega))

/-- **Sequential two-sample testing** [Ram26, Example 5.2]: if countably many measurable sets
determine the probability measures on `𝓧`, finite-block certificates exist on `𝓧 × 𝓧` for the null
`{R ⊗ R}` against the alternatives `{P ⊗ Q | P ≠ Q}`. -/
theorem example_5_2 (hdet : ∃ A : ℕ → Set 𝓧, (∀ j, MeasurableSet (A j)) ∧
      ∀ P Q : Measure 𝓧, IsProbabilityMeasure P → IsProbabilityMeasure Q →
        (∀ j, P (A j) = Q (A j)) → P = Q) :
    HasFiniteBlockCertificates {R' | ∃ R : Measure 𝓧, IsProbabilityMeasure R ∧ R' = R.prod R}
      {R' | ∃ P Q : Measure 𝓧, IsProbabilityMeasure P ∧ IsProbabilityMeasure Q ∧ P ≠ Q ∧
        R' = P.prod Q} := by
  obtain ⟨A, hA, hdet⟩ := hdet
  -- The score `𝟙_{A j}(x) - 𝟙_{A j}(y)` has expectation `P (A j) - Q (A j)` under `P ⊗ Q`.
  have key (P Q : Measure 𝓧) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] (j : ℕ) :
      ∫ z : Fin 1 → 𝓧 × 𝓧, ((A j).indicator 1 (z 0).1 - (A j).indicator 1 (z 0).2 : ℝ)
        ∂Measure.pi (fun _ ↦ P.prod Q) = P.real (A j) - Q.real (A j) := by
    refine ((measurePreserving_funUnique (P.prod Q) (Fin 1)).integral_comp'
      (fun w : 𝓧 × 𝓧 ↦ (A j).indicator 1 w.1 - (A j).indicator 1 w.2)).trans ?_
    rw [integral_sub, integral_fun_fst (f := (A j).indicator (1 : 𝓧 → ℝ)),
      integral_fun_snd (f := (A j).indicator (1 : 𝓧 → ℝ)), integral_indicator_one (hA j),
      integral_indicator_one (hA j)]
    · simp
    · exact ((integrable_const (1 : ℝ)).indicator (hA j)).comp_fst _
    · exact ((integrable_const (1 : ℝ)).indicator (hA j)).comp_snd _
  refine hasFiniteBlockCertificates_of_integral_ne_zero ?_ ?_ (n := fun _ ↦ 1) (fun _ ↦ le_rfl)
    (h := fun j z ↦ (A j).indicator 1 (z 0).1 - (A j).indicator 1 (z 0).2) (fun j ↦ ?_)
    (fun j ↦ ⟨1, fun z ↦ ?_⟩) ?_ ?_
  · rintro _ ⟨R, hR, rfl⟩; infer_instance
  · rintro _ ⟨P, Q, hP, hQ, -, rfl⟩; infer_instance
  · fun_prop (disch := measurability)
  · simp only [indicator, Pi.one_apply]
    split_ifs <;> simp
  · rintro j _ ⟨R, hR, rfl⟩
    rw [key]; simp
  · rintro _ ⟨P, Q, hP, hQ, hne, rfl⟩
    by_contra! h
    refine hne (hdet P Q hP hQ fun j ↦ ?_)
    have := h j
    rwa [key, sub_eq_zero, measureReal_def, measureReal_def,
      ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)] at this

end Ramdas2026Complete
