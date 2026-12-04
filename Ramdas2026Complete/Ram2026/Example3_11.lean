/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Two observations can create testability

[Ram26, Example 3.11]: on `[0, 1]`, the point masses against the laws that are not point masses.
No randomized test of one observation separates any alternative, while the event that two
observations differ has null probability `0` and positive probability under every alternative;
the separation is not uniform.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- The product of point masses is the point mass at the family of points. -/
private lemma pi_dirac {ι : Type*} [Fintype ι] {α : ι → Type*} [∀ i, MeasurableSpace (α i)]
    (f : ∀ i, α i) : Measure.pi (fun i ↦ Measure.dirac (f i)) = Measure.dirac f := by
  refine Measure.pi_eq fun s hs ↦ ?_
  rw [Measure.dirac_apply' _ (MeasurableSet.univ_pi hs)]
  simp_rw [Measure.dirac_apply' _ (hs _)]
  by_cases h : f ∈ Set.pi univ s
  · rw [indicator_of_mem h]
    simp only [Set.mem_pi, mem_univ, true_implies] at h
    simp [indicator_of_mem (h _)]
  · rw [indicator_of_notMem h]
    simp only [Set.mem_pi, mem_univ, true_implies, not_forall] at h
    obtain ⟨i, hi⟩ := h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [indicator_of_notMem hi])).symm

/-- A randomized test of one observation has, under any probability measure `Q` on `[0, 1]`, an
expectation at most its size for the null of the point masses: `𝔼_Q φ ≤ sup_x φ(x)`. -/
lemma integral_le_testSize_dirac (φ : (Fin 1 → unitInterval) → ℝ) (hφm : Measurable φ)
    (hφ : ∀ x, φ x ∈ Icc (0 : ℝ) 1) (Q : Measure unitInterval) [IsProbabilityMeasure Q] :
    ((∫ x, φ x ∂Measure.pi (fun _ : Fin 1 ↦ Q) : ℝ) : EReal) ≤
      testSize (Set.range fun x ↦ Measure.dirac x) 1 φ := by
  -- the size is `sup_x φ (fun _ ↦ x)`
  simp only [testSize, iSup_range, pi_dirac fun _ ↦ _, integral_dirac]
  refine le_iSup_iff.2 fun b hb ↦ ?_
  induction b using EReal.rec with
  | bot => exact absurd (hb 0) (by simp)
  | coe r =>
    -- every point of `Fin 1 → [0, 1]` is constant, so `φ ≤ r` everywhere
    have key : ∀ y, φ y ≤ r := fun y ↦ by
      rw [show y = fun _ ↦ y 0 from funext fun i ↦ by rw [Subsingleton.elim i 0]]
      exact_mod_cast hb (y 0)
    have hint : Integrable φ (Measure.pi fun _ : Fin 1 ↦ Q) :=
      .of_bound hφm.aestronglyMeasurable 1 (.of_forall fun y ↦ by
        rw [Real.norm_of_nonneg (hφ y).1]; exact (hφ y).2)
    exact EReal.coe_le_coe_iff.2 ((integral_mono hint (integrable_const r) key).trans (by simp))
  | top => exact le_top

/-- The probability under `Q²` that two observations on `[0, 1]` differ is
`∫ Q({x}ᶜ) dQ(x)`. -/
lemma pi_ne_eq_lintegral (Q : Measure unitInterval) [SigmaFinite Q] :
    Measure.pi (fun _ : Fin 2 ↦ Q) {x | x 0 ≠ x 1} = ∫⁻ x, Q {x}ᶜ ∂Q := by
  have hS : MeasurableSet {p : unitInterval × unitInterval | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hB : {x : Fin 2 → unitInterval | x 0 ≠ x 1} =
      MeasurableEquiv.finTwoArrow ⁻¹' {p | p.1 ≠ p.2} := rfl
  rw [hB, (measurePreserving_finTwoArrow Q).measure_preimage hS.nullMeasurableSet,
    Measure.prod_apply hS]
  congr with x
  congr 1
  ext y
  simp [eq_comm]

/-- A probability measure on `[0, 1]` that is not a point mass has `∫ Q({x}ᶜ) dQ(x) > 0`. -/
lemma lintegral_compl_singleton_pos (Q : Measure unitInterval) [IsProbabilityMeasure Q]
    (hQ : ∀ x, Q ≠ Measure.dirac x) : 0 < ∫⁻ x, Q {x}ᶜ ∂Q := by
  refine pos_iff_ne_zero.2 fun h ↦ ?_
  have hS : MeasurableSet {p : unitInterval × unitInterval | p.1 ≠ p.2} :=
    (measurableSet_eq_fun measurable_fst measurable_snd).compl
  have hmeas : Measurable fun x ↦ Q {x}ᶜ := by
    convert measurable_measure_prodMk_left (ν := Q) hS using 1
    ext x
    congr 1
    ext y
    simp [eq_comm]
  -- some `x` has `Q {x}ᶜ = 0`, and then `Q = δ_x`
  obtain ⟨x, hx⟩ := ((lintegral_eq_zero_iff hmeas).1 h).exists
  replace hx : Q {x}ᶜ = 0 := hx
  have h1 : Q {x} = 1 := (prob_compl_eq_zero_iff (measurableSet_singleton x)).1 hx
  refine hQ x (Measure.ext fun s hs ↦ ?_)
  by_cases hxs : x ∈ s
  · rw [Measure.dirac_apply_of_mem hxs]
    exact le_antisymm prob_le_one (h1 ▸ measure_mono (singleton_subset_iff.2 hxs))
  · rw [Measure.dirac_apply' _ hs, indicator_of_notMem hxs]
    exact measure_mono_null (subset_compl_singleton_iff.2 hxs) hx

/-- **Two observations can create testability** [Ram26, Example 3.11]: for the null of the point
masses on `[0, 1]` and the alternatives that are not point masses,
* every randomized test of one observation has `𝔼_Q φ ≤ size(φ)`;
* the event `B = {x₁ ≠ x₂}` of two observations has `π_2(B) = 0` and `Q²(B) > 0` for every
  alternative, so that finite-block certificates exist;
* `Q_ε²(B) = 2 ε (1 - ε)` for `Q_ε = (1 - ε) δ_0 + ε δ_1`: the separation is not uniform. -/
theorem example_3_11 :
    let Pcal : Set (Measure unitInterval) := Set.range fun x ↦ Measure.dirac x
    let Qcal : Set (Measure unitInterval) :=
      {Q | IsProbabilityMeasure Q ∧ ∀ x, Q ≠ Measure.dirac x}
    let B : Set (Fin 2 → unitInterval) := {x | x 0 ≠ x 1}
    (∀ φ : (Fin 1 → unitInterval) → ℝ, Measurable φ → (∀ x, φ x ∈ Icc (0 : ℝ) 1) →
      ∀ Q ∈ Qcal, ((∫ x, φ x ∂Measure.pi (fun _ : Fin 1 ↦ Q) : ℝ) : EReal) ≤ testSize Pcal 1 φ) ∧
    nullSize Pcal 2 B = 0 ∧ (∀ Q ∈ Qcal, 0 < Measure.pi (fun _ : Fin 2 ↦ Q) B) ∧
    HasFiniteBlockCertificates Pcal Qcal ∧
    ∀ ε : ℝ, 0 ≤ ε → ε ≤ 1 →
      Measure.pi (fun _ : Fin 2 ↦ (ENNReal.ofReal
          (1 - ε) • Measure.dirac 0 + ENNReal.ofReal ε • Measure.dirac 1)) B =
        ENNReal.ofReal (2 * ε * (1 - ε)) := by
  intro Pcal Qcal B
  have hB : MeasurableSet B :=
    (measurableSet_eq_fun (measurable_pi_apply 0) (measurable_pi_apply 1)).compl
  -- `B` is null for every point mass
  have h2 : nullSize Pcal 2 B = 0 := by
    simp only [nullSize, Pcal, iSup_range, pi_dirac fun _ ↦ _]
    simp [Measure.dirac_apply' _ hB, B]
  -- `B` is charged by every alternative
  have h3 : ∀ Q ∈ Qcal, 0 < Measure.pi (fun _ : Fin 2 ↦ Q) B := fun Q ⟨_, hQ⟩ ↦ by
    rw [pi_ne_eq_lintegral]
    exact lintegral_compl_singleton_pos Q hQ
  refine ⟨fun φ hφm hφ Q ⟨_, _⟩ ↦ integral_le_testSize_dirac φ hφm hφ Q, h2, h3,
    ⟨fun _ ↦ 2, fun _ ↦ B, fun _ ↦ by norm_num, fun _ ↦ hB, fun Q hQ ↦ ⟨0, h2 ▸ h3 Q hQ⟩⟩,
    fun ε h0 h1 ↦ ?_⟩
  -- `Q_ε²(B) = Q_ε({0}ᶜ) Q_ε({0}) + Q_ε({1}ᶜ) Q_ε({1})`
  set Q := ENNReal.ofReal (1 - ε) • Measure.dirac (0 : unitInterval) +
    ENNReal.ofReal ε • Measure.dirac 1
  have : IsFiniteMeasure Q := ⟨by simp [Q, ENNReal.add_lt_top]⟩
  rw [pi_ne_eq_lintegral]
  simp only [add_apply, smul_apply, MeasurableSet.compl_iff, MeasurableSet.singleton,
    Measure.dirac_apply', smul_eq_mul, lintegral_add_measure, lintegral_smul_measure,
    lintegral_dirac, mem_compl_iff, mem_singleton_iff, not_true_eq_false, not_false_eq_true,
    indicator_of_notMem, mul_zero, one_ne_zero, indicator_of_mem, Pi.one_apply, mul_one, zero_add,
    zero_ne_one, add_zero, Q]
  rw [← ENNReal.ofReal_mul (by linarith), ← ENNReal.ofReal_mul h0,
    ← ENNReal.ofReal_add (by nlinarith) (by nlinarith)]
  congr 1
  ring

end Ramdas2026Complete
