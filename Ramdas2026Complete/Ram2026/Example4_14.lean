/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs
public import Ramdas2026Complete.Ram2026.Theorem4_6
public import Ramdas2026Complete.ForLMLExplore.MeasureTheory.Constructions.PiUnique
public import LMLExplore.MeasureTheory.Constructions.UnitInterval
public import LMLExplore.Analysis.SpecialFunctions.Log.Basic

/-!
# One-sided mean changes

[Ram26, Example 4.14]: on `[0, 1]`, the laws with mean at most `m` against those with mean above
`m`. The one-observation score `x - m` separates every alternative; the bets `1 + λ (x - m)` have
log
drift at least `3 δ_Q² / 16`, giving calibrated detectors with delay `C_{Q,η} + C δ_Q⁻² log γ`, and
`C_η Δ⁻² (1 + log γ)` uniformly over the alternatives with mean at least `m + Δ`; no uniform bound
holds over all alternatives, since `Q_ε = (1 - ε) δ_m + ε δ_1` has `d_TV(Q_ε^n, δ_m^n) → 0`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-! ### The bets `1 + λ (x - m)` -/

/-- For `m ∈ [0, 1]`, every `x ∈ [0, 1]` has `|x - m| ≤ 1` [Ram26, Example 4.14]. -/
lemma abs_coe_sub_le_one {m : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (x : unitInterval) :
    |(x : ℝ) - m| ≤ 1 := by
  rw [abs_le]
  constructor <;> linarith [x.property.1, x.property.2]

/-- **The pointwise bounds on the log-bets** [Ram26, Example 4.14]: for `m ∈ [0, 1]`,
`0 ≤ λ ≤ 1/2` and `x ∈ [0, 1]`, the bet `1 + λ (x - m)` is positive and
`λ (x - m) - λ² ≤ log (1 + λ (x - m)) ≤ 1 / 2`. -/
lemma log_one_add_mul_sub_bounds {m l : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1 / 2) (x : unitInterval) :
    0 < 1 + l * ((x : ℝ) - m) ∧
      l * ((x : ℝ) - m) - l ^ 2 ≤ Real.log (1 + l * ((x : ℝ) - m)) ∧
        Real.log (1 + l * ((x : ℝ) - m)) ≤ 1 / 2 := by
  have h := abs_le.1 (abs_coe_sub_le_one hm0 hm1 x)
  have hu1 : -l ≤ l * ((x : ℝ) - m) := by nlinarith
  have hu2 : l * ((x : ℝ) - m) ≤ l := by nlinarith
  have hpos : 0 < 1 + l * ((x : ℝ) - m) := by linarith
  refine ⟨hpos, ?_, ?_⟩
  · have := Real.sub_sq_le_log_one_add (x := l * ((x : ℝ) - m)) (by linarith)
    have hsq : (l * ((x : ℝ) - m)) ^ 2 ≤ l ^ 2 := by
      rw [mul_pow]
      have : ((x : ℝ) - m) ^ 2 ≤ 1 := by nlinarith
      nlinarith [sq_nonneg l]
    linarith
  · have := Real.log_le_sub_one_of_pos hpos
    linarith

/-- A law on `[0, 1]` has mean at most `1`. -/
lemma integral_coe_unitInterval_le_one (Q : Measure unitInterval) [IsProbabilityMeasure Q] :
    ∫ x, (x : ℝ) ∂Q ≤ 1 :=
  (integral_mono (unitInterval.integrable_subtypeVal Q) (integrable_const 1)
    fun x ↦ x.property.2).trans_eq
    (by simp)

/-- The one-observation score `x - m` of [Ram26, Example 4.14] has mean `𝔼_Q X - m`. -/
lemma integral_coe_sub_pi_fin_one (m : ℝ) (Q : Measure unitInterval) [IsProbabilityMeasure Q] :
    ∫ x : Fin 1 → unitInterval, ((x 0 : ℝ) - m) ∂Measure.pi (fun _ ↦ Q) =
      ∫ x, (x : ℝ) ∂Q - m := by
  rw [integral_comp_apply_pi_of_unique Q (0 : Fin 1) (fun y : unitInterval ↦ (y : ℝ) - m),
    integral_sub (unitInterval.integrable_subtypeVal Q) (integrable_const m)]
  simp

/-- The log-bet `log (1 + λ (x - m))` of [Ram26, Example 4.14] is integrable, being bounded. -/
lemma integrable_log_one_add_mul_sub {m l : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1 / 2) (Q : Measure unitInterval) [IsFiniteMeasure Q] :
    Integrable (fun x : unitInterval ↦ Real.log (1 + l * ((x : ℝ) - m))) Q := by
  refine Integrable.of_bound (Measurable.log (by fun_prop)).aestronglyMeasurable 1
    (ae_of_all _ fun x ↦ ?_)
  obtain ⟨-, h1, h2⟩ := log_one_add_mul_sub_bounds hm0 hm1 hl0 hl1 x
  have h := abs_le.1 (abs_coe_sub_le_one hm0 hm1 x)
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> nlinarith

/-- **The log-drift of the bets** [Ram26, Example 4.14]: for `0 ≤ λ ≤ 1/2`,
`𝔼_Q log (1 + λ (X - m)) ≥ λ (𝔼_Q X - m) - λ²`. -/
lemma sub_sq_le_integral_log_one_add_mul_sub {m l : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1 / 2) (Q : Measure unitInterval) [IsProbabilityMeasure Q] :
    l * (∫ x, (x : ℝ) ∂Q - m) - l ^ 2 ≤ ∫ x, Real.log (1 + l * ((x : ℝ) - m)) ∂Q := by
  have hi := unitInterval.integrable_subtypeVal Q
  have h1 : Integrable (fun x : unitInterval ↦ l * ((x : ℝ) - m)) Q :=
    (hi.sub (integrable_const m)).const_mul l
  calc l * (∫ x, (x : ℝ) ∂Q - m) - l ^ 2 = ∫ x, (l * ((x : ℝ) - m) - l ^ 2) ∂Q := by
        rw [integral_sub h1 (integrable_const _), integral_const_mul,
          integral_sub hi (integrable_const m)]
        simp
    _ ≤ _ := integral_mono (h1.sub (integrable_const _))
        (integrable_log_one_add_mul_sub hm0 hm1 hl0 hl1 Q)
        fun x ↦ (log_one_add_mul_sub_bounds hm0 hm1 hl0 hl1 x).2.1

/-- **The log-drift for a well-chosen factor** [Ram26, Example 4.14]: if `δ_Q = 𝔼_Q X - m ≥ 0`
and `δ_Q / 4 ≤ λ ≤ δ_Q / 2`, then `𝔼_Q log (1 + λ (X - m)) ≥ 3 δ_Q² / 16`. -/
lemma three_div_sixteen_mul_sq_le_integral_log {m l : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1)
    (Q : Measure unitInterval) [IsProbabilityMeasure Q] (hQ : m ≤ ∫ x, (x : ℝ) ∂Q)
    (h1 : (∫ x, (x : ℝ) ∂Q - m) / 4 ≤ l) (h2 : l ≤ (∫ x, (x : ℝ) ∂Q - m) / 2) :
    3 / 16 * (∫ x, (x : ℝ) ∂Q - m) ^ 2 ≤ ∫ x, Real.log (1 + l * ((x : ℝ) - m)) ∂Q := by
  have hle := integral_coe_unitInterval_le_one Q
  have := sub_sq_le_integral_log_one_add_mul_sub hm0 hm1 (l := l) (by linarith) (by linarith) Q
  nlinarith [mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 (h2.trans (by linarith :
    (∫ x, (x : ℝ) ∂Q - m) / 2 ≤ 3 * (∫ x, (x : ℝ) ∂Q - m) / 4)))]

/-- **The bets are e-variables** [Ram26, Example 4.14]: for `0 ≤ λ ≤ 1/2`, the bet
`exp (log (1 + λ (x - m))) = 1 + λ (x - m)` on one observation has mean
`1 + λ (𝔼_P X - m) ≤ 1` under every law `P` of the null. -/
lemma isEVar_ofReal_exp_log_one_add_mul_sub {m l : ℝ} (hm0 : 0 ≤ m) (hm1 : m ≤ 1) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1 / 2) :
    IsEVar (fun x : Fin 1 → unitInterval ↦
        ENNReal.ofReal (Real.exp (Real.log (1 + l * ((x 0 : ℝ) - m)))))
      (sampleNull {P : Measure unitInterval | IsProbabilityMeasure P ∧ ∫ x, (x : ℝ) ∂P ≤ m}
        1) := by
  refine ⟨ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp (Measurable.log
    (by fun_prop))), forall_mem_sampleNull.2 fun P hP ↦ ?_⟩
  obtain ⟨hPp, hPm⟩ := hP
  rw [lintegral_comp_apply_pi_of_unique P (0 : Fin 1) (fun y : unitInterval ↦
    ENNReal.ofReal (Real.exp (Real.log (1 + l * ((y : ℝ) - m)))))]
  have h (y : unitInterval) : Real.exp (Real.log (1 + l * ((y : ℝ) - m))) =
      1 + l * ((y : ℝ) - m) := Real.exp_log (log_one_add_mul_sub_bounds hm0 hm1 hl0 hl1 y).1
  have hi : Integrable (fun y : unitInterval ↦ l * ((y : ℝ) - m)) P :=
    ((unitInterval.integrable_subtypeVal P).sub (integrable_const m)).const_mul l
  simp_rw [h]
  rw [← ofReal_integral_eq_lintegral_ofReal (f := fun y : unitInterval ↦ 1 + l * ((y : ℝ) - m))
    ((integrable_const 1).add hi)
    (ae_of_all _ fun y ↦ (log_one_add_mul_sub_bounds hm0 hm1 hl0 hl1 y).1.le),
    ENNReal.ofReal_le_one, integral_add (integrable_const 1) hi, integral_const_mul,
    integral_sub (unitInterval.integrable_subtypeVal P) (integrable_const m)]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  nlinarith

/-! ### The example -/

/-- **One-sided mean changes** [Ram26, Example 4.14]: for `m ∈ (0, 1)`, the null of the laws on
`[0, 1]` with mean at most `m` and the alternatives with mean `m + δ_Q > m`:
* finite-block certificates exist;
* `𝔼_Q log (1 + λ (x - m)) ≥ λ δ_Q - λ²` for `0 < λ ≤ 1/2`, and `≥ 3 δ_Q² / 16` for
  `δ_Q / 4 ≤ λ ≤ δ_Q / 2`;
* for a universal `C` and every `η > 0`, a calibrated optionally ARL-valid family has
  `J_Q(T_γ) ≤ C_{Q,η} + C δ_Q⁻² log γ` for `γ ≥ 2`;
* for every `η > 0` there is `C_η` such that for every `Δ ∈ (0, 1 - m]` a calibrated optionally
  ARL-valid family has `J_Q(T_γ) ≤ C_η Δ⁻² (1 + log γ)` for every alternative with mean at least
  `m + Δ`;
* `Q_ε = (1 - ε) δ_m + ε δ_1` is an alternative for `ε ∈ (0, 1]`, and
  `sup_A (Q_ε^n(A) - δ_m^n(A)) = 1 - (1 - ε)^n`. -/
theorem example_4_14 {m : ℝ} (hm0 : 0 < m) (hm1 : m < 1) :
    let Pcal : Set (Measure unitInterval) :=
      {P | IsProbabilityMeasure P ∧ ∫ x, (x : ℝ) ∂P ≤ m}
    let Qcal : Set (Measure unitInterval) :=
      {Q | IsProbabilityMeasure Q ∧ m < ∫ x, (x : ℝ) ∂Q}
    HasFiniteBlockCertificates Pcal Qcal ∧
    (∀ Q ∈ Qcal, ∀ l : ℝ, 0 < l → l ≤ 1 / 2 →
      l * (∫ x, (x : ℝ) ∂Q - m) - l ^ 2 ≤ ∫ x, Real.log (1 + l * ((x : ℝ) - m)) ∂Q) ∧
    (∀ Q ∈ Qcal, ∀ l : ℝ, (∫ x, (x : ℝ) ∂Q - m) / 4 ≤ l → l ≤ (∫ x, (x : ℝ) ∂Q - m) / 2 →
      3 / 16 * (∫ x, (x : ℝ) ∂Q - m) ^ 2 ≤ ∫ x, Real.log (1 + l * ((x : ℝ) - m)) ∂Q) ∧
    (∃ C : ℝ, ∀ η : ℝ, 0 < η → ∃ T : ℝ → (ℕ → unitInterval) → WithTop ℕ,
      (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (T γ)) ∧
          IsCalibratedARL Pcal η T ∧ ∀ Q ∈ Qcal, ∃ A : ℝ, ∀ γ : ℝ, 2 ≤ γ →
        lordenDelay Pcal Q (T γ) ≤
          ENNReal.ofReal (A + C * ((∫ x, (x : ℝ) ∂Q - m) ^ 2)⁻¹ * Real.log γ)) ∧
    (∀ η : ℝ, 0 < η → ∃ C : ℝ, ∀ Δ : ℝ, 0 < Δ → Δ ≤ 1 - m →
      ∃ T : ℝ → (ℕ → unitInterval) → WithTop ℕ, (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal
          (ENNReal.ofReal γ) (T γ)) ∧ IsCalibratedARL Pcal η T ∧
        ∀ γ : ℝ, 2 ≤ γ → ⨆ Q ∈ {Q : Measure unitInterval | IsProbabilityMeasure Q ∧
          m + Δ ≤ ∫ x, (x : ℝ) ∂Q}, lordenDelay Pcal Q (T γ) ≤
            ENNReal.ofReal (C * (Δ ^ 2)⁻¹ * (1 + Real.log γ))) ∧
    ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (ENNReal.ofReal (1 - ε) • Measure.dirac (⟨m, hm0.le, hm1.le⟩ : unitInterval) +
        ENNReal.ofReal ε • Measure.dirac 1) ∈ Qcal ∧
      ∀ n : ℕ, (⨆ A : Set (Fin n → unitInterval), ⨆ (_ : MeasurableSet A),
        Measure.pi (fun _ : Fin n ↦ ENNReal.ofReal (1 - ε) •
          Measure.dirac (⟨m, hm0.le, hm1.le⟩ : unitInterval) +
            ENNReal.ofReal ε • Measure.dirac 1) A -
        Measure.pi (fun _ : Fin n ↦ Measure.dirac (⟨m, hm0.le, hm1.le⟩ : unitInterval)) A) =
          ENNReal.ofReal (1 - (1 - ε) ^ n) := by
  intro Pcal Qcal
  have hP : ∀ P ∈ Pcal, IsProbabilityMeasure P := fun P hPm ↦ hPm.1
  have hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q := fun Q hQm ↦ hQm.1
  have hm0' := hm0.le
  have hm1' := hm1.le
  have hcert : HasFiniteBlockCertificates Pcal Qcal := by
    refine ((theorem_3_1 hP hQ).out 8 5).1 ?_
    refine ⟨fun _ ↦ 1, fun _ x ↦ (x 0 : ℝ) - m, fun _ ↦ le_rfl,
      fun _ ↦ ⟨by fun_prop, 1, fun x ↦ abs_coe_sub_le_one hm0' hm1' (x 0)⟩, fun _ P hPm ↦ ?_,
      fun Q hQm ↦ ⟨0, ?_⟩⟩
    · have := hPm.1
      change ∫ x : Fin 1 → unitInterval, ((x 0 : ℝ) - m) ∂Measure.pi (fun _ ↦ P) ≤ 0
      rw [integral_coe_sub_pi_fin_one]
      linarith [hPm.2]
    · have := hQm.1
      change 0 < ∫ x : Fin 1 → unitInterval, ((x 0 : ℝ) - m) ∂Measure.pi (fun _ ↦ Q)
      rw [integral_coe_sub_pi_fin_one]
      linarith [hQm.2]
  have h2 : ∀ Q ∈ Qcal, ∀ l : ℝ, 0 < l → l ≤ 1 / 2 →
      l * (∫ x, (x : ℝ) ∂Q - m) - l ^ 2 ≤ ∫ x, Real.log (1 + l * ((x : ℝ) - m)) ∂Q :=
    fun Q hQm l hl0 hl1 ↦ have := hQm.1
      sub_sq_le_integral_log_one_add_mul_sub hm0' hm1' hl0.le hl1 Q
  have h3 : ∀ Q ∈ Qcal, ∀ l : ℝ, (∫ x, (x : ℝ) ∂Q - m) / 4 ≤ l →
      l ≤ (∫ x, (x : ℝ) ∂Q - m) / 2 →
      3 / 16 * (∫ x, (x : ℝ) ∂Q - m) ^ 2 ≤ ∫ x, Real.log (1 + l * ((x : ℝ) - m)) ∂Q :=
    fun Q hQm l hl1 hl2 ↦ have := hQm.1
      three_div_sixteen_mul_sq_le_integral_log hm0' hm1' Q hQm.2.le hl1 hl2
  refine ⟨hcert, h2, h3, ?_, ?_, ?_⟩
  · -- the dyadic bets `1 + 2⁻¹ ^ (i + 1) (x - m)` with weights `2⁻¹ ^ (i + 1)`
    refine ⟨16 / 3, fun η hη ↦ ?_⟩
    have hlam0 (i : ℕ) : (0 : ℝ) ≤ 2⁻¹ ^ (i + 1) := by positivity
    have hlam1 (i : ℕ) : (2⁻¹ : ℝ) ^ (i + 1) ≤ 1 / 2 := by
      rw [pow_succ, one_div]
      exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    set V : ℕ → (Fin 1 → unitInterval) → ℝ≥0∞ := fun i x ↦
      ENNReal.ofReal (Real.exp (Real.log (1 + 2⁻¹ ^ (i + 1) * ((x 0 : ℝ) - m))))
    set w : ℕ → ℝ≥0∞ := fun i ↦ 2⁻¹ ^ (i + 1)
    have hw : ∑' i, w i ≤ 1 := tsum_inv_two_pow_succ.le
    have hw0 (i : ℕ) : w i ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
    have hw1 (i : ℕ) : w i ≤ 1 := pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two)
    have hV (i : ℕ) : IsEVar (V i) (sampleNull Pcal 1) :=
      isEVar_ofReal_exp_log_one_add_mul_sub hm0' hm1' (hlam0 i) (hlam1 i)
    have hD := isEDetector_calibratedDetector (len := fun _ ↦ 1) (V := V) hP hV hw hη.le
    have hcal := isCalibratedARL_calibratedDetector (len := fun _ ↦ 1) (V := V) hP hV hw hη
    refine ⟨fun γ ↦ hittingAfter (calibratedDetector (fun _ ↦ 1) V w η) (Ici (ENNReal.ofReal γ)) 1,
      fun γ hγ ↦ isOptionallyARLValid_hittingAfter hD (ENNReal.ofReal_pos.2 (by linarith)).ne'
        ENNReal.ofReal_ne_top, hcal, fun Q hQm ↦ ?_⟩
    have := hQm.1
    set δ := ∫ x, (x : ℝ) ∂Q - m
    have hδ0 : 0 < δ := by linarith [hQm.2]
    have hδ1 : δ ≤ 1 := by linarith [integral_coe_unitInterval_le_one Q]
    -- a dyadic `λ` in `[δ / 4, δ / 2]`
    obtain ⟨i, hi1, hi2⟩ := exists_nat_pow_near_of_lt_one (x := δ / 2) (y := (2⁻¹ : ℝ))
      (by positivity) (by linarith) (by norm_num) (by norm_num)
    have hli1 : δ / 4 ≤ 2⁻¹ ^ (i + 1) := by rw [pow_succ]; linarith
    set a := ∫ x, Real.log (1 + 2⁻¹ ^ (i + 1) * ((x : ℝ) - m)) ∂Q
    have ha : 3 / 16 * δ ^ 2 ≤ a := h3 Q hQm _ hli1 hi1.le
    have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
    have hapi : ∫ x : Fin 1 → unitInterval, Real.log (1 + 2⁻¹ ^ (i + 1) * ((x 0 : ℝ) - m))
        ∂Measure.pi (fun _ ↦ Q) = a :=
      integral_comp_apply_pi_of_unique Q (0 : Fin 1)
        (fun y : unitInterval ↦ Real.log (1 + 2⁻¹ ^ (i + 1) * ((y : ℝ) - m)))
    set c := η / (1 + η) * (w i).toReal
    refine ⟨(1 - Real.log c) / a, fun γ hγ ↦ ?_⟩
    refine (lordenDelay_calibratedDetector_le (len := fun _ ↦ 1) Pcal hη (by linarith : 1 ≤ γ)
      (i := i) one_ne_zero (hw0 i) (hw1 i)
      (g := fun x : Fin 1 → unitInterval ↦ Real.log (1 + 2⁻¹ ^ (i + 1) * ((x 0 : ℝ) - m)))
      (Measurable.log (by fun_prop)) (fun x ↦ rfl) (C := 1)
      (fun x ↦ (log_one_add_mul_sub_bounds hm0' hm1' (hlam0 i) (hlam1 i) (x 0)).2.2.trans
        (by norm_num)) Q (hapi ▸ ha0)).trans (ENNReal.ofReal_le_ofReal ?_)
    simp only [Nat.cast_one, one_mul]
    rw [hapi]
    have hlogγ := Real.log_nonneg (by linarith : (1 : ℝ) ≤ γ)
    have key : Real.log γ / a ≤ 16 / 3 * (δ ^ 2)⁻¹ * Real.log γ := by
      rw [div_le_iff₀ ha0]
      calc Real.log γ = 16 / 3 * (δ ^ 2)⁻¹ * Real.log γ * (3 / 16 * δ ^ 2) := by
            field_simp
        _ ≤ 16 / 3 * (δ ^ 2)⁻¹ * Real.log γ * a := by gcongr
    calc (Real.log γ - Real.log c + 1) / a = (1 - Real.log c) / a + Real.log γ / a := by ring
      _ ≤ _ := by linarith
  · -- the single bet `1 + Δ / 4 (x - m)` with weight `1`
    intro η hη
    have hc : 0 < η / (1 + η) := by positivity
    have hc1 : η / (1 + η) < 1 := by rw [div_lt_one (by linarith)]; linarith
    set K := 1 - Real.log (η / (1 + η))
    have hK : 1 ≤ K := by have := Real.log_neg hc hc1; simp only [K]; linarith
    refine ⟨16 / 3 * K, fun Δ hΔ0 hΔ1 ↦ ?_⟩
    have hl0 : 0 ≤ Δ / 4 := by positivity
    have hl1 : Δ / 4 ≤ 1 / 2 := by linarith
    set V : ℕ → (Fin 1 → unitInterval) → ℝ≥0∞ := fun _ x ↦
      ENNReal.ofReal (Real.exp (Real.log (1 + Δ / 4 * ((x 0 : ℝ) - m))))
    set w : ℕ → ℝ≥0∞ := fun i ↦ if i = 0 then 1 else 0
    have hw : ∑' i, w i ≤ 1 := by simp [w]
    have hV (i : ℕ) : IsEVar (V i) (sampleNull Pcal 1) :=
      isEVar_ofReal_exp_log_one_add_mul_sub hm0' hm1' hl0 hl1
    have hD := isEDetector_calibratedDetector (len := fun _ ↦ 1) (V := V) hP hV hw hη.le
    have hcal := isCalibratedARL_calibratedDetector (len := fun _ ↦ 1) (V := V) hP hV hw hη
    refine ⟨fun γ ↦ hittingAfter (calibratedDetector (fun _ ↦ 1) V w η) (Ici (ENNReal.ofReal γ)) 1,
      fun γ hγ ↦ isOptionallyARLValid_hittingAfter hD (ENNReal.ofReal_pos.2 (by linarith)).ne'
        ENNReal.ofReal_ne_top, hcal, fun γ hγ ↦ iSup₂_le fun Q hQm ↦ ?_⟩
    have := hQm.1
    set a := ∫ x, Real.log (1 + Δ / 4 * ((x : ℝ) - m)) ∂Q
    have ha : 3 / 16 * Δ ^ 2 ≤ a := by
      have h1 := sub_sq_le_integral_log_one_add_mul_sub hm0' hm1' hl0 hl1 Q
      have h2 := mul_le_mul_of_nonneg_left (by linarith [hQm.2] : Δ ≤ ∫ x, (x : ℝ) ∂Q - m) hl0
      nlinarith
    have ha0 : 0 < a := lt_of_lt_of_le (by positivity) ha
    have hapi : ∫ x : Fin 1 → unitInterval, Real.log (1 + Δ / 4 * ((x 0 : ℝ) - m))
        ∂Measure.pi (fun _ ↦ Q) = a :=
      integral_comp_apply_pi_of_unique Q (0 : Fin 1)
        (fun y : unitInterval ↦ Real.log (1 + Δ / 4 * ((y : ℝ) - m)))
    refine (lordenDelay_calibratedDetector_le (len := fun _ ↦ 1) Pcal hη (by linarith : 1 ≤ γ)
      (i := 0) one_ne_zero (by simp [w]) (by simp [w])
      (g := fun x : Fin 1 → unitInterval ↦ Real.log (1 + Δ / 4 * ((x 0 : ℝ) - m)))
      (Measurable.log (by fun_prop)) (fun x ↦ rfl) (C := 1)
      (fun x ↦ (log_one_add_mul_sub_bounds hm0' hm1' hl0 hl1 (x 0)).2.2.trans (by norm_num)) Q
      (hapi ▸ ha0)).trans (ENNReal.ofReal_le_ofReal ?_)
    have hw0 : (w 0).toReal = 1 := by simp [w]
    simp only [Nat.cast_one, one_mul]
    rw [hapi, hw0, mul_one]
    have hlogγ := Real.log_nonneg (by linarith : (1 : ℝ) ≤ γ)
    have hnum : 0 ≤ Real.log γ + K := by linarith
    have hK' : Real.log γ + K ≤ K * (1 + Real.log γ) := by nlinarith
    calc (Real.log γ - Real.log (η / (1 + η)) + 1) / a = (Real.log γ + K) / a := by
          simp only [K]; ring
      _ ≤ (Real.log γ + K) / (3 / 16 * Δ ^ 2) :=
          div_le_div_of_nonneg_left hnum (by positivity) ha
      _ = 16 / 3 * (Δ ^ 2)⁻¹ * (Real.log γ + K) := by field_simp
      _ ≤ 16 / 3 * (Δ ^ 2)⁻¹ * (K * (1 + Real.log γ)) := by gcongr
      _ = 16 / 3 * K * (Δ ^ 2)⁻¹ * (1 + Real.log γ) := by ring
  · -- the mixtures `Q_ε = (1 - ε) δ_m + ε δ_1`
    intro ε hε0 hε1
    set x₀ : unitInterval := ⟨m, hm0.le, hm1.le⟩
    set Qε : Measure unitInterval :=
      ENNReal.ofReal (1 - ε) • Measure.dirac x₀ + ENNReal.ofReal ε • Measure.dirac 1
    have hx₀ : x₀ ≠ 1 := fun h ↦ by
      have := congrArg Subtype.val h
      simp only [x₀, Set.Icc.coe_one] at this
      linarith
    have hQε : IsProbabilityMeasure Qε := ⟨by
      simp only [Qε, add_apply, smul_apply, measure_univ, smul_eq_mul, mul_one]
      rw [← ENNReal.ofReal_add (by linarith) hε0.le, sub_add_cancel, ENNReal.ofReal_one]⟩
    refine ⟨⟨hQε, ?_⟩, fun n ↦ ?_⟩
    · have h1 := (unitInterval.integrable_subtypeVal (Measure.dirac x₀)).smul_measure
        (ENNReal.ofReal_ne_top (r := 1 - ε))
      have h2 :=
        (unitInterval.integrable_subtypeVal (Measure.dirac (1 : unitInterval))).smul_measure
        (ENNReal.ofReal_ne_top (r := ε))
      rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure, integral_dirac,
        integral_dirac, ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal hε0.le]
      simp only [x₀, Set.Icc.coe_one, smul_eq_mul, mul_one]
      nlinarith
    · have hQx₀ : Qε {x₀} = ENNReal.ofReal (1 - ε) := by simp [Qε, hx₀.symm]
      clear_value Qε
      set c : Fin n → unitInterval := fun _ ↦ x₀
      have hδc : Measure.pi (fun _ : Fin n ↦ Measure.dirac x₀) {c} = 1 := by
        rw [← Set.univ_pi_singleton, Measure.pi_pi]
        simp [c]
      have hQc : Measure.pi (fun _ : Fin n ↦ Qε) {c} = ENNReal.ofReal ((1 - ε) ^ n) := by
        rw [← Set.univ_pi_singleton, Measure.pi_pi]
        simp [c, hQx₀, ENNReal.ofReal_pow (by linarith : 0 ≤ 1 - ε)]
      have hcompl : Measure.pi (fun _ : Fin n ↦ Qε) {c}ᶜ = ENNReal.ofReal (1 - (1 - ε) ^ n) := by
        rw [prob_compl_eq_one_sub (measurableSet_singleton c), hQc, ← ENNReal.ofReal_one,
          ← ENNReal.ofReal_sub _ (by positivity)]
      have hδcompl : Measure.pi (fun _ : Fin n ↦ Measure.dirac x₀) {c}ᶜ = 0 := by
        rw [prob_compl_eq_one_sub (measurableSet_singleton c), hδc, tsub_self]
      refine le_antisymm (iSup₂_le fun A hA ↦ ?_)
        (le_iSup₂_of_le {c}ᶜ (measurableSet_singleton c).compl ?_)
      · by_cases hcA : c ∈ A
        · have : Measure.pi (fun _ : Fin n ↦ Measure.dirac x₀) A = 1 :=
            le_antisymm prob_le_one (hδc ▸ measure_mono (singleton_subset_iff.2 hcA))
          rw [this, tsub_eq_zero_of_le prob_le_one]
          exact zero_le
        · rw [← hcompl]
          exact tsub_le_self.trans (measure_mono (subset_compl_singleton_iff.2 hcA))
      · rw [hδcompl, tsub_zero, hcompl]

end Ramdas2026Complete
