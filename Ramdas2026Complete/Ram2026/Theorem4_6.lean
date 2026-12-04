/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Proposition4_5
public import Ramdas2026Complete.Ram2026.Proposition4_7
public import Ramdas2026Complete.Ram2026.Theorem3_1
public import Ramdas2026Complete.ForLMLExplore.EValues.Detection.BlockRestart

/-!
# Power-one testing and i.i.d. change detectability

[Ram26, Theorem 4.6]: finite-block certificates exist exactly when, for every `η > 0`, an optionally
ARL-valid family with calibrated average run lengths has robust Lorden delay `O_Q(log γ)`, exactly
when some fixed-horizon ARL-valid family has delay `o(γ)`, exactly when some such family has delay
below `γ / 2` at one scale for every alternative; and then the families can be the threshold
families of one e-detector, with delays eventually below the average run length.

## Main definitions

* `Ramdas2026Complete.calibratedDetector len V w η`: the calibrated restarted block-bet e-detector
  `(1 - ρ) D_t + ρ t`, `ρ = 1 / (1 + η)` [Ram26, (4.15), Remark 4.13].

## Main statements

* `Ramdas2026Complete.isCalibratedARL_calibratedDetector`,
  `Ramdas2026Complete.lordenDelay_calibratedDetector_le`: its calibration and Wald's bound on its
  delay [Ram26, (4.7), (4.17), (4.18)].
* `Ramdas2026Complete.exists_test_of_isFixedHorizonARLValid`: from an alarm to a test
  [Ram26, (4.19)–(4.22)].
* `Ramdas2026Complete.theorem_4_6`, `Ramdas2026Complete.theorem_4_6_detector`:
  [Ram26, Theorem 4.6].

## Implementation notes

Alarms use no auxiliary randomization: the calibration clock is the deterministic e-detector
`t ↦ t` of [Ram26, Remark 4.13] instead of the exponential clock of [Ram26, proof of Theorem 4.6],
so the threshold rule at `γ` rings by the time `⌈(1 + η) γ⌉` and its null average run lengths are
at most `(1 + η) γ + 1`. The restarted products are proved to be e-processes from their change
time by a telescoping argument along the block grid, with no conditional expectation
(`ProbabilityTheory.setLIntegral_stoppedValue_restartBlockProd_le`).

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open TauCeti.Probability (shift shift_iterate_apply)
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-! ### The robust Lorden delay -/

omit [MeasurableSpace 𝓧] in
/-- After the first `k` observations, the sequence `appendSeq x y` is `y`. -/
lemma shift_iterate_appendSeq {k : ℕ} (x : Fin k → 𝓧) (y : ℕ → 𝓧) :
    (shift 𝓧)^[k] (appendSeq x y) = y := by
  funext n
  simp [shift_iterate_apply, appendSeq]

/-- **A pathwise bound on the robust Lorden delay**: if, for every number `k` of pre-change
observations, every pre-change history `x` and every post-change sequence `y`,
`(T (appendSeq x y) - k)⁺ ≤ F y`, then `J_Q(T) ≤ 𝔼_{Q^∞} F`. -/
lemma lordenDelay_le_of_forall {Pcal : Set (Measure 𝓧)} {Q : Measure 𝓧}
    {T : (ℕ → 𝓧) → WithTop ℕ} {F : (ℕ → 𝓧) → ℝ≥0∞}
    (h : ∀ (k : ℕ) (x : Fin k → 𝓧) (y : ℕ → 𝓧), ENat.toENNReal (T (appendSeq x y)) - k ≤ F y) :
    lordenDelay Pcal Q T ≤ ∫⁻ y, F y ∂Measure.infinitePi (fun _ : ℕ ↦ Q) :=
  iSup₂_le fun _ _ ↦ iSup_le fun k ↦
    essSup_le_of_ae_le _ (ae_of_all _ fun x ↦ lintegral_mono (h k x))

/-! ### Threshold rules and validity -/

/-- **Optional-horizon validity implies fixed-horizon validity** [Ram26, §4.1]: taking the
deterministic horizons `σ = n` in the optional-horizon inequality. -/
lemma IsOptionallyARLValid.isFixedHorizonARLValid {Pcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) {γ : ℝ≥0∞} {T : (ℕ → 𝓧) → WithTop ℕ}
    (hT : IsOptionallyARLValid Pcal γ T) (hARL : γ ≤ robustARL Pcal T) :
    IsFixedHorizonARLValid Pcal γ T := by
  refine ⟨hT.1, hARL, fun n _ P hPm ↦ ?_⟩
  have := hP P hPm
  have h := hT.2 P hPm (fun _ ↦ (n : WithTop ℕ)) (isStoppingTime_natCast n)
  have hset : {ω | T ω ≤ (n : WithTop ℕ) ∧ T ω < ⊤} = {ω | T ω ≤ n} := by
    ext ω
    exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, lt_of_le_of_lt h (WithTop.natCast_lt_top n)⟩⟩
  rw [hset] at h
  refine h.trans_eq ?_
  simp only [lintegral_const, measure_univ, mul_one]
  exact congrArg (· / γ) (ENat.toENNReal_coe n)

/-! ### The calibrated restarted e-detector -/

/-- **The calibrated restarted block-bet e-detector** [Ram26, (4.15)], with the deterministic
clock of [Ram26, Remark 4.13]: `(1 - ρ) D_t + ρ t`, `ρ = 1 / (1 + η)`, for the restarted
block-bet e-detector `D` of the bets `V i` of `len i` observations with weights `w i`. -/
noncomputable def calibratedDetector (len : ℕ → ℕ) (V : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ≥0∞)
    (w : ℕ → ℝ≥0∞) (η : ℝ) : ℕ → (ℕ → 𝓧) → ℝ≥0∞ :=
  calibrateDetector (ENNReal.ofReal (1 + η))⁻¹ (blockRestartDetector len V w)

variable {len : ℕ → ℕ} {V : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ≥0∞} {w : ℕ → ℝ≥0∞}

/-- The calibrated restarted block-bet process is an e-detector [Ram26, proof of Theorem 4.6]. -/
lemma isEDetector_calibratedDetector {Pcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hV : ∀ i, IsEVar (V i) (sampleNull Pcal (len i)))
    (hw : ∑' i, w i ≤ 1) {η : ℝ} (hη : 0 ≤ η) :
    IsEDetector (calibratedDetector len V w η) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      (iidNull Pcal) :=
  (isEDetector_blockRestartDetector hP hV hw).calibrateDetector
    (ENNReal.inv_le_one.2 (ENNReal.one_le_ofReal.2 (by linarith)))

omit [MeasurableSpace 𝓧] in
/-- The calibrated restarted block-bet e-detector vanishes at time `0`. -/
lemma calibratedDetector_zero (len : ℕ → ℕ) (V : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ≥0∞)
    (w : ℕ → ℝ≥0∞) (η : ℝ) (ω : ℕ → 𝓧) : calibratedDetector len V w η 0 ω = 0 :=
  calibrateDetector_zero _ (blockRestartDetector_zero len V w ω)

/-- `1 - 1 / (1 + η) = η / (1 + η)`, in `ℝ≥0∞`. -/
lemma one_sub_inv_ofReal_one_add {η : ℝ} (hη : 0 < η) :
    1 - (ENNReal.ofReal (1 + η))⁻¹ = ENNReal.ofReal (η / (1 + η)) := by
  rw [← ENNReal.ofReal_inv_of_pos (by linarith), ← ENNReal.ofReal_one,
    ← ENNReal.ofReal_sub _ (inv_nonneg.2 (by linarith))]
  congr 1
  field_simp
  ring

omit [MeasurableSpace 𝓧] in
/-- **The deterministic clock bounds the alarm time** [Ram26, Remark 4.13]: the threshold rule of
the calibrated e-detector at `γ ≥ 1` rings by the time `⌈(1 + η) γ⌉`. -/
lemma hittingAfter_calibratedDetector_le {η : ℝ} (hη : 0 < η) {γ : ℝ} (hγ : 1 ≤ γ)
    (ω : ℕ → 𝓧) :
    hittingAfter (calibratedDetector len V w η) (Ici (ENNReal.ofReal γ)) 1 ω ≤
      (⌈(1 + η) * γ⌉₊ : ℕ) := by
  refine hittingAfter_calibrateDetector_le_of_le_mul
    (Nat.one_le_ceil_iff.2 (by positivity)) ?_ ω
  have h1 : ENNReal.ofReal (1 + η) ≠ 0 := (ENNReal.ofReal_pos.2 (by linarith)).ne'
  calc ENNReal.ofReal γ
      = (ENNReal.ofReal (1 + η))⁻¹ * ENNReal.ofReal ((1 + η) * γ) := by
        rw [ENNReal.ofReal_mul (by linarith), ENNReal.inv_mul_cancel_left h1 ENNReal.ofReal_ne_top]
    _ ≤ (ENNReal.ofReal (1 + η))⁻¹ * (⌈(1 + η) * γ⌉₊ : ℕ) := by
        gcongr
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (Nat.le_ceil _)

/-- **Calibrated average run lengths** [Ram26, (4.7)]: the threshold family of the calibrated
e-detector has `γ ≤ 𝔼_{P^∞} T_γ ≤ (1 + η) γ + 1` under every member of the null. -/
lemma isCalibratedARL_calibratedDetector {Pcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hV : ∀ i, IsEVar (V i) (sampleNull Pcal (len i)))
    (hw : ∑' i, w i ≤ 1) {η : ℝ} (hη : 0 < η) :
    IsCalibratedARL Pcal η
      (fun γ ↦ hittingAfter (calibratedDetector len V w η) (Ici (ENNReal.ofReal γ)) 1) := by
  intro γ hγ
  have hD := isEDetector_calibratedDetector hP hV hw hη.le
  refine ⟨le_iInf₂ fun P hPm ↦ ?_, iSup₂_le fun P hPm ↦ ?_⟩
  · have := hP P hPm
    exact hD.le_lintegral_hittingAfter (infinitePi_mem_iidNull hPm) _ 1
  · have := hP P hPm
    calc ∫⁻ ω, ENat.toENNReal (hittingAfter (calibratedDetector len V w η)
          (Ici (ENNReal.ofReal γ)) 1 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P)
        ≤ ∫⁻ _, ENat.toENNReal ((⌈(1 + η) * γ⌉₊ : ℕ) : ℕ∞)
            ∂Measure.infinitePi (fun _ : ℕ ↦ P) :=
          lintegral_mono fun ω ↦ ENat.toENNReal_le.2 (hittingAfter_calibratedDetector_le hη hγ ω)
      _ = (⌈(1 + η) * γ⌉₊ : ℝ≥0∞) := by simp
      _ ≤ ENNReal.ofReal ((1 + η) * γ + 1) := by
          rw [← ENNReal.ofReal_natCast]
          exact ENNReal.ofReal_le_ofReal (Nat.ceil_lt_add_one (by positivity)).le

/-- The null-law average run lengths of the calibrated e-detector are finite. -/
lemma lintegral_hittingAfter_calibratedDetector_ne_top {η : ℝ} (hη : 0 < η) {γ : ℝ}
    (hγ : 1 ≤ γ) (P : Measure 𝓧) [IsProbabilityMeasure P] :
    ∫⁻ ω, ENat.toENNReal (hittingAfter (calibratedDetector len V w η)
      (Ici (ENNReal.ofReal γ)) 1 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≠ ⊤ := by
  refine ne_top_of_le_ne_top (b := ∫⁻ _, ENat.toENNReal ((⌈(1 + η) * γ⌉₊ : ℕ) : ℕ∞)
    ∂Measure.infinitePi (fun _ : ℕ ↦ P)) (by simp)
    (lintegral_mono fun ω ↦ ENat.toENNReal_le.2 (hittingAfter_calibratedDetector_le hη hγ ω))

omit [MeasurableSpace 𝓧] in
/-- **The detection delay, pathwise** [Ram26, (4.17)]: after the first `k` observations `x`, if the
weighted product of the bet `V i` over the first `q ≥ 1` blocks of the post-change sequence `y`
reaches `γ / (1 - ρ)`, the calibrated e-detector reaches `γ` by the time `k + q (len i)`. -/
lemma hittingAfter_calibratedDetector_appendSeq_le {η : ℝ} (hη : 0 < η) {γ : ℝ} {i : ℕ}
    (hlen : len i ≠ 0) {k : ℕ} (x : Fin k → 𝓧) (y : ℕ → 𝓧) {q : ℕ} (hq : q ≠ 0)
    (h : ENNReal.ofReal γ ≤
      ENNReal.ofReal (η / (1 + η)) * (w i * seqBlockProd (len i) (V i) q y)) :
    hittingAfter (calibratedDetector len V w η) (Ici (ENNReal.ofReal γ)) 1 (appendSeq x y) ≤
      ((k + q * len i : ℕ) : WithTop ℕ) := by
  have hpos := Nat.mul_pos (Nat.pos_of_ne_zero hq) (Nat.pos_of_ne_zero hlen)
  refine hittingAfter_calibrateDetector_le_of_le (by omega) ?_
  rw [one_sub_inv_ofReal_one_add hη]
  refine h.trans (mul_le_mul_right ?_ _)
  have := le_blockRestartDetector (w := w) (V := V) i k hq hlen (appendSeq x y)
  rwa [shift_iterate_appendSeq] at this

/-- **The detection delay from a number of post-change blocks** [Ram26, (4.17)]. Let `σ y` be,
for each post-change sequence `y`, a number `q ≥ 1` of blocks of `len i` observations after which
the weighted product of the bet `V i` reaches `γ / (1 - ρ)` (or `∞`). Then the threshold rule at
`γ` of the calibrated e-detector has robust Lorden delay at most `len i 𝔼_{Q^∞} σ`: after any
change and any pre-change history, the alarm rings at most `len i σ y` observations after the
change. -/
lemma lordenDelay_calibratedDetector_le_of_hitting (Pcal : Set (Measure 𝓧)) {η : ℝ} (hη : 0 < η)
    {γ : ℝ} {i : ℕ} (hlen : len i ≠ 0) (Q : Measure 𝓧) {σ : (ℕ → 𝓧) → WithTop ℕ}
    (hσ : ∀ (y : ℕ → 𝓧) (q : ℕ), σ y = q → q ≠ 0 ∧
      ENNReal.ofReal γ ≤ ENNReal.ofReal (η / (1 + η)) * (w i * seqBlockProd (len i) (V i) q y)) :
    lordenDelay Pcal Q (hittingAfter (calibratedDetector len V w η) (Ici (ENNReal.ofReal γ)) 1) ≤
      (len i : ℝ≥0∞) * ∫⁻ y, ENat.toENNReal (σ y) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
  have hpath (k : ℕ) (x : Fin k → 𝓧) (y : ℕ → 𝓧) :
      ENat.toENNReal (hittingAfter (calibratedDetector len V w η) (Ici (ENNReal.ofReal γ)) 1
        (appendSeq x y)) - k ≤ (len i : ℝ≥0∞) * ENat.toENNReal (σ y) := by
    induction hσy : σ y using WithTop.recTopCoe with
    | top =>
      calc _ ≤ ⊤ := le_top
        _ = (len i : ℝ≥0∞) * ⊤ := (ENNReal.mul_top (by exact_mod_cast hlen)).symm
        _ = _ := rfl
    | coe q =>
      obtain ⟨hq, h⟩ := hσ y q hσy
      have hT := hittingAfter_calibratedDetector_appendSeq_le hη hlen x y hq h
      rw [tsub_le_iff_left]
      calc ENat.toENNReal (hittingAfter (calibratedDetector len V w η) (Ici (ENNReal.ofReal γ)) 1
            (appendSeq x y))
          ≤ ENat.toENNReal ((k + q * len i : ℕ) : WithTop ℕ) := ENat.toENNReal_le.2 hT
        _ = (k : ℝ≥0∞) + len i * ENat.toENNReal ((q : WithTop ℕ)) := by
            have h1 : ENat.toENNReal ((k + q * len i : ℕ) : WithTop ℕ) =
                ((k + q * len i : ℕ) : ℝ≥0∞) := ENat.toENNReal_coe _
            have h2 : ENat.toENNReal ((q : ℕ) : WithTop ℕ) = (q : ℝ≥0∞) := ENat.toENNReal_coe _
            rw [h1, h2]
            push_cast
            ring
  calc lordenDelay Pcal Q (hittingAfter (calibratedDetector len V w η) (Ici (ENNReal.ofReal γ)) 1)
      ≤ ∫⁻ y, (len i : ℝ≥0∞) * ENat.toENNReal (σ y) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) :=
        lordenDelay_le_of_forall hpath
    _ = (len i : ℝ≥0∞) * ∫⁻ y, ENat.toENNReal (σ y) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) :=
        lintegral_const_mul' _ _ (ENNReal.natCast_ne_top _)

/-- **Wald's bound on the detection delay** [Ram26, (4.17), (4.18)]. Let `V i = exp (g)` with
`g ≤ C` on `len i ≥ 1` observations and `a = 𝔼_{Q^{len i}} g > 0`, and let `c₀ = η / (1 + η) w_i`.
For `γ ≥ 1`, the threshold rule of the calibrated e-detector at `γ` has robust Lorden delay at
most `len i (log γ - log c₀ + C) / a` under `Q`: after any change, the walk of the values of `g`
on the post-change blocks reaches `log (γ / c₀) > 0` after at most `(log (γ / c₀) + C) / a` blocks
in expectation, and then the e-detector has reached `γ`. -/
lemma lordenDelay_calibratedDetector_le (Pcal : Set (Measure 𝓧)) {η : ℝ} (hη : 0 < η) {γ : ℝ}
    (hγ : 1 ≤ γ) {i : ℕ} (hlen : len i ≠ 0) (hw0 : w i ≠ 0) (hw1 : w i ≤ 1)
    {g : (Fin (len i) → 𝓧) → ℝ} (hg : Measurable g)
    (hgV : ∀ x, V i x = ENNReal.ofReal (Real.exp (g x))) {C : ℝ} (hgC : ∀ x, g x ≤ C)
    (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (ha : 0 < ∫ x, g x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)) :
    lordenDelay Pcal Q (hittingAfter (calibratedDetector len V w η) (Ici (ENNReal.ofReal γ)) 1) ≤
      ENNReal.ofReal (len i * ((Real.log γ - Real.log (η / (1 + η) * (w i).toReal) + C) /
        ∫ x, g x ∂Measure.pi (fun _ : Fin (len i) ↦ Q))) := by
  set a := ∫ x, g x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)
  have hwtop : w i ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top hw1
  have hw_pos : 0 < (w i).toReal := ENNReal.toReal_pos hw0 hwtop
  have hw_le : (w i).toReal ≤ 1 := ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using hw1)
  set c₀ := η / (1 + η) * (w i).toReal
  have hc₀ : 0 < c₀ := by positivity
  have hc₀1 : c₀ < 1 := by
    have : η / (1 + η) < 1 := by rw [div_lt_one (by linarith)]; linarith
    calc c₀ ≤ η / (1 + η) * 1 := mul_le_mul_of_nonneg_left hw_le (by positivity)
      _ < 1 := by linarith
  set b := Real.log γ - Real.log c₀
  have hb : 0 < b := by
    have := Real.log_neg hc₀ hc₀1
    have := Real.log_nonneg hγ
    simp only [b]
    linarith
  have hVfun : V i = fun x ↦ ENNReal.ofReal (Real.exp (g x)) := funext hgV
  -- the number of post-change blocks the walk of the values of `g` needs to reach `b`
  refine (lordenDelay_calibratedDetector_le_of_hitting Pcal hη hlen Q
    (σ := hittingAfter (fun q y ↦ ∑ r ∈ Finset.range q, g (seqBlock (len i) r y)) (Ici b) 0)
    fun y q hσ ↦ ?_).trans ?_
  · have hne : hittingAfter (fun q y ↦ ∑ r ∈ Finset.range q, g (seqBlock (len i) r y))
        (Ici b) 0 y ≠ ⊤ := by
      rw [hσ]
      exact WithTop.natCast_ne_top q
    have hmem := hittingAfter_mem_set_of_ne_top hne
    rw [hσ, WithTop.untopA_natCast] at hmem
    refine ⟨fun hq ↦ ?_, ?_⟩
    · subst hq
      simp only [Finset.range_zero, Finset.sum_empty, mem_Ici] at hmem
      linarith
    -- the e-detector has reached `γ` at the end of the block `q`
    rw [hVfun, seqBlockProd_ofReal_exp, ← ENNReal.ofReal_toReal hwtop,
      ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
      ← mul_assoc]
    refine ENNReal.ofReal_le_ofReal ?_
    have hexp : Real.exp b ≤ Real.exp (∑ r ∈ Finset.range q, g (seqBlock (len i) r y)) :=
      Real.exp_le_exp.2 hmem
    have hγb : γ = c₀ * Real.exp b := by
      simp only [b, Real.exp_sub, Real.exp_log (by linarith : (0 : ℝ) < γ), Real.exp_log hc₀]
      field_simp
    rw [hγb]
    gcongr
  calc (len i : ℝ≥0∞) * ∫⁻ y, ENat.toENNReal (hittingAfter (fun q y ↦ ∑ r ∈ Finset.range q,
        g (seqBlock (len i) r y)) (Ici b) 0 y) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
      ≤ (len i : ℝ≥0∞) * ENNReal.ofReal ((b + C) / a) := by
        gcongr
        exact lintegral_hittingAfter_sum_seqBlock_le (fun _ ↦ Q) hg hgC ha (fun _ ↦ le_rfl) b
    _ = ENNReal.ofReal (len i * ((b + C) / a)) := by
        rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]

/-! ### Power-one testing gives change detection -/

/-- The weights `2⁻¹ ^ (i + 1)` have sum `1`. -/
lemma tsum_inv_two_pow_succ : ∑' i : ℕ, (2⁻¹ : ℝ≥0∞) ^ (i + 1) = 1 := by
  rw [ENNReal.tsum_geometric_add_one, ENNReal.one_sub_inv_two, inv_inv,
    ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- **Bets from finite-block certificates** [Ram26, proof of Theorem 4.6]: certificates give, by
[Ram26, Theorem 3.1], countably many bets `exp (g i)` on `len i ≥ 1` observations, e-variables for
the sample nulls, with `g i ≤ log 2` and one of positive mean under every alternative. -/
lemma exists_bets_of_hasFiniteBlockCertificates {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (h : HasFiniteBlockCertificates Pcal Qcal) :
    ∃ (len : ℕ → ℕ) (g : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ), (∀ i, len i ≠ 0) ∧
      (∀ i, Measurable (g i)) ∧ (∀ i x, g i x ≤ Real.log 2) ∧
      (∀ i, IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (g i x))) (sampleNull Pcal (len i))) ∧
      ∀ Q ∈ Qcal, ∃ i, 0 < ∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q) := by
  obtain ⟨n₀, φ, q, hn₀, hφ, -, hcert⟩ := exists_tests_of_hasFiniteBlockCertificates hQ h
  obtain ⟨n, h, hn, hh, hnull, hpos⟩ := exists_scores_of_tests hP hQ hn₀ hφ fun Q hQm ↦
    let ⟨m, h1, h2⟩ := hcert Q hQm
    ⟨m, h1.trans_lt (EReal.coe_lt_coe_iff.2 h2)⟩
  obtain ⟨len, g, hlen, hgm, hgb, hge, hgpos⟩ :=
    exists_bets_of_scores hP (fun m ↦ (hh m).1) (fun m ↦ (hh m).2) hnull
  refine ⟨len, g, fun i ↦ ?_, hgm, fun i x ↦ (le_abs_self _).trans (hgb i x), hge,
    fun Q hQm ↦ ?_⟩
  · obtain ⟨m, hm⟩ := hlen i
    have := hn m
    omega
  · have := hQ Q hQm
    obtain ⟨m, hm⟩ := hpos Q hQm
    obtain ⟨i, -, hi⟩ := hgpos Q m hm
    exact ⟨i, hi⟩

/-- `A + B log γ < γ` for all large `γ`. -/
lemma eventually_add_mul_log_lt (A B : ℝ) : ∀ᶠ γ : ℝ in atTop, A + B * Real.log γ < γ := by
  have h := (Real.isLittleO_log_id_atTop.const_mul_left B).bound (by norm_num : (0 : ℝ) < 1 / 2)
  filter_upwards [h, eventually_gt_atTop (2 * |A|), eventually_ge_atTop 0] with γ hγ hA h0
  rw [Real.norm_eq_abs, Real.norm_eq_abs, id, abs_of_nonneg h0] at hγ
  have := le_abs_self A
  have := le_abs_self (B * Real.log γ)
  linarith

/-- **The construction of [Ram26, proof of Theorem 4.6], (i) ⇒ (ii)**: from finite-block
certificates, for every `η > 0`, the calibrated restarted e-detector of the bets of
`exists_bets_of_hasFiniteBlockCertificates`, with the weights `2⁻¹ ^ (i + 1)`, has a calibrated,
optionally ARL-valid threshold family with robust Lorden delay `A_{Q,η} + B_Q log γ`, `B_Q`
independent of `η`, and delay below the robust average run length for all large `γ`. -/
lemma exists_detector_of_hasFiniteBlockCertificates {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (h : HasFiniteBlockCertificates Pcal Qcal) :
    ∃ B : Measure 𝓧 → ℝ, ∀ η : ℝ, 0 < η → ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D
        (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧ (∀ ω, D 0 ω = 0) ∧
      (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1)) ∧
      IsCalibratedARL Pcal η (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ∧
      (∀ γ : ℝ, 1 ≤ γ → ∀ P ∈ Pcal, ∫⁻ ω, ENat.toENNReal ((hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1) ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≠ ⊤) ∧
      ∀ Q ∈ Qcal, (∃ A : ℝ, ∀ γ : ℝ, 2 ≤ γ →
          lordenDelay Pcal Q (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ≤ ENNReal.ofReal
              (A + B Q * Real.log γ)) ∧
        ∀ᶠ γ in atTop, lordenDelay Pcal Q (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) <
            robustARL Pcal (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) := by
  obtain ⟨len, g, hlen, hgm, hgb, hge, hgpos⟩ := exists_bets_of_hasFiniteBlockCertificates hP hQ h
  set V : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ≥0∞ := fun i x ↦ ENNReal.ofReal (Real.exp (g i x))
  set w : ℕ → ℝ≥0∞ := fun i ↦ 2⁻¹ ^ (i + 1)
  have hw : ∑' i, w i ≤ 1 := tsum_inv_two_pow_succ.le
  have hw0 (i : ℕ) : w i ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  have hw1 (i : ℕ) : w i ≤ 1 := pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two)
  -- for each alternative, a bet of positive mean
  set iQ : Measure 𝓧 → ℕ := fun Q ↦
    Classical.epsilon fun i ↦ 0 < ∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)
  have hiQ (Q : Measure 𝓧) (hQm : Q ∈ Qcal) :
      0 < ∫ x, g (iQ Q) x ∂Measure.pi (fun _ : Fin (len (iQ Q)) ↦ Q) :=
    Classical.epsilon_spec (hgpos Q hQm)
  refine ⟨fun Q ↦ len (iQ Q) / ∫ x, g (iQ Q) x ∂Measure.pi (fun _ : Fin (len (iQ Q)) ↦ Q),
    fun η hη ↦ ?_⟩
  have hD := isEDetector_calibratedDetector (V := V) hP hge hw hη.le
  have hcal := isCalibratedARL_calibratedDetector (V := V) hP hge hw hη
  refine ⟨calibratedDetector len V w η, hD, calibratedDetector_zero len V w η,
    fun γ hγ ↦ isOptionallyARLValid_hittingAfter hD (ENNReal.ofReal_pos.2 (by linarith)).ne'
      ENNReal.ofReal_ne_top, hcal, fun γ hγ P hPm ↦ ?_, fun Q hQm ↦ ?_⟩
  · have := hP P hPm
    exact lintegral_hittingAfter_calibratedDetector_ne_top hη hγ P
  have := hQ Q hQm
  set i := iQ Q
  set a := ∫ x, g i x ∂Measure.pi (fun _ : Fin (len i) ↦ Q)
  have ha : 0 < a := hiQ Q hQm
  set A := len i * (Real.log 2 - Real.log (η / (1 + η) * (w i).toReal)) / a
  have hdelay (γ : ℝ) (hγ : 1 ≤ γ) : lordenDelay Pcal Q (hittingAfter
      (calibratedDetector len V w η) (Ici (ENNReal.ofReal γ)) 1) ≤
        ENNReal.ofReal (A + len i / a * Real.log γ) := by
    have key (L c d b a : ℝ) (ha : a ≠ 0) :
        L * ((b - c + d) / a) = L * (d - c) / a + L / a * b := by
      field_simp
      ring
    refine (lordenDelay_calibratedDetector_le Pcal hη hγ (hlen i) (hw0 i) (hw1 i) (hgm i)
      (fun x ↦ rfl) (hgb i) Q ha).trans_eq ?_
    congr 1
    exact key _ _ _ _ _ ha.ne'
  refine ⟨⟨A, fun γ hγ ↦ hdelay γ (by linarith)⟩, ?_⟩
  filter_upwards [eventually_add_mul_log_lt A (len i / a), eventually_ge_atTop 1] with γ hlt hγ
  calc lordenDelay Pcal Q (hittingAfter (calibratedDetector len V w η) (Ici (ENNReal.ofReal γ)) 1)
      ≤ ENNReal.ofReal (A + len i / a * Real.log γ) := hdelay γ hγ
    _ < ENNReal.ofReal γ := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hlt
    _ ≤ robustARL Pcal (hittingAfter (calibratedDetector len V w η)
          (Ici (ENNReal.ofReal γ)) 1) := (hcal γ hγ).1

/-- **Logarithmic delays are `o(γ)`** [Ram26, proof of Theorem 4.6, (ii) ⇒ (iii)]. -/
lemma tendsto_div_of_le_add_mul_log {f : ℝ → ℝ≥0∞} {A B : ℝ}
    (h : ∀ γ : ℝ, 2 ≤ γ → f γ ≤ ENNReal.ofReal (A + B * Real.log γ)) :
    Tendsto (fun γ ↦ f γ / ENNReal.ofReal γ) atTop (nhds 0) := by
  have hlim : Tendsto (fun γ : ℝ ↦ (A + B * Real.log γ) / γ) atTop (nhds 0) := by
    have h1 : Tendsto (fun γ : ℝ ↦ A / γ) atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    have h2 : Tendsto (fun γ : ℝ ↦ B * (Real.log γ / γ)) atTop (nhds 0) := by
      simpa using (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero).const_mul B
    simpa [add_div, mul_div_assoc] using h1.add h2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using ENNReal.tendsto_ofReal hlim) (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 2] with γ hγ
  rw [ENNReal.ofReal_div_of_pos (by linarith)]
  exact ENNReal.div_le_div_right (h γ hγ) _

/-! ### Change detection gives power-one tests -/

/-- `appendSeq x y` is measurable in the history `x`. -/
lemma measurable_appendSeq_left {k : ℕ} (y : ℕ → 𝓧) :
    Measurable fun x : Fin k → 𝓧 ↦ appendSeq x y := by
  refine Measurable.of_eval fun n ↦ ?_
  by_cases h : n < k
  · simp only [appendSeq, h, ↓reduceDIte]
    exact measurable_pi_apply _
  · simp only [appendSeq, h, ↓reduceDIte]
    exact measurable_const

/-- **From an alarm to a test** [Ram26, (4.19)–(4.22)]. Let `T` be an alarm time that is
fixed-horizon ARL-valid at an integer scale `γ ≥ 1`. The test
`φ = (1 / γ) ∑_{t < γ} 𝟙{T ≤ t}` of the first `γ` observations has size at most
`(γ - 1) / (2 γ) < 1 / 2`, and its mean exceeds `1 / 2` under the `γ`-sample law of every
probability measure `Q` with `𝔼_{Q^∞} T < γ / 2`. -/
lemma exists_test_of_isFixedHorizonARLValid [Nonempty 𝓧] {Pcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) {γ : ℕ} (hγ : 1 ≤ γ)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsFixedHorizonARLValid Pcal (γ : ℝ≥0∞) T) :
    ∃ φ : (Fin γ → 𝓧) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      testSize Pcal γ φ < ((1 / 2 : ℝ) : EReal) ∧
      ∀ Q : Measure 𝓧, IsProbabilityMeasure Q →
        ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) < (γ : ℝ≥0∞) / 2 →
          1 / 2 < ∫ x, φ x ∂Measure.pi (fun _ : Fin γ ↦ Q) := by
  obtain ⟨a⟩ := ‹Nonempty 𝓧›
  have hγ0 : (0 : ℝ) < γ := by exact_mod_cast hγ
  -- the alarm events and the extension of `γ` observations to a sequence
  set A : ℕ → Set (ℕ → 𝓧) := fun t ↦ {ω | T ω ≤ (t : WithTop ℕ)}
  have hAm (t : ℕ) : MeasurableSet (A t) := Filtration.le _ _ _ (hT.1.1.measurableSet_le t)
  set ext : (Fin γ → 𝓧) → ℕ → 𝓧 := fun x ↦ appendSeq x (fun _ ↦ a)
  have hext : Measurable ext := measurable_appendSeq_left _
  set φ : (Fin γ → 𝓧) → ℝ := fun x ↦
    (γ : ℝ)⁻¹ * ∑ t ∈ Finset.range γ, (A t).indicator (1 : (ℕ → 𝓧) → ℝ) (ext x)
  have hφm : Measurable φ := (Finset.measurable_sum _ fun t _ ↦
    (measurable_const.indicator (hAm t)).comp hext).const_mul _
  -- on the first `γ` observations of a sequence, `φ` reads the alarm events of the sequence
  have hφ_init (ω : ℕ → 𝓧) : φ (initSeg γ ω) =
      (γ : ℝ)⁻¹ * ∑ t ∈ Finset.range γ, (A t).indicator (1 : (ℕ → 𝓧) → ℝ) ω := by
    refine congrArg _ (Finset.sum_congr rfl fun t ht ↦ ?_)
    have hmem : ext (initSeg γ ω) ∈ A t ↔ ω ∈ A t :=
      (hT.1.1.measurableSet_le t).dependsOn_of_piLT fun j hj ↦ by
        have hjγ : j < γ := hj.trans (Finset.mem_range.1 ht)
        simp [ext, appendSeq, hjγ, initSeg_apply]
    by_cases hω : ω ∈ A t
    · rw [indicator_of_mem hω, indicator_of_mem (hmem.2 hω)]
      rfl
    · rw [indicator_of_notMem hω, indicator_of_notMem (mt hmem.1 hω)]
  -- the mean of `φ` under a `γ`-sample law
  have hint (R : Measure 𝓧) [IsProbabilityMeasure R] : ∫ x, φ x ∂Measure.pi (fun _ : Fin γ ↦ R) =
      (γ : ℝ)⁻¹ * ∑ t ∈ Finset.range γ, (Measure.infinitePi (fun _ : ℕ ↦ R) (A t)).toReal := by
    rw [← (measurePreserving_initSeg R γ).map_eq,
      integral_map (measurable_initSeg γ).aemeasurable hφm.aestronglyMeasurable]
    simp_rw [hφ_init]
    rw [integral_const_mul, integral_finsetSum (f := fun t ↦ (A t).indicator (1 : (ℕ → 𝓧) → ℝ))
      _ fun t _ ↦ (integrable_const (1 : ℝ)).indicator (hAm t)]
    simp_rw [integral_indicator_one (hAm _), measureReal_def]
  refine ⟨φ, hφm, fun x ↦ ⟨?_, ?_⟩, ?_, fun Q hQ hQT ↦ ?_⟩
  · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun t _ ↦ indicator_nonneg
      (fun _ _ ↦ zero_le_one) _)
  · rw [inv_mul_le_iff₀ hγ0, mul_one]
    calc ∑ t ∈ Finset.range γ, (A t).indicator (1 : (ℕ → 𝓧) → ℝ) (ext x)
          ≤ ∑ t ∈ Finset.range γ, (1 : ℝ) :=
          Finset.sum_le_sum fun t _ ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) _
      _ = γ := by simp
  · -- the size: `P^∞(T ≤ t) ≤ t / γ`
    have hS : (∑ t ∈ Finset.range γ, (t : ℝ)) * 2 = γ * (γ - 1) := by
      have h := Finset.sum_range_id_mul_two γ
      have h' : ((∑ t ∈ Finset.range γ, t : ℕ) : ℝ) * 2 = (γ : ℝ) * ((γ - 1 : ℕ) : ℝ) := by
        exact_mod_cast h
      rwa [Nat.cast_sum, Nat.cast_sub hγ, Nat.cast_one] at h'
    have hsize : ∀ P ∈ Pcal, ∫ x, φ x ∂Measure.pi (fun _ : Fin γ ↦ P) ≤ (γ - 1) / (2 * γ) := by
      intro P hPm
      have := hP P hPm
      rw [hint P]
      have hle (t : ℕ) : (Measure.infinitePi (fun _ : ℕ ↦ P) (A t)).toReal ≤ t / γ := by
        rcases Nat.eq_zero_or_pos t with rfl | ht
        · -- no alarm at time `0`
          have hA0 : A 0 = ∅ := by
            ext ω
            simp only [A, mem_ofPred_eq, mem_empty_iff_false, iff_false, not_le]
            exact lt_of_lt_of_le (by simp) (hT.1.2 ω)
          simp [hA0]
        · have h := hT.2.2 t ht P hPm
          have hne : (t : ℝ≥0∞) / γ ≠ ⊤ := ENNReal.div_ne_top (ENNReal.natCast_ne_top t)
            (by exact_mod_cast (by omega : γ ≠ 0))
          calc (Measure.infinitePi (fun _ : ℕ ↦ P) (A t)).toReal
              ≤ ((t : ℝ≥0∞) / γ).toReal := ENNReal.toReal_mono hne h
            _ = t / γ := by rw [ENNReal.toReal_div]; simp
      calc (γ : ℝ)⁻¹ * ∑ t ∈ Finset.range γ, (Measure.infinitePi (fun _ : ℕ ↦ P) (A t)).toReal
          ≤ (γ : ℝ)⁻¹ * ∑ t ∈ Finset.range γ, (t : ℝ) / γ := by gcongr with t; exact hle t
        _ = (γ - 1) / (2 * γ) := by
          rw [← Finset.sum_div]
          field_simp
          linarith
    calc testSize Pcal γ φ ≤ (((γ - 1) / (2 * γ) : ℝ) : EReal) :=
          iSup₂_le fun P hPm ↦ EReal.coe_le_coe_iff.2 (hsize P hPm)
      _ < ((1 / 2 : ℝ) : EReal) := by
          refine EReal.coe_lt_coe_iff.2 ?_
          rw [div_lt_iff₀ (by positivity)]
          linarith
  · -- the power: `∑_{t < γ} 𝟙{T ≤ t} + T ≥ γ`
    have hpt (ω : ℕ → 𝓧) : (γ : ℝ≥0∞) ≤
        ∑ t ∈ Finset.range γ, (A t).indicator (1 : (ℕ → 𝓧) → ℝ≥0∞) ω + ENat.toENNReal (T ω) := by
      by_cases htop : T ω = ⊤
      · have h : ENat.toENNReal (T ω) = ⊤ := by rw [htop]; rfl
        rw [h, add_top]
        exact le_top
      obtain ⟨k, hTω⟩ : ∃ k : ℕ, T ω = k := ⟨_, (WithTop.natCast_untopA htop).symm⟩
      have hk : ENat.toENNReal (T ω) = (k : ℝ≥0∞) := by rw [hTω]; exact ENat.toENNReal_coe k
      rw [hk]
      rcases le_or_gt γ k with hγk | hkγ
      · exact le_add_left (by exact_mod_cast hγk)
      calc (γ : ℝ≥0∞) = ((Finset.Ico k γ).card : ℝ≥0∞) + k := by
            rw [Nat.card_Ico]
            exact_mod_cast (Nat.sub_add_cancel hkγ.le).symm
        _ = ∑ t ∈ Finset.Ico k γ, (A t).indicator (1 : (ℕ → 𝓧) → ℝ≥0∞) ω + k := by
            congr 1
            rw [Finset.card_eq_sum_ones, Nat.cast_sum]
            refine Finset.sum_congr rfl fun t ht ↦ ?_
            rw [indicator_of_mem]
            · simp
            · simp only [A, mem_ofPred_eq, hTω]
              exact Nat.cast_le.2 (Finset.mem_Ico.1 ht).1
        _ ≤ ∑ t ∈ Finset.range γ, (A t).indicator (1 : (ℕ → 𝓧) → ℝ≥0∞) ω + k := by
            gcongr
            exact fun t ht ↦ Finset.mem_range.2 (Finset.mem_Ico.1 ht).2
    set μ := Measure.infinitePi (fun _ : ℕ ↦ Q)
    have hE := hQT
    have hEtop : ∫⁻ ω, ENat.toENNReal (T ω) ∂μ ≠ ⊤ :=
      (hE.trans (ENNReal.div_lt_top (ENNReal.natCast_ne_top γ) two_ne_zero)).ne
    have hlow : (γ : ℝ≥0∞) ≤ ∑ t ∈ Finset.range γ, μ (A t) + ∫⁻ ω, ENat.toENNReal (T ω) ∂μ := by
      calc (γ : ℝ≥0∞) = ∫⁻ _, (γ : ℝ≥0∞) ∂μ := by simp
        _ ≤ ∫⁻ ω, (∑ t ∈ Finset.range γ, (A t).indicator (1 : (ℕ → 𝓧) → ℝ≥0∞) ω +
            ENat.toENNReal (T ω)) ∂μ :=
            lintegral_mono hpt
        _ = ∑ t ∈ Finset.range γ, μ (A t) + ∫⁻ ω, ENat.toENNReal (T ω) ∂μ := by
            refine (lintegral_add_left (Finset.measurable_sum _ fun t _ ↦
              measurable_one.indicator (hAm t)) _).trans ?_
            congr 1
            rw [lintegral_finsetSum _ fun t _ ↦ measurable_one.indicator (hAm t)]
            simp_rw [lintegral_indicator_one (hAm _)]
    have hStop : ∑ t ∈ Finset.range γ, μ (A t) ≠ ⊤ :=
      ENNReal.sum_ne_top.2 fun t _ ↦ measure_ne_top μ _
    have hreal : (γ : ℝ) ≤ (∑ t ∈ Finset.range γ, μ (A t)).toReal +
        (∫⁻ ω, ENat.toENNReal (T ω) ∂μ).toReal := by
      rw [← ENNReal.toReal_add hStop hEtop]
      exact_mod_cast ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hStop, hEtop⟩) hlow
    have hEreal : (∫⁻ ω, ENat.toENNReal (T ω) ∂μ).toReal < γ / 2 := by
      have h := (ENNReal.toReal_lt_toReal hEtop (ENNReal.div_lt_top (ENNReal.natCast_ne_top γ)
        two_ne_zero).ne).2 hE
      rwa [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at h
    rw [hint Q, ← ENNReal.toReal_sum fun t _ ↦ measure_ne_top μ _, lt_inv_mul_iff₀ hγ0]
    linarith

/-- **Change detection gives power-one tests** [Ram26, proof of Theorem 4.6, (iv) ⇒ (i)]: if a
fixed-horizon ARL-valid family has, for every alternative `Q`, delay below `γ / 2` at one integer
scale `γ ≥ 3`, then finite-block certificates exist: the tests of
`exists_test_of_isFixedHorizonARLValid` at the integer scales have size below `1 / 2` and mean
above `1 / 2` under `Q`, since `𝔼_{Q^∞} T_γ ≤ J_Q(T_γ)`, and [Ram26, Theorem 3.1] applies. -/
lemma hasFiniteBlockCertificates_of_lordenDelay_lt {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    {T : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hT : ∀ γ : ℝ, 1 ≤ γ → IsFixedHorizonARLValid Pcal (ENNReal.ofReal γ) (T γ))
    (hdelay : ∀ Q ∈ Qcal, ∃ γ : ℕ, 3 ≤ γ ∧ lordenDelay Pcal Q (T γ) < (γ : ℝ≥0∞) / 2) :
    HasFiniteBlockCertificates Pcal Qcal := by
  rcases isEmpty_or_nonempty 𝓧 with h𝓧 | h𝓧
  · -- no probability measure lives on an empty space: there is no alternative
    refine ⟨fun _ ↦ 1, fun _ ↦ ∅, fun _ ↦ le_rfl, fun _ ↦ MeasurableSet.empty, fun Q hQm ↦ ?_⟩
    have := hQ Q hQm
    have h1 := measure_univ (μ := Q)
    rw [Set.univ_eq_empty_iff.2 h𝓧, measure_empty] at h1
    exact absurd h1 zero_ne_one
  -- a test for every integer scale `m + 1`
  have hT' (m : ℕ) : IsFixedHorizonARLValid Pcal ((m + 1 : ℕ) : ℝ≥0∞) (T (m + 1 : ℕ)) := by
    have h := hT ((m + 1 : ℕ) : ℝ) (by exact_mod_cast Nat.succ_pos m)
    rwa [ENNReal.ofReal_natCast] at h
  choose φ hφm hφ01 hsize hpow using fun m : ℕ ↦
    exists_test_of_isFixedHorizonARLValid hP (Nat.succ_pos m) (hT' m)
  refine ((theorem_3_1 hP hQ).out 6 5).1 ?_
  refine ⟨fun m ↦ m + 1, φ, fun m ↦ Nat.succ_pos m, fun m ↦ ⟨hφm m, hφ01 m⟩, fun Q hQm ↦ ?_⟩
  obtain ⟨γ, hγ3, hγ⟩ := hdelay Q hQm
  have hγ' : γ - 1 + 1 = γ := by omega
  have hQi := hQ Q hQm
  refine ⟨γ - 1, ?_⟩
  rcases Pcal.eq_empty_or_nonempty with hPe | ⟨P, hPm⟩
  · simp [testSize, hPe]
  · have := hP P hPm
    refine (hsize (γ - 1)).trans (EReal.coe_lt_coe_iff.2 (hpow (γ - 1) Q hQi ?_))
    simp only [Nat.succ_eq_add_one, hγ']
    exact (lintegral_le_lordenDelay hPm Q _).trans_lt hγ

/-- **Power-one testing and i.i.d. change detectability** [Ram26, Theorem 4.6]: the following are
equivalent.
* (i) Finite-block certificates exist (the conditions of [Ram26, Theorem 3.1]).
* (ii) For some `B_Q` and every `η > 0`, an optionally ARL-valid family with calibrated average
  run lengths [Ram26, (4.7)] has `J_Q(T_γ) ≤ A_{Q,η} + B_Q log γ` for `γ ≥ 2` [Ram26, (4.8)].
* (iii) A fixed-horizon ARL-valid family has `J_Q(T_γ) / γ → 0` for every `Q ∈ 𝒬` [Ram26, (4.9)].
* (iv) A fixed-horizon ARL-valid family has, for every `Q ∈ 𝒬`, `J_Q(T_γ) < γ / 2` at some integer
  `γ ≥ 3` [Ram26, (4.10)]. -/
theorem theorem_4_6 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) :
    List.TFAE [
      HasFiniteBlockCertificates Pcal Qcal,
      ∃ B : Measure 𝓧 → ℝ, ∀ η : ℝ, 0 < η → ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ,
        (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (T γ)) ∧
            IsCalibratedARL Pcal η T ∧
        ∀ Q ∈ Qcal, ∃ A : ℝ, ∀ γ : ℝ, 2 ≤ γ →
          lordenDelay Pcal Q (T γ) ≤ ENNReal.ofReal (A + B Q * Real.log γ),
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ, (∀ γ : ℝ, 1 ≤ γ → IsFixedHorizonARLValid Pcal
          (ENNReal.ofReal γ) (T γ)) ∧
        ∀ Q ∈ Qcal, Tendsto (fun γ : ℝ ↦ lordenDelay Pcal Q (T γ) / ENNReal.ofReal γ) atTop
          (nhds 0),
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ, (∀ γ : ℝ, 1 ≤ γ → IsFixedHorizonARLValid Pcal
          (ENNReal.ofReal γ) (T γ)) ∧
        ∀ Q ∈ Qcal, ∃ γ : ℕ, 3 ≤ γ ∧ lordenDelay Pcal Q (T γ) < (γ : ℝ≥0∞) / 2] := by
  tfae_have 1 → 2 := fun h ↦ by
    obtain ⟨B, hB⟩ := exists_detector_of_hasFiniteBlockCertificates hP hQ h
    refine ⟨B, fun η hη ↦ ?_⟩
    obtain ⟨D, -, -, hvalid, hcal, -, hdelay⟩ := hB η hη
    exact ⟨_, hvalid, hcal, fun Q hQm ↦ (hdelay Q hQm).1⟩
  tfae_have 2 → 3 := fun ⟨_, hB⟩ ↦ by
    obtain ⟨T, hvalid, hcal, hdelay⟩ := hB 1 one_pos
    refine ⟨T, fun γ hγ ↦ (hvalid γ hγ).isFixedHorizonARLValid hP (hcal γ hγ).1,
      fun Q hQm ↦ ?_⟩
    obtain ⟨A, hA⟩ := hdelay Q hQm
    exact tendsto_div_of_le_add_mul_log hA
  tfae_have 3 → 4 := fun ⟨T, hvalid, hlim⟩ ↦ ⟨T, hvalid, fun Q hQm ↦ by
    have h := (hlim Q hQm).comp tendsto_natCast_atTop_atTop
    obtain ⟨γ, hγ, hγ3⟩ := ((h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 2⁻¹))).and
      (eventually_ge_atTop 3)).exists
    refine ⟨γ, hγ3, ?_⟩
    simp only [Function.comp_apply, ENNReal.ofReal_natCast] at hγ
    rw [ENNReal.div_lt_iff (Or.inl (by exact_mod_cast (by omega : γ ≠ 0)))
      (Or.inl (ENNReal.natCast_ne_top γ))] at hγ
    rwa [ENNReal.div_eq_inv_mul]⟩
  tfae_have 4 → 1 := fun ⟨T, hvalid, hdelay⟩ ↦
    hasFiniteBlockCertificates_of_lordenDelay_lt hP hQ hvalid hdelay
  tfae_finish

/-- **One common e-detector** [Ram26, Theorem 4.6]: if finite-block certificates exist, then for
every `η > 0` the family of (ii) can be the threshold family `T_γ = inf {t ≥ 1 | D_t ≥ γ}` of one
e-detector `D`, with finite null-law average run lengths and `J_Q(T_γ) < ARL_𝒫(T_γ)` for every
`Q ∈ 𝒬` and all large enough `γ`. -/
theorem theorem_4_6_detector {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal,
    IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
        (h : HasFiniteBlockCertificates Pcal Qcal) :
    ∃ B : Measure 𝓧 → ℝ, ∀ η : ℝ, 0 < η → ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D
        (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧ (∀ ω, D 0 ω = 0) ∧
      (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1)) ∧
      IsCalibratedARL Pcal η (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ∧
      (∀ γ : ℝ, 1 ≤ γ → ∀ P ∈ Pcal, ∫⁻ ω, ENat.toENNReal ((hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1) ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≠ ⊤) ∧
      ∀ Q ∈ Qcal, (∃ A : ℝ, ∀ γ : ℝ, 2 ≤ γ →
          lordenDelay Pcal Q (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ≤ ENNReal.ofReal
              (A + B Q * Real.log γ)) ∧
        ∀ᶠ γ in atTop, lordenDelay Pcal Q (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) <
            robustARL Pcal (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) :=
  exists_detector_of_hasFiniteBlockCertificates hP hQ h

end Ramdas2026Complete
