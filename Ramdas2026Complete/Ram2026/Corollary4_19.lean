/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Theorem4_6

/-!
# Sure certificates

[Ram26, Corollary 4.19]: certificates whose events have null probability zero yield calibrated
detectors whose delay is bounded uniformly in the scale at every alternative.

The construction is the calibrated restarted e-detector of [Ram26, Theorem 4.6] with the bets
`1 + ∞ 𝟙_{B_m}`, e-variables since `B_m` is null under every `P^{n_m}`. After a change, the
e-detector is infinite from the end of the first post-change block of `n_m` observations in which
`B_m` occurs, so the delay is at most `n_m` times the expected number of blocks until a success,
which is at most `2 / Q^{n_m}(B_m)` by Wald's bound. [Ram26] uses the bounded bets
`1 + ℓ 𝟙_{B_m}` with weights of order `ℓ⁻²` and waits for the third success, for the bound
`3 n_m / Q^{n_m}(B_m)`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open TauCeti.Probability (shift)
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **Sure certificates yield threshold-uniform delay** [Ram26, Corollary 4.19]: if countably many
events `B m` of `n m ≥ 1` observations have `π_{n m}(B m) = 0` and every `Q ∈ 𝒬` has
`Q^{n m}(B m) > 0` for some `m`, then for every `η > 0` an optionally ARL-valid calibrated family
has
`sup_{γ ≥ 2} J_Q(T_γ) < ∞` for every `Q ∈ 𝒬`. -/
theorem corollary_4_19 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) {n : ℕ → ℕ} {B : (m : ℕ) → Set (Fin (n m) → 𝓧)}
    (hn : ∀ m, 1 ≤ n m) (hB : ∀ m, MeasurableSet (B m)) (hnull : ∀ m, nullSize Pcal (n m) (B m) = 0)
    (halt : ∀ Q ∈ Qcal, ∃ m, 0 < Measure.pi (fun _ : Fin (n m) ↦ Q) (B m)) (η : ℝ) (hη : 0 < η) :
    ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ, (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal
        (ENNReal.ofReal γ) (T γ)) ∧ IsCalibratedARL Pcal η T ∧
      ∀ Q ∈ Qcal, ⨆ γ : ℝ, ⨆ (_ : 2 ≤ γ), lordenDelay Pcal Q (T γ) < ⊤ := by
  -- the sure-certificate bets `1 + ∞ 𝟙_{B m}` and the weights `2⁻¹ ^ (m + 1)`
  set V : (m : ℕ) → (Fin (n m) → 𝓧) → ℝ≥0∞ := fun m x ↦ 1 + (B m).indicator (fun _ ↦ ⊤) x
  set w : ℕ → ℝ≥0∞ := fun m ↦ 2⁻¹ ^ (m + 1)
  have hw : ∑' m, w m ≤ 1 := tsum_inv_two_pow_succ.le
  have hw0 (m : ℕ) : w m ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  have hV (m : ℕ) : IsEVar (V m) (sampleNull Pcal (n m)) := by
    refine ⟨(measurable_const.indicator (hB m)).const_add 1, forall_mem_sampleNull.2 fun P hPm ↦ ?_⟩
    have := hP P hPm
    have h0 : Measure.pi (fun _ : Fin (n m) ↦ P) (B m) = 0 := by
      have h := hnull m
      rw [nullSize] at h
      exact le_antisymm ((le_iSup₂ (f := fun P (_ : P ∈ Pcal) ↦
        Measure.pi (fun _ : Fin (n m) ↦ P) (B m)) P hPm).trans h.le) zero_le
    rw [lintegral_add_left measurable_const, lintegral_indicator_const (hB m), h0]
    simp
  have hD := isEDetector_calibratedDetector (V := V) hP hV hw hη.le
  refine ⟨fun γ ↦ hittingAfter (calibratedDetector n V w η) (Ici (ENNReal.ofReal γ)) 1,
    fun γ hγ ↦ isOptionallyARLValid_hittingAfter hD (ENNReal.ofReal_pos.2 (by linarith)).ne'
      ENNReal.ofReal_ne_top, isCalibratedARL_calibratedDetector hP hV hw hη, fun Q hQm ↦ ?_⟩
  have := hQ Q hQm
  obtain ⟨m, hm⟩ := halt Q hQm
  have hp : 0 < (Measure.pi (fun _ : Fin (n m) ↦ Q) (B m)).toReal :=
    ENNReal.toReal_pos hm.ne' (measure_ne_top _ _)
  -- the number of post-change blocks until the first block in `B m`
  set v : (Fin (n m) → 𝓧) → ℝ := (B m).indicator 1
  have hvm : Measurable v := measurable_one.indicator (hB m)
  set σ : (ℕ → 𝓧) → WithTop ℕ :=
    hittingAfter (fun q y ↦ ∑ r ∈ Finset.range q, v (seqBlock (n m) r y)) (Ici 1) 0
  have hbound (γ : ℝ) : lordenDelay Pcal Q
      (hittingAfter (calibratedDetector n V w η) (Ici (ENNReal.ofReal γ)) 1) ≤
        (n m : ℝ≥0∞) * ENNReal.ofReal ((1 + 1) /
          (Measure.pi (fun _ : Fin (n m) ↦ Q) (B m)).toReal) := by
    refine (lordenDelay_calibratedDetector_le_of_hitting Pcal hη
      (Nat.pos_iff_ne_zero.1 (hn m)) Q (σ := σ)
      fun y q hσ ↦ ?_).trans ?_
    · have hne : σ y ≠ ⊤ := by
        rw [hσ]
        exact WithTop.natCast_ne_top q
      have hmem := hittingAfter_mem_set_of_ne_top hne
      rw [show hittingAfter (fun q y ↦ ∑ r ∈ Finset.range q, v (seqBlock (n m) r y)) (Ici 1) 0 y
        = q from hσ, WithTop.untopA_natCast] at hmem
      -- some block before `q` is in `B m`
      obtain ⟨r, hr, hrB⟩ : ∃ r ∈ Finset.range q, seqBlock (n m) r y ∈ B m := by
        by_contra! h
        have h0 : ∑ r ∈ Finset.range q, v (seqBlock (n m) r y) = 0 :=
          Finset.sum_eq_zero fun r hr ↦ indicator_of_notMem (h r hr) _
        rw [h0, mem_Ici] at hmem
        norm_num at hmem
      refine ⟨fun hq ↦ by simp [hq] at hr, ?_⟩
      -- then the product of the bets is infinite
      have htop : seqBlockProd (n m) (V m) q y = ⊤ := by
        refine top_le_iff.1 ?_
        rw [seqBlockProd_def]
        refine le_trans ?_ (Finset.single_le_prod (fun r _ ↦ le_self_add) hr)
        simp [indicator_of_mem hrB]
      rw [htop, ENNReal.mul_top (hw0 m),
        ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne']
      exact le_top
    · gcongr
      refine lintegral_hittingAfter_sum_seqBlock_le (fun _ ↦ Q) hvm
        (fun x ↦ indicator_le_self' (fun _ _ ↦ zero_le_one) x) hp (fun _ ↦ ?_) 1
      simp only [v]
      rw [integral_indicator_one (hB m), measureReal_def]
  refine lt_of_le_of_lt (iSup₂_le fun γ _ ↦ hbound γ)
    (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) ENNReal.ofReal_lt_top)

end Ramdas2026Complete
