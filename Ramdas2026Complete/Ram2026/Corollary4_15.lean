/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Theorem4_6
public import Ramdas2026Complete.Ram2026.Proposition3_10

/-!
# Uniform post-change classes

[Ram26, Corollary 4.15]: one randomized block test with a uniform power-size gap exists exactly when
calibrated optionally ARL-valid families have delay `O(log γ)` uniformly over the alternatives,
exactly when a fixed-horizon ARL-valid family has delay `o(γ)` uniformly; the family can then be the
threshold family of one e-detector, with delays below the average run length from a common
scale on.

The construction is the calibrated restarted e-detector of [Ram26, Theorem 4.6] with the single
bet `1 + λ (φ - c)` of the uniformly separating test of [Ram26, proof of Proposition 3.10]
(`Ramdas2026Complete.exists_bet_of_testSize_lt`), whose logarithm has a mean bounded below
uniformly over the alternatives.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **The construction of [Ram26, proof of Corollary 4.15]**: a randomized test with a uniform
power-size gap gives, for every `η > 0`, the calibrated restarted e-detector of the single bet
`1 + λ (φ - c)`, with `sup_{Q ∈ 𝒬} J_Q(T_γ) ≤ C (1 + log γ)` and a common scale from which the
delays are below the robust average run length. -/
lemma exists_detector_of_testSize_lt {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (hPne : Pcal.Nonempty) (hQne : Qcal.Nonempty)
    (h : ∃ n : ℕ, 1 ≤ n ∧ ∃ φ : (Fin n → 𝓧) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      testSize Pcal n φ < ⨅ Q ∈ Qcal, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal))
    (η : ℝ) (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
        (iidNull Pcal) ∧ (∀ ω, D 0 ω = 0) ∧
      (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1)) ∧
      IsCalibratedARL Pcal η (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ∧
      (∃ C : ℝ, ∀ γ : ℝ, 1 ≤ γ →
        ⨆ Q ∈ Qcal, lordenDelay Pcal Q (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ≤
            ENNReal.ofReal (C * (1 + Real.log γ))) ∧
      ∃ γ₀ : ℝ, ∀ γ : ℝ, γ₀ ≤ γ → ∀ Q ∈ Qcal,
        lordenDelay Pcal Q (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) < robustARL Pcal
            (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) := by
  obtain ⟨n, hn, φ, hφm, hφ, hlt⟩ := h
  obtain ⟨v, g, hvm, hvC, hvP, hg0, hmean⟩ :=
    exists_bet_of_testSize_lt hP hQ hPne hQne hφm hφ hlt
  -- the single bet `exp v` on blocks of `n` observations, with weight `1`
  set len : ℕ → ℕ := fun _ ↦ n
  set V : (i : ℕ) → (Fin (len i) → 𝓧) → ℝ≥0∞ := fun _ x ↦ ENNReal.ofReal (Real.exp (v x))
  set w : ℕ → ℝ≥0∞ := fun i ↦ if i = 0 then 1 else 0
  have hw : ∑' i, w i ≤ 1 := by simp [w]
  have hV (i : ℕ) : IsEVar (V i) (sampleNull Pcal (len i)) :=
    ⟨ENNReal.measurable_ofReal.comp (Real.measurable_exp.comp hvm),
      forall_mem_sampleNull.2 hvP⟩
  have hD := isEDetector_calibratedDetector (V := V) hP hV hw hη.le
  have hcal := isCalibratedARL_calibratedDetector (V := V) hP hV hw hη
  -- the delay bound, uniform over the alternatives
  have hc : 0 < η / (1 + η) := by positivity
  have hc1 : η / (1 + η) < 1 := by rw [div_lt_one (by linarith)]; linarith
  set K := 1 - Real.log (η / (1 + η))
  have hK : 0 < K := by have := Real.log_neg hc hc1; simp only [K]; linarith
  set C := n * max 1 K / g
  have hdelay (γ : ℝ) (hγ : 1 ≤ γ) (Q : Measure 𝓧) (hQm : Q ∈ Qcal) :
      lordenDelay Pcal Q (hittingAfter (calibratedDetector len V w η)
        (Ici (ENNReal.ofReal γ)) 1) ≤ ENNReal.ofReal (C * (1 + Real.log γ)) := by
    have := hQ Q hQm
    have ha := hmean Q hQm
    refine (lordenDelay_calibratedDetector_le Pcal hη hγ (i := 0) (Nat.pos_iff_ne_zero.1 hn)
      (by simp [w]) (by simp [w]) hvm (fun x ↦ rfl) hvC Q (hg0.trans_le ha)).trans
      (ENNReal.ofReal_le_ofReal ?_)
    have hw0 : (w 0).toReal = 1 := by simp [w]
    rw [hw0, mul_one]
    have hlogγ := Real.log_nonneg hγ
    have hnum : 0 ≤ Real.log γ - Real.log (η / (1 + η)) + 1 := by
      have := Real.log_neg hc hc1
      linarith
    calc (len 0 : ℝ) * ((Real.log γ - Real.log (η / (1 + η)) + 1) /
          ∫ x, v x ∂Measure.pi (fun _ : Fin (len 0) ↦ Q))
        ≤ n * ((Real.log γ - Real.log (η / (1 + η)) + 1) / g) :=
          mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left hnum hg0 ha) (Nat.cast_nonneg _)
      _ = n * (Real.log γ + K) / g := by simp only [K]; ring
      _ ≤ n * (max 1 K * (1 + Real.log γ)) / g := by
          gcongr
          nlinarith [le_max_left 1 K, le_max_right 1 K]
      _ = C * (1 + Real.log γ) := by simp only [C]; ring
  refine ⟨calibratedDetector len V w η, hD, calibratedDetector_zero len V w η,
    fun γ hγ ↦ isOptionallyARLValid_hittingAfter hD (ENNReal.ofReal_pos.2 (by linarith)).ne'
      ENNReal.ofReal_ne_top, hcal, ⟨C, fun γ hγ ↦ iSup₂_le fun Q hQm ↦ hdelay γ hγ Q hQm⟩, ?_⟩
  -- a common scale from which `C (1 + log γ) < γ`
  obtain ⟨γ₁, hγ₁⟩ := eventually_atTop.1 (eventually_add_mul_log_lt C C)
  refine ⟨max γ₁ 1, fun γ hγ Q hQm ↦ ?_⟩
  have hγ1 : 1 ≤ γ := le_trans (le_max_right _ _) hγ
  have hlt : C * (1 + Real.log γ) < γ := by
    rw [mul_add, mul_one]
    exact hγ₁ γ (le_trans (le_max_left _ _) hγ)
  calc lordenDelay Pcal Q (hittingAfter (calibratedDetector len V w η)
        (Ici (ENNReal.ofReal γ)) 1)
      ≤ ENNReal.ofReal (C * (1 + Real.log γ)) := hdelay γ hγ1 Q hQm
    _ < ENNReal.ofReal γ := (ENNReal.ofReal_lt_ofReal_iff (by linarith)).2 hlt
    _ ≤ robustARL Pcal (hittingAfter (calibratedDetector len V w η)
          (Ici (ENNReal.ofReal γ)) 1) := (hcal γ hγ1).1

/-- **Uniform post-change class** [Ram26, Corollary 4.15]: for a nonempty null and nonempty
alternatives, the following are equivalent: (i) for some `n ≥ 1`, a randomized test has
`inf_{Q ∈ 𝒬} 𝔼_{Q^n} φ > sup_{P ∈ 𝒫} 𝔼_{P^n} φ`; (ii) for every `η > 0`, an optionally ARL-valid
calibrated family has `sup_{Q ∈ 𝒬} J_Q(T_γ) ≤ C (1 + log γ)`; (iii) a fixed-horizon ARL-valid family
has `sup_{Q ∈ 𝒬} J_Q(T_γ) / γ → 0`. -/
theorem corollary_4_15 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hPne : Pcal.Nonempty) (hQne : Qcal.Nonempty) :
    List.TFAE [
      ∃ n : ℕ, 1 ≤ n ∧ ∃ φ : (Fin n → 𝓧) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
        testSize Pcal n φ < ⨅ Q ∈ Qcal, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal),
      ∀ η : ℝ, 0 < η → ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ, (∀ γ : ℝ, 1 ≤ γ →
          IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (T γ)) ∧ IsCalibratedARL Pcal η T ∧
        ∃ C : ℝ, ∀ γ : ℝ, 1 ≤ γ →
          ⨆ Q ∈ Qcal, lordenDelay Pcal Q (T γ) ≤ ENNReal.ofReal (C * (1 + Real.log γ)),
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ, (∀ γ : ℝ, 1 ≤ γ → IsFixedHorizonARLValid Pcal
          (ENNReal.ofReal γ) (T γ)) ∧
        Tendsto (fun γ : ℝ ↦ (⨆ Q ∈ Qcal, lordenDelay Pcal Q (T γ)) / ENNReal.ofReal γ) atTop
          (nhds 0)] := by
  tfae_have 1 → 2 := fun h η hη ↦ by
    obtain ⟨D, -, -, hvalid, hcal, hC, -⟩ :=
      exists_detector_of_testSize_lt hP hQ hPne hQne h η hη
    exact ⟨_, hvalid, hcal, hC⟩
  tfae_have 2 → 3 := fun h ↦ by
    obtain ⟨T, hvalid, hcal, C, hC⟩ := h 1 one_pos
    refine ⟨T, fun γ hγ ↦ (hvalid γ hγ).isFixedHorizonARLValid hP (hcal γ hγ).1, ?_⟩
    exact tendsto_div_of_le_add_mul_log (A := C) (B := C) fun γ hγ ↦
      (hC γ (by linarith)).trans_eq (by rw [mul_add, mul_one])
  tfae_have 3 → 1 := fun ⟨T, hvalid, hlim⟩ ↦ by
    obtain ⟨Q₀, hQ₀⟩ := hQne
    have := hQ Q₀ hQ₀
    have : Nonempty 𝓧 := nonempty_of_isProbabilityMeasure Q₀
    obtain ⟨P₀, hP₀⟩ := hPne
    have := hP P₀ hP₀
    -- one integer scale `γ ≥ 3` with `sup_Q J_Q(T_γ) < γ / 2`
    have h := hlim.comp tendsto_natCast_atTop_atTop
    obtain ⟨γ, hγ, hγ3⟩ := ((h.eventually (gt_mem_nhds (by norm_num : (0 : ℝ≥0∞) < 2⁻¹))).and
      (eventually_ge_atTop 3)).exists
    simp only [Function.comp_apply, ENNReal.ofReal_natCast] at hγ
    rw [ENNReal.div_lt_iff (Or.inl (by exact_mod_cast (by omega : γ ≠ 0)))
      (Or.inl (ENNReal.natCast_ne_top γ))] at hγ
    have hT := hvalid γ (by exact_mod_cast (by omega : 1 ≤ γ))
    rw [ENNReal.ofReal_natCast] at hT
    obtain ⟨φ, hφm, hφ01, hsize, hpow⟩ := exists_test_of_isFixedHorizonARLValid hP (by omega) hT
    refine ⟨γ, by omega, φ, hφm, hφ01, hsize.trans_le (le_iInf₂ fun Q hQm ↦
      EReal.coe_le_coe_iff.2 (hpow Q (hQ Q hQm) ?_).le)⟩
    calc ∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
        ≤ lordenDelay Pcal Q (T γ) := lintegral_le_lordenDelay hP₀ Q _
      _ ≤ ⨆ Q ∈ Qcal, lordenDelay Pcal Q (T γ) := le_iSup₂_of_le Q hQm le_rfl
      _ < 2⁻¹ * γ := hγ
      _ = γ / 2 := by rw [ENNReal.div_eq_inv_mul]
  tfae_finish

/-- **One e-detector for a uniform class** [Ram26, Corollary 4.15]: under the conditions of
`corollary_4_15`, for every `η > 0` the family of (ii) can be the threshold family of one
e-detector,
with one common scale `γ₀` from which `J_Q(T_γ) < ARL_𝒫(T_γ)` for every `Q ∈ 𝒬`. -/
theorem corollary_4_15_detector {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal,
    IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hPne : Pcal.Nonempty)
        (hQne : Qcal.Nonempty)
    (h : ∃ n : ℕ, 1 ≤ n ∧ ∃ φ : (Fin n → 𝓧) → ℝ, Measurable φ ∧ (∀ x, φ x ∈ Icc (0 : ℝ) 1) ∧
      testSize Pcal n φ < ⨅ Q ∈ Qcal, ((∫ x, φ x ∂Measure.pi (fun _ : Fin n ↦ Q) : ℝ) : EReal))
    (η : ℝ) (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
        (iidNull Pcal) ∧ (∀ ω, D 0 ω = 0) ∧
      (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1)) ∧
      IsCalibratedARL Pcal η (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ∧
      (∃ C : ℝ, ∀ γ : ℝ, 1 ≤ γ ->
        ⨆ Q ∈ Qcal, lordenDelay Pcal Q (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ≤
            ENNReal.ofReal (C * (1 + Real.log γ))) ∧
      ∃ γ₀ : ℝ, ∀ γ : ℝ, γ₀ ≤ γ → ∀ Q ∈ Qcal,
        lordenDelay Pcal Q (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) < robustARL Pcal
            (hittingAfter D (Ici (ENNReal.ofReal γ)) 1) :=
  exists_detector_of_testSize_lt hP hQ hPne hQne h η hη

end Ramdas2026Complete
