/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs
public import LMLExplore.EValues.BipolarRate.StoppingTime
public import Ramdas2026Complete.Ram2026.Lemma3_22

/-!
# Sharp expected stopping times

[Ram26, Proposition 3.24]: a level-`α` test with finite expected sample size `L_Q` under `Q` has
`Γ(Q) L_Q ≥ log (1/α)`; under countable rate recovery, the threshold tests of one e-process have
`𝔼_Q τ_α ~ log (1/α) / Γ(Q)` at every alternative of positive rate; and conversely, tests attaining
this bound at every alternative give countable rate recovery.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **`proposition_3_24` needs `τ ≥ 1`.** [Ram26, Definition 2.1] asks sequential tests to take
values in `{1, 2, …} ∪ {∞}`, and the statement of `Ramdas2026Complete.proposition_3_24` does not.
For the empty null, the test `τ = 0` is a level-`1/2` sequential test with `𝔼 τ = 0`, while
`Γ(Q) = ∞` and `∞ * 0 = 0` in `EReal`, so that the inequality fails. See
`notes/statement-corrections.md`. -/
lemma exists_counterexample_proposition_3_24 :
    ∃ τ : (ℕ → Unit) → WithTop ℕ,
      IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ Unit)) (iidNull ∅)
        (ENNReal.ofReal (1 / 2)) ∧
      ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ()) ≠ ⊤ ∧
      bipolarRate (Measure.dirac ()) (∅ : Set (Measure Unit)) *
        ((∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ()) :
          ℝ≥0∞) : EReal) < ((Real.log (1 / (1 / 2)) : ℝ) : EReal) := by
  have h0 : ∫⁻ ω, ENat.toENNReal ((fun _ : ℕ → Unit ↦ (0 : ℕ∞)) ω)
      ∂Measure.infinitePi (fun _ : ℕ ↦ Measure.dirac ()) = 0 := by simp
  refine ⟨fun _ ↦ (0 : ℕ∞), ⟨isStoppingTime_const _ 0, by simp⟩, by rw [h0]; simp, ?_⟩
  rw [h0, EReal.coe_ennreal_zero, mul_zero]
  exact EReal.coe_pos.2 (Real.log_pos (by norm_num))

/-- **The information lower bound for tests with `τ ≥ 1`** [Ram26, Proposition 3.24, (3.17)]: the
statement of `Ramdas2026Complete.proposition_3_24` with the hypothesis `τ ≥ 1` of
[Ram26, Definition 2.1], from `ProbabilityTheory.toENNReal_log_inv_div_bipolarRate_le_lintegral`.
-/
lemma proposition_3_24_of_one_le {Pcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)
        (ENNReal.ofReal α)) (hτ1 : ∀ ω, 1 ≤ τ ω)
    {Q : Measure 𝓧} [IsProbabilityMeasure Q]
    (hL : ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ⊤) :
    ((Real.log (1 / α) : ℝ) : EReal) ≤
      bipolarRate Q Pcal * ((∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi
          (fun _ : ℕ ↦ Q) : ℝ≥0∞) : EReal) := by
  set L := ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  have hL1 : 1 ≤ L := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by simp
    _ ≤ L := lintegral_mono fun ω ↦ by
        have := ENat.toENNReal_le.2 (show (1 : ℕ∞) ≤ τ ω from hτ1 ω)
        rwa [ENat.toENNReal_one] at this
  have hℓ : 0 < Real.log (1 / α) := Real.log_pos (by rw [one_div]; exact one_lt_inv₀ hα0 |>.2 hα1)
  have h := toENNReal_log_inv_div_bipolarRate_le_lintegral Q hP hτ
  rw [← ENNReal.ofReal_inv_of_pos hα0, ENNReal.log_ofReal_of_pos (inv_pos.2 hα0),
    EReal.real_coe_toENNReal, ← one_div] at h
  have hΓ0 : 0 ≤ bipolarRate Q Pcal :=
    bipolarRate_nonneg Q fun P hPm ↦ (hP P hPm).measure_univ.le
  have hℓ' : ((Real.log (1 / α) : ℝ) : EReal) =
      ((ENNReal.ofReal (Real.log (1 / α)) : ℝ≥0∞) : EReal) := by
    rw [EReal.coe_ennreal_ofReal, max_eq_left hℓ.le]
  rw [← EReal.coe_toENNReal hΓ0, ← EReal.coe_ennreal_mul, hℓ',
    EReal.coe_ennreal_le_coe_ennreal_iff]
  set Γ := (bipolarRate Q Pcal).toENNReal
  rcases eq_or_ne Γ 0 with hΓ | hΓ
  · rw [hΓ, ENNReal.div_zero (ENNReal.ofReal_pos.2 hℓ).ne'] at h
    exact absurd (top_le_iff.1 h) hL
  rcases eq_or_ne Γ ⊤ with hΓt | hΓt
  · rw [hΓt, ENNReal.top_mul (one_pos.trans_le hL1).ne']
    exact le_top
  rw [ENNReal.div_le_iff hΓ hΓt, mul_comm] at h
  exact h

/-- **The information lower bound** [Ram26, Proposition 3.24, (3.17)]: a level-`α` sequential test
`τ` with `L_Q = 𝔼_{Q^∞} τ < ∞` has `Γ(Q) L_Q ≥ log (1/α)`. -/
theorem proposition_3_24 {Pcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)
        (ENNReal.ofReal α))
    {Q : Measure 𝓧} [IsProbabilityMeasure Q]
    (hL : ∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ⊤) :
    ((Real.log (1 / α) : ℝ) : EReal) ≤
      bipolarRate Q Pcal * ((∫⁻ ω, ENat.toENNReal (τ ω) ∂Measure.infinitePi
          (fun _ : ℕ ↦ Q) : ℝ≥0∞) : EReal) := by
  sorry

/-- **Sharp expected stopping times** [Ram26, Proposition 3.24, (3.18)]: under countable rate
recovery, some e-process `E` for `𝒫` has threshold tests `τ_α = inf {n ≥ 1 | E_n ≥ 1/α}` with
finite expectation and `𝔼_{Q^∞} τ_α / log (1/α) → 1 / Γ(Q)` as `α → 0`, for every `Q ∈ 𝒬` with
`Γ(Q) > 0` (`1 / ∞ = 0`). -/
theorem proposition_3_24_sharp {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal,
    IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
        (h : HasRateRecovery Pcal Qcal) :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧
      ∀ Q ∈ Qcal, 0 < bipolarRate Q Pcal →
        (∀ α : ℝ, 0 < α → α < 1 → ∫⁻ ω, ENat.toENNReal (hittingAfter E (Ici
            (ENNReal.ofReal α)⁻¹) 1 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ⊤) ∧
        Tendsto (fun α : ℝ ↦ (∫⁻ ω, ENat.toENNReal (hittingAfter E (Ici
            (ENNReal.ofReal α)⁻¹) 1 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / ENNReal.ofReal
                (Real.log (1 / α)))
          (nhdsWithin 0 (Ioi 0)) (nhds (bipolarRate Q Pcal).toENNReal⁻¹) := by
  obtain ⟨m, g, hm, hg, hrec⟩ := h
  obtain ⟨E, w, hcash, -, hw, hlim⟩ := lemma_3_22 hP hm hg
  have hE := hcash.1
  -- the threshold tests are level-`α` sequential tests
  have hlev (α : ℝ) : IsLevelStoppingTime (hittingAfter E (Ici (ENNReal.ofReal α)⁻¹) 1)
      (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) (ENNReal.ofReal α) := {
    isStoppingTime := hE.adapted.isStoppingTime_hittingAfter measurableSet_Ici
    measure_lt_top_le P hPm := by
      refine le_trans (measure_mono ?_)
        ((hE.isLevelStoppingTime_hittingAfter (ENNReal.ofReal α)).measure_lt_top_le P hPm)
      intro ω hω
      exact (hittingAfter_mono E _ zero_le_one ω).trans_lt hω }
  refine ⟨E, hE, fun Q hQm hΓ ↦ ?_⟩
  have := hQ Q hQm
  set μ : ℕ → ℝ := fun j ↦ ∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin (m j) ↦ Q)
    with hμ_def
  have hm0 (j : ℕ) : (0 : ℝ) < m j := by exact_mod_cast hm j
  -- the bound (3.11), with `log (2 m / (α w)) = log (1/α) + log (2 m / w)`
  have hbound (j : ℕ) (hμ : 0 < μ j) (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) :
      ∫⁻ ω, ENat.toENNReal (hittingAfter E (Ici (ENNReal.ofReal α)⁻¹) 1 ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
        ENNReal.ofReal (m j / μ j * (Real.log (1 / α) +
          (Real.log (2 * m j / w j) + max 0 (⨆ x, Real.log (g j x))))) := by
    have h := (hlim Q).2.2.2 α hα0 hα1 j hμ
    have hw0 := hw j
    have hlog : Real.log (2 * m j / (α * w j)) =
        Real.log (1 / α) + Real.log (2 * m j / w j) := by
      rw [← Real.log_mul (by positivity) (by have := hm0 j; positivity)]
      congr 1
      field_simp
    rwa [hlog, add_assoc] at h
  -- a bet of positive mean
  obtain ⟨j₀, hj₀⟩ : ∃ j, 0 < μ j := by
    rw [hrec Q hQm] at hΓ
    obtain ⟨j, hj⟩ := lt_iSup_iff.1 hΓ
    refine ⟨j, ?_⟩
    have h0 : 0 < μ j / m j := by exact_mod_cast hj
    exact (div_pos_iff_of_pos_right (hm0 j)).1 h0
  refine ⟨fun α hα0 hα1 ↦ ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hbound j₀ hj₀ α hα0 hα1),
    ?_⟩
  -- the levels `α ∈ (0, 1)`, with `log (1/α) → ∞`
  have hIoo : Ioo (0 : ℝ) 1 ∈ 𝓝[>] (0 : ℝ) := Ioo_mem_nhdsGT one_pos
  have hℓ0 (α : ℝ) (hα : α ∈ Ioo (0 : ℝ) 1) : 0 < Real.log (1 / α) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hα.1).2 hα.2)
  have hℓ : Tendsto (fun α : ℝ ↦ Real.log (1 / α)) (𝓝[>] 0) atTop := by
    simp_rw [one_div]
    exact Real.tendsto_log_atTop.comp tendsto_inv_nhdsGT_zero
  refine tendsto_of_le_liminf_of_limsup_le ?_ ?_
  · -- the information lower bound at each level
    refine le_liminf_of_le (by isBoundedDefault) ?_
    filter_upwards [hIoo] with α hα
    have h := toENNReal_log_inv_div_bipolarRate_le_lintegral Q hP (hlev α)
    have hlogα : (ENNReal.log (ENNReal.ofReal α)⁻¹).toENNReal =
        ENNReal.ofReal (Real.log (1 / α)) := by
      rw [← ENNReal.ofReal_inv_of_pos hα.1, ENNReal.log_ofReal_of_pos (inv_pos.2 hα.1),
        EReal.real_coe_toENNReal, one_div]
    rw [hlogα, ENNReal.div_eq_inv_mul] at h
    rwa [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (hℓ0 α hα)).ne')
      (Or.inl ENNReal.ofReal_ne_top)]
  · -- the bound (3.11) of every bet of positive mean
    refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
    have hc' : c⁻¹ < (bipolarRate Q Pcal).toENNReal := ENNReal.inv_lt_iff_inv_lt.1 hc
    have hΓ0 : 0 ≤ bipolarRate Q Pcal :=
      bipolarRate_nonneg Q fun P hPm ↦ (hP P hPm).measure_univ.le
    have hc'' : ((c⁻¹ : ℝ≥0∞) : EReal) < bipolarRate Q Pcal := by
      rw [← EReal.coe_toENNReal hΓ0]
      exact EReal.coe_ennreal_lt_coe_ennreal_iff.2 hc'
    rw [hrec Q hQm] at hc''
    obtain ⟨j, hj⟩ := lt_iSup_iff.1 hc''
    have hμj : 0 < μ j / m j := by
      have := (EReal.coe_ennreal_nonneg c⁻¹).trans_lt hj
      exact_mod_cast this
    have hμ : 0 < μ j := (div_pos_iff_of_pos_right (hm0 j)).1 hμj
    have hlt : ENNReal.ofReal (m j / μ j) < c := by
      have h1 : c⁻¹ < ENNReal.ofReal (μ j / m j) := by
        rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
          max_eq_left hμj.le]
        exact hj
      have h2 := ENNReal.inv_lt_inv.2 h1
      rwa [inv_inv, ← ENNReal.ofReal_inv_of_pos hμj, inv_div] at h2
    set K := Real.log (2 * m j / w j) + max 0 (⨆ x, Real.log (g j x))
    have htend : Tendsto (fun α : ℝ ↦ ENNReal.ofReal (m j / μ j * (Real.log (1 / α) + K)) /
        ENNReal.ofReal (Real.log (1 / α))) (𝓝[>] 0) (𝓝 (ENNReal.ofReal (m j / μ j))) := by
      have h1 : Tendsto (fun α : ℝ ↦ m j / μ j * (1 + K / Real.log (1 / α))) (𝓝[>] 0)
          (𝓝 (m j / μ j)) := by
        have h2 := (tendsto_const_nhds (x := K)).div_atTop hℓ
        have h3 := (tendsto_const_nhds (x := (m j : ℝ) / μ j)).mul
          ((tendsto_const_nhds (x := (1 : ℝ))).add h2)
        rwa [add_zero, mul_one] at h3
      refine (ENNReal.tendsto_ofReal h1).congr' ?_
      filter_upwards [hIoo] with α hα
      have hne := (hℓ0 α hα).ne'
      rw [← ENNReal.ofReal_div_of_pos (hℓ0 α hα)]
      congr 1
      field_simp
    calc limsup (fun α : ℝ ↦ (∫⁻ ω, ENat.toENNReal (hittingAfter E (Ici
          (ENNReal.ofReal α)⁻¹) 1 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) /
            ENNReal.ofReal (Real.log (1 / α))) (𝓝[>] 0)
    _ ≤ limsup (fun α : ℝ ↦ ENNReal.ofReal (m j / μ j * (Real.log (1 / α) + K)) /
        ENNReal.ofReal (Real.log (1 / α))) (𝓝[>] 0) := by
      refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
      filter_upwards [hIoo] with α hα
      exact ENNReal.div_le_div_right (hbound j hμ α hα.1 hα.2) _
    _ = ENNReal.ofReal (m j / μ j) := htend.limsup_eq
    _ ≤ c := hlt.le

/-- **The converse** [Ram26, Proposition 3.24]: if `Γ(Q) > 0` for every `Q ∈ 𝒬` and level-`α`
sequential tests `τ α` have `limsup_{α → 0} 𝔼_{Q^∞} τ α / log (1/α) ≤ 1 / Γ(Q)` for every
`Q ∈ 𝒬`, then countable rate recovery holds. -/
theorem proposition_3_24_converse {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal,
    IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hpos : ∀ Q ∈ Qcal, 0 <
        bipolarRate Q Pcal)
    {τ : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hτ : ∀ α : ℝ, 0 < α → α < 1 →
      IsLevelStoppingTime (τ α) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)
          (ENNReal.ofReal α))
    (hrate : ∀ Q ∈ Qcal, limsup (fun α : ℝ ↦
      (∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / ENNReal.ofReal
          (Real.log (1 / α))) (nhdsWithin 0 (Ioi 0)) ≤
        (bipolarRate Q Pcal).toENNReal⁻¹) :
    HasRateRecovery Pcal Qcal := by
  sorry

end Ramdas2026Complete
