/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs
public import LMLExplore.EValues.BipolarRate.StoppingTime
public import Ramdas2026Complete.Ram2026.Lemma3_22
public import Ramdas2026Complete.Ram2026.Theorem3_23
public import Ramdas2026Complete.Ram2026.Theorem4_8

/-!
# Sharp expected stopping times

[Ram26, Proposition 3.24]: a level-`α` test `τ ≥ 1` with finite expected sample size `L_Q` under
`Q` has `Γ(Q) L_Q ≥ log (1/α)`; under countable rate recovery, the threshold tests of one
e-process have `𝔼_Q τ_α ~ log (1/α) / Γ(Q)` at every alternative of positive rate; and conversely,
tests attaining this bound at every alternative give countable rate recovery.

## Main statements

* `Ramdas2026Complete.proposition_3_24`: the information lower bound [Ram26, (3.17)].
* `Ramdas2026Complete.exists_isCashHedged_limsup_le`: the threshold tests of the e-process of
  Lemma 3.22 have `limsup 𝔼_Q τ_α / log (1/α) ≤ 1 / s(Q)`, with `s(Q)` the best normalized
  expected log payoff of the bets [Ram26, proofs of Proposition 3.24 and Corollary 3.28].
* `Ramdas2026Complete.proposition_3_24_sharp`: [Ram26, (3.18)].
* `Ramdas2026Complete.exists_isBoundedBet_le_iSup_of_restartedAlarm`: the bets of restarted alarm
  times recover every rate `b` with `𝔼_Q T_k ≤ log k / b` for large `k`.
* `Ramdas2026Complete.exists_isBoundedBet_le_iSup_of_isLevelStoppingTime`: level-`α` tests with
  `limsup 𝔼_Q τ_α / log (1/α) ≤ 1 / r(Q)` give countably many bounded block bets with
  `r(Q) ≤ sup_j (1 / m j) 𝔼 log (g j)` [Ram26, proofs of Proposition 3.24 and Corollary 3.28].
* `Ramdas2026Complete.proposition_3_24_converse`: the converse of [Ram26, Proposition 3.24].

## Implementation notes

For the converse, [Ram26] repeats the test `τ_α` at the levels `α = e^{-ℓ}`, takes the events
that `k` repetitions end by time `N`, and applies the law of large numbers to the durations of the
repetitions. Here the tests at the levels `1/k` are alarm times with `P^∞(τ ≤ t) ≤ t / k`, and the
restarted alarm bets of the proof of Theorem 4.8 (`Ramdas2026Complete.restartedAlarmWealth`)
apply: their expected logarithm is bounded through Wald's identity rather than the law of large
numbers.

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
values in `{1, 2, …} ∪ {∞}`, and `Ramdas2026Complete.proposition_3_24` has the hypothesis
`∀ ω, 1 ≤ τ ω`, which a level-`α` stopping time need not satisfy. Without it the statement fails:
for the empty null, the test `τ = 0` is a level-`1/2` stopping time with `𝔼 τ = 0`, while
`Γ(Q) = ∞` and `∞ * 0 = 0` in `EReal`. See `notes/statement-corrections.md`. -/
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

/-- **The information lower bound** [Ram26, Proposition 3.24, (3.17)]: a level-`α` sequential test
`τ`, with values at least `1` as in [Ram26, Definition 2.1], with `L_Q = 𝔼_{Q^∞} τ < ∞` has
`Γ(Q) L_Q ≥ log (1/α)`. The proof is Wald's inequality,
`ProbabilityTheory.toENNReal_log_inv_div_bipolarRate_le_lintegral`; the hypothesis `τ ≥ 1` serves
when `Γ(Q) = ∞`, see `Ramdas2026Complete.exists_counterexample_proposition_3_24`. -/
theorem proposition_3_24 {Pcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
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

/-! ### The threshold tests of the e-process of Lemma 3.22 -/

/-- **Threshold tests are sequential tests**: the threshold test
`τ_α = inf {n ≥ 1 | E_n ≥ 1/α}` of an e-process is a level-`α` sequential test. It comes no earlier
than the first time `E` reaches `1/α`, a level-`α` test by Ville's inequality
(`ProbabilityTheory.IsEProcess.isLevelStoppingTime_hittingAfter`). -/
lemma isLevelStoppingTime_hittingAfter_one {Pcal : Set (Measure 𝓧)}
    {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hE : IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)) (α : ℝ≥0∞) :
    IsLevelStoppingTime (hittingAfter E (Ici α⁻¹) 1) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      (iidNull Pcal) α where
  isStoppingTime := hE.adapted.isStoppingTime_hittingAfter measurableSet_Ici
  measure_lt_top_le P hPm := by
    refine le_trans (measure_mono ?_) ((hE.isLevelStoppingTime_hittingAfter α).measure_lt_top_le
      P hPm)
    intro ω hω
    exact (hittingAfter_mono E _ zero_le_one ω).trans_lt hω

/-- **Expected stopping times of the threshold tests** [Ram26, proofs of Proposition 3.24 and
Corollary 3.28]: for bets `g j ∈ 𝒢_{m j}`, the cash-hedged e-process `E` of Lemma 3.22 has, at
every probability measure `Q` with `s(Q) = sup_j (1 / m j) 𝔼_{Q^{m j}} log (g j) > 0`, threshold
tests `τ_α = inf {n ≥ 1 | E_n ≥ 1/α}` of finite expectation with
`limsup_{α → 0} 𝔼_{Q^∞} τ_α / log (1/α) ≤ 1 / s(Q)` (`1 / ∞ = 0`), by the bound (3.11) of each
bet of positive mean. -/
lemma exists_isCashHedged_limsup_le {Pcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) {m : ℕ → ℕ}
    {g : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ} (hm : ∀ j, 1 ≤ m j)
    (hg : ∀ j, IsBoundedBet Pcal (m j) (g j)) :
    ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsCashHedged Pcal E ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        0 < ⨆ j, (((∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) :
          EReal) →
        (∀ α : ℝ, 0 < α → α < 1 → ∫⁻ ω, ENat.toENNReal (hittingAfter E (Ici
            (ENNReal.ofReal α)⁻¹) 1 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ⊤) ∧
        limsup (fun α : ℝ ↦ (∫⁻ ω, ENat.toENNReal (hittingAfter E (Ici
            (ENNReal.ofReal α)⁻¹) 1 ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / ENNReal.ofReal
                (Real.log (1 / α))) (𝓝[>] 0) ≤
          (⨆ j, (((∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) :
            EReal)).toENNReal⁻¹ := by
  obtain ⟨E, w, hcash, -, hw, hlim⟩ := lemma_3_22 hP hm hg
  refine ⟨E, hcash, fun Q _ hpos ↦ ?_⟩
  set μ : ℕ → ℝ := fun j ↦ ∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin (m j) ↦ Q)
    with hμ_def
  set s : EReal := ⨆ j, ((μ j / m j : ℝ) : EReal)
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
    obtain ⟨j, hj⟩ := lt_iSup_iff.1 hpos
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
  -- the bound (3.11) of every bet of positive mean
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  have hc' : c⁻¹ < s.toENNReal := ENNReal.inv_lt_iff_inv_lt.1 hc
  have hc'' : ((c⁻¹ : ℝ≥0∞) : EReal) < s := by
    rw [← EReal.coe_toENNReal hpos.le]
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.2 hc'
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

/-- **Sharp expected stopping times** [Ram26, Proposition 3.24, (3.18)]: under countable rate
recovery, some e-process `E` for `𝒫` has threshold tests `τ_α = inf {n ≥ 1 | E_n ≥ 1/α}` with
finite expectation and `𝔼_{Q^∞} τ_α / log (1/α) → 1 / Γ(Q)` as `α → 0`, for every `Q ∈ 𝒬` with
`Γ(Q) > 0` (`1 / ∞ = 0`). The upper bound is `Ramdas2026Complete.exists_isCashHedged_limsup_le`,
the lower bound Wald's inequality at each level. -/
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
  obtain ⟨E, hcash, hE⟩ := exists_isCashHedged_limsup_le hP hm hg
  refine ⟨E, hcash.1, fun Q hQm hΓ ↦ ?_⟩
  have := hQ Q hQm
  rw [hrec Q hQm] at hΓ
  obtain ⟨hfin, hlimsup⟩ := hE Q hΓ
  rw [← hrec Q hQm] at hlimsup
  refine ⟨hfin, tendsto_of_le_liminf_of_limsup_le ?_ hlimsup⟩
  -- the information lower bound at each level
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [Ioo_mem_nhdsGT one_pos] with α hα
  have hℓ0 : 0 < Real.log (1 / α) :=
    Real.log_pos (by rw [one_div]; exact (one_lt_inv₀ hα.1).2 hα.2)
  have h := toENNReal_log_inv_div_bipolarRate_le_lintegral Q hP
    (isLevelStoppingTime_hittingAfter_one hcash.1 (ENNReal.ofReal α))
  have hlogα : (ENNReal.log (ENNReal.ofReal α)⁻¹).toENNReal =
      ENNReal.ofReal (Real.log (1 / α)) := by
    rw [← ENNReal.ofReal_inv_of_pos hα.1, ENNReal.log_ofReal_of_pos (inv_pos.2 hα.1),
      EReal.real_coe_toENNReal, one_div]
  rw [hlogα, ENNReal.div_eq_inv_mul] at h
  rwa [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hℓ0).ne')
    (Or.inl ENNReal.ofReal_ne_top)]

/-! ### Restarted tests -/

/-- **Sequential tests take values at least `1`**: a level-`α` sequential test, `α < 1`, for a
nonempty null takes values at least `1`, as in [Ram26, Definition 2.1]. The event `τ = 0` is
decided before any observation, so it is empty or everything, and everything would give size
`1`. -/
lemma one_le_of_isLevelStoppingTime {Pcal : Set (Measure 𝓧)} {P₀ : Measure 𝓧} (hP₀ : P₀ ∈ Pcal)
    [IsProbabilityMeasure P₀] {α : ℝ≥0∞} (hα : α < 1) {τ : (ℕ → 𝓧) → WithTop ℕ}
    (hτ : IsLevelStoppingTime τ (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) α)
    (ω : ℕ → 𝓧) : 1 ≤ τ ω := by
  have hm : MeasurableSet[(⊥ : MeasurableSpace (ℕ → 𝓧))] {ω | τ ω ≤ (0 : ℕ)} := by
    have := hτ.isStoppingTime 0
    rwa [Filtration.piLT_zero] at this
  rcases MeasurableSpace.measurableSet_bot_iff.1 hm with h | h
  · by_contra hlt
    have h0 : τ ω ≤ (0 : ℕ) := by
      rw [not_le] at hlt
      generalize τ ω = t at hlt ⊢
      cases t with
      | top => exact absurd hlt (not_lt.2 le_top)
      | coe n =>
        have : n < 1 := WithTop.coe_lt_coe.1 hlt
        exact WithTop.coe_le_coe.2 (by omega)
    have : ω ∈ {ω | τ ω ≤ (0 : ℕ)} := h0
    rw [h] at this
    exact this
  · exfalso
    have h1 := hτ.measure_lt_top_le _ (infinitePi_mem_iidNull hP₀)
    have hu : {ω | τ ω < ⊤} = univ := eq_univ_of_forall fun ω ↦ by
      have h0 : ω ∈ {ω | τ ω ≤ ((0 : ℕ) : WithTop ℕ)} := by rw [h]; exact mem_univ ω
      exact (show τ ω ≤ ((0 : ℕ) : WithTop ℕ) from h0).trans_lt (WithTop.coe_lt_top (0 : ℕ))
    rw [hu, measure_univ] at h1
    exact lt_irrefl _ (h1.trans_lt hα)

/-- **The bets of restarted alarms** [Ram26, proof of Proposition 3.24]: let `T k`, for the scales
`k ≥ 2`, be alarm times with `P^∞(T k ≤ t) ≤ t / k` for every `P ∈ 𝒫` and `t ≥ 1`. Countably many
bounded block bets, the restarted alarm bets of `T k` (`Ramdas2026Complete.restartedAlarmWealth`),
have `b ≤ sup_j (1 / m j) 𝔼_{Q^{m j}} log (g j)` for every probability measure `Q` and every
`b > 0` such that `𝔼_{Q^∞} T k ≤ log k / b` for all large `k`. For `b₁ < b`, at a large scale `k`,
the bets with `q = ⌈μ_k⌉ + 1`, `μ_k = 𝔼_{Q^∞} T k`, reach `(log k - log (μ_k + 2) - 1) / μ_k`
as the number of observations grows, and this exceeds `b₁`. This is the argument of
`Ramdas2026Complete.hasRateRecovery_of_limsup_le` for a given family of alarms. -/
lemma exists_isBoundedBet_le_iSup_of_restartedAlarm [Nonempty 𝓧] {Pcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) {T : ℕ → (ℕ → 𝓧) → WithTop ℕ}
    (hT : ∀ k, 2 ≤ k → IsAlarmTime (T k))
    (hfix : ∀ k, 2 ≤ k → ∀ t : ℕ, 1 ≤ t → ∀ P ∈ Pcal,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T k ω ≤ t} ≤ t / ENNReal.ofReal (k : ℝ)) :
    ∃ (m : ℕ → ℕ) (g : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ), (∀ j, 1 ≤ m j) ∧
      (∀ j, IsBoundedBet Pcal (m j) (g j)) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q] (b : ℝ), 0 < b →
        (∀ᶠ k : ℕ in atTop, ∫⁻ ω, ENat.toENNReal (T k ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤
          ENNReal.ofReal (Real.log k / b)) →
        (b : EReal) ≤ ⨆ j, (((∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) /
          m j : ℝ) : EReal) := by
  obtain ⟨a⟩ := ‹Nonempty 𝓧›
  -- the bets, indexed by `(k₀, q₀, n₀)`: the alarm at the scale `k₀ + 2`, `q = q₀ + 2`, and
  -- `n₀ + 1` observations
  set G : (p : ℕ × ℕ × ℕ) → (Fin (p.2.2 + 1) → 𝓧) → ℝ := fun p x ↦
    restartedAlarmWealth (T (p.1 + 2)) (p.1 + 2) (p.2.1 + 2) (p.2.2 + 1)
      (appendSeq x fun _ ↦ a)
  have hG (p : ℕ × ℕ × ℕ) : IsBoundedBet Pcal (p.2.2 + 1) (G p) :=
    isBoundedBet_restartedAlarmWealth hP (hT _ (Nat.le_add_left 2 _))
      (hfix _ (Nat.le_add_left 2 _)) (by omega) (Nat.le_add_left 2 _) _ a
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  refine ⟨fun j ↦ (e j).2.2 + 1, fun j ↦ G (e j), fun j ↦ Nat.le_add_left 1 _, fun j ↦ hG (e j),
    fun Q _ b hb hev ↦ ?_⟩
  set F : ℕ × ℕ × ℕ → EReal := fun p ↦ (((∫ x, Real.log (G p x)
    ∂Measure.pi (fun _ : Fin (p.2.2 + 1) ↦ Q)) / (p.2.2 + 1 : ℕ) : ℝ) : EReal)
  change (b : EReal) ≤ ⨆ j, F (e j)
  rw [he.iSup_comp F]
  -- every `y < b` is below some `0 < b₁ < b`
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  obtain ⟨b₁, hyb₁, hb₁b⟩ := EReal.lt_iff_exists_real_btwn.1 (max_lt hy (EReal.coe_pos.2 hb))
  have hb₁0 : 0 < b₁ := by exact_mod_cast (le_max_right y 0).trans_lt hyb₁
  have hb₁b' : b₁ < b := by exact_mod_cast hb₁b
  refine ((le_max_left y 0).trans hyb₁.le).trans ?_
  -- a large scale `k`
  set U : ℕ → ℝ := fun k ↦ Real.log k / b
  have hU : Tendsto U atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hb
  have hev2 : ∀ᶠ k : ℕ in atTop, (Real.log (U k + 2) + 1) / U k < b - b₁ :=
    (tendsto_log_add_two_add_one_div.comp hU).eventually (gt_mem_nhds (by linarith))
  have hev3 : ∀ᶠ k : ℕ in atTop, 2 + 1 / b * Real.log k < k :=
    tendsto_natCast_atTop_atTop.eventually (eventually_add_mul_log_lt 2 (1 / b))
  obtain ⟨k, ⟨⟨⟨hk2, hkμ⟩, hkU⟩, hkq⟩, hkU0⟩ := ((((eventually_ge_atTop 2).and hev).and
    hev2).and hev3).and (hU.eventually_gt_atTop 0) |>.exists
  obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 2 := ⟨k - 2, by omega⟩
  have hTk := hT (k₀ + 2) (Nat.le_add_left 2 k₀)
  -- `μ_k = 𝔼_{Q^∞} T_k ≤ log k / b`
  set μ := ∫⁻ ω, ENat.toENNReal (T (k₀ + 2) ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  have hμtop : μ ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hkμ
  have hμ1 : 1 ≤ μ := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by simp
    _ ≤ μ := lintegral_mono fun ω ↦ by
        have h1 : (1 : ℕ∞) ≤ T (k₀ + 2) ω := hTk.2 ω
        simpa using ENat.toENNReal_le.2 h1
  set μr := μ.toReal
  have hμr1 : 1 ≤ μr := by
    simpa using ENNReal.toReal_mono hμtop hμ1
  have hμr0 : 0 < μr := one_pos.trans_le hμr1
  have hμU : μr ≤ U (k₀ + 2) := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hkμ
    rwa [ENNReal.toReal_ofReal hkU0.le] at this
  -- `q = ⌈μ_k⌉ + 1`
  set d := ⌈μr⌉₊
  have hd1 : μr ≤ d := Nat.le_ceil μr
  have hd2 : (d : ℝ) < μr + 1 := Nat.ceil_lt_add_one hμr0.le
  have hd0 : 1 ≤ d := by
    have : (0 : ℝ) < d := hμr0.trans_le hd1
    exact_mod_cast this
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, d + 1 = q₀ + 2 := ⟨d - 1, by omega⟩
  have hqk : q₀ + 2 ≤ k₀ + 2 := by
    have h1 : ((q₀ + 2 : ℕ) : ℝ) < ((k₀ + 2 : ℕ) : ℝ) := by
      have e : ((q₀ + 2 : ℕ) : ℝ) = (d : ℝ) + 1 := by rw [← hq₀]; push_cast; ring
      have : U (k₀ + 2) = 1 / b * Real.log ((k₀ + 2 : ℕ) : ℝ) := by
        simp only [U]
        ring
      rw [e]
      linarith
    exact_mod_cast h1.le
  have hq1 : μr ≤ ((q₀ + 2 : ℕ) : ℝ) - 1 := by
    rw [← hq₀]
    push_cast
    linarith
  have hq2 : ((q₀ + 2 : ℕ) : ℝ) ≤ μr + 2 := by
    rw [← hq₀]
    push_cast
    linarith
  -- the bets at the scale `k` and `q` reach `log (k / q) / μ_k + log ((q - 1) / q)`
  set L := Real.log (((k₀ + 2 : ℕ) : ℝ) / ((q₀ + 2 : ℕ) : ℝ))
  set r := Real.log ((((q₀ + 2 : ℕ) : ℝ) - 1) / ((q₀ + 2 : ℕ) : ℝ))
  have hsup : ((L / μr + r : ℝ) : EReal) ≤ ⨆ p, F p := by
    refine le_of_tendsto (EReal.tendsto_coe.2 ((tendsto_renewal_bound μr L r).comp
      (tendsto_add_atTop_nat 1))) (Eventually.of_forall fun n₀ ↦ ?_)
    refine le_trans ?_ (le_iSup F (k₀, q₀, n₀))
    have h := le_integral_log_restartedAlarmWealth hTk (by omega : 1 ≤ k₀ + 2)
      (Nat.le_add_left 2 q₀) hqk a Q hμtop (n₀ + 1)
    simp only [Function.comp_apply, F, G]
    exact EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right h (by positivity))
  refine le_trans ?_ hsup
  refine EReal.coe_le_coe_iff.2 ?_
  -- `b₁ ≤ (log k - log (μ_k + 2) - 1) / μ_k ≤ log (k / q) / μ_k + log ((q - 1) / q)`
  refine le_trans ?_ (log_sub_log_sub_one_div_le hμr0 (by omega : 1 ≤ k₀ + 2) hq1 hq2)
  set u := U (k₀ + 2)
  set K := Real.log ((k₀ + 2 : ℕ) : ℝ) - Real.log (u + 2) - 1
  have hlogk : Real.log ((k₀ + 2 : ℕ) : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (by omega : 1 < k₀ + 2))).ne'
  have hKu : K / u = b - (Real.log (u + 2) + 1) / u := by
    have hu : u = Real.log ((k₀ + 2 : ℕ) : ℝ) / b := rfl
    simp only [K]
    rw [hu]
    field_simp
    ring
  have hK : b₁ < K / u := by rw [hKu]; linarith
  have hK0 : 0 < K := by
    have := mul_lt_mul_of_pos_right hK hkU0
    rw [div_mul_cancel₀ _ hkU0.ne'] at this
    nlinarith
  have hlog : Real.log (μr + 2) ≤ Real.log (u + 2) := Real.log_le_log (by positivity)
    (by linarith)
  calc b₁ ≤ K / u := hK.le
  _ ≤ K / μr := div_le_div_of_nonneg_left hK0.le hμr0 hμU
  _ ≤ (Real.log ((k₀ + 2 : ℕ) : ℝ) - Real.log (μr + 2) - 1) / μr :=
    div_le_div_of_nonneg_right (by simp only [K]; linarith) hμr0.le

/-- **Bets from sharp sequential tests** [Ram26, proofs of Proposition 3.24 and Corollary 3.28]: if
level-`α` sequential tests `τ α` have `limsup_{α → 0} 𝔼_{Q^∞} τ α / log (1/α) ≤ 1 / r(Q)` for
every `Q ∈ 𝒬`, with `r > 0` on `𝒬`, then countably many bounded block bets have
`r(Q) ≤ sup_j (1 / m j) 𝔼_{Q^{m j}} log (g j)` on `𝒬`. The tests at the levels `1/k` are alarm
times with `P^∞(τ ≤ t) ≤ 1/k ≤ t / k`, whose restarted alarm bets serve
(`Ramdas2026Complete.exists_isBoundedBet_le_iSup_of_restartedAlarm`). -/
lemma exists_isBoundedBet_le_iSup_of_isLevelStoppingTime {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    {r : Measure 𝓧 → EReal} (hr : ∀ Q ∈ Qcal, 0 < r Q) {τ : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hτ : ∀ α : ℝ, 0 < α → α < 1 →
      IsLevelStoppingTime (τ α) (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal)
          (ENNReal.ofReal α))
    (hrate : ∀ Q ∈ Qcal, limsup (fun α : ℝ ↦
      (∫⁻ ω, ENat.toENNReal (τ α ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) / ENNReal.ofReal
          (Real.log (1 / α))) (𝓝[>] 0) ≤ (r Q).toENNReal⁻¹) :
    ∃ (m : ℕ → ℕ) (g : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ), (∀ j, 1 ≤ m j) ∧
      (∀ j, IsBoundedBet Pcal (m j) (g j)) ∧ ∀ Q ∈ Qcal, r Q ≤
        ⨆ j, (((∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) :
          EReal) := by
  rcases isEmpty_or_nonempty 𝓧 with h𝓧 | h𝓧
  · -- no probability measure lives on an empty space: there is no alternative
    refine ⟨fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ le_rfl, fun _ ↦ isBoundedBet_one hP 1,
      fun Q hQm ↦ ?_⟩
    have := hQ Q hQm
    have h1 := measure_univ (μ := Q)
    rw [Set.univ_eq_empty_iff.2 h𝓧, measure_empty] at h1
    exact absurd h1 zero_ne_one
  rcases Pcal.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · -- against the empty null, the rates are infinite and recovered
    obtain ⟨m, g, hm, hg, hrec⟩ := hasRateRecovery_empty hQ
    refine ⟨m, g, hm, hg, fun Q hQm ↦ ?_⟩
    have := hQ Q hQm
    rw [← hrec Q hQm, bipolarRate_empty]
    exact le_top
  have := hP P₀ hP₀
  -- the tests at the levels `1/k`, `k ≥ 2`
  have hk (k : ℕ) (hk : 2 ≤ k) : 0 < (k : ℝ)⁻¹ ∧ (k : ℝ)⁻¹ < 1 := by
    have : (2 : ℝ) ≤ k := by exact_mod_cast hk
    exact ⟨by positivity, inv_lt_one_of_one_lt₀ (by linarith)⟩
  have hT (k : ℕ) (h2 : 2 ≤ k) : IsAlarmTime (τ (k : ℝ)⁻¹) :=
    ⟨(hτ _ (hk k h2).1 (hk k h2).2).isStoppingTime, one_le_of_isLevelStoppingTime hP₀
      (ENNReal.ofReal_lt_one.2 (hk k h2).2) (hτ _ (hk k h2).1 (hk k h2).2)⟩
  have hfix (k : ℕ) (h2 : 2 ≤ k) (t : ℕ) (ht : 1 ≤ t) (P : Measure 𝓧) (hPm : P ∈ Pcal) :
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | τ (k : ℝ)⁻¹ ω ≤ t} ≤
        t / ENNReal.ofReal (k : ℝ) := by
    calc Measure.infinitePi (fun _ : ℕ ↦ P) {ω | τ (k : ℝ)⁻¹ ω ≤ t}
        ≤ Measure.infinitePi (fun _ : ℕ ↦ P) {ω | τ (k : ℝ)⁻¹ ω < ⊤} :=
          measure_mono fun ω hω ↦ lt_of_le_of_lt hω (WithTop.coe_lt_top t)
      _ ≤ ENNReal.ofReal (k : ℝ)⁻¹ :=
          (hτ _ (hk k h2).1 (hk k h2).2).measure_lt_top_le _ (infinitePi_mem_iidNull hPm)
      _ = 1 / ENNReal.ofReal (k : ℝ) := by
          rw [ENNReal.ofReal_inv_of_pos (by have := (hk k h2).1; positivity), one_div]
      _ ≤ t / ENNReal.ofReal (k : ℝ) := by
          gcongr
          exact_mod_cast ht
  obtain ⟨m, g, hm, hg, hle⟩ := exists_isBoundedBet_le_iSup_of_restartedAlarm hP
    (T := fun k ↦ τ (k : ℝ)⁻¹) hT hfix
  refine ⟨m, g, hm, hg, fun Q hQm ↦ ?_⟩
  have := hQ Q hQm
  -- every `y < r(Q)` is below some real `b ∈ (0, r(Q))`
  refine le_of_forall_lt_imp_le_of_dense fun y hy ↦ ?_
  obtain ⟨b, hyb, hbr⟩ := EReal.lt_iff_exists_real_btwn.1 (max_lt hy (hr Q hQm))
  have hb0 : 0 < b := by exact_mod_cast (le_max_right y 0).trans_lt hyb
  refine ((le_max_left y 0).trans hyb.le).trans (hle Q b hb0 ?_)
  -- `1 / r(Q) < 1 / b`
  have hinv : (r Q).toENNReal⁻¹ < ENNReal.ofReal (1 / b) := by
    have h1 : ENNReal.ofReal b < (r Q).toENNReal := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_toENNReal (hr Q hQm).le,
        EReal.coe_ennreal_ofReal, max_eq_left hb0.le]
      exact hbr
    rw [one_div, ENNReal.ofReal_inv_of_pos hb0]
    exact ENNReal.inv_lt_inv.2 h1
  -- the levels `1/k` tend to `0`
  have hlev : Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹) atTop (𝓝[>] 0) :=
    tendsto_inv_atTop_nhdsGT_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlev.eventually (eventually_lt_of_limsup_lt ((hrate Q hQm).trans_lt hinv)),
    eventually_ge_atTop 2] with k hk' hk2
  have hlogk : 0 < Real.log k := Real.log_pos (by exact_mod_cast (by omega : 1 < k))
  rw [one_div, inv_inv] at hk'
  have h := (ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hlogk).ne')
    (Or.inl ENNReal.ofReal_ne_top)).1 hk'
  refine h.le.trans_eq ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

/-- **The converse** [Ram26, Proposition 3.24]: if `Γ(Q) > 0` for every `Q ∈ 𝒬` and level-`α`
sequential tests `τ α` have `limsup_{α → 0} 𝔼_{Q^∞} τ α / log (1/α) ≤ 1 / Γ(Q)` for every
`Q ∈ 𝒬`, then countable rate recovery holds: the bets of the restarted tests
(`Ramdas2026Complete.exists_isBoundedBet_le_iSup_of_isLevelStoppingTime`) recover the rates. -/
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
  obtain ⟨m, g, hm, hg, hle⟩ :=
    exists_isBoundedBet_le_iSup_of_isLevelStoppingTime hP hQ hpos hτ hrate
  exact hasRateRecovery_of_le_iSup hP hQ hm hg hle

end Ramdas2026Complete
