/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.BipolarRate.StoppingTime
import LMLExplore.MeasureTheory.Integral.Lebesgue.ENat

/-!
# The information lower bound for alarm times

Let `S₁` be a set of probability measures on `𝓧` (the null, or pre-change laws) and `Q₁` a
probability measure on `𝓧` (the alternative, or post-change law). The observations are the
coordinates of `ℕ → 𝓧`, with the i.i.d. laws `Measure.infinitePi fun _ ↦ P` and the filtration
`Filtration.piLT`; write `d = bipolarRate Q₁ S₁` for the intrinsic growth rate of `Q₁` against
`S₁`.

An alarm time `T` of a change detection procedure with the fixed-horizon false-alarm bounds
`P^ℕ (T ≤ n) ≤ n / γ` for every `P ∈ S₁` and every `n` cannot raise an alarm quickly under the
i.i.d. law of `Q₁`: if `μ = 𝔼_{Q₁^ℕ} T` is finite and `T ≥ 1`, then
`d μ + μ log μ - (μ - 1) log (μ - 1) ≥ log γ`, and in particular `d μ + log μ + 1 ≥ log γ`
[Ram26, Proposition 4.7]. For a family of alarm times `T_γ` with these bounds at every scale
`γ ≥ 1`, `liminf_{γ → ∞} 𝔼_{Q₁^ℕ} T_γ / log γ ≥ 1 / d`.

## Main statements

* `MeasureTheory.setLIntegral_pow_toNat_le_div`: if `μ (T ≤ t) ≤ t / γ` for every `t`, then
  `∫_{T < ∞} r ^ T ∂μ ≤ r / ((1 - r) γ)` for `r < 1` [Ram26, proof of Proposition 4.7].
* `ProbabilityTheory.log_add_log_add_mul_log_le_mul_bipolarRate`: for every `ρ ∈ (0, 1)`,
  `log γ + log ((1 - ρ) / ρ) + μ log ρ ≤ μ d` [Ram26, proof of Proposition 4.7].
* `ProbabilityTheory.log_le_mul_add_mul_log_sub_of_measure_le_div`:
  `log γ ≤ d μ + μ log μ - (μ - 1) log (μ - 1)` [Ram26, Proposition 4.7].
* `ProbabilityTheory.log_le_mul_add_log_add_one_of_measure_le_div`:
  `log γ ≤ d μ + log μ + 1` [Ram26, Proposition 4.7].
* `ProbabilityTheory.inv_toENNReal_bipolarRate_le_liminf_lintegral_div_log_of_measure_le_div`:
  `liminf_{γ → ∞} 𝔼_{Q₁^ℕ} T_γ / log γ ≥ 1 / d` [Ram26, Proposition 4.7].

## Implementation notes

The proof is not that of [Ram26], which restarts the alarm after each false alarm, bounds the
probability that `k` runs end by time `n` under the null and applies the law of large numbers under
`Q₁`. Here, the fixed-horizon bounds give `𝔼_P[ρ ^ T 𝟙{T < ∞}] ≤ ρ / ((1 - ρ) γ)` for every
`P ∈ S₁` (summation by parts, [Ram26, proof of Proposition 4.7]), so that
`Y = γ (1 - ρ) / ρ · ρ ^ T` is an e-variable at the stopping time `T`. The Wald inequality at the
bipolar rate (`ProbabilityTheory.eintegral_log_le_lintegral_mul_bipolarRate`) gives
`𝔼_{Q₁^ℕ}[log Y] ≤ μ d`, which is the bound for `ρ`. With `ρ = e^{-λ}` this is the bound
`d μ ≥ log γ + log (e^λ - 1) - λ μ` of the proof of [Ram26, Proposition 4.7], and
`ρ = (μ - 1) / μ` optimizes it.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter
open scoped ENNReal Topology

/-! ### Geometric sums in `ℝ≥0∞` -/

namespace ENNReal

/-- The tail `∑_{t ≥ s} (1 - r) r ^ t` of the geometric series is `r ^ s`, for `r < 1`. -/
lemma tsum_indicator_Ici_one_sub_mul_pow {r : ℝ≥0∞} (hr : r < 1) (s : ℕ) :
    ∑' t, Set.indicator (Set.Ici s) (fun t ↦ (1 - r) * r ^ t) t = r ^ s := by
  rw [← (CompleteLattice.summable (f := fun n ↦ Set.indicator (Set.Ici s)
    (fun t ↦ (1 - r) * r ^ t) (n + s))).sum_add_tsum_nat_add']
  have h1 : ∑ i ∈ Finset.range s, Set.indicator (Set.Ici s) (fun t ↦ (1 - r) * r ^ t) i = 0 :=
    Finset.sum_eq_zero fun i hi ↦ Set.indicator_of_notMem (by simpa using hi) _
  have h2 : ∀ i, Set.indicator (Set.Ici s) (fun t ↦ (1 - r) * r ^ t) (i + s) =
      (1 - r) * r ^ s * r ^ i := fun i ↦ by
    rw [Set.indicator_of_mem (by simp)]; ring
  simp_rw [h1, h2, zero_add, ENNReal.tsum_mul_left, ENNReal.tsum_geometric]
  rw [mul_right_comm, ENNReal.mul_inv_cancel (tsub_pos_of_lt hr).ne'
    (ENNReal.sub_ne_top ENNReal.one_ne_top), one_mul]

/-- `∑ t r ^ t = r / (1 - r) ^ 2` for `r < 1`, in `ℝ≥0∞`. -/
lemma tsum_coe_mul_geometric_of_lt_one {r : ℝ≥0∞} (hr : r < 1) :
    ∑' t : ℕ, (t : ℝ≥0∞) * r ^ t = r / (1 - r) ^ 2 := by
  have hr' : r.toReal < 1 := by
    rw [← ENNReal.toReal_one]; exact ENNReal.toReal_strict_mono ENNReal.one_ne_top hr
  have hr0 : 0 ≤ r.toReal := ENNReal.toReal_nonneg
  have hnorm : ‖r.toReal‖ < 1 := by rwa [Real.norm_of_nonneg hr0]
  have hrr : r = ENNReal.ofReal r.toReal :=
    (ENNReal.ofReal_toReal (hr.trans ENNReal.one_lt_top).ne).symm
  have h : ∀ t : ℕ, (t : ℝ≥0∞) * r ^ t = ENNReal.ofReal (t * r.toReal ^ t) := fun t ↦ by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow hr0,
      ← hrr]
  simp_rw [h]
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun t ↦ by positivity)
    (hasSum_coe_mul_geometric_of_norm_lt_one hnorm).summable,
    tsum_coe_mul_geometric_of_norm_lt_one hnorm,
    ENNReal.ofReal_div_of_pos (by nlinarith), ENNReal.ofReal_pow (by linarith),
    ENNReal.ofReal_sub _ hr0, ENNReal.ofReal_one, ← hrr]

end ENNReal

/-- `(t : ℝ≥0∞).toReal = t.toNat` for `t : ℕ∞`, both sides being `0` for `t = ⊤`. -/
lemma ENat.toReal_toENNReal (t : ℕ∞) : (t : ℝ≥0∞).toReal = t.toNat := by
  cases t using ENat.recTopCoe <;> simp

/-! ### Laplace transforms of `ℕ∞`-valued variables -/

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {T : Ω → ℕ∞}

/-- **Summation by parts** for a variable `T` with values in `ℕ∞`: for `r < 1`,
`∫_{T < ∞} r ^ T ∂μ = ∑_t (1 - r) r ^ t μ (T ≤ t)`. -/
lemma setLIntegral_pow_toNat_eq_tsum (hT : Measurable T) {r : ℝ≥0∞} (hr : r < 1) :
    ∫⁻ ω in {ω | T ω ≠ ⊤}, r ^ (T ω).toNat ∂μ =
      ∑' t : ℕ, (1 - r) * r ^ t * μ {ω | T ω ≤ t} := by
  have hs : MeasurableSet {ω | T ω ≠ ⊤} := (measurableSet_singleton ⊤).compl.preimage hT
  have hpt : ∀ ω, Set.indicator {ω | T ω ≠ ⊤} (fun ω ↦ r ^ (T ω).toNat) ω =
      ∑' t : ℕ, (1 - r) * r ^ t * Set.indicator {ω | T ω ≤ t} 1 ω := fun ω ↦ by
    cases h : T ω with
    | top => simp [h]
    | coe s =>
      rw [Set.indicator_of_mem (by simp [h]), h, ENat.toNat_natCast,
        ← ENNReal.tsum_indicator_Ici_one_sub_mul_pow hr s]
      congr 1 with t
      by_cases hst : s ≤ t
      · simp [h, hst]
      · simp [h, hst]
  have hle : ∀ t : ℕ, MeasurableSet {ω | T ω ≤ t} := fun t ↦
    hT (Set.to_countable (Set.Iic (t : ℕ∞))).measurableSet
  rw [← lintegral_indicator hs]
  simp_rw [hpt]
  rw [lintegral_tsum fun t ↦ ((measurable_one.indicator (hle t)).const_mul _).aemeasurable]
  congr 1 with t
  rw [lintegral_const_mul _ (measurable_one.indicator (hle t)), lintegral_indicator_one (hle t)]

/-- **The Laplace transform of an alarm time** [Ram26, proof of Proposition 4.7]: if
`μ (T ≤ t) ≤ t / γ` for every `t`, then `∫_{T < ∞} r ^ T ∂μ ≤ r / ((1 - r) γ)` for `r < 1`. -/
lemma setLIntegral_pow_toNat_le_div (hT : Measurable T) {r : ℝ≥0∞} (hr : r < 1) {γ : ℝ≥0∞}
    (hfix : ∀ t : ℕ, μ {ω | T ω ≤ t} ≤ t / γ) :
    ∫⁻ ω in {ω | T ω ≠ ⊤}, r ^ (T ω).toNat ∂μ ≤ r / ((1 - r) * γ) := by
  have h0 : 1 - r ≠ 0 := (tsub_pos_of_lt hr).ne'
  have htop : 1 - r ≠ ⊤ := ENNReal.sub_ne_top ENNReal.one_ne_top
  rw [setLIntegral_pow_toNat_eq_tsum hT hr]
  calc ∑' t : ℕ, (1 - r) * r ^ t * μ {ω | T ω ≤ t}
  _ ≤ ∑' t : ℕ, (1 - r) * r ^ t * (t / γ) := tsum_le_tsum fun t ↦ by gcongr; exact hfix t
  _ = (1 - r) * γ⁻¹ * ∑' t : ℕ, (t : ℝ≥0∞) * r ^ t := by
    rw [← ENNReal.tsum_mul_left]
    congr 1 with t
    rw [div_eq_mul_inv]; ring
  _ = ((1 - r) * (1 - r)⁻¹) * (r * ((1 - r)⁻¹ * γ⁻¹)) := by
    rw [ENNReal.tsum_coe_mul_geometric_of_lt_one hr, div_eq_mul_inv, ENNReal.inv_pow]; ring
  _ = r / ((1 - r) * γ) := by
    rw [ENNReal.mul_inv_cancel h0 htop, one_mul, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inl h0) (Or.inl htop)]

end MeasureTheory

/-! ### The information lower bound -/

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-- **The information bound for one bet** [Ram26, proof of Proposition 4.7]. Let `T` be a stopping
time of `Filtration.piLT` with `P^ℕ (T ≤ n) ≤ n / γ` for every `P` in a nonempty null `S₁` and
every `n`, and with a finite expectation `μ` under the i.i.d. law of `Q₁`. For every
`ρ ∈ (0, 1)`, `log γ + log ((1 - ρ) / ρ) + μ log ρ ≤ μ d`, where `d` is the bipolar rate of `Q₁`
against `S₁`: `γ (1 - ρ) / ρ · ρ ^ T` is an e-variable at `T`, to which the Wald inequality at the
bipolar rate applies. With `ρ = e^{-λ}`, this is the bound `d μ ≥ log γ + log (e^λ - 1) - λ μ` of
[Ram26, proof of Proposition 4.7]. -/
lemma log_add_log_add_mul_log_le_mul_bipolarRate (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) (hS₁ne : S₁.Nonempty) {γ : ℝ} (hγ : 0 < γ)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime Filtration.piLT T)
    (hfix : ∀ P ∈ S₁, ∀ n : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ)
    (hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) ≠ ⊤)
    {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) :
    ((Real.log γ + Real.log ((1 - ρ) / ρ) + (∫⁻ ω, ENat.toENNReal (T ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal * Real.log ρ : ℝ) : EReal) ≤
      ((∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) : ℝ≥0∞) : EReal) *
        bipolarRate Q₁ S₁ := by
  set Qi := Measure.infinitePi (fun _ : ℕ ↦ Q₁)
  set c := γ * ((1 - ρ) / ρ) with hc_def
  have hc : 0 < c := mul_pos hγ (div_pos (by linarith) hρ0)
  -- the e-variable `c ρ ^ T` at `T`
  set Y : (ℕ → 𝓧) → ℝ≥0∞ := fun ω ↦ ENNReal.ofReal (c * ρ ^ ENat.toNat (T ω))
  have hTm := hT.measurable_enat
  have hTe : Measurable fun ω ↦ ENat.toENNReal (T ω) := measurable_from_top.comp hTm
  have hτQ : ∀ᵐ ω ∂Qi, T ω ≠ ⊤ := ae_ne_top_of_lintegral_toENNReal_ne_top hTm.aemeasurable hμ
  have hY : Measurable[hT.measurableSpace] Y :=
    (Measurable.of_discrete
      (f := fun t : WithTop ℕ ↦ ENNReal.ofReal (c * ρ ^ ENat.toNat t))).comp hT.measurable
  have hYS : ∀ P ∈ S₁, ∫⁻ ω in {ω | T ω ≠ ⊤}, Y ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤ 1 := by
    intro P hP
    have hYeq : ∀ ω, Y ω = ENNReal.ofReal c * ENNReal.ofReal ρ ^ ENat.toNat (T ω) := fun ω ↦ by
      simp only [Y, ENNReal.ofReal_mul hc.le, ENNReal.ofReal_pow hρ0.le]
    have hρ1' : ENNReal.ofReal ρ < 1 := by rw [ENNReal.ofReal_lt_one]; exact hρ1
    simp_rw [hYeq]
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    calc ENNReal.ofReal c * ∫⁻ ω in {ω | T ω ≠ ⊤}, ENNReal.ofReal ρ ^ ENat.toNat (T ω)
          ∂Measure.infinitePi (fun _ : ℕ ↦ P)
    _ ≤ ENNReal.ofReal c * (ENNReal.ofReal ρ / ((1 - ENNReal.ofReal ρ) * ENNReal.ofReal γ)) := by
      gcongr
      exact setLIntegral_pow_toNat_le_div hTm hρ1' (hfix P hP)
    _ = 1 := by
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_sub _ hρ0.le, ← ENNReal.ofReal_mul (by linarith),
        ← ENNReal.ofReal_div_of_pos (mul_pos (by linarith) hγ), ← ENNReal.ofReal_mul hc.le]
      congr 1
      rw [hc_def]
      field_simp
  have h := eintegral_log_le_lintegral_mul_bipolarRate Q₁ hS₁ hS₁ne hT hY hYS hτQ
  -- its expected logarithm is `log c + μ log ρ`
  have hlog : ∀ ω, ENNReal.log (Y ω) =
      ((Real.log c + (ENat.toENNReal (T ω)).toReal * Real.log ρ : ℝ) : EReal) := fun ω ↦ by
    simp only [Y]
    rw [ENNReal.log_ofReal_of_pos (by positivity), Real.log_mul hc.ne' (by positivity),
      Real.log_pow]
    congr 3
    exact (ENat.toReal_toENNReal (T ω)).symm
  have hint : Integrable (fun ω ↦ (ENat.toENNReal (T ω)).toReal) Qi :=
    integrable_toReal_of_lintegral_ne_top hTe.aemeasurable hμ
  have hint' : Integrable
      (fun ω ↦ Real.log c + (ENat.toENNReal (T ω)).toReal * Real.log ρ) Qi :=
    (integrable_const _).add (hint.mul_const _)
  have hE : ∫ᵉ ω, ENNReal.log (Y ω) ∂Qi =
      ((Real.log c + (∫⁻ ω, ENat.toENNReal (T ω) ∂Qi).toReal * Real.log ρ : ℝ) : EReal) := by
    rw [eintegral_congr hlog, eintegral_eq_integral hint', integral_add (integrable_const _)
      (hint.mul_const _), integral_const, integral_mul_const,
      integral_toReal hTe.aemeasurable (by
        filter_upwards [hτQ] with ω hω
        exact lt_top_iff_ne_top.2 (ENat.toENNReal_ne_top.2 hω))]
    simp
  rw [hE] at h
  refine le_of_eq_of_le ?_ h
  rw [hc_def, Real.log_mul hγ.ne' (div_pos (by linarith) hρ0).ne']

/-- The optimization over `ρ` of the bounds `L + log ((1 - ρ) / ρ) + m log ρ ≤ D`: at
`ρ = (m - 1) / m` for `m > 1`, and as `ρ → 0` for `m = 1`. -/
private lemma le_add_mul_log_sub_of_forall {L D m : ℝ} (hm : 1 ≤ m)
    (h : ∀ ρ : ℝ, 0 < ρ → ρ < 1 → L + Real.log ((1 - ρ) / ρ) + m * Real.log ρ ≤ D) :
    L ≤ D + (m * Real.log m - (m - 1) * Real.log (m - 1)) := by
  rcases hm.lt_or_eq with hm | rfl
  · -- at `ρ = (m - 1) / m`, `(1 - ρ) / ρ = 1 / (m - 1)`
    have hm0 : 0 < m - 1 := by linarith
    have h1 := h ((m - 1) / m) (div_pos hm0 (by linarith))
      ((div_lt_one (by linarith)).2 (by linarith))
    have e1 : (1 - (m - 1) / m) / ((m - 1) / m) = (m - 1)⁻¹ := by field_simp; ring
    rw [e1, Real.log_inv, Real.log_div hm0.ne' (by linarith)] at h1
    have e2 : m * (Real.log (m - 1) - Real.log m) = m * Real.log (m - 1) - m * Real.log m := by
      ring
    have e3 : (m - 1) * Real.log (m - 1) = m * Real.log (m - 1) - Real.log (m - 1) := by ring
    linarith
  · -- for `m = 1`, let `ρ → 0`
    have hlim : Tendsto (fun ρ : ℝ ↦ L + Real.log (1 - ρ)) (𝓝[>] 0) (𝓝 L) := by
      have hc : ContinuousAt (fun ρ : ℝ ↦ L + Real.log (1 - ρ)) 0 := by
        refine continuousAt_const.add (ContinuousAt.log ?_ ?_)
        · fun_prop
        · norm_num
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    have hle : ∀ᶠ ρ in 𝓝[>] (0 : ℝ), L + Real.log (1 - ρ) ≤ D := by
      filter_upwards [Ioo_mem_nhdsGT one_pos] with ρ ⟨hρ0, hρ1⟩
      have h1 := h ρ hρ0 hρ1
      rw [Real.log_div (by linarith) hρ0.ne', one_mul] at h1
      linarith
    simpa using le_of_tendsto hlim hle

/-- `m log m - (m - 1) log (m - 1) ≤ log m + 1` for `m ≥ 1`, with `0 log 0 = 0`. -/
private lemma mul_log_sub_mul_log_le {m : ℝ} (hm : 1 ≤ m) :
    m * Real.log m - (m - 1) * Real.log (m - 1) ≤ Real.log m + 1 := by
  rcases hm.lt_or_eq with hm | rfl
  · have hm0 : 0 < m - 1 := by linarith
    have h1 := Real.log_le_sub_one_of_pos (div_pos (by linarith : 0 < m) hm0)
    rw [Real.log_div (by linarith) hm0.ne'] at h1
    have h2 : (m - 1) * (Real.log m - Real.log (m - 1)) ≤ (m - 1) * (m / (m - 1) - 1) :=
      mul_le_mul_of_nonneg_left h1 hm0.le
    have e : (m - 1) * (m / (m - 1) - 1) = 1 := by field_simp; ring
    nlinarith
  · simp

/-- A variable with values at least `1` has expectation at least `1`. -/
private lemma one_le_toReal_lintegral {Q : Measure (ℕ → 𝓧)} [IsProbabilityMeasure Q]
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT1 : ∀ᵐ ω ∂Q, 1 ≤ T ω)
    (hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂Q ≠ ⊤) :
    1 ≤ (∫⁻ ω, ENat.toENNReal (T ω) ∂Q).toReal := by
  have : (1 : ℝ≥0∞) ≤ ∫⁻ ω, ENat.toENNReal (T ω) ∂Q := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂Q := by simp
    _ ≤ _ := lintegral_mono_ae (by
        filter_upwards [hT1] with ω hω
        exact ENat.toENNReal_one.symm.le.trans (ENat.toENNReal_le.2 hω))
  simpa using ENNReal.toReal_mono hμ this

/-- **The finite-scale information lower bound** [Ram26, Proposition 4.7]. Let `T` be a stopping
time of `Filtration.piLT` with `P^ℕ (T ≤ n) ≤ n / γ` for every `P ∈ S₁` and every `n`, with
`T ≥ 1` almost surely under the i.i.d. law of `Q₁` and a finite expectation `μ` under it, and let
the bipolar rate `d` of `Q₁` against `S₁` be finite. Then
`log γ ≤ d μ + μ log μ - (μ - 1) log (μ - 1)`, with `0 log 0 = 0`.

[Ram26] asks for `γ ≥ 1` and for `T ≥ 1` everywhere; the proof uses `γ > 0`, and `T ≥ 1` only
under `Q₁`, where it gives `μ ≥ 1`. -/
lemma log_le_mul_add_mul_log_sub_of_measure_le_div (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {γ : ℝ} (hγ : 0 < γ)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime Filtration.piLT T)
    (hT1 : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁), 1 ≤ T ω)
    (hfix : ∀ P ∈ S₁, ∀ n : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ)
    (hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) ≠ ⊤)
    (hd : bipolarRate Q₁ S₁ ≠ ⊤) :
    Real.log γ ≤ (bipolarRate Q₁ S₁).toReal * (∫⁻ ω, ENat.toENNReal (T ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal +
      ((∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal *
          Real.log (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal -
        ((∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal - 1) *
          Real.log ((∫⁻ ω, ENat.toENNReal (T ω)
            ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal - 1)) := by
  -- the null is nonempty, since the bipolar rate of the empty null is `⊤`
  have hS₁ne : S₁.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    rintro rfl
    exact hd (bipolarRate_empty Q₁)
  refine le_add_mul_log_sub_of_forall (one_le_toReal_lintegral hT1 hμ) fun ρ hρ0 hρ1 ↦ ?_
  have h := log_add_log_add_mul_log_le_mul_bipolarRate Q₁ hS₁ hS₁ne hγ hT hfix hμ hρ0 hρ1
  rw [← EReal.coe_ennreal_toReal hμ,
    ← coe_toReal_bipolarRate (fun P hP ↦ (hS₁ P hP).measure_univ.le) hd, ← EReal.coe_mul,
    EReal.coe_le_coe_iff] at h
  linarith

/-- **The simple information lower bound** [Ram26, Proposition 4.7]: under the hypotheses of
`ProbabilityTheory.log_le_mul_add_mul_log_sub_of_measure_le_div`, `log γ ≤ d μ + log μ + 1`. -/
lemma log_le_mul_add_log_add_one_of_measure_le_div (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁]
    (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P) {γ : ℝ} (hγ : 0 < γ)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsStoppingTime Filtration.piLT T)
    (hT1 : ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁), 1 ≤ T ω)
    (hfix : ∀ P ∈ S₁, ∀ n : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ)
    (hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁) ≠ ⊤)
    (hd : bipolarRate Q₁ S₁ ≠ ⊤) :
    Real.log γ ≤ (bipolarRate Q₁ S₁).toReal * (∫⁻ ω, ENat.toENNReal (T ω)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal +
      Real.log (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)).toReal + 1 := by
  have h := log_le_mul_add_mul_log_sub_of_measure_le_div Q₁ hS₁ hγ hT hT1 hfix hμ hd
  have h' := mul_log_sub_mul_log_le (one_le_toReal_lintegral hT1 hμ)
  linarith

/-- **The sharp lower bound on expected alarm times** [Ram26, Proposition 4.7]. Let `T γ`, for
every scale `γ ≥ 1`, be a stopping time of `Filtration.piLT` with `P^ℕ (T γ ≤ n) ≤ n / γ` for every
`P ∈ S₁` and every `n`, and with `T γ ≥ 1` almost surely under the i.i.d. law of `Q₁`, and let the
bipolar rate `d` of `Q₁` against `S₁` be finite. Then
`liminf_{γ → ∞} 𝔼_{Q₁^ℕ} (T γ) / log γ ≥ 1 / d` (`1 / 0 = ∞`).

[Ram26] states the bound for the robust Lorden delay, which is at least `𝔼_{Q₁^ℕ} (T γ)`, and for
`d > 0`; the proof also covers `d = 0`. -/
lemma inv_toENNReal_bipolarRate_le_liminf_lintegral_div_log_of_measure_le_div
    (Q₁ : Measure 𝓧) [IsProbabilityMeasure Q₁] (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {T : ℝ → (ℕ → 𝓧) → WithTop ℕ} (hT : ∀ γ : ℝ, 1 ≤ γ → IsStoppingTime Filtration.piLT (T γ))
    (hT1 : ∀ γ : ℝ, 1 ≤ γ → ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁), 1 ≤ T γ ω)
    (hfix : ∀ γ : ℝ, 1 ≤ γ → ∀ P ∈ S₁, ∀ n : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T γ ω ≤ n} ≤ n / ENNReal.ofReal γ)
    (hd : bipolarRate Q₁ S₁ ≠ ⊤) :
    (bipolarRate Q₁ S₁).toENNReal⁻¹ ≤
      liminf (fun γ : ℝ ↦ (∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)) /
        ENNReal.ofReal (Real.log γ)) atTop := by
  set d := (bipolarRate Q₁ S₁).toReal
  have hS₁' : ∀ P ∈ S₁, P Set.univ ≤ 1 := fun P hP ↦ (hS₁ P hP).measure_univ.le
  have hd0 : 0 ≤ d := EReal.toReal_nonneg (bipolarRate_nonneg Q₁ hS₁')
  have hdE : (bipolarRate Q₁ S₁).toENNReal = ENNReal.ofReal d := EReal.toENNReal_of_ne_top hd
  refine ENNReal.le_of_forall_nnreal_lt fun b hb ↦ ?_
  -- `b d < 1`
  have hbd : (b : ℝ) * d < 1 := by
    rcases hd0.eq_or_lt with h0 | h0
    · rw [← h0, mul_zero]; exact one_pos
    · rw [hdE, ← ENNReal.ofReal_inv_of_pos h0, ← ENNReal.ofReal_coe_nnreal,
        ENNReal.ofReal_lt_ofReal_iff (inv_pos.2 h0)] at hb
      calc (b : ℝ) * d < d⁻¹ * d := mul_lt_mul_of_pos_right hb h0
      _ = 1 := inv_mul_cancel₀ h0.ne'
  -- some `ε > 0` with `b (d + ε) < 1`
  obtain ⟨ε, hε, hε0⟩ : ∃ ε : ℝ, (b : ℝ) * (d + ε) < 1 ∧ 0 < ε := by
    have hlim : Tendsto (fun ε : ℝ ↦ (b : ℝ) * (d + ε)) (𝓝[>] 0) (𝓝 ((b : ℝ) * d)) := by
      have hc : ContinuousAt (fun ε : ℝ ↦ (b : ℝ) * (d + ε)) 0 := by fun_prop
      simpa using hc.tendsto.mono_left nhdsWithin_le_nhds
    exact ((hlim.eventually (gt_mem_nhds hbd)).and self_mem_nhdsWithin).exists
  have hgap : 0 < 1 - (b : ℝ) * (d + ε) := by linarith
  -- for `γ` large, `b log γ ≤ 𝔼 (T γ)`
  refine le_liminf_of_le (by isBoundedDefault) ?_
  filter_upwards [eventually_gt_atTop 1,
    Real.tendsto_log_atTop.eventually_ge_atTop (-Real.log ε / (1 - b * (d + ε)))] with γ hγ hK
  set μT := ∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q₁)
  have hlog : 0 < Real.log γ := Real.log_pos hγ
  by_cases hμ : μT = ⊤
  · rw [hμ, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top]
    exact le_top
  have hm1 : 1 ≤ μT.toReal := one_le_toReal_lintegral (hT1 γ hγ.le) hμ
  have h1 := log_le_mul_add_log_add_one_of_measure_le_div Q₁ hS₁ (by linarith) (hT γ hγ.le)
    (hT1 γ hγ.le) (hfix γ hγ.le) hμ hd
  -- `log μ ≤ ε μ - log ε - 1`
  have h2 : Real.log (ε * μT.toReal) ≤ ε * μT.toReal - 1 :=
    Real.log_le_sub_one_of_pos (by positivity)
  rw [Real.log_mul hε0.ne' (by positivity)] at h2
  rw [div_le_iff₀ hgap] at hK
  have hbm : (b : ℝ) * Real.log γ ≤ μT.toReal := by
    have : (d + ε) * ((b : ℝ) * Real.log γ) ≤ (d + ε) * μT.toReal := by nlinarith
    exact le_of_mul_le_mul_left this (by linarith)
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hlog).ne')
    (Or.inl ENNReal.ofReal_ne_top)]
  calc (b : ℝ≥0∞) * ENNReal.ofReal (Real.log γ) = ENNReal.ofReal (b * Real.log γ) := by
        rw [ENNReal.ofReal_mul b.coe_nonneg, ENNReal.ofReal_coe_nnreal]
  _ ≤ ENNReal.ofReal μT.toReal := ENNReal.ofReal_le_ofReal hbm
  _ = μT := ENNReal.ofReal_toReal hμ

end ProbabilityTheory
