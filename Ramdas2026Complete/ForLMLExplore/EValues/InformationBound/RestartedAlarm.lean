/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.ForLMLExplore.EValues.InformationBound.AlarmTime
public import LMLExplore.EValues.Null.PrefixBet
import LMLExplore.Algebra.BigOperators.Group.Finset.Indicator

/-!
# Restarted alarms

Let `S₁` be a set of laws on `𝓧` (the null). The observations are the coordinates of `ℕ → 𝓧`,
with the i.i.d. laws `Measure.infinitePi fun _ ↦ P` and the filtration `Filtration.piLT`. A round
of duration `σ`, a stopping time with `σ ≥ 1`, is restarted on the fresh observations each time it
ends (`ProbabilityTheory.restartTime`); `restartCount σ n` is the number of rounds completed within
the first `n` observations.

Under the i.i.d. law of a probability measure `Q`, Wald's identity at the stopping index of the
first round that ends after time `n` gives `n + 1 ≤ 𝔼 σ (1 + 𝔼 N_n)`: the elementary renewal
bound. Under the null, if every round pays `c ρ ^ σ` with `𝔼_P[c ρ ^ σ] ≤ 1` and `ρ ≤ 1`, then
`(n + 1)⁻¹ c ^ N_n ρ ^ n` is an e-variable, a function of the first `n` observations: the product
of the payoffs of the rounds completed by time `n` is at least `c ^ N_n ρ ^ n`, and each of the
`n + 1` possible numbers of completed rounds gives an e-variable
(`ProbabilityTheory.isEVar_indicator_restartPayoff`).

For an alarm time `T` with the fixed-horizon false-alarm bounds `P^ℕ (T ≤ t) ≤ t / γ`, capped at
`M`, the payoff `c ρ ^ σ` qualifies when `c (ρ / ((1 - ρ) γ) + ρ ^ M) ≤ 1`, by the Laplace
transform bound of the proof of Proposition 4.7 of [Ram26]. The e-variable then has expected
logarithm about `𝔼 N_n log c + n log ρ ≈ n (log c / μ + log ρ)` under `Q`, with `μ = 𝔼_Q σ`:
restarting an alarm recovers the information `log γ` per `μ` observations that Proposition 4.7 of
[Ram26] bounds from above. This is a form of the bet of the proof of Theorem 4.8 of [Ram26].

## Main definitions

* `ProbabilityTheory.restartCount σ n`: the number of restarted rounds of duration `σ` completed
  within the first `n` observations.

## Main statements

* `ProbabilityTheory.natCast_add_one_le_lintegral_mul_one_add_lintegral_restartCount`: the
  elementary renewal bound `n + 1 ≤ 𝔼 σ (1 + 𝔼 N_n)` under an i.i.d. law.
* `ProbabilityTheory.isEVar_restartCount`: `(n + 1)⁻¹ c ^ N_n ρ ^ n` is an e-variable for the
  i.i.d. null when every round pays an e-variable `c ρ ^ σ`.
* `MeasureTheory.lintegral_pow_toNat_min_le`: the Laplace transform of an alarm time capped at
  `M`.
* `ProbabilityTheory.isEVar_restartCount_min`: the restarted alarm [Ram26, proof of Theorem 4.8].

## Implementation notes

The proof of Theorem 4.8 of [Ram26] restarts the alarm, takes the events that `k` runs end by
time `n` and applies the law of large numbers to the run lengths under `Q`. Here the bet pays `c`
per completed run and `ρ` per observation, so that its expected logarithm under `Q` is linear in
the expected number of completed runs, which Wald's identity bounds from below: no law of large
numbers is needed. Capping the alarm at `M` makes the run lengths finite, as
`ProbabilityTheory.restartTime` asks, at the price of the term `ρ ^ M` in the condition on `c`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter
open TauCeti.Probability (shift measurable_shift_iterate)
open scoped ENNReal

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)} {σ : (ℕ → 𝓧) → ℕ}

/-! ### The number of completed rounds -/

/-- The number of restarted rounds of duration `σ` completed within the first `n` observations:
the number of `k < n` with `restartTime σ (k + 1) ≤ n`. When every round uses at least one
observation, no round after the `n`-th ends by time `n`, so these are all the completed rounds. -/
def restartCount (σ : (ℕ → 𝓧) → ℕ) (n : ℕ) (ω : ℕ → 𝓧) : ℕ :=
  ∑ k ∈ Finset.range n, if restartTime σ (k + 1) ω ≤ n then 1 else 0

/-- When every round uses at least one observation, the rounds that end by time `n` are the first
`J` ones, for some `1 ≤ J ≤ n + 1` (counting the empty round `0`). -/
lemma exists_restartTime_le_iff (hσ1 : ∀ ω, 1 ≤ σ ω) (n : ℕ) (ω : ℕ → 𝓧) :
    ∃ J, 1 ≤ J ∧ J ≤ n + 1 ∧ ∀ j, restartTime σ j ω ≤ n ↔ j < J := by
  classical
  have hn : n < restartTime σ (n + 1) ω := Nat.lt_of_lt_of_le (Nat.lt_succ_self n)
    (le_restartTime hσ1 (n + 1) ω)
  have h : ∃ j, n < restartTime σ j ω := ⟨n + 1, hn⟩
  refine ⟨Nat.find h, (Nat.find_pos h).2 (by simp [restartTime_zero]), Nat.find_min' h hn,
    fun j ↦ ⟨fun hj ↦ ?_, fun hj ↦ not_lt.1 (Nat.find_min h hj)⟩⟩
  by_contra hJ
  have h1 : restartTime σ (Nat.find h) ω ≤ restartTime σ j ω :=
    monotone_restartTime σ ω (not_lt.1 hJ)
  have h2 : n < restartTime σ (Nat.find h) ω := Nat.find_spec h
  omega

/-- The number of rounds completed by time `n` is `J - 1`, for the `J` of
`ProbabilityTheory.exists_restartTime_le_iff`. -/
lemma restartCount_eq_sub_one {J n : ℕ} {ω : ℕ → 𝓧} (hJn : J ≤ n + 1)
    (hJ : ∀ j, restartTime σ j ω ≤ n ↔ j < J) : restartCount σ n ω = J - 1 := by
  have hf : (Finset.range n).filter (fun k ↦ restartTime σ (k + 1) ω ≤ n) =
      Finset.range (J - 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, hJ]
    omega
  rw [restartCount, Finset.sum_boole, hf, Finset.card_range, Nat.cast_id]

/-- At most `n` rounds are completed within the first `n` observations. -/
lemma restartCount_le (n : ℕ) (ω : ℕ → 𝓧) : restartCount σ n ω ≤ n :=
  (Finset.sum_le_sum fun k _ ↦ show (if restartTime σ (k + 1) ω ≤ n then 1 else 0) ≤ 1 by
    split_ifs <;> simp).trans (by simp)

/-- The rounds completed within the first `n` observations end by time `n`. -/
lemma restartTime_restartCount_le (hσ1 : ∀ ω, 1 ≤ σ ω) (n : ℕ) (ω : ℕ → 𝓧) :
    restartTime σ (restartCount σ n ω) ω ≤ n := by
  obtain ⟨J, hJ1, hJn, hJ⟩ := exists_restartTime_le_iff hσ1 n ω
  rw [restartCount_eq_sub_one hJn hJ]
  exact (hJ _).2 (by omega)

/-- The number of completed rounds is measurable. -/
lemma measurable_restartCount (hσm : Measurable σ) (n : ℕ) : Measurable (restartCount σ n) :=
  Finset.measurable_sum _ fun k _ ↦
    (measurable_from_nat (f := fun t : ℕ ↦ if t ≤ n then 1 else 0)).comp
      (measurable_restartTime hσm (k + 1))

/-- The number of rounds completed within the first `n` observations is a function of these
observations. -/
lemma dependsOn_restartCount (hσ : DependsOnBefore σ σ) (n : ℕ) :
    DependsOn (restartCount σ n) (Set.Iio n) := fun ω ω' h ↦
  Finset.sum_congr rfl fun k _ ↦ by
    simp only [(dependsOnBefore_restartTime hσ (k + 1)).le_iff_of_eqOn fun i hi ↦ h i hi]

/-- The expected number of rounds completed within the first `n` observations. -/
lemma lintegral_restartCount (hσm : Measurable σ) (μ : Measure (ℕ → 𝓧)) (n : ℕ) :
    ∫⁻ ω, (restartCount σ n ω : ℝ≥0∞) ∂μ =
      ∑ k ∈ Finset.range n, μ {ω | restartTime σ (k + 1) ω ≤ n} := by
  have hm (k : ℕ) : MeasurableSet {ω | restartTime σ (k + 1) ω ≤ n} :=
    measurable_restartTime hσm (k + 1) measurableSet_Iic
  have hpt (ω : ℕ → 𝓧) : (restartCount σ n ω : ℝ≥0∞) =
      ∑ k ∈ Finset.range n, {ω | restartTime σ (k + 1) ω ≤ n}.indicator 1 ω := by
    rw [restartCount, Nat.cast_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    by_cases hk : restartTime σ (k + 1) ω ≤ n <;> simp [hk]
  simp_rw [hpt]
  rw [lintegral_finsetSum _ fun k _ ↦ measurable_one.indicator (hm k)]
  simp_rw [lintegral_indicator_one (hm _)]

/-! ### The elementary renewal bound -/

/-- **The renewal bound, pathwise**: the durations of the rounds that start by time `n` sum to more
than `n`, the rounds being restarted until one ends after time `n`. -/
lemma add_one_le_sum_restartTime (hσ1 : ∀ ω, 1 ≤ σ ω) (n : ℕ) (ω : ℕ → 𝓧) :
    n + 1 ≤ ∑ j ∈ Finset.range (n + 1),
      if restartTime σ j ω ≤ n then σ ((shift 𝓧)^[restartTime σ j ω] ω) else 0 := by
  obtain ⟨J, hJ1, hJn, hJ⟩ := exists_restartTime_le_iff hσ1 n ω
  have hsum : (∑ j ∈ Finset.range (n + 1),
      if restartTime σ j ω ≤ n then σ ((shift 𝓧)^[restartTime σ j ω] ω) else 0) =
      restartTime σ J ω := by
    rw [restartTime_eq_sum σ J ω, ← Finset.sum_filter]
    congr 1
    ext j
    simp only [Finset.mem_filter, Finset.mem_range, hJ]
    omega
  rw [hsum]
  exact Nat.lt_iff_add_one_le.1 (not_le.1 fun h ↦ lt_irrefl J ((hJ J).1 h))

/-- **Wald's identity for restarted rounds**, as the elementary renewal bound: under an i.i.d. law,
`n + 1 ≤ 𝔼 σ ∑_{j ≤ n} P(the j-th round ends by time n)`. The round `j + 1` starts at the stopping
time `restartTime σ j` and uses fresh observations, so that its expected duration on the event that
it starts by time `n` is `𝔼 σ` times the probability of that event. -/
lemma natCast_add_one_le_lintegral_mul_sum (hσ : DependsOnBefore σ σ) (hσm : Measurable σ)
    (hσ1 : ∀ ω, 1 ≤ σ ω) (Q : Measure 𝓧) [IsProbabilityMeasure Q] (n : ℕ) :
    ((n + 1 : ℕ) : ℝ≥0∞) ≤ (∫⁻ ω, (σ ω : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) *
      ∑ j ∈ Finset.range (n + 1),
        Measure.infinitePi (fun _ : ℕ ↦ Q) {ω | restartTime σ j ω ≤ n} := by
  set μ := Measure.infinitePi (fun _ : ℕ ↦ Q)
  have hσm' : Measurable fun ω ↦ (σ ω : ℝ≥0∞) := measurable_from_nat.comp hσm
  have hS (j : ℕ) := dependsOnBefore_restartTime hσ j
  have hSm (j : ℕ) := measurable_restartTime hσm j
  have hle (j : ℕ) : MeasurableSet {ω | restartTime σ j ω ≤ n} := hSm j measurableSet_Iic
  set F : ℕ → (ℕ → 𝓧) → ℝ≥0∞ := fun j ↦ {ω | restartTime σ j ω ≤ n}.indicator
    (fun ω ↦ (fun _ ↦ (1 : ℝ≥0∞)) ω *
      (fun _ ω ↦ (σ ω : ℝ≥0∞)) (restartTime σ j ω) ((shift 𝓧)^[restartTime σ j ω] ω))
  have hpt (ω : ℕ → 𝓧) : ((n + 1 : ℕ) : ℝ≥0∞) ≤ ∑ j ∈ Finset.range (n + 1), F j ω := by
    have h : ((n + 1 : ℕ) : ℝ≥0∞) ≤ ((∑ j ∈ Finset.range (n + 1), if restartTime σ j ω ≤ n then
        σ ((shift 𝓧)^[restartTime σ j ω] ω) else 0 : ℕ) : ℝ≥0∞) := by
      exact_mod_cast add_one_le_sum_restartTime hσ1 n ω
    refine h.trans_eq ?_
    rw [Nat.cast_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : restartTime σ j ω ≤ n <;> simp [F, hj]
  have hF (j : ℕ) : ∫⁻ ω, F j ω ∂μ = μ {ω | restartTime σ j ω ≤ n} * ∫⁻ ω, (σ ω : ℝ≥0∞) ∂μ := by
    rw [(hS j).lintegral_indicator_mul_comp_shift_iterate (hSm j)
      (dependsOnBefore_iff.2 fun _ _ _ _ _ ↦ rfl)
      measurable_const (g := fun _ ω ↦ (σ ω : ℝ≥0∞)) (fun _ ↦ hσm') Q n, ← Finset.sum_mul,
      ← lintegral_finsetSum (f := fun t ω ↦ {ω | restartTime σ j ω = t}.indicator
        (fun _ ↦ (1 : ℝ≥0∞)) ω) _ fun t _ ↦ measurable_const.indicator
        (hSm j (measurableSet_singleton t))]
    simp_rw [Finset.sum_range_indicator_setOf_eq]
    rw [lintegral_indicator (hle j), setLIntegral_const, one_mul]
  have hFm (j : ℕ) : Measurable (F j) :=
    (measurable_const.mul (measurable_apply_of_countable
      (fun t ↦ hσm'.comp (measurable_shift_iterate t)) (hSm j))).indicator (hle j)
  calc ((n + 1 : ℕ) : ℝ≥0∞) = ∫⁻ _, ((n + 1 : ℕ) : ℝ≥0∞) ∂μ := by simp
  _ ≤ ∫⁻ ω, ∑ j ∈ Finset.range (n + 1), F j ω ∂μ := lintegral_mono hpt
  _ = ∑ j ∈ Finset.range (n + 1), μ {ω | restartTime σ j ω ≤ n} * ∫⁻ ω, (σ ω : ℝ≥0∞) ∂μ := by
    rw [lintegral_finsetSum _ fun j _ ↦ hFm j]
    exact Finset.sum_congr rfl fun j _ ↦ hF j
  _ = _ := by rw [← Finset.sum_mul, mul_comm]

/-- **The elementary renewal bound**: under an i.i.d. law, the expected number `𝔼 N_n` of rounds
completed within the first `n` observations has `n + 1 ≤ 𝔼 σ (1 + 𝔼 N_n)`. -/
lemma natCast_add_one_le_lintegral_mul_one_add_lintegral_restartCount (hσ : DependsOnBefore σ σ)
    (hσm : Measurable σ) (hσ1 : ∀ ω, 1 ≤ σ ω) (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (n : ℕ) :
    ((n + 1 : ℕ) : ℝ≥0∞) ≤ (∫⁻ ω, (σ ω : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) *
      (1 + ∫⁻ ω, (restartCount σ n ω : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) := by
  refine (natCast_add_one_le_lintegral_mul_sum hσ hσm hσ1 Q n).trans_eq ?_
  rw [lintegral_restartCount hσm, Finset.sum_range_succ', add_comm]
  simp [restartTime_zero]

/-! ### The bet on the completed rounds -/

/-- The product of the payoffs `c ρ ^ σ` of the first `k` rounds is `c ^ k ρ ^ (restartTime σ k)`.
-/
lemma restartPayoff_mul_pow (c ρ : ℝ≥0∞) (k : ℕ) (ω : ℕ → 𝓧) :
    restartPayoff σ (fun ω ↦ c * ρ ^ σ ω) k ω = c ^ k * ρ ^ restartTime σ k ω := by
  rw [restartPayoff_eq_prod, restartTime_eq_sum, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, Finset.prod_pow_eq_pow_sum]

/-- **The bet on the completed rounds.** Let every round, of duration a stopping time `σ ≥ 1`, pay
`c ρ ^ σ` with `ρ ≤ 1` and `𝔼_P[c ρ ^ σ] ≤ 1` for every `P ∈ S₁`. Then
`(n + 1)⁻¹ c ^ N_n ρ ^ n`, with `N_n` the number of rounds completed within the first `n`
observations, is an e-variable for the i.i.d. null: it is at most the average over `k ≤ n` of the
products of the payoffs of the first `k` rounds on the event that they end by time `n`. -/
lemma isEVar_restartCount (hσ : DependsOnBefore σ σ) (hσm : Measurable σ) (hσ1 : ∀ ω, 1 ≤ σ ω)
    {c ρ : ℝ≥0∞} (hρ : ρ ≤ 1)
    (hV : ∀ P ∈ S₁, IsProbabilityMeasure P →
      ∫⁻ ω, c * ρ ^ σ ω ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤ 1) (n : ℕ) :
    IsEVar (fun ω ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ * (c ^ restartCount σ n ω * ρ ^ n))
      (iidNull S₁) := by
  set V : (ℕ → 𝓧) → ℝ≥0∞ := fun ω ↦ c * ρ ^ σ ω
  have hVm : Measurable V := (measurable_from_nat (f := fun t : ℕ ↦ c * ρ ^ t)).comp hσm
  have hVb : DependsOnBefore σ V := dependsOnBefore_iff.2 fun _ _ _ h hu ↦ by
    simp only [V, dependsOnBefore_iff.1 hσ h hu]
  have hVσ (t : ℕ) : IsEVar ({ω | σ ω ≤ t}.indicator V) (iidNull S₁) :=
    isEVar_iidNull_iff.2 ⟨hVm.indicator (hσm measurableSet_Iic), fun P hP hPp ↦
      (lintegral_mono fun ω ↦ Set.indicator_le_self _ _ ω).trans (hV P hP hPp)⟩
  set w : ℝ≥0∞ := ((n + 1 : ℕ) : ℝ≥0∞)⁻¹
  have hmix := isEVar_finsetSum_mul (Finset.range (n + 1)) (S := iidNull S₁)
    (fun k _ ↦ isEVar_indicator_restartPayoff hσ hVb hσm hVσ k n) (w := fun _ ↦ w)
    (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul,
      ENNReal.mul_inv_cancel (by simp) (by simp)])
  have hZm : Measurable fun ω ↦ w * (c ^ restartCount σ n ω * ρ ^ n) :=
    ((measurable_from_nat (f := fun t : ℕ ↦ c ^ t)).comp
      (measurable_restartCount hσm n)).mul_const _ |>.const_mul _
  refine isEVar_iidNull_iff.2 ⟨hZm, fun P hP hPp ↦ ?_⟩
  refine (lintegral_mono fun ω ↦ ?_).trans (hmix.lintegral_le_one (infinitePi_mem_iidNull hP))
  -- the term of the rounds completed by time `n`
  set N := restartCount σ n ω
  have hN : restartTime σ N ω ≤ n := restartTime_restartCount_le hσ1 n ω
  refine le_trans ?_ (Finset.single_le_sum (f := fun k ↦ w * {ω | restartTime σ k ω ≤ n}.indicator
    (restartPayoff σ V k) ω) (fun _ _ ↦ zero_le) (Finset.mem_range.2
      (Nat.lt_succ_of_le (restartCount_le (σ := σ) n ω))))
  refine mul_le_mul_right ?_ _
  rw [Set.indicator_of_mem (show ω ∈ {ω | restartTime σ N ω ≤ n} from hN),
    restartPayoff_mul_pow]
  exact mul_le_mul_right (pow_le_pow_of_le_one zero_le hρ hN) _

end ProbabilityTheory

/-! ### Restarted alarms -/

namespace MeasureTheory

variable {Ω : Type*} {mΩ : MeasurableSpace Ω} {μ : Measure Ω} {T : Ω → ℕ∞}

/-- **The Laplace transform of an alarm time capped at `M`**: if `μ (T ≤ t) ≤ t / γ` for every
`t`, then `∫ r ^ min T M ∂μ ≤ r / ((1 - r) γ) + r ^ M μ(Ω)` for `r < 1`. -/
lemma lintegral_pow_toNat_min_le (hT : Measurable T) {r : ℝ≥0∞} (hr : r < 1) {γ : ℝ≥0∞}
    (hfix : ∀ t : ℕ, μ {ω | T ω ≤ t} ≤ t / γ) (M : ℕ) :
    ∫⁻ ω, r ^ (min (T ω) M).toNat ∂μ ≤ r / ((1 - r) * γ) + r ^ M * μ Set.univ := by
  have hs : MeasurableSet {ω | T ω ≠ ⊤} := (measurableSet_singleton ⊤).compl.preimage hT
  have hpt (ω : Ω) : r ^ (min (T ω) M).toNat ≤
      {ω | T ω ≠ ⊤}.indicator (fun ω ↦ r ^ (T ω).toNat) ω + r ^ M := by
    by_cases htop : T ω = ⊤
    · simp [htop]
    obtain ⟨t, ht⟩ := ENat.ne_top_iff_exists.1 htop
    rw [Set.indicator_of_mem htop, ← ht]
    rcases le_total t M with htM | htM
    · rw [min_eq_left (by exact_mod_cast htM), ENat.toNat_natCast]
      exact le_self_add
    · rw [min_eq_right (by exact_mod_cast htM), ENat.toNat_natCast]
      exact le_add_self
  calc ∫⁻ ω, r ^ (min (T ω) M).toNat ∂μ
  _ ≤ ∫⁻ ω, ({ω | T ω ≠ ⊤}.indicator (fun ω ↦ r ^ (T ω).toNat) ω + r ^ M) ∂μ :=
    lintegral_mono hpt
  _ = ∫⁻ ω in {ω | T ω ≠ ⊤}, r ^ (T ω).toNat ∂μ + r ^ M * μ Set.univ := by
    rw [lintegral_add_right _ measurable_const, lintegral_indicator hs, lintegral_const]
  _ ≤ r / ((1 - r) * γ) + r ^ M * μ Set.univ := by
    gcongr
    exact setLIntegral_pow_toNat_le_div hT hr hfix

end MeasureTheory

namespace ProbabilityTheory

variable {𝓧 : Type*} {m𝓧 : MeasurableSpace 𝓧} {S₁ : Set (Measure 𝓧)}

/-- An alarm time capped at `M ≥ 1` is a round: a stopping time with values in `[1, M]`. -/
lemma dependsOnBefore_toNat_min {T : (ℕ → 𝓧) → ℕ∞}
    (hT : IsStoppingTime Filtration.piLT T) (M : ℕ) :
    Measurable (fun ω ↦ ENat.toNat (min (T ω) M)) ∧
      DependsOnBefore (fun ω ↦ ENat.toNat (min (T ω) M)) (fun ω ↦ ENat.toNat (min (T ω) M)) := by
  refine isStoppingTime_piLT_iff_dependsOnBefore.1 ?_
  convert hT.min_const M using 2 with ω
  exact ENat.natCast_toNat (ne_top_of_le_ne_top (ENat.natCast_ne_top M) (min_le_right _ _))

/-- **The restarted alarm** [Ram26, proof of Theorem 4.8, (ii) ⇒ (i)]. Let `T ≥ 1` be a stopping
time with `P^ℕ (T ≤ t) ≤ t / γ` for every `P ∈ S₁` and every `t`, let `ρ < 1`, `M ≥ 1` and
`c (ρ / ((1 - ρ) γ) + ρ ^ M) ≤ 1`. The alarm capped at `M`, restarted on the fresh observations
each time it rings, completes `N_n` rounds within the first `n` observations, and
`(n + 1)⁻¹ c ^ N_n ρ ^ n` is an e-variable for the i.i.d. null. -/
lemma isEVar_restartCount_min (hS₁ : ∀ P ∈ S₁, IsProbabilityMeasure P)
    {T : (ℕ → 𝓧) → ℕ∞} (hT : IsStoppingTime Filtration.piLT T) (hT1 : ∀ ω, 1 ≤ T ω)
    {γ : ℝ≥0∞} (hfix : ∀ P ∈ S₁, ∀ t : ℕ, Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ t} ≤ t / γ)
    {c ρ : ℝ≥0∞} (hρ : ρ < 1) {M : ℕ} (hM : 1 ≤ M) (hc : c * (ρ / ((1 - ρ) * γ) + ρ ^ M) ≤ 1)
    (n : ℕ) :
    IsEVar (fun ω ↦ ((n + 1 : ℕ) : ℝ≥0∞)⁻¹ *
      (c ^ restartCount (fun ω ↦ ENat.toNat (min (T ω) M)) n ω * ρ ^ n)) (iidNull S₁) := by
  obtain ⟨hσm, hσ⟩ := dependsOnBefore_toNat_min hT M
  have hσ1 (ω : ℕ → 𝓧) : 1 ≤ ENat.toNat (min (T ω) M) := by
    have hM' : (1 : ℕ∞) ≤ M := by simpa using (Nat.cast_le (α := ℕ∞)).2 hM
    have h := ENat.toNat_le_toNat (le_min (hT1 ω) hM')
      (ne_top_of_le_ne_top (ENat.natCast_ne_top M) (min_le_right (T ω) M))
    rwa [ENat.toNat_one] at h
  refine isEVar_restartCount hσ hσm hσ1 hρ.le (fun P hP _ ↦ ?_) n
  have := hS₁ P hP
  have hm : Measurable fun ω ↦ ρ ^ ENat.toNat (min (T ω) M) :=
    (measurable_from_nat (f := fun t : ℕ ↦ ρ ^ t)).comp hσm
  rw [lintegral_const_mul _ hm]
  refine le_trans (mul_le_mul_right ?_ _) hc
  have h := lintegral_pow_toNat_min_le hT.measurable_enat hρ (hfix P hP) M
  rwa [measure_univ, mul_one] at h

end ProbabilityTheory
