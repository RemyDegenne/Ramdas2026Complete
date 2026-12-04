/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.BoundedBet
public import Ramdas2026Complete.Ram2026.Theorem4_6
public import Ramdas2026Complete.ForLMLExplore.EValues.InformationBound.RestartedAlarm

/-!
# Countable recovery and optimal change detection

[Ram26, Theorem 4.8]: when every alternative has a positive rate, countable rate recovery holds
exactly when some fixed-horizon ARL-valid family has delay at most `(1 + o(1)) log γ / Γ(Q)`, and
exactly when, for every `η > 0`, one e-detector with calibrated average run lengths has delay
`~ log γ / Γ(Q)` at every alternative.

## Main definitions

* `Ramdas2026Complete.restartedAlarmWealth T k q n`: the wealth after `n` observations of the bet
  that restarts the alarm `T`, capped at `q k`, each time it rings, and pays `k / q` per completed
  run and `(q - 1) / q` per observation [Ram26, proof of Theorem 4.8, (ii) ⇒ (i)].

## Main statements

* `Ramdas2026Complete.exists_detector_of_le_iSup`: the calibrated detector of countably many bets
  whose rates dominate a profile `r` has delay at most `(1 + o(1)) log γ / r(Q)`
  [Ram26, proof of Corollary 4.9].
* `Ramdas2026Complete.exists_detector_of_hasRateRecovery`: the calibrated detector of a
  rate-recovering family has delay at most `(1 + o(1)) log γ / Γ(Q)` [Ram26, proof of Theorem 4.8,
  (i) ⇒ (iii)].
* `Ramdas2026Complete.exists_isBoundedBet_le_iSup_of_limsup_le`: a fixed-horizon ARL-valid family
  with delay at most `(1 + o(1)) log γ / r(Q)` gives countably many bets whose rates dominate `r`
  [Ram26, proof of Corollary 4.9].
* `Ramdas2026Complete.hasRateRecovery_of_limsup_le`: a fixed-horizon ARL-valid family with delay
  at most `(1 + o(1)) log γ / Γ(Q)` gives rate recovery [Ram26, proof of Theorem 4.8,
  (ii) ⇒ (i)].
* `Ramdas2026Complete.theorem_4_8`: [Ram26, Theorem 4.8].

## Implementation notes

For (ii) ⇒ (i), [Ram26] takes the events that `k` restarted runs of the alarm `T_m` end by time
`n` and applies the law of large numbers to the run lengths. Here the restarted alarm bets of
`ProbabilityTheory.isEVar_restartCount_min` pay `k / q` per completed run of `T_k` and
`(q - 1) / q` per observation: their expected logarithm is linear in the expected number of
completed runs, which Wald's identity bounds from below
(`ProbabilityTheory.natCast_add_one_le_lintegral_mul_one_add_lintegral_restartCount`), so that
`(1/n) 𝔼_Q log` tends to at least `log (k / q) / μ_k + log ((q - 1) / q)` with `μ_k = 𝔼_{Q^∞} T_k`.
With `q = ⌈μ_k⌉ + 1`, this is at least `(log k - log (μ_k + 2) - 1) / μ_k`, a form of the bound
(4.24) of [Ram26], and `μ_k ≤ (1/Γ(Q) + o(1)) log k` makes it tend to `Γ(Q)`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-! ### Rate recovery gives sharp detection -/

/-- `limsup_γ f γ / log γ ≤ B` when `f γ ≤ A + B log γ` for `γ ≥ 1`. -/
lemma limsup_div_log_le_of_le_add_mul_log {f : ℝ → ℝ≥0∞} {A B : ℝ}
    (h : ∀ γ : ℝ, 1 ≤ γ → f γ ≤ ENNReal.ofReal (A + B * Real.log γ)) :
    limsup (fun γ ↦ f γ / ENNReal.ofReal (Real.log γ)) atTop ≤ ENNReal.ofReal B := by
  have hlog : Tendsto Real.log atTop atTop := Real.tendsto_log_atTop
  have hlim : Tendsto (fun γ : ℝ ↦ (A + B * Real.log γ) / Real.log γ) atTop (𝓝 B) := by
    have h1 : Tendsto (fun γ : ℝ ↦ A / Real.log γ + B) atTop (𝓝 B) := by
      simpa using (tendsto_const_nhds.div_atTop hlog).add (tendsto_const_nhds (x := B))
    refine h1.congr' ?_
    filter_upwards [hlog.eventually_gt_atTop 0] with γ hγ
    field_simp
  calc limsup (fun γ ↦ f γ / ENNReal.ofReal (Real.log γ)) atTop
  _ ≤ limsup (fun γ : ℝ ↦ ENNReal.ofReal ((A + B * Real.log γ) / Real.log γ)) atTop := by
    refine limsup_le_limsup ?_ (by isBoundedDefault) (by isBoundedDefault)
    filter_upwards [hlog.eventually_gt_atTop 0, eventually_ge_atTop 1] with γ hγ hγ1
    rw [ENNReal.ofReal_div_of_pos hγ]
    exact ENNReal.div_le_div_right (h γ hγ1) _
  _ = ENNReal.ofReal B := (ENNReal.tendsto_ofReal hlim).limsup_eq

/-- **The calibrated detector of countably many bets** [Ram26, proof of Theorem 4.8,
(i) ⇒ (iii)], for a rate profile as in [Ram26, proof of Corollary 4.9]: if the bounded block bets
`g j` have `r(Q) ≤ sup_j (1 / m j) 𝔼_{Q^{m j}} log (g j)` for every `Q ∈ 𝒬`, then for every
`η > 0` the calibrated restarted e-detector of the bets with the weights `2⁻¹ ^ (j + 1)` has an
optionally ARL-valid threshold family with calibrated average run lengths and
`limsup_γ J_Q(T_γ) / log γ ≤ 1 / r(Q)` for every `Q ∈ 𝒬`: each bet `g j` of positive mean `a_j`
under `Q` gives the delay bound `(m j / a_j) log γ + O(1)` by Wald's identity
(`Ramdas2026Complete.lordenDelay_calibratedDetector_le`). -/
lemma exists_detector_of_le_iSup {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    {r : Measure 𝓧 → EReal} {m : ℕ → ℕ} {g : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ} (hm : ∀ j, 1 ≤ m j)
    (hg : ∀ j, IsBoundedBet Pcal (m j) (g j))
    (hr : ∀ Q ∈ Qcal, r Q ≤
      ⨆ j, (((∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) : EReal))
    {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
        (iidNull Pcal) ∧ (∀ ω, D 0 ω = 0) ∧
      (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1)) ∧
      IsCalibratedARL Pcal η (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ∧
      ∀ Q ∈ Qcal, limsup (fun γ : ℝ ↦ lordenDelay Pcal Q (hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1) / ENNReal.ofReal (Real.log γ)) atTop ≤
        (r Q).toENNReal⁻¹ := by
  set V : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ≥0∞ := fun j x ↦
    ENNReal.ofReal (Real.exp (Real.log (g j x)))
  set w : ℕ → ℝ≥0∞ := fun j ↦ 2⁻¹ ^ (j + 1)
  have hw : ∑' j, w j ≤ 1 := tsum_inv_two_pow_succ.le
  have hw0 (j : ℕ) : w j ≠ 0 := pow_ne_zero _ (ENNReal.inv_ne_zero.2 ENNReal.ofNat_ne_top)
  have hw1 (j : ℕ) : w j ≤ 1 := pow_le_one₀ zero_le (ENNReal.inv_le_one.2 one_le_two)
  have hge (j : ℕ) : IsEVar (V j) (sampleNull Pcal (m j)) := (hg j).isEVar_exp_log hP
  have hD := isEDetector_calibratedDetector (V := V) hP hge hw hη.le
  have hcal := isCalibratedARL_calibratedDetector (V := V) hP hge hw hη
  refine ⟨calibratedDetector m V w η, hD, calibratedDetector_zero m V w η,
    fun γ hγ ↦ isOptionallyARLValid_hittingAfter hD (ENNReal.ofReal_pos.2 (by linarith)).ne'
      ENNReal.ofReal_ne_top, hcal, fun Q hQm ↦ ?_⟩
  have := hQ Q hQm
  set a : ℕ → ℝ := fun j ↦ ∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin (m j) ↦ Q)
  have hm0 (j : ℕ) : (0 : ℝ) < m j := by exact_mod_cast hm j
  -- the delay bound of each bet of positive mean
  have hbet (j : ℕ) (ha : 0 < a j) : limsup (fun γ : ℝ ↦ lordenDelay Pcal Q (hittingAfter
      (calibratedDetector m V w η) (Ici (ENNReal.ofReal γ)) 1) / ENNReal.ofReal (Real.log γ))
        atTop ≤ ENNReal.ofReal (m j / a j) := by
    obtain ⟨C, -, hC⟩ := (hg j).exists_abs_log_le
    refine limsup_div_log_le_of_le_add_mul_log
      (A := m j * (C - Real.log (η / (1 + η) * (w j).toReal)) / a j) fun γ hγ ↦ ?_
    refine (lordenDelay_calibratedDetector_le Pcal hη hγ (Nat.one_le_iff_ne_zero.1 (hm j))
      (hw0 j) (hw1 j) (hg j).measurable_log (fun x ↦ rfl)
      (fun x ↦ (le_abs_self _).trans (hC x)) Q ha).trans_eq ?_
    have key (L c d b a : ℝ) (ha : a ≠ 0) :
        L * ((b - c + d) / a) = L * (d - c) / a + L / a * b := by
      field_simp
      ring
    exact congrArg ENNReal.ofReal (key _ _ _ _ _ ha.ne')
  -- the infimum over the bets of positive mean
  refine le_of_forall_gt_imp_ge_of_dense fun c hc ↦ ?_
  have hc' : c⁻¹ < (r Q).toENNReal := ENNReal.inv_lt_iff_inv_lt.1 hc
  have hr0 : 0 ≤ r Q := (EReal.toENNReal_pos_iff.1 (zero_le.trans_lt hc')).le
  have hc'' : ((c⁻¹ : ℝ≥0∞) : EReal) < r Q := by
    rw [← EReal.coe_toENNReal hr0]
    exact EReal.coe_ennreal_lt_coe_ennreal_iff.2 hc'
  obtain ⟨j, hj⟩ := lt_iSup_iff.1 (hc''.trans_le (hr Q hQm))
  have haj : 0 < a j / m j := by
    have := (EReal.coe_ennreal_nonneg c⁻¹).trans_lt hj
    exact_mod_cast this
  have ha : 0 < a j := (div_pos_iff_of_pos_right (hm0 j)).1 haj
  have hlt : ENNReal.ofReal (m j / a j) < c := by
    have h1 : c⁻¹ < ENNReal.ofReal (a j / m j) := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_ennreal_ofReal,
        max_eq_left haj.le]
      exact hj
    have h2 := ENNReal.inv_lt_inv.2 h1
    rwa [inv_inv, ← ENNReal.ofReal_inv_of_pos haj, inv_div] at h2
  exact (hbet j ha).trans hlt.le

/-- **The calibrated detector of a rate-recovering family** [Ram26, proof of Theorem 4.8,
(i) ⇒ (iii)]: under countable rate recovery by the bets `g j`, for every `η > 0`, the calibrated
restarted e-detector of the bets with the weights `2⁻¹ ^ (j + 1)` has an optionally ARL-valid
threshold family with calibrated average run lengths and `limsup_γ J_Q(T_γ) / log γ ≤ 1 / Γ(Q)`
for every `Q ∈ 𝒬`: `Ramdas2026Complete.exists_detector_of_le_iSup` with the profile `Γ`. -/
lemma exists_detector_of_hasRateRecovery {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (h : HasRateRecovery Pcal Qcal) {η : ℝ} (hη : 0 < η) :
    ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
        (iidNull Pcal) ∧ (∀ ω, D 0 ω = 0) ∧
      (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1)) ∧
      IsCalibratedARL Pcal η (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ∧
      ∀ Q ∈ Qcal, limsup (fun γ : ℝ ↦ lordenDelay Pcal Q (hittingAfter D (Ici
          (ENNReal.ofReal γ)) 1) / ENNReal.ofReal (Real.log γ)) atTop ≤
        (bipolarRate Q Pcal).toENNReal⁻¹ :=
  let ⟨_, _, hm, hg, hrec⟩ := h
  exists_detector_of_le_iSup hP hQ hm hg (fun Q hQm ↦ (hrec Q hQm).le) hη

/-! ### Sharp detection gives rate recovery -/

/-- **The restarted alarm wealth** [Ram26, proof of Theorem 4.8, (ii) ⇒ (i)]: the alarm `T`,
capped at `q k`, is restarted on the fresh observations each time it rings, and the bet pays
`k / q` per run completed within the first `n` observations and `(q - 1) / q` per observation,
with an extra factor `1 / (n + 1)`. -/
noncomputable def restartedAlarmWealth (T : (ℕ → 𝓧) → ℕ∞) (k q n : ℕ) (ω : ℕ → 𝓧) : ℝ :=
  ((k : ℝ) / q) ^ restartCount (fun ω ↦ ENat.toNat (min (T ω) ((q * k : ℕ) : ℕ∞))) n ω *
    (((q : ℝ) - 1) / q) ^ n / (n + 1)

/-- `(1 - 1/q) ^ (q k) ≤ 1 / k` for `q ≥ 1` and `k ≥ 1`. -/
lemma pow_mul_le_inv {k q : ℕ} (hk : 1 ≤ k) (hq : 1 ≤ q) :
    (((q : ℝ) - 1) / q) ^ (q * k) ≤ 1 / k := by
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have h0 : 0 ≤ ((q : ℝ) - 1) / q := div_nonneg (by linarith) hq0.le
  have h1 : ((q : ℝ) - 1) / q ≤ Real.exp (-(1 / q)) := by
    have := Real.one_sub_le_exp_neg (1 / q)
    calc ((q : ℝ) - 1) / q = 1 - 1 / q := by field_simp
    _ ≤ _ := this
  calc (((q : ℝ) - 1) / q) ^ (q * k) ≤ Real.exp (-(1 / q)) ^ (q * k) := pow_le_pow_left₀ h0 h1 _
  _ = Real.exp (-k) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    push_cast
    field_simp
  _ ≤ 1 / k := by
    rw [Real.exp_neg, one_div]
    refine inv_anti₀ hk0 ?_
    linarith [Real.add_one_le_exp (k : ℝ)]

variable {Pcal : Set (Measure 𝓧)} {T : (ℕ → 𝓧) → ℕ∞} {k q n : ℕ}

/-- The cap `min T (q k)` of an alarm time is a round of the restart construction. -/
lemma measurable_dependsOnBefore_cap (hT : IsAlarmTime T) (M : ℕ) :
    Measurable (fun ω ↦ ENat.toNat (min (T ω) (M : ℕ∞))) ∧
      DependsOnBefore (fun ω ↦ ENat.toNat (min (T ω) (M : ℕ∞)))
        (fun ω ↦ ENat.toNat (min (T ω) (M : ℕ∞))) :=
  dependsOnBefore_toNat_min hT.1 M

/-- The restarted alarm wealth is measurable. -/
lemma measurable_restartedAlarmWealth (hT : IsAlarmTime T) (k q n : ℕ) :
    Measurable (restartedAlarmWealth T k q n) :=
  ((measurable_from_nat (f := fun t : ℕ ↦ ((k : ℝ) / q) ^ t)).comp
    (measurable_restartCount (measurable_dependsOnBefore_cap hT (q * k)).1 n)).mul_const _
    |>.div_const _

/-- The restarted alarm wealth after `n` observations is a function of these observations. -/
lemma dependsOn_restartedAlarmWealth (hT : IsAlarmTime T) (k q n : ℕ) :
    DependsOn (restartedAlarmWealth T k q n) (Set.Iio n) := fun ω ω' h ↦ by
  simp only [restartedAlarmWealth,
    dependsOn_restartCount (measurable_dependsOnBefore_cap hT (q * k)).2 n h]

/-- **The restarted alarm wealth is an e-variable** [Ram26, proof of Theorem 4.8, (ii) ⇒ (i)]: for
an alarm time `T` with `P^∞(T ≤ t) ≤ t / k` for every `P ∈ 𝒫` and `t ≥ 1`, and `q ≥ 2`. -/
lemma lintegral_ofReal_restartedAlarmWealth_le (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hT : IsAlarmTime T)
    (hfix : ∀ t : ℕ, 1 ≤ t → ∀ P ∈ Pcal,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ t} ≤ t / ENNReal.ofReal (k : ℝ))
    (hk : 1 ≤ k) (hq : 2 ≤ q) (n : ℕ) {P : Measure 𝓧} (hPm : P ∈ Pcal) :
    ∫⁻ ω, ENNReal.ofReal (restartedAlarmWealth T k q n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ P) ≤
      1 := by
  have hq0 : (0 : ℝ) < q := by positivity
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  set ρ : ℝ := ((q : ℝ) - 1) / q
  have hρ0 : 0 < ρ := div_pos (by linarith) hq0
  have hρ1 : ρ < 1 := (div_lt_one hq0).2 (by linarith)
  have hfix' : ∀ P ∈ Pcal, ∀ t : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ t} ≤ t / (k : ℝ≥0∞) := by
    intro P hP t
    have h := measure_le_div_of_isAlarmTime hT hfix P hP t
    rwa [ENNReal.ofReal_natCast] at h
  -- the condition on the payoff `k / q` per run
  have hc : ENNReal.ofReal (k / q) * (ENNReal.ofReal ρ / ((1 - ENNReal.ofReal ρ) * k) +
      ENNReal.ofReal ρ ^ (q * k)) ≤ 1 := by
    have h1 : 1 - ENNReal.ofReal ρ = ENNReal.ofReal (1 - ρ) := by
      rw [← ENNReal.ofReal_one, ENNReal.ofReal_sub _ hρ0.le]
    have h2 : 1 - ρ = 1 / q := by simp only [ρ]; field_simp; ring
    rw [h1, h2, ← ENNReal.ofReal_natCast k, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_div_of_pos (by positivity), ← ENNReal.ofReal_pow hρ0.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_one]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 : ρ / (1 / q * k) = (q - 1) / k := by simp only [ρ]; field_simp
    rw [h3]
    have h4 := pow_mul_le_inv hk (by omega : 1 ≤ q)
    calc (k : ℝ) / q * ((q - 1) / k + ρ ^ (q * k)) ≤ k / q * ((q - 1) / k + 1 / k) := by gcongr
    _ = 1 := by field_simp; ring
  have h := isEVar_restartCount_min hP hT.1 hT.2 hfix'
    (ENNReal.ofReal_lt_one.2 hρ1) (Nat.one_le_iff_ne_zero.2 (by positivity)) hc n
  refine le_of_eq_of_le (lintegral_congr fun ω ↦ ?_) (h.lintegral_le_one
    (infinitePi_mem_iidNull hPm))
  simp only [restartedAlarmWealth]
  have hn : ENNReal.ofReal ((n : ℝ) + 1) = ((n + 1 : ℕ) : ℝ≥0∞) := by
    exact_mod_cast ENNReal.ofReal_natCast (n + 1)
  rw [ENNReal.ofReal_div_of_pos (by positivity), hn, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow hρ0.le, ENNReal.div_eq_inv_mul]

omit [MeasurableSpace 𝓧] in
/-- The restarted alarm wealth is bounded and bounded away from `0`. -/
lemma restartedAlarmWealth_mem_Icc (hk : 1 ≤ k) (hq : 2 ≤ q) (ω : ℕ → 𝓧) :
    restartedAlarmWealth T k q n ω ∈ Icc
      (min 1 ((k : ℝ) / q) ^ n * (((q : ℝ) - 1) / q) ^ n / (n + 1))
      (max 1 ((k : ℝ) / q) ^ n * (((q : ℝ) - 1) / q) ^ n / (n + 1)) := by
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hkq : 0 < (k : ℝ) / q := div_pos (by exact_mod_cast hk) (by linarith)
  have hρ : 0 ≤ ((q : ℝ) - 1) / q := div_nonneg (by linarith) (by linarith)
  have hN := restartCount_le (σ := fun ω ↦ ENat.toNat (min (T ω) ((q * k : ℕ) : ℕ∞))) n ω
  simp only [restartedAlarmWealth]
  refine ⟨?_, ?_⟩
  · gcongr
    calc min 1 ((k : ℝ) / q) ^ n
        ≤ min 1 ((k : ℝ) / q) ^ restartCount (fun ω ↦ ENat.toNat (min (T ω)
          ((q * k : ℕ) : ℕ∞))) n ω :=
          pow_le_pow_of_le_one (le_min zero_le_one hkq.le) (min_le_left _ _) hN
      _ ≤ _ := pow_le_pow_left₀ (le_min zero_le_one hkq.le) (min_le_right _ _) _
  · gcongr
    calc ((k : ℝ) / q) ^ restartCount (fun ω ↦ ENat.toNat (min (T ω)
          ((q * k : ℕ) : ℕ∞))) n ω
        ≤ max 1 ((k : ℝ) / q) ^ restartCount (fun ω ↦ ENat.toNat (min (T ω)
          ((q * k : ℕ) : ℕ∞))) n ω := pow_le_pow_left₀ hkq.le (le_max_right _ _) _
      _ ≤ _ := pow_le_pow_right₀ (le_max_left _ _) hN

/-- The expected logarithm of the restarted alarm wealth under the i.i.d. law of `Q`:
`𝔼 N_n log (k / q) + n log ((q - 1) / q) - log (n + 1)`. -/
lemma integral_log_restartedAlarmWealth (hT : IsAlarmTime T) (hk : 1 ≤ k) (hq : 2 ≤ q)
    (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    ∫ ω, Real.log (restartedAlarmWealth T k q n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
      (∫⁻ ω, (restartCount (fun ω ↦ ENat.toNat (min (T ω) ((q * k : ℕ) : ℕ∞))) n ω : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal * Real.log (k / q) +
        n * Real.log ((q - 1) / q) - Real.log (n + 1) := by
  set N := restartCount (fun ω ↦ ENat.toNat (min (T ω) ((q * k : ℕ) : ℕ∞))) n
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hkq : 0 < (k : ℝ) / q := div_pos (by exact_mod_cast hk) (by linarith)
  have hρ : 0 < ((q : ℝ) - 1) / q := div_pos (by linarith) (by linarith)
  have hNm : Measurable N := measurable_restartCount (measurable_dependsOnBefore_cap hT (q * k)).1 n
  have hNr : Measurable fun ω ↦ (N ω : ℝ) := measurable_from_nat.comp hNm
  have hNi : Integrable (fun ω ↦ (N ω : ℝ)) (Measure.infinitePi (fun _ : ℕ ↦ Q)) :=
    Integrable.of_bound hNr.aestronglyMeasurable n (ae_of_all _ fun ω ↦ by
      rw [Real.norm_natCast]
      exact_mod_cast restartCount_le n ω)
  have hlog (ω : ℕ → 𝓧) : Real.log (restartedAlarmWealth T k q n ω) =
      (N ω : ℝ) * Real.log (k / q) + (n * Real.log ((q - 1) / q) - Real.log (n + 1)) := by
    simp only [restartedAlarmWealth]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity)
      (by positivity), Real.log_pow, Real.log_pow]
    ring
  simp_rw [hlog]
  rw [integral_add (hNi.mul_const _) (integrable_const _), integral_mul_const, integral_const,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦ Nat.cast_nonneg _)
      hNr.aestronglyMeasurable]
  simp only [ENNReal.ofReal_natCast, probReal_univ, smul_eq_mul, one_mul]
  ring

/-- The expectation of a function of the first `n` observations, under an i.i.d. law, is that
of its restriction to sequences that extend `n` observations by a fixed point `a`, under the
`n`-sample law. -/
lemma integral_comp_appendSeq {F : (ℕ → 𝓧) → ℝ} (hF : Measurable F)
    (hFn : DependsOn F (Set.Iio n)) (a : 𝓧) (R : Measure 𝓧) [IsProbabilityMeasure R] :
    ∫ x, F (appendSeq x fun _ ↦ a) ∂Measure.pi (fun _ : Fin n ↦ R) =
      ∫ ω, F ω ∂Measure.infinitePi (fun _ : ℕ ↦ R) := by
  have hFm : Measurable fun x : Fin n → 𝓧 ↦ F (appendSeq x fun _ ↦ a) :=
    hF.comp (measurable_appendSeq_left _)
  rw [← (measurePreserving_initSeg R n).map_eq, integral_map (measurable_initSeg n).aemeasurable
    hFm.aestronglyMeasurable]
  refine integral_congr_ae (ae_of_all _ fun ω ↦ hFn fun i hi ↦ ?_)
  simp [appendSeq, Set.mem_Iio.1 hi, initSeg_apply]

/-- **The restarted alarm bet** [Ram26, proof of Theorem 4.8, (ii) ⇒ (i)]: the restarted alarm
wealth after `n` observations, extended by a fixed point `a`, is a bounded block bet. -/
lemma isBoundedBet_restartedAlarmWealth (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hT : IsAlarmTime T)
    (hfix : ∀ t : ℕ, 1 ≤ t → ∀ P ∈ Pcal,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ t} ≤ t / ENNReal.ofReal (k : ℝ))
    (hk : 1 ≤ k) (hq : 2 ≤ q) (n : ℕ) (a : 𝓧) :
    IsBoundedBet Pcal n (fun x ↦ restartedAlarmWealth T k q n (appendSeq x fun _ ↦ a)) := by
  have hW := measurable_restartedAlarmWealth hT k q n
  have hq1 : (1 : ℝ) < q := by exact_mod_cast hq
  have hkq : 0 < (k : ℝ) / q := div_pos (by exact_mod_cast hk) (by linarith)
  have hρ : 0 < ((q : ℝ) - 1) / q := div_pos (by linarith) (by linarith)
  have hlow : 0 < min 1 ((k : ℝ) / q) ^ n * (((q : ℝ) - 1) / q) ^ n / (n + 1) :=
    div_pos (mul_pos (pow_pos (lt_min one_pos hkq) n) (pow_pos hρ n)) (by positivity)
  refine ⟨hW.comp (measurable_appendSeq_left _), ⟨_, _, hlow, fun x ↦
    restartedAlarmWealth_mem_Icc hk hq _⟩, fun P hPm ↦ ?_⟩
  have := hP P hPm
  rw [integral_comp_appendSeq hW (dependsOn_restartedAlarmWealth hT k q n) a P,
    integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun ω ↦
      hlow.le.trans (restartedAlarmWealth_mem_Icc hk hq ω).1) hW.aestronglyMeasurable]
  exact ENNReal.toReal_le_of_le_ofReal zero_le_one
    ((lintegral_ofReal_restartedAlarmWealth_le hP hT hfix hk hq n hPm).trans_eq
      ENNReal.ofReal_one.symm)

/-- **The renewal bound for the restarted alarm**: under the i.i.d. law of `Q`, with
`μ = 𝔼_{Q^∞} T` finite, the expected number of runs completed within the first `n` observations is
at least `(n + 1) / μ - 1`, by Wald's identity
(`ProbabilityTheory.natCast_add_one_le_lintegral_mul_one_add_lintegral_restartCount`), the capped
runs being no longer than `T`. -/
lemma add_one_div_sub_one_le_lintegral_restartCount (hT : IsAlarmTime T) (k q n : ℕ)
    (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ⊤) (hqk : 1 ≤ q * k) :
    ((n : ℝ) + 1) / (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal - 1 ≤
      (∫⁻ ω, (restartCount (fun ω ↦ ENat.toNat (min (T ω) ((q * k : ℕ) : ℕ∞))) n ω : ℝ≥0∞)
        ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal := by
  set σ : (ℕ → 𝓧) → ℕ := fun ω ↦ ENat.toNat (min (T ω) ((q * k : ℕ) : ℕ∞))
  set μ := ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  set EN := ∫⁻ ω, (restartCount σ n ω : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  obtain ⟨hσm, hσ⟩ := measurable_dependsOnBefore_cap hT (q * k)
  have hne (ω : ℕ → 𝓧) : min (T ω) ((q * k : ℕ) : ℕ∞) ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) (min_le_right _ _)
  have hσT (ω : ℕ → 𝓧) : (σ ω : ℝ≥0∞) ≤ ENat.toENNReal (T ω) := by
    simp only [σ]
    rw [← ENat.toENNReal_coe, ENat.natCast_toNat (hne ω)]
    exact ENat.toENNReal_le.2 (min_le_left _ _)
  have hσ1 (ω : ℕ → 𝓧) : 1 ≤ σ ω := by
    have hM' : (1 : ℕ∞) ≤ ((q * k : ℕ) : ℕ∞) := by
      simpa using (Nat.cast_le (α := ℕ∞)).2 hqk
    have h1 : (1 : ℕ∞) ≤ T ω := hT.2 ω
    have h := ENat.toNat_le_toNat (le_min h1 hM') (hne ω)
    rwa [ENat.toNat_one] at h
  have hW := natCast_add_one_le_lintegral_mul_one_add_lintegral_restartCount hσ hσm hσ1 Q n
  have hENle : EN ≤ n := by
    calc EN ≤ ∫⁻ _, (n : ℝ≥0∞) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) :=
          lintegral_mono fun ω ↦ by exact_mod_cast restartCount_le n ω
    _ = n := by simp
  have hENtop : EN ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.natCast_ne_top n) hENle
  have h1 : ((n + 1 : ℕ) : ℝ≥0∞) ≤ μ * (1 + EN) :=
    hW.trans (mul_le_mul' (lintegral_mono hσT) le_rfl)
  have h2 : (n : ℝ) + 1 ≤ μ.toReal * (1 + EN.toReal) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hμ (ENNReal.add_ne_top.2
      ⟨ENNReal.one_ne_top, hENtop⟩)) h1
    rwa [ENNReal.toReal_mul, ENNReal.toReal_add ENNReal.one_ne_top hENtop, ENNReal.toReal_one,
      ENNReal.toReal_natCast, Nat.cast_add, Nat.cast_one] at this
  have hμ0 : 0 < μ.toReal := by
    by_contra h0
    have : μ.toReal = 0 := le_antisymm (not_lt.1 h0) ENNReal.toReal_nonneg
    rw [this, zero_mul] at h2
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  rw [div_sub_one hμ0.ne', div_le_iff₀ hμ0]
  linarith

/-- **The information recovered by restarting an alarm** [Ram26, proof of Theorem 4.8,
(ii) ⇒ (i)]: for an alarm `T` with `P^∞(T ≤ t) ≤ t / k`, `2 ≤ q ≤ k`, and `Q` with
`μ = 𝔼_{Q^∞} T` finite, the restarted alarm bet on `n` observations has
`𝔼_{Q^n} log ≥ ((n + 1) / μ - 1) log (k / q) + n log ((q - 1) / q) - log (n + 1)`. -/
lemma le_integral_log_restartedAlarmWealth (hT : IsAlarmTime T) (hk : 1 ≤ k) (hq : 2 ≤ q)
    (hqk : q ≤ k) (a : 𝓧) (Q : Measure 𝓧) [IsProbabilityMeasure Q]
    (hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ⊤) (n : ℕ) :
    (((n : ℝ) + 1) / (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal -
        1) * Real.log (k / q) + n * Real.log ((q - 1) / q) - Real.log (n + 1) ≤
      ∫ x, Real.log (restartedAlarmWealth T k q n (appendSeq x fun _ ↦ a))
        ∂Measure.pi (fun _ : Fin n ↦ Q) := by
  have hW := measurable_restartedAlarmWealth hT k q n
  have hWn := dependsOn_restartedAlarmWealth hT k q n
  rw [integral_comp_appendSeq (F := fun ω ↦ Real.log (restartedAlarmWealth T k q n ω))
    (Real.measurable_log.comp hW) (fun ω ω' h ↦ by simp only [hWn h]) a Q,
    integral_log_restartedAlarmWealth hT hk hq Q]
  have hL : 0 ≤ Real.log ((k : ℝ) / q) := Real.log_nonneg (by
    rw [le_div_iff₀ (by positivity)]
    exact_mod_cast (by omega : 1 * q ≤ k))
  have h := add_one_div_sub_one_le_lintegral_restartCount hT k q n Q hμ
    (Nat.one_le_iff_ne_zero.2 (by positivity))
  nlinarith

/-- `(((n + 1) / μ - 1) L + n r - log (n + 1)) / n → L / μ + r`. -/
lemma tendsto_renewal_bound (μ L r : ℝ) :
    Tendsto (fun n : ℕ ↦ ((((n : ℝ) + 1) / μ - 1) * L + n * r - Real.log (n + 1)) / n) atTop
      (𝓝 (L / μ + r)) := by
  have hlog : Tendsto (fun n : ℕ ↦ Real.log ((n : ℝ) + 1) / n) atTop (𝓝 0) := by
    have h := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-1) 1 one_ne_zero).comp
      (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ))))
    refine h.congr fun n ↦ ?_
    simp
  have h1 : Tendsto (fun n : ℕ ↦ (L / μ - L) / (n : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  have h2 := ((tendsto_const_nhds (x := L / μ + r)).add h1).sub hlog
  rw [add_zero, sub_zero] at h2
  refine h2.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp
  ring

/-- The choice of `q` with `μ + 1 ≤ q ≤ μ + 2` in the bound of
`Ramdas2026Complete.le_integral_log_restartedAlarmWealth`:
`log (k / q) / μ + log ((q - 1) / q) ≥ (log k - log (μ + 2) - 1) / μ` for `μ > 0`, since
`log ((q - 1) / q) ≥ -1 / (q - 1)`: a form of the bound (4.24) of [Ram26]. -/
lemma log_sub_log_sub_one_div_le {μ : ℝ} (hμ : 0 < μ) (hk : 1 ≤ k) (hq1 : μ ≤ (q : ℝ) - 1)
    (hq2 : (q : ℝ) ≤ μ + 2) :
    (Real.log k - Real.log (μ + 2) - 1) / μ ≤
      Real.log (k / q) / μ + Real.log (((q : ℝ) - 1) / q) := by
  have hc0 : (0 : ℝ) < q - 1 := hμ.trans_le hq1
  have hq0 : (0 : ℝ) < q := by linarith
  have hk0 : (0 : ℝ) < k := by exact_mod_cast hk
  rw [Real.log_div hk0.ne' hq0.ne']
  have h1 : Real.log q ≤ Real.log (μ + 2) := Real.log_le_log hq0 hq2
  -- `log ((q - 1) / q) ≥ -1 / (q - 1) ≥ -1 / μ`
  have h2 : -(1 / μ) ≤ Real.log (((q : ℝ) - 1) / q) := by
    have h := Real.one_sub_inv_le_log_of_pos (div_pos hc0 hq0)
    have e : 1 - (((q : ℝ) - 1) / q)⁻¹ = -(1 / (q - 1)) := by field_simp; ring
    rw [e] at h
    have : 1 / ((q : ℝ) - 1) ≤ 1 / μ := one_div_le_one_div_of_le hμ hq1
    linarith
  have h3 : (Real.log k - Real.log (μ + 2) - 1) / μ =
      (Real.log k - Real.log (μ + 2)) / μ - 1 / μ := by ring
  rw [h3]
  have h4 : (Real.log k - Real.log (μ + 2)) / μ ≤ (Real.log k - Real.log q) / μ :=
    div_le_div_of_nonneg_right (by linarith) hμ.le
  linarith

/-- `(log (u + 2) + 1) / u → 0` as `u → ∞`. -/
lemma tendsto_log_add_two_add_one_div :
    Tendsto (fun u : ℝ ↦ (Real.log (u + 2) + 1) / u) atTop (𝓝 0) := by
  have h1 := (Real.tendsto_pow_log_div_mul_add_atTop 1 (-2) 1 one_ne_zero).comp
    (tendsto_atTop_add_const_right atTop 2 tendsto_id)
  have h2 : Tendsto (fun u : ℝ ↦ 1 / u) atTop (𝓝 0) := tendsto_const_nhds.div_atTop tendsto_id
  have h3 := h1.add h2
  rw [add_zero] at h3
  refine h3.congr fun u ↦ ?_
  simp only [Function.comp_apply, id, pow_one, one_mul]
  ring

/-- **Rate recovery against the empty null**: the constant bets `e^j` recover `Γ(Q) = ∞`. -/
lemma hasRateRecovery_empty {Qcal : Set (Measure 𝓧)} (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) :
    HasRateRecovery ∅ Qcal := by
  refine ⟨fun _ ↦ 1, fun j _ ↦ Real.exp j, fun _ ↦ le_rfl, fun j ↦ ⟨measurable_const,
    ⟨Real.exp j, Real.exp j, Real.exp_pos _, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩,
    fun P hP ↦ absurd hP (Set.notMem_empty P)⟩, fun Q hQm ↦ ?_⟩
  have := hQ Q hQm
  rw [bipolarRate_empty]
  refine (top_unique (le_of_forall_lt fun c hc ↦ ?_)).symm
  induction c using EReal.rec with
  | bot => exact lt_of_lt_of_le (EReal.bot_lt_coe 0) (le_iSup_of_le 0 (by simp))
  | top => exact absurd hc (lt_irrefl _)
  | coe r =>
    obtain ⟨j, hj⟩ := exists_nat_gt r
    exact lt_of_lt_of_le (EReal.coe_lt_coe_iff.2 hj) (le_iSup_of_le j (by simp))

/-- **Sharp detection gives bets at the same rate** [Ram26, proof of Theorem 4.8, (ii) ⇒ (i)],
for a rate profile as in [Ram26, proof of Corollary 4.9]: if `r(Q) > 0` for every `Q ∈ 𝒬` and a
fixed-horizon ARL-valid family has `limsup J_Q(T_γ) / log γ ≤ 1 / r(Q)` for every `Q ∈ 𝒬`, then
countably many bounded block bets have `r(Q) ≤ sup_j (1 / m j) 𝔼_{Q^{m j}} log (g j)` on `𝒬`: the
restarted alarm bets at the integer scales `k`, with `q ≥ 2` and `n ≥ 1` observations. For
`b₁ < b₂ < r(Q)`, at a large scale `k`, `μ_k = 𝔼_{Q^∞} T_k ≤ J_Q(T_k) ≤ log k / b₂`, the bets with
`q = ⌈μ_k⌉ + 1` reach `(log k - log (μ_k + 2) - 1) / μ_k` as `n → ∞`, and this exceeds `b₁`. -/
lemma exists_isBoundedBet_le_iSup_of_limsup_le {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    {r : Measure 𝓧 → EReal} (hpos : ∀ Q ∈ Qcal, 0 < r Q) {T : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hT : ∀ γ : ℝ, 1 ≤ γ → IsFixedHorizonARLValid Pcal (ENNReal.ofReal γ) (T γ))
    (hrate : ∀ Q ∈ Qcal, limsup (fun γ : ℝ ↦ lordenDelay Pcal Q (T γ) /
      ENNReal.ofReal (Real.log γ)) atTop ≤ (r Q).toENNReal⁻¹) :
    ∃ (m : ℕ → ℕ) (g : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ), (∀ j, 1 ≤ m j) ∧
      (∀ j, IsBoundedBet Pcal (m j) (g j)) ∧ ∀ Q ∈ Qcal, r Q ≤
        ⨆ j, (((∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) / m j : ℝ) : EReal) := by
  rcases isEmpty_or_nonempty 𝓧 with h𝓧 | ⟨⟨a⟩⟩
  · -- no probability measure lives on an empty space: there is no alternative
    refine ⟨fun _ ↦ 1, fun _ _ ↦ 1, fun _ ↦ le_rfl, fun _ ↦ isBoundedBet_one hP 1,
      fun Q hQm ↦ ?_⟩
    have := hQ Q hQm
    have h1 := measure_univ (μ := Q)
    rw [Set.univ_eq_empty_iff.2 h𝓧, measure_empty] at h1
    exact absurd h1 zero_ne_one
  rcases Pcal.eq_empty_or_nonempty with rfl | ⟨P₀, hP₀⟩
  · obtain ⟨m, g, hm, hg, hrec⟩ := hasRateRecovery_empty hQ
    refine ⟨m, g, hm, hg, fun Q hQm ↦ ?_⟩
    have := hQ Q hQm
    rw [← hrec Q hQm, bipolarRate_empty]
    exact le_top
  -- the bets, indexed by `(k₀, q₀, n₀)`: the alarm at the scale `k₀ + 1`, `q = q₀ + 2`, and
  -- `n₀ + 1` observations
  have hTk (k₀ : ℕ) : IsFixedHorizonARLValid Pcal (ENNReal.ofReal ((k₀ + 1 : ℕ) : ℝ))
      (T ((k₀ + 1 : ℕ) : ℝ)) := hT _ (by exact_mod_cast Nat.le_add_left 1 k₀)
  set G : (p : ℕ × ℕ × ℕ) → (Fin (p.2.2 + 1) → 𝓧) → ℝ := fun p x ↦
    restartedAlarmWealth (T ((p.1 + 1 : ℕ) : ℝ)) (p.1 + 1) (p.2.1 + 2) (p.2.2 + 1)
      (appendSeq x fun _ ↦ a)
  have hG (p : ℕ × ℕ × ℕ) : IsBoundedBet Pcal (p.2.2 + 1) (G p) :=
    isBoundedBet_restartedAlarmWealth hP (hTk p.1).1 (hTk p.1).2.2 (Nat.le_add_left 1 _)
      (Nat.le_add_left 2 _) _ a
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℕ × ℕ)
  refine ⟨fun j ↦ (e j).2.2 + 1, fun j ↦ G (e j), fun j ↦ Nat.le_add_left 1 _, fun j ↦ hG (e j),
    fun Q hQm ↦ ?_⟩
  have := hQ Q hQm
  set F : ℕ × ℕ × ℕ → EReal := fun p ↦ (((∫ x, Real.log (G p x)
    ∂Measure.pi (fun _ : Fin (p.2.2 + 1) ↦ Q)) / (p.2.2 + 1 : ℕ) : ℝ) : EReal)
  change r Q ≤ ⨆ j, F (e j)
  rw [he.iSup_comp F]
  -- every `c < r(Q)` is below some `0 < b₁ < b₂ < r(Q)`
  refine le_of_forall_lt_imp_le_of_dense fun c hc ↦ ?_
  obtain ⟨b₁, hcb₁, hb₁Γ⟩ := EReal.lt_iff_exists_real_btwn.1 (max_lt hc (hpos Q hQm))
  obtain ⟨b₂, hb₁₂, hb₂Γ⟩ := EReal.lt_iff_exists_real_btwn.1 hb₁Γ
  have hb₁0 : 0 < b₁ := by exact_mod_cast (le_max_right c 0).trans_lt hcb₁
  have hb₁₂' : b₁ < b₂ := by exact_mod_cast hb₁₂
  have hb₂0 : 0 < b₂ := hb₁0.trans hb₁₂'
  refine ((le_max_left c 0).trans hcb₁.le).trans ?_
  -- `1 / r(Q) < 1 / b₂`
  have hr0 : 0 ≤ r Q := (hpos Q hQm).le
  have hinv : (r Q).toENNReal⁻¹ < ENNReal.ofReal (1 / b₂) := by
    have h1 : ENNReal.ofReal b₂ < (r Q).toENNReal := by
      rw [← EReal.coe_ennreal_lt_coe_ennreal_iff, EReal.coe_toENNReal hr0,
        EReal.coe_ennreal_ofReal, max_eq_left hb₂0.le]
      exact hb₂Γ
    rw [one_div, ENNReal.ofReal_inv_of_pos hb₂0]
    exact ENNReal.inv_lt_inv.2 h1
  -- a large scale `k`
  have hev : ∀ᶠ k : ℕ in atTop, lordenDelay Pcal Q (T k) / ENNReal.ofReal (Real.log k) <
      ENNReal.ofReal (1 / b₂) :=
    tendsto_natCast_atTop_atTop.eventually
      (eventually_lt_of_limsup_lt ((hrate Q hQm).trans_lt hinv))
  set U : ℕ → ℝ := fun k ↦ Real.log k / b₂
  have hU : Tendsto U atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const hb₂0
  have hev2 : ∀ᶠ k : ℕ in atTop, (Real.log (U k + 2) + 1) / U k < b₂ - b₁ :=
    (tendsto_log_add_two_add_one_div.comp hU).eventually (gt_mem_nhds (by linarith))
  have hev3 : ∀ᶠ k : ℕ in atTop, 2 + 1 / b₂ * Real.log k < k :=
    tendsto_natCast_atTop_atTop.eventually (eventually_add_mul_log_lt 2 (1 / b₂))
  obtain ⟨k, ⟨⟨⟨hk2, hkJ⟩, hkU⟩, hkq⟩, hkU0⟩ := ((((eventually_ge_atTop 2).and hev).and
    hev2).and hev3).and (hU.eventually_gt_atTop 0) |>.exists
  obtain ⟨k₀, rfl⟩ : ∃ k₀, k = k₀ + 1 := ⟨k - 1, by omega⟩
  set Tk := T ((k₀ + 1 : ℕ) : ℝ)
  have hlogk : 0 < Real.log ((k₀ + 1 : ℕ) : ℝ) := Real.log_pos (by exact_mod_cast (by omega :
    1 < k₀ + 1))
  -- `μ_k = 𝔼_{Q^∞} T_k ≤ J_Q(T_k) < log k / b₂`
  set μ := ∫⁻ ω, ENat.toENNReal (Tk ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)
  have hμlt : μ < ENNReal.ofReal (U (k₀ + 1)) := by
    have h := (ENNReal.div_lt_iff (Or.inl (ENNReal.ofReal_pos.2 hlogk).ne')
      (Or.inl ENNReal.ofReal_ne_top)).1 hkJ
    refine (lintegral_le_lordenDelay hP₀ Q Tk).trans_lt (h.trans_eq ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    congr 1
    simp only [U]
    ring
  have hμtop : μ ≠ ⊤ := ne_top_of_lt hμlt
  have hμ1 : 1 ≤ μ := by
    calc (1 : ℝ≥0∞) = ∫⁻ _, 1 ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by simp
    _ ≤ μ := lintegral_mono fun ω ↦ by
        have h1 : (1 : ℕ∞) ≤ Tk ω := (hTk k₀).1.2 ω
        simpa using ENat.toENNReal_le.2 h1
  set μr := μ.toReal
  have hμr1 : 1 ≤ μr := by
    simpa using ENNReal.toReal_mono hμtop hμ1
  have hμr0 : 0 < μr := one_pos.trans_le hμr1
  have hμU : μr ≤ U (k₀ + 1) := by
    have := (ENNReal.toReal_lt_toReal hμtop ENNReal.ofReal_ne_top).2 hμlt
    rw [ENNReal.toReal_ofReal hkU0.le] at this
    exact this.le
  -- `q = ⌈μ_k⌉ + 1`
  set c := ⌈μr⌉₊
  have hc1 : μr ≤ c := Nat.le_ceil μr
  have hc2 : (c : ℝ) < μr + 1 := Nat.ceil_lt_add_one hμr0.le
  have hc0 : 1 ≤ c := by
    have : (0 : ℝ) < c := hμr0.trans_le hc1
    exact_mod_cast this
  obtain ⟨q₀, hq₀⟩ : ∃ q₀, c + 1 = q₀ + 2 := ⟨c - 1, by omega⟩
  have hqk : q₀ + 2 ≤ k₀ + 1 := by
    have h1 : ((q₀ + 2 : ℕ) : ℝ) < ((k₀ + 1 : ℕ) : ℝ) := by
      have e : ((q₀ + 2 : ℕ) : ℝ) = (c : ℝ) + 1 := by rw [← hq₀]; push_cast; ring
      have : U (k₀ + 1) = 1 / b₂ * Real.log ((k₀ + 1 : ℕ) : ℝ) := by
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
  set L := Real.log (((k₀ + 1 : ℕ) : ℝ) / ((q₀ + 2 : ℕ) : ℝ))
  set r := Real.log ((((q₀ + 2 : ℕ) : ℝ) - 1) / ((q₀ + 2 : ℕ) : ℝ))
  have hsup : ((L / μr + r : ℝ) : EReal) ≤ ⨆ p, F p := by
    refine le_of_tendsto (EReal.tendsto_coe.2 ((tendsto_renewal_bound μr L r).comp
      (tendsto_add_atTop_nat 1))) (Eventually.of_forall fun n₀ ↦ ?_)
    refine le_trans ?_ (le_iSup F (k₀, q₀, n₀))
    have h := le_integral_log_restartedAlarmWealth (hTk k₀).1 (Nat.le_add_left 1 k₀)
      (Nat.le_add_left 2 q₀) hqk a Q hμtop (n₀ + 1)
    simp only [Function.comp_apply, F, G]
    refine EReal.coe_le_coe_iff.2 (div_le_div_of_nonneg_right h (by positivity))
  refine le_trans ?_ hsup
  refine EReal.coe_le_coe_iff.2 ?_
  -- `b₁ ≤ (log k - log (μ_k + 2) - 1) / μ_k ≤ log (k / q) / μ_k + log ((q - 1) / q)`
  refine le_trans ?_ (log_sub_log_sub_one_div_le hμr0 (Nat.le_add_left 1 k₀) hq1 hq2)
  set u := U (k₀ + 1)
  set K := Real.log ((k₀ + 1 : ℕ) : ℝ) - Real.log (u + 2) - 1
  have hKu : K / u = b₂ - (Real.log (u + 2) + 1) / u := by
    have hu : u = Real.log ((k₀ + 1 : ℕ) : ℝ) / b₂ := rfl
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
  _ ≤ (Real.log ((k₀ + 1 : ℕ) : ℝ) - Real.log (μr + 2) - 1) / μr :=
    div_le_div_of_nonneg_right (by simp only [K]; linarith) hμr0.le

/-- **Sharp detection gives rate recovery** [Ram26, proof of Theorem 4.8, (ii) ⇒ (i)]: if
`Γ(Q) > 0` for every `Q ∈ 𝒬` and a fixed-horizon ARL-valid family has
`limsup J_Q(T_γ) / log γ ≤ 1 / Γ(Q)` for every `Q ∈ 𝒬`, then countable rate recovery holds:
`Ramdas2026Complete.exists_isBoundedBet_le_iSup_of_limsup_le` with the profile `Γ`, and no bounded
block bet exceeds `Γ` [Ram26, (3.6)]. -/
lemma hasRateRecovery_of_limsup_le {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (hpos : ∀ Q ∈ Qcal, 0 < bipolarRate Q Pcal) {T : ℝ → (ℕ → 𝓧) → WithTop ℕ}
    (hT : ∀ γ : ℝ, 1 ≤ γ → IsFixedHorizonARLValid Pcal (ENNReal.ofReal γ) (T γ))
    (hrate : ∀ Q ∈ Qcal, limsup (fun γ : ℝ ↦ lordenDelay Pcal Q (T γ) /
      ENNReal.ofReal (Real.log γ)) atTop ≤ (bipolarRate Q Pcal).toENNReal⁻¹) :
    HasRateRecovery Pcal Qcal := by
  obtain ⟨m, g, hm, hg, hle⟩ := exists_isBoundedBet_le_iSup_of_limsup_le hP hQ hpos hT hrate
  refine ⟨m, g, hm, hg, fun Q hQm ↦ le_antisymm (hle Q hQm) (iSup_le fun j ↦ ?_)⟩
  have := hQ Q hQm
  exact (hg j).integral_log_div_le_bipolarRate hP (Nat.one_le_iff_ne_zero.1 (hm j)) Q

/-- **Countable recovery and optimal change detection** [Ram26, Theorem 4.8]: if `Γ(Q) > 0` for
every `Q ∈ 𝒬`, the following are equivalent: countable rate recovery; a fixed-horizon ARL-valid
family with `limsup J_Q(T_γ) / log γ ≤ 1 / Γ(Q)` for every `Q ∈ 𝒬`; and, for every `η > 0`, one
e-detector whose threshold family is optionally ARL-valid with calibrated average run lengths and
has `J_Q(T_γ) / log γ → 1 / Γ(Q)` for every `Q ∈ 𝒬` [Ram26, (4.29)] (`1 / ∞ = 0`). -/
theorem theorem_4_8 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) (hpos : ∀ Q ∈ Qcal, 0 < bipolarRate Q Pcal) :
    List.TFAE [
      HasRateRecovery Pcal Qcal,
      ∃ T : ℝ → (ℕ → 𝓧) → WithTop ℕ, (∀ γ : ℝ, 1 ≤ γ → IsFixedHorizonARLValid Pcal
          (ENNReal.ofReal γ) (T γ)) ∧
        ∀ Q ∈ Qcal, limsup (fun γ : ℝ ↦ lordenDelay Pcal Q (T γ) / ENNReal.ofReal
            (Real.log γ)) atTop ≤
          (bipolarRate Q Pcal).toENNReal⁻¹,
      ∀ η : ℝ, 0 < η → ∃ D : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEDetector D (Filtration.piLT (X :=
          fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧ (∀ ω, D 0 ω = 0) ∧
        (∀ γ : ℝ, 1 ≤ γ → IsOptionallyARLValid Pcal (ENNReal.ofReal γ) (hittingAfter D (Ici
            (ENNReal.ofReal γ)) 1)) ∧
        IsCalibratedARL Pcal η (fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1) ∧
        ∀ Q ∈ Qcal, Tendsto (fun γ : ℝ ↦ lordenDelay Pcal Q (hittingAfter D (Ici
            (ENNReal.ofReal γ)) 1) / ENNReal.ofReal (Real.log γ)) atTop
          (nhds (bipolarRate Q Pcal).toENNReal⁻¹)] := by
  tfae_have 1 → 3 := fun h η hη ↦ by
    obtain ⟨D, hD, hD0, hvalid, hcal, hlim⟩ := exists_detector_of_hasRateRecovery hP hQ h hη
    refine ⟨D, hD, hD0, hvalid, hcal, fun Q hQm ↦ ?_⟩
    have := hQ Q hQm
    refine tendsto_of_le_liminf_of_limsup_le ?_ (hlim Q hQm)
    -- the information lower bound [Ram26, Proposition 4.7]
    rcases eq_or_ne (bipolarRate Q Pcal) ⊤ with htop | htop
    · simp [htop]
    · exact proposition_4_7_asymptotic hP (fun γ hγ ↦ (hvalid γ hγ).1)
        (fun γ hγ ↦ ((hvalid γ hγ).isFixedHorizonARLValid hP (hcal γ hγ).1).2.2) (hpos Q hQm)
        (lt_top_iff_ne_top.2 htop)
  tfae_have 3 → 2 := fun h ↦ by
    obtain ⟨D, -, -, hvalid, hcal, hlim⟩ := h 1 one_pos
    exact ⟨fun γ ↦ hittingAfter D (Ici (ENNReal.ofReal γ)) 1,
      fun γ hγ ↦ (hvalid γ hγ).isFixedHorizonARLValid hP (hcal γ hγ).1,
      fun Q hQm ↦ (hlim Q hQm).limsup_eq.le⟩
  tfae_have 2 → 1 := fun ⟨T, hT, hrate⟩ ↦ hasRateRecovery_of_limsup_le hP hQ hpos hT hrate
  tfae_finish

end Ramdas2026Complete
