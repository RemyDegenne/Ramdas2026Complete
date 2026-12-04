/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.BoundedBet
public import Ramdas2026Complete.Ram2026.Lemma3_22
public import LMLExplore.Analysis.SpecialFunctions.Log.TruncLog
public import LMLExplore.MeasureTheory.Integral.EReal
public import LMLExplore.Analysis.SpecialFunctions.Log.ENNRealLog
public import Mathlib.Analysis.SpecialFunctions.BinaryEntropy

/-!
# Simultaneous attainment of the intrinsic growth rate

[Ram26, Theorem 3.23]: one e-process attains the intrinsic growth rate `Γ(Q)` at every alternative,
almost surely and in expectation, exactly when countably many finite-block events, or bounded block
bets, recover these rates.

The binary bets of the events
(`Ramdas2026Complete.exists_isBoundedBet_lt_integral_log_of_lt_klPlus`) give (i) ⇒ (ii);
Lemma 3.22 (`Ramdas2026Complete.lemma_3_22`) gives (ii) ⇒ (iii); the truncated logarithms
of `(1 + E_n) / 2` give (iv) ⇒ (ii); the events `{E_n ≥ e^{n r}}`, `r ∈ ℚ`, give
(iii) ⇒ (i).

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-! ### From events to bets -/

/-- [Ram26, proof of Theorem 3.23, (i) ⇒ (ii)]: if countably many events of `m j ≥ 1` observations
recover the rates through `kl₊`, so do their binary bets. -/
lemma hasRateRecovery_of_eq_iSup_klPlus {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    {m : ℕ → ℕ} {A : (j : ℕ) → Set (Fin (m j) → 𝓧)} (hm : ∀ j, 1 ≤ m j)
    (hA : ∀ j, MeasurableSet (A j))
    (hrate : ∀ Q ∈ Qcal, bipolarRate Q Pcal =
      ⨆ j, ((klPlus (Measure.pi (fun _ : Fin (m j) ↦ Q) (A j)).toReal
        (nullSize Pcal (m j) (A j)).toReal : EReal) / (m j : EReal))) :
    HasRateRecovery Pcal Qcal := by
  have hm0 (j : ℕ) : m j ≠ 0 := Nat.one_le_iff_ne_zero.1 (hm j)
  have hex (j : ℕ) := exists_isBoundedBet_lt_integral_log_of_lt_klPlus hP (hA j)
  choose g hg using hex
  refine ⟨fun p ↦ m (Nat.unpair p).1, fun p ↦ g (Nat.unpair p).1 (Nat.unpair p).2,
    fun p ↦ hm _, fun p ↦ (hg _).1 _, fun Q hQm ↦ ?_⟩
  have := hQ Q hQm
  set T : ℕ × ℕ → EReal := fun p ↦ (((∫ x, Real.log (g p.1 p.2 x)
    ∂Measure.pi (fun _ : Fin (m p.1) ↦ Q)) / m p.1 : ℝ) : EReal)
  change bipolarRate Q Pcal = ⨆ p, T (Nat.unpair p)
  rw [Nat.surjective_unpair.iSup_comp T]
  refine le_antisymm ?_
    (iSup_le fun p ↦ ((hg p.1).1 p.2).integral_log_div_le_bipolarRate hP (hm0 _) Q)
  rw [hrate Q hQm]
  exact iSup_le fun j ↦ (div_le_iSup_div_of_forall_lt (hm0 j) ((hg j).2.2 Q)).trans
    (iSup_le fun k ↦ le_iSup_of_le (j, k) le_rfl)

/-! ### From expected growth to bets -/

/-- **Bounded block bets dominating the expected growth of an e-process** [Ram26, proof of
Theorem 3.23, (iv) ⇒ (ii), and proof of Proposition 3.27 (i)]: for an e-process `E` for the i.i.d.
null, the truncated logarithms of the mixtures `(1 + E_n) / 2` are countably many bounded block bets
whose normalized expected log payoffs have supremum at least the lower expected growth rate
`g_E(Q)` of `E`, under every probability measure `Q`. -/
lemma exists_isBoundedBet_growthRate_le_iSup {Pcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (hE : IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      (iidNull Pcal)) :
    ∃ (m : ℕ → ℕ) (g : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ), (∀ j, 1 ≤ m j) ∧
      (∀ j, IsBoundedBet Pcal (m j) (g j)) ∧ ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q],
        growthRate E Q ≤ ⨆ j, (((∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) /
          m j : ℝ) : EReal) := by
  -- `E n` is a function `G n` of the first `n` observations, an `n`-sample e-variable
  have hex (n : ℕ) := exists_isEVar_eq_comp_initSeg hP (hE.adapted n) (hE.isEVar n)
  choose G hG hEG using hex
  -- the mixtures `(1 + G n) / 2`
  set F : (n : ℕ) → (Fin n → 𝓧) → ℝ≥0∞ := fun n x ↦
    ENNReal.ofReal (1 - 2⁻¹) * G n x + ENNReal.ofReal 2⁻¹ with hF_def
  have hFe (n : ℕ) : IsEVar (F n) (sampleNull Pcal n) :=
    (hG n).ofReal_one_sub_mul_add_ofReal (forall_mem_sampleNull.2 fun P hPm ↦ by
      have := hP P hPm
      simp) (by norm_num) (by norm_num)
  have hFδ (n : ℕ) (x : Fin n → 𝓧) : ENNReal.ofReal 2⁻¹ ≤ F n x := le_add_self
  have hF0 (n : ℕ) (x : Fin n → 𝓧) : F n x ≠ 0 :=
    (lt_of_lt_of_le (ENNReal.ofReal_pos.2 (by norm_num)) (hFδ n x)).ne'
  -- the bets `exp (truncLog k (F n))` on `n + 1` observations, indexed by `(n, k)`
  set h : (p : ℕ × ℕ) → (Fin (p.1 + 1) → 𝓧) → ℝ := fun p x ↦
    Real.exp (ENNReal.truncLog p.2 (F (p.1 + 1) x)) with hh_def
  have hbet (p : ℕ × ℕ) : IsBoundedBet Pcal (p.1 + 1) (h p) := by
    have hb (x : Fin (p.1 + 1) → 𝓧) := ENNReal.abs_truncLog_le (c := p.2) (by norm_num : (0 : ℝ) <
      2⁻¹) (hFδ (p.1 + 1) x)
    set B := max |Real.log 2⁻¹| |(p.2 : ℝ)|
    refine ⟨Real.measurable_exp.comp ((ENNReal.measurable_truncLog _).comp ?_),
      ⟨Real.exp (-B), Real.exp B, Real.exp_pos _, fun x ↦ ⟨Real.exp_le_exp.2 (neg_le_of_abs_le
        (hb x)), Real.exp_le_exp.2 (le_of_abs_le (hb x))⟩⟩, fun P hPm ↦ ?_⟩
    · exact (measurable_const.mul (hG _).measurable).add measurable_const
    have := hP P hPm
    have hint : Integrable (h p) (Measure.pi fun _ : Fin (p.1 + 1) ↦ P) :=
      Integrable.of_bound (Real.measurable_exp.comp ((ENNReal.measurable_truncLog _).comp
        ((measurable_const.mul (hG _).measurable).add measurable_const))).aestronglyMeasurable
        (Real.exp B) (ae_of_all _ fun x ↦ by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
          exact Real.exp_le_exp.2 (le_of_abs_le (hb x)))
    rw [← ENNReal.ofReal_le_ofReal_iff zero_le_one, ENNReal.ofReal_one,
      ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun x ↦ (Real.exp_pos _).le)]
    calc ∫⁻ x, ENNReal.ofReal (h p x) ∂Measure.pi (fun _ : Fin (p.1 + 1) ↦ P)
    _ ≤ ∫⁻ x, F (p.1 + 1) x ∂Measure.pi (fun _ : Fin (p.1 + 1) ↦ P) :=
        lintegral_mono fun x ↦ ENNReal.ofReal_exp_truncLog_le (hF0 _ x)
    _ ≤ 1 := (hFe _).lintegral_le_one (pi_mem_sampleNull hPm)
  refine ⟨fun j ↦ (Nat.unpair j).1 + 1, fun j ↦ h (Nat.unpair j), fun j ↦ Nat.le_add_left 1 _,
    fun j ↦ hbet _, fun Q _ ↦ ?_⟩
  set T : ℕ × ℕ → EReal := fun p ↦ (((∫ x, Real.log (h p x)
    ∂Measure.pi (fun _ : Fin (p.1 + 1) ↦ Q)) / (p.1 + 1 : ℕ) : ℝ) : EReal)
  change growthRate E Q ≤ ⨆ j, T (Nat.unpair j)
  rw [Nat.surjective_unpair.iSup_comp T]
  refine le_of_forall_lt fun z hz ↦ ?_
  induction z using EReal.rec with
  | bot => exact (EReal.bot_lt_coe _).trans_le (le_iSup T (0, 0))
  | top => exact absurd hz (not_lt.2 le_top)
  | coe y =>
  -- a level `y < y' < g_E(Q)` below the expected growth
  obtain ⟨y', hyy', hy'⟩ := EReal.lt_iff_exists_real_btwn.1 hz
  rw [EReal.coe_lt_coe_iff] at hyy'
  obtain ⟨N, hN⟩ := exists_nat_gt (Real.log 2 / (y' - y))
  have hev := (eventually_lt_of_lt_liminf hy' (by isBoundedDefault)).and
    (eventually_ge_atTop (N + 1))
  obtain ⟨n, hn, hnN⟩ := hev.exists
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have hn0 : (0 : ℝ) < n' + 1 := by positivity
  have hlog2 : Real.log 2 < (y' - y) * (n' + 1) := by
    rw [div_lt_iff₀ (by linarith)] at hN
    have : (N : ℝ) + 1 ≤ n' + 1 := by exact_mod_cast hnN
    nlinarith
  -- the expected logarithm of `G (n' + 1)` exceeds `y' (n' + 1)`
  have hint_eq : ∫ᵉ ω, ENNReal.log (E (n' + 1) ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) =
      ∫ᵉ x, ENNReal.log (G (n' + 1) x) ∂Measure.pi (fun _ : Fin (n' + 1) ↦ Q) := by
    rw [← (measurePreserving_initSeg Q (n' + 1)).map_eq,
      eintegral_map (f := fun x ↦ ENNReal.log (G (n' + 1) x))
        (ENNReal.measurable_log.comp (hG _).measurable) (measurable_initSeg _), hEG]
    rfl
  have hgt : (((y * (n' + 1) + Real.log 2 : ℝ)) : EReal) <
      ∫ᵉ x, ENNReal.log (G (n' + 1) x) ∂Measure.pi (fun _ : Fin (n' + 1) ↦ Q) := by
    rw [← hint_eq]
    rw [EReal.lt_div_iff (by exact_mod_cast hn0) (EReal.natCast_ne_top _)] at hn
    refine lt_of_le_of_lt ?_ hn
    rw [← EReal.coe_natCast, ← EReal.coe_mul, EReal.coe_le_coe_iff]
    push_cast
    nlinarith
  -- by monotone convergence, a truncation level `k`
  obtain ⟨k, hk⟩ : ∃ k : ℕ, (((y * (n' + 1) + Real.log 2 : ℝ)) : EReal) <
      ∫ᵉ x, min (ENNReal.log (G (n' + 1) x)) k ∂Measure.pi (fun _ : Fin (n' + 1) ↦ Q) := by
    by_contra hcon
    simp only [not_exists, not_lt] at hcon
    exact (eintegral_le_of_forall_min_le (ENNReal.measurable_log.comp (hG _).measurable)
      hcon).not_gt hgt
  have hint : Integrable (fun x ↦ ENNReal.truncLog k (F (n' + 1) x))
      (Measure.pi fun _ : Fin (n' + 1) ↦ Q) :=
    ENNReal.integrable_truncLog_comp (by norm_num : (0 : ℝ) < 2⁻¹)
      ((measurable_const.mul (hG _).measurable).add measurable_const) (hFδ _)
  have hle := eintegral_min_log_le_integral_truncLog_sub (μ := Measure.pi fun _ : Fin (n' + 1) ↦ Q)
    (E := G (n' + 1)) (ε := 2⁻¹) (by norm_num) (by norm_num) k hint
  have hl2 : Real.log (1 - 2⁻¹) = -Real.log 2 := by
    rw [show (1 : ℝ) - 2⁻¹ = 2⁻¹ by norm_num, Real.log_inv]
  have hlt := hk.trans_le hle
  rw [EReal.coe_lt_coe_iff, hl2] at hlt
  have hlt' : y * (n' + 1) + Real.log 2 < (∫ x, ENNReal.truncLog k (F (n' + 1) x)
      ∂Measure.pi fun _ : Fin (n' + 1) ↦ Q) - -Real.log 2 := hlt
  refine lt_of_lt_of_le ?_ (le_iSup T (n', k))
  simp only [T, h, Real.log_exp, EReal.coe_lt_coe_iff]
  rw [lt_div_iff₀ (by exact_mod_cast Nat.succ_pos n')]
  push_cast
  linarith

/-- [Ram26, proof of Theorem 3.23, (iv) ⇒ (ii)]: if an e-process grows in expectation at least at
the intrinsic rate at every alternative, the truncated logarithms of the mixtures `(1 + E_n) / 2`
recover the rates. -/
lemma hasRateRecovery_of_le_growthRate {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (hE : IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      (iidNull Pcal))
    (hgrow : ∀ Q ∈ Qcal, bipolarRate Q Pcal ≤ growthRate E Q) :
    HasRateRecovery Pcal Qcal := by
  obtain ⟨m, g, hm, hg, hle⟩ := exists_isBoundedBet_growthRate_le_iSup hP hE
  refine ⟨m, g, hm, hg, fun Q hQm ↦ ?_⟩
  have := hQ Q hQm
  exact le_antisymm ((hgrow Q hQm).trans (hle Q)) (iSup_le fun j ↦
    (hg j).integral_log_div_le_bipolarRate hP (Nat.one_le_iff_ne_zero.1 (hm j)) Q)

/-! ### From growth to events -/

/-- A lower bound on the one-sided binary divergence: for `0 ≤ a < q ≤ 1` with `a ≤ e^{-s}`,
`kl₊(q, a) ≥ q s - log 2`. -/
private lemma sub_log_two_le_klPlus {q a s : ℝ} (ha0 : 0 ≤ a) (haq : a < q) (hq1 : q ≤ 1)
    (has : a ≤ Real.exp (-s)) :
    (((q * s - Real.log 2 : ℝ)) : EReal) ≤ (klPlus q a : EReal) := by
  unfold klPlus
  rw [ite_eq_right_of_eq_false _ _ (eq_false (not_le.2 haq))]
  split_ifs with ha
  · simp
  have ha0' : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
  have hq0 : 0 < q := ha0'.trans haq
  rw [EReal.coe_ennreal_ofReal, EReal.coe_le_coe_iff]
  refine le_trans ?_ (le_max_left _ _)
  have hloga : s ≤ -Real.log a := by
    have := Real.log_le_log ha0' has
    rw [Real.log_exp] at this
    linarith
  have h1 : q * Real.log (q / a) = q * Real.log q + q * (-Real.log a) := by
    rw [Real.log_div hq0.ne' ha0'.ne']
    ring
  have h2 : (1 - q) * Real.log (1 - q) ≤ (1 - q) * Real.log ((1 - q) / (1 - a)) := by
    rcases hq1.lt_or_eq with hq1' | hq1'
    · refine mul_le_mul_of_nonneg_left (Real.log_le_log (by linarith) ?_) (by linarith)
      rw [le_div_iff₀ (by linarith)]
      nlinarith
    · simp [hq1']
  have h3 : Real.binEntropy q ≤ Real.log 2 := Real.binEntropy_le_log_two
  rw [Real.binEntropy_eq_negMulLog_add_negMulLog_one_sub, Real.negMulLog, Real.negMulLog] at h3
  nlinarith

/-- [Ram26, proof of Theorem 3.23, (iii) ⇒ (i)]: if an e-process grows at the intrinsic rate
almost surely at every alternative, its events `{E_n ≥ e^{n r}}`, `r ∈ ℚ`, recover the rates
through `kl₊`. -/
lemma exists_eq_iSup_klPlus_of_ae_tendsto {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞} (hE : IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧))
      (iidNull Pcal))
    (hlim : ∀ Q ∈ Qcal, ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun n : ℕ ↦
      ENNReal.log (E n ω) / (n : EReal)) atTop (nhds (bipolarRate Q Pcal))) :
    ∃ (m : ℕ → ℕ) (A : (j : ℕ) → Set (Fin (m j) → 𝓧)), (∀ j, 1 ≤ m j) ∧
      (∀ j, MeasurableSet (A j)) ∧ ∀ Q ∈ Qcal, bipolarRate Q Pcal =
        ⨆ j, ((klPlus (Measure.pi (fun _ : Fin (m j) ↦ Q) (A j)).toReal
          (nullSize Pcal (m j) (A j)).toReal : EReal) / (m j : EReal)) := by
  have hex (n : ℕ) := exists_isEVar_eq_comp_initSeg hP (hE.adapted n) (hE.isEVar n)
  choose G hG hEG using hex
  -- the events `{G n ≥ e^{n r}}`
  set B : ℚ → (n : ℕ) → Set (Fin n → 𝓧) := fun r n ↦
    {x | ENNReal.ofReal (Real.exp (n * r)) ≤ G n x} with hB_def
  have hBm (r : ℚ) (n : ℕ) : MeasurableSet (B r n) :=
    measurableSet_le measurable_const (hG n).measurable
  obtain ⟨e, he⟩ := exists_surjective_nat (ℕ × ℚ)
  refine ⟨fun j ↦ (e j).1 + 1, fun j ↦ B (e j).2 ((e j).1 + 1), fun j ↦ Nat.le_add_left 1 _,
    fun j ↦ hBm _ _, fun Q hQm ↦ ?_⟩
  have := hQ Q hQm
  set T : ℕ × ℚ → EReal := fun p ↦ (klPlus (Measure.pi (fun _ : Fin (p.1 + 1) ↦ Q)
    (B p.2 (p.1 + 1))).toReal (nullSize Pcal (p.1 + 1) (B p.2 (p.1 + 1))).toReal : EReal) /
      ((p.1 + 1 : ℕ) : EReal)
  change bipolarRate Q Pcal = ⨆ j, T (e j)
  rw [he.iSup_comp T]
  refine le_antisymm ?_
    (iSup_le fun p ↦ klPlus_div_le_bipolarRate hP p.1.succ_ne_zero (hBm _ _) Q)
  have hT0 (p : ℕ × ℚ) : 0 ≤ T p :=
    EReal.div_nonneg (EReal.coe_ennreal_nonneg _) (by exact_mod_cast Nat.zero_le _)
  refine le_of_forall_lt fun z hz ↦ ?_
  rcases lt_or_ge z 0 with hz0 | hz0
  · exact hz0.trans_le ((hT0 (0, 0)).trans (le_iSup T (0, 0)))
  induction z using EReal.rec with
  | bot => exact absurd hz0 (not_le.2 (EReal.bot_lt_zero))
  | top => exact absurd hz (not_lt.2 le_top)
  | coe y =>
  rw [← EReal.coe_zero, EReal.coe_le_coe_iff] at hz0
  -- a rational `y < r < Γ(Q)`
  obtain ⟨r, hyr, hr⟩ := EReal.lt_iff_exists_rat_btwn.1 hz
  rw [EReal.coe_lt_coe_iff] at hyr
  have hr0 : (0 : ℝ) < r := hz0.trans_lt hyr
  -- the events have `Q`-probabilities tending to `1`
  have hq : Tendsto (fun n : ℕ ↦ Measure.pi (fun _ : Fin n ↦ Q) (B r n)) atTop (𝓝 1) := by
    have h := tendsto_measure_pi_of_ae_eventually_iff Q (hBm r) MeasurableSet.univ (A := Set.univ)
      ?_
    · simpa using h
    filter_upwards [hlim Q hQm] with ω hω
    filter_upwards [hω.eventually (lt_mem_nhds hr), eventually_gt_atTop 0] with n hn hn0
    simp only [Set.mem_univ, iff_true, B, Set.mem_ofPred_eq]
    rw [← Function.comp_apply (f := G n), ← hEG, ← ENNReal.log_le_log_iff,
      ENNReal.log_ofReal_exp]
    rw [EReal.lt_div_iff (by exact_mod_cast hn0) (EReal.natCast_ne_top _)] at hn
    refine le_of_lt (lt_of_eq_of_lt ?_ hn)
    rw [← EReal.coe_natCast, ← EReal.coe_mul, mul_comm]
  have hq' : Tendsto (fun N : ℕ ↦ (Measure.pi (fun _ : Fin (N + 1) ↦ Q)
      (B r (N + 1))).toReal) atTop (𝓝 1) := by
    exact (ENNReal.tendsto_toReal ENNReal.one_ne_top).comp (hq.comp (tendsto_add_atTop_nat 1))
  -- the null sizes are at most `e^{-n r}`
  have ha (n : ℕ) : (nullSize Pcal n (B r n)).toReal ≤ Real.exp (-(n * r)) := by
    refine ENNReal.toReal_le_of_le_ofReal (Real.exp_pos _).le (iSup₂_le fun P hPm ↦ ?_)
    have h := (hG n).measure_inv_le_le (pi_mem_sampleNull (n := n) hPm)
      (ENNReal.ofReal (Real.exp (-(n * r))))
    rwa [← ENNReal.ofReal_inv_of_pos (Real.exp_pos _), ← Real.exp_neg, neg_neg] at h
  have hexp : Tendsto (fun N : ℕ ↦ Real.exp (-((N + 1 : ℕ) * (r : ℝ)))) atTop (𝓝 0) := by
    refine Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ?_)
    exact (tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)).atTop_mul_const hr0
  have hlog : Tendsto (fun N : ℕ ↦ Real.log 2 / (N + 1 : ℕ)) atTop (𝓝 0) :=
    (tendsto_const_div_atTop_nhds_zero_nat _).comp (tendsto_add_atTop_nat 1)
  have hev1 : ∀ᶠ N : ℕ in atTop, Real.exp (-((N + 1 : ℕ) * (r : ℝ))) <
      (Measure.pi (fun _ : Fin (N + 1) ↦ Q) (B r (N + 1))).toReal :=
    ((hexp.eventually (gt_mem_nhds one_half_pos)).and
      (hq'.eventually (lt_mem_nhds one_half_lt_one))).mono fun N hN ↦ hN.1.trans hN.2
  have hev2 : ∀ᶠ N : ℕ in atTop,
      y < (Measure.pi (fun _ : Fin (N + 1) ↦ Q) (B r (N + 1))).toReal * r -
        Real.log 2 / (N + 1 : ℕ) :=
    ((hq'.mul_const (r : ℝ)).sub hlog).eventually (lt_mem_nhds (by simpa using hyr))
  obtain ⟨N, hN1, hN2⟩ := (hev1.and hev2).exists
  refine lt_of_lt_of_le ?_ (le_iSup T (N, r))
  set q := (Measure.pi (fun _ : Fin (N + 1) ↦ Q) (B r (N + 1))).toReal
  set a := (nullSize Pcal (N + 1) (B r (N + 1))).toReal
  have hkl := sub_log_two_le_klPlus (q := q) (a := a) (s := (N + 1 : ℕ) * r) ENNReal.toReal_nonneg
    ((ha _).trans_lt hN1)
    (ENNReal.toReal_le_of_le_ofReal zero_le_one (by rw [ENNReal.ofReal_one]; exact prob_le_one))
    (ha _)
  have hn0 : (0 : ℝ) < (N + 1 : ℕ) := by exact_mod_cast Nat.succ_pos N
  calc (y : EReal) < (((q * r - Real.log 2 / (N + 1 : ℕ)) : ℝ) : EReal) := by
        exact_mod_cast hN2
  _ = (((q * ((N + 1 : ℕ) * r) - Real.log 2 : ℝ)) : EReal) / ((N + 1 : ℕ) : EReal) := by
        rw [← EReal.coe_natCast, ← EReal.coe_div]
        congr 1
        field_simp
  _ ≤ T (N, r) := EReal.div_le_div_right_of_nonneg (by positivity) hkl

/-- **Simultaneous attainment of the intrinsic growth rate** [Ram26, Theorem 3.23]: the following
are equivalent.
* (i) Countably many events `A j` of `m j` observations recover the rates through the one-sided
  binary divergence: `Γ(Q) = sup_j kl₊(Q^{m j}(A j), π_{m j}(A j)) / m j` for every `Q ∈ 𝒬`
  [Ram26, (3.14)].
* (ii) Countably many bounded block bets recover them [Ram26, (3.15)].
* (iii) One e-process, finite everywhere with `E_n ≥ 1/2`, has `(1/n) log E_n → Γ(Q)` almost
  surely and `(1/n) 𝔼 log E_n → Γ(Q)` under every `Q ∈ 𝒬` [Ram26, (3.16)].
* (iv) One e-process has `liminf (1/n) 𝔼 log E_n ≥ Γ(Q)` for every `Q ∈ 𝒬`. -/
theorem theorem_3_23 {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) :
    List.TFAE [
      ∃ (m : ℕ → ℕ) (A : (j : ℕ) → Set (Fin (m j) → 𝓧)), (∀ j, 1 ≤ m j) ∧
        (∀ j, MeasurableSet (A j)) ∧ ∀ Q ∈ Qcal, bipolarRate Q Pcal =
          ⨆ j, ((klPlus (Measure.pi (fun _ : Fin (m j) ↦ Q) (A j)).toReal
            (nullSize Pcal (m j) (A j)).toReal : EReal) / (m j : EReal)),
      HasRateRecovery Pcal Qcal,
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsCashHedged Pcal E ∧ (∀ n ω, E n ω ≠ ⊤) ∧
        ∀ Q ∈ Qcal,
          (∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), Tendsto (fun n : ℕ ↦ ENNReal.log
              (E n ω) / (n : EReal)) atTop
            (nhds (bipolarRate Q Pcal))) ∧
          Tendsto (fun n : ℕ ↦ (∫ᵉ ω, ENNReal.log (E n ω) ∂Measure.infinitePi
              (fun _ : ℕ ↦ Q)) / (n : EReal)) atTop
            (nhds (bipolarRate Q Pcal)),
      ∃ E : ℕ → (ℕ → 𝓧) → ℝ≥0∞, IsEProcess E (Filtration.piLT (X := fun _ : ℕ ↦ 𝓧)) (iidNull Pcal) ∧
        ∀ Q ∈ Qcal, bipolarRate Q Pcal ≤ growthRate E Q] := by
  tfae_have 1 → 2 := fun ⟨m, A, hm, hA, hrate⟩ ↦
    hasRateRecovery_of_eq_iSup_klPlus hP hQ hm hA hrate
  tfae_have 2 → 3 := by
    rintro ⟨m, g, hm, hg, hrec⟩
    obtain ⟨E, w, hcash, hfin, -, hlim⟩ := lemma_3_22 hP hm hg
    refine ⟨E, hcash, hfin, fun Q hQm ↦ ?_⟩
    have := hQ Q hQm
    have hr : max 0 (⨆ j, (((∫ x, Real.log (g j x) ∂Measure.pi (fun _ : Fin (m j) ↦ Q)) /
        m j : ℝ) : EReal)) = bipolarRate Q Pcal := by
      rw [← hrec Q hQm, max_eq_right (bipolarRate_nonneg Q fun P hPm ↦ (hP P hPm).measure_univ.le)]
    obtain ⟨h1, -, h3, -⟩ := hlim Q
    exact ⟨hr ▸ h1, h3 hr⟩
  tfae_have 3 → 4 := fun ⟨E, hcash, _, hlim⟩ ↦
    ⟨E, hcash.1, fun Q hQm ↦ (hlim Q hQm).2.liminf_eq.ge⟩
  tfae_have 4 → 2 := fun ⟨E, hE, hgrow⟩ ↦ hasRateRecovery_of_le_growthRate hP hQ hE hgrow
  tfae_have 3 → 1 := fun ⟨E, hcash, _, hlim⟩ ↦
    exists_eq_iSup_klPlus_of_ae_tendsto hP hQ hcash.1 fun Q hQm ↦ (hlim Q hQm).1
  tfae_finish

/-! ### Countable classes -/

/-- **Rate recovery from a countable family of bets** [Ram26, (3.15)]: bounded block bets indexed
by a nonempty countable type whose normalized expected log payoffs have supremum at least the
intrinsic rate at every alternative recover the rates; the reverse inequality holds for every bet
[Ram26, (3.6)]. -/
lemma hasRateRecovery_of_le_iSup {Pcal Qcal : Set (Measure 𝓧)} {ι : Type*} [Countable ι]
    [Nonempty ι] (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    {m : ι → ℕ} {g : (i : ι) → (Fin (m i) → 𝓧) → ℝ} (hm : ∀ i, 1 ≤ m i)
    (hg : ∀ i, IsBoundedBet Pcal (m i) (g i))
    (hle : ∀ Q ∈ Qcal, bipolarRate Q Pcal ≤
      ⨆ i, (((∫ x, Real.log (g i x) ∂Measure.pi (fun _ : Fin (m i) ↦ Q)) / m i : ℝ) : EReal)) :
    HasRateRecovery Pcal Qcal := by
  obtain ⟨e, he⟩ := exists_surjective_nat ι
  refine ⟨fun j ↦ m (e j), fun j ↦ g (e j), fun j ↦ hm _, fun j ↦ hg _, fun Q hQm ↦ ?_⟩
  have := hQ Q hQm
  set T : ι → EReal := fun i ↦ (((∫ x, Real.log (g i x)
    ∂Measure.pi (fun _ : Fin (m i) ↦ Q)) / m i : ℝ) : EReal)
  change bipolarRate Q Pcal = ⨆ j, T (e j)
  rw [he.iSup_comp T]
  exact le_antisymm (hle Q hQm) (iSup_le fun i ↦
    (hg i).integral_log_div_le_bipolarRate hP (Nat.one_le_iff_ne_zero.1 (hm i)) Q)

/-- **Countable rate recovery on a countable class** [Ram26, proof of Proposition 3.27 (ii)]: on a
countable class of alternatives, countably many bounded block bets recover the intrinsic rates. This
is LMLExplore's attainment of the rate on countable classes
(`ProbabilityTheory.exists_isEProcess_attainsBipolarRate_of_countable`), through the bounded
bets of its third equivalent condition (`ProbabilityTheory.exists_attainsBipolarRate_tfae`). -/
lemma hasRateRecovery_of_countable {Pcal Qcal : Set (Measure 𝓧)}
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (hc : Qcal.Countable) : HasRateRecovery Pcal Qcal := by
  obtain ⟨len, g, hlen, hgm, hgb, hge, hsup⟩ :=
    ((exists_attainsBipolarRate_tfae hP Qcal).out 1 3).1
      (exists_isEProcess_attainsBipolarRate_of_countable hP hc)
  choose C hC using hgb
  have hle (i : ℕ) (x : Fin (len i) → 𝓧) : Real.exp (g i x) ≤ Real.exp (C i) :=
    Real.exp_le_exp.2 (le_of_abs_le (hC i x))
  refine ⟨len, fun i x ↦ Real.exp (g i x), hlen, fun i ↦ ⟨(hgm i).exp,
    ⟨Real.exp (-C i), Real.exp (C i), Real.exp_pos _, fun x ↦
      ⟨Real.exp_le_exp.2 (neg_le_of_abs_le (hC i x)), hle i x⟩⟩, fun P hPm ↦ ?_⟩,
    fun Q hQm ↦ ?_⟩
  · have := hP P hPm
    have h1 := (hge i).lintegral_le_one (pi_mem_sampleNull hPm)
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x ↦ (Real.exp_pos _).le)
      (hgm i).exp.aestronglyMeasurable]
    exact ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using h1)
  · have := hQ Q hQm
    simp_rw [Real.log_exp]
    exact (hsup Q hQm).symm

end Ramdas2026Complete
