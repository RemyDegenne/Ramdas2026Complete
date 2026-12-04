/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Bounded block bets and the binary bets of an event

The bounded block bets `𝒢_m` of [Ram26, §3.5] (`Ramdas2026Complete.IsBoundedBet`) are, through
their logarithms, bounded measurable functions whose exponentials are e-variables for the `m`-sample
null, so that their normalized expected log payoffs are at most the intrinsic growth rate `Γ`.

An event `A` of `m` observations, of worst-case null probability `a = π_m(A)`, gives countably many
binary bets [Ram26, (3.9)]: the constant bet `1`, the bets `(b / a) 𝟙_A + ((1 - b) / (1 - a)) 𝟙_Aᶜ`,
`b ∈ ℚ ∩ (a, 1)`, when `0 < a < 1`, and the bets `1 + L 𝟙_A`, `L ∈ ℕ`, when `a = 0`. Their expected
log payoffs under `Q ^ m` approach the one-sided binary divergence `kl₊(Q^m(A), a)` from below, so
that `kl₊(Q^m(A), π_m(A)) / m ≤ Γ(Q)` [Ram26, (3.8)].

## Main statements

* `Ramdas2026Complete.IsBoundedBet.integral_log_div_le_bipolarRate`: the normalized expected log
  payoff of a bounded block bet is at most `Γ(Q)` [Ram26, (3.6)].
* `Ramdas2026Complete.exists_isBoundedBet_lt_integral_log_of_lt_klPlus`: the binary bets of an
  event [Ram26, (3.9)].
* `Ramdas2026Complete.klPlus_div_le_bipolarRate`: the rate profile of an event is at most the
  intrinsic growth rate [Ram26, (3.8)].

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {Pcal : Set (Measure 𝓧)} {m : ℕ}
  {g : (Fin m → 𝓧) → ℝ}

/-! ### Bounded block bets -/

/-- A bounded block bet is positive. -/
lemma IsBoundedBet.pos (hg : IsBoundedBet Pcal m g) (x : Fin m → 𝓧) : 0 < g x := by
  obtain ⟨c, C, hc, hcC⟩ := hg.2.1
  exact hc.trans_le (hcC x).1

/-- The logarithm of a bounded block bet is bounded. -/
lemma IsBoundedBet.exists_abs_log_le (hg : IsBoundedBet Pcal m g) :
    ∃ B, 1 ≤ B ∧ ∀ x, |Real.log (g x)| ≤ B := by
  obtain ⟨c, C, hc, hcC⟩ := hg.2.1
  refine ⟨max 1 (max |Real.log c| |Real.log C|), le_max_left _ _, fun x ↦ ?_⟩
  have h1 : Real.log c ≤ Real.log (g x) := Real.log_le_log hc (hcC x).1
  have h2 : Real.log (g x) ≤ Real.log C := Real.log_le_log (hg.pos x) (hcC x).2
  refine (abs_le.2 ⟨?_, ?_⟩).trans (le_max_right _ _)
  · linarith [neg_abs_le (Real.log c), le_max_left |Real.log c| |Real.log C|]
  · linarith [le_abs_self (Real.log C), le_max_right |Real.log c| |Real.log C|]

/-- The logarithm of a bounded block bet is measurable. -/
lemma IsBoundedBet.measurable_log (hg : IsBoundedBet Pcal m g) :
    Measurable fun x ↦ Real.log (g x) :=
  Real.measurable_log.comp hg.1

/-- The logarithm of a bounded block bet is integrable under every finite measure. -/
lemma IsBoundedBet.integrable_log (hg : IsBoundedBet Pcal m g) (μ : Measure (Fin m → 𝓧))
    [IsFiniteMeasure μ] : Integrable (fun x ↦ Real.log (g x)) μ := by
  obtain ⟨B, -, hB⟩ := hg.exists_abs_log_le
  exact Integrable.of_bound hg.measurable_log.aestronglyMeasurable B
    (ae_of_all _ fun x ↦ by simpa [Real.norm_eq_abs] using hB x)

/-- A bounded block bet is integrable under every finite measure. -/
lemma IsBoundedBet.integrable (hg : IsBoundedBet Pcal m g) (μ : Measure (Fin m → 𝓧))
    [IsFiniteMeasure μ] : Integrable g μ := by
  obtain ⟨c, C, hc, hcC⟩ := hg.2.1
  exact Integrable.of_bound hg.1.aestronglyMeasurable C (ae_of_all _ fun x ↦ by
    rw [Real.norm_eq_abs, abs_of_pos (hg.pos x)]
    exact (hcC x).2)

/-- A bounded block bet, written as the exponential of its logarithm, is an e-variable for the
`m`-sample null. -/
lemma IsBoundedBet.isEVar_exp_log (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hg : IsBoundedBet Pcal m g) :
    IsEVar (fun x ↦ ENNReal.ofReal (Real.exp (Real.log (g x)))) (sampleNull Pcal m) := {
  measurable := by
    have := hg.measurable_log
    fun_prop
  lintegral_le_one := forall_mem_sampleNull.2 fun P hPm ↦ by
    have := hP P hPm
    simp_rw [Real.exp_log (hg.pos _)]
    rw [← ofReal_integral_eq_lintegral_ofReal (hg.integrable _)
      (ae_of_all _ fun x ↦ (hg.pos x).le), ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (hg.2.2 P hPm) }

/-- **The expected log payoff of a bounded block bet** [Ram26, (3.6)]: for a bet `g ∈ 𝒢_m`, `m ≥ 1`,
`(1/m) 𝔼_{Q^m} log g ≤ Γ(Q)`. -/
lemma IsBoundedBet.integral_log_div_le_bipolarRate (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hg : IsBoundedBet Pcal m g) (hm : m ≠ 0) (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    (((∫ x, Real.log (g x) ∂Measure.pi (fun _ : Fin m ↦ Q)) / m : ℝ) : EReal) ≤
      bipolarRate Q Pcal :=
  integral_div_le_bipolarRate hm (hg.integrable_log _) (hg.isEVar_exp_log hP)

/-- The constant bet `1` is a bounded block bet. -/
lemma isBoundedBet_one (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (m : ℕ) :
    IsBoundedBet Pcal m fun _ ↦ 1 := by
  refine ⟨measurable_const, ⟨1, 1, one_pos, fun _ ↦ ⟨le_rfl, le_rfl⟩⟩, fun P hPm ↦ ?_⟩
  have := hP P hPm
  simp

/-! ### A bound on suprema in `EReal` -/

/-- If every real `y < x` is below some `f i`, then `x / c ≤ ⨆ i, f i / c` for `c > 0`. -/
lemma div_le_iSup_div_of_forall_lt {ι : Type*} [Nonempty ι] {x : EReal} {f : ι → ℝ} {c : ℕ}
    (hc : c ≠ 0) (h : ∀ y : ℝ, (y : EReal) < x → ∃ i, y < f i) :
    x / (c : EReal) ≤ ⨆ i, ((f i / c : ℝ) : EReal) := by
  have hc' : (0 : EReal) < c := by exact_mod_cast Nat.pos_of_ne_zero hc
  refine le_of_forall_lt fun z hz ↦ ?_
  induction z using EReal.rec with
  | bot =>
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact (EReal.bot_lt_coe _).trans_le (le_iSup (fun i ↦ ((f i / c : ℝ) : EReal)) i)
  | top => exact absurd hz (not_lt.2 le_top)
  | coe z =>
    rw [EReal.lt_div_iff hc' (EReal.natCast_ne_top c), ← EReal.coe_natCast, ← EReal.coe_mul]
      at hz
    obtain ⟨i, hi⟩ := h _ hz
    refine lt_of_lt_of_le ?_ (le_iSup (fun i ↦ ((f i / c : ℝ) : EReal)) i)
    rw [EReal.coe_lt_coe_iff, lt_div_iff₀ (by exact_mod_cast Nat.pos_of_ne_zero hc)]
    exact hi

/-! ### The binary bets of an event -/

/-- The integral of a function equal to `c₁` on `A` and to `c₂` off `A`, under a probability
measure. -/
private lemma integral_piecewise_const {Y : Type*} [MeasurableSpace Y] (μ : Measure Y)
    [IsProbabilityMeasure μ] {A : Set Y} [DecidablePred (· ∈ A)] (hA : MeasurableSet A)
    (c₁ c₂ : ℝ) :
    ∫ x, A.piecewise (fun _ ↦ c₁) (fun _ ↦ c₂) x ∂μ = c₁ * μ.real A + c₂ * (1 - μ.real A) := by
  rw [integral_piecewise hA (integrableOn_const) (integrableOn_const), setIntegral_const,
    setIntegral_const, probReal_compl_eq_one_sub hA, smul_eq_mul, smul_eq_mul]
  ring

/-- The worst-case null probability of an event is at most `1`. -/
lemma nullSize_le_one (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (A : Set (Fin m → 𝓧)) :
    nullSize Pcal m A ≤ 1 :=
  iSup₂_le fun P hPm ↦ by
    have := hP P hPm
    exact prob_le_one

/-- Each null probability of an event is at most its worst-case null probability. -/
lemma measureReal_le_toReal_nullSize (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (A : Set (Fin m → 𝓧)) {P : Measure 𝓧} (hPm : P ∈ Pcal) :
    (Measure.pi fun _ : Fin m ↦ P).real A ≤ (nullSize Pcal m A).toReal :=
  ENNReal.toReal_mono (ne_top_of_le_ne_top ENNReal.one_ne_top (nullSize_le_one hP A))
    (le_iSup₂ (f := fun P _ ↦ Measure.pi (fun _ : Fin m ↦ P) A) P hPm)

/-- **The binary bets of an event** [Ram26, (3.9)]. For a measurable event `A` of `m`
observations, there are countably many bounded block bets `g k`, one of them the constant `1`,
whose expected log payoffs under `Q ^ m` exceed every real `y < kl₊(Q^m(A), π_m(A))`, for every
probability measure `Q`. -/
lemma exists_isBoundedBet_lt_integral_log_of_lt_klPlus (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    {A : Set (Fin m → 𝓧)} (hA : MeasurableSet A) :
    ∃ g : ℕ → (Fin m → 𝓧) → ℝ, (∀ k, IsBoundedBet Pcal m (g k)) ∧ (∃ k, ∀ x, g k x = 1) ∧
      ∀ (Q : Measure 𝓧) [IsProbabilityMeasure Q] (y : ℝ),
        (y : EReal) < (klPlus (Measure.pi (fun _ : Fin m ↦ Q) A).toReal
          (nullSize Pcal m A).toReal : EReal) →
          ∃ k, y < ∫ x, Real.log (g k x) ∂Measure.pi (fun _ : Fin m ↦ Q) := by
  classical
  set a := (nullSize Pcal m A).toReal with ha_def
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hPa (P : Measure 𝓧) (hPm : P ∈ Pcal) : (Measure.pi fun _ : Fin m ↦ P).real A ≤ a :=
    measureReal_le_toReal_nullSize hP A hPm
  -- the pairs of values of the bets on `A` and off `A`
  set pair : Option (ℕ ⊕ ℚ) → ℝ × ℝ := fun t ↦ t.elim (1, 1) (Sum.elim
    (fun L ↦ if a = 0 then (1 + L, 1) else (1, 1))
    (fun b ↦ if 0 < a ∧ a < b ∧ (b : ℝ) < 1 then (b / a, (1 - b) / (1 - a)) else (1, 1)))
    with hpair_def
  have hpos (t : Option (ℕ ⊕ ℚ)) : 0 < (pair t).1 ∧ 0 < (pair t).2 := by
    rcases t with _ | L | b
    · simp [pair]
    · simp only [pair, Option.elim_some, Sum.elim_inl]
      split_ifs
      · exact ⟨by positivity, one_pos⟩
      · exact ⟨one_pos, one_pos⟩
    · simp only [pair, Option.elim_some, Sum.elim_inr]
      split_ifs with h
      · exact ⟨div_pos (h.1.trans h.2.1) h.1, div_pos (by linarith [h.2.2]) (by linarith)⟩
      · exact ⟨one_pos, one_pos⟩
  have hnull (t : Option (ℕ ⊕ ℚ)) (p : ℝ) (hp0 : 0 ≤ p) (hpa : p ≤ a) :
      (pair t).1 * p + (pair t).2 * (1 - p) ≤ 1 := by
    rcases t with _ | L | b
    · simp [pair]
    · simp only [pair, Option.elim_some, Sum.elim_inl]
      split_ifs with h
      · have : p = 0 := le_antisymm (h ▸ hpa) hp0
        simp [this]
      · simp
    · simp only [pair, Option.elim_some, Sum.elim_inr]
      split_ifs with h
      · obtain ⟨ha, hab, hb1⟩ := h
        have ha1 : a < 1 := hab.trans hb1
        have hkey : (b : ℝ) / a * p + (1 - b) / (1 - a) * (1 - p) - 1 =
            (p - a) * (b - a) / (a * (1 - a)) := by
          field_simp
          ring
        have : (p - a) * (b - a) / (a * (1 - a)) ≤ 0 :=
          div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by linarith)
            (by linarith)) (mul_nonneg ha.le (by linarith))
        linarith
      · simp
  -- the bets, indexed by `ℕ`
  obtain ⟨e, he⟩ := exists_surjective_nat (Option (ℕ ⊕ ℚ))
  set g : ℕ → (Fin m → 𝓧) → ℝ := fun k ↦ A.piecewise (fun _ ↦ (pair (e k)).1)
    (fun _ ↦ (pair (e k)).2) with hg_def
  have hlog (k : ℕ) (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
      ∫ x, Real.log (g k x) ∂Measure.pi (fun _ : Fin m ↦ Q) =
        Real.log (pair (e k)).1 * (Measure.pi fun _ : Fin m ↦ Q).real A +
          Real.log (pair (e k)).2 * (1 - (Measure.pi fun _ : Fin m ↦ Q).real A) := by
    simp_rw [g, Set.apply_piecewise A _ _ (fun _ ↦ Real.log)]
    exact integral_piecewise_const _ hA _ _
  refine ⟨g, fun k ↦ ⟨?_, ⟨min (pair (e k)).1 (pair (e k)).2, max (pair (e k)).1 (pair (e k)).2,
    lt_min (hpos _).1 (hpos _).2, fun x ↦ ?_⟩, fun P hPm ↦ ?_⟩, ?_, fun Q _ y hy ↦ ?_⟩
  · exact Measurable.piecewise hA measurable_const measurable_const
  · by_cases hx : x ∈ A <;> simp [g, hx]
  · have := hP P hPm
    rw [integral_piecewise_const _ hA]
    exact hnull _ _ measureReal_nonneg (hPa P hPm)
  · obtain ⟨k, hk⟩ := he none
    exact ⟨k, fun x ↦ by by_cases hx : x ∈ A <;> simp [g, hx, hk, pair]⟩
  -- the approximation of `kl₊`
  set q := (Measure.pi fun _ : Fin m ↦ Q).real A with hq_def
  have hq1 : q ≤ 1 := measureReal_le_one
  have hval (t : Option (ℕ ⊕ ℚ)) : ∃ k, ∫ x, Real.log (g k x) ∂Measure.pi (fun _ : Fin m ↦ Q) =
      Real.log (pair t).1 * q + Real.log (pair t).2 * (1 - q) := by
    obtain ⟨k, hk⟩ := he t
    exact ⟨k, by rw [hlog, hk]⟩
  -- the constant bet `1` covers every negative level
  have hneg (hy0 : y < 0) : ∃ k, y < ∫ x, Real.log (g k x) ∂Measure.pi (fun _ : Fin m ↦ Q) := by
    obtain ⟨k, hk⟩ := hval none
    exact ⟨k, by simpa [hk, pair] using hy0⟩
  change (y : EReal) < (klPlus q a : EReal) at hy
  unfold klPlus at hy
  split_ifs at hy with hqa ha
  · exact hneg (EReal.coe_lt_coe_iff.1 (by simpa using hy))
  · -- `a = 0 < q`: the bets `1 + L 𝟙_A`
    have hq0 : 0 < q := ha ▸ lt_of_not_ge hqa
    obtain ⟨L, hL⟩ := exists_nat_gt (Real.exp (y / q))
    obtain ⟨k, hk⟩ := hval (some (.inl L))
    refine ⟨k, ?_⟩
    rw [hk]
    simp only [pair, Option.elim_some, Sum.elim_inl, ha, ite_true, Real.log_one, zero_mul,
      add_zero]
    have hlt : y / q < Real.log (1 + L) := by
      rw [Real.lt_log_iff_exp_lt (by positivity)]
      linarith
    rw [div_lt_iff₀ hq0] at hlt
    linarith
  · -- `0 < a < q`: the bets `(b / a) 𝟙_A + ((1 - b) / (1 - a)) 𝟙_Aᶜ` near `b = q`
    have haq : a < q := lt_of_not_ge hqa
    have ha0' : 0 < a := lt_of_le_of_ne ha0 (Ne.symm ha)
    have ha1 : a < 1 := haq.trans_le hq1
    rw [EReal.coe_ennreal_ofReal, EReal.coe_lt_coe_iff] at hy
    rcases lt_or_ge y 0 with hy0 | hy0
    · exact hneg hy0
    have hyx : y < q * Real.log (q / a) + (1 - q) * Real.log ((1 - q) / (1 - a)) :=
      (lt_max_iff.1 hy).resolve_right (not_lt.2 hy0)
    set f : ℝ → ℝ := fun b ↦ q * Real.log (b / a) + (1 - q) * Real.log ((1 - b) / (1 - a))
    have hcont : ContinuousAt f q := by
      rcases hq1.lt_or_eq with hq1' | hq1'
      · refine ((continuousAt_const.mul ((continuousAt_id.div_const a).log ?_)).add
          (continuousAt_const.mul (((continuousAt_const.sub continuousAt_id).div_const
            (1 - a)).log ?_)))
        · exact (div_pos (ha0'.trans haq) ha0').ne'
        · exact (div_pos (by simp; linarith) (by linarith)).ne'
      · have hf : f = fun b ↦ q * Real.log (b / a) := by
          funext b
          simp [f, hq1']
        rw [hf]
        exact continuousAt_const.mul ((continuousAt_id.div_const a).log
          (div_pos (ha0'.trans haq) ha0').ne')
    obtain ⟨δ, hδ, hδf⟩ := Metric.eventually_nhds_iff.1 (hcont.eventually (lt_mem_nhds hyx))
    obtain ⟨b, hb1, hb2⟩ := exists_rat_btwn (max_lt haq (sub_lt_self q hδ))
    have hab : a < b := (le_max_left _ _).trans_lt hb1
    have hbq : (b : ℝ) < q := hb2
    have hcond : 0 < a ∧ a < b ∧ (b : ℝ) < 1 := ⟨ha0', hab, hbq.trans_le hq1⟩
    obtain ⟨k, hk⟩ := hval (some (.inr b))
    refine ⟨k, ?_⟩
    rw [hk]
    simp only [pair, Option.elim_some, Sum.elim_inr, hcond, and_self, ite_true]
    have hdist : dist (b : ℝ) q < δ := by
      rw [Real.dist_eq, abs_sub_lt_iff]
      constructor <;> linarith [(le_max_right a (q - δ)).trans_lt hb1]
    have := hδf hdist
    simp only [f] at this
    linarith

/-- **The rate profile of an event** [Ram26, (3.8)]: for a measurable event `A` of `m ≥ 1`
observations, `kl₊(Q^m(A), π_m(A)) / m ≤ Γ(Q)`, by the binary bets of `A`. -/
lemma klPlus_div_le_bipolarRate (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hm : m ≠ 0)
    {A : Set (Fin m → 𝓧)} (hA : MeasurableSet A) (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    (klPlus (Measure.pi (fun _ : Fin m ↦ Q) A).toReal (nullSize Pcal m A).toReal : EReal) /
      (m : EReal) ≤ bipolarRate Q Pcal := by
  obtain ⟨g, hg, -, hlt⟩ := exists_isBoundedBet_lt_integral_log_of_lt_klPlus hP hA
  exact (div_le_iSup_div_of_forall_lt hm (hlt Q)).trans
    (iSup_le fun k ↦ (hg k).integral_log_div_le_bipolarRate hP hm Q)

end Ramdas2026Complete
