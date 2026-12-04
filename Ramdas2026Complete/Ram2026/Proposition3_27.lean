/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Theorem3_23

/-!
# Rate profiles, deficits and scalar optima

[Ram26, Proposition 3.27]: the attainable lower rate profiles are those dominated by countably many
bounded block bets, and they are closed under countable suprema; when the oracle profile `Γ` is not
attainable, every cash-hedged e-process misses it at uncountably many alternatives, the best
relative and additive worst-case rates are attained and strictly worse than the oracle's, and no
rate profile is undominated. The uncountability statements of (iii) at the levels `ρ ∈ (ρ*, 1]`
and `d ∈ [0, Δ*)` are not formalized.

Part (i) rests on Lemma 3.22 (`Ramdas2026Complete.lemma_3_22`) and on the bounded block bets that
dominate the expected growth of an e-process
(`Ramdas2026Complete.exists_isBoundedBet_growthRate_le_iSup`). Its hypothesis `r ≥ 0` is not used.
Parts (ii) and (iii) rest on the closure under countable suprema, which makes a countable mixture
of cash-hedged e-processes grow at least as fast as each of them [Ram26, (3.22)]
(`Ramdas2026Complete.exists_isCashHedged_forall_growthRate_le`), and on an oracle process for
every countable set of alternatives
(`Ramdas2026Complete.isAttainableProfile_bipolarRate_of_countable`, from Theorem 3.23 and
LMLExplore's attainment of the rate on countable classes), which patches
countably many deficits (`Ramdas2026Complete.exists_isCashHedged_growthRate_le_of_countable`).
The best relative and additive rates are attained by mixing processes along a sequence approaching
them.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal Topology

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧] {Pcal Qcal : Set (Measure 𝓧)}

/-- **Attainable profiles** [Ram26, Proposition 3.27 (i)]: a nonnegative profile `r` is attainable
exactly when countably many bounded block bets have `r(Q) ≤ sup_j (1 / m j) 𝔼 log (f j)` on `𝒬`
[Ram26, (3.20)]; an attainable profile is then attained by a cash-hedged e-process that also has
`liminf (1/n) log E_n ≥ r(Q)` almost surely; and countable suprema of attainable profiles are
attainable. -/
theorem proposition_3_27_i {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal,
    IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) :
    (∀ r : Measure 𝓧 → EReal, (∀ Q ∈ Qcal, 0 ≤ r Q) →
      (IsAttainableProfile Pcal Qcal r ↔
        ∃ (m : ℕ → ℕ) (f : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ), (∀ j, 1 ≤ m j) ∧
          (∀ j, IsBoundedBet Pcal (m j) (f j)) ∧ ∀ Q ∈ Qcal, r Q ≤
            ⨆ j, (((∫ x, Real.log (f j x) ∂Measure.pi (fun _ : Fin
                (m j) ↦ Q)) / m j : ℝ) : EReal))) ∧
    (∀ r : Measure 𝓧 → EReal, IsAttainableProfile Pcal Qcal r →
      ∃ E, IsCashHedged Pcal E ∧ ∀ Q ∈ Qcal, r Q ≤ growthRate E Q ∧
        ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), r Q ≤ liminf (fun n : ℕ ↦ ENNReal.log
            (E n ω) / (n : EReal)) atTop) ∧
    ∀ r : ℕ → Measure 𝓧 → EReal, (∀ i, IsAttainableProfile Pcal Qcal (r i)) →
      IsAttainableProfile Pcal Qcal (fun Q ↦ ⨆ i, r i Q) := by
  -- the e-process of Lemma 3.22 attains every profile dominated by its bets
  have hof (r : Measure 𝓧 → EReal) {m : ℕ → ℕ} {f : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ}
      (hm : ∀ j, 1 ≤ m j) (hf : ∀ j, IsBoundedBet Pcal (m j) (f j))
      (hr : ∀ Q ∈ Qcal, r Q ≤ ⨆ j, (((∫ x, Real.log (f j x) ∂Measure.pi (fun _ : Fin
        (m j) ↦ Q)) / m j : ℝ) : EReal)) :
      ∃ E, IsCashHedged Pcal E ∧ ∀ Q ∈ Qcal, r Q ≤ growthRate E Q ∧
        ∀ᵐ ω ∂Measure.infinitePi (fun _ : ℕ ↦ Q), r Q ≤ liminf (fun n : ℕ ↦ ENNReal.log
          (E n ω) / (n : EReal)) atTop := by
    obtain ⟨E, w, hcash, -, -, hlim⟩ := lemma_3_22 hP hm hf
    refine ⟨E, hcash, fun Q hQm ↦ ?_⟩
    have := hQ Q hQm
    obtain ⟨h1, h2, -, -⟩ := hlim Q
    have hr' := (hr Q hQm).trans (le_max_right 0 _)
    exact ⟨hr'.trans h2, h1.mono fun ω hω ↦ hr'.trans_eq hω.liminf_eq.symm⟩
  have hiff (r : Measure 𝓧 → EReal) : IsAttainableProfile Pcal Qcal r ↔
      ∃ (m : ℕ → ℕ) (f : (j : ℕ) → (Fin (m j) → 𝓧) → ℝ), (∀ j, 1 ≤ m j) ∧
        (∀ j, IsBoundedBet Pcal (m j) (f j)) ∧ ∀ Q ∈ Qcal, r Q ≤
          ⨆ j, (((∫ x, Real.log (f j x) ∂Measure.pi (fun _ : Fin
              (m j) ↦ Q)) / m j : ℝ) : EReal) := by
    constructor
    · rintro ⟨E, hcash, hrE⟩
      obtain ⟨m, f, hm, hf, hle⟩ := exists_isBoundedBet_growthRate_le_iSup hP hcash.1
      exact ⟨m, f, hm, hf, fun Q hQm ↦ by
        have := hQ Q hQm
        exact (hrE Q hQm).trans (hle Q)⟩
    · rintro ⟨m, f, hm, hf, hr⟩
      obtain ⟨E, hcash, hE⟩ := hof r hm hf hr
      exact ⟨E, hcash, fun Q hQm ↦ (hE Q hQm).1⟩
  refine ⟨fun r _ ↦ hiff r, fun r hr ↦ ?_, fun r hr ↦ ?_⟩
  · obtain ⟨m, f, hm, hf, hle⟩ := (hiff r).1 hr
    exact hof r hm hf hle
  · -- countable suprema: the union of the families of bets
    choose m f hm hf hle using fun i ↦ (hiff (r i)).1 (hr i)
    refine (hiff _).2 ⟨fun p ↦ m (Nat.unpair p).1 (Nat.unpair p).2,
      fun p ↦ f (Nat.unpair p).1 (Nat.unpair p).2, fun p ↦ hm _ _, fun p ↦ hf _ _,
      fun Q hQm ↦ ?_⟩
    set T : ℕ × ℕ → EReal := fun p ↦ (((∫ x, Real.log (f p.1 p.2 x)
      ∂Measure.pi (fun _ : Fin (m p.1 p.2) ↦ Q)) / m p.1 p.2 : ℝ) : EReal)
    change ⨆ i, r i Q ≤ ⨆ p, T (Nat.unpair p)
    rw [Nat.surjective_unpair.iSup_comp T]
    exact iSup_le fun i ↦ (hle i Q hQm).trans (iSup_le fun j ↦ le_iSup_of_le (i, j) le_rfl)

/-! ### Mixtures of cash-hedged e-processes -/

/-- **A cash-hedged e-process has a nonnegative lower expected growth rate** [Ram26, §3.6]: its
cash reserve gives `log E_n ≥ -log 2`. -/
lemma IsCashHedged.growthRate_nonneg {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hE : IsCashHedged Pcal E) (Q : Measure 𝓧) [IsProbabilityMeasure Q] :
    0 ≤ growthRate E Q := by
  have hlim : Tendsto (fun n : ℕ ↦ (((-Real.log 2) / n : ℝ) : EReal)) atTop (𝓝 ((0 : ℝ) : EReal)) :=
    (continuous_coe_real_ereal.tendsto _).comp (tendsto_const_div_atTop_nhds_zero_nat _)
  rw [growthRate, ← EReal.coe_zero, ← hlim.liminf_eq]
  refine liminf_le_liminf (Eventually.of_forall fun n ↦ ?_)
  rw [EReal.coe_div, EReal.coe_natCast]
  refine EReal.div_le_div_right_of_nonneg (Nat.cast_nonneg' n) ?_
  have hlog (ω : ℕ → 𝓧) : ((-Real.log 2 : ℝ) : EReal) ≤ ENNReal.log (E n ω) := by
    rw [← ENNReal.log_ofReal_exp, Real.exp_neg, Real.exp_log two_pos,
      ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]
    exact ENNReal.log_le_log (by exact_mod_cast hE.2 n ω)
  calc ((-Real.log 2 : ℝ) : EReal)
      = ∫ᵉ _, ((-Real.log 2 : ℝ) : EReal) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
        rw [eintegral_const, measure_univ, EReal.coe_ennreal_one, mul_one]
  _ ≤ ∫ᵉ ω, ENNReal.log (E n ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := eintegral_mono hlog

/-- **Countable mixtures dominate their components** [Ram26, (3.22)]: for countably many
cash-hedged e-processes, one cash-hedged e-process has, at every alternative, a lower expected
growth rate at least that of each of them. It is the closure of attainable profiles under countable
suprema [Ram26, Proposition 3.27 (i)]. -/
lemma exists_isCashHedged_forall_growthRate_le (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) {E : ℕ → ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hE : ∀ k, IsCashHedged Pcal (E k)) :
    ∃ E', IsCashHedged Pcal E' ∧ ∀ Q ∈ Qcal, ∀ k, growthRate (E k) Q ≤ growthRate E' Q := by
  obtain ⟨E', hcash, hle⟩ := (proposition_3_27_i hP hQ).2.2 (fun k Q ↦ growthRate (E k) Q)
    fun k ↦ ⟨E k, hE k, fun Q _ ↦ le_rfl⟩
  exact ⟨E', hcash, fun Q hQm k ↦ (le_iSup (fun k ↦ growthRate (E k) Q) k).trans (hle Q hQm)⟩

/-- **The intrinsic rate is attainable on a countable class** [Ram26, proof of Proposition 3.27
(ii)]: by Theorem 3.23, through countable rate recovery on a countable class
(`Ramdas2026Complete.hasRateRecovery_of_countable`). -/
lemma isAttainableProfile_bipolarRate_of_countable
    (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (hc : Qcal.Countable) : IsAttainableProfile Pcal Qcal (fun Q ↦ bipolarRate Q Pcal) := by
  obtain ⟨E, hcash, -, hlim⟩ :=
    ((theorem_3_23 hP hQ).out 2 3).1 (hasRateRecovery_of_countable hP hQ hc)
  exact ⟨E, hcash, fun Q hQm ↦ (hlim Q hQm).2.liminf_eq.ge⟩

/-- Some cash-hedged e-process exists. -/
lemma exists_isCashHedged (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P) :
    ∃ E, IsCashHedged Pcal E := by
  obtain ⟨E, hE, -⟩ := isAttainableProfile_bipolarRate_of_countable hP
    (Qcal := (∅ : Set (Measure 𝓧))) (fun _ h ↦ h.elim) countable_empty
  exact ⟨E, hE⟩

/-- **Patching countably many alternatives** [Ram26, proof of Proposition 3.27 (ii), (iii)]: a
cash-hedged e-process mixed with an oracle process for a countable set `D ⊆ 𝒬` of alternatives
keeps its rates on `𝒬` and attains the intrinsic rate on `D`. -/
lemma exists_isCashHedged_growthRate_le_of_countable (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q) {E : ℕ → (ℕ → 𝓧) → ℝ≥0∞}
    (hE : IsCashHedged Pcal E) {D : Set (Measure 𝓧)} (hD : D.Countable) (hDQ : D ⊆ Qcal) :
    ∃ E', IsCashHedged Pcal E' ∧ (∀ Q ∈ Qcal, growthRate E Q ≤ growthRate E' Q) ∧
      ∀ Q ∈ D, bipolarRate Q Pcal ≤ growthRate E' Q := by
  obtain ⟨F, hF, hFD⟩ :=
    isAttainableProfile_bipolarRate_of_countable hP (fun Q hQm ↦ hQ Q (hDQ hQm)) hD
  obtain ⟨E', hcash, hle⟩ := exists_isCashHedged_forall_growthRate_le hP hQ
    (E := fun k ↦ if k = 0 then E else F) fun k ↦ by split_ifs <;> assumption
  exact ⟨E', hcash, fun Q hQm ↦ by simpa using hle Q hQm 0,
    fun Q hQm ↦ (hFD Q hQm).trans (by simpa using hle Q (hDQ hQm) 1)⟩

/-- **Uncountable deficits** [Ram26, Proposition 3.27 (ii)]: if `0 < Γ(Q) < ∞` on `𝒬` and `Γ` is
not attainable, every cash-hedged e-process has `g_E(Q) < Γ(Q)` at uncountably many `Q ∈ 𝒬`; if no
cash-hedged e-process has a positive rate at every alternative, every one has `g_E(Q) = 0` at
uncountably many `Q ∈ 𝒬`. -/
theorem proposition_3_27_ii {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal,
    IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (hΓ : ∀ Q ∈ Qcal, 0 < bipolarRate Q Pcal ∧ bipolarRate Q Pcal < ⊤) :
    (¬ IsAttainableProfile Pcal Qcal (fun Q ↦ bipolarRate Q Pcal) →
      ∀ E, IsCashHedged Pcal E → ¬ {Q ∈ Qcal | growthRate E Q < bipolarRate Q Pcal}.Countable) ∧
    ((¬ ∃ E, IsCashHedged Pcal E ∧ ∀ Q ∈ Qcal, 0 < growthRate E Q) →
      ∀ E, IsCashHedged Pcal E → ¬ {Q ∈ Qcal | growthRate E Q = 0}.Countable) := by
  refine ⟨fun hne E hE hD ↦ hne ?_, fun hne E hE hD ↦ hne ?_⟩
  · -- patch the deficits with an oracle process for the countable deficit set
    obtain ⟨E', hcash, hle, hD'⟩ :=
      exists_isCashHedged_growthRate_le_of_countable hP hQ hE hD (sep_subset _ _)
    refine ⟨E', hcash, fun Q hQm ↦ ?_⟩
    by_cases hlt : growthRate E Q < bipolarRate Q Pcal
    · exact hD' Q ⟨hQm, hlt⟩
    · exact (not_lt.1 hlt).trans (hle Q hQm)
  · obtain ⟨E', hcash, hle, hD'⟩ :=
      exists_isCashHedged_growthRate_le_of_countable hP hQ hE hD (sep_subset _ _)
    refine ⟨E', hcash, fun Q hQm ↦ ?_⟩
    have := hQ Q hQm
    by_cases h0 : growthRate E Q = 0
    · exact (hΓ Q hQm).1.trans_le (hD' Q ⟨hQm, h0⟩)
    · exact (lt_of_le_of_ne (hE.growthRate_nonneg Q) (Ne.symm h0)).trans_le (hle Q hQm)

/-- **Scalar optima** [Ram26, Proposition 3.27 (iii)]: if `0 < Γ(Q) < ∞` on `𝒬`, the best worst-case
relative rate `ρ* = sup_E inf_Q g_E(Q) / Γ(Q)` and the best worst-case additive deficit
`Δ* = inf_E sup_Q (Γ(Q) - g_E(Q))` over cash-hedged e-processes are attained [Ram26, (3.21)]; if
`Γ` is not attainable, `ρ* < 1`, `Δ* > 0`, and every rate profile `g_E` is weakly improved
everywhere and strictly somewhere by another cash-hedged e-process. -/
theorem proposition_3_27_iii {Pcal Qcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal,
    IsProbabilityMeasure P) (hQ : ∀ Q ∈ Qcal, IsProbabilityMeasure Q)
    (hΓ : ∀ Q ∈ Qcal, 0 < bipolarRate Q Pcal ∧ bipolarRate Q Pcal < ⊤) :
    (∃ E, IsCashHedged Pcal E ∧ ⨅ Q ∈ Qcal, growthRate E Q / bipolarRate Q Pcal =
      ⨆ E' ∈ {E' | IsCashHedged Pcal E'}, ⨅ Q ∈ Qcal, growthRate E' Q / bipolarRate Q Pcal) ∧
    (∃ E, IsCashHedged Pcal E ∧ ⨆ Q ∈ Qcal, (bipolarRate Q Pcal - growthRate E Q) =
      ⨅ E' ∈ {E' | IsCashHedged Pcal E'}, ⨆ Q ∈ Qcal, (bipolarRate Q Pcal - growthRate E' Q)) ∧
    (¬ IsAttainableProfile Pcal Qcal (fun Q ↦ bipolarRate Q Pcal) →
      (⨆ E' ∈ {E' | IsCashHedged Pcal E'}, ⨅ Q ∈ Qcal,
          growthRate E' Q / bipolarRate Q Pcal) < 1 ∧
        0 < ⨅ E' ∈ {E' | IsCashHedged Pcal E'}, ⨆ Q ∈ Qcal,
          (bipolarRate Q Pcal - growthRate E' Q) ∧
        ∀ E, IsCashHedged Pcal E → ∃ E', IsCashHedged Pcal E' ∧
          (∀ Q ∈ Qcal, growthRate E Q ≤ growthRate E' Q) ∧
          ∃ Q ∈ Qcal, growthRate E Q < growthRate E' Q) := by
  set H := {E' : ℕ → (ℕ → 𝓧) → ℝ≥0∞ | IsCashHedged Pcal E'}
  set ρ : (ℕ → (ℕ → 𝓧) → ℝ≥0∞) → EReal :=
    fun E ↦ ⨅ Q ∈ Qcal, growthRate E Q / bipolarRate Q Pcal
  set Δ : (ℕ → (ℕ → 𝓧) → ℝ≥0∞) → EReal :=
    fun E ↦ ⨆ Q ∈ Qcal, (bipolarRate Q Pcal - growthRate E Q)
  have hne : H.Nonempty := exists_isCashHedged hP
  -- the best relative rate is attained by a mixture of processes approaching it
  have hρ : ∃ E, IsCashHedged Pcal E ∧ ρ E = ⨆ E' ∈ H, ρ E' := by
    rw [← sSup_image]
    obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sSup (hne.image ρ) (OrderTop.bddAbove _)
    choose E hE hEu using huS
    obtain ⟨E', hcash, hle⟩ := exists_isCashHedged_forall_growthRate_le hP hQ hE
    refine ⟨E', hcash, le_antisymm (le_sSup ⟨E', hcash, rfl⟩) (le_of_tendsto' hu fun k ↦ ?_)⟩
    rw [← hEu k]
    exact iInf₂_mono fun Q hQm ↦
      EReal.div_le_div_right_of_nonneg (hΓ Q hQm).1.le (hle Q hQm k)
  have hΔ : ∃ E, IsCashHedged Pcal E ∧ Δ E = ⨅ E' ∈ H, Δ E' := by
    rw [← sInf_image]
    obtain ⟨u, -, hu, huS⟩ := exists_seq_tendsto_sInf (hne.image Δ) (OrderBot.bddBelow _)
    choose E hE hEu using huS
    obtain ⟨E', hcash, hle⟩ := exists_isCashHedged_forall_growthRate_le hP hQ hE
    refine ⟨E', hcash, le_antisymm (ge_of_tendsto' hu fun k ↦ ?_) (sInf_le ⟨E', hcash, rfl⟩)⟩
    rw [← hEu k]
    exact iSup₂_mono fun Q hQm ↦ EReal.sub_le_sub le_rfl (hle Q hQm k)
  refine ⟨hρ, hΔ, fun hna ↦ ⟨?_, ?_, fun E hE ↦ ?_⟩⟩
  · -- `ρ* = 1` would make the oracle profile attainable
    obtain ⟨E, hE, hEρ⟩ := hρ
    refine lt_of_not_ge fun h1 ↦ hna ⟨E, hE, fun Q hQm ↦ ?_⟩
    have h := (h1.trans_eq hEρ.symm).trans (biInf_le _ hQm)
    rw [EReal.le_div_iff_mul_le (hΓ Q hQm).1 (hΓ Q hQm).2.ne, one_mul] at h
    exact h
  · -- `Δ* = 0` would make the oracle profile attainable
    obtain ⟨E, hE, hEΔ⟩ := hΔ
    refine lt_of_not_ge fun h0 ↦ hna ⟨E, hE, fun Q hQm ↦ ?_⟩
    exact EReal.sub_nonpos.1 ((le_biSup _ hQm).trans (hEΔ.trans_le h0))
  · -- patch one deficit with an oracle process
    obtain ⟨Q₀, hQ₀, hlt⟩ : ∃ Q ∈ Qcal, growthRate E Q < bipolarRate Q Pcal := by
      by_contra! h
      exact hna ⟨E, hE, h⟩
    obtain ⟨E', hcash, hle, hD'⟩ := exists_isCashHedged_growthRate_le_of_countable hP hQ hE
      (countable_singleton Q₀) (singleton_subset_iff.2 hQ₀)
    exact ⟨E', hcash, hle, Q₀, hQ₀, hlt.trans_le (hD' Q₀ rfl)⟩

end Ramdas2026Complete
