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

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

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
  sorry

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
  sorry

end Ramdas2026Complete
