/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs

/-!
# Rate profiles, deficits and scalar optima

[Ram26, Proposition 3.27]: the attainable lower rate profiles are those dominated by countably many
bounded block bets, and they are closed under countable suprema; when the oracle profile `Γ` is not
attainable, every cash-hedged e-process misses it at uncountably many alternatives, the best
relative and additive worst-case rates are attained and strictly worse than the oracle's, and no
rate profile is undominated. The uncountability statements of (iii) at the levels `ρ ∈ (ρ*, 1]`
and `d ∈ [0, Δ*)` are not formalized.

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
  sorry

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
