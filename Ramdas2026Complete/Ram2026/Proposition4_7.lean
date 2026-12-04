/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import Ramdas2026Complete.Ram2026.Defs
public import Ramdas2026Complete.ForLMLExplore.EValues.InformationBound.AlarmTime

/-!
# A finite-scale information lower bound

[Ram26, Proposition 4.7]: an alarm with fixed-time false-alarm bounds at scale `γ` and finite mean
`μ` under `Q^∞` has `Γ(Q) μ + H_geom(μ) ≥ log γ`; hence `J_Q(T_γ) / log γ` has `liminf ≥ 1 / Γ(Q)`
for every family with these bounds. Alarms with auxiliary randomization are not covered.

Both statements are the library forms of `ForLMLExplore/EValues/InformationBound/AlarmTime.lean`,
specialized to alarm times: the fixed-horizon bounds of [Ram26] are asked for `n ≥ 1` only, and an
alarm time is at least `1`, so that `P^∞(T ≤ 0) = 0`. The proof there is not that of [Ram26]: it
applies the Wald inequality at the bipolar rate to the e-variable `γ (1 - ρ) / ρ · ρ ^ T` at `T`,
instead of restarting the alarm and applying the law of large numbers. For the asymptotic form, the
robust Lorden delay is at least the expected alarm time under `Q^∞` (a change at the first
observation, `Ramdas2026Complete.lintegral_le_lordenDelay`).

The proofs use `γ ≥ 1` only through `γ > 0`, and `proposition_4_7_asymptotic` does not use
`Γ(Q) > 0`: for `Γ(Q) = 0` the bound says that `J_Q(T_γ) / log γ → ∞`.

## Main statements

* `Ramdas2026Complete.proposition_4_7`: [Ram26, Proposition 4.7], the finite-scale bounds
  (4.23) and (4.24).
* `Ramdas2026Complete.proposition_4_7_asymptotic`: [Ram26, Proposition 4.7], the sharp lower
  bound (4.25).
* `Ramdas2026Complete.lintegral_le_lordenDelay`: [Ram26, proof of Proposition 4.7], the robust
  Lorden delay is at least the expected alarm time under `Q^∞`.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal

namespace Ramdas2026Complete

variable {𝓧 : Type*} [MeasurableSpace 𝓧]

/-- **The Lorden delay bounds the expected alarm time** [Ram26, proof of Proposition 4.7]: for a
nonempty null, the robust Lorden delay `J_Q(T)` is at least `𝔼_{Q^∞} T`, its term for a change at
the first observation (`ν = 1`, no pre-change observation). -/
lemma lintegral_le_lordenDelay {Pcal : Set (Measure 𝓧)} {P : Measure 𝓧} (hP : P ∈ Pcal)
    (Q : Measure 𝓧) (T : (ℕ → 𝓧) → WithTop ℕ) :
    ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≤ lordenDelay Pcal Q T := by
  refine le_iSup₂_of_le P hP (le_iSup_of_le 0 ?_)
  have h : (fun x : Fin 0 → 𝓧 ↦ ∫⁻ y, (ENat.toENNReal (T (appendSeq x y)) - ((0 : ℕ) : ℝ≥0∞))
      ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) =
      fun _ ↦ ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) := by
    funext x
    have hx : ∀ y : ℕ → 𝓧, appendSeq x y = y := fun y ↦ by
      funext n
      simp [appendSeq]
    simp [hx]
  rw [h, Measure.pi_of_empty, essSup_const']

/-- The fixed-horizon bounds of an alarm time hold at `n = 0` too, since an alarm time is at
least `1`. -/
lemma measure_le_div_of_isAlarmTime {Pcal : Set (Measure 𝓧)} {γ : ℝ}
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsAlarmTime T)
    (hfix : ∀ n : ℕ, 1 ≤ n → ∀ P ∈ Pcal,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ) :
    ∀ P ∈ Pcal, ∀ n : ℕ,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ := by
  intro P hP n
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have h : {ω | T ω ≤ ((0 : ℕ) : WithTop ℕ)} = ∅ :=
      Set.eq_empty_of_forall_notMem fun ω hω ↦
        (zero_lt_one.trans_le (hT.2 ω)).not_ge (by exact_mod_cast hω)
    rw [h, measure_empty]
    exact zero_le
  · exact hfix n hn P hP

/-- **A finite-scale information lower bound** [Ram26, Proposition 4.7, (4.23), (4.24)]: for
`γ ≥ 1` and an alarm `T` with `P^∞(T ≤ n) ≤ n / γ` for every `P ∈ 𝒫` and `n ≥ 1`, and `Q` with
`μ = 𝔼_{Q^∞} T < ∞` and `Γ(Q) < ∞`,
`Γ(Q) μ + μ log μ - (μ - 1) log (μ - 1) ≥ log γ`, and in particular `Γ(Q) μ + log μ + 1 ≥ log γ`. -/
theorem proposition_4_7 {Pcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal, IsProbabilityMeasure P)
    {γ : ℝ} (hγ : 1 ≤ γ)
    {T : (ℕ → 𝓧) → WithTop ℕ} (hT : IsAlarmTime T)
    (hfix : ∀ n : ℕ, 1 ≤ n → ∀ P ∈ Pcal,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T ω ≤ n} ≤ n / ENNReal.ofReal γ)
    {Q : Measure 𝓧} [IsProbabilityMeasure Q]
    (hμ : ∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q) ≠ ⊤)
        (hΓ : bipolarRate Q Pcal ≠ ⊤) :
    Real.log γ ≤ (bipolarRate Q Pcal).toReal * (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi
        (fun _ : ℕ ↦ Q)).toReal +
      ((∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal *
          Real.log (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal -
        ((∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal - 1) *
          Real.log ((∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal - 1)) ∧
    Real.log γ ≤ (bipolarRate Q Pcal).toReal * (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi
        (fun _ : ℕ ↦ Q)).toReal +
      Real.log (∫⁻ ω, ENat.toENNReal (T ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)).toReal + 1 :=
  have hfix' := measure_le_div_of_isAlarmTime hT hfix
  ⟨log_le_mul_add_mul_log_sub_of_measure_le_div Q hP (by linarith) hT.1 (ae_of_all _ hT.2) hfix'
      hμ hΓ,
    log_le_mul_add_log_add_one_of_measure_le_div Q hP (by linarith) hT.1 (ae_of_all _ hT.2)
      hfix' hμ hΓ⟩

/-- **The sharp detection lower bound** [Ram26, Proposition 4.7, (4.25)]: every family with
`P^∞(T_γ ≤ n) ≤ n / γ` for every `P ∈ 𝒫`, `n ≥ 1` and `γ ≥ 1` has
`liminf_{γ → ∞} J_Q(T_γ) / log γ ≥ 1 / Γ(Q)` when `0 < Γ(Q) < ∞`. -/
theorem proposition_4_7_asymptotic {Pcal : Set (Measure 𝓧)} (hP : ∀ P ∈ Pcal,
    IsProbabilityMeasure P)
    {T : ℝ → (ℕ → 𝓧) → WithTop ℕ} (hT : ∀ γ : ℝ, 1 ≤ γ → IsAlarmTime (T γ))
    (hfix : ∀ γ : ℝ, 1 ≤ γ → ∀ n : ℕ, 1 ≤ n → ∀ P ∈ Pcal,
      Measure.infinitePi (fun _ : ℕ ↦ P) {ω | T γ ω ≤ n} ≤ n / ENNReal.ofReal γ)
    {Q : Measure 𝓧} [IsProbabilityMeasure Q] (hΓ0 : 0 < bipolarRate Q Pcal)
    (hΓ : bipolarRate Q Pcal < ⊤) :
    (bipolarRate Q Pcal).toENNReal⁻¹ ≤
      liminf (fun γ : ℝ ↦ lordenDelay Pcal Q (T γ) / ENNReal.ofReal (Real.log γ)) atTop := by
  -- the null is nonempty, since the bipolar rate of the empty null is `⊤`
  obtain ⟨P₀, hP₀⟩ : Pcal.Nonempty := by
    rw [← Set.ne_empty_iff_nonempty]
    rintro rfl
    exact hΓ.ne (bipolarRate_empty Q)
  calc (bipolarRate Q Pcal).toENNReal⁻¹
  _ ≤ liminf (fun γ : ℝ ↦ (∫⁻ ω, ENat.toENNReal (T γ ω) ∂Measure.infinitePi (fun _ : ℕ ↦ Q)) /
        ENNReal.ofReal (Real.log γ)) atTop :=
    inv_toENNReal_bipolarRate_le_liminf_lintegral_div_log_of_measure_le_div Q hP
      (fun γ hγ ↦ (hT γ hγ).1) (fun γ hγ ↦ ae_of_all _ (hT γ hγ).2)
      (fun γ hγ ↦ measure_le_div_of_isAlarmTime (hT γ hγ) (hfix γ hγ)) hΓ.ne
  _ ≤ liminf (fun γ : ℝ ↦ lordenDelay Pcal Q (T γ) / ENNReal.ofReal (Real.log γ)) atTop :=
    liminf_le_liminf (Eventually.of_forall fun γ ↦
      ENNReal.div_le_div_right (lintegral_le_lordenDelay hP₀ Q (T γ)) _)

end Ramdas2026Complete
