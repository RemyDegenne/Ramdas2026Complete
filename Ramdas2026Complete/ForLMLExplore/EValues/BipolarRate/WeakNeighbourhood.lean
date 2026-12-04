/-
Copyright (c) 2026 Remy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Remy Degenne
-/
module

public import LMLExplore.EValues.KLInf
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

/-!
# Weak neighbourhoods on which the KL projection stays large

Let `S` be a set of measures on a topological space `𝓧` whose σ-algebra contains the open sets. If
the KL projection `R ↦ klInf R S` is lower semicontinuous at `Q` for the topology of weak
convergence of probability measures (`MeasureTheory.ProbabilityMeasure`), then for every `c` below
`klInf Q S`, some finitely many bounded continuous functions `f i` and some `ε > 0` are such that
every probability measure `R` whose integrals of the `f i` are within `ε` of those of `Q` has
`klInf R S > c`. These boxes are the convex weak neighbourhoods of [Ram26, proof of Proposition
3.25 (b)], on which Sanov-type bounds control the null probability of the empirical averages.

## Main statements

* `ProbabilityTheory.exists_forall_lt_klInf_of_lowerSemicontinuousAt`: a box of finitely many
  bounded continuous functions around `Q` on which the KL projection exceeds `c`.

## Implementation notes

The proof is the argument of LMLExplore's
`ProbabilityTheory.bipolarRate_eq_klInf_of_lowerSemicontinuousAt`, by contradiction: if every
finite set `F` of bounded continuous functions and every tolerance `1 / (n + 1)` admitted a
probability measure close to `Q` on `F` with KL projection at most `c`, these measures, indexed by
the pairs `(F, n)`, would converge weakly to `Q`. A port can state this lemma in
`LMLExplore/EValues/BipolarRate/WeakSemicontinuity.lean` and derive the existing theorem from it.

## References

* [Ram26] A. Ramdas, *A complete characterization of sequential testability and change
  detectability in i.i.d. models*, arXiv:2609.05752v2.
-/

public section

open MeasureTheory Filter
open scoped Topology BoundedContinuousFunction

namespace ProbabilityTheory

variable {𝓧 : Type*} [TopologicalSpace 𝓧] {m𝓧 : MeasurableSpace 𝓧}

/-- **A weak box on which the KL projection stays large** [Ram26, proof of Proposition 3.25 (b)].
If `R ↦ klInf R S` is lower semicontinuous at `Q` for the weak topology and `c < klInf Q S`, there
are finitely many bounded continuous functions `f i` and `ε > 0` such that every probability measure
`R` with `|∫ f i ∂R - ∫ f i ∂Q| ≤ ε` for every `i` has `c < klInf R S`. -/
lemma exists_forall_lt_klInf_of_lowerSemicontinuousAt [OpensMeasurableSpace 𝓧]
    {Q : ProbabilityMeasure 𝓧} {S : Set (Measure 𝓧)}
    (h : LowerSemicontinuousAt (fun R : ProbabilityMeasure 𝓧 ↦ klInf (R : Measure 𝓧) S) Q)
    {c : EReal} (hc : c < klInf (Q : Measure 𝓧) S) :
    ∃ (k : ℕ) (f : Fin k → 𝓧 →ᵇ ℝ) (ε : ℝ), 0 < ε ∧ ∀ R : ProbabilityMeasure 𝓧,
      (∀ i, |∫ x, f i x ∂(R : Measure 𝓧) - ∫ x, f i x ∂(Q : Measure 𝓧)| ≤ ε) →
        c < klInf (R : Measure 𝓧) S := by
  classical
  by_contra! hcon
  -- every finite set `F` and every tolerance `1 / (n + 1)` admit a law close to `Q` on `F` at
  -- KL projection at most `c`
  have key (F : Finset (𝓧 →ᵇ ℝ)) (n : ℕ) : ∃ R : ProbabilityMeasure 𝓧,
      (∀ g ∈ F, |∫ x, g x ∂(R : Measure 𝓧) - ∫ x, g x ∂(Q : Measure 𝓧)| ≤ 1 / (n + 1)) ∧
        klInf (R : Measure 𝓧) S ≤ c := by
    obtain ⟨R, hclose, hle⟩ := hcon F.card (fun i ↦ F.equivFin.symm i) (1 / (n + 1))
      Nat.one_div_pos_of_nat
    exact ⟨R, fun g hg ↦ by simpa using hclose (F.equivFin ⟨g, hg⟩), hle⟩
  choose R hRclose hRle using key
  have htend : Tendsto (fun p : Finset (𝓧 →ᵇ ℝ) × ℕ ↦ R p.1 p.2) atTop (𝓝 Q) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.2 fun g ↦
      Metric.tendsto_nhds.2 fun ε hε ↦ ?_
    obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
    filter_upwards [eventually_ge_atTop (({g}, N) : Finset (𝓧 →ᵇ ℝ) × ℕ)] with p hp
    refine (hRclose p.1 p.2 g (Finset.singleton_subset_iff.1 hp.1)).trans_lt (lt_of_le_of_lt ?_ hN)
    gcongr
    exact_mod_cast hp.2
  obtain ⟨p, hp⟩ := (htend.eventually (h c hc)).exists
  exact (hRle p.1 p.2).not_gt hp

end ProbabilityTheory
