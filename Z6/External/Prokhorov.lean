/-
Parts of this file are adapted, with changes, from:
* PercLib/Probability/ProkhorovSubsequence.lean
  Copyright (c) 2026 PercLib contributors. Apache License 2.0.
  That file is ported from PaperLib (google-deepmind/formal-papers), Apache License 2.0,
  PaperLib/Probability/FunctionalLimit/ContinuousMapping.lean.
See NOTICE.
-/
module

public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Z6.External.RandomMeasure
public import Mathlib.Topology.Metrizable.Basic
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Borel
public import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Separable
import TauCeti.MeasureTheory.Measure.Prokhorov
import PercLib.Probability.RandomMeasure.MethodOfMoments

/-!
# Prokhorov's theorem

(i) On a separable metrizable Borel space `E` (in particular `EuclideanSpace ℝ (Fin 6)`), a tight
family of finite measures with bounded total masses has compact closure in the weak topology and
every sequence in it has a weakly convergent subsequence.

(ii) On a separable metrizable Borel space `X`, a tight sequence of laws on `X` (probability
measures) has a weakly convergent subsequence. This is applied to `X` the space of probability
measures on `EuclideanSpace ℝ (Fin 6)` and to `X` the space of finite measures on it, which is
metrizable and separable.

Both are wrappers of Mathlib and TauCeti.
-/

public section

open MeasureTheory Filter Topology Set TopologicalSpace
open scoped NNReal ENNReal

namespace Z6

namespace Prokhorov

/-- **Prokhorov (i), form with exhaustion by compact sets.** Finite measures of mass at most `C` and
mass at most `u j` outside the compact set `K j`, with `u j → 0`, form a relatively compact set in
the weak topology. -/
theorem isCompact_closure_mass_le_compl_le
    {E : Type*} [TopologicalSpace E] [T2Space E] [MeasurableSpace E] [BorelSpace E]
    (C : ℝ≥0) {K : ℕ → Set E} {u : ℕ → ℝ≥0}
    (hK : ∀ j, IsCompact (K j)) (hu : Tendsto u atTop (𝓝 0)) :
    IsCompact (closure {μ : FiniteMeasure E |
      μ.mass ≤ C ∧ ∀ j, (μ : Measure E) (K j)ᶜ ≤ (u j : ℝ≥0∞)}) :=
  PercLib.Probability.RandomMeasure.isCompact_closure_mass_le_compl_le C hK hu

/-- **Prokhorov (ii).** A tight sequence of laws on a separable metrizable Borel space `X` has a
weakly convergent subsequence, with limit a probability measure. -/
theorem exists_subseq_tendsto_of_isTightMeasureSet
    {X : Type*} [TopologicalSpace X] [PseudoMetrizableSpace X] [SeparableSpace X]
    [MeasurableSpace X] [BorelSpace X] [T2Space X]
    {Q : ℕ → ProbabilityMeasure X}
    (hTight : IsTightMeasureSet (range fun n => (Q n : Measure X))) :
    ∃ (φ : ℕ → ℕ) (P : ProbabilityMeasure X), StrictMono φ ∧ Tendsto (Q ∘ φ) atTop (𝓝 P) := by
  have hcomp : IsCompact (closure (range Q)) := by
    apply isCompact_closure_of_isTightMeasureSet
    refine hTight.subset ?_
    rintro - ⟨ν, ⟨n, rfl⟩, rfl⟩
    exact ⟨n, rfl⟩
  obtain ⟨P, -, φ, hφ, hlim⟩ :=
    hcomp.tendsto_subseq fun k ↦ subset_closure (mem_range_self k)
  exact ⟨φ, P, hφ, hlim⟩

section Carriers

variable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E] [SecondCountableTopology E]
  [MeasurableSpace E] [BorelSpace E]

/-- **Prokhorov (ii) on the space of finite measures**: a tight sequence of laws of random finite
measures on `E` has a weakly convergent subsequence. -/
theorem exists_subseq_tendsto_finiteMeasure
    {Q : ℕ → ProbabilityMeasure (FiniteMeasure E)}
    (hTight : IsTightMeasureSet (range fun n => (Q n : Measure (FiniteMeasure E)))) :
    ∃ (φ : ℕ → ℕ) (P : ProbabilityMeasure (FiniteMeasure E)),
      StrictMono φ ∧ Tendsto (Q ∘ φ) atTop (𝓝 P) := by
  exact exists_subseq_tendsto_of_isTightMeasureSet hTight

end Carriers

end Prokhorov

end Z6
