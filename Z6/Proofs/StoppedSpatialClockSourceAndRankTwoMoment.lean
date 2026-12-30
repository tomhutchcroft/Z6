module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.TripleContactPairMoments

/-!
# The stopped spatial source law and rank-two moment

The untested profiles give the rank-two loss ratio. The finite cut gives the tested source bound
after substitution of its radial identity. At large ranges the stopped coupling is at most one, so
both estimates hold with the smaller exponent.
-/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter Classical Set Asymptotics ProbabilityTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open scoped DiscreteConvolution RealInnerProductSpace ContDiff Classical

set_option linter.unusedVariables false in
/-- Conditional on the untested adjacent profiles and loss estimate and the finite cut curvature
estimate. -/
theorem stopped_spatial_clock_source_and_rank_two_moment_of_inputs
    (h_stopped_adjacent_untested_spatial_cycle_profiles_and_loss :
      ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (spatialRanks : Finset ℕ) (hranks : ∀ R ∈ spatialRanks, 2 ≤ R) (Cboundary : ℝ) (rankMax : ℕ)
    (hMax : max 2700 (spatialRanks.sup id) ≤ rankMax) (hEven : Even rankMax)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryFixedRank Cboundary rankMax (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let ratio := (lossPSpatial L β).toReal / (cycleUnitU L β 2 * xiSqReal L β)
        0 < flowLambda L β ∧ 0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧
        lossPSpatial L β < ⊤ ∧ |ratio - 11 / 5| ≤ C * flowLambda L β ^ c ∧
        let ξ := corrLength L β
        0 < ξ ∧ ∀ (R : ℕ) [NeZero R] (hR : R ∈ spatialRanks),
          let i : Fin R := ⟨1, by have h := hranks R hR; omega⟩
          let profile := twoFrequencyCycleProfile R (hranks R hR)
          let test := phasedCycleSum L β R i
          0 < cycleUnitU L β R ∧ ContDiffAt ℝ 2 test 0 ∧ ContDiffAt ℝ 2 profile 0 ∧
          |spatialCycleCoeff L β R i + Laplacian.laplacian profile 0| ≤ C * flowLambda L β ^ c ∧
          (Even R → 2700 ≤ R → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
            ‖test (ξ⁻¹ • w) / (cycleUnitU L β R : ℂ) - (profile w : ℂ)‖ ≤
              C * flowLambda L β ^ c))
    (h_stopped_spatial_clock_source_finite_cut_curvature :
      ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let R := q + 4
        let kernel (m : ℕ) (z : ℝ) (r : ℝ) :=
          (r ^ (m - 2) + r ^ m) * clockRadialKernel z r
        let S (m : ℕ) (z : ℝ) := 2 * ∫ r, kernel m z r ∂clockRadialMeasure
        let sourceProfile (z : ℝ) (r : ℝ) := (r + r ^ 3) * clockRadialKernel z r
        0 < xiSqReal L β ∧ 0 < flowLambda L β ∧ 1 ≤ clockScale L β ∧
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          Integrable (sourceProfile z) clockRadialMeasure ∧
          Integrable (fun p : ℕ × ℕ × Site => ‖latticeEuclid p.2.2‖ ^ 2 * ‖test p.1‖)
            (F18.sourceLaw L β) ∧
          ContDiffAt ℝ 2 (clockPhasedSource L β test) 0 ∧
          (∀ i < R - 3, Integrable (kernel (3 + i) 0) clockRadialMeasure) ∧
          Integrable (kernel R z) clockRadialMeasure ∧
          let cut := (∑ i ∈ Finset.range (R - 3), (-z) ^ i * S (3 + i) 0) +
            (-z) ^ (R - 3) * S R z
          cut = (2 * ∫ r, sourceProfile z r ∂clockRadialMeasure) ∧
          ‖clockSpatialSource L β test - (cut : ℂ)‖ ≤ C * flowLambda L β ^ c)
    (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let ratio := (lossPSpatial L β).toReal / (cycleUnitU L β 2 * xiSqReal L β)
        0 < flowLambda L β ∧ 0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧
        lossPSpatial L β < ⊤ ∧ |ratio - 11 / 5| ≤ C * flowLambda L β ^ c ∧
        let sourceProfile (z : ℝ) (r : ℝ) := (r + r ^ 3) * clockRadialKernel z r
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          Integrable (sourceProfile z) clockRadialMeasure ∧
          Integrable (fun p : ℕ × ℕ × Site => ‖latticeEuclid p.2.2‖ ^ 2 * ‖test p.1‖)
            (F18.sourceLaw L β) ∧
          ContDiffAt ℝ 2 (clockPhasedSource L β test) 0 ∧
          ‖clockSpatialSource L β test - ((2 * ∫ r, sourceProfile z r ∂clockRadialMeasure : ℝ) : ℂ)‖ ≤
            C * flowLambda L β ^ c := by
  intro M_B
  have hRank : max 2700 (({2} : Finset ℕ).sup id) ≤ clockMaxRank q := by
    have hlarge := hq.2.1
    simp only [Finset.sup_singleton, id_eq, clockMaxRank]
    omega
  have hEven : Even (clockMaxRank q) := by
    obtain ⟨k, hk⟩ := hq.1
    exact ⟨3 * k + 4, by unfold clockMaxRank; omega⟩
  obtain ⟨τP, hτP, hP⟩ :=
    h_stopped_adjacent_untested_spatial_cycle_profiles_and_loss Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
      {2} (by simp) Cboundary (clockMaxRank q) hRank hEven
      rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨τS, hτS, hS⟩ :=
    h_stopped_spatial_clock_source_finite_cut_curvature Cb CopAbs δ c₀ Ce K K' hδ hc₀ hc₀₁
      Cboundary q hq rowLoss rowDecay rowWindow rowPower rowWidth M_B
  refine ⟨min τP τS, lt_min hτP hτS, ?_⟩
  intro τe hτ hτle earlyCut earlyErr Cfixed
  obtain ⟨cP, hcP, hP'⟩ := hP τe hτ (le_min_iff.mp hτle).1 earlyCut earlyErr Cfixed
  obtain ⟨cS, hcS, hS'⟩ := hS τe hτ (le_min_iff.mp hτle).2 earlyCut earlyErr Cfixed
  refine ⟨min cP cS, lt_min hcP hcS, ?_⟩
  intro Klook rContact rMoment rTail Re ae radius threshold cut CI Cweak Cop Cprofile Cmark
    Cform Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv profileOrder hProfileOrder
  obtain ⟨CP, hCP, LP, hLP, hLoss⟩ :=
    hP' Klook profileOrder rContact rMoment rTail Re ae radius threshold cut CI Cweak Cop
      Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv hProfileOrder
  obtain ⟨CS, hCS, LS, _, hSource⟩ :=
    hS' Klook rContact rMoment rTail Re ae radius threshold cut CI Cweak Cop Cprofile Cmark
      Cform Ccut Cpair Ctail Cpiv Csrc Ctrace Csplit Cenv profileOrder hProfileOrder
  refine ⟨max CP CS, hCP.trans_le (le_max_left _ _), max (max LP LS) ⌈c₀⁻¹⌉₊, by omega, ?_⟩
  intro L hL T hEntry hStop hVar hPos hFixed β hβ hs ht
  obtain ⟨hlam, hU, hξ, hfin, hratio, _⟩ :=
    hLoss L (by omega) T hEntry hStop hFixed β hβ hs ht
  obtain ⟨_, _, _, htest⟩ :=
    hSource L (by omega) T hEntry hStop hVar hPos hFixed β hβ hs ht
  have hlam1 := (Auxiliary242.lambda_le_one (by omega) (by omega) hEntry.1 hβ hs ht).2
  refine ⟨hlam, hU, hξ, hfin, hratio.trans ?_, fun z hz => ?_⟩
  · exact mul_le_mul (le_max_left _ _)
      (Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (min_le_left _ _))
      (Real.rpow_nonneg hlam.le _) (hCS.le.trans (le_max_right _ _))
  · obtain ⟨hprofile, hint, hdiff, _, _, hcut, herr⟩ := htest z hz
    rw [hcut] at herr
    refine ⟨hprofile, hint, hdiff, herr.trans ?_⟩
    exact mul_le_mul (le_max_right _ _)
      (Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (min_le_right _ _))
      (Real.rpow_nonneg hlam.le _) (hCP.le.trans (le_max_left _ _))

end Z6
