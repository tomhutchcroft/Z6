module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.ContinuationFiniteCatalogueChoiceOrderAux
import Z6.Proofs.ContinuationFiniteCatalogueChoiceOrderAux2
import Z6.Foundations.Rerooting
import Z6.Proofs.ClockFilteredExteriorVolumeAndDisplacement
import Z6.Proofs.StoppedOneLoopCoefficientsAndForcings
import Z6.Evolution.StoppedScalarRatios
import Z6.Assembly.LambdaFlow
import Z6.Evolution.StoppedHistoryAvailability
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Assembly.ChiBijection
import Z6.Evolution.StoppedHistoryComparisons
import Z6.Evolution.StoppedPositiveLossBounds
import Z6.Assembly.GForcingIdentity
import Z6.Assembly.DeficitPositivity
import Z6.Assembly.MomentGenerator
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Evolution.StoppedRangeSmallness
import Z6.Evolution.SwitchingLemma
import Z6.Assembly.TwoPointDerivPivotal
import Z6.Evolution.StoppedScaleWindow
import Z6.Assembly.ExplorationScore
import Z6.Proofs.SigmaTransformEqRayleigh
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.Generator
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.PhiTimeDerivativeRayleigh
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Foundations.ClusterConditioning
import Z6.Evolution.FutureVolumeSemigroupMean
import Z6.Evolution.FutureVolumeSprinkling
import Z6.Assembly.FlowGFlowVBounds
import Z6.Evolution.FutureVolumeErrorNorms
import Z6.Evolution.FutureFourierMarkTransport
import Z6.Assembly.PhiBounds
import Z6.Evolution.FutureVolumeTransport
import Z6.Evolution.FutureWiredSeedTupleDomination
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.FutureSeedPairMassError
import Z6.Evolution.FutureWiredSeedPairComparison
import Z6.Evolution.StoppedFutureVolumeMarks
import Z6.Evolution.FutureVolumePairMomentUpper
import Z6.Evolution.StoppedTreeNormalizedVolumeBound
import Z6.Evolution.FutureSeedVolumeMomentBound
import Z6.Evolution.FutureSeedMomentRemainderPairs
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Evolution.StoppedPairVolumeMomentBounds
import Z6.Evolution.NormalizedVolumeMomentEvolution
import Z6.Evolution.StoppedCrudeVolumeMomentInduction
import Z6.Evolution.MarkedAttachmentMeans
import Z6.Assembly.SpatialMassIdentities
import Z6.Evolution.StoppedLowNormalizedVolumeMoments
import Z6.Proofs.StoppedSingleFutureVolumeMarkEvolution
import Z6.Proofs.SpatialMomentFlow
import Z6.Spatial.RangeLeCorrlengthHistory
import Z6.Spatial.CrudeSpatialWindowTransport
import Z6.Proofs.CrudeSpatialThreeTerm
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Spatial.CrudeSpatialSigmaRecursion
import Z6.Evolution.StoppedRefinedPairVolumeMomentBound

/-!
# Choosing the finite catalogue for continuation

The bridge estimate is `h_clock_stopped_bridge_discrepancy_lower_bound`; the spatial cycle rates
come from `h_fixed_rank_spatial_cycle_laws`.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped BigOperators ComplexConjugate Pointwise

namespace Z6

private theorem aux14_momentSuppliers :
    ((fun {P Q R S T U V W : Prop} (_ : P → Q → R → S → T → U → V → W) => W)
      @stopped_single_future_volume_mark_evolution_of_inputs.{0}) ∧
    ((fun {P Q : Prop} (_ : P → Q) => P) @crude_spatial_sigma_recursion_of_inputs) := by
  have h_future_volume_terminal_derivative := Auxiliary1098.terminalDerivative
  have ratios := stopped_scalar_ratios_of_inputs @lambda_flow
  have avail := stopped_history_availability_of_inputs stopped_reciprocal_coupling stopped_growth_lower_bound @chi_bijection
  have compare := stopped_history_comparisons_of_inputs stopped_reciprocal_coupling ratios
  have losses := stopped_positive_loss_bounds_of_inputs @g_forcing_identity @deficit_positivity @moment_generator @exterior_deletion_loss_nonneg
  have small := stopped_range_smallness_of_inputs stopped_growth_lower_bound
    stopped_reciprocal_coupling avail (@switching_lemma_of_inputs @twoPoint_deriv_pivotal)
  have window := stopped_scale_window_of_inputs stopped_reciprocal_coupling ratios
    stopped_growth_lower_bound @exploration_score compare avail losses small
  have sig := @sigma_transform_eq_rayleigh_of_inputs @contactOperator_self_adjoint @fourier_mark_norm
    @merger_generator_deriv.{0} box_truncation @subcritical_uniform_integrability
  have phiDer := @phi_time_derivative_rayleigh_of_inputs @fourier_mark_norm @sig box_truncation @subcritical_uniform_integrability
  have ext := @future_volume_exterior_formula_of_inputs cluster_conditioning_indep @chi_bijection
  have semi := @future_volume_semigroup_mean_of_inputs @merger_generator_deriv.{0} cluster_conditioning_indep @chi_bijection
  have spr := @future_volume_sprinkling_of_inputs @chi_bijection @flowG_flowV_bounds
  have norm := @future_volume_error_norms_of_inputs h_future_volume_terminal_derivative @semi @spr @moment_generator
  have tr := @future_fourier_mark_transport_of_inputs h_future_volume_terminal_derivative @phiDer @semi @phi_bounds
  have transport := @future_volume_transport_of_inputs @semi @spr h_future_volume_terminal_derivative @norm @tr
  have tuples := @future_wired_seed_tuple_domination_of_inputs cluster_conditioning_indep @ext @spr
  have mass := @future_distinct_seed_mean_mass_of_inputs @moment_generator
  have pairErr := @future_seed_pair_mass_error_of_inputs @tuples @mass @transport @moment_generator window
  have pair := @future_wired_seed_pair_comparison_of_inputs @tuples @mass @pairErr
  have marks := @stopped_future_volume_marks_of_inputs window @transport; have upper := @future_volume_pair_moment_upper_of_inputs @pair @marks
  have tree := @stopped_tree_normalized_volume_bound_of_inputs @exploration_score window
  have seed := @future_seed_volume_moment_bound_of_inputs @ext @spr window @tree
  have rem := @future_seed_moment_remainder_pairs_of_inputs @seed @first_second_attach_rate_bounds @moment_generator window
  have pairBd := @stopped_pair_volume_moment_bounds_of_inputs @upper @seed @rem @transport window
  have evol := @normalized_volume_moment_evolution_of_inputs @moment_generator
  have crude := @stopped_crude_volume_moment_induction_of_inputs @evol @pairBd window
  have means := @marked_attachment_means_of_inputs @moment_generator cluster_conditioning_indep @spatial_mass_identities
  have lowVol := @stopped_low_normalized_volume_moments_of_inputs @evol @first_second_attach_rate_bounds window @means @moment_generator @crude
  have single := stopped_single_future_volume_mark_evolution_of_inputs.{0}
    @merger_generator_deriv @transport @lowVol window @marks @box_truncation @subcritical_uniform_integrability
  have flow := @spatial_moment_flow_of_inputs box_truncation @subcritical_uniform_integrability
  have range := @range_le_corrLength_history_of_inputs @flow window
  have trans := @crude_spatial_window_transport_of_inputs window @moment_generator @transport
  exact ⟨single, @crude_spatial_three_term_of_inputs @pair @trans @range
    @entry_pivotal_pointwise_inequalities⟩

set_option linter.unusedVariables false in
theorem continuation_finite_catalogue_choice_order_of_inputs_v3
    (h_entry_history_sigma_fourth_moment : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ),
    ∃ Cσ : ℝ, ∀ (L : ℕ) (T : ℝ), EntryHistory L δ M c₀ K K' T → EntrySigmaFourthMoment Cσ L)
    (h_stopped_one_loop_coefficients_and_forcings : ∀ (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ M c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ ε > (0 : ℝ), ∃ N : ℕ, 2701 ≤ N ∧ Odd N ∧
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
      EntryStrictVariance Cvar L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        (
          let U := cycleUnitU L β 2
          let ζ := zetaReal L β
          let P := (lossP L β).toReal
          let Q := lossQ L β
          let P₂ := (lossP2 L β).toReal
          let A := markedPathDeficit L β 1 0
          let H₂ := secondMomentPathDeficit L β 1
          let r₂ := fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z
          lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧ Summable r₂ ∧
          ContDiffAt ℝ 2 (phasedCycleSum L β 2 1) 0 ∧
          ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0 ∧
          |P / U - 1| + |Q / U - 1| + |P₂ / (U * ζ) - 3 / 2| +
            |A / (U * ζ) - 1 / 4| + |H₂ / (U * ζ) - 3 / 2| < ε ∧
          |spatialCycleCoeff L β 2 1 - 11 / 5| + |spatialPathDeficitCoeff L β 1 - 43 / 20| < ε ∧
          |(P + 2 * Q) / U - 3| < ε ∧
          |(3 * P₂ + 6 * (A + H₂)) / (U * ζ) - 15| < ε ∧
          |(∑' z, r₂ z) / (U * xiSqReal L β) - 13 / 2| < ε
        ) ∧
        (
          let lam := flowLambda L β
          let G := flowG L β
          let χ := chiReal L β
          let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
          let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
          let V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
          let S := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
            (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
          (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
          DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
          (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
          DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
          |gRate L β + 3 * lam| < ε * lam ∧
          |V + 15 * lam| < ε * lam ∧
          |S + (13 / 2) * lam| < ε * lam
        ))
    (h_finite_decorated_cycle_catalogue_bounds : ∀ (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ γ₀ > (0 : ℝ), γ₀ ≤ γstar ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        ∀ (k : ℕ) (hk : k ∈ ranks),
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by exact Nat.mul_pos two_pos (by have := hranks k hk; omega)⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
        let one : LabelledTest g a := fun _ _ _ _ => 1
        let small : LabelledTest g a :=
          fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
        exposureG L β g root a small ≤ C * lam ^ c ∧
        exposureIe L β g root a small ≤ C * lam ^ c ∧
        identificationError L β g root a γ ≤ C * lam ^ c ∧
        boundaryError L β g root a γ ≤ C * lam ^ c ∧
        deletionError L β g root a γ ≤ C * lam ^ c ∧
        exposureIe L β g root a one - C * lam ^ c ≤ exposureG L β g root a one ∧
        ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
          (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
          (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * k) (finRotate (2 * k) (testPos i))) →
        ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
        ∀ b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) →
            ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞,
          (∀ ℓ v, b ℓ v ≤ 1) →
        let test : LabelledTest g a := fun η _ ℓ v =>
          b ℓ v * F (fun j => pivotalDist (η (testPos j))
            (ℓ ((finRotate (2 * k)).symm (testPos j))).2 (ℓ (testPos j)).1)
        exposureG L β g root a test ≤ exposureIe L β g root a test + C * lam ^ c)
    (h_clock_stopped_scale_consequences : ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
      ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let dlam := timeDeriv L (flowLambda L) β
          DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
          0 < lam ∧ 0 < clockScale L β ∧
          0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
          10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
          cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
          (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
            C_A * lam ^ A)
    (h_clock_coupled_integrated_discrepancy_bound : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (Cboundary ℓ₀ : ℝ)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let ℓ := F18.weightedTimeIntegral L s t (fun _ => 1)
        ℓ ≤ ℓ₀ →
        IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
        IntervalIntegrable (fun b => weight b * clockDiscrepancyH L b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
        IntervalIntegrable (fun b => weight b * clockDiscrepancyD L b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
        ∀ m ≥ 3 * q + 10,
          |clockIntegralD L s t| ≤ C / (m : ℝ) * |clockIntegralH L s t| +
            C * ℓ / (m : ℝ) ^ (3 / 2 : ℝ) + clockAdmissibleError E m (flowLambda L βs))
    (h_clock_sublinear_filter_order_summability : ∀ (a : ℝ) (ha : 2 / 3 < a) (ha₁ : a < 1),
    ∃ C_a > (0 : ℝ), ∀ mBase : ℕ, 1 ≤ mBase →
      let m (j : ℕ) := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
      (⨆ j, (m j : ℝ)⁻¹) ≤ (mBase : ℝ)⁻¹ ∧
      Summable (fun j => (m j : ℝ) ^ (-3 / 2 : ℝ)) ∧
      (∑' j, (m j : ℝ) ^ (-3 / 2 : ℝ)) ≤ C_a * (mBase : ℝ) ^ (-3 / 2 : ℝ) ∧
      Summable (fun j => (m j : ℝ) ^ (-2 : ℝ)) ∧
      (∑' j, (m j : ℝ) ^ (-2 : ℝ)) ≤ C_a * (mBase : ℝ) ^ (-2 : ℝ) ∧
      ∀ terms : List ClockErrorTerm,
        (∀ x > (0 : ℝ), Summable (fun j : ℕ =>
          clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * x))) ∧
        Tendsto (fun x : ℝ => ∑' j : ℕ,
          clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * x)) (𝓝[>] 0) (𝓝 0))
    (h_clock_stopped_constant_B_improvement : ∀ (δ c₀ Ce Cboundary Cb CopAbs ε ς W P wide : ℝ)
    (rankMax : ℕ) (K K' : ℕ → ℝ)
    (q : ℕ) (hq : IsClockCutOrder q) (hrank : clockMaxRank q ≤ rankMax)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Bbar : ℝ) (hBbar : 0 < Bbar),
    ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
    ∀ (γ ce Cfixed : ℝ), 0 < γ → 0 < ce → 0 < Cfixed →
    ∀ (h r N : ℕ)
    (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
    (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
    1 ≤ profileOrder →

    ∀ a : ℝ, 2 / 3 < a → a < 1 → ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ mBase ≥ m₀, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      let M_B := 4 * Bbar
      EntryHistoryFull δ (max 2 M_B) c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
        flowB L β₀ ≤ Bbar) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        flowB L β ≤ M_B / 2)
    (h_clock_filtered_exterior_volume_and_displacement : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ m ≥ 3 * q + 10,
          let lam := flowLambda L β
          let n := clockScale L β
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
          let Y (p : (Finset Site × Finset Bond) × ℕ × Site × Site) :=
            ‖clockDisplacement L β p.2.2.1 p.2.2.2‖ ^ 2 * W p.2.1
          Integrable W (clockK L β) ∧ Integrable Y (clockLabelledMeasure L β) ∧
          (∫ N, W N ∂clockK L β) +
              (∫ p, Y p ∂clockLabelledMeasure L β) / cycleUnitU L β 2 ≤
            C * clockFilterKernel m 1 / (m : ℝ) ^ 3 + clockAdmissibleError E m lam)
    (h_entry_history_in_choice_order : ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar),
    let M := 4 * Bbar
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ c₀ Ce Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧
    ∃ K K' : ℕ → ℝ,
    ∃ C_M > (0 : ℝ), ∃ Cboundary > (0 : ℝ),
    ∀ εloss ∈ Set.Ioo (0 : ℝ) (δ / 20), ∀ n₀ : ℕ, 1 ≤ n₀ →
    ∃ Nloss : ℕ, max 2701 (n₀ + 1) ≤ Nloss ∧ Odd Nloss ∧ C_M / εloss ≤ (Nloss : ℝ) ∧
    ∀ q : ℕ, IsClockCutOrder q →
    ∀ spatialRanks decoratedHalfRanks : Finset ℕ,
      (∀ k ∈ decoratedHalfRanks, 2700 ≤ 2 * k) →
    let rankFloor := max (max (Nloss + 3) (clockMaxRank q))
      (max (spatialRanks.sup id) (decoratedHalfRanks.sup fun k => 2 * k))
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) γstar, ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ ce > (0 : ℝ), ∃ Cfixed > (0 : ℝ),
    ∀ (h r N profileOrder : ℕ),
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      1 + entryS0 L ≤ (entryJ L)⁻¹ ∧
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed
        L (entryS0 L) ∧
      ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
        flowB L β₀ ≤ Bbar)
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
    (h_uniform_spatial_moments : ∀ (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
            C * corrLength L βt ^ (2 * n) ∧
          volumeBiased L βt (finLift fun A => ENNReal.ofReal
              ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
          ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
          ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt)
    (h_clock_stopped_bridge_discrepancy_lower_bound : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ κ > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β) ∧
        -C * flowLambda L β ^ κ ≤ clockDiscrepancyH L β ∧
        (∀ β₀ : ℝ≥0, β₀ ≤ β → flowTime L β₀ = entryS0 L →
          let neg (b : ℝ≥0) := max 0 (-clockDiscrepancyH L b)
          let f (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b) * neg b.toNNReal
          IntervalIntegrable f volume (β₀ : ℝ) (β : ℝ) ∧
          F18.weightedTimeIntegral L (entryS0 L) (flowTime L β) neg ≤
            C * flowLambda L β₀ ^ κ / (10 * κ)))
    (h_fixed_rank_spatial_cycle_laws : ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ (r : ℕ) (inst : NeZero r), 2 ≤ r → ∀ (R : ℕ) (inst' : NeZero R), max r 2700 ≤ R → Even R →
    ∃ c₁ : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c₁ ce) ∧
    ∃ c₂ > (0 : ℝ),
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    (∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
      ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ i : Fin r, i ≠ 0 →
          |spatialCycleCoeff L β r i - spatialCycleConst r i.val| ≤ C * flowLambda L β ^ (c₁ ce)) ∧
    (∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let ξ := corrLength L β
        let profile := fun (r : ℕ) (i : ℕ) (w : EuclideanSpace ℝ (Fin 6)) =>
          profilePsi w ^ 2 *
            ∫ p, profilePsi p ^ (r - i + 1) * profilePsi (p + w) ^ (i + 1) ∂omegaMeasure
        ∀ i : Fin R, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
          Integrable (fun p => profilePsi p ^ (R - i.val + 1) *
            profilePsi (p + w) ^ (i.val + 1)) omegaMeasure ∧
          ‖phasedCycleSum L β R i (ξ⁻¹ • w) / (cycleUnitU L β R : ℂ) -
              (profile R i.val w : ℂ)‖ ≤ C * lam ^ c₂))
    (a : ℝ) (ha : 2 / 3 < a) (ha₁ : a < 1)
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20) :
    let M := 4 * Bbar
    let ell₀ := Real.log 2 / 10
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ c₀ Ce Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧
    ∃ K K' : ℕ → ℝ,
    ∃ C_M > (0 : ℝ), ∃ Cboundary > (0 : ℝ),
    ∀ εloss ∈ Set.Ioo (0 : ℝ) (δ / 20), ∀ n₀ : ℕ, 1 ≤ n₀ →
    ∃ Nloss : ℕ, max 2701 (n₀ + 1) ≤ Nloss ∧ Odd Nloss ∧ C_M / εloss ≤ (Nloss : ℝ) ∧
    ∀ q : ℕ, IsClockCutOrder q →
    ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ spatialRanks decoratedHalfRanks : Finset ℕ,
      (∀ k ∈ decoratedHalfRanks, 2700 ≤ 2 * k) →
    let rankFloor := max (max (Nloss + 3) (clockMaxRank q))
      (max (spatialRanks.sup id) (decoratedHalfRanks.sup fun k => 2 * k))
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ₀ ∈ Set.Ioc (0 : ℝ) γstar, ∀ γ ∈ Set.Ioc (0 : ℝ) γ₀,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ ce > (0 : ℝ), ∃ Cfixed > (0 : ℝ),
    ∃ c > (0 : ℝ), ∃ c_e > (0 : ℝ), ∃ κ > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    let aCap := c_e / 4
    ∀ (J momentOrder pivotalOrder : ℕ), 3 / aCap < (J : ℝ) →
    ∀ (h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cvol Csp CpivMoment : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < CpivMoment ∧
    ∃ terms : List ClockErrorTerm,
      terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
    ∃ Cclock > (0 : ℝ), ∃ C_a > (0 : ℝ), ∃ Ccyc > (0 : ℝ), ∃ Ccap > (0 : ℝ),
    ∃ mBase : ℕ, m₀ ≤ mBase ∧
    let m (j : ℕ) := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
    (⨆ j, Cclock / (m j : ℝ)) ≤ 1 / 6 ∧
    Summable (fun j => (m j : ℝ) ^ (-3 / 2 : ℝ)) ∧
    Cclock * (∑' j, (m j : ℝ) ^ (-3 / 2 : ℝ)) ≤ C_a * (mBase : ℝ) ^ (-3 / 2 : ℝ) ∧
    6 * C_a * ell₀ * (mBase : ℝ) ^ (-3 / 2 : ℝ) ≤ Real.log (3 / 2) / 2 ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      1 + entryS0 L ≤ (entryJ L)⁻¹ ∧
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed
        L (entryS0 L) ∧
      ∀ T ≥ entryS0 L, ClockStoppedBounds L δ M (entryS0 L) T →
        EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          flowTime L β ∈ Set.Icc (entryS0 L / 2) T →
          let ξ := corrLength L β
          0 < flowLambda L β ∧ 0 < ξ ∧
          (∀ k : ℕ, k ≤ 5 → volumeBiased L β (fun A =>
            ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤ ENNReal.ofReal C_M) ∧
          volumeBiased L β (finLift fun A => ENNReal.ofReal ((shapeSpread L β A) ^ 2)) ≤
            ENNReal.ofReal C_M ∧
          volumeBiased L β (finLift fun A => ENNReal.ofReal
            ((normalizedVolume L β A : ℝ) ^ 2 * shapeSpread L β A)) ≤ ENNReal.ofReal C_M ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ max momentOrder (J + 2) →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ max momentOrder (J + 1) →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Csp * corrLength L β ^ (2 * k)) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ pivotalOrder → ∀ U : Finset (Fin 6 → ℤ), ∀ u : Fin 6 → ℤ,
            let A := (β : ℝ) * switchingFactor L β
            let z := volumeBiased L β (fun D =>
              ((D.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
            (∫⁻ ω, ∑' v : clusterOff U ω u,
                ENNReal.ofReal ((A * pivotalDist (closeAt U ω) u v) ^ j)
                ∂percolationMeasure L β) ≤
              ENNReal.ofReal (CpivMoment * zetaReal L β ^ ((j : ℝ) / 2)) *
                susceptibility L β * (1 + z) ^ (1 / 2 : ℝ)) ∧
          (entryS0 L ≤ flowTime L β →
            -Cclock * flowLambda L β ^ κ ≤ clockDiscrepancyH L β ∧
            (∀ (k : ℕ) [NeZero k], 2 ≤ k → k ∈ spatialRanks → ∀ i : Fin k, i ≠ 0 →
              |spatialCycleCoeff L β k i - spatialCycleConst k i.val| ≤ Ccyc * flowLambda L β ^ c) ∧
            0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧ 1 ≤ clockScale L β ∧
            ∀ mFilter ≥ m₀,
              let Wm (N : ℕ) := clockFilter mFilter (fun z : ℝ => clockTest (clockScale L β) z N)
              let displacement (z : Fin 6 → ℤ) := ‖latticeEuclid z‖ ^ 2 / xiSqReal L β
              Integrable Wm (clockK L β) ∧
              Integrable (fun p : (Finset (Fin 6 → ℤ) × Finset Bond) × ℕ ×
                  (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
                displacement (p.2.2.2 - p.2.2.1) * Wm p.2.1) (clockLabelledMeasure L β) ∧
              (∫ N, Wm N ∂clockK L β) +
                  clockLabelledH L β displacement Wm / cycleUnitU L β 2 ≤
                Ccap * clockFilterKernel mFilter 1 * (mFilter : ℝ) ^ (-3 : ℝ) +
                Ccap * (8 : ℝ) ^ mFilter * flowLambda L β ^ aCap + Ccap * flowLambda L β)) ∧
        ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
          let s := flowTime L βs
          let t := flowTime L βt
          let ell := F18.weightedTimeIntegral L s t (fun _ => 1)
          IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
            volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyH L b.toNNReal *
            (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyD L b.toNNReal *
            (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
          (ell ≤ ell₀ → ∀ mFilter ≥ m₀,
            |clockIntegralD L s t| ≤ Cclock / (mFilter : ℝ) * |clockIntegralH L s t| +
              Cclock * ell * (mFilter : ℝ) ^ (-3 / 2 : ℝ) +
              clockAdmissibleError terms mFilter (flowLambda L βs)) := by
  have allMoments := Auxiliary1098.stoppedMoments Auxiliary1098.terminalDerivative
    (fun _ _ => aux14_momentSuppliers.1) aux14_momentSuppliers.2
  intro M ell₀ cPath γstar
  have hM : max 2 M = M := max_eq_right (by unfold M; linarith only [hBbar])
  obtain ⟨c₀, Ce, Cb, CopAbs, hc₀, hc₁, hCe, K, K', C₀, _, Cboundary, hCb, entry⟩ := h_entry_history_in_choice_order δ Bbar hδ hδ₁ hBbar
  obtain ⟨D, hD, hsum⟩ := h_clock_sublinear_filter_order_summability a ha ha₁; obtain ⟨_, _, _, _, hscale⟩ := h_clock_stopped_scale_consequences δ M c₀ K K' hc₀ hc₁
  obtain ⟨A, hA, Ls, scales⟩ := hscale 1; rw [hM] at scales
  obtain ⟨V, hV, S, hS, Lm, lowOrder⟩ := allMoments δ M c₀ K K' hc₀ hc₁ 6; let C := V + 16 * S
  refine ⟨c₀, Ce, Cb, CopAbs, hc₀, hc₁, hCe, K, K', C, by unfold C; positivity, Cboundary, hCb, ?_⟩
  intro εloss hεloss n₀ hn₀
  obtain ⟨Nloop, -, -, tL, htL, loop⟩ := h_stopped_one_loop_coefficients_and_forcings Cboundary hCb Cb CopAbs δ M c₀ Ce K K' hδ₁ hc₀ hc₁ 1 1 1 1 1 1 one_pos
  let n := max n₀ (max ⌈C / εloss⌉₊ Nloop); obtain ⟨Nloss, hNloss, hodd, -, ranks⟩ := entry εloss hεloss n (hn₀.trans (le_max_left _ _))
  have hle : n + 1 ≤ Nloss := (le_max_right _ _).trans hNloss
  refine ⟨Nloss, max_le ((le_max_left _ _).trans hNloss) (by unfold n at hle; omega), hodd,
    (Nat.le_ceil _).trans (Nat.cast_le.mpr ((le_max_left _ _).trans ((le_max_right _ _).trans ((Nat.le_succ n).trans hle)))), ?_⟩
  intro q hq; let m₀ := 3 * q + 10
  have hm₀ : 1 ≤ m₀ := by unfold m₀; omega
  refine ⟨m₀, hm₀, ?_⟩; intro spatial decorated hdec floor
  obtain ⟨R, hR, hR₀, hEven, γ₀, hγ₀, chooseEntry⟩ := ranks q hq spatial decorated hdec
  have hqR : clockMaxRank q ≤ R := (le_max_right _ _).trans ((le_max_left _ _).trans hR)
  have hrloop : Nloop + 3 ≤ R := by unfold n at hle; omega
  obtain ⟨cl, hcl, Fl, hFl, dl⟩ := chooseEntry γ₀ ⟨hγ₀.1, le_rfl⟩ 1 1 tL 1 1 1 one_pos one_pos htL one_pos one_pos one_pos
  obtain ⟨rl, al, sl, bl, -, -, -, -, rad⟩ := dl 1 1 1 1 0 le_rfl
  obtain ⟨_, ol, pl, ml, fl, il, wl, ul, vl, xl, yl, zl, src, tr, sp, env, _, LeL, -, atLoop⟩ := rad rl al sl bl le_rfl le_rfl le_rfl le_rfl
  obtain ⟨Ll, loop⟩ := loop tL htL le_rfl 0 1 1 1 1 rl al sl bl ul il wl ol pl ml fl vl xl yl zl src tr sp env le_rfl γ₀ cl Fl hγ₀.1 hcl hFl
  -- Each spatial rank uses cyc:spatial-cycle with its own entry data at order one.
  have hcycles := Auxiliary1098.cycles (δ := δ) (M := M) spatial (by
    intro k ik hk hkS; have hkr : k ≤ R := (Finset.le_sup (f := id) hkS).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hR))
    let _ : NeZero R := ⟨by omega⟩
    obtain ⟨f, hf, _, _, hselect⟩ := h_fixed_rank_spatial_cycle_laws Cb CopAbs δ c₀ K K' hc₀ hc₁ hδ₁ 1 1 1 1 1 k inferInstance hk R inferInstance (max_le hkr hR₀) hEven
    obtain ⟨s, hs, cyc⟩ := hselect M; obtain ⟨e, he, F, hF, data⟩ := chooseEntry γ₀ ⟨hγ₀.1, le_rfl⟩ 1 1 s 1 1 1 one_pos one_pos hs one_pos one_pos one_pos
    obtain ⟨u, v, w, x, -, -, -, -, rad⟩ := data 1 1 1 1 0 le_rfl
    obtain ⟨_, o, p, m, form, I, weak, cut, ccut, pair, tail, piv, src, tr, sp, env, _, Le, -, init⟩ := rad u v w x le_rfl le_rfl le_rfl le_rfl
    obtain ⟨B, hB, L₀, law⟩ := (cyc s hs le_rfl 0 1 1 1 1 u v w x cut I weak o p m form ccut pair tail piv src tr sp env le_rfl).1 e F he hF
    refine ⟨f e, hf e he, B, hB, max Le L₀, ?_⟩; intro L hL T stop b hb hleft hright i hi
    obtain ⟨-, ⟨hist, g, en, wk, -, op, th, rows, -, -, -, prof, fixed⟩, -⟩ := init L ((le_max_left _ _).trans hL)
    exact law L ((le_max_right _ _).trans hL) T ⟨Auxiliary1098.extend hist stop, g, en, wk, op, th, rows, prof⟩ (fun b hb hs ht => (fixed.2.2.2.2 b hb hs ht).2.1) b hb hleft hright i hi)
  obtain ⟨c, hc, Ccyc, hCcyc, Ly, cycle⟩ := hcycles
  refine ⟨R, hR, hR₀, hEven, γ₀, hγ₀, ?_⟩; intro γ hγ ε ς τ W P wide hε hς hτ hW hP hw
  obtain ⟨t₁, ht₁, clock⟩ := h_clock_coupled_integrated_discrepancy_bound Cb CopAbs δ M c₀ K K' hδ₁ hc₀ hc₁ q hq Ce Cboundary ell₀ ε ς W P wide
  obtain ⟨e, he, ps, t₂, ht₂, exterior⟩ := h_clock_filtered_exterior_volume_and_displacement Cb CopAbs δ M c₀ K K' hδ₁ hc₀ hc₁ q hq Ce ε ς W P wide
  obtain ⟨d, hd, hpower⟩ := Auxiliary1098.capPower ps
  obtain ⟨t₃, ht₃, post⟩ := h_clock_stopped_bridge_discrepancy_lower_bound Cb CopAbs δ M c₀ K K' hδ₁ hc₀ hc₁ q hq Cboundary ε ς W P wide
  -- Shrink once for all three estimates, then relax the entry data back to τ.
  let t := min τ (min t₁ (min t₂ t₃)); have ht : 0 < t := lt_min hτ (lt_min ht₁ (lt_min ht₂ ht₃))
  have htτ : t ≤ τ := min_le_left _ _; have ht₁' : t ≤ t₁ := (min_le_right _ _).trans (min_le_left _ _)
  have ht₂₃ : t ≤ min t₂ t₃ := (min_le_right _ _).trans (min_le_right _ _); obtain ⟨ce, hce, Cfixed, hfix, late⟩ := chooseEntry γ hγ ε ς t W P wide hε hς ht hW hP hw
  obtain ⟨_, _, powers, clock⟩ := clock t ht ht₁' γ ce Cfixed; obtain ⟨κ, hκ, post⟩ := post t ht (ht₂₃.trans (min_le_right _ _)) γ ce Cfixed
  refine ⟨ce, hce, Cfixed, hfix, c, hc, d, hd, κ, hκ, powers, ?_⟩; intro aCap J momentOrder pivotalOrder hJ h r N profileOrder hprofile Klook hK
  obtain ⟨r₁, b₁, r₂, b₂, hr₁, hb₁, hr₂, hb₂, radii⟩ := late h r N profileOrder Klook hK
  refine ⟨r₁, b₁, r₂, b₂, hr₁, hb₁, hr₂, hb₂, ?_⟩; intro radius₁ a₁ radius₂ a₂ h₁ h₂ h₃ h₄
  obtain ⟨Cσ, Cop, Cp, Cm, Cf, CI, Cw, cut, Ccut, Cpair, Ct, Cv, Cs, Cr, Csplit, Cenv, Chs, Le, hLe, atEntry⟩ := radii radius₁ a₁ radius₂ a₂ h₁ h₂ h₃ h₄
  obtain ⟨Cvol, hv, Csp, hs, Ln, highOrder⟩ := allMoments δ M c₀ K K' hc₀ hc₁ (max momentOrder (J + 2)); obtain ⟨Cpiv, hp, pivot⟩ := Auxiliary1098.pivotal pivotalOrder
  obtain ⟨Cc, hCc, E, hE, hnn, -, Lc, clock⟩ := clock Klook h r N radius₁ a₁ radius₂ a₂ cut CI Cw Cop Cp Cm Cf Ccut Cpair Ct Cv Cs Cr Csplit Cenv profileOrder hprofile
  obtain ⟨Cx, hCx, F, hF, hFn, -, Lx, exterior⟩ := exterior t ht (ht₂₃.trans (min_le_left _ _)) Klook h r N radius₁ a₁ radius₂ a₂
    cut CI Cw Cop Cp Cm Cf Ccut Cpair Ct Cv Cs Cr Csplit Cenv profileOrder hprofile
  obtain ⟨B, hB, Lp, post⟩ := post Klook h r N radius₁ a₁ radius₂ a₂ cut CI Cw Cop Cp Cm Cf Ccut Cpair Ct Cv Cs Cr Csplit Cenv profileOrder hprofile
  rw [hM] at clock exterior post; let Cclock := max B Cc
  have hClock : 0 < Cclock := hB.trans_le (le_max_left _ _); let Ccap := max (max 10 Cx) (F.map ClockErrorTerm.coefficient).sum
  have hcap : 0 < Ccap := (show (0 : ℝ) < 10 by norm_num).trans_le ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨b, hb, hsup, hsm, hseries, hsmall⟩ := Auxiliary1098.baseOrder (D := D) (ℓ := ell₀) (show 0 < a by linarith only [ha]) hClock m₀
      (fun k hk => ⟨(hsum k hk).2.1, (hsum k hk).2.2.1⟩)
  -- All range thresholds are independent of the stopping time.
  let L₀ := Le + Ls + Lm + Ln + Lc + Lx + Lp + Ly + LeL + Ll + ⌈c₀⁻¹ * (A + 1)⌉₊
  refine ⟨Cσ, Cop, Cp, Cm, Cf, CI, Cw, cut, Ccut, Cpair, Ct, Cv, Cs, Cr, Csplit, Cenv, Chs, Cvol, Csp, Cpiv, hv, hs, hp, E, hE, hnn, Cclock, hClock, Cclock * D,
    mul_pos hClock hD, Ccyc, hCcyc, Ccap, hcap, b, hb, hsup, hsm, hseries, hsmall, L₀, ?_, ?_⟩
  · unfold L₀; omega
  intro L hL; unfold L₀ at hL
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨margin, he₀, -⟩ := atEntry L (by omega)
  refine ⟨margin, Auxiliary1098.relax htτ he₀, ?_⟩; intro T _ stop
  have hist := Auxiliary1098.extend he₀.1 stop; refine ⟨Auxiliary1098.relax htτ (And.intro hist he₀.2), ?_⟩
  obtain ⟨g, en, wk, -, op, th, rows, -, var, losses, prof, fixed⟩ := he₀.2
  have standing : EntryStanding L δ M c₀ K K' T Cb CopAbs Klook profileOrder Cop Cp Cm Cf
      CI Cw t radius₁ a₁ ε ς W P wide h r N radius₂ a₂ cut Ccut Cpair Ct Cv Cs Cr Csplit Cenv :=
    ⟨hist, g, en, wk, op, th, rows, prof⟩
  constructor
  · rintro β hβ ⟨hleft, hright⟩
    obtain ⟨hβ₀, hl, hξ, hξ₂⟩ := Auxiliary1098.positive hL₁ hβ hleft; obtain ⟨hv₀, hs₀⟩ := lowOrder L (by omega) T hist β hβ hleft hright
    have hs₂ : twoPointMoment L β 4 ≤ S * corrLength L β ^ 4 := (le_add_of_nonneg_right (Auxiliary1098.spatialSeries hL₁ hβ 4).2.2).trans (hs₀ 2 (by decide) (by decide))
    obtain ⟨hz, hshape, hmix⟩ := Auxiliary1098.low hL₁ hβ hξ₂ hV hS hv₀ hs₂; obtain ⟨hv₁, hs₁⟩ := highOrder L (by omega) T hist β hβ hleft hright
    refine ⟨hl, hξ, hz, hshape, hmix, fun k hk hk' =>
      ⟨volumeMoment_lt_top hβ k, hv₁ k hk hk'⟩, ?_, pivot L hL₁ β hβ hleft, ?_⟩
    · intro k hk hk'
      obtain ⟨h₁, h₂, -⟩ := Auxiliary1098.spatialSeries hL₁ hβ (2 * k); exact ⟨h₁, h₂, hs₁ k hk (by omega)⟩
    intro hsβ; have hb := (post L (by omega) T standing stop losses (Auxiliary572.entryFixedRank_antitone hqR fixed) β hβ hsβ hright).2.1
    obtain ⟨-, -, -, -, _, hn, hr, -, -, -, hG, hi⟩ := scales L (by omega) T hist stop β hβ hsβ hright
    obtain ⟨hl₁, hn₁⟩ := Auxiliary698.scales hL₁ hA (by omega) hist hβ hsβ hright hl hn hr hi; have hcy := cycle L (by omega) T stop β hβ hsβ hright hl hl₁
    have hχ := chiReal_pos (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
    have hG' : 0 < flowG L β := pos_of_mul_pos_right (pos_of_mul_pos_left hr hχ.le) (by positivity)
    have hU : 0 < cycleUnitU L β 2 := by unfold cycleUnitU; positivity
    refine ⟨(mul_le_mul_of_nonneg_right (neg_le_neg (le_max_left B Cc)) (Real.rpow_pos_of_pos hl κ).le).trans hb, hcy, hU, hξ₂, hn₁, ?_⟩; intro m hm
    obtain ⟨hiW, hiY, hest⟩ := exterior L (by omega) T standing stop var losses β hβ hsβ hright m hm; simp only [Auxiliary1098.disp hξ₂] at hiY hest
    refine ⟨hiW, hiY, ?_⟩; obtain ⟨-, hle₀, -⟩ := atLoop L (by omega)
    obtain ⟨gl, el, wkl, -, opl, thl, rowl, -, varl, -, profl, fixedl⟩ := hle₀.2
    obtain ⟨-, -, hsumR, -, -, hab, -, -, -, hRsum⟩ := (loop L (by omega) T ⟨Auxiliary1098.extend hle₀.1 stop, gl, el, wkl, opl, thl, rowl, profl⟩
        (Auxiliary572.entryFixedRank_antitone hrloop fixedl) varl β hβ hsβ hright).1
    have hmass := Auxiliary1098.coarse hL₁ hβ₀ hβ hU hξ₂ hn₁ hsumR hab hRsum m (hm₀.trans hm)
    exact Auxiliary1098.cap hl (show (0 : ℝ) < 10 by norm_num) (hm₀.trans hm) (hpower F hF hFn _ hl hl₁ m (hm₀.trans hm)) hest hmass
  · intro s u hsu hu hs hu'
    obtain ⟨hi, hiH, hiD⟩ := Auxiliary1098.interval hL₁ hsu hu hs
    refine ⟨hi, hiH, hiD, ?_⟩; intro hℓ m hm
    have hest := (clock L (by omega) T standing stop var losses (Auxiliary572.entryFixedRank_antitone hqR fixed) s u hsu hu hs hu' hℓ).2.2.2 m hm
    exact Auxiliary1098.enlarge hest (le_max_right B Cc) (Auxiliary1098.ell_nonneg hL₁ hsu hu hs)
end Z6
