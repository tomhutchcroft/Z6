module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
import Z6.Assembly.EndpointAndFourierEnergyFeedback
import Z6.Assembly.EvenKernelFourVertexTest
import Z6.Assembly.MarkContractionAtThreeFifths
import Z6.Assembly.MarkedEnergyCutoffReductionOfInputs
import Z6.Assembly.MarkedEnergyMultiplierFlow
import Z6.Assembly.MarkedFourierEnvelopeOfContraction
import Z6.Assembly.MarkedRowCrudeSquareBound
import Z6.Assembly.ScaleExponentLowerBound
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.TwoPointFourierEnergyFeedback
import Z6.Assembly.TwoPointFourierEnvelopeOfContraction
import Z6.Proofs.EarlierExplorationTestHypothesesOfInputs
import Z6.Proofs.ExplorationKernelPolynomialBoundsOfInputs
import Z6.Proofs.MarkedAndTwoPointFourierEnvelopesV2
import Z6.Proofs.MarkedEnergyCenteredForcingV2
import Z6.Proofs.MarkedEnergyDirectForcingV2
import Z6.Proofs.StoppedLateFourierBounds
import Z6.Proofs.StoppedMarkedEnergyBarrierOfInputs

/-! # `earlier_exploration_test_hypotheses` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

/-- H1 and H2 supply the entry inputs.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation.
The polynomial exponent D is fixed before n; only C and L₀ depend on n. -/
theorem earlier_exploration_test_hypotheses (W : ℝ) (hW : 0 < W) (q₀ : ℝ) (hq₀ : 3 < q₀) (hq₄ : q₀ ≤ 4) (m : ℝ) (hm : 1 ≤ m) (P' A : ℝ) (hP' : 0 < P') (hA : 0 < A) (Cb CopAbs : ℝ) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ D > (0 : ℝ), ∀ n : ℕ, m ≤ (n : ℝ) →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
        flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
        chiReal L βy ≤ chiReal L β / 2 →
    ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞),
      eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (flowLambda L β ^ (-A)) →
      ENNReal.ofReal (corrLength L β ^ 6) *
        (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤
        ENNReal.ofReal (flowLambda L β ^ (-A)) *
          scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
      ENNReal.ofReal (flowLambda L β ^ P') < scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) →
      let Mg := C * (Real.log (1 / flowLambda L β)) ^ C * chiReal L β ^ 2 / corrLength L β ^ 6 *
        (scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal)).toReal
      let Λ := flowLambda L β ^ (-D)
      let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
      let U := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
        explorationRate L βy g p.1 p.2
      0 < Mg ∧ 1 ≤ Λ ∧ ((eLpNorm Hg (ENNReal.ofReal (n : ℝ)) (rootedLaw L β) ≤ ENNReal.ofReal Mg) ∧
      (∫⁻ p, finLift (fun C =>
          ∑' i : {i : (Fin 6 → ℤ) // i ∉ C}, ENNReal.ofReal (attachWeight L C i) *
            ∫⁻ ω, testedSum g (clusterOff C ω i) p.2 ^ n
              ∂percolationMeasure L βy) p.1 ∂rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg ^ n) ∧
      eLpNorm U (ENNReal.ofReal (2 * m)) (rootedLaw L β) ≤ ENNReal.ofReal (Λ * chiReal L β * Mg) ∧
      ENNReal.ofReal (zetaReal L β) *
        (∑' v : (Fin 6 → ℤ), twoPoint L β v * g v) ≤
        ENNReal.ofReal (Λ * chiReal L β * Mg)) := by
  exact
    have h_two_point_fourier_envelope_of_contraction := @Z6.two_point_fourier_envelope_of_contraction
    have h_marked_fourier_envelope_of_contraction := @Z6.marked_fourier_envelope_of_contraction
    have h_mark_contraction_at_three_fifths := @Z6.mark_contraction_at_three_fifths
    have h_even_kernel_four_vertex_test := @Z6.even_kernel_four_vertex_test
    have h_two_point_fourier_energy_feedback := @Z6.two_point_fourier_energy_feedback
    have h_stopped_scale_window := @Z6.stopped_scale_window
    have h_scale_exponent_lower_bound := @Z6.scale_exponent_lower_bound
    have h_marked_row_crude_square_bound := @Z6.marked_row_crude_square_bound
    have h_marked_energy_multiplier_flow := @Z6.marked_energy_multiplier_flow
    have h_endpoint_and_fourier_energy_feedback := @Z6.endpoint_and_fourier_energy_feedback
    have h_marked_and_two_point_fourier_envelopes := @Z6.marked_and_two_point_fourier_envelopes_of_inputs_v2
        (@h_two_point_fourier_envelope_of_contraction) (@h_marked_fourier_envelope_of_contraction)
        (@h_mark_contraction_at_three_fifths)
    have h_marked_energy_cutoff_reduction := @Z6.marked_energy_cutoff_reduction_of_inputs
        (@h_marked_and_two_point_fourier_envelopes)
    have h_marked_energy_centered_forcing := @Z6.marked_energy_centered_forcing_of_inputs_v2
        (@h_even_kernel_four_vertex_test) (@h_two_point_fourier_energy_feedback)
        (@h_stopped_scale_window) (@h_marked_energy_cutoff_reduction)
        (@h_scale_exponent_lower_bound)
    have h_marked_energy_forcing := @Z6.marked_energy_forcing_of_inputs_v2
        (@h_marked_row_crude_square_bound) (@h_two_point_fourier_energy_feedback)
        (@h_marked_energy_cutoff_reduction) (@h_scale_exponent_lower_bound)
    have h_stopped_marked_energy_barrier := @Z6.stopped_marked_energy_barrier_of_inputs
        (@h_marked_energy_multiplier_flow) (@h_marked_energy_cutoff_reduction)
        (@h_marked_energy_centered_forcing) (@h_marked_energy_forcing)
    have h_stopped_late_fourier_bounds := @Z6.stopped_late_fourier_bounds_of_inputs
        (@h_stopped_marked_energy_barrier) (@h_endpoint_and_fourier_energy_feedback)
    have h_exploration_kernel_polynomial_bounds := @Z6.exploration_kernel_polynomial_bounds_of_inputs
        (@h_stopped_late_fourier_bounds)
    @Z6.earlier_exploration_test_hypotheses_of_inputs (@h_stopped_late_fourier_bounds)
        (@h_exploration_kernel_polynomial_bounds) W hW q₀ hq₀ hq₄ m hm P' A hP' hA Cb CopAbs δ M c₀
        K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
