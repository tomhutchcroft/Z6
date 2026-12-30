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
public import Z6.Defs.Sec2
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.TwoPoint
import Z6.Assembly.AlternatingMarkedTraceProfiles
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.CappedCycleExcludedEvenShapes
import Z6.Assembly.ClockMonotoneMeasureTransfer
import Z6.Assembly.ClockTestedTwoContactBlockProfile
import Z6.Assembly.CompressedTwoFrequencyMarkedKernel
import Z6.Assembly.CutoffCyclePositiveSandwich
import Z6.Assembly.FiniteDecoratedCycleCatalogueBounds
import Z6.Assembly.GlobalOperatorNormAndSquareIntegral
import Z6.Assembly.JoiningPairMomentsAndPowerTails
import Z6.Assembly.LeadingMarkedTraceWord
import Z6.Assembly.MarkedKernelRatioProfile
import Z6.Assembly.PositiveTwoContactKernelAndBoundary
import Z6.Assembly.ScalarFourierProfileComparison
import Z6.Assembly.SquareDiagramProfileRate
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.ThreeMarkNormalizedEvolutionBound
import Z6.Assembly.TwiceVolumeMarkedRatioProfile
import Z6.Assembly.TwoFrequencyMarkedCycleProfileOfInputs
import Z6.Assembly.UnmarkedCycleAttachmentProfiles
import Z6.Assembly.VolumeMarkedFrequencyChange
import Z6.Assembly.WideBallOperatorProfile
import Z6.Assembly.WideBallOperatorTail
import Z6.Proofs.AlternatingVolumeBlockHilbertSchmidtAlt
import Z6.Proofs.CappedAlternatingTraceExteriorV2
import Z6.Proofs.ClockEvenSpectatorDominatedCycleComparisonV2
import Z6.Proofs.ClockOrderedContactSwitchingAlt
import Z6.Proofs.ClockStoppedScaleConsequencesAlt
import Z6.Proofs.DecoratedCycleAlternatingOneCoordinateTransformV2
import Z6.Proofs.DecoratedCycleClockLawV2
import Z6.Proofs.DecoratedCycleClockMassAndDecreasingComparisonV2
import Z6.Proofs.DecoratedCycleDominatedEvenMarkClockLawV2
import Z6.Proofs.DecoratedCycleGenuineClockSecondMomentAlt
import Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileV2
import Z6.Proofs.DecoratedCycleGeometricClockTransfer
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAlt
import Z6.Proofs.MarkedKernelDisplacementSecondMoment
import Z6.Proofs.ShiftedRunFrequencyTailsOfInputs
import Z6.Proofs.StoppedCycleAttachmentProfiles
import Z6.Proofs.ThreeMarkProductProfileV2
import Z6.Proofs.WideBallTraceWordExpansionOfInputs

/-! # `decorated_cycle_clock_law` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate

/-- The second comparison uses decorated_cycle_genuine_geometric_clock_profile after the geometric
transfer. -/
theorem decorated_cycle_clock_law (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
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
        EntryStrictVariance Ce L →
        EntryPositiveLosses L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
          ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
            (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
            (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
            let n := clockScale L β
            let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
              pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
            let readTest := fun (b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
              (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
            let genuine := exposureG L β g root a
            let alternating := exposureIe L β g root a
            let density (w : EuclideanSpace ℝ (Fin 6)) :=
              profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
            let clockProduct (z : Fin d → ℝ) (v : Fin d → ℕ) :=
              ∏ i, clockTest n (z i) (v i)
            let claim (insert : LabelledTest g a → LabelledTest g a)
                (m : Measure (EuclideanSpace ℝ (Fin 6)))
                (density' : EuclideanSpace ℝ (Fin 6) → ℝ) :=
              ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc 0 (1 / 2)) →
                let h (v : Fin d → ℕ) := ENNReal.ofReal (clockProduct z v)
                let model (w : EuclideanSpace ℝ (Fin 6)) :=
                  density' w * ∏ i, clockRadialKernel (z i) (profilePsi w)
                Integrable model m ∧
                |genuine (insert (readTest (fun _ _ => 1) h)) - (∫ w, model w ∂m)| ≤
                  C * flowLambda L β ^ c ∧
                ∀ b : (Fin g.m → Site × Site) →
                    ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
                  (∀ ℓ v, b ℓ v ≤ 1) →
                  let F := insert (readTest b h)
                  |genuine F - alternating F| ≤ C * flowLambda L β ^ c
            let one : LabelledTest g a := fun _ _ _ _ => 1
            let massG := exposureSum L β g root
              (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
              (fun ω _ _ => ω none) a one
            let massA := exposureSum L β g root
              (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
                ∀ i, g.odd i = true →
                  (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
              (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
                else ω (some i)) a one
            massG < ⊤ ∧ massA < ⊤ ∧
            claim id omegaMeasure density ∧
            (∀ (l : Fin g.n), g.odd l = false → 0 < a l →
              ∀ cap : Finset Site → (Fin (a l) → Site) → ℝ≥0,
                (∀ A v, cap A v ≤ 1) →
                (∀ A v t, cap (t +ᵥ A) (fun j => t + v j) = cap A v) →
                (∀ A B v, A ⊆ B → (∀ j, v j ∈ A) → cap A v ≤ cap B v) →
              let insertCap (F : LabelledTest g a) : LabelledTest g a := fun η A ℓ v =>
                (cap (A l) (v l) : ℝ≥0∞) * F η A ℓ v
              let diagonal (w : EuclideanSpace ℝ (Fin 6)) :=
                let θ : UnitAddTorus (Fin 6) :=
                  fun i => ((w i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
                let u := normalizedMark L β θ
                let f := finLift fun A : Finset Site =>
                  (∑ v : Fin (a l) → A, (cap A (fun j => (v j).val) : ℝ)) /
                    zetaReal L β ^ (a l)
                (clusterInner L β u (fun A => (f A : ℂ) * u A)).re
              let domDensity (w : EuclideanSpace ℝ (Fin 6)) :=
                profilePsi w ^ (2 * k) * diagonal w *
                  ∏ i ∈ Finset.univ.erase l, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
              let Ω := flowLambda L β ^ (-(1 / 1000000 : ℝ))
              claim insertCap (omegaMeasure.restrict {w | ‖w‖ ≤ Ω}) domDensity) := by
  exact
    have h_three_mark_normalized_evolution_bound := @Z6.three_mark_normalized_evolution_bound
    have h_marked_kernel_displacement_second_moment := @Z6.marked_kernel_displacement_second_moment
    have h_scalar_fourier_profile_comparison := @Z6.scalar_fourier_profile_comparison
    have h_unmarked_cycle_attachment_profiles := @Z6.unmarked_cycle_attachment_profiles
    have h_stopped_scale_window := @Z6.stopped_scale_window
    have h_stopped_normalized_volume_moments := @Z6.stopped_normalized_volume_moments
    have h_positive_two_contact_kernel_and_boundary := @Z6.positive_two_contact_kernel_and_boundary
    have h_joining_pair_moments_and_power_tails := @Z6.joining_pair_moments_and_power_tails
    have h_attachment_row_marginal_and_loss_bounds := @Z6.attachment_row_marginal_and_loss_bounds
    have h_global_operator_norm_and_square_integral := @Z6.global_operator_norm_and_square_integral
    have h_wide_ball_operator_tail := @Z6.wide_ball_operator_tail
    have h_wide_ball_operator_profile := @Z6.wide_ball_operator_profile
    have h_compressed_two_frequency_marked_kernel := @Z6.compressed_two_frequency_marked_kernel
    have h_marked_kernel_ratio_profile := @Z6.marked_kernel_ratio_profile
    have h_twice_volume_marked_ratio_profile := @Z6.twice_volume_marked_ratio_profile
    have h_square_diagram_profile_rate := @Z6.square_diagram_profile_rate
    have h_leading_marked_trace_word := @Z6.leading_marked_trace_word
    have h_volume_marked_frequency_change := @Z6.volume_marked_frequency_change
    have h_capped_cycle_excluded_even_shapes := @Z6.capped_cycle_excluded_even_shapes
    have h_finite_decorated_cycle_catalogue_bounds := @Z6.finite_decorated_cycle_catalogue_bounds
    have h_clock_ordered_contact_switching := @Z6.clock_ordered_contact_switching
    have h_alternating_marked_trace_profiles := @Z6.alternating_marked_trace_profiles
    have h_clock_stopped_scale_consequences := @Z6.clock_stopped_scale_consequences
    have h_clock_tested_two_contact_block_profile := @Z6.clock_tested_two_contact_block_profile
    have h_clock_monotone_measure_transfer := @Z6.clock_monotone_measure_transfer.{0}
    have h_cutoff_cycle_positive_sandwich := @Z6.cutoff_cycle_positive_sandwich
    have h_three_mark_product_profile := @Z6.three_mark_product_profile_of_inputs_v2
        (@h_three_mark_normalized_evolution_bound) (@h_marked_kernel_displacement_second_moment)
        (@h_scalar_fourier_profile_comparison) (@h_unmarked_cycle_attachment_profiles)
        (@h_stopped_scale_window) (@h_stopped_normalized_volume_moments)
    have h_alternating_volume_block_hilbert_schmidt := @Z6.alternating_volume_block_hilbert_schmidt_of_inputs
        (@h_positive_two_contact_kernel_and_boundary) (@h_joining_pair_moments_and_power_tails)
        (@h_stopped_normalized_volume_moments) (@h_attachment_row_marginal_and_loss_bounds)
    have h_even_cycle_trace_and_volume_truncation := @Z6.even_cycle_trace_and_volume_truncation_of_inputs
        (@h_alternating_volume_block_hilbert_schmidt) (@h_global_operator_norm_and_square_integral)
        (@h_stopped_normalized_volume_moments) (@h_stopped_scale_window)
    have h_capped_alternating_trace_exterior := @Z6.capped_alternating_trace_exterior_of_inputs_v2
        (@h_wide_ball_operator_tail) (@h_global_operator_norm_and_square_integral)
    have h_wide_ball_trace_word_expansion := @Z6.wide_ball_trace_word_expansion_of_inputs
        (@h_wide_ball_operator_profile) (@h_compressed_two_frequency_marked_kernel)
        (@h_capped_alternating_trace_exterior)
    have h_stopped_cycle_attachment_profiles := @Z6.stopped_cycle_attachment_profiles_of_inputs
        (@h_unmarked_cycle_attachment_profiles) (@h_marked_kernel_ratio_profile)
        (@h_twice_volume_marked_ratio_profile) (@h_three_mark_product_profile)
        (@h_square_diagram_profile_rate)
    have h_shifted_run_frequency_tails := @Z6.shifted_run_frequency_tails_of_inputs
        (@h_wide_ball_operator_profile) (@h_wide_ball_operator_tail)
        (@h_global_operator_norm_and_square_integral) (@h_capped_alternating_trace_exterior)
        (@h_leading_marked_trace_word)
    have h_two_frequency_marked_cycle_profile := @Z6.two_frequency_marked_cycle_profile_of_inputs
        (@h_even_cycle_trace_and_volume_truncation) (@h_compressed_two_frequency_marked_kernel)
        (@h_volume_marked_frequency_change) (@h_capped_cycle_excluded_even_shapes)
        (@h_wide_ball_trace_word_expansion) (@h_shifted_run_frequency_tails)
        (@h_unmarked_cycle_attachment_profiles)
    have h_decorated_cycle_clock_mass_and_decreasing_comparison := @Z6.decorated_cycle_clock_mass_and_decreasing_comparison_of_inputs_v2
        (@h_finite_decorated_cycle_catalogue_bounds)
    have h_decorated_cycle_genuine_clock_second_moment := @Z6.decorated_cycle_genuine_clock_second_moment_of_inputs
        (@h_clock_ordered_contact_switching) (@h_finite_decorated_cycle_catalogue_bounds)
        (@h_alternating_marked_trace_profiles) (@h_clock_stopped_scale_consequences)
        (@h_decorated_cycle_clock_mass_and_decreasing_comparison)
    have h_decorated_cycle_alternating_one_coordinate_transform := @Z6.decorated_cycle_alternating_one_coordinate_transform_of_inputs_v2
        (@h_clock_tested_two_contact_block_profile) (@h_alternating_marked_trace_profiles)
        (@h_clock_stopped_scale_consequences)
        (@h_decorated_cycle_clock_mass_and_decreasing_comparison)
    have h_decorated_cycle_geometric_clock_transfer := @Z6.decorated_cycle_geometric_clock_transfer_of_inputs.{0}
        (@h_decorated_cycle_clock_mass_and_decreasing_comparison)
        (@h_decorated_cycle_genuine_clock_second_moment)
        (@h_decorated_cycle_alternating_one_coordinate_transform)
        (@h_clock_monotone_measure_transfer)
    have h_decorated_cycle_genuine_geometric_clock_profile := @Z6.decorated_cycle_genuine_geometric_clock_profile_of_inputs_v2
        (@h_decorated_cycle_geometric_clock_transfer) (@h_clock_tested_two_contact_block_profile)
        (@h_alternating_marked_trace_profiles) (@h_decorated_cycle_genuine_clock_second_moment)
    have h_clock_even_spectator_dominated_cycle_comparison := @Z6.clock_even_spectator_dominated_cycle_comparison_of_inputs_v2
        (@h_finite_decorated_cycle_catalogue_bounds) (@h_cutoff_cycle_positive_sandwich)
        (@h_alternating_marked_trace_profiles) (@h_two_frequency_marked_cycle_profile)
    have h_decorated_cycle_dominated_even_mark_clock_law := @Z6.decorated_cycle_dominated_even_mark_clock_law_of_inputs_v2
        (@h_stopped_cycle_attachment_profiles) (@h_decorated_cycle_geometric_clock_transfer)
        (@h_decorated_cycle_genuine_clock_second_moment)
        (@h_decorated_cycle_clock_mass_and_decreasing_comparison)
        (@h_decorated_cycle_alternating_one_coordinate_transform)
        (@h_decorated_cycle_genuine_geometric_clock_profile) (@h_alternating_marked_trace_profiles)
        (@h_clock_even_spectator_dominated_cycle_comparison)
    @Z6.decorated_cycle_clock_law_of_inputs_v2 (@h_decorated_cycle_geometric_clock_transfer)
        (@h_decorated_cycle_genuine_geometric_clock_profile)
        (@h_decorated_cycle_dominated_even_mark_clock_law) Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq
        Ce rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
