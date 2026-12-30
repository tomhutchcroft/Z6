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
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.CappedCycleExcludedEvenShapes
import Z6.Assembly.GlobalOperatorNormAndSquareIntegral
import Z6.Assembly.JoiningPairMomentsAndPowerTails
import Z6.Assembly.MarkedKernelRatioProfile
import Z6.Assembly.PositiveTwoContactKernelAndBoundary
import Z6.Assembly.ScalarFourierProfileComparison
import Z6.Assembly.SquareDiagramProfileRate
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.ThreeMarkNormalizedEvolutionBound
import Z6.Assembly.TwiceVolumeMarkedRatioProfile
import Z6.Assembly.UnmarkedCycleAttachmentProfiles
import Z6.Proofs.AlternatingVolumeBlockHilbertSchmidtAlt
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAlt
import Z6.Proofs.LeadingMarkedTraceWordOfInputs
import Z6.Proofs.MarkedKernelDisplacementSecondMoment
import Z6.Proofs.StoppedCycleAttachmentProfiles
import Z6.Proofs.ThreeMarkProductProfileV2

/-! # `leading_marked_trace_word` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-- The inner model evaluates the degree-two scalar using stopped_cycle_attachment_profiles, as in the
dominated word. -/
theorem leading_marked_trace_word (m : ℕ) [NeZero m] (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let lam := flowLambda L β
        let Ω := lam ^ (-1 / 128 : ℝ)
        let cap := lam ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
          normalizedMark L β θ A.val
        let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
          (fun η _ x y => (test (pivotalDist η x y) : ℂ))
        let me := fun θ test => clusterInner L β (normalizedMark L β θ)
          (tested test (normalizedMark L β θ))
        let integrand := fun θ test (ω : Bond → Bool) =>
          let A := cluster ω 0
          ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
            tested test (normalizedMark L β θ) A
        let volPoly := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
        let Ω₀ := flowLambda L β ^ (-0.000001 : ℝ)
        let pF := ∑' A : Sh, if good A.val then 0 else prob A
        let ball := {θ | torusFreqNorm θ * corrLength L β ≤ Ω}
        let innerBall := {θ | torusFreqNorm θ * corrLength L β ≤ Ω₀}
        (∀ θ ∈ ball, (∑' A : Sh, if good A.val then 0 else prob A * ‖u θ A‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C₀ * Ω) * pF ^ (1 / 2 : ℝ)) ∧
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
            0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
              ‖me θ (test j) -
                ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
          let scalar := fun θ (k : ℕ) => ∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * mark k A * u θ A
          let actual := fun θ j (A C : Sh) => block θ (mark (b j)) (test j) A C
          let lead := fun θ j (A C : Sh) =>
            if j ∈ J then actual θ j A C else
              (if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
               else markRayleigh L β θ ^ 2 * scalar θ (b j)) * u θ A * conj (u θ C)
          let H := fun θ j (A C : Sh) => mark (a j) A * lead θ j A C
          let HQ := fun θ j (A C : Sh) => if good A ∧ good C then H θ j A C else 0
          let main := fun θ => ∏ j, scalar θ (a j) *
            (if j ∈ J then me θ (test j) else
              if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
              else markRayleigh L β θ ^ 2 * scalar θ (b j))
          let model := fun z => profilePsi z ^ (2 * m) *
            (∏ j, volPoly (a j) (profilePsi z) * volPoly (b j) (profilePsi z)) *
            ∏ j ∈ J, profile j z
          let h := 2 * m - n - 2 * J.card
          (∀ θ ∈ ball, Summable (wordTerm (H θ)) ∧ Summable (wordTerm (HQ θ)) ∧
            (∀ j ∈ J, Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧ tr (H θ) = main θ) ∧
          (∫⁻ θ in ball, ‖tr (HQ θ) - main θ‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (C₀ * lam ^ (59 / 200 - 7 / 128 - (n : ℝ) / 28800)) ∧
          (∫⁻ θ in innerBall, ‖main θ - (model (w θ) : ℂ)‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (C₀ * (ε + lam ^ (0.00002 : ℝ))) ∧
          (∀ θ ∈ ball \ innerBall, ‖main θ‖ ≤ C₀ * profilePsi (w θ) ^ h) ∧
          (∫⁻ θ in ball \ innerBall, ‖main θ‖ₑ ∂nuMeasure L β) +
              (∫⁻ z in {z | Ω₀ < ‖z‖}, ‖model z‖ₑ ∂omegaMeasure) ≤
            ENNReal.ofReal (C₀ * Ω₀ ^ (6 - 2 * (h : ℝ))) ∧
          (∀ θ ∈ innerBall, ∀ k : ℕ, k ≤ 2 →
            ‖scalar θ k - (∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * (Z A : ℂ) ^ k * u θ A)‖ ≤
              C₀ * lam ^ P) := by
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
    have h_marked_kernel_ratio_profile := @Z6.marked_kernel_ratio_profile
    have h_twice_volume_marked_ratio_profile := @Z6.twice_volume_marked_ratio_profile
    have h_square_diagram_profile_rate := @Z6.square_diagram_profile_rate
    have h_capped_cycle_excluded_even_shapes := @Z6.capped_cycle_excluded_even_shapes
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
    have h_stopped_cycle_attachment_profiles := @Z6.stopped_cycle_attachment_profiles_of_inputs
        (@h_unmarked_cycle_attachment_profiles) (@h_marked_kernel_ratio_profile)
        (@h_twice_volume_marked_ratio_profile) (@h_three_mark_product_profile)
        (@h_square_diagram_profile_rate)
    @Z6.leading_marked_trace_word_of_inputs (@h_stopped_cycle_attachment_profiles)
        (@h_scalar_fourier_profile_comparison) (@h_capped_cycle_excluded_even_shapes)
        (@h_even_cycle_trace_and_volume_truncation) m _ P hP Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
        rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
