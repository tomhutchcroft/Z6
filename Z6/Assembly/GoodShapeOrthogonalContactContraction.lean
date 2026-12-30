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
import Z6.Assembly.CommonBoundaryMassBound
import Z6.Assembly.ScalarFourierProfileComparison
import Z6.Assembly.StoppedCoarseOperatorProfile
import Z6.Assembly.WideBallOperatorProfile
import Z6.Proofs.GlobalOperatorNormAndSquareIntegralOfInputs
import Z6.Proofs.GoodShapeOrthogonalContactContractionOfInputs
import Z6.Proofs.PositiveTwoContactKernelAndBoundaryOfInputs

/-! # `good_shape_orthogonal_contact_contraction` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

set_option linter.unusedVariables false in
/-- The operator norm inequality is tested on all covariant square-integrable vectors supported on the
allowed shapes.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem good_shape_orthogonal_contact_contraction (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let lam := flowLambda L β
        let sq := fun f : Set (Fin 6 → ℤ) → ℂ => volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)
        let good := fun A => boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let Q := fun (f : Set (Fin 6 → ℤ) → ℂ) A => if good A then f A else 0
        let near := fun θ => torusFreqNorm θ * corrLength L β ≤ 2 * lam ^ (-1 / 128 : ℝ)
        let u := normalizedMark L β
        let T := contactOperator L β
        let r := markRayleigh L β
        (∀ θ, near θ → ∀ v ∈ clusterHilbert L β θ,
          sq (fun A => T (Q v) A - r θ * markProjection L β θ (Q v) A) ≤
            ENNReal.ofReal (C₀ ^ 2 * lam ^ (1 / 288 : ℝ)) * sq v) ∧
        ∀ θ, near θ → ∀ v ∈ clusterHilbert L β θ, (∀ A, ¬ good A → v A = 0) →
          let perp := fun A => v A - markProjection L β θ v A
          let bd := fun A => T (T v) A - markedBlock L β (fun _ _ _ _ => 1) v A
          Integrable (fun ω => let A := cluster ω 0
            ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (v A) * bd A) (percolationMeasure L β) ∧
          ‖clusterInner L β v bd‖ₑ ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ)) * sq v ∧
          sq (T perp) ≤ ENNReal.ofReal (C₀ * lam ^ (1 / 288 : ℝ)) * sq perp +
            volumeBiased L β (fun A => boundaryOverlapWeight L β A * ‖perp A‖ₑ ^ 2) := by
  exact
    have h_stopped_coarse_operator_profile := @Z6.stopped_coarse_operator_profile
    have h_common_boundary_mass_bound := @Z6.common_boundary_mass_bound
    have h_wide_ball_operator_profile := @Z6.wide_ball_operator_profile
    have h_scalar_fourier_profile_comparison := @Z6.scalar_fourier_profile_comparison
    have h_global_operator_norm_and_square_integral := @Z6.global_operator_norm_and_square_integral_of_inputs
        (@h_stopped_coarse_operator_profile)
    have h_positive_two_contact_kernel_and_boundary := @Z6.positive_two_contact_kernel_and_boundary_of_inputs
        (@h_common_boundary_mass_bound) (@h_global_operator_norm_and_square_integral)
    @Z6.good_shape_orthogonal_contact_contraction_of_inputs_v2
        (@h_positive_two_contact_kernel_and_boundary) (@h_wide_ball_operator_profile)
        (@h_scalar_fourier_profile_comparison) Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay
        rowWindow rowPower rowWidth

end Z6
