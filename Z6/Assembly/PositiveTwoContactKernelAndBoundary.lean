module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Proofs.PositiveTwoContactKernelAndBoundary
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.MarkedMiddleClusterCommonBoundary
public import Z6.Assembly.CommonBoundaryMassBound
public import Z6.Assembly.GlobalOperatorNormAndSquareIntegral

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

/-- The boundary kernel has density exp(β W(E,A∩C))-1 relative to the alternating middle-cluster law.
The product operator acts on covariant tests.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem positive_two_contact_kernel_and_boundary (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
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
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let G := flowG L β
        let normal := fun (A C : Sh) => G ^ 2 * chiReal L β * A.val.card * C.val.card
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ) (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β (fun _ E _ _ => f E) A.val (z +ᵥ C.val) / (normal A C : ℂ)
        let B₀ := fun A C => ∑' z, term 0 (fun _ => 1) A C z
        let residualTerm := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ)
            (A C : Sh) (p : (Fin 6 → ℤ) × Sh) =>
          let C' := p.1 +ᵥ C.val
          let E := p.2.val
          let μ := percolationMeasure L β {ω | (E : Set (Fin 6 → ℤ)) ∈ clustersOff (A.val ∪ C') ω}
          let wt := μ * mergeRate L A.val E * mergeRate L E C'
          let extra := Real.exp ((β : ℝ) * (mergeRate L E (A.val ∩ C')).toReal) - 1
          mFourier p.1 θ * f E * (wt.toReal : ℂ) * (extra : ℂ) / (normal A C : ℂ)
        let R := fun θ f A C => ∑' p, residualTerm θ f A C p
        let R₀ := R 0 (fun _ => 1)
        (∀ A C, (B₀ A C).im = 0 ∧ 0 ≤ (B₀ A C).re ∧ (B₀ A C).re ≤
            G⁻¹ * min (attachRate L β 1 A.val) (attachRate L β 1 C.val)) ∧
        (∑' (A : Sh) (C : Sh), prob A * prob C * ‖B₀ A C‖ₑ ^ 2) ≤ ENNReal.ofReal (C₀ / G) ∧
        (∀ A C, (R₀ A C).im = 0 ∧ 0 ≤ (R₀ A C).re ∧ R₀ A C = R₀ C A) ∧
        (∀ A : Sh, 0 < prob A →
          (∑' C, prob C * ENNReal.ofReal (R₀ A C).re) = boundaryOverlapWeight L β A.val) ∧
        volumeBiased L β (boundaryOverlapWeight L β) = boundaryMass L β ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * flowLambda L β ^ (3 / 5 : ℝ)) ∧
        ∀ (θ₁ θ₂ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ) (b d : ℝ≥0),
          (∀ A : Sh, ‖f A.val‖ ≤ b ∧ ‖g A.val‖ ≤ d) →
          IsCovariant (θ₁ - θ₂) f → IsCovariant θ₂ g →
          (∀ A C, Summable (term θ₂ f A C) ∧ Summable (residualTerm θ₂ f A C) ∧
            ‖R θ₂ f A C‖ ≤ b * (R₀ A C).re) ∧
          ∀ A : Sh,
            let error := fun C : Sh => ((prob C).toReal : ℂ) * R θ₂ f A C * g C.val
            Summable error ∧ markedBlock L β (fun _ E _ _ => f E) g A.val =
              contactOperator L β (fun E => f E * contactOperator L β g E) A.val - ∑' C, error C := by
  exact positive_two_contact_kernel_and_boundary_alt_of_inputs
    (fun L hL β hβ => moment_generator hL hβ)
    (fun δ M c₀ K K' hc₀ hc₁ =>
      marked_middle_cluster_common_boundary δ M c₀ K K' hc₀ hc₁)
    (fun δ M c₀ K K' hδ hc₀ hc₀₁ =>
      common_boundary_mass_bound δ M c₀ K K' hδ hc₀ hc₀₁)
    (fun Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
        rowLoss rowDecay rowWindow rowPower rowWidth =>
      global_operator_norm_and_square_integral Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
        rowLoss rowDecay rowWindow rowPower rowWidth)
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
