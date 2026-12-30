module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Proofs.CompressedTwoFrequencyMarkedKernelAlt
public import Z6.Assembly.GoodShapeOrthogonalContactContraction
public import Z6.Assembly.PositiveTwoContactKernelAndBoundary
public import Z6.Assembly.ScalarFourierProfileComparison

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

/-- The operator norm inequality is tested on all covariant square-integrable vectors supported on the
allowed shapes.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem compressed_two_frequency_marked_kernel (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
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
        ∀ θ₁ θ₂, near θ₁ → near θ₂ → ∀ (f : Set (Fin 6 → ℤ) → ℂ) (b : ℝ≥0),
          IsCovariant (θ₁ - θ₂) f → (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ b) →
          ∀ v ∈ clusterHilbert L β θ₂,
            let scalar := r θ₁ * r θ₂ * clusterInner L β (u θ₁) (fun A => f A * u θ₂ A)
            let actual := Q (markedBlock L β (fun _ E _ _ => f E) (Q v))
            let inner := clusterInner L β (Q (u θ₂)) v
            sq (fun A => actual A - scalar * Q (u θ₁) A * inner) ≤
              ENNReal.ofReal ((C₀ * b) ^ 2 * lam ^ (1 / 288 : ℝ)) * sq v := by
  exact compressed_two_frequency_marked_kernel_of_inputs
    good_shape_orthogonal_contact_contraction
    positive_two_contact_kernel_and_boundary
    scalar_fourier_profile_comparison
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
