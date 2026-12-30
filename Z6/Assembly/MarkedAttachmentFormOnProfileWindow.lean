module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Proofs.MarkedAttachmentFormOnProfileWindow
public import Z6.Assembly.PolynomiallyBoundedAttachmentForm
public import Z6.Assembly.ScalarFourierProfileComparison
public import Z6.Assembly.StoppedScaleWindow

/-! # Marked attachment form on the profile window, plain assembly -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The stopped polynomial test requires `EntryStanding` with τe fixed before the entry constants and
the part of the window below entry needs 1 ≤ profileOrder for ZX. -/
theorem marked_attachment_form_on_profile_window
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    let H := Real.log (1 / d)
    ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    ∀ b : ℝ≥0, b ≤ β → flowTime L β - H ≤ flowTime L b →
    let X := fourierMark θ
    let ZX (A : Set (Fin 6 → ℤ)) := (normalizedVolume L b A : ℂ) * X A
    let F A := conj (ZX A) * contactOperator L b ZX A
    let a := F22.scalarAttachmentRatio L b θ
    Summable (fun z => (sigmaLaw L b z : ℂ) • mFourier z θ) ∧
    Integrable (fun q => F q.1) (rootedLaw L b) ∧
    ‖clusterInner L b ZX (contactOperator L b ZX) -
      (a : ℂ) * markedKernelHat L b θ ^ 2‖ ≤ C * Ω ^ 2 * d ^ (1 / 600 : ℝ) := by
  exact marked_attachment_form_on_profile_window_of_inputs
    polynomially_bounded_attachment_form
    scalar_fourier_profile_comparison
    stopped_scale_window
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
