module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.BoundedAttachmentFormComponents
public import Z6.Assembly.BoundedMarksBoundaryPairing
public import Z6.Assembly.WideBallOperatorProfile
public import Z6.Assembly.PrimitiveBoundaryMassEstimates
public import Z6.Assembly.SigmaTransformEqRayleigh

/-! # Bounded attachment form components -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem bounded_attachment_form_components (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let d := flowLambda L β
    ∀ (θ : UnitAddTorus (Fin 6)) (c : ℝ), 0 < c → c ≤ phi L β θ →
      torusFreqNorm θ * corrLength L β ≤ 2 * d ^ (-(1 / 128 : ℝ)) →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let X := fourierMark θ
    let inner := clusterInner L β
    let cov := IsCovariant θ
    let projMark := markProjection L β θ
    let ortho (f : Set (Fin 6 → ℤ) → ℂ) := f - projMark f
    let n (f : Set (Fin 6 → ℤ) → ℂ) := Real.sqrt ((volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)).toReal)
    let bounded (f : Set (Fin 6 → ℤ) → ℂ) (F : ℝ) := ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ F
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    ∀ f g : Set (Fin 6 → ℤ) → ℂ, cov f → cov g → (∃ F, bounded f F) → (∃ H, bounded g H) →
    let T := contactOperator L β
    let Ak := (markVariance L β θ).toReal
    let cross := C / Real.sqrt c * Real.sqrt Ak * n f * n g
    (∀ f' ∈ [f, projMark f, ortho f], ∀ g' ∈ [g, projMark g, ortho g],
      Integrable (fun q => conj (f' q.1) * T g' q.1) (rootedLaw L β)) ∧
    inner (projMark f) (T (projMark g)) = (a β : ℂ) * inner f X * inner X g ∧
    ‖inner (projMark f) (T (ortho g))‖ ≤ cross ∧ ‖inner (ortho f) (T (projMark g))‖ ≤ cross ∧
    (∀ H₀ ≥ (0 : ℝ), bounded (ortho g) H₀ →
      volumeBiased L β (fun A => ‖T (ortho g) A‖ₑ ^ 2) ≤
        op β θ (both β θ) * ENNReal.ofReal (n (ortho g) ^ 2) +
        boundaryMass L β * ENNReal.ofReal (H₀ ^ 2) ∧
      ‖inner f (T g) - (a β : ℂ) * inner f X * inner X g‖ ≤ C *
        (Real.sqrt d / Real.sqrt c * n f * n g + d ^ (1 / 576 : ℝ) * n (ortho f) * n (ortho g) +
          d ^ (3 / 10 : ℝ) * n (ortho f) * H₀)) := by
  exact Z6.bounded_attachment_form_components_of_inputs
    (fun _L hL _β hβ θ f g F G hfCov hgCov hf hg => Z6.bounded_marks_boundary_pairing hL hβ θ f g F G hfCov hgCov hf hg)
    Z6.wide_ball_operator_profile Z6.primitive_boundary_mass_estimates
    (fun _L _β hβ θ => Z6.sigma_transform_eq_rayleigh hβ θ)
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform

end Z6
