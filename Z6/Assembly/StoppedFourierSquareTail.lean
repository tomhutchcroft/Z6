module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Proofs.StoppedFourierSquareTail
public import Z6.Proofs.StoppedFourierSquareSublevelAlt
public import Z6.Assembly.BoundedMarksBoundaryPairing
public import Z6.Proofs.FourierAttachmentSecondEvolutionAlt
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.SigmaTransformEqRayleigh

/-! # Assembly of the stopped Fourier square tail -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem stopped_fourier_square_tail (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 2 ≤ flowTime L βs → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
    let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
    let stopped (b : ℝ≥0) := |ratio b - 1| ≤ τ ∧ pstop b ≤ 1 / 16 ∧ fstop b ≤ 1 / 100
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L b → flowTime L b ≤ flowTime L β → stopped b) →
    let h := flowTime L β - flowTime L βs
    let ε := ⨆ b : Set.Icc βs β, boundaryMass L b
    ε < ⊤ ∧ (∫⁻ k in {k | R₀ * Real.exp (h / 2) ≤ torusFreqNorm k * corrLength L β},
      ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal
        (C * (Real.exp (-h / 3) + Real.exp (entryS0 L / 2) / chiReal L β + ε.toReal / flowG L β)) := by
  exact stopped_fourier_square_tail_of_inputs
    Z6.stopped_fourier_square_sublevel
    (fun L hL β hβ θ f g F G hfCov hgCov hf hg =>
      Z6.bounded_marks_boundary_pairing hL hβ θ f g F G hfCov hgCov hf hg)
    (fun L hL β hβ θ => Z6.fourier_attachment_second_evolution hL hβ θ)
    Z6.stopped_scale_window
    (fun L β hβ θ => Z6.sigma_transform_eq_rayleigh hβ θ)
    τ R₀ hτ hR₀ hcut δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop

end Z6
