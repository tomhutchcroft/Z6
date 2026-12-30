module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAlt
public import Z6.Assembly.BoundedMarksBoundaryPairing

/-! # Polynomial attachment on the initial history -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

theorem polynomial_attachment_on_initial_history (m : ℕ) (H : ℝ) (hH : 1 ≤ H) (Mv Ms : ℕ → ℝ) :
  ∃ N : ℕ, ∃ K ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
  ∀ j ∈ Set.Ioo 0 j₀, ∀ L : ℕ, 1 ≤ L → ∀ β₀ β : ℝ≥0,
    β₀ ≤ β → (β : ℝ≥0∞) < criticalIntensity L →
    flowTime L β - flowTime L β₀ = K * Real.log (1 / j) →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
    let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
    let hsB (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := volumeBiased L b (finLift fun A =>
      volumeBiased L b (finLift fun C =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A (C.image (· + z))) /
          ((flowG L b ^ 2 * chiReal L b * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2))
    (∀ b ∈ Set.Icc β₀ β,
      j / H ≤ flowLambda L b ∧ flowLambda L b ≤ H * j ∧
      H⁻¹ ≤ flowG L b ∧ flowG L b ≤ H ∧ H⁻¹ ≤ flowV L b ∧ flowV L b ≤ H ∧
      |gRate L b| + |vRate L b| + |uRate L b| ≤ H * j ∧
      |timeDeriv L (flowLambda L) b| ≤ H * j ^ 2 ∧
      eta1 L b + eta2 L b + (⨆ k, markVariance L b k) ≤ ENNReal.ofReal (H * j) ∧
      (∀ n : ℕ, 1 ≤ n → n ≤ N →
        volumeMoment L b n ≤ ENNReal.ofReal (Mv n * chiReal L b * zetaReal L b ^ (n - 1)) ∧
        twoPointMoment L b (2 * n) + sigmaMoment L b (2 * n) ≤ Ms n * corrLength L b ^ (2 * n)) ∧
      boundaryMass L b ≤ ENNReal.ofReal (H * j ^ (3 / 5 : ℝ)) ∧
      (∫⁻ k, ENNReal.ofReal (phi L b k ^ 4) ∂nuMeasure L b) ≤ ENNReal.ofReal H ∧
      (∀ k, torusFreqNorm k * corrLength L b ≤ 2 * j ^ (-(1 / 128 : ℝ)) →
        err b k ≤ ENNReal.ofReal (H * j ^ (1 / 288 : ℝ))) ∧
      (∀ k, j ^ (-(1 / 128 : ℝ)) < torusFreqNorm k * corrLength L b →
        op b k (B b) ≤ ENNReal.ofReal (H * j ^ (1 / 288 : ℝ))) ∧
      (∀ k, op b k (B b) ≤ 33 / 32) ∧
      (∫⁻ k, hsB b k ∂nuMeasure L b) ≤ ENNReal.ofReal (H / flowG L b ^ 4)) →
    ∀ (θ : UnitAddTorus (Fin 6)) (c : ℝ), 0 < c → c ≤ phi L β θ →
    torusFreqNorm θ * corrLength L β ≤ 2 * j ^ (-(1 / 128 : ℝ)) →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let X := fourierMark θ
    let inner := clusterInner L β
    let cov := IsCovariant θ
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    ∀ f g : Set (Fin 6 → ℤ) → ℂ, cov f → cov g →
    (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
      max ‖f A‖ ‖g A‖ ≤ 1 + normalizedVolume L β A ^ m) →
    Integrable (fun q => conj (f q.1) * contactOperator L β g q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (f q.1) * X q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (X q.1) * g q.1) (rootedLaw L β) ∧
    ‖inner f (contactOperator L β g) - (a β : ℂ) * inner f X * inner X g‖ ≤ C / c * j ^ (1 / 600 : ℝ) := by
  exact polynomial_attachment_on_initial_history_of_inputs
    (fun L hL β hβ θ f g F G hfCov hgCov hf hg =>
      bounded_marks_boundary_pairing hL hβ θ f g F G hfCov hgCov hf hg)
    m H hH Mv Ms

end Z6
