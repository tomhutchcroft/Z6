module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.CycleProfilesOnInitialHistoryAux

/-! # Cycle profiles on an initial history -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem cycle_profiles_on_initial_history_of_inputs
    (h_scalar_profile_on_initial_history :
      ∀ (H : ℝ) (hH : 1 ≤ H) (Mv Ms : ℕ → ℝ),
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
        (∀ b ∈ Set.Icc β₀ β,
          |xiSqReal L b / xiSqReal L β / Real.exp (flowTime L b - flowTime L β) - 1| ≤ C * j * Real.log (1 / j)) ∧
        ∀ θ : UnitAddTorus (Fin 6), let R := max 1 (torusFreqNorm θ * corrLength L β)
        R ≤ 4 * j ^ (-(1 / 128 : ℝ)) →
        let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
        let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
        Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
        |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| ≤ C * R ^ 4 * Real.sqrt j ∧
        |a β - 1| ≤ C * R ^ 4 * j * Real.log (1 / j) ∧
        ψ β θ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ β θ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ β θ)
    (h_polynomial_attachment_on_initial_history :
      ∀ (m : ℕ) (H : ℝ) (hH : 1 ≤ H) (Mv Ms : ℕ → ℝ),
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
        ‖inner f (contactOperator L β g) - (a β : ℂ) * inner f X * inner X g‖ ≤ C / c * j ^ (1 / 600 : ℝ))
    (h_volume_marked_profiles_on_initial_history :
      ∀ (H : ℝ) (hH : 1 ≤ H) (Mv Ms : ℕ → ℝ),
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
        let Ω := j ^ (-(1 / 1000000 : ℝ))
        (∀ b ∈ Set.Icc β₀ β, ∀ θ : UnitAddTorus (Fin 6),
        let X := fourierMark θ
        let Z := normalizedVolume L b
        let D (j : ℕ) := finLift (attachRate L b j)
        let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
        let inner := clusterInner L b
        let f₁ (A : Set (Fin 6 → ℤ)) := Z A * (D 1 A - 1) * ‖X A‖ ^ 2
        let e₁ := volumeBiasedReal L b f₁ + 2 * (inner (ZX 1) (markResidual L b θ)).re
        let f₂ (A : Set (Fin 6 → ℤ)) := Z A ^ 2 * (D 1 A - 1) * ‖X A‖ ^ 2
        let f₃ (A : Set (Fin 6 → ℤ)) := Z A * (D 2 A - 1 - vRate L b / 3) * ‖X A‖ ^ 2
        let e₂ := 2 * volumeBiasedReal L b f₂ + volumeBiasedReal L b f₃ +
          2 * (inner (ZX 2) (markResidual L b θ)).re
        Integrable (fun q => f₁ q.1) (rootedLaw L b) ∧
        Integrable (fun q => conj (ZX 1 q.1) * markResidual L b θ q.1) (rootedLaw L b) ∧
        Integrable (fun q => f₂ q.1) (rootedLaw L b) ∧
        Integrable (fun q => f₃ q.1) (rootedLaw L b) ∧
        Integrable (fun q => conj (ZX 2 q.1) * markResidual L b θ q.1) (rootedLaw L b) ∧
        |e₁| + |e₂| ≤ C * Real.sqrt j) ∧
        (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
        let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
          ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
        (∀ y ∈ Set.Icc β₀ β, flowTime L y = flowTime L β - Real.log (1 / j) →
          |(markedKernelHat L y θ).re / phi L y θ ^ 2 - 1| ≤ C * Ω ^ 2 * j / flowV L y) ∧
        Φ β < ⊤ ∧ |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| ≤ C * j ^ (1 / 32 : ℝ) ∧
        |(Φ β).toReal / phi L β θ ^ 2 - 1 - 2 * ψ β θ| ≤ C * j ^ (2 / 100000 : ℝ)) ∧
        (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
        (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
        let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
          (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
        ∀ y ∈ Set.Icc β₀ β, flowTime L y = flowTime L β - Real.log (1 / j) →
          ‖Q y / (∏ i, (phi L y (k i) : ℂ)) - 1‖ ≤ C * Ω ^ 2 * j / flowV L y) ∧
        ∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
        (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
        let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
          (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
        Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
          (rootedLaw L β) ∧
        ‖Q β - (∏ i, ψ β (k i) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ))
    (h_square_profile_on_initial_history :
      ∀ (H : ℝ) (hH : 1 ≤ H) (Mv Ms : ℕ → ℝ),
      ∃ N : ℕ, ∃ K ≥ (1 : ℝ), ∃ C > (0 : ℝ), ∃ R₀ > (0 : ℝ), (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000 ∧ ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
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
        let a (b : ℝ≥0) := chiReal L b ^ 3 / corrLength L b ^ 6
        (∀ b ∈ Set.Icc β₀ β, a b ≤ Real.exp (C * j * |Real.log (chiReal L b / chiReal L β)|) * a β) ∧
        (∀ h : ℝ, 0 < h → h ≤ K * Real.log (1 / j) →
            (∫⁻ k in {k | R₀ * Real.exp ((1 + C * j) * h / 2) ≤ torusFreqNorm k * corrLength L β},
              ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal (C *
              (Real.exp (-h / 3 + C * j * h) + Real.exp (-(K * Real.log (1 / j))) + j ^ (1 / 8 : ℝ)))) ∧
        let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
          twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
        let Δ (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b
        square β < ⊤ ∧ |Δ β / flowLambda L β - 1| ≤ C * j ^ (1 / 4000000 : ℝ))
    (H : ℝ) (hH : 1 ≤ H) (Mv Ms : ℕ → ℝ) :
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
    let Ω := j ^ (-(1 / 1000000 : ℝ))
    (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
      ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
    let u := normalizedMark L β θ
    let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
    (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
      (rootedLaw L β)) ∧
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    err β θ < ⊤ ∧ Φ β < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |a β - 1| +
       |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
       |(Φ β).toReal / phi L β θ ^ 2 - 1 - 2 * ψ β θ| + (err β θ).toReal ≤ C * j ^ (2 / 100000 : ℝ) ∧
    ‖p 1 - (ψ β θ : ℂ)‖ + ‖p 2 - (ψ β θ * (1 + 2 * ψ β θ) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ) ∧
    markVariance L β θ ≤ ENNReal.ofReal (C * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
    (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
    (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
    let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
      (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
    Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
      (rootedLaw L β) ∧
    ‖Q β - (∏ i, ψ β (k i) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ)) ∧
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let Δ (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b
    square β < ⊤ ∧ |Δ β / flowLambda L β - 1| ≤ C * j ^ (1 / 4000000 : ℝ) := by
  classical
  obtain ⟨Ns, Ks, hKs, Cs, hCs, js, hjs, scalar⟩ :=
    h_scalar_profile_on_initial_history H hH Mv Ms
  obtain ⟨Np, Kp, hKp, Cp, hCp, jp, hjp, polynomial⟩ :=
    h_polynomial_attachment_on_initial_history 2 H hH Mv Ms
  obtain ⟨Nm, Km, hKm, Cm, hCm, jm, hjm, marked⟩ :=
    h_volume_marked_profiles_on_initial_history H hH Mv Ms
  obtain ⟨Nq, Kq, hKq, Cq, hCq, R₀, hR₀, hR₀small, jq, hjq, square_profile⟩ :=
    h_square_profile_on_initial_history H hH Mv Ms
  -- Each transfer can choose its own moment order and history length.
  let N := max (max Ns Np) (max Nm Nq)
  let K := max (max Ks Kp) (max Km Kq)
  let j₀ := min (min js jp) (min jm jq)
  let C := 128 * Cs + 4 * Cm + H + Cq + 1
  have hH₀ : 0 < H := zero_lt_one.trans_le hH
  refine ⟨N, K, hKs.trans ((le_max_left _ _).trans (le_max_left _ _)),
    C, by dsimp [C]; positivity, j₀, ⟨lt_min (lt_min hjs.1 hjp.1) (lt_min hjm.1 hjq.1),
      ((min_le_left _ _).trans (min_le_left _ _)).trans_lt hjs.2⟩, ?_⟩
  intro j hj L hL β₀ β hβ₀ hβ ht Mark size op B ψ err hsB hist Ω
  have hj₁ : j < 1 := hj.2.trans
    (((min_le_left _ _).trans (min_le_left _ _)).trans_lt hjs.2)
  have hlog : 0 < Real.log (1 / j) := Real.log_pos ((lt_div_iff₀ hj.1).2 (by simpa using hj₁))
  have window {k : ℝ} (hk : 1 ≤ k) (hkK : k ≤ K) :
      ∃ b ∈ Set.Icc β₀ β, flowTime L β - flowTime L b = k * Real.log (1 / j) := by
    refine Auxiliary138.time_window_start hβ₀ hβ (fun b hb => ?_)
      (mul_nonneg (zero_le_one.trans hk) hlog.le) ?_
    · exact (inv_pos.mpr hH₀).trans_le (hist b hb).2.2.1
    · rw [ht]
      exact mul_le_mul_of_nonneg_right hkK hlog.le
  -- The shorter histories inherit every bound, with moments restricted to the needed order.
  have restrict (n : ℕ) (hn : n ≤ N) {b₀ : ℝ≥0} (hb₀ : β₀ ≤ b₀)
      (b : ℝ≥0) (hb : b ∈ Set.Icc b₀ β) :=
    match hist b ⟨hb₀.trans hb.1, hb.2⟩ with
    | ⟨hLambdaLo, hLambdaHi, hGlo, hGhi, hVlo, hVhi, hrate, hLambdaRate, heta, hmom, hrest⟩ =>
      And.intro hLambdaLo (And.intro hLambdaHi (And.intro hGlo (And.intro hGhi
        (And.intro hVlo (And.intro hVhi (And.intro hrate (And.intro hLambdaRate (And.intro heta
          (And.intro (fun m (hm₁ : 1 ≤ m) (hm₂ : m ≤ n) => hmom m hm₁ (hm₂.trans hn)) hrest)))))))))
  obtain ⟨bs, hbs, hts⟩ := window hKs ((le_max_left _ _).trans (le_max_left _ _))
  obtain ⟨bp, hbp, htp⟩ := window hKp ((le_max_right _ _).trans (le_max_left _ _))
  obtain ⟨bm, hbm, htm⟩ := window hKm ((le_max_left _ _).trans (le_max_right _ _))
  obtain ⟨bq, hbq, htq⟩ := window hKq ((le_max_right _ _).trans (le_max_right _ _))
  have hs := scalar j ⟨hj.1, hj.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))⟩
    L hL bs β hbs.2 hβ hts (restrict Ns ((le_max_left _ _).trans (le_max_left _ _)) hbs.1)
  have hp := polynomial j ⟨hj.1, hj.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))⟩
    L hL bp β hbp.2 hβ htp (restrict Np ((le_max_right _ _).trans (le_max_left _ _)) hbp.1)
  have hm := marked j ⟨hj.1, hj.2.trans_le ((min_le_right _ _).trans (min_le_left _ _))⟩
    L hL bm β hbm.2 hβ htm (restrict Nm ((le_max_left _ _).trans (le_max_right _ _)) hbm.1)
  have hq := square_profile j ⟨hj.1, hj.2.trans_le ((min_le_right _ _).trans (min_le_right _ _))⟩
    L hL bq β hbq.2 hβ htq (restrict Nq ((le_max_right _ _).trans (le_max_right _ _)) hbq.1)
  have hβmem : β ∈ Set.Icc β₀ β := ⟨hβ₀, le_rfl⟩
  have hCqC : Cq ≤ C := by dsimp only [C]; linarith only [hCs, hCm, hH₀]
  have hCmC : Cm ≤ C := by dsimp only [C]; linarith only [hCs, hCm, hH₀, hCq]
  let e := j ^ (2 / 100000 : ℝ)
  have he : 0 < e := Real.rpow_pos_of_pos hj.1 _
  refine ⟨?_, ?_, hq.2.2.1, hq.2.2.2.trans
    (mul_le_mul_of_nonneg_right hCqC (Real.rpow_nonneg hj.1.le _))⟩
  · intro θ hθ ω a Φ u p
    let x := torusFreqNorm θ * corrLength L β
    have hwide : x ≤ 2 * j ^ (-(1 / 128 : ℝ)) :=
      hθ.trans (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hj.1 hj₁.le (by norm_num)) (by norm_num))
    have hR : max 1 x ≤ 2 * j ^ (-(1 / 128 : ℝ)) := by
      refine max_le (le_trans ?_ (le_mul_of_one_le_right (by norm_num) ?_)) hwide
      · norm_num
      · rw [← Real.rpow_zero j]
        exact Real.rpow_le_rpow_of_exponent_ge hj.1 hj₁.le (by norm_num)
    have hR' := hR.trans (mul_le_mul_of_nonneg_right
      (by norm_num : (2 : ℝ) ≤ 4) (Real.rpow_nonneg hj.1.le (-(1 / 128 : ℝ))))
    obtain ⟨hsum, hrec, ha, hφlower, _, _⟩ := hs.2 θ hR'
    obtain ⟨_, hΦfin, hqerr, hΦerr⟩ := hm.2.1 θ hθ
    obtain ⟨_, _, _, _, _, _, _, _, hvariance, _, _, _, hoperator, _⟩ := hist β hβmem
    have hΦeq : Φ β = volumeBiased L β (fun A => ENNReal.ofReal
        (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2)) := by
      simp only [Φ, Real.toNNReal_coe]
    have hpoly (hφ : 0 < phi L β θ) :=
      fun f g hf hg hb => ((hp θ (phi L β θ) hφ le_rfl hwide).2 f g hf hg hb).2.2.1
    obtain ⟨hi, herrfin, hprofile, hp', hv⟩ :=
      Auxiliary138.single_frequency hβ hj.1 hj₁.le hH₀ hCs hCm hCq hR (Auxiliary138.point_profile x)
        hφlower hrec ha hqerr hΦeq hΦerr (hoperator θ hwide) hvariance hpoly
    exact ⟨hi, hsum, herrfin, hΦfin, hprofile, hp', hv⟩
  · intro k hk hkball Q
    have h := hm.2.2.2 k hk hkball
    exact ⟨h.1, h.2.trans (mul_le_mul_of_nonneg_right hCmC he.le)⟩

end Z6
