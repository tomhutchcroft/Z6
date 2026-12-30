module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec8
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
import Z6.Proofs.VolumeMarkedProfilesOnInitialHistoryAux
import Z6.Proofs.ThreeMarkProductProfileAux
import Z6.Proofs.CycleProfilesOnInitialHistoryAux
import Z6.Proofs.ScalarProfileOnInitialHistoryAux
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Proofs.MarkedKernelRatioProfile
import Z6.Assembly.PhiBounds
import Z6.Assembly.FlowGFlowVBounds

/-!
# The volume-marked initial-history transfer

Apply both input profiles on trailing subintervals, then use the three differential equations on
the final logarithmic interval.
-/

public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
open Auxiliary1336

theorem volume_marked_profiles_on_initial_history_of_inputs_v2
    (h_volume_marked_two_point_ratio_flow : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let X := fourierMark θ
    let Z := normalizedVolume L β
    let D (j : ℕ) := finLift (attachRate L β j)
    let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
    let inner := clusterInner L β
    let f₁ (A : Set (Fin 6 → ℤ)) := Z A * (D 1 A - 1) * ‖X A‖ ^ 2
    let e₁ := volumeBiasedReal L β f₁ + 2 * (inner (ZX 1) (markResidual L β θ)).re
    let q (b : ℝ) := (markedKernelHat L b.toNNReal θ).re
    let ratio (b : ℝ) := q b / phi L b.toNNReal θ ^ 2
    Integrable (fun q => f₁ q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (ZX 1 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
    DifferentiableWithinAt ℝ ratio (Set.Ici 0) β ∧
    timeDeriv L ratio β = -vRate L β * ratio β + e₁ / phi L β θ ^ 2)
    (h_twice_volume_marked_ratio_flow : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    let X := fourierMark θ
    let Z := normalizedVolume L β
    let D (j : ℕ) := finLift (attachRate L β j)
    let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
    let inner := clusterInner L β
    let f₂ (A : Set (Fin 6 → ℤ)) := Z A ^ 2 * (D 1 A - 1) * ‖X A‖ ^ 2
    let f₃ (A : Set (Fin 6 → ℤ)) := Z A * (D 2 A - 1 - vRate L β / 3) * ‖X A‖ ^ 2
    let e₂ := 2 * volumeBiasedReal L β f₂ + volumeBiasedReal L β f₃ +
      2 * (inner (ZX 2) (markResidual L β θ)).re
    let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
      ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
    let ratio (b : ℝ) := (Φ b).toReal / phi L b.toNNReal θ ^ 2
    Integrable (fun q => f₂ q.1) (rootedLaw L β) ∧
    Integrable (fun q => f₃ q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (ZX 2 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
    Φ β < ⊤ ∧ Integrable (fun q => conj (ZX 1 q.1) * contactOperator L β (ZX 1) q.1)
      (rootedLaw L β) ∧
    DifferentiableWithinAt ℝ ratio (Set.Ici 0) β ∧
    timeDeriv L ratio β + (1 + 2 * vRate L β) * ratio β =
      ((1 + vRate L β / 3) * (markedKernelHat L β θ).re +
        2 * (inner (ZX 1) (contactOperator L β (ZX 1))).re + e₂) / phi L β θ ^ 2)
    (h_three_mark_normalized_evolution_bound : ∀ (MZ : ℝ),
  ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A ^ 2)) ≤ ENNReal.ofReal MZ →
    ∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
    let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
      (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
    let denom (b : ℝ≥0) := ∏ i, phi L b (k i)
    let ratio (b : ℝ) := Q b.toNNReal / (denom b.toNNReal : ℂ)
    Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
      (rootedLaw L β) ∧
    (∀ i, markVariance L β (k i) < ⊤) ∧
    ∃ D : ℂ, HasDerivWithinAt ratio (((derivWithin (flowTime L) (Set.Ici 0) (β : ℝ) : ℝ) : ℂ) * D)
      (Set.Ici 0) (β : ℝ) ∧
      ‖D‖ ≤ C * (|vRate L β| + ∑ i, Real.sqrt ((markVariance L β (k i)).toReal)) / denom β)
    (h_marked_kernel_displacement_second_moment : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let m z := ‖latticeEuclid z‖ ^ 2 * markedKernel L β z
    Summable m ∧ (∑' z, m z) ≤ 4 * xiSqReal L β / flowV L β ∧
    ∀ θ : UnitAddTorus (Fin 6), Summable (fun z => (markedKernel L β z : ℂ) • mFourier z θ) ∧
      0 ≤ 1 - (markedKernelHat L β θ).re ∧
      1 - (markedKernelHat L β θ).re ≤ 2 * torusFreqNorm θ ^ 2 * xiSqReal L β / flowV L β)
    (h_scalar_profile_on_initial_history : ∀ (H : ℝ) (_hH : 1 ≤ H) (Mv Ms : ℕ → ℝ),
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
    (h_polynomial_attachment_on_initial_history : ∀ (m : ℕ) (H : ℝ) (_hH : 1 ≤ H) (Mv Ms : ℕ → ℝ),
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
    (_h_volume_marked_evolution_error_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let X := fourierMark θ
    let Z := normalizedVolume L β
    let D (j : ℕ) := finLift (attachRate L β j)
    let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
    let inner := clusterInner L β
    let f₁ (A : Set (Fin 6 → ℤ)) := Z A * (D 1 A - 1) * ‖X A‖ ^ 2
    let e₁ := volumeBiasedReal L β f₁ + 2 * (inner (ZX 1) (markResidual L β θ)).re
    let f₂ (A : Set (Fin 6 → ℤ)) := Z A ^ 2 * (D 1 A - 1) * ‖X A‖ ^ 2
    let f₃ (A : Set (Fin 6 → ℤ)) := Z A * (D 2 A - 1 - vRate L β / 3) * ‖X A‖ ^ 2
    let e₂ := 2 * volumeBiasedReal L β f₂ + volumeBiasedReal L β f₃ +
      2 * (inner (ZX 2) (markResidual L β θ)).re
    Integrable (fun q => f₁ q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (ZX 1 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
    Integrable (fun q => f₂ q.1) (rootedLaw L β) ∧
    Integrable (fun q => f₃ q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (ZX 2 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
    |e₁| + |e₂| ≤ C * Real.sqrt (flowLambda L β))
    (_h_marked_kernel_ratio_profile : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    let H := Real.log (1 / d)
    ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    let R (b : ℝ) := (markedKernelHat L b.toNNReal θ).re / phi L b.toNNReal θ ^ 2
    (∀ b : ℝ≥0, b ≤ β → flowTime L β - H ≤ flowTime L b →
        Ω ^ (-2 : ℤ) / C ≤ phi L b θ ∧ |timeDeriv L R b| ≤ C * Ω ^ 4 * Real.sqrt d) ∧
    (∀ y : ℝ≥0, y ≤ β → flowTime L y = flowTime L β - H →
        |R y - 1| ≤ C * Ω ^ 2 * d / flowG L β ^ 2) ∧
    |R β - 1| ≤ C * d ^ (1 / 32 : ℝ))
    (_h_twice_volume_marked_ratio_profile : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
    let ψ := F22.psiAtFrequency L β
    let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
      ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
    let Y (b : ℝ) := (Φ b).toReal / phi L b.toNNReal θ ^ 2
    let u := normalizedMark L β θ
    let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
    (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
      (rootedLaw L β)) ∧
    (∀ b : ℝ≥0, b ≤ β → flowTime L β - H ≤ flowTime L b → Φ b < ⊤ ∧
      |timeDeriv L Y b + Y b - 1 - 2 * phi L b θ ^ 2| ≤
        C * (Ω ^ 6 * d ^ (1 / 600 : ℝ) + d ^ (1 / 32 : ℝ))) ∧
    |Y β - 1 - 2 * ψ θ| ≤ C * d ^ (2 / 100000 : ℝ) ∧
    ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤
      C * d ^ (2 / 100000 : ℝ))
    (_h_three_mark_product_profile : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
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
    let ψ := F22.psiAtFrequency L β
    ∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
    (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
    let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
      (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
    Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
      (rootedLaw L β) ∧
    ‖Q β - (∏ i, ψ (k i) : ℝ)‖ ≤ C * d ^ (2 / 100000 : ℝ))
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
    ‖Q β - (∏ i, ψ β (k i) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ) := by
  -- The stopped-history versions require stronger hypotheses. Reproduce their
  -- local estimates here using the moment, variance and scalar assumptions.
  obtain ⟨Ns, Ks, hKs, A, ha, r, hr, scalar⟩ := h_scalar_profile_on_initial_history H hH Mv Ms
  obtain ⟨Np, Kp, hKp, P, hp, u, hu, poly⟩ :=
    h_polynomial_attachment_on_initial_history 1 H hH Mv Ms
  let M := max 1 (max (Mv 3) (Mv 5))
  have hM : 0 < M := zero_lt_one.trans_le (le_max_left _ _)
  have hH0 := zero_lt_one.trans_le hH
  obtain ⟨D, hd, evolution⟩ := h_three_mark_normalized_evolution_bound M
  let E := 8 * Real.sqrt M * Real.sqrt H
  have he : 0 < E := by unfold E; positivity
  let C := 6004 + E
  have hc : 6004 ≤ C := le_add_of_nonneg_right he.le
  obtain ⟨j₀, hj₀, small⟩ := choose_small (256 * A + P + M + D + H + E) A
    (min r u) ha (lt_min hr.1 hu.1)
  refine ⟨Ns + Np + 5, Ks + Kp + 1, by linarith, C, by linarith, j₀, hj₀, ?_⟩
  intro j hj L hL β₀ β hle hβ ht Mark size op B ψ err hsB hist Ω
  obtain ⟨hju, hbig, ho, hcut, hinit, hscale, bd⟩ := small j hj
  change 256 * A + P + M + D + H + E ≤ Ω at hbig
  change 2 ≤ Ω at ho
  change 2 * Ω ≤ _ at hcut
  let δ := j ^ (1 / 32 : ℝ)
  let η := j ^ (1 / 600 : ℝ)
  let ε := j ^ (2 / 100000 : ℝ)
  change Budget j Ω δ η ε at bd
  have hj0 := hj.1
  have hlog : 0 ≤ Real.log (1 / j) := Real.log_nonneg ((one_le_div hj0).mpr bd.hj1)
  have crit (b : ℝ≥0) (h : b ≤ β) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr h).trans_lt hβ
  have mono (b : ℝ≥0) (h : b ≤ β) := Auxiliary269.time_mono h (susceptibility_lt_top hβ).ne
  have hG (b : ℝ≥0) (h : b ∈ Set.Icc β₀ β) := (flowG_flowV_bounds hL (crit b h.2)).1
  have hV (b : ℝ≥0) (h : b ∈ Set.Icc β₀ β) := (flowG_flowV_bounds hL (crit b h.2)).2.2.1
  have pos (b : ℝ≥0) (h : b ∈ Set.Icc β₀ β) :=
    Auxiliary447.positive_of_lambda ((div_pos hj0 hH0).trans_le (hist b h).1)
  have hH' : H ≤ Ω := by linarith only [ha, hp, hM, hd, he, hbig]
  have hE : E ≤ Ω := by linarith only [ha, hp, hM, hd, hH, hbig]
  have hM' : M ≤ Ω := by linarith only [ha, hp, hd, he, hH, hbig]
  have rate (b : ℝ≥0) (h : b ∈ Set.Icc β₀ β) : |vRate L b| ≤ Ω * Real.sqrt j :=
    by
      refine le_trans ?_ (mul_le_mul hH' bd.hjr hj0.le (by linarith))
      linarith only [(hist b h).2.2.2.2.2.2.1, abs_nonneg (gRate L b), abs_nonneg (uRate L b)]
  have hv (b : ℝ≥0) (h : b ∈ Set.Icc β₀ β) := (hist b h).2.2.2.2.2.2.2.2.1
  have mom (b : ℝ≥0) (h : b ∈ Set.Icc β₀ β) := (hist b h).2.2.2.2.2.2.2.2.2.1
  have m2 (b : ℝ≥0) (h : b ∈ Set.Icc β₀ β) := Auxiliary1336.normalize (Mv := Mv)
    (crit b h.2) hM.le 2 ((le_max_left _ _).trans (le_max_right _ _))
    (mom b h 3 (by decide) (by omega)).1
  have mm (b : ℝ≥0) (h : b ∈ Set.Icc β₀ β) := moment_sq (crit b h.2) (m2 b h)
  have er (b : ℝ≥0) (h : b ∈ Set.Icc β₀ β) := errors hL (crit b h.2) hM (mul_nonneg hH0.le hj0.le)
    (m2 b h) (Auxiliary1336.normalize (Mv := Mv) (crit b h.2) hM.le 4
      ((le_max_right _ _).trans (le_max_right _ _)) (mom b h 5 (by decide) (by omega)).1) (hv b h)
  have heq : 8 * Real.sqrt M * Real.sqrt (H * j) = E * Real.sqrt j := by
    rw [Real.sqrt_mul hH0.le, ← mul_assoc]
  refine ⟨?_, ?_⟩
  · intro b h θ
    obtain ⟨a, a', c, c', d, e⟩ := er b h θ
    rw [heq] at e
    exact ⟨a, a', c, c', d, e.trans (mul_le_mul_of_nonneg_right
      (show E ≤ C by unfold C; linarith) (Real.sqrt_nonneg _))⟩
  -- The scalar and attachment histories both fit before every evaluation point.
  obtain ⟨s, hs, hts⟩ := Auxiliary138.time_window_start hle hβ hG hlog (by
    rw [ht]
    exact le_mul_of_one_le_left hlog (by linarith only [hKs, hKp]))
  have mem (y : ℝ≥0) (hy : y ∈ Set.Icc s β) : y ∈ Set.Icc β₀ β := ⟨hs.1.trans hy.1, hy.2⟩
  have hbt : β ∈ Set.Icc s β := ⟨hs.2, le_rfl⟩
  have hst : s ∈ Set.Icc s β := ⟨le_rfl, hs.2⟩
  have prev (y : ℝ≥0) (hy : y ∈ Set.Icc s β) (K : ℝ) (hK : 1 ≤ K) (hK' : K ≤ Ks + Kp) :
      ∃ x ∈ Set.Icc β₀ y, flowTime L y - flowTime L x = K * Real.log (1 / j) := by
    have hys := Auxiliary269.time_mono hy.1 (susceptibility_lt_top (crit y hy.2)).ne
    exact Auxiliary138.time_window_start (mem y hy).1 (crit y hy.2)
      (fun z hz => hG z ⟨hz.1, hz.2.trans hy.2⟩) (mul_nonneg (by linarith only [hK]) hlog)
      (by linarith only [ht, hts, hys, mul_le_mul_of_nonneg_right hK' hlog])
  choose xs hxs htxs using fun y hy => prev y hy Ks hKs (by linarith only [hKp])
  choose xp hxp htxp using fun y hy => prev y hy Kp hKp (by linarith only [hKs])
  have sc (y : ℝ≥0) (hy : y ∈ Set.Icc s β) :=
    scalar j ⟨hj0, (lt_min_iff.mp hju).1⟩ L hL (xs y hy) y (hxs y hy).2 (crit y hy.2)
      (htxs y hy) (by
        intro b hb
        obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,m,t⟩ :=
          hist b ⟨(hxs y hy).1.trans hb.1, hb.2.trans hy.2⟩
        exact ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,fun n hn hn' => m n hn (by omega),t⟩)
  have pc (y : ℝ≥0) (hy : y ∈ Set.Icc s β) :=
    poly j ⟨hj0, (lt_min_iff.mp hju).2⟩ L hL (xp y hy) y (hxp y hy).2 (crit y hy.2)
      (htxp y hy) (by
        intro b hb
        obtain ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,m,t⟩ :=
          hist b ⟨(hxp y hy).1.trans hb.1, hb.2.trans hy.2⟩
        exact ⟨a₁,a₂,a₃,a₄,a₅,a₆,a₇,a₈,a₉,fun n hn hn' => m n hn (by omega),t⟩)
  have ordered (a b : ℝ≥0) (hb : b ∈ Set.Icc β₀ β) (ha : a ≤ β)
      (hab : flowTime L a ≤ flowTime L b) : a ≤ b := by
    by_contra! h
    exact hab.not_gt (Auxiliary755.flowTime_lt_of_flowG_pos (a := b) (b := a)
      (pos b hb).1 (NNReal.coe_lt_coe.mpr h) (by simpa using crit a ha) (hG b hb))
  have unique (y : ℝ≥0) (hy : y ∈ Set.Icc β₀ β)
      (hty : flowTime L y = flowTime L β - Real.log (1 / j)) : y = s :=
    le_antisymm (ordered y s hs hy.2 (by linarith only [hts, hty]))
      (ordered s y hy hs.2 (by linarith only [hts, hty]))
  have hxs' : xs β hbt ≤ s := by
    apply ordered _ _ hs (hxs β hbt).2
    linarith only [htxs β hbt, hts, le_mul_of_one_le_left hlog hKs]
  have scale (y : ℝ≥0) (hy : y ∈ Set.Icc s β) := (sc β hbt).1 y ⟨hxs'.trans hy.1, hy.2⟩
  have hx := (pos β ⟨hle, le_rfl⟩).2
  let low (θ : T) := torusFreqNorm θ * corrLength L β ≤ 2 * Ω
  have rad (y : ℝ≥0) (hy : y ∈ Set.Icc s β) (θ : T) (hf : low θ) :=
    scale_bound hx hf (scale y hy) hscale
  have init (θ : T) (hf : low θ) := by
    have hh := rad s hst θ hf
    rw [← neg_sub, hts, one_div, Real.log_inv, neg_neg, Real.exp_log hj0] at hh
    obtain ⟨_, hq, hq'⟩ := (h_marked_kernel_displacement_second_moment L hL s (crit s hs.2)).2.2 θ
    exact Auxiliary1336.start hL (crit s hs.2) θ hh hinit hq hq'
  have ph (y : ℝ≥0) (hy : y ∈ Set.Icc s β) (θ : T) := phi_bounds hL (crit y hy.2) θ
  have ph0 (y : ℝ≥0) (hy : y ∈ Set.Icc s β) (θ : T) :=
    (ph y hy θ).2.2.1.trans_le (ph y hy θ).2.2.2
  have rr (y : ℝ≥0) (hy : y ∈ Set.Icc s β) (θ : T) (hf : low θ) :
      (torusFreqNorm θ * corrLength L y) ^ 2 ≤ 8 * Ω ^ 2 :=
    (rad y hy θ hf).trans (mul_le_of_le_one_right (by positivity)
      (Real.exp_le_one_iff.mpr (sub_nonpos.mpr (mono y hy.2))))
  have cut (y : ℝ≥0) (hy : y ∈ Set.Icc s β) (θ : T) (hf : low θ) :
      max 1 (torusFreqNorm θ * corrLength L y) ≤ 2 * j ^ (-(1 / 128 : ℝ)) :=
    max_le (by linarith only [ho, hcut]) (by nlinarith only [ho, hcut, rr y hy θ hf])
  have profiles (y : ℝ≥0) (hy : y ∈ Set.Icc s β) (θ : T) (hf : low θ) := by
    obtain ⟨_, hi, ha', hlo, _⟩ := (sc y hy).2 θ
      ((cut y hy θ hf).trans (by gcongr; norm_num))
    dsimp only at hlo
    rw [Auxiliary138.point_profile] at hlo
    have hsq := pow_le_pow_left₀ (by unfold torusFreqNorm corrLength; positivity)
      (show torusFreqNorm θ * corrLength L β ≤ 2 * Ω from hf) 2
    exact bd.scalar ha (by linarith only [hbig, hp, hM, hd, hH, he]) (rr y hy θ hf)
      rfl (ph0 y hy θ) (ph y hy θ).2.1 hi ha' hlo (by positivity)
      (by linarith only [hsq, sq_nonneg Ω]) (sub_nonpos.mpr (mono y hy.2))
      (radial_error (k := torusFreqNorm θ) hx (scale y hy))
  have hratio := bd.start_bound hH0 hH' (hist s hs).2.2.2.2.1
  have hconst : 1024 * Ω ^ 2 * j / flowV L s ≤ C * Ω ^ 2 * j / flowV L s := by
    have := hV s hs
    gcongr
    linarith only [hc]
  have her (y : ℝ≥0) (hy : y ∈ Set.Icc s β) (θ : T) :=
    (er y (mem y hy) θ).2.2.2.2.2.trans
      (heq.le.trans (mul_le_mul_of_nonneg_right hE (Real.sqrt_nonneg j)))
  refine ⟨?_, ?_⟩
  · intro θ hf Φ
    let R (t : ℝ) := (markedKernelHat L t.toNNReal θ).re / phi L t.toNNReal θ ^ 2
    have dr (y : ℝ≥0) (hy : y ∈ Set.Icc s β) :
        DifferentiableWithinAt ℝ R (Set.Ici 0) y ∧
        |timeDeriv L R y| ≤ 2 * Ω ^ 7 * Real.sqrt j := by
      have hb := crit y hy.2
      obtain ⟨_, _, hdiff, hder⟩ := h_volume_marked_two_point_ratio_flow L hL y hb θ
      simp only [Real.toNNReal_coe] at hder
      exact ⟨hdiff, bd.q_deriv (ph0 y hy θ) (profiles y hy θ hf).1
        (Auxiliary1202.marked_bound hb θ) (rate y (mem y hy))
        ((le_add_of_nonneg_right (abs_nonneg _)).trans (her y hy θ)) hder⟩
    have qr (y : ℝ≥0) (hy : y ∈ Set.Icc s β) :
        |(markedKernelHat L y θ).re / phi L y θ ^ 2 - 1| ≤ 1026 * δ := by
      have hm := motion hL (pos s hs).1 hy.1 (crit y hy.2) (f := R)
        (fun x h => dr x ⟨h.1, h.2.trans hy.2⟩)
      have hmove := hm.trans (bd.move (by decide) (by norm_num)
        ((sub_le_sub_right (mono y hy.2) _).trans_eq hts))
      simp only [R, Real.toNNReal_coe] at hmove
      exact (abs_sub_le _ _ _).trans ((add_le_add hmove
        ((init θ hf).1.trans hratio)).trans_eq (by ring))
    have finite : Φ β < ⊤ := by
      simp only [Φ, Real.toNNReal_coe]
      exact ((mm β ⟨hle, le_rfl⟩).2 θ).trans_lt ENNReal.ofReal_lt_top
    refine ⟨?_, finite, (qr β hbt).trans (mul_le_mul_of_nonneg_right
      (by linarith only [hc]) bd.hd), ?_⟩
    · intro y hy ht'
      rw [unique y hy ht']
      exact (init θ hf).1.trans hconst
    -- Compare the twice-marked ratio with the exact solution for the terminal frequency.
    let z := (torusFreqNorm θ * corrLength L β) ^ 2 / 12
    let Y (t : ℝ) := (Φ t).toReal / phi L t.toNNReal θ ^ 2
    have yb (y : ℝ≥0) (hy : y ∈ Set.Icc s β) : |Y y| ≤ Ω ^ 7 := by
      simp only [Y, Φ, Real.toNNReal_coe]
      exact bd.y_bound (ph0 y hy θ) (profiles y hy θ hf).1 ENNReal.toReal_nonneg
        ((ENNReal.toReal_le_of_le_ofReal hM.le ((mm y (mem y hy)).2 θ)).trans hM')
    have yd (y : ℝ≥0) (hy : y ∈ Set.Icc s β) :
        DifferentiableWithinAt ℝ Y (Set.Ici 0) y ∧
        |timeDeriv L Y y + Y y - 1 - 2 * ((1 + z *
          Real.exp (flowTime L y - flowTime L β))⁻¹) ^ 2| ≤ 6000 * ε := by
      have hb := crit y hy.2
      have hpos := ph0 y hy θ
      obtain ⟨_, _, _, _, _, hdiff, hder⟩ := h_twice_volume_marked_ratio_flow L hL y hb θ
      obtain ⟨hi, hac, _, hpP⟩ := profiles y hy θ hf
      let a := (∑' t, (sigmaLaw L y t : ℂ) • mFourier t θ).re / phi L y θ ^ 2
      let F (A : Set S) := (normalizedVolume L y A ^ 1 : ℂ) * fourierMark θ A
      obtain ⟨cov, hw, cmp⟩ := contact hb θ (a := a) (c := P / phi L y θ * η)
      have hpoly := (pc y hy θ _ hpos le_rfl ((le_max_right _ _).trans
        (cut y hy θ hf))).2 F F cov cov hw
      have hP : P ≤ Ω := by linarith only [hbig, ha, hM, hd, hH, he]
      have form := cmp (by simpa only [Real.toNNReal_coe] using hpoly.2.2.2)
      have hform : P / phi L y θ * η ≤ Ω ^ 4 * η := by
        rw [div_eq_mul_inv, show Ω ^ 4 = Ω * Ω ^ 3 by ring]
        exact mul_le_mul_of_nonneg_right (mul_le_mul hP hi (by positivity) (by linarith)) bd.hn
      simp only [Real.toNNReal_coe] at hac
      refine ⟨hdiff, bd.y_deriv hpos (ph y hy θ).2.1 hi (Auxiliary1202.marked_bound hb θ)
        (qr y hy) hac hpP (form.trans hform) (yb y hy) (rate y (mem y hy))
        ((le_add_of_nonneg_left (abs_nonneg _)).trans (her y hy θ)) ?_⟩
      exact hder
    have hy := damp hL (pos s hs).1 hs.2 hβ (z := z) (by unfold z; positivity) hj0 bd.hj1
      (mul_nonneg (by norm_num) bd.he) hts yd
    have hy' := hy.trans ((bd.finish (yb s hst)).trans (mul_le_mul_of_nonneg_right hc bd.he))
    unfold ψ
    rw [Auxiliary138.point_profile]
    simpa only [Y, Real.toNNReal_coe] using hy'
  -- The zero-frequency-sum condition supplies the quadratic initial error.
  have initialQ (k : Fin 3 → T) (hk : ∑ i, k i = 0) (hf : ∀ i, low (k i)) :=
    start_three (crit s hs.2) k hk hj0 (hV s hs)
      (fun i => (init (k i) (hf i)).2) (fun i => (ph s hst (k i)).2.1)
  refine ⟨?_, ?_⟩
  · intro k hk hf Q y hy ht'
    rw [unique y hy ht']
    exact (initialQ k hk hf).trans hconst
  intro k hk hf Q
  let p (y : ℝ≥0) := ∏ i, phi L y (k i)
  let F (x : ℝ) := Q x.toNNReal / (p x.toNNReal : ℂ)
  have evo (y : ℝ≥0) (hy : y ∈ Set.Icc s β) := evolution L hL y (crit y hy.2)
    (mm y (mem y hy)).1 k hk
  refine ⟨(evo β hbt).1, ?_⟩
  have hder (y : ℝ≥0) (hy : y ∈ Set.Icc s β) :
      0 < flowG L y ∧ ∃ d : ℂ, HasDerivWithinAt F
        ((derivWithin (flowTime L) (Set.Ici 0) (y : ℝ) : ℝ) * d) (Set.Ici 0) (y : ℝ) ∧
        ‖d‖ ≤ 4 * Ω ^ 11 * Real.sqrt j := by
    obtain ⟨d, hder, hn⟩ := (evo y hy).2.2
    refine ⟨hG y (mem y hy), d, hder, hn.trans (bd.slope k hd
      (by linarith only [hbig, ha, hp, hM, hH, he]) hH hH' (fun i => ph0 y hy (k i))
      (fun i => (profiles y hy (k i) (hf i)).1) (rate y (mem y hy)) ?_)⟩
    intro θ
    exact (le_iSup (markVariance L y) θ).trans ((le_add_left le_rfl).trans (hv y (mem y hy)))
  have hm : ‖Q β / (p β : ℂ) - Q s / (p s : ℂ)‖ ≤ 4 * δ := by
    have hvar := Auxiliary1203.variation hs.2 hβ (F := F) hder
    rw [mul_comm] at hvar
    simpa only [F, Real.toNNReal_coe] using hvar.trans (bd.move (by decide) (by norm_num) hts.le)
  have hi : ‖Q s / (p s : ℂ) - 1‖ ≤ 1024 * δ := by
    unfold p
    rw [Complex.ofReal_prod]
    exact (initialQ k hk hf).trans hratio
  have hp0 : 0 < p β := Finset.prod_pos fun i _ => ph0 β hbt (k i)
  have hp1 : p β ≤ 1 := Finset.prod_le_one₀ (fun i _ => (ph β hbt (k i)).1)
    (fun i _ => (ph β hbt (k i)).2.1)
  have hlast := Auxiliary1203.final_product hL hβ k (fun i => (profiles β hbt (k i) (hf i)).2.2.1)
  exact (bd.last hp0 hp1 hi hm hlast).trans
    (mul_le_mul_of_nonneg_right (by linarith only [hc]) bd.he)

end Z6
end
