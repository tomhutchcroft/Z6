module

public import Z6.Defs.Entry
public import Z6.Defs.Sec6

/-!
# Entry data for logarithmic histories

Constants and the finite orders to which they apply are arguments, chosen before the range
parameter. Time windows are pulled back to subcritical intensities by `flowTime`.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- Auxiliary for: entry:coarse, ana:endpoint-feedback -/
def EntryEarlyG (Cb : ℝ) (L : ℕ) : Prop :=
  ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L → 1 / 2 ≤ flowG L β

/-- Auxiliary for: entry:coarse, ana:energy, ana:row-tail
The energy uses the Fourier integral with the scaled torus measure, equivalently the rescaled
squared lattice norm. -/
def EntryBoundedEnergy (Cb CI : ℝ) (L : ℕ) : Prop :=
  ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    Integrable (fun θ => (markedKernelHat L β θ).re ^ 2) (nuMeasure L β) ∧
      markedSquareIntegral L β ≤ CI

/-- Auxiliary for: entry:coarse, ana:endpoint-feedback
The interaction in the convolution has finite support. -/
def EntryWeakThreeHalves (Cb Cweak : ℝ) (L : ℕ) : Prop :=
  ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    latticeWeakNorm L β (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)) ≤ ENNReal.ofReal Cweak

/-- Auxiliary for: entry:operator, ana:envelope#threshold-three-fifths
Fix a positive tolerance, then its scaled radius and threshold constant, then the range. -/
def EntryThreeFifthsThreshold (τ radius a : ℝ) (L : ℕ) : Prop :=
  0 < τ ∧ 0 < radius ∧ 0 < a ∧
  ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    ∀ θ, radius ≤ torusFreqNorm θ * corrLength L β →
      a * flowLambda L β ^ (3 / 5 : ℝ) ≤ phi L β θ → ‖markRayleigh L β θ‖ ≤ τ

/-- Auxiliary for: entry:coarse, op:scalar#initial-expansion.
The bound holds on [s₀/2, s₀] with one constant fixed before L. -/
def EntrySigmaFourthMoment (Cσ : ℝ) (L : ℕ) : Prop :=
  ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    Summable (fun z => ‖latticeEuclid z‖ ^ 4 * sigmaLaw L β z) ∧
      sigmaMoment L β 4 ≤ Cσ * corrLength L β ^ 4

namespace F22

/-- Auxiliary for: entry:operator, base:entry. -/
noncomputable def clusterOperatorNorm (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (F : ((Set (Fin 6 → ℤ)) → ℂ) → (Set (Fin 6 → ℤ)) → ℂ) : ℝ≥0∞ :=
  let size (f : Set (Fin 6 → ℤ) → ℂ) := (volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
  ⨆ f : clusterHilbert L β θ, ⨆ (_ : size f.1 ≤ 1), size (F f.1)

/-- Auxiliary for: entry:operator, base:entry. -/
noncomputable def psiAtFrequency (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℝ :=
  profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)))

/-- Auxiliary for: entry:operator, base:entry. The scalar attachment ratio uses the real transform of
the joining-pair law. -/
noncomputable def scalarAttachmentRatio (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℝ :=
  (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re / phi L β θ ^ 2

/-- Auxiliary for: entry:operator, base:entry. The error compares the alternating block with the
stated rank-one operator. -/
noncomputable def operatorProfileError (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℝ≥0∞ :=
  clusterOperatorNorm L β θ (fun f => markedBlock L β (fun _ _ _ _ => 1) f -
    (psiAtFrequency L β θ ^ 2) • markProjection L β θ f)

end F22

/-- Auxiliary for: entry:operator, eq:primitive-boundary, op:scalar, base:operator.
The boundary and integral bounds use an absolute constant. Fix the lookbacks before choosing the
profile constant and L. -/
def EntryOperatorProfiles (Cb Cabs Klook C : ℝ) (L : ℕ) : Prop :=
  ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    let j := entryJ L
    let Ω := j ^ (-(1 / 128 : ℝ))
    let ξ := corrLength L β
    let B := markedBlock L β (fun _ _ _ _ => 1)
    let hsB θ := volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D =>
      ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
        markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
        ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
    Cb * entryR L ≤ flowTime L β - Klook * Real.log (1 / j) ∧
    boundaryMass L β ≤ ENNReal.ofReal (Cabs * j ^ 2) ∧
    (∀ θ, let R := max 1 (torusFreqNorm θ * ξ)
      R ≤ 4 * Ω →
      let ψ := F22.psiAtFrequency L β θ
      Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
      ψ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ ∧
      |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * ξ) ^ 2 / 12| ≤ C * R ^ 4 * Real.sqrt j ∧
      |F22.scalarAttachmentRatio L β θ - 1| ≤ C * R ^ 4 * j * Real.log (1 / j)) ∧
    (∀ θ, torusFreqNorm θ * ξ ≤ 2 * Ω →
      F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧
    (∀ θ, Ω < torusFreqNorm θ * ξ →
      F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧
    (∀ θ, F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
    (∫⁻ θ, hsB θ ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs ∧
    (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal Cabs

/-- Auxiliary for: base:entry#rerun-large-contact, loss:early-calibration
Two volume-biased expectations implement the independent squared HS norm. -/
def EntryLargeContact (Chs : ℝ) (L : ℕ) : Prop :=
  ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    let G := flowG L β
    let ℓ := Real.sqrt G * entryJ L ^ (1 / 40 : ℝ)
    let H (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
      (∑' x : Fin 6 → ℤ,
        let W := mergeRate L A ((· + x) '' B)
        if ENNReal.ofReal (ℓ * G * chiReal L β) < W then W else 0) /
        (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞))
    volumeBiased L β (fun A => volumeBiased L β (fun B => H A B ^ 2)) ≤
      ENNReal.ofReal (Chs * entryJ L ^ (1 / 10 : ℝ))

/-- Auxiliary for: entry:strict, ana:Dini-energy, ana:concentration#eta2-integration
The three variances share one bound; the supremum and addition are taken in the extended
nonnegative reals. -/
def EntryStrictVariance (Ce : ℝ) (L : ℕ) : Prop :=
  ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 4 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤
      ENNReal.ofReal (Ce * entryJ L ^ 2 * entryR L ^ 2)

/-- Auxiliary for: base:entry, base:window.
The paper defines p₂ with P, whose nonnegative mass is `lossP`. -/
def EntryPositiveLosses (L : ℕ) : Prop :=
  ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 4 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    let normalization := flowG L β ^ 2 * chiReal L β ^ 3
    lossP L β / ENNReal.ofReal normalization ≤ ENNReal.ofReal (6 * flowLambda L β) ∧
      lossQ L β / normalization ≤ 3 * flowLambda L β

/-- Auxiliary for: base:entry, base:profiles, base:early-profiles, base:marked-flow,
base:polynomial-forms

The square rate and H2 operator bounds give the three strict coarse stops once L is large. Fix the
lookback multiplier and the finite polynomial orders before the constants and L. -/
def EntryCycleProfiles (Klook : ℝ) (mMax : ℕ) (C Cmark : ℝ) (Cform : ℕ → ℝ) (L : ℕ) : Prop :=
  ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    let j := entryJ L
    let Ω := j ^ (-(1 / 1000000 : ℝ))
    let ψ := F22.psiAtFrequency L β
    let square := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z)
    let Δ := flowV L β ^ 2 * square.toReal / chiReal L β
    entryS0 L / 4 ≤ flowTime L β - Klook * Real.log (1 / j) ∧
    square < ⊤ ∧ Integrable (fun θ => phi L β θ ^ 4) (nuMeasure L β) ∧
    |Δ / flowLambda L β - 1| ≤ C * j ^ (1 / 4000000 : ℝ) ∧
    (∀ θ, torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
      let Φ := volumeBiased L β (fun A =>
        ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
      let u := normalizedMark L β θ
      let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
      let err := F22.operatorProfileError L β θ
      Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
      Φ < ⊤ ∧ err < ⊤ ∧
      |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| +
        |F22.scalarAttachmentRatio L β θ - 1| +
        |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
        |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C * j ^ (2 / 100000 : ℝ) ∧
      (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
        (rootedLaw L β)) ∧
      ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ) ∧
      markVariance L β θ ≤ ENNReal.ofReal (C * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
    (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
      (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
      let F (A : Set (Fin 6 → ℤ)) := (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
      Integrable (fun q => F q.1) (rootedLaw L β) ∧
      ‖volumeBiasedComplex L β (fun _ => F) - (∏ i, ψ (k i) : ℝ)‖ ≤ C * j ^ (2 / 100000 : ℝ)) ∧
    (∀ θ,
      let X := fourierMark θ
      let Z := normalizedVolume L β
      let D (n : ℕ) := finLift (attachRate L β n)
      let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
      let residual := markResidual L β θ
      let f₁ A := Z A * (D 1 A - 1) * ‖X A‖ ^ 2
      let f₂ A := Z A ^ 2 * (D 1 A - 1) * ‖X A‖ ^ 2
      let f₃ A := Z A * (D 2 A - 1 - vRate L β / 3) * ‖X A‖ ^ 2
      let e₁ := volumeBiasedReal L β f₁ + 2 * (clusterInner L β (ZX 1) residual).re
      let e₂ := 2 * volumeBiasedReal L β f₂ + volumeBiasedReal L β f₃ +
        2 * (clusterInner L β (ZX 2) residual).re
      Integrable (fun q => f₁ q.1) (rootedLaw L β) ∧
      Integrable (fun q => f₂ q.1) (rootedLaw L β) ∧
      Integrable (fun q => f₃ q.1) (rootedLaw L β) ∧
      (∀ n ∈ [1, 2], Integrable (fun q => conj (ZX n q.1) * residual q.1) (rootedLaw L β)) ∧
      |e₁| + |e₂| ≤ Cmark * Real.sqrt j) ∧
    (∀ m ≤ mMax, ∀ (θ : UnitAddTorus (Fin 6)) (c : ℝ), 0 < c → c ≤ phi L β θ →
      torusFreqNorm θ * corrLength L β ≤ 2 * j ^ (-(1 / 128 : ℝ)) →
      let X := fourierMark θ
      let inner := clusterInner L β
      Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
      ∀ f g : Set (Fin 6 → ℤ) → ℂ, IsCovariant θ f → IsCovariant θ g →
        (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          max ‖f A‖ ‖g A‖ ≤ 1 + normalizedVolume L β A ^ m) →
        Integrable (fun q => conj (f q.1) * contactOperator L β g q.1) (rootedLaw L β) ∧
        Integrable (fun q => conj (f q.1) * X q.1) (rootedLaw L β) ∧
        Integrable (fun q => conj (X q.1) * g q.1) (rootedLaw L β) ∧
        ‖inner f (contactOperator L β g) -
          (F22.scalarAttachmentRatio L β θ : ℂ) * inner f X * inner X g‖ ≤
            Cform m / c * j ^ (1 / 600 : ℝ))

namespace F20b

/-- Auxiliary for: entry:analytic#rerun-pivotal-source, ana:positive-source
The entry version uses the constant j for the logarithm, window and exceptional power; the
susceptibility chart can extend to the coarse interval before the first analytic time. -/
def EarlyPositiveSource (W P Csrc : ℝ) (L : ℕ) (β : ℝ≥0) : Prop :=
  let x := chiReal L β
  let v₀ := entryJ L ^ W
  let x₀ := v₀ * x
  ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
    (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y) ∧
    let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
      (twoPointOff L (B y) U u v).toReal
    let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
    let H := Real.log (1 / entryJ L)
    let a := fun U u v y => if τ U u v y = 0 then 0
      else min ((H ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
    let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
    let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
    ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
    let major := fun u v y => Csrc * H ^ 4 * markedKernel L (B y) (v - u)
    (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
      (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
        ENNReal.ofReal (Csrc * entryJ L ^ P)) ∧
    (∀ (U : Finset (Fin 6 → ℤ)) u v,
      AEMeasurable (fun y => err U u y v) (volume.restrict (Icc x₀ x))) ∧
    (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
      0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
      b U u v y ≤ major u v y + err U u y v ∧
      σ U u v y ≤ τ U u v y / (y * H ^ 2) + major u v y + err U u y v) ∧
    ((∀ (U : Finset (Fin 6 → ℤ)) u v,
      IntervalIntegrable (fun y => a U u v y / y) volume x₀ x ∧
      IntervalIntegrable (fun y => E U u v y * b U u v y) volume x₀ x ∧
      τ U u v x = E U u v x₀ * τ U u v x₀ + ∫ y in x₀..x, E U u v y * b U u v y) ∧
    (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x → 1 ≤ E U u v y ∧ E U u v y ≤ 2)) ∧
    (∀ z ∈ Set.Icc x₀ x,
      ∃ k : (Fin 6 → ℤ) → ℝ, (∀ v, 0 ≤ k v) ∧
        eLpNorm k 1 Measure.count + scaledNorm L (B z) 2 k ≤
          ENNReal.ofReal (Csrc * H ^ 4 * z) ∧
        ∀ l ∈ Set.Icc (max x₀ (z / 2)) z, ∀ (U : Finset (Fin 6 → ℤ)) u v,
        let good := fun y => b U u v y * (major u v y / (major u v y + err U u y v))
        let block := ∫ y in l..z, E U u v y * b U u v y
        IntervalIntegrable (fun y => E U u v y * b U u v y) volume l z ∧
        IntervalIntegrable (fun y => E U u v y * good y) volume l z ∧
        0 ≤ block ∧ block ≤ 2 * (τ U u v z - τ U u v l) ∧
        2 * (τ U u v z - τ U u v l) ≤ 2 * τ U u v z ∧
        (∫ y in l..z, E U u v y * good y) ≤ k (v - u)) ∧
    let errTot := fun (U : Finset (Fin 6 → ℤ)) u v =>
      x⁻¹ * ∫ y in x₀..x, E U u v y * err U u y v
    (∀ (U : Finset (Fin 6 → ℤ)) u,
      (∀ v, IntervalIntegrable (fun y => E U u v y * err U u y v) volume x₀ x) ∧
      scaledNorm L β 2 (errTot U u) ≤ ENNReal.ofReal (Csrc * entryJ L ^ (P - W / 2))) ∧
    ∃ ϖ : Measure ℝ, ϖ (Set.Icc v₀ 1)ᶜ = 0 ∧
      ϖ (Set.Icc v₀ 1) ≤ ENNReal.ofReal (Csrc * H ^ 5) ∧
      ∀ z : (Fin 6 → ℤ), Integrable (fun v => v * markedKernel L (B (v * x)) z) ϖ ∧
        normalizedTwoPoint L β z ≤ 2 * v₀ * normalizedTwoPoint L (B x₀) z +
          (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z

/-- Auxiliary for: entry:analytic#rerun-triple-pair, ana:triple-transport
The early pair and marked-interval bounds use the normalized joining-pair law and the exposed
exterior configuration of the marked pivotal measure. The contact and moment orders h and r are
positive and the tail moment N is fixed before L. -/
def EarlyMarkedContacts (ε : ℝ) (h r N : ℕ) (Cpair Ctail Cpiv : ℝ) (L : ℕ) (β : ℝ≥0) : Prop :=
  let G := flowG L β
  let χ := chiReal L β
  let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
          mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
  let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
  let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
  let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
  let ν (j : ℕ)
      (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
        (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
    rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
      (C.card : ℝ≥0∞) * ∫⁻ ω,
        ∑' A : clustersOff C ω,
          ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
            (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
              ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
        ∂percolationMeasure L β) C) /
      ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
  let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
  let nχ := G * χ / a
  let E (ω : Bond → Bool) (u v : Fin 6 → ℤ) (m : ℕ) (R : ℝ) : Prop :=
    ∃ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath ∧
      ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
        p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
        m ≤ ({e ∈ pivotalBonds ω u v |
          p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
            p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
        ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) u ∧
          ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
            ℝ≥0∞) ≤ ENNReal.ofReal R
  (pair (fun A C => Y A C ^ h) ≤ ENNReal.ofReal (Cpair * entryJ L ^ (1 - ε))) ∧
  (pair (fun A C => Y A C * Z A ^ r) ≤ ENNReal.ofReal (Cpair * entryJ L ^ (1 - ε))) ∧
  (∀ a : ℝ, 0 < a → pair (fun A C =>
    if ENNReal.ofReal (entryJ L ^ (-a)) < max (Z A) (Z C) then Y A C ^ h else 0) ≤
      ENNReal.ofReal (Ctail * entryJ L ^ (a * N))) ∧
  (∀ i : Fin (h + 1), ν h (fun ω _ u w =>
    ENNReal.ofReal (((pivotalDist ω (u i) w : ℝ) / nχ) ^ r)) ≤
      ENNReal.ofReal (Cpiv * G ^ (-(1 / 2) : ℝ) * flowB L β ^ r) *
        (pair (fun A C => Y A C ^ (2 * h))) ^ (1 / 2 : ℝ) *
        (1 + z (2 * r + 2)) ^ (1 / 4 : ℝ)) ∧
  (∀ i : Fin (h + 1), ∀ (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
    ν h (fun ω _ u w =>
        if E ω (u i) w m R then
          ENNReal.ofReal ((1 + (pivotalDist ω (u i) w : ℝ) / nχ) ^ r) else 0) ≤
      ENNReal.ofReal (Cpiv * G⁻¹ * (1 + flowB L β) ^ r *
        (nχ / (m : ℝ)) ^ (1 / 2 : ℝ) *
        Real.exp (-((β : ℝ) * a * (m : ℝ) / (32 * Real.sqrt R)))) *
        (pair (fun A C => Y A C ^ (2 * h))) ^ (1 / 2 : ℝ) *
        (1 + z (4 * r + 2)) ^ (1 / 8 : ℝ))

end F20b

/-- Auxiliary for: entry:analytic#rerun-rows-boundary-return, ana:row-tail, ana:triple-transport
The split uses the inverse transform at the current scale and the unclipped part of q. The
two-sided intensity comparison is on the specified logarithmic history. The Russo tail retains
weights strictly above the cut, and the marked estimates cover a fixed finite list of orders. -/
def EntryEarlyRows (ε ς τ W P wide : ℝ) (h r N : ℕ) (radius a cut : ℝ)
    (Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv : ℝ) (L : ℕ) : Prop :=
  ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    let j := entryJ L
    let G := flowG L β
    let x := chiReal L β
    let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
    let row (θ : UnitAddTorus (Fin 6)) :=
      volumeBiased L β (fun A => ENNReal.ofReal
        (((A.encard : ℝ≥0∞).toReal / zetaReal L β) * ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
    let tail (cut : ℝ) := ∫⁻ θ in {θ | cut < w θ},
      ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β
    let ball := {θ | w θ ≤ j ^ (-(1 / 8) : ℝ)}
    let low (z : Fin 6 → ℤ) := min (markedKernel L β z)
      ‖∫ θ in ball, markedKernelHat L β θ * star (mFourier z θ)‖
    (∫⁻ θ, row θ ∂nuMeasure L β) ≤ ENNReal.ofReal (Crow * j ^ (-(1 / 1000) : ℝ) *
      G ^ (-(3 / 2) : ℝ)) ∧
    tail (2 * j ^ (-(3 / 20) : ℝ)) ≤ ENNReal.ofReal (Crow * j ^ (14 / 100 : ℝ)) ∧
    tail (j ^ (-(1 / 8) : ℝ)) ≤ ENNReal.ofReal (Crow * j ^ (14 / 100 : ℝ)) ∧
    (∀ z, IntegrableOn (fun θ => markedKernelHat L β θ * star (mFourier z θ)) ball ∧
      0 ≤ low z ∧ low z ≤ markedKernel L β z) ∧
    scaledNorm L β 3 low ≤ ENNReal.ofReal (Csplit * j ^ (-ς / 8)) ∧
    scaledNorm L β 2 (fun z => markedKernel L β z - low z) ≤
      ENNReal.ofReal (Crow * j ^ (7 / 100 : ℝ)) ∧
    (∀ θ, (radius ≤ w θ → a * j ^ 2 ≤ phi L β θ → ‖markRayleigh L β θ‖ ≤ τ) ∧
      (markedKernelHat L β θ).re ≤ Cenv * ((1 + w θ) ^ (-4 + ς) + j ^ (1 - ς)) ∧
      phi L β θ ≤ Cenv * ((1 + min (w θ) (j ^ (-(1 / 4) : ℝ))) ^ (-2 + ς) + j ^ 2) ∧
      (w θ ≤ wide * j ^ (-(9 / 40) : ℝ) →
        (markedKernelHat L β θ).re ≤ Cenv * (1 + w θ) ^ (-4 + ς) ∧
        phi L β θ ≤ Cenv * (1 + w θ) ^ (-2 + ς))) ∧
    (∀ b : ℝ≥0, b ≤ β → j ^ W * x ≤ chiReal L b →
      let v := chiReal L b / x
      (1 - v) / (2 * G * v * x) ≤ (β : ℝ) - b ∧
        (β : ℝ) - b ≤ 2 * (1 - v) / (G * v * x)) ∧
    (∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ),
      let bondRate := j / (Real.exp ((β : ℝ) * j) - 1)
      let pv (v : Fin 6 → ℤ) (ω : Bond → Bool) :=
        (β : ℝ) * bondRate * pivotalDist (closeAt U ω) u v /
          Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
      (∑' v, ENNReal.ofReal (flowB L β / ((β : ℝ) * x)) *
        ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * Real.log (1 / j) < pv v ω},
          ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal / zetaReal L β) *
            pv v ω) ∂percolationMeasure L β) ≤ ENNReal.ofReal (Ccut * j ^ P)) ∧
    F20b.EarlyPositiveSource W P Csrc L β ∧
    ∀ h' ∈ Icc 1 h, ∀ r' ∈ Icc 1 r,
      F20b.EarlyMarkedContacts ε h' r' N Cpair Ctail Cpiv L β

namespace F20b

/-- Auxiliary for: cyc:fixed-rank#history-extension, cyc:spatial-cycle#history-extension
H5 keeps the generator errors in normalized units, including the actual coefficient perturbations.
A subset of the labels at a split vertex specifies which child receives each mark. The untested
scalar and spatial laws include the top rank. -/
def EarlyCycleSystem (rankMax : ℕ) (ν c : ℝ) (order : ℕ) (C : ℝ) (L : ℕ) (β : ℝ≥0) : Prop :=
  let j := entryJ L
  let G := flowG L β
  let χ := chiReal L β
  let ξ := corrLength L β
  let u := uRate L β
  let v := vRate L β
  let θ (r : ℕ) := r * gRate L β + timeDeriv L (flowLambda L) β / flowLambda L β
  let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
    normalizedCycleSum L b.toNNReal r (markVector [0, i])
  let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
    normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
  let s₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) => spatialCycleCoeff L b.toNNReal r i
  |u| + |v| ≤ C * j ∧
  ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ rankMax →
    |θ r| ≤ C * j ∧
    (2700 ≤ r → Even r → cycleSum L β r (markVector [0, 0]) < ⊤ ∧
      |c₂ β r 0 - (cycleConst (r - 1) + 2 * cycleConst r)| ≤ C * j ^ c) ∧
    (∀ i : Fin r, i ≠ 0 →
      let split (f g : ℝ) := ((i.val : ℝ) + 1) * f + ((r : ℝ) - i.val + 1) * g
      let e₂ := timeDeriv L (fun b => c₂ b r i) β + ((r : ℝ) - 1 + θ r) * c₂ β r i -
        split (c₂ β (r + 1) i.succ) (c₂ β (r + 1) i.castSucc)
      let eξ := timeDeriv L (fun b => s₂ b r i) β + (r + θ r + u) * s₂ β r i -
        (split (s₂ β (r + 1) i.succ) (s₂ β (r + 1) i.castSucc) + 2 * (1 + u) * c₂ β r i)
      let phase (b : ℝ) := phasedCycleSum L b.toNNReal r i
      let err (k : EuclideanSpace ℝ (Fin 6)) :=
        let ρ := markRayleigh L β (fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle))
        deriv (fun b => phase b k) (β : ℝ) - (2 * G * χ : ℝ) * ρ * phase β k -
          (((i.val : ℝ) + 1 : ℝ) : ℂ) * phasedCycleSum L β (r + 1) i.succ k -
          (((r : ℝ) - i.val + 1 : ℝ) : ℂ) * phasedCycleSum L β (r + 1) i.castSucc k
      cycleSum L β r (markVector [0, i]) < ⊤ ∧
      DifferentiableAt ℝ (fun b => c₂ b r i) (β : ℝ) ∧
      DifferentiableAt ℝ (fun b => s₂ b r i) (β : ℝ) ∧
      |e₂| + |eξ| ≤ C * j ^ c ∧
      |c₂ β r i| + |s₂ β r i| ≤ C * j ^ (-ν) ∧
      |c₂ β r i - cycleConst r| + |s₂ β r i - spatialCycleConst r i.val| ≤ C * j ^ c ∧
      ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
        DifferentiableAt ℝ (fun b => phase b k) (β : ℝ) ∧
        ‖err k‖ ≤ C * G * χ * cycleUnitU L β r * j ^ c ∧
        ∀ d ∈ Icc 1 order, ∀ e : Fin 6,
          let shift (z : ℝ) := k + z • EuclideanSpace.single e (1 : ℝ)
          ‖iteratedDeriv (2 * d) (fun z => err (shift z)) 0‖ / (G * χ) +
            ‖iteratedDeriv (2 * d) (fun z => phase β (shift z)) 0‖ ≤
              C * ξ ^ (2 * d) * cycleUnitU L β r * j ^ (-(2 : ℤ))) ∧
    ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
      let a := markVector (List.ofFn m)
      let split := ∑ l : Fin r, ∑ S ∈ (Finset.univ.filter (fun z => m z = l)).powerset,
        c₃ β (r + 1) (fun z => if m z < l then (m z).castSucc
          else if l < m z then (m z).succ else if z ∈ S then l.succ else l.castSucc)
      let lower := if Function.Injective m then 0 else
        (1 + v / 3) * normalizedCycleSum L β r (fun l => if 0 < a l then 1 else 0)
      let e₃ := timeDeriv L (fun b => c₃ b r m) β + (r + θ r + v) * c₃ β r m - (split + lower)
      let target := if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
      cycleSum L β r a < ⊤ ∧ DifferentiableAt ℝ (fun b => c₃ b r m) (β : ℝ) ∧
        |e₃| ≤ C * j ^ c ∧ |c₃ β r m| ≤ C * j ^ (-ν) ∧ |c₃ β r m - target| ≤ C * j ^ c

/-- Auxiliary for: cyc:fixed-rank#top-rank-values, cyc:spatial-cycle#top-rank-curvature
H5 uses the alternating trace and one-sided labelled comparison at the specified even ranks. Only
the untested mass has the matching lower comparison. The phase in the genuine law uses the
physical frequency divided by the correlation length. The tested trace retains its block-profile
error. -/
def EarlyTopRank (rankMax : ℕ) (γ c C : ℝ) (L : ℕ) (β : ℝ≥0) : Prop :=
  let j := entryJ L
  ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ rankMax →
    let g := ContactGraph.cycle k
    let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
    let cutoff := γ * Real.log j / Real.log (flowLambda L β)
    let poly (d : ℕ) (z : ℝ) := if d = 0 then 1 else if d = 1 then z else z + 2 * z ^ 2
    let one := fun (a : Fin g.n → ℕ) => (fun _ _ _ _ => 1 : LabelledTest g a)
    (∀ a : Fin g.n → ℕ, (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
      let small : LabelledTest g a := fun _ A _ _ => if cutoffWeight L β g cutoff A = 0 then 1 else 0
      let model (p : EuclideanSpace ℝ (Fin 6)) :=
        profilePsi p ^ (2 * k) * ∏ i, poly (a i) (profilePsi p)
      Integrable model omegaMeasure ∧
      |alternatingCycleMeasure L β k a (fun _ _ => 1) - ∫ p, model p ∂omegaMeasure| ≤ C * j ^ c ∧
      exposureG L β g root a small ≤ C * j ^ c ∧ exposureIe L β g root a small ≤ C * j ^ c ∧
      identificationError L β g root a cutoff ≤ C * j ^ c ∧
      boundaryError L β g root a cutoff ≤ C * j ^ c ∧ deletionError L β g root a cutoff ≤ C * j ^ c ∧
      exposureIe L β g root a (one a) - C * j ^ c ≤ exposureG L β g root a (one a) ∧
      ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
        (∀ l, g.odd (pos l) = true ∧ a (pos l) = 0) →
        (∀ l e i, g.ends e = (pos l, i) ∨ g.ends e = (i, pos l) → a i = 0) →
        (∀ l m, l ≠ m → pos m ≠ finRotate (2 * k) (finRotate (2 * k) (pos l))) →
        ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
        ∀ b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) →
          ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞, (∀ ℓ z, b ℓ z ≤ 1) →
          let test : LabelledTest g a := fun η _ ℓ z => b ℓ z * F (fun l =>
            pivotalDist (η (pos l)) (ℓ ((finRotate (2 * k)).symm (pos l))).2 (ℓ (pos l)).1)
          exposureG L β g root a test ≤ exposureIe L β g root a test + C * j ^ c) ∧
    (∀ (a : Fin g.n → ℕ) (J : Finset (Fin g.n)), (∀ i, a i ≤ 2) → (∑ i, a i) ≤ 4 →
      J.card ≤ 3 → (∀ i ∈ J, g.odd i = true ∧ a i = 0) →
      (∀ i ∈ J, ∀ e l, g.ends e = (i, l) ∨ g.ends e = (l, i) → a l = 0) →
      (∀ i ∈ J, finRotate (2 * k) (finRotate (2 * k) i) ∉ J) →
      ∀ (test : Fin g.n → ℕ → ℝ≥0) (profile : Fin g.n → EuclideanSpace ℝ (Fin 6) → ℝ) (ε₁ : ℝ),
      0 ≤ ε₁ → (∀ i n, test i n ≤ 1) → (∀ i ∉ J, ∀ n, test i n = 1) →
      (∀ i ∈ J, Measurable (profile i) ∧ ∀ p, 0 ≤ profile i p ∧ profile i p ≤ 1) →
      (∀ i ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ j ^ (-0.000001 : ℝ) →
        let w := WithLp.toLp 2 (fun l => 2 * Real.pi * corrLength L β *
          ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ l)).val))
        let B := markedBlock L β (fun η _ x y => (test i (pivotalDist η x y) : ℂ))
        let mark := normalizedMark L β θ
        ‖clusterInner L β mark (B mark) - ((profilePsi w ^ 2 * profile i w : ℝ) : ℂ)‖ ≤ ε₁) →
      let model (p : EuclideanSpace ℝ (Fin 6)) := profilePsi p ^ (2 * k) *
        (∏ i, poly (a i) (profilePsi p)) * ∏ i ∈ J, profile i p
      Integrable model omegaMeasure ∧
        |alternatingCycleMeasure L β k a (fun i n => test i n) - ∫ p, model p ∂omegaMeasure| ≤
          C * (ε₁ + j ^ (0.000002 : ℝ))) ∧
    ∀ i : Fin (2 * k), i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
      let profile (p : EuclideanSpace ℝ (Fin 6)) :=
        profilePsi p ^ (2 * k - i.val + 1) * profilePsi (p + w) ^ (i.val + 1)
      Integrable profile omegaMeasure ∧
        ‖phasedCycleSum L β (2 * k) i ((corrLength L β)⁻¹ • w) / (cycleUnitU L β (2 * k) : ℂ) -
          ((profilePsi w ^ 2 * ∫ p, profile p ∂omegaMeasure : ℝ) : ℂ)‖ ≤ C * j ^ c

/-- Auxiliary for: loss:descent, loss:boundary, base:entry#apply-early-calibration
The normalized differential equations are written as bounds on their residuals. The path positions
are numbered from zero. The leading boundary constant is independent of rank; only its power error
uses the finite family's constants. -/
def EarlyLossSystem (Cboundary : ℝ) (rankMax : ℕ) (ν c : ℝ) (order : ℕ) (C : ℝ) (L : ℕ) (β : ℝ≥0) : Prop :=
  let j := entryJ L
  let G := flowG L β
  let χ := chiReal L β
  let ξ := corrLength L β
  let v := vRate L β
  let u := uRate L β
  let U (b : ℝ) (n : ℕ) := cycleUnitU L b.toNNReal (n + 1)
  let path := fun {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (n : ℕ) [NeZero n]
      (f : (Fin n → Finset (Fin 6 → ℤ)) → E) (ω : Bond → Bool) =>
    finLift fun K =>
      ∑' A : {A : Fin n → Finset (Fin 6 → ℤ) //
          (fun i => (A i : Set (Fin 6 → ℤ))) ∈ cycleTuples n ω K},
        (∏ i ∈ Finset.univ.erase (Fin.rev (0 : Fin n)),
          mergeRate L (A.val i) (A.val (finRotate n i))).toReal • f A.val
  let defic := fun (b : ℝ) (n : ℕ) [NeZero n] (A : Fin n → Finset (Fin 6 → ℤ)) (q : ℕ) =>
    ∑' x, ∑' y, attachWeight L (A 0) x * attachWeight L (A (Fin.rev 0)) y *
      offDeficit L b.toNNReal (Finset.univ.biUnion A) 1 q x y
  let H := fun (b : ℝ) (n : ℕ) [NeZero n] (k : EuclideanSpace ℝ (Fin 6)) =>
    rootBracketComplex L b.toNNReal (path n fun A =>
      ∑' x, ∑' y, ((attachWeight L (A 0) x * attachWeight L (A (Fin.rev 0)) y : ℝ) : ℂ) *
        ∑' z, ∑' w, Complex.exp (Complex.I * (inner ℝ k (latticeEuclid (w - z)) : ℝ)) *
          (vertexDeficit L b.toNNReal (Finset.univ.biUnion A) x z y w : ℂ))
  let h := fun (b : ℝ) (n : ℕ) [NeZero n] => (H b n 0).re / U b n
  let hA := fun (b : ℝ) (n : ℕ) [NeZero n] (i : Fin n) =>
    rootBracketReal L b.toNNReal (path n fun A => ((A i).card : ℝ) * defic b n A 1) /
      (U b n * zetaReal L b)
  let hK := fun (b : ℝ) (n : ℕ) [NeZero n] =>
    rootBracketReal L b.toNNReal (path n fun A => defic b n A 2) / (U b n * zetaReal L b)
  let hξ := fun (b : ℝ) (n : ℕ) [NeZero n] =>
    -(Laplacian.laplacian (H b n) 0).re / (U b n * xiSqReal L b)
  ∀ (n : ℕ) [NeZero n], n ≤ rankMax →
    let shift := (n + 1 : ℕ) * gRate L β + timeDeriv L (flowLambda L) β / flowLambda L β
    let a := (n : ℝ) + shift
    let c₂ := normalizedCycleSum L β (n + 2) (markVector [0, 1])
    let c₃ (i : Fin (n + 2)) := normalizedCycleSum L β (n + 2) (markVector [0, 1, i])
    let err := timeDeriv L (fun b => h b n) β + a * h β n - ((n + 2 : ℕ) * h β (n + 1) + c₂)
    let errK := timeDeriv L (fun b => hK b n) β + (a + 1 + v) * hK β n -
      ((n + 2 : ℕ) * hK β (n + 1) + 2 * hA β (n + 1) (Fin.last n) +
        c₃ 1 + (1 + v / 3) * h β n)
    let errξ := timeDeriv L (fun b => hξ b n) β + (a + 1 + u) * hξ β n -
      ((n + 2 : ℕ) * hξ β (n + 1) + spatialCycleCoeff L β (n + 2) 1 + 2 * (1 + u) * h β n)
    let errH (k : EuclideanSpace ℝ (Fin 6)) :=
      let ρ := markRayleigh L β (fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle))
      deriv (fun b => H b n k) (β : ℝ) - (2 * G * χ : ℝ) * ρ * H β n k -
        (n + 2 : ℕ) * H β (n + 1) k - phasedCycleSum L β (n + 2) 1 k
    |shift| + |v| + |u| ≤ C * j ∧
    DifferentiableAt ℝ (fun b => h b n) (β : ℝ) ∧
    DifferentiableAt ℝ (fun b => hK b n) (β : ℝ) ∧
    DifferentiableAt ℝ (fun b => hξ b n) (β : ℝ) ∧
    ‖Laplacian.laplacian errH 0‖ ≤ C * G * χ * U β n * ξ ^ 2 * j ^ c ∧
    (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
      DifferentiableAt ℝ (fun b => H b n k) (β : ℝ) ∧
      ‖errH k‖ ≤ C * G * χ * U β n * j ^ c ∧
      ∀ d ∈ Icc 1 order, ∀ e : Fin 6, ‖iteratedDeriv (2 * d)
        (fun z : ℝ => errH (k + z • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤
          C * G * χ * U β n * ξ ^ (2 * d) * j ^ (-(2 : ℤ))) ∧
    ∀ i : Fin n,
      let errA := timeDeriv L (fun b => hA b n i) β + (a + 1 + v) * hA β n i -
        (((i.val : ℝ) + 2) * hA β (n + 1) i.succ +
          ((n : ℝ) - i.val + 1) * hA β (n + 1) i.castSucc + c₃ i.succ.succ)
      let size := max (max (h β n) (hK β n)) (max (hξ β n) (hA β n i))
      DifferentiableAt ℝ (fun b => hA b n i) (β : ℝ) ∧
      |err| + |errA| + |errK| + |errξ| ≤ C * j ^ c ∧
      0 ≤ h β n ∧ 0 ≤ hK β n ∧ 0 ≤ hξ β n ∧ 0 ≤ hA β n i ∧ size ≤ C * j ^ (-ν) ∧
      (2701 ≤ n → Odd n → size ≤ Cboundary * (n : ℝ) ^ (-(3 : ℤ)) + C * j ^ c)

end F20b

/-- Auxiliary for: base:entry#apply-early-calibration, cyc:fixed-rank#history-extension,
cyc:spatial-cycle#history-extension, loss:descent
For a fixed rank bound, positive derivative order and positive truncation exponent, one common
positive power and one finite error constant suffice. The crude bounds also give the polynomial
initial values. The boundary coefficient is fixed before the boundary rank. -/
def EntryFixedRank (Cboundary : ℝ) (rankMax : ℕ) (ν γ c : ℝ) (order : ℕ) (C : ℝ) (L : ℕ) : Prop :=
  0 < ν ∧ 0 < c ∧ 0 < γ ∧ 1 ≤ order ∧
  ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L / 8 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    F20b.EarlyTopRank rankMax γ c C L β ∧ F20b.EarlyCycleSystem rankMax ν c order C L β ∧
    F20b.EarlyLossSystem Cboundary rankMax ν c order C L β

/-- Auxiliary for: boot:continuation#entry-start, boot:provisional -/
def EntryHistoryFull (δ M c₀ Ce Cboundary Cb CopAbs : ℝ) (ν ε ς τ W P wide : ℝ)
    (rankMax h : ℕ) (γ c : ℝ) (r N order : ℕ) (K K' : ℕ → ℝ)
    (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
    (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed : ℝ)
    (L : ℕ) (T : ℝ) : Prop :=
  EntryHistory L δ M c₀ K K' T ∧
  EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb CI L ∧ EntryWeakThreeHalves Cb Cweak L ∧
  EntrySigmaFourthMoment Cσ L ∧
  EntryOperatorProfiles Cb CopAbs Klook Cop L ∧ EntryThreeFifthsThreshold τ radius₁ a₁ L ∧
  EntryEarlyRows ε ς τ W P wide h r N radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv L ∧
  EntryLargeContact Chs L ∧ EntryStrictVariance Ce L ∧
  EntryPositiveLosses L ∧ EntryCycleProfiles Klook profileOrder Cprofile Cmark Cform L ∧
  EntryFixedRank Cboundary rankMax ν γ c order Cfixed L

end Z6
