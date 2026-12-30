module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.LabelledClockRemainderEvenPartialBoundAux
import all Z6.Proofs.LabelledClockRemainderUniformBoundAux
import all Z6.Proofs.PhasedPathRemainderCurvatureBound
import all Z6.Proofs.PhasedPathRemainderCurvatureBoundAux
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Foundations.FlowVariables

/-!
# Labelled clock remainder, even partial bound

The internal opening term is a Fourier series in the physical frequency. Its coefficients are the
opening jumps of the clock test weighted by the exterior label law. The displaced internal bond
moment bounds the weighted coefficient sum, so the series is smooth of every order up to `2j` with
the required line derivative bounds. The other four terms of the remainder are the rank-one phased
path remainder.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology RealInnerProductSpace ComplexConjugate Pointwise BigOperators

namespace Z6

open Auxiliary2580

set_option linter.unusedVariables false in
/-- The phased path input controls the attachment, centred volume and domain terms at rank one with
the clock-test seed weight. The displaced internal-bond moment controls the Fourier coefficients
of the internal opening term. -/
theorem labelled_clock_remainder_even_partial_bound_of_inputs
    (h_labelled_clock_attachment_domain_and_internal_signs : ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : (Fin 6 → ℤ) → ℝ) (φ : ℕ → ℝ) (hf : ∀ z, 0 ≤ f z) (hφ : ∀ n, 0 ≤ φ n),
    let μ := percolationMeasure L β
    let vertexMass (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (weight : (Fin 6 → ℤ) → ℝ) :
        ℝ≥0∞ :=
      ∑' x' : Fin 6 → ℤ, ∑' y' : Fin 6 → ℤ,
        ENNReal.ofReal (weight (y' - x') * vertexDeficit L β U x x' y y')
    let contact (U : Finset (Fin 6 → ℤ)) (b c : Fin 6 → ℤ) (weight : (Fin 6 → ℤ) → ℝ) :
        ℝ≥0∞ :=
      ∑' x : {z : Fin 6 → ℤ // z ∉ U}, ∑' y : {z : Fin 6 → ℤ // z ∉ U},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          vertexMass U x y weight
    let attach (F : Finset (Fin 6 → ℤ)) (ω : Bond → Bool)
        (x y : {z : Fin 6 → ℤ // z ∉ F}) (weight : (Fin 6 → ℤ) → ℝ) : ℝ≥0∞ :=
      let A := clusterOff F ω x
      ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clustersOff F ω ∧ C ≠ A},
        mergeRate L A C * ∑' w : C.val, ∑' y' : Fin 6 → ℤ,
          ENNReal.ofReal (weight (y' - w.val)) * twoPointOff L β F y y'
    let attachMass (weight : (Fin 6 → ℤ) → ℝ) :=
      rootBracket L β (fun ω A => finLift (fun F =>
        ∑ b ∈ F, ∑ c ∈ F, ENNReal.ofReal (φ (pivotalDist ω b c)) *
          ∑' x : {z : Fin 6 → ℤ // z ∉ F}, ∑' y : {z : Fin 6 → ℤ // z ∉ F},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              ∫⁻ ω', attach F ω' x y weight ∂μ) A)
    let lossMass := rootBracket L β (fun ω A => finLift (fun F =>
      ∑ b ∈ F, ∑ c ∈ F, ENNReal.ofReal (φ (pivotalDist ω b c)) *
        ∫⁻ ω', ∑' C : clustersOff F ω',
          mergeRate L F C * finLift (fun D => contact F b c f + contact (F ∪ D) b c f) C ∂μ) A)
    let openingMass := rootBracket L β (fun ω A => finLift (fun F =>
      ∑ b ∈ F, ∑ c ∈ F, contact F b c f *
        ∑' e : {e : Bond // ω e = false ∧ ∀ z ∈ e.1, z ∈ F},
          ENNReal.ofReal (bondRate L e *
            |φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)|)) A)
    (∀ U x y, vertexMass U x y f < ⊤) →
    attachMass f < ⊤ → attachMass (fun z => f (-z)) < ⊤ → lossMass < ⊤ →
    let F : (Fin 6 → ℤ) → ℂ := fun z => (f z : ℂ)
    let Φ : ℕ → ℂ := fun n => (φ n : ℂ)
    0 ≤ (labelledAttachmentX L β F Φ).re ∧
    0 ≤ (labelledAttachmentY L β F Φ).re ∧
    0 ≤ (labelledDomainLoss L β F Φ).re ∧
    (Antitone φ → openingMass < ⊤ → 0 ≤ (labelledInternalOpening L β F Φ).re))
    (h_uniform_spatial_moments : ∀ (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
            C * corrLength L βt ^ (2 * n) ∧
          volumeBiased L βt (finLift fun A => ENNReal.ofReal
              ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
          ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
          ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt)
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_continuation_supplies_spatial_transport_windows : ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (q : ℕ) (hq : IsClockCutOrder q) (spatialRanks decoratedHalfRanks : Finset ℕ)
    (hranks : ∀ r ∈ spatialRanks, 2 ≤ r) (hdecorated : ∀ k ∈ decoratedHalfRanks, 2700 ≤ 2 * k),
    let M := 4 * Bbar
    let rankFloor := max (clockMaxRank q)
      (max (spatialRanks.sup id) (decoratedHalfRanks.sup fun k => 2 * k))
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ∈ Set.Ioc (0 : ℝ) γstar, ∃ ce > (0 : ℝ),
    ∃ Cfixed > (0 : ℝ),
    ∃ c cScalar : ℝ, 0 < c ∧ 0 < cScalar ∧
    ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cvol Csp Ccyc Cscalar : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < Ccyc ∧ 0 < Cscalar ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T ≥ entryS0 L,
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
      ClockStoppedBounds L δ M (entryS0 L) T ∧
      ∃ rB : ℝ≥0 → ℝ,
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (entryS0 L) T →
        let lam := flowLambda L β
        0 < lam ∧ flowB L β ≤ M / 2 ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Csp * corrLength L β ^ (2 * k)) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
          volumeBiased L β (finLift fun A => ENNReal.ofReal ((shapeSpread L β A) ^ k)) ≤
            ENNReal.ofReal Csp ∧
          ContDiff ℝ ((2 * k : ℕ) : WithTop ℕ∞) (markProfileF L β) ∧
          ∀ j : ℕ, j ≤ 2 * k → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L β) w| ≤ Csp / flowG L β) ∧
        (∀ (p : ℕ) [NeZero p], p ∈ spatialRanks → ∀ i : Fin p, i ≠ 0 →
          |spatialCycleCoeff L β p i - spatialCycleConst p i.val| ≤ Ccyc * lam ^ c) ∧
        (∀ (k : ℕ) (hk : k ∈ decoratedHalfRanks),
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by
            exact Nat.mul_pos two_pos (by have := hdecorated k hk; omega)⟩
          ∀ marks : Fin g.n → ℕ, (∀ i, marks i ≤ 2) →
              2 ≤ ∑ i, marks i → (∑ i, marks i) ≤ 4 →
          let one : LabelledTest g marks := fun _ _ _ _ => 1
          let small : LabelledTest g marks :=
            fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
          exposureG L β g root marks small ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks small ≤ Ccyc * lam ^ c ∧
          identificationError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          boundaryError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          deletionError L β g root marks γ ≤ Ccyc * lam ^ c ∧
          exposureIe L β g root marks one - Ccyc * lam ^ c ≤ exposureG L β g root marks one) ∧
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
          12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
        let h := clockDiscrepancyH L β
        let d := clockDiscrepancyD L β
        let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
        volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β + 3 * lam + 2 * lam * h| +
          |F_V - 5 * gRate L β + 2 * lam * h + 6 * lam * d| ≤ Cscalar * lam ^ (1 + cScalar) ∧
        0 < flowB L β ∧ DifferentiableWithinAt ℝ Q (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        timeDeriv L Q β = -2 * lam * h - 6 * lam * d + rB β) ∧
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        let rho : ℝ → ℝ := fun b => |rB b.toNNReal| * (flowG L b * chiReal L b)
        IntervalIntegrable rho volume (βs : ℝ) (βt : ℝ) ∧
        (∫ b in (βs : ℝ)..(βt : ℝ), rho b) ≤
          Cscalar * (flowLambda L βs ^ cScalar + flowLambda L βs))
    (h_clock_labelled_displacement_polynomial_moment : ∀ (j : ℕ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C C' : ℝ, 0 < C ∧ 0 < C' ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let ξ := corrLength L β
          let χ := chiReal L β
          let w (v : Site) : ℝ := (1 + ‖latticeEuclid v‖ / ξ) ^ (2 * j)
          let seed := finLift fun A : Finset Site => ∑ b ∈ A, ∑ c ∈ A, w (c - b)
          let spatial (x : Site) := w x * (twoPoint L β x).toReal
          0 < ξ ∧
          Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
            w (p.2.2.2 - p.2.2.1)) (clockLabelledMeasure L β) ∧
          Integrable (fun ω => seed (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
            (percolationMeasure L β) ∧
          Summable spatial ∧
          clockLabelledH L β w (fun _ => 1) ≤ C * χ ^ 2 * clusterAverageReal L β seed ∧
          C * χ ^ 2 * clusterAverageReal L β seed = C * χ ^ 2 * (∑' x, spatial x) ∧
          C * χ ^ 2 * (∑' x, spatial x) ≤ C' * χ ^ 3)
    (h_path_and_attachment_spatial_moment_bounds : ∀ (n : ℕ) (_inst : NeZero n) (j : ℕ) (hj : 1 ≤ j)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let weight := fun z : Site => (((1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j) : ℝ) : ℂ)
        let B := flowB L β

        (H one weight).re ≤ C * χ ^ (n + 2) * G ^ (n - 1) * B ^ (n - 1) ∧
        (X one weight + Y one weight).re ≤ C * χ ^ (n + 3) * G ^ (n - 1) * B ^ (n - 1) ∧
        (n = 1 →
          (labelledAttachmentX L β weight (fun _ => 1) +
            labelledAttachmentY L β weight (fun _ => 1)).re ≤ C * χ ^ 4) ∧
        let integrand := fun η : Bond → Bool => ∑' c : cluster η (0 : Site),
          ((pivotalDist η (0 : Site) c : ℝ) / clockScale L β) ^ (n - 1) * (weight c).re
        Integrable integrand (percolationMeasure L β) ∧
        (G * χ) ^ (n - 1) * (∫ η, integrand η ∂percolationMeasure L β) ≤
          C * χ * (G * χ) ^ (n - 1) * B ^ (n - 1))
    (h_path_chord_and_domain_spatial_moment_bounds : ∀ (n : ℕ) (_inst : NeZero n) (j : ℕ) (hj : 1 ≤ j)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let weight := fun z : Site => (((1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j) : ℝ) : ℂ)
        let B := flowB L β

        (Ch one weight).re ≤ C * χ ^ (n + 3) * G ^ ((n : ℝ) - 1 / 2) * B ^ (n - 1) ∧
        (DD one weight).re ≤ C * χ ^ (n + 3) * G ^ ((n : ℝ) + 1 / 2) * B ^ n ∧
        (n = 1 → (labelledDomainLoss L β weight (fun _ => 1)).re ≤
          C * χ ^ 4 * G ^ (3 / 2 : ℝ) * B))
    (h_phased_path_remainder_term_derivative_bounds : ∀ (n : ℕ) (_inst : NeZero n) (j : ℕ) (hj : 1 ≤ j)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let lam := flowLambda L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (w η A.val b c u.val v.val : ℂ) *
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
        let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
          X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
            Ch w (phased k) - DD w (phased k)
        let line := fun (k : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) (z : ℝ) =>
          k + z • EuclideanSpace.single e (1 : ℝ)

        let B := flowB L β
        let unit := G * χ * cycleUnitU L β (n + 1)
        ∀ w : LabelWeight, (∀ η A b c u v, w η A b c u v ≤ 1) →
          (∀ A b c u v, Measurable (fun η => w η A b c u v)) → (n ≠ 1 → w = one) →
          let terms : Fin 5 → EuclideanSpace ℝ (Fin 6) → ℂ := ![
            (fun k => X w (phased k)), (fun k => Y w (phased k)),
            (fun k => (2 * G * χ : ℝ) * r k * H w (phased k)),
            (fun k => Ch w (phased k)), (fun k => DD w (phased k))]
          ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ContDiffAt ℝ (2 * j : ℕ) r k ∧
            (∀ i, ContDiffAt ℝ (2 * j : ℕ) (terms i) k) ∧ ContDiffAt ℝ (2 * j : ℕ) (E w) k ∧
            ∀ e : Fin 6,
              (∀ l : ℕ, l ≤ 2 * j →
                ‖iteratedDeriv l (fun z => r (line k e z)) 0‖ ≤ C * ξ ^ l) ∧
              (∀ i, ‖iteratedDeriv (2 * j) (fun z => terms i (line k e z)) 0‖ ≤
                C * ξ ^ (2 * j) * χ ^ (n + 3) * G ^ (n - 1) * B ^ n) ∧
              ‖iteratedDeriv (2 * j) (fun z => E w (line k e z)) 0‖ ≤
                C * unit * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)))
    (h_spatial_weight_and_resolved_contact_pair_moments : ∀ (j p : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let w := fun x : Site => (1 + ‖latticeEuclid x‖ / ξ) ^ (2 * j)
        let Q (f : (Bond → Bool) → Set Site → Set Site → Site → Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              ∑' (b : A) (x : A) (c : F.val) (y : F.val),
                ENNReal.ofReal (interaction L (c.val - x.val)) * f ω A F.val b x c y) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        (∀ x y, w (x + y) ≤ w x * w y) ∧
        (∀ x, 0 < interaction L x → w x ≤ (4 : ℝ) ^ j) ∧
        Summable (fun x => (twoPoint L β x).toReal * w x) ∧
        Summable (fun x => sigmaLaw L β x * w x) ∧
        (∑' x, (twoPoint L β x).toReal * w x) ≤ C * χ ∧
        (∑' x, sigmaLaw L β x * w x) ≤ C ∧
        Q (fun _ A F _ _ _ _ => Y A F ^ 2) ≤ ENNReal.ofReal C ∧
        Q (fun ω _ _ b x _ _ => ENNReal.ofReal (((pivotalDist ω b x : ℝ) / clockScale L β) ^ p)) +
          Q (fun ω _ _ _ _ c y => ENNReal.ofReal (((pivotalDist ω c y : ℝ) / clockScale L β) ^ p)) ≤
            ENNReal.ofReal (C / G) ∧
        Q (fun _ _ _ b x _ _ => ENNReal.ofReal (w (x - b))) +
          Q (fun _ _ _ _ _ c y => ENNReal.ofReal (w (y - c))) ≤ ENNReal.ofReal (C / G))
    (h_labelled_clock_generator_and_exact_remainder : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβpos : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)) (hk : ‖k‖ * corrLength L β ≤ 1)
    (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖)),
    let θ := F19.rescaledTorusFrequency 1 k
    let e : (Fin 6 → ℤ) → ℂ := fun z => mFourier z θ
    let μ (b : ℝ) := labelledPhasedClockH L b.toNNReal θ φ
    let logTau (b : ℝ) := Real.log (chiReal L b * phi L b.toNNReal θ)
    let U₃ := cycleUnitU L β 3
    let a := switchingFactor L β
    ∃ hθ : torusFreqNorm θ * corrLength L β ≤ 1,
      0 < chiReal L β * phi L β θ ∧ 0 < a ∧ 0 < U₃ ∧
      (∀ z, e z = Complex.exp (Complex.I * (inner ℝ k (latticeEuclid z) : ℝ))) ∧
      DifferentiableWithinAt ℝ logTau (Set.Ici 0) β ∧
      (∀ ψ ∈ [φ, clockGeneratorTest φ],
        (Integrable (fun p : (Finset (Fin 6 → ℤ) × Finset Bond) × ℕ ×
            (Fin 6 → ℤ) × (Fin 6 → ℤ) => e (p.2.2.2 - p.2.2.1) * ψ p.2.1)
          (clockLabelledMeasure L β)) ∧
        labelledPhasedClockH L β θ ψ = clockLabelledH L β e ψ) ∧
      Integrable (fun p : ℕ × ℕ × (Fin 6 → ℤ) =>
        Complex.exp (Complex.I * (inner ℝ k (latticeEuclid p.2.2) : ℝ)) * φ p.1)
        (F18.sourceLaw L β) ∧
      let Λ := (logTwoPointFourierDeriv L β θ hθ : ℂ)
      ∃ R : ℂ,
        
        -- postpones its instance past the `let`s, which turns `θ` into a dependent `let`.
        HasDerivWithinAt μ
          ((2 : ℂ) * Λ * μ β + (a : ℂ) * labelledPhasedClockH L β θ (clockGeneratorTest φ) +
            (U₃ : ℂ) * clockPhasedSource L β φ k + R) (Set.Ici 0) β ∧
        R = labelledAttachmentX L β e φ + labelledAttachmentY L β e φ -
          2 * Λ * clockLabelledH L β e φ - labelledDomainLoss L β e φ +
          labelledInternalOpening L β e φ)
    (h_labelled_internal_opening_displaced_moment_bound : ∀ (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∀ j : ℕ, 1 ≤ j → ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let ξ := corrLength L β
        let w (v : Site) : ℝ≥0 := Real.toNNReal ((1 + ‖latticeEuclid v‖ / ξ) ^ (2 * j))
        let g (U : Finset Site) (b c : Site) : ℝ≥0∞ :=
          ∑' x : {v : Site // v ∉ U}, ∑' y : {v : Site // v ∉ U},
            ENNReal.ofReal (interaction L ((x : Site) - b)) *
              ENNReal.ofReal (interaction L ((y : Site) - c)) *
              ∑' x' : Site, ∑' y' : Site,
                (w (y' - x') : ℝ≥0∞) * ‖vertexDeficit L β U x x' y y'‖ₑ
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          rootBracket L β (fun ω => finLift fun F =>
            ∑ b ∈ F, ∑ c ∈ F,
              (∑' e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F},
                ENNReal.ofReal (bondRate L e) *
                  ‖test (pivotalDist (Function.update ω e true) b c) -
                    test (pivotalDist ω b c)‖ₑ) *
                g F b c) ≤
            ENNReal.ofReal (C * chiReal L β ^ 4 * flowG L β ^ (1 / 2 : ℝ)))
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∀ j : ℕ, 1 ≤ j → ∀ M_B : ℝ, ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let θ (k : EuclideanSpace ℝ (Fin 6)) := F19.rescaledTorusFrequency 1 k
        let phase (k : EuclideanSpace ℝ (Fin 6)) (d : Site) : ℂ := mFourier d (θ k)
        let logTau (k : EuclideanSpace ℝ (Fin 6)) (b : ℝ) :=
          Real.log (chiReal L b * phi L b.toNNReal (θ k))
        let Λ (k : EuclideanSpace ℝ (Fin 6)) := derivWithin (logTau k) (Set.Ici 0) β
        let R (φ : ℕ → ℂ) (k : EuclideanSpace ℝ (Fin 6)) :=
          labelledAttachmentX L β (phase k) φ + labelledAttachmentY L β (phase k) φ -
            (2 * Λ k : ℝ) * clockLabelledH L β (phase k) φ -
            labelledDomainLoss L β (phase k) φ + labelledInternalOpening L β (phase k) φ
        let ξ := corrLength L β
        let unit := flowG L β * chiReal L β * cycleUnitU L β 2
        let lam := flowLambda L β
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          let f := R test
          0 < ξ ∧ 0 < unit ∧ 0 < lam ∧ 1 ≤ clockScale L β ∧
          (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            0 < chiReal L β * phi L β (θ k) ∧
            DifferentiableWithinAt ℝ (logTau k) (Set.Ici 0) β ∧
            Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
              phase k (p.2.2.2 - p.2.2.1) * test p.2.1) (clockLabelledMeasure L β)) ∧
          ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ContDiffAt ℝ (2 * j : ℕ) f k ∧
            ∀ i : Fin 6, ‖iteratedDeriv (2 * j)
              (fun a : ℝ => f (k + a • EuclideanSpace.single i (1 : ℝ))) 0‖ ≤
              C * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)) * unit := by
  intro j hj M_B
  obtain ⟨CE, hCE, LE, hE⟩ := h_phased_path_remainder_term_derivative_bounds 1 inferInstance j hj
    δ c₀ K K' hδ hc₀ hc₀₁ (max 2 M_B)
  obtain ⟨CI, hCI, LI, -, hI⟩ := h_labelled_internal_opening_displaced_moment_bound δ c₀ K K'
    hδ hc₀ hc₀₁ j hj (max 2 M_B)
  obtain ⟨cw, hcw, Ct, hCt, Cw, hCw, Ca, hCa, LW, hW⟩ := h_stopped_scale_window 0 1 le_rfl one_pos δ
    (max 2 M_B) c₀ K K' hc₀ hc₀₁
  obtain ⟨D, -, LS, hS⟩ := Auxiliary663.scales δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  refine ⟨CE + CI * cw ^ (-(5 / 2 : ℝ)), by positivity, max (max LE LI) (max LW (max LS 1)),
    by omega, ?_⟩
  intro L hL T hHist hStop β hβ hs ht θ phase logTau Λ R ξ unit lam z hz test f
  simp only [ge_iff_le, max_le_iff] at hL
  have hL₁ : 1 ≤ L := hL.2.2.2
  have hβpos : 0 < β := NNReal.coe_pos.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
    (Auxiliary269.lambda_le_of_stopped hL₁ hHist hβ hs ht).1)
  obtain ⟨hlam, hlam₁, hn, -⟩ := hS L hL.2.2.1 T hHist β hβ hs ht
  have hξ : 0 < ξ := Auxiliary92.corrLength_pos hL₁ (NNReal.coe_pos.mpr hβpos) hβ
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL₁ hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hU : 0 < cycleUnitU L β 2 := by unfold cycleUnitU; positivity
  have hunit : 0 < unit := by
    change 0 < flowG L β * chiReal L β * cycleUnitU L β 2
    positivity
  have hs0 : entryS0 L / 2 ≤ flowTime L β := by
    have : 0 ≤ entryS0 L := by unfold entryS0; positivity
    linarith
  have hGw : cw * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β :=
    ((hW L hL.2.1 T hHist).2.2 β hβ hs0 ht).2.2.2.1
  let φ : ℕ → ℝ := clockTest (clockScale L β) z
  obtain ⟨hφ, -⟩ := Auxiliary2442.test_bounds hn hz
  have hφ₀ (N : ℕ) : 0 ≤ φ N := (hφ N).1
  have hcast : test = fun N => (φ N : ℂ) := funext fun N => (Auxiliary2442.test_cast _ _ _).symm
  have htn (N : ℕ) : ‖test N‖ ≤ 1 := by
    rw [hcast, Complex.norm_real, Real.norm_of_nonneg (hφ₀ N)]
    exact (hφ N).2
  have htest : BddAbove (Set.range fun N => ‖test N‖) := ⟨1, Set.forall_mem_range.mpr htn⟩
  have hgen (k : EuclideanSpace ℝ (Fin 6)) (hk : ‖k‖ * ξ ≤ 1) :=
    h_labelled_clock_generator_and_exact_remainder L hL₁ β hβpos hβ k hk test htest
  refine ⟨hξ, hunit, hlam, hn, fun k hk => ?_, fun k hk => ?_⟩
  · obtain ⟨_, hpos, _, _, _, hd, hi, _, _⟩ := hgen k hk
    exact ⟨hpos, hd, (hi test (by simp)).1⟩
  let w := Auxiliary2442.seedWeight φ hφ₀
  let w' := fun (ω : Bond → Bool) (B : Fin 1 → Finset Site) (b c _ _ : Site) => w ω B b c
  have hw (ω A b c) : w ω A b c ≤ 1 := NNReal.coe_le_coe.mp ((hφ _).2)
  have hm (A b c) : Measurable fun ω => w ω A b c :=
    (measurable_of_countable (fun n : ℕ => (⟨φ n, hφ₀ n⟩ : ℝ≥0))).comp
      (Auxiliary631.measurable_pivotalDist b c)
  have hEk := hE L hL.1.1 T hHist β hβ hs ht w' (fun _ _ _ _ _ _ => hw _ _ _ _)
    (fun _ _ _ _ _ => hm _ _ _) (fun h => absurd rfl h) k hk
  let E := Auxiliary659.err L β w
  have hEc : ContDiffAt ℝ (2 * j : ℕ) E k := by
    show ContDiffAt ℝ (2 * j : ℕ) (Auxiliary659.err L β w) k
    rw [← Auxiliary659.lifted_eq]
    exact hEk.2.2.1
  have hEb (e : Fin 6) : ‖iteratedDeriv (2 * j)
      (fun a : ℝ => E (k + a • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤
      CE * (flowG L β * chiReal L β * cycleUnitU L β (1 + 1)) * ξ ^ (2 * j) *
        lam ^ (-(2 : ℤ)) := by
    show ‖iteratedDeriv (2 * j)
      (fun a : ℝ => Auxiliary659.err L β w (k + a • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤ _
    rw [← Auxiliary659.lifted_eq]
    exact (hEk.2.2.2 e).2.2
  let I := fun k : EuclideanSpace ℝ (Fin 6) => labelledInternalOpening L β
    (fun d => mFourier d (F19.rescaledTorusFrequency 1 k)) test
  have hIj := internal_jet hβ hξ j test
    (B := CI * chiReal L β ^ 4 * flowG L β ^ (1 / 2 : ℝ)) (by positivity)
    (hI L hL.1.2 T hHist β hβ hs ht z hz) k
  have hθc : Continuous fun k' : EuclideanSpace ℝ (Fin 6) => F19.rescaledTorusFrequency 1 k' := by
    rw [show (fun k' => F19.rescaledTorusFrequency 1 k') = fun k' => Auxiliary580.θ k' from
      funext Auxiliary2442.frequency_eq]
    unfold Auxiliary580.θ
    fun_prop
  have hcont : Continuous fun k' : EuclideanSpace ℝ (Fin 6) =>
      chiReal L β * phi L β (F19.rescaledTorusFrequency 1 k') :=
    continuous_const.mul ((Auxiliary215.continuous_phi hβ).comp hθc)
  obtain ⟨_, hpos, _⟩ := hgen k hk
  have hev : ∀ᶠ k' in 𝓝 k, 0 < chiReal L β * phi L β (F19.rescaledTorusFrequency 1 k') :=
    hcont.continuousAt.eventually (lt_mem_nhds hpos)
  have heq (k' : EuclideanSpace ℝ (Fin 6))
      (hp : 0 < chiReal L β * phi L β (F19.rescaledTorusFrequency 1 k')) :
      f k' = E k' + I k' := by
    have hcenter : (Complex.ofReal (2 * Λ k')) = Auxiliary659.center L β k' := by
      have hc := Auxiliary2442.tau_center hL₁ hβ k' (by simpa only [Auxiliary2442.frequency_eq] using hp)
      simp only [Λ, logTau, θ, Auxiliary2442.frequency_eq, Complex.ofReal_mul, Complex.ofReal_ofNat,
        Auxiliary659.center, Auxiliary580.gx] at hc ⊢
      rw [hc]
      ring
    have hclock : clockLabelledH L β (phase k') test =
        labelledPhasedClockH L β (F19.rescaledTorusFrequency 1 k') test :=
      Auxiliary884.clock_eq hL₁ hβ _ htn
    have hphase : phase k' = F16.latticePhase k' := funext (Auxiliary2442.phase_eq k')
    have hx : E k' = _ := Auxiliary2442.exterior_eq hL₁ hβ k' φ hφ₀
    change labelledAttachmentX L β (phase k') test + labelledAttachmentY L β (phase k') test -
        (2 * Λ k' : ℝ) * clockLabelledH L β (phase k') test -
        labelledDomainLoss L β (phase k') test + I k' = E k' + I k'
    rw [hcenter, hclock, hx, hphase, hcast]
  have hfeq : f =ᶠ[𝓝 k] fun k' => E k' + I k' := hev.mono heq
  refine ⟨(hEc.add hIj.hd).congr_of_eventuallyEq hfeq, fun e => ?_⟩
  have hline : Tendsto (fun a : ℝ => k + a • EuclideanSpace.single e (1 : ℝ)) (𝓝 0) (𝓝 k) := by
    have hc : Continuous fun a : ℝ => k + a • EuclideanSpace.single e (1 : ℝ) := by fun_prop
    simpa using hc.tendsto 0
  have h1 : iteratedDeriv (2 * j) (fun a : ℝ => f (k + a • EuclideanSpace.single e (1 : ℝ))) 0 =
      iteratedDeriv (2 * j) (fun a : ℝ => E (k + a • EuclideanSpace.single e (1 : ℝ)) +
        I (k + a • EuclideanSpace.single e (1 : ℝ))) 0 :=
    (hfeq.comp_tendsto hline).iteratedDeriv_eq _
  have hIb : ‖iteratedDeriv (2 * j)
      (fun a : ℝ => I (k + a • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤
      CI * chiReal L β ^ 4 * flowG L β ^ (1 / 2 : ℝ) * ξ ^ (2 * j) :=
    hIj.bd e (2 * j) le_rfl
  rw [h1, iteratedDeriv_line_add hEc hIj.hd]
  have hkey := unit_key hG hχ hlam hlam₁ hcw hGw
  have hξj : 0 ≤ ξ ^ (2 * j) := by positivity
  change _ ≤ (CE + CI * cw ^ (-(5 / 2 : ℝ))) * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)) *
    (flowG L β * chiReal L β * (chiReal L β * (flowG L β * chiReal L β) ^ 2 * lam))
  refine (norm_add_le _ _).trans ((add_le_add (hEb e) hIb).trans ?_)
  have hu2 : cycleUnitU L β (1 + 1) = chiReal L β * (flowG L β * chiReal L β) ^ 2 * lam := by
    simp [cycleUnitU, lam]
  rw [hu2]
  have hCI := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hkey hξj) hCI.le
  nlinarith [hCI]

end Z6

end
