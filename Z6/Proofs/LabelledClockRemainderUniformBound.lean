module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
import all Z6.Proofs.PhasedPathRemainderCurvatureBound
import all Z6.Proofs.PhasedPathRemainderCurvatureBoundAux
import all Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import all Z6.Proofs.LabelledClockRemainderUniformBoundAux
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux8

/-!
# Uniform bound on the labelled clock remainder

The rank-one path bound controls the centred attachment and domain terms. At zero frequency the
labelled and scalar clock laws give the same generator, so their exact remainders agree.
Subtracting the exterior terms there bounds the internal opening contribution. The geometric test
is nonincreasing in the pivotal distance, so the unphased opening term dominates the norm of its
phased counterpart.
-/

public section

open Filter MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

set_option linter.unusedVariables false in

theorem labelled_clock_remainder_uniform_bound_of_inputs_v2
    (h_clock_scalar_and_volume_merger_generator :
    let equations (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (RH RM : ℝ) : Prop :=
      let H (b : ℝ) := ∫ N, φ N ∂clockMuH L b.toNNReal
      let M (b : ℝ) := ∫ N, φ N ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)
      let Hstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂clockMuH L b
      let Mstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂(clockMuZH L b + clockMuK L b)
      let Hrhs (b : ℝ≥0) :=
        2 * flowG L b * chiReal L b * H b + switchingFactor L b * Hstep b +
          cycleUnitU L b 3 * clockCycleSource L b φ
      let Mrhs (b : ℝ≥0) :=
        3 * flowG L b * chiReal L b * M b + switchingFactor L b * Mstep b +
          flowG L b * (volumeMoment L b 2).toReal * (1 + vRate L b / 3) * H b +
          cycleUnitU L b 3 * zetaReal L b * clockVolumeSource L b φ
      let G := flowG L β
      let χ := chiReal L β
      let ζ := zetaReal L β
      let pair (f : Set Site → Set Site → ℝ≥0∞) :=
        rootBracket L β (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
          ENNReal.ofReal (G * χ ^ 2)
      let Y (A B : Set Site) := mergeRate L A B / ENNReal.ofReal (G * χ)
      let Md (j : ℕ+) (A B : Set Site) :=
        ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β j F) B) A)
      let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
      let pairH := pair (fun A B => Y A B * Md 1 A B)
      let pairM := pair (fun A B => Y A B * ((Z A + Z B) * Md 1 A B + Md 2 A B))
      Integrable φ (clockMuH L β) ∧ Integrable (clockGeneratorTest φ) (clockMuH L β) ∧
      Integrable (fun p : ℕ × ℕ × Site => φ p.1) (F18.sourceLaw L β) ∧
      Integrable φ (clockMuZH L β + clockMuK L β) ∧
      Integrable (clockGeneratorTest φ) (clockMuZH L β + clockMuK L β) ∧
      Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * φ p.1)
        (F18.sourceLaw L β) ∧
      DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
      clockDiscreteLip φ < ⊤ ∧ pairH < ⊤ ∧ pairM < ⊤ ∧
      HasDerivWithinAt H (Hrhs β + RH) (Set.Ici 0) (β : ℝ) ∧
      HasDerivWithinAt M (Mrhs β + RM) (Set.Ici 0) (β : ℝ) ∧
      |RH| ≤ (⨆ N, |φ N|) * clockRhoH L β +
        clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * pairH.toReal ∧
      |RM| ≤ (⨆ N, |φ N|) * clockRhoM L β +
        clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * ζ * pairM.toReal
    (∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, 0 < β → (β : ℝ≥0∞) < criticalIntensity L →
      ∀ φ : ℕ → ℝ, BddAbove (Set.range fun N => |φ N|) →
        ∃ RH RM : ℝ, equations L β φ RH RM) ∧
    (∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          ∀ φ : ℕ → ℝ, BddAbove (Set.range fun N => |φ N|) →
            let G := flowG L β
            let χ := chiReal L β
            let ζ := zetaReal L β
            let U₂ := cycleUnitU L β 2
            0 < G * χ ∧ 0 < U₂ ∧ 0 < ζ ∧
            ∃ RH RM : ℝ, equations L β φ RH RM ∧
              |RH| / (G * χ * U₂) + |RM| / (G * χ * U₂ * ζ) ≤
                C * flowLambda L β ^ c * ((⨆ N, |φ N|) + clockScale L β * (clockDiscreteLip φ).toReal)))
    (h_labelled_clock_attachment_domain_and_internal_signs : ∀
    (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : (Fin 6 → ℤ) → ℝ) (φ : ℕ → ℝ) (_hf : ∀ z, 0 ≤ f z) (_hφ : ∀ n, 0 ≤ φ n),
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
    (h_continuation_supplies_spatial_transport_windows : ∀
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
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
    (h_labelled_clock_generator_and_exact_remainder : ∀
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβpos : 0 < β)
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
        HasDerivWithinAt μ
          ((2 : ℂ) * Λ * μ β + (a : ℂ) * labelledPhasedClockH L β θ (clockGeneratorTest φ) +
            (U₃ : ℂ) * clockPhasedSource L β φ k + R) (Set.Ici 0) β ∧
        R = labelledAttachmentX L β e φ + labelledAttachmentY L β e φ -
          2 * Λ * clockLabelledH L β e φ - labelledDomainLoss L β e φ +
          labelledInternalOpening L β e φ)
    (h_uniform_deficit_path_error_reduction : ∀ (rankMax : ℕ) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀)
    (_hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), ∀ M : ℝ,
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
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Space := EuclideanSpace ℝ (Fin 6)
        let G := flowG L β
        let χ := chiReal L β
        let gx := G * χ
        let ζ := zetaReal L β
        let μ := percolationMeasure L β
        let lam := flowLambda L β
        let θ (k : Space) : UnitAddTorus (Fin 6) := fun e =>
          ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
        let d (k : Space) (U : Finset Site) (u v : Site) :=
          ∑' z : Site, ∑' y : Site, F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let q (m : ℕ+) (U : Finset Site) (u v : Site) := (offDeficit L β U 1 m u v : ℂ)
        let rH (k : Space) (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B =>
            let del := (∑' x : Site, (attachWeight L B x : ℂ) *
              phasedDeletionIncrement L β B U x (-k)) / (gx * B.card : ℝ)
            (B.card : ℂ) * (markResidual L β (θ (-k)) B - del) *
              phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
        let r (p m : ℕ+) (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B => (((B.card : ℝ) ^ (p : ℕ) * contactResidual L β 1 B U *
            momentDeletionIncrement L β U B m v : ℝ) : ℂ)) (clusterOff U ω u)
        let r₂ (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B => ((ζ * B.card * contactResidual L β 2 B U *
            momentDeletionIncrement L β U B 1 v : ℝ) : ℂ)) (clusterOff U ω u)
        let change (take : ℂ → ℂ) (U : Finset Site) (f : Finset Site → ℂ)
            (rate : Set Site → ℝ) :=
          ∫ ω, ∑' Y : clustersOff U ω, (rate Y.val : ℂ) *
            finLift (fun B => take (f (U ∪ B) - f U)) Y ∂μ
        let normTerm : ℂ → ℂ := fun z => (‖z‖ : ℂ)
        let bound := C * lam ^ c
        0 < gx ∧ 0 < ζ ∧
        clockRhoH L β / (gx * cycleUnitU L β 2) +
          clockRhoM L β / (gx * cycleUnitU L β 2 * ζ) ≤ bound ∧
        ∀ (n : ℕ) [NeZero n], n ≤ rankMax →
          let internal (U : Finset Site) (ω : Bond → Bool) := fun e : Bond =>
            if ∀ x ∈ e.val, x ∈ U then ω e else false
          let kernel (i : Fin n) (k : Space) (take : ℂ → ℂ) (chord : Bool)
              (w : (Bond → Bool) → Finset Site → Site → Site → Site → Site → ℝ≥0)
              (ω : Bond → Bool) (A : Fin n → Finset Site) : ℂ × ℂ × ℂ :=
            let U := pathUnion A
            let a := (A i).card
            let W (Y : Set Site) := (mergeRate L U Y).toReal
            let Wmk (Y : Set Site) := (mergeRate L (A i) Y).toReal * (Y.encard : ℝ≥0∞).toReal
            let cut := if chord then
                ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
              else 0
            let rule (u v : Site) : ℂ × ℂ × ℂ :=
              let first := (gx : ℂ) * (∫ η, take (rH k U u v η) + take (rH (-k) U v u η) ∂μ) +
                change take U (fun D => d k D u v) W - (cut : ℂ) * d k U u v
              let marked := (a : ℂ) * ((gx : ℂ) *
                (∫ η, take (r 1 1 U u v η) + take (r 1 1 U v u η) ∂μ) +
                change take U (fun D => q 1 D u v) W - (cut : ℂ) * q 1 U u v) +
                (gx * a : ℝ) * take ((contactResidual L β 1 (A i) (otherClustersUnion A i) : ℂ) * q 1 U u v) +
                change take U (fun D => q 1 D u v) Wmk
              let second := (gx : ℂ) * (∫ η, take (r 1 2 U u v η) + 2 * take (r 2 1 U v u η) +
                take (r₂ U v u η) ∂μ) + change take U (fun D => q 2 D u v) W -
                (cut : ℂ) * q 2 U u v
              (first, marked, second)
            ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0),
            ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
              (interaction L (u.val - b) * interaction L (v.val - c) * (w (internal U ω) U b c u v : ℝ)) •
                rule u v
          let terms (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) (ω : Bond → Bool) :=
            fun A : {A : Fin n → Finset Site //
                (fun j => (A j : Set Site)) ∈ cycleTuples n ω (cluster ω 0)} =>
              (pathWeight L A.val).toReal • kern ω A.val
          let integrand (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) :=
            fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal)⁻¹ • ∑' A, terms kern ω A
          let normalized (e : ℂ × ℂ × ℂ) :=
            let unit := gx * cycleUnitU L β (n + 1)
            ‖e.1‖ / unit + ‖e.2.1‖ / (unit * ζ) + ‖e.2.2‖ / (unit * ζ)
          let estimate (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) :=
            (∀ᵐ ω ∂μ, Summable (terms kern ω)) ∧ Integrable (integrand kern) μ ∧
              normalized (∫ ω, integrand kern ω ∂μ) ≤ bound
          0 < cycleUnitU L β (n + 1) ∧
          ∀ (k : Space) (i : Fin n), ‖k‖ * corrLength L β ≤ 1 →
            estimate (kernel i k id true (fun _ _ _ _ _ _ => 1)) ∧
            estimate (kernel i k normTerm false (fun _ _ _ _ _ _ => 1)) ∧
            (n = 1 →
              ∀ w : (Bond → Bool) → Finset Site → Site → Site → Site → Site → ℝ≥0,
                (∀ F b c u v, Measurable fun ω => w ω F b c u v) →
                (∀ ω F b c u v, w ω F b c u v ≤ 1) →
                estimate (kernel i k id false w) ∧ estimate (kernel i k normTerm false w)))
    (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ M_B : ℝ,
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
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
          (∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ‖f k‖ ≤ C * lam ^ c * unit) := by
  intro M_B
  obtain ⟨cPath, hcPath, hPath⟩ :=
    h_uniform_deficit_path_error_reduction 1 Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τPath, hτPath, hPath⟩ := hPath (max 2 M_B)
  obtain ⟨cScalar, hcScalar, τScalar, hτScalar, hScalar⟩ :=
    h_clock_scalar_and_volume_merger_generator.2 δ M_B c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨D, hD, LScale, hScale⟩ := Auxiliary663.scales δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  refine ⟨min cPath cScalar, lt_min hcPath hcScalar, min τPath τScalar,
    lt_min hτPath hτScalar, ?_⟩
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨CP, hCP, LP, hPath⟩ := hPath τe hτe (hτe₀.trans (min_le_left _ _)) Klook
    profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨CS, hCS, LS, hScalar⟩ := hScalar τe hτe (hτe₀.trans (min_le_right _ _)) Klook
    profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  refine ⟨2 * CP + 2 * CS, by positivity, max (max LP LS) (max LScale 1), by omega, ?_⟩
  intro L hL T hStanding hStopped hVariance β hβ hs ht θ phase logTau Λ R ξ unit lam z hz test f
  have hL₁ : 1 ≤ L := by omega
  have hβpos : 0 < β := NNReal.coe_pos.mp ((by norm_num : (0 : ℝ) < 1 / 2).trans_le
    (Auxiliary269.lambda_le_of_stopped hL₁ hStanding.1 hβ hs ht).1)
  have ⟨hlam, hlam₁, hn, _⟩ := hScale L (by omega) T hStanding.1 β hβ hs ht
  have hξ : 0 < ξ := Auxiliary92.corrLength_pos hL₁ (NNReal.coe_pos.mpr hβpos) hβ
  have ⟨hg, hζ, hRho, hPath⟩ := hPath L (by omega) T hStanding β hβ hs ht
  obtain ⟨hU, hPath⟩ := hPath 1 (by omega)
  have hunit : 0 < unit := mul_pos hg hU
  let φ : ℕ → ℝ := clockTest (clockScale L β) z
  obtain ⟨hφ, hφanti⟩ := Auxiliary2442.test_bounds hn hz
  have hφ₀ (N : ℕ) : 0 ≤ φ N := (hφ N).1
  have hφ₁ (N : ℕ) : |φ N| ≤ 1 := by rw [abs_of_nonneg (hφ₀ N)]; exact (hφ N).2
  have hcast : test = fun N => (φ N : ℂ) := funext fun N => (Auxiliary2442.test_cast _ _ _).symm
  have htest : BddAbove (Set.range fun N => ‖test N‖) := by
    refine ⟨1, Set.forall_mem_range.mpr fun N => ?_⟩
    calc
      ‖test N‖ = ‖Complex.ofReal (clockTest (clockScale L β) z N)‖ :=
        congrArg norm (Auxiliary2442.test_cast _ _ _).symm
      _ = clockTest (clockScale L β) z N := by
        rw [Complex.norm_real, Real.norm_of_nonneg (hφ N).1]
      _ ≤ 1 := (hφ N).2
  have hgen (k : Auxiliary580.Space) (hk : ‖k‖ * ξ ≤ 1) :=
    h_labelled_clock_generator_and_exact_remainder L hL₁ β hβpos hβ k hk test htest
  refine ⟨hξ, hunit, hlam, hn, ?_, ?_⟩
  · intro k hk
    obtain ⟨_, hpos, _, _, _, hd, hi, _, _⟩ := hgen k hk
    exact ⟨hpos, hd, (hi test (by simp)).1⟩
  · let w := Auxiliary2442.seedWeight φ hφ₀
    let E (k : Auxiliary580.Space) := Auxiliary659.err L β w k
    let I (k : Auxiliary580.Space) := labelledInternalOpening L β (F16.latticePhase k) (fun j => (φ j : ℂ))
    have hw (ω A b c) : w ω A b c ≤ 1 := NNReal.coe_le_coe.mp ((hφ _).2)
    have hm (A b c) : Measurable fun ω => w ω A b c :=
      (measurable_of_countable (fun n : ℕ => (⟨φ n, hφ₀ n⟩ : ℝ≥0))).comp
        (Auxiliary631.measurable_pivotalDist b c)
    -- At rank one the tuple is determined by the seed, so the averaged test
    -- is a weight on the seed and its contact labels.
    obtain ⟨q, hq, hrep⟩ := Auxiliary659.average L β hw hm
    have hE (k : Auxiliary580.Space) (hk : ‖k‖ * ξ ≤ 1) : ‖E k‖ ≤ CP * lam ^ cPath * unit := by
      let wt (_ : Bond → Bool) (F : Finset Site) (b c _ _ : Site) := q (fun _ => F) b c
      have h := ((hPath k 0 hk).2.2 rfl wt (fun _ _ _ _ _ => measurable_const)
        (fun _ _ _ _ _ _ => hq _ _ _)).1
      exact (div_le_iff₀ hunit).mp (Auxiliary659.from_estimate hL₁ hβ hrep hq hw hm k hunit hζ
        (Auxiliary659.packed L β k false (fun A => q (fun _ => pathUnion A))) h
        (Auxiliary659.packed_one L β k rfl q))
    have hparts (k : Auxiliary580.Space) (hk : ‖k‖ * ξ ≤ 1) : f k = E k + I k := by
      obtain ⟨_, hpos, _, _, _, _, he, _, _⟩ := hgen k hk
      have hcenter : (Complex.ofReal (2 * Λ k)) = Auxiliary659.center L β k := by
        have hc := Auxiliary2442.tau_center hL₁ hβ k (by simpa only [Auxiliary2442.frequency_eq] using hpos)
        simp only [Λ, logTau, θ, Auxiliary2442.frequency_eq, Complex.ofReal_mul, Complex.ofReal_ofNat,
          Auxiliary659.center, Auxiliary580.gx] at hc ⊢
        rw [hc]
        ring
      have hclock := (he test (by simp)).2
      have hphase : phase k = F16.latticePhase k := funext (Auxiliary2442.phase_eq k)
      change labelledAttachmentX L β (phase k) test + labelledAttachmentY L β (phase k) test -
          (2 * Λ k : ℝ) * clockLabelledH L β (phase k) test -
          labelledDomainLoss L β (phase k) test + labelledInternalOpening L β (phase k) test = _
      rw [hcenter, ← hclock, hphase, hcast]
      exact (congrArg (· + I k) (Auxiliary2442.exterior_eq hL₁ hβ k φ hφ₀)).symm
    have hk₀ : ‖(0 : Auxiliary580.Space)‖ * ξ ≤ 1 := by simp
    obtain ⟨_, _, _, r, rm, hr, hrem⟩ :=
      hScalar L (by omega) T hStanding hStopped β hβ hs ht φ
        ⟨1, Set.forall_mem_range.mpr hφ₁⟩
    have hnorm : ‖(r : ℂ)‖ ≤ 2 * CS * lam ^ cScalar * unit := by
      rw [Complex.norm_real]
      apply (div_le_iff₀ hunit).mp
      have h1 : |r| / unit ≤ CS * lam ^ cScalar *
          ((⨆ N, |φ N|) + clockScale L β * (clockDiscreteLip φ).toReal) :=
        (le_add_of_nonneg_right (div_nonneg (abs_nonneg rm) (mul_pos hunit hζ).le)).trans hrem
      exact h1.trans ((mul_le_mul_of_nonneg_left (Auxiliary2442.test_lip hn hz) (by positivity)).trans_eq
        (by ring))
    -- Compare the two derivatives of the unphased clock observable.
    have hf0 : f 0 = (r : ℂ) := by
      obtain ⟨hθ, _, _, _, _, _, hstep, _, r₀, hd₀, hr₀⟩ := hgen 0 hk₀
      have hR : r₀ = f 0 := by
        unfold f R Λ logTau θ phase
        simpa only [logTwoPointFourierDeriv, Complex.ofReal_mul, Complex.ofReal_ofNat] using hr₀
      obtain ⟨_, _, _, _, _, _, _, _, _, _, hd, _, _, _⟩ := hr
      rw [hcast] at hd₀ hstep
      exact hR.symm.trans (Auxiliary2442.zero_remainder_eq hL₁ hβ hg.ne' φ hφ₁ hθ
        (by simpa only [Real.toNNReal_coe] using hd)
        (by simpa only [Real.toNNReal_coe] using hd₀) (hstep _ (by simp)).2)
    have hI₀ : ‖I 0‖ ≤ 2 * CS * lam ^ cScalar * unit + CP * lam ^ cPath * unit := by
      have hI₀ : I 0 = (r : ℂ) - E 0 := by rw [← hf0, hparts 0 hk₀]; ring
      rw [hI₀]
      exact (norm_sub_le ..).trans (add_le_add hnorm (hE 0 hk₀))
    have hcP := Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (min_le_left cPath cScalar)
    have hcS := Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (min_le_right cPath cScalar)
    intro k hk
    have hI := (Auxiliary2442.opening_le_zero_phase hL₁ hβ k φ hφ₁ hφanti).trans hI₀
    rw [hparts k hk]
    calc
      _ ≤ CP * lam ^ cPath * unit + (2 * CS * lam ^ cScalar * unit + CP * lam ^ cPath * unit) :=
        (norm_add_le ..).trans (add_le_add (hE k hk) hI)
      _ ≤ CP * lam ^ min cPath cScalar * unit +
          (2 * CS * lam ^ min cPath cScalar * unit + CP * lam ^ min cPath cScalar * unit) := by
        gcongr
      _ = _ := by ring

end Z6
