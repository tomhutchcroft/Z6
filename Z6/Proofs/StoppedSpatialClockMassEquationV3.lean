module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Sec7
public import Z6.External.Russo
import all Z6.Proofs.StoppedSpatialClockMassEquationAux
import all Z6.Proofs.NormalizedSpatialPathDeficitEquation
import Z6.Proofs.NormalizedSpatialPathDeficitEquationAux
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.ClockConstantBLastUnitImprovementAux

/-! # The stopped spatial clock mass equation -/

public section
open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology ContDiff RealInnerProductSpace
namespace Z6

namespace Auxiliary783

set_option linter.unusedVariables false in
private theorem derivative_eq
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
        HasDerivWithinAt μ
          ((2 : ℂ) * Λ * μ β + (a : ℂ) * labelledPhasedClockH L β θ (clockGeneratorTest φ) +
            (U₃ : ℂ) * clockPhasedSource L β φ k + R) (Set.Ici 0) β ∧
        R = labelledAttachmentX L β e φ + labelledAttachmentY L β e φ -
          2 * Λ * clockLabelledH L β e φ - labelledDomainLoss L β e φ +
          labelledInternalOpening L β e φ)
    {L : ℕ} (hL1 : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ))
    (hlog : ∀ θ : UnitAddTorus (Fin 6),
      HasDerivWithinAt (fun b : ℝ => Real.log (chiReal L b * phi L b.toNNReal θ))
        (flowG L β * chiReal L β * (markRayleigh L β θ).re) (Set.Ici 0) (β : ℝ))
    {D : E → ℂ} (hd' : ∀ k, HasDerivAt (fun b : ℝ => phasedPathDeficit L b.toNNReal 1 k)
      (D k) (β : ℝ)) :
    let θ (k : EuclideanSpace ℝ (Fin 6)) := F19.rescaledTorusFrequency 1 k
    let phase (k : EuclideanSpace ℝ (Fin 6)) (d : Site) : ℂ := mFourier d (θ k)
    let logTau (k : EuclideanSpace ℝ (Fin 6)) (b : ℝ) :=
      Real.log (chiReal L b * phi L b.toNNReal (θ k))
    let Λ (k : EuclideanSpace ℝ (Fin 6)) := derivWithin (logTau k) (Set.Ici 0) β
    let R (φ : ℕ → ℂ) (k : EuclideanSpace ℝ (Fin 6)) :=
      labelledAttachmentX L β (phase k) φ + labelledAttachmentY L β (phase k) φ -
        (2 * Λ k : ℝ) * clockLabelledH L β (phase k) φ -
        labelledDomainLoss L β (phase k) φ + labelledInternalOpening L β (phase k) φ
    0 < switchingFactor L β ∧ 0 < cycleUnitU L β 3 ∧
    ∀ᶠ k in 𝓝 (0 : E), D k =
      ((2 * (flowG L β * chiReal L β) : ℝ) : ℂ) * markRayleigh L β (Auxiliary580.θ k) *
        phasedPathDeficit L β 1 k +
      ((3 * switchingFactor L β : ℝ) : ℂ) * wave (clockLabelledMeasure L β) displacement piv k +
      (cycleUnitU L β 3 : ℂ) * clockPhasedSource L β (fun _ => 1) k + R (fun _ => 1) k := by
  intro θ phase logTau Λ R
  have hgen := fun k hk => h_labelled_clock_generator_and_exact_remainder
    L hL1 β (NNReal.coe_pos.mp hx) hb k hk (fun _ => 1) bdd
  obtain ⟨_,_,ha,hc3,_⟩ := hgen 0 (by simp)
  refine ⟨ha,hc3,?_⟩
  have hnear : ∀ᶠ k in 𝓝 (0 : E), ‖k‖ * corrLength L β < 1 :=
    (continuous_norm.mul continuous_const).continuousAt.eventually (gt_mem_nhds (by simp))
  filter_upwards [hnear] with k hk
  obtain ⟨hθ,_,_,_,_,_,hi,_,r,hd₀,hr₀⟩ := hgen k hk.le
  have hr' : r = R (fun _ => 1) k := by
    simp only [R, Complex.ofReal_mul, Complex.ofReal_ofNat]
    exact hr₀
  have hl' : logTwoPointFourierDeriv L β (F19.rescaledTorusFrequency 1 k) hθ =
      flowG L β * chiReal L β * (markRayleigh L β (Auxiliary580.θ k)).re := by
    have htθ : F19.rescaledTorusFrequency 1 k = Auxiliary580.θ k := by
      funext i; simp [F19.rescaledTorusFrequency, Auxiliary580.θ]
    exact ((hlog _).derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)).trans (by rw [htθ])
  have hw := (hi (clockGeneratorTest (fun _ => 1)) (by simp)).2
  simp only [Real.toNNReal_coe, rank_one, hw, gen_wave, hr', hl', Complex.ofReal_mul,
    Auxiliary565.real_ray hb] at hd₀
  rw [(hd' k).unique (hd₀.hasDerivAt (Ici_mem_nhds hx))]
  push_cast
  ring

end Auxiliary783

open Auxiliary783

set_option linter.unusedVariables false in
/-- The labelled generator identifies the intensity derivative, the remainder estimate controls its
last curvature term, and the stopped scales give the small rates. Continuation supplies histories
in the global application. Here EntryStanding already contains the requisite history. -/
theorem stopped_spatial_clock_mass_equation_of_inputs_v3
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
        HasDerivWithinAt μ
          ((2 : ℂ) * Λ * μ β + (a : ℂ) * labelledPhasedClockH L β θ (clockGeneratorTest φ) +
            (U₃ : ℂ) * clockPhasedSource L β φ k + R) (Set.Ici 0) β ∧
        R = labelledAttachmentX L β e φ + labelledAttachmentY L β e φ -
          2 * Λ * clockLabelledH L β e φ - labelledDomainLoss L β e φ +
          labelledInternalOpening L β e φ)
    (h_labelled_clock_remainder_bounds : ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (J : ℕ), ∃ C > (0 : ℝ), ∃ Cder : ℕ → ℝ,
      (∀ j : ℕ, 1 ≤ j → j ≤ J → 0 < Cder j) ∧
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
            ‖f k‖ ≤ C * lam ^ c * unit) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ J →
            ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
              ContDiffAt ℝ (2 * j : ℕ) f k ∧
              ∀ i : Fin 6, ‖iteratedDeriv (2 * j)
                (fun a : ℝ => f (k + a • EuclideanSpace.single i (1 : ℝ))) 0‖ ≤
                Cder j * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)) * unit) ∧
          ContDiffAt ℝ 2 f 0 ∧
          ‖Laplacian.laplacian f 0‖ ≤ C * lam ^ (c / 2) * unit * ξ ^ 2)
    (h_clock_stopped_scale_consequences : ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
      ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let dlam := timeDeriv L (flowLambda L) β
          DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
          0 < lam ∧ 0 < clockScale L β ∧
          0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
          10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
          cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
          (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
            C_A * lam ^ A)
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
    ∀ (momentOrder h r N profileOrder : ℕ),
    1 ≤ profileOrder →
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
    (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ M_B : ℝ,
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
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T - 1 →
        let θ (k : EuclideanSpace ℝ (Fin 6)) := F19.rescaledTorusFrequency 1 k
        let phase (k : EuclideanSpace ℝ (Fin 6)) (d : Site) : ℂ := mFourier d (θ k)
        let logTau (k : EuclideanSpace ℝ (Fin 6)) (b : ℝ) :=
          Real.log (chiReal L b * phi L b.toNNReal (θ k))
        let Λ (k : EuclideanSpace ℝ (Fin 6)) := derivWithin (logTau k) (Set.Ici 0) β
        let R (φ : ℕ → ℂ) (k : EuclideanSpace ℝ (Fin 6)) :=
          labelledAttachmentX L β (phase k) φ + labelledAttachmentY L β (phase k) φ -
            (2 * Λ k : ℝ) * clockLabelledH L β (phase k) φ -
            labelledDomainLoss L β (phase k) φ + labelledInternalOpening L β (phase k) φ
        let sig (b : ℝ) := clockSigma L b.toNNReal (0 : ℝ)
        let H := clockHTransform L β (0 : ℝ)
        let f (d : Site) : ℝ := ‖latticeEuclid d‖ ^ 2
        let norm := flowG L β * chiReal L β * cycleUnitU L β 2 * xiSqReal L β
        let lam := flowLambda L β
        let u := uRate L β
        let g := gRate L β
        0 < norm ∧ 0 < lam ∧ 0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ sig (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
          f (p.2.2.2 - p.2.2.1) * (1 + (p.2.1 : ℝ))) (clockLabelledMeasure L β) ∧
        Integrable (fun p : ℕ × ℕ × Site => f p.2.2) (F18.sourceLaw L β) ∧
        clockH L β Set.univ < ⊤ ∧
        ContDiffAt ℝ 2 (clockPhasedSource L β (fun _ => 1)) 0 ∧
        ContDiffAt ℝ 2 (R (fun _ => 1)) 0 ∧
        timeDeriv L sig β + (2 + 2 * g + timeDeriv L (flowLambda L) β / lam + u) * sig β =
          2 * (1 + u) * H +
            3 * switchingFactor L β * clockLabelledH L β f (fun N => (N : ℝ)) / norm +
            (clockSpatialSource L β (fun _ => 1)).re -
            (Laplacian.laplacian (R (fun _ => 1)) 0).re / norm ∧
        -C ≤ timeDeriv L sig β + 3 * sig β := by
  intro M_B
  obtain ⟨c,hc,τ₀,hτ₀,hrem⟩ := h_labelled_clock_remainder_bounds Cb CopAbs δ c₀ Ce K K'
    hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨A,_,hA,_,hscale⟩ := h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨_,_,L₁,hscale⟩ := hscale 1
  obtain ⟨L₂,hray⟩ := rayleigh_data δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  have hlim : Tendsto (fun L => c₀⁻¹ * entryJ L) atTop (𝓝 0) := by
    simpa using (tendsto_nhdsWithin_iff.mp Auxiliary521.tendsto_entryJ).1.const_mul c₀⁻¹
  obtain ⟨L₃,hsml⟩ := eventually_atTop.1
    (hlim.eventually (gt_mem_nhds (lt_min zero_lt_one (show 0 < 1 / 4 / A by positivity))))
  refine ⟨τ₀,hτ₀,?_⟩
  intro τe hτ hτ' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨C,hC,_,_,L₄,hL₄,hrem⟩ := hrem τe hτ hτ' Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
    Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst 1
  refine ⟨C,hC,max (max L₁ L₂) (max L₃ L₄),hL₄.trans ((le_max_right _ _).trans (le_max_right _ _)),?_⟩
  intro L hL T hSt hstop hvar β hb hs ht θ phase logTau Λ R sig H f norm lam u g
  obtain ⟨hL₁₂,hL₃₄⟩ := max_le_iff.mp hL
  obtain ⟨hl₁,hl₂⟩ := max_le_iff.mp hL₁₂
  obtain ⟨hl₃,hl₄⟩ := max_le_iff.mp hL₃₄
  have hL1 : 1 ≤ L := hL₄.trans hl₄
  have ht' : flowTime L β ≤ T := ht.trans (sub_le_self _ zero_le_one)
  have hcrit : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  obtain ⟨hx',hlam⟩ := Auxiliary269.lambda_le_of_stopped hL1 hSt.1 hb hs ht'
  have hx : 0 < (β:ℝ) := lt_of_lt_of_le (by norm_num) hx'
  have hsmall := hlam.trans (hsml L hl₃).le
  obtain ⟨hl1,hla⟩ := le_min_iff.mp hsmall
  have hla' : A * flowLambda L β ≤ 1 / 4 := by
    rw [mul_comm]
    exact (le_div_iff₀ hA).mp hla
  have hg := mul_pos (Auxiliary243.flowG_pos hL1 hb) (chiReal_pos hcrit)
  obtain ⟨hdG,_,hdS,hdl,hl,_,_,hrate,hdlam,_⟩ :=
    hscale L hl₁ T hSt.1 hstop β hb hs ht'
  obtain ⟨hlog,hax,hsum⟩ := hray L hl₂ T hSt.1 β hb hs ht'
  have hzero : clockTest (clockScale L β) ((0:ℝ):ℂ) = fun _ => 1 := by
    funext N
    simp [clockTest]
  have hbound := hrem L hl₄ T hSt hstop hvar β hb hs ht' 0 (by constructor <;> norm_num)
  simp only [hzero] at hbound
  obtain ⟨hξ,hn,_,_,_,_,_,hr,hR⟩ := hbound
  have hz : 0 < xiSqReal L β := by rw [← corrLength_sq]; positivity
  have hu : 0 < cycleUnitU L β 2 := pos_of_mul_pos_right hn hg.le
  obtain ⟨_,D,hd,hd',hdlap⟩ := Auxiliary565.mixed_path hL1 hb hx 1
  obtain ⟨ha,hc3,he⟩ := derivative_eq h_labelled_clock_generator_and_exact_remainder
    hL1 hb hx hlog hd'
  obtain ⟨hi,hj,hcS,hS,heq⟩ := lap_gen hL1 hb hx hax hsum hd.contDiffAt hr
    (mul_pos (by norm_num) ha) hc3 he
  obtain ⟨hsig,heq'⟩ := normalized hL1 hb hx hg hu hz hdlap heq
  refine ⟨mul_pos hn hz, hl, hu, hz, (Auxiliary755.differentiableAt_flowTime hx hcrit).differentiableWithinAt,
    by rw [derivWithin_flowTime hx.le hcrit]; exact hg, hsig, hdl.differentiableWithinAt,
    hdG.differentiableWithinAt, hdS.differentiableWithinAt, ?_, hj, (path_zero hb hu).1, hcS,
    hr, heq', lower_bound hC hc hg hu hz ha hl hl1 hla' hrate hdlam hR hS heq'⟩
  simp only [mul_add, mul_one]
  exact (path_moment hL1 hb hx).1.add hi

end Z6
