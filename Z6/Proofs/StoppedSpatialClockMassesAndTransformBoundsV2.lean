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
public import Z6.Defs.Sec7
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.ClockFilteredExteriorVolumeAndDisplacement
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.StoppedSpatialClockMassesAndTransformBoundsAux

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate
open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate
open MeasureTheory Filter
open scoped NNReal ENNReal Topology
open MeasureTheory
open scoped NNReal ENNReal BigOperators
open scoped NNReal ENNReal BigOperators Pointwise
open Filter MeasureTheory UnitAddTorus Asymptotics
open scoped NNReal ENNReal Topology RealInnerProductSpace
open Filter MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open Classical
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology RealInnerProductSpace
open MeasureTheory ProbabilityTheory UnitAddTorus
open scoped NNReal ENNReal Topology Classical
/-! # Stopped spatial clock masses and transform bounds -/

public section

namespace Z6

open Auxiliary781

-- The transform bound on the analytic-transfer disk follows directly from positivity.
set_option linter.unusedVariables false in
theorem stopped_spatial_clock_masses_and_transform_bounds_of_inputs_v2
    (h_stopped_spatial_clock_exact_forcing : ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), ∀ M_B : ℝ,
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
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        let F_S := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β
        let G := flowG L β
        let χ := chiReal L β
        let Γ (A : Finset Site) :=
          ((attachMoment L β A 1).toReal - G * χ * A.card) *
            ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2
        let Γterm := 4 * clusterAverageReal L β (finLift Γ) / (G ^ 2 * χ ^ 3 * xiSqReal L β)
        spatialSecondMoment L β < ⊤ ∧ 0 < s₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        0 < flowLambda L β ∧ 0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧
        lossPSpatial L β < ⊤ ∧ 0 ≤ (lossPSpatial L β).toReal ∧
        (∀ A : Finset Site, attachMoment L β A 1 < ⊤ ∧ attachSecondMoment L β A < ⊤) ∧
        Integrable (fun cfg : Bond → Bool => finLift Γ (cluster cfg 0) / ((cluster cfg 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β) ∧
        Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
          ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2) (clockLabelledMeasure L β) ∧
        F_S = Γterm - flowLambda L β * (lossPSpatial L β).toReal /
          (cycleUnitU L β 2 * xiSqReal L β) - 2 * flowLambda L β * clockSigma L β (0 : ℝ) ∧
        |Γterm| ≤ C * flowLambda L β ^ (1 + c))
    (h_scalar_evolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
    ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (vRate L) (Set.Ici 0) β ∧
      timeDeriv L (vRate L) β + (1 + gRate L β + vRate L β / 3) * vRate L β =
        (derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
            2 / 3 * vRate L β ^ 2) - 3 * gRate L β) ∧
    ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (uRate L) (Set.Ici 0) β ∧
      timeDeriv L (uRate L) β + (1 + gRate L β + uRate L β) * uRate L β =
        (derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β) -
          2 * gRate L β) ∧
    (DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
      timeDeriv L (flowLambda L) β = (2 * vRate L β - 3 * uRate L β) * flowLambda L β))
    (h_clock_stopped_scale_consequences : ∀
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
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
    (h_stopped_spatial_clock_mass_equation : ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        -C ≤ timeDeriv L sig β + 3 * sig β)
    (h_clock_stopped_masses_and_transport_errors : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
      ClockStoppedBounds L δ M_B (entryS0 L) T → EntryStrictVariance Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        clockH L β Set.univ < ⊤ ∧ clockHTransform L β (0 : ℝ) ≤ 3 ∧
        (flowTime L β ≤ T - 1 →
          clockM L β Set.univ < ⊤ ∧ clockMTransform L β (0 : ℝ) ≤ C ∧
          ∀ z : ℝ, 0 < z → z ≤ 1 / 2 →
            let H (b : ℝ) (w : ℝ) := clockHTransform L b.toNNReal w
            let M (b : ℝ) (w : ℝ) := clockMTransform L b.toNNReal w
            let ez := clockTest (clockScale L β) z
            let lam := flowLambda L β
            DifferentiableAt ℝ (fun b => H b z) (β : ℝ) ∧
            DifferentiableAt ℝ (fun b => M b z) (β : ℝ) ∧
            DifferentiableAt ℝ (H β) z ∧ DifferentiableAt ℝ (M β) z ∧
            Integrable ez (clockH L β) ∧ Integrable ez (clockM L β) ∧
            Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β) ∧
            Integrable (fun _ : ℕ => (1 : ℝ)) (clockM L β) ∧
            Integrable (fun p : ℕ × ℕ × Site => ez p.1) (F18.sourceLaw L β) ∧
            Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * ez p.1) (F18.sourceLaw L β) ∧
            ∃ ρ₁ ρ₂ : ℝ,
              timeDeriv L (fun b => H b z) β + (1 + z) * deriv (H β) z + H β z =
                2 * (H β 0 - H β z) / z + clockCycleSource L β ez + ρ₁ ∧
              timeDeriv L (fun b => M b z) β + (1 + z) * deriv (M β) z + 2 * M β z =
                2 * (M β 0 - M β z) / z + H β z + clockVolumeSource L β ez + ρ₂ ∧
              |ρ₁| ≤ C * lam ^ c ∧ |ρ₂| ≤ C * lam ^ c))
    (h_clock_analytic_error_transfer :
    let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
    (∀ (E : ℂ → ℂ) (M ε : ℝ), AnalyticOnNhd ℂ E D →
      (∀ z ∈ D, ‖E z‖ ≤ M) →
      (∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖E (x : ℂ)‖ ≤ ε) →
      ∀ (m : ℕ), 1 ≤ m →
      ‖clockFilter m E‖ ≤ 8 ^ m * Real.sqrt (M * ε) ∧
      ‖clockFilter m (deriv E)‖ ≤ 32 * ((m : ℝ) + 1) * 8 ^ m * Real.sqrt (M * ε)) ∧
    (∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ q : ℕ, IsClockCutOrder q → ∀ Ce : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop : ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (Klook Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) (ℓ₀ : ℝ), 0 ≤ ℓ₀ →
      ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        1 ≤ clockScale L β →
      ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
        ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
        ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
          (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
          (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
          let n := clockScale L β
          let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
            pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
          let asComplex := fun (law : LabelledTest g a → ℝ) (insert : LabelledTest g a → LabelledTest g a)
            (F : (Fin g.n → Bond → Bool) → (Fin g.m → Site × Site) →
              ((i : Fin g.n) → Fin (a i) → Site) → ℂ) =>
              let part (p : ℂ → ℝ) := law (insert (fun η _ ℓ v => ENNReal.ofReal (p (F η ℓ v))))
              ((part Complex.re - part (fun u => -u.re) : ℝ) : ℂ) +
                Complex.I * ((part Complex.im - part (fun u => -u.im) : ℝ) : ℂ)
          let genuine := exposureG L β g root a
          let alternating := exposureIe L β g root a
          let density (w : EuclideanSpace ℝ (Fin 6)) :=
            profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
          let bounded (E : ℂ → ℂ) :=
            AnalyticOnNhd ℂ E D ∧ ∀ z ∈ D, ‖E z‖ ≤ C
          let claim (insert : LabelledTest g a → LabelledTest g a)
              (m : Measure (EuclideanSpace ℝ (Fin 6)))
              (density' : EuclideanSpace ℝ (Fin 6) → ℝ) :=
            ∀ (vary : Fin d → Bool) (fixed : Fin d → ℝ),
              (∀ i, fixed i ∈ Set.Icc 0 (1 / 2)) →
              let atZ (z : ℂ) (i : Fin d) : ℂ := if vary i then z else (fixed i : ℂ)
              let F (z : ℂ) (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) :=
                ∏ i, clockTest n (atZ z i) (N η ℓ i)
              let model (z : ℂ) (w : EuclideanSpace ℝ (Fin 6)) :=
                (density' w : ℂ) * ∏ i, clockRadialKernel (atZ z i) (profilePsi w)
              (∀ z ∈ D, Integrable (model z) m) ∧
              bounded (fun z => asComplex genuine insert (fun η ℓ _ => F z η ℓ) -
                (∫ w, model z w ∂m)) ∧
              ∀ b : (Fin g.m → Site × Site) →
                  ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0,
                (∀ ℓ v, b ℓ v ≤ 1) →
                let Fb (z : ℂ) := fun η ℓ v => (b ℓ v : ℂ) * F z η ℓ
                bounded (fun z => asComplex genuine insert (Fb z) -
                  asComplex alternating insert (Fb z))
          let one : LabelledTest g a := fun _ _ _ _ => 1
          let massG := exposureSum L β g root
            (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
            (fun ω _ _ => ω none) a one
          let massA := exposureSum L β g root
            (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
              ∀ i, g.odd i = true →
                (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
            (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) a one
          massG < ⊤ ∧ massA < ⊤ ∧
          claim id omegaMeasure density ∧
          (∀ (l : Fin g.n), g.odd l = false → 0 < a l →
            ∀ cap : Finset Site → (Fin (a l) → Site) → ℝ≥0,
              (∀ A v, cap A v ≤ 1) →
              (∀ A v t, cap (t +ᵥ A) (fun j => t + v j) = cap A v) →
              (∀ A B v, A ⊆ B → (∀ j, v j ∈ A) → cap A v ≤ cap B v) →
            let insertCap (F : LabelledTest g a) : LabelledTest g a := fun η A ℓ v =>
              (cap (A l) (v l) : ℝ≥0∞) * F η A ℓ v
            let diagonal (w : EuclideanSpace ℝ (Fin 6)) :=
              let θ : UnitAddTorus (Fin 6) :=
                fun i => ((w i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
              let u := normalizedMark L β θ
              let f := finLift fun A : Finset Site =>
                (∑ v : Fin (a l) → A, (cap A (fun j => (v j).val) : ℝ)) /
                  zetaReal L β ^ (a l)
              (clusterInner L β u (fun A => (f A : ℂ) * u A)).re
            let domDensity (w : EuclideanSpace ℝ (Fin 6)) :=
              profilePsi w ^ (2 * k) * diagonal w *
                ∏ i ∈ Finset.univ.erase l, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
            let Ω := flowLambda L β ^ (-(1 / 1000000 : ℝ))
            claim insertCap (omegaMeasure.restrict {w | ‖w‖ ≤ Ω}) domDensity)) ∧
      (∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let h (z : ℂ) (b : ℝ) := (weight b : ℂ) * (clockHTransform L b.toNNReal z - clockHProfile z)
        let m (z : ℂ) (b : ℝ) := (weight b : ℂ) * (clockMCirc L b.toNNReal z - clockMCircProfile z)
        let JH (z : ℂ) := ∫ b in (βs : ℝ)..(βt : ℝ), h z b
        let JM (z : ℂ) := ∫ b in (βs : ℝ)..(βt : ℝ), m z b
        let K₁ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, ((1 - r : ℝ) : ℂ) * clockRadialKernel z r
        let K₂ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (r : ℂ) * clockRadialKernel z r
        let EH (z : ℂ) := JH z - K₁ z * JH 0
        let EM (z : ℂ) := JM z - K₂ z * JM 0
        IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) →
        (∫ b in (βs : ℝ)..(βt : ℝ), weight b) ≤ ℓ₀ →
        (∀ z ∈ insert (0 : ℂ) D, IntervalIntegrable (h z) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (m z) volume (βs : ℝ) (βt : ℝ)) ∧
        AnalyticOnNhd ℂ EH D ∧ AnalyticOnNhd ℂ EM D ∧
        ∀ z ∈ D, ‖EH z‖ ≤ C * ℓ₀ ∧ ‖EM z‖ ≤ C * ℓ₀)))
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
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T - 1 →
        let sig₀ := clockSigma L β (0 : ℝ)
        let H₀ := clockHTransform L β (0 : ℝ)
        let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
        0 < cycleUnitU L β 2 ∧ 0 < xiSqReal L β ∧ 1 ≤ clockScale L β ∧
        0 ≤ sig₀ ∧ sig₀ ≤ C ∧ |clockX L β (0 : ℝ)| ≤ C ∧
        (∀ z ∈ Set.Icc (0 : ℝ) (clockScale L β),
          Integrable (clockTest (clockScale L β) z) (clockH L β) ∧
          Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
            ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2 * clockTest (clockScale L β) z p.2.1)
            (clockLabelledMeasure L β) ∧
          |clockSigma L β z| ≤ sig₀ ∧ |clockX L β z| ≤ sig₀ + 2 * H₀) ∧
        (∀ z ∈ D,
          Integrable (clockTest (clockScale L β) z) (clockH L β) ∧
          Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
            ((‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2 : ℝ) : ℂ) *
              clockTest (clockScale L β) z p.2.1) (clockLabelledMeasure L β) ∧
          ‖clockSigma L β z‖ ≤ sig₀ ∧ ‖clockX L β z‖ ≤ sig₀ + 2 * H₀) := by
  -- Fix an auxiliary continued history, with the tolerance chosen to serve all three estimates.
  have hδsmall : (1e-8 : ℝ) ≤ 1e-8 := le_rfl
  have hq : IsClockCutOrder 2702 := ⟨by decide, by decide, by decide⟩
  obtain ⟨c₁, Ce₁, _, Cb₁, CopAbs₁, hc₁, hc₁', _, _, K₁, K₁', hcontinue⟩ :=
    h_continuation_supplies_spatial_transport_windows 1e-8 2 (by norm_num) hδsmall
      (by norm_num) 2702 hq ∅ ∅ (by simp) (by simp)
  obtain ⟨c, hc, hforce⟩ := h_stopped_spatial_clock_exact_forcing Cb₁ CopAbs₁
    1e-8 c₁ Ce₁ K₁ K₁' hδsmall hc₁ hc₁' 1 1 1 1 1
  obtain ⟨τf, hτf, hforce⟩ := hforce 8
  obtain ⟨τm, hτm, hmass⟩ := h_stopped_spatial_clock_mass_equation Cb₁ CopAbs₁
    1e-8 c₁ Ce₁ K₁ K₁' hδsmall hc₁ hc₁' 1 1 1 1 1 8
  obtain ⟨_, _, τh, hτh, hmassH⟩ := h_clock_stopped_masses_and_transport_errors Cb₁ CopAbs₁
    1e-8 8 c₁ Ce₁ K₁ K₁' hδsmall hc₁ hc₁' 1 1 1 1 1
  obtain ⟨A, _, hA, _, hscale⟩ :=
    h_clock_stopped_scale_consequences 1e-8 8 c₁ K₁ K₁' hc₁ hc₁'
  obtain ⟨D₁, hD₁, Ls, hscale⟩ := hscale 1
  let τ := min (min τf τm) τh
  have hτ : 0 < τ := lt_min (lt_min hτf hτm) hτh
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcontinue⟩ :=
    hcontinue 1 1 τ 1 1 1 one_pos one_pos hτ one_pos one_pos one_pos
  obtain ⟨R₁, a₁, R₂, a₂, _, _, _, _, hcontinue⟩ :=
    hcontinue 2 1 1 1 2 (by norm_num) 0 le_rfl
  obtain ⟨Cσ, Cop₁, Cprofile₁, Cmark₁, Cform₁, CI₁, Cweak₁, cut, Ccut, Cpair, Ctail,
    Cpiv, Csrc, Crow, Csplit, Cenv, Chs, _, _, _, _, _, _, _, _, Lc, hLc, hcontinue⟩ :=
    hcontinue R₁ a₁ R₂ a₂ le_rfl le_rfl le_rfl le_rfl
  obtain ⟨F, hF, Lf, _, hforce⟩ := hforce τ hτ
    ((min_le_left _ _).trans (min_le_left _ _)) 0 2 1 1 1
    R₁ a₁ R₂ a₂ cut CI₁ Cweak₁ Cop₁ Cprofile₁ Cmark₁ Cform₁
    Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv
  obtain ⟨J, hJ, Lj, _, hmass⟩ := hmass τ hτ
    ((min_le_left _ _).trans (min_le_right _ _)) 0 2 1 1 1
    R₁ a₁ R₂ a₂ cut CI₁ Cweak₁ Cop₁ Cprofile₁ Cmark₁ Cform₁
    Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv
  obtain ⟨_, _, Lh, hmassH⟩ := hmassH τ hτ (min_le_right _ _) 0 2 1 1 1
    R₁ a₁ R₂ a₂ cut CI₁ Cweak₁ Cop₁ Cprofile₁ Cmark₁ Cform₁
    Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv
  let L₀ := max (max Lc Ls) (max (max Lf Lj) (max Lh ⌈c₁⁻¹ * (D₁ + 1)⌉₊))
  let B := F + (1 + 2 * A) * A + 2 * A + A ^ 2
  let C := Real.exp 3 * (J / 3 + (B + 2 * A) / 2) + 6
  have hB : 0 < B := by dsimp [B]; positivity
  have hC : 0 < C := by dsimp [C]; positivity
  -- The continued history gives bounds uniform in the outer stopped parameters.
  intro M_B
  refine ⟨1, one_pos, ?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  refine ⟨C, hC, L₀, by dsimp [L₀]; omega, ?_⟩
  intro L hL T hSt hstop hvar hloss β hb hs ht
  have hLc' : Lc ≤ L := by dsimp [L₀] at hL; omega
  have hL1 := hLc.trans hLc'
  let σ (b : ℝ) := clockSigma L b.toNNReal (0 : ℝ)
  let w (b : ℝ) := uRate L b / flowLambda L b
  have hpoint (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (hs : entryS0 L ≤ flowTime L b) :
      (0 < cycleUnitU L b 2 ∧ 0 < xiSqReal L b ∧ 1 ≤ clockScale L b ∧
        clockH L b univ < ⊤ ∧ clockHTransform L b (0 : ℝ) ≤ 3 ∧
        Integrable distSq (clockLabelledMeasure L b)) ∧
      (DifferentiableAt ℝ (flowTime L) b ∧ DifferentiableAt ℝ w b ∧
        DifferentiableAt ℝ σ b ∧ 0 < deriv (flowTime L) b ∧ 0 ≤ σ b ∧ |w b| ≤ A ∧
        -J ≤ deriv σ b / deriv (flowTime L) b + 3 * σ b ∧
        deriv w b / deriv (flowTime L) b ≤ B - 2 * σ b) := by
    -- The mass equation is available at b on this continued history through time t(b) + 1.
    let T' := flowTime L b + 1
    have ht' : flowTime L b ≤ T' := by dsimp [T']; linarith
    have ht₁ : flowTime L b ≤ T' - 1 := by dsimp [T']; linarith
    obtain ⟨hfull, hstop, _⟩ := hcontinue L hLc' T' (hs.trans ht')
    obtain ⟨hHist, hG, hEnergy, hWeak, _, hOp, hThreshold, hRows, _, hVar, _, hCycle, _⟩ :=
      hfull
    have hM : max (2 : ℝ) 8 = 8 := max_eq_right (by norm_num)
    have hM' : (4 : ℝ) * 2 = 8 := by norm_num
    rw [hM'] at hHist hstop
    have hHist' : EntryHistory L 1e-8 (max 2 8) c₁ K₁ K₁' T' := by
      simpa only [hM] using hHist
    have hStanding : EntryStanding L 1e-8 (max 2 8) c₁ K₁ K₁' T' Cb₁ CopAbs₁ 0 2
        Cop₁ Cprofile₁ Cmark₁ Cform₁ CI₁ Cweak₁ τ R₁ a₁ 1 1 1 1 1 1 1 1 R₂ a₂ cut
        Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv :=
      ⟨hHist', hG, hEnergy, hWeak, hOp, hThreshold, hRows, hCycle⟩
    have hLf' : Lf ≤ L := by dsimp [L₀] at hL; omega
    have hLj' : Lj ≤ L := by dsimp [L₀] at hL; omega
    have hLh' : Lh ≤ L := by dsimp [L₀] at hL; omega
    have hLs' : Ls ≤ L := by dsimp [L₀] at hL; omega
    obtain ⟨_, _, _, hdLam, hlam, hn, hrange, hrates, hdr₁, hdr₂, _, hinv⟩ :=
      hscale L hLs' T' hHist' hstop b hb hs ht'
    have hceil : ⌈c₁⁻¹ * (D₁ + 1)⌉₊ ≤ L := by dsimp [L₀] at hL; omega
    obtain ⟨hlam1, hn1⟩ := Auxiliary698.scales hL1 hD₁ hceil hHist hb hs ht' hlam hn hrange hinv
    obtain ⟨_, _, _, _, _, _, _, _, hu, hx, _, hloss, _, _, hInt, hforceEq, hΓ⟩ :=
      hforce L hLf' T' hStanding hstop hVar b hb hs ht'
    obtain ⟨_, _, _, _, hdTime, hTimePos, hdSigma, _, _, _, _, _, _, _, _, _, hlower⟩ :=
      hmass L hLj' T' hStanding hstop hVar b hb hs ht₁
    obtain ⟨hH, hH₃, _⟩ := hmassH L hLh' T' hStanding hstop hVar b hb hs ht'
    have hbpos := (Auxiliary269.lambda_le_of_stopped hL1 hHist hb hs ht').1
    have hb0 : 0 < (b : ℝ) := by linarith
    have hnear : Ici (0 : ℝ) ∈ 𝓝 (b : ℝ) := Ici_mem_nhds hb0
    obtain ⟨_, ⟨_, _, hdU, huEq⟩, _⟩ := h_scalar_evolution L hL1 b (NNReal.coe_pos.mp hb0) hb
    have htime (f : ℝ → ℝ) :
        deriv f b / deriv (flowTime L) b = timeDeriv L f b := by
      simp only [timeDeriv, derivWithin_of_mem_nhds hnear]
    have hdt : 0 < deriv (flowTime L) b := by
      rwa [derivWithin_of_mem_nhds hnear] at hTimePos
    have hquot := (hdU.differentiableAt hnear).hasDerivAt.div hdLam.hasDerivAt hlam.ne'
    have hwEq : deriv w b / deriv (flowTime L) b =
        timeDeriv L (uRate L) b / flowLambda L b -
          w b * (timeDeriv L (flowLambda L) b / flowLambda L b) := by
      change deriv (uRate L / flowLambda L) b / deriv (flowTime L) b = _
      rw [hquot.deriv, ← htime (uRate L), ← htime (flowLambda L)]
      dsimp [w]
      field_simp [hdt.ne', hlam.ne']
    have hgn : |gRate L b| ≤ A * flowLambda L b := by
      linarith only [hrates, abs_nonneg (vRate L b), abs_nonneg (uRate L b)]
    have hun : |uRate L b| ≤ A * flowLambda L b := by
      linarith only [hrates, abs_nonneg (gRate L b), abs_nonneg (vRate L b)]
    have hln : |timeDeriv L (flowLambda L) b| ≤ A * flowLambda L b ^ 2 := by
      have hneg : timeDeriv L (flowLambda L) b ≤ 0 :=
        neg_nonneg.mp ((mul_nonneg (by norm_num) (sq_nonneg _)).trans hdr₁)
      rw [abs_of_nonpos hneg]
      exact hdr₂
    have hΓpower : F * flowLambda L b ^ (1 + c) ≤ F * flowLambda L b :=
      mul_le_mul_of_nonneg_left (by
        conv_rhs => rw [← Real.rpow_one (flowLambda L b)]
        exact Real.rpow_le_rpow_of_exponent_ge hlam hlam1 (by linarith)) hF.le
    have hS0 : 0 ≤ clockSigma L b (0 : ℝ) := by
      rw [sigmaZero]
      exact div_nonneg (integral_nonneg fun p => sq_nonneg _) (mul_pos hu hx).le
    refine ⟨⟨hu, hx, hn1, hH, hH₃, hInt⟩, hdTime.differentiableAt hnear,
      hquot.differentiableAt, hdSigma.differentiableAt hnear, hdt,
      by simpa only [σ, Real.toNNReal_coe] using hS0, ?_, ?_, ?_⟩
    · change |uRate L b / flowLambda L b| ≤ A
      rwa [abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
    · rw [htime]
      exact hlower
    · rw [hwEq]
      have hLoss : 0 ≤ flowLambda L b * (lossPSpatial L b).toReal /
          (cycleUnitU L b 2 * xiSqReal L b) :=
        div_nonneg (mul_nonneg hlam.le hloss) (mul_pos hu hx).le
      refine normalizedForcing hlam hlam1 hA hun hgn hln
        ((le_abs_self _).trans (hΓ.trans hΓpower)) hLoss ?_
      simpa only [σ, Real.toNNReal_coe] using huEq.trans (by rw [hforceEq])
  obtain ⟨b, hab, hbc, htunit⟩ := futureTime hL1 hb
  have hσ := unitWindow (NNReal.coe_lt_coe.mpr hab) htunit hJ.le
    (t := flowTime L) (w := w) (σ := σ) (A := A) (B := B) (J := J) (fun x hx => by
      have hx0 := β.coe_nonneg.trans hx.1
      have hxc : ENNReal.ofReal x < criticalIntensity L :=
        (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using hbc)
      have hxs := hs.trans (Auxiliary774.flowTime_le_of_le hL1 β.coe_nonneg hx.1 hxc)
      simpa only [Real.coe_toNNReal _ hx0] using (hpoint x.toNNReal hxc
        (by simpa only [Real.coe_toNNReal _ hx0] using hxs)).2)
  obtain ⟨⟨hu, hx, hn, hH, hH₃, hInt⟩, _, _, _, _, hσ₀, _⟩ := hpoint β hb hs
  simp only [σ, Real.toNNReal_coe] at hσ
  have hnorm := mul_pos hu hx
  have hx₀ := (transforms hnorm hH hInt (z := (0 : ℝ))
    (testReal (zero_lt_one.trans_le hn) ⟨le_rfl, (zero_le_one.trans hn)⟩)).2.2.2
  refine ⟨hu, hx, hn, by simpa only [σ, Real.toNNReal_coe] using hσ₀, ?_, ?_, ?_, ?_⟩
  · dsimp [C]; linarith
  · rw [← Real.norm_eq_abs]
    exact hx₀.trans (by dsimp [C]; linarith)
  · intro z hz
    simpa only [distSq, RCLike.ofReal_real_eq_id, id, Real.norm_eq_abs] using
      transforms hnorm hH hInt (testReal (zero_lt_one.trans_le hn) hz)
  · intro z hz
    simpa only [distSq, RCLike.ofReal_eq_complex_ofReal] using
      transforms hnorm hH hInt (testComplex hn hz)

end Z6
