module

public import Mathlib
public import Z6.Assembly.CycleRayleighRateCurvature
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.TreeWitnesses
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.SpatialCycleNormalizedCurvatureEquation

open Classical
open Classical MeasureTheory UnitAddTorus
open Filter MeasureTheory Set UnitAddTorus
open MeasureTheory UnitAddTorus Classical
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Classical
open MeasureTheory UnitAddTorus Filter Set Classical
open UnitAddTorus Filter
open Z6.TreeWitnesses (Site)
open scoped ENNReal NNReal Topology
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate

public section

namespace Z6

set_option linter.unusedVariables false in

theorem spatial_cycle_normalized_curvature_equation_of_inputs
    (h_phased_cycle_merger_equation_and_error :
    ∀ (R : ℕ),
    ∃ c > (0 : ℝ), c ≤ ((1 / 250 : ℝ) / 8) / 16 ∧
    ∀ (δ c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      let Site := Fin 6 → ℤ
      let Space := EuclideanSpace ℝ (Fin 6)
      let μ := percolationMeasure L β
      let lam := flowLambda L β
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let θ (w : Space) : UnitAddTorus (Fin 6) :=
        fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle)
      let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) (w : Space) =>
        phasedCycleSum L b.toNNReal r i w
      let rs := fun (w : Space) => markRayleigh L β (θ w)
      let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
        (2 * G * χ : ℝ) * rs w * phase β r i w +
          ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
          ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
      let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
        derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
      (∀ w : Space, ‖w‖ * ξ ≤ 1 →
        0 < phi L β (θ w) ∧
        ∀ v : Space, (v = w ∨ v = -w) →
        ∀ A S : Finset Site, Disjoint A S → A.Nonempty →
          let unit := G * χ * A.card
          let delTerm := fun x : Site =>
            (attachWeight L A x : ℂ) * phasedDeletionIncrement L β A S x v
          let loss := (∑' x, delTerm x) / (unit : ℂ)
          let terms (ω : Bond → Bool) := fun H : clustersOff (S ∪ A) ω =>
            ((mergeRate L A H).toReal : ℂ) * finLift (fourierVolume v) H
          0 < unit ∧ Summable delTerm ∧ ‖loss‖ ≤ contactLoss L β 1 A S ∧
          (∀ᵐ ω ∂μ, Summable (terms ω)) ∧ Integrable (fun ω => ∑' H, terms ω H) μ ∧
          (∫ ω, ∑' H, terms ω H ∂μ) =
            (G * χ : ℝ) * (rs w * fourierVolume v A +
              (A.card : ℂ) * (markResidual L β (θ v) A - loss))) ∧
      ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        cycleSum L β r (markVector [0, i]) < ⊤ ∧
        cycleSum L β (r + 1) (markVector [0, i.succ]) < ⊤ ∧
        cycleSum L β (r + 1) (markVector [0, i.castSucc]) < ⊤ ∧
        ∀ w : Space, ‖w‖ * ξ ≤ 1 →
          HasDerivWithinAt (fun b : ℝ => phase b r i w)
            (main r i w + err r i w) (Ici 0) (β : ℝ) ∧
          ‖err r i w‖ ≤ C * G * χ * cycleUnitU L β r * lam ^ (2 * c))
    (h_phased_cycle_high_derivative_moment_bounds :
    ∀ (R j : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ Cj > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r)
            (w : EuclideanSpace ℝ (Fin 6)) => phasedCycleSum L b.toNNReal r i w
        let rs := fun (w : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          (2 * G * χ : ℝ) * rs w * phase β r i w +
            ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
            ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
        let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
        let derivative := fun (g : EuclideanSpace ℝ (Fin 6) → ℂ)
            (e : Fin 6) (w : EuclideanSpace ℝ (Fin 6)) =>
          iteratedDeriv (2 * j) (fun u : ℝ => g (w + u • EuclideanSpace.single e (1 : ℝ))) 0
        ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ * ξ ≤ 1 →
          DifferentiableWithinAt ℝ (fun b => phase b r i w) (Ici 0) (β : ℝ) ∧
          ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (err r i) w ∧
          ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (phase β r i) w ∧
          ∀ e : Fin 6,
            ‖derivative (err r i) e w‖ / (G * χ) + ‖derivative (phase β r i) e w‖ ≤
              Cj * ξ ^ (2 * j) * cycleUnitU L β r * lam ^ (-2 : ℝ))
    (h_phased_cycle_laplacian_beta :
    ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hpos : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (r : ℕ) (inst : NeZero r) (hr : 2 ≤ r)
    (i : Fin r) (hi : i ≠ 0),
    let phase := fun (b : ℝ) => phasedCycleSum L b.toNNReal r i
    let dphase := fun w => derivWithin (fun b => phase b w) (Ici 0) (β : ℝ)
    ContDiffAt ℝ 2 dphase 0 ∧
    HasDerivAt (fun b => Laplacian.laplacian (phase b) 0)
      (Laplacian.laplacian dphase 0) (β : ℝ) ∧
    DifferentiableAt ℝ (fun b : ℝ => cycleUnitU L b.toNNReal r) (β : ℝ) ∧
    DifferentiableAt ℝ (fun b : ℝ => xiSqReal L (b.toNNReal : ℝ)) (β : ℝ))
    (R : ℕ) :
    ∃ c > (0 : ℝ), ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ),
    0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ j : ℕ, 1 ≤ j →
    2 * c * (1 - 1 / (j : ℝ)) - 2 / (j : ℝ) ≥ c →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let θ := fun r : ℕ =>
          (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let s₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          spatialCycleCoeff L b.toNNReal r i
        let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r)
            (w : EuclideanSpace ℝ (Fin 6)) => phasedCycleSum L b.toNNReal r i w
        let rs := fun (w : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          (2 * G * χ : ℝ) * rs w * phase β r i w +
            ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
            ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
        let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
        let spatialErr := fun (r : ℕ) [NeZero r] (i : Fin r) =>
          timeDeriv L (fun b => s₂ b r i) β + ((r : ℝ) + θ r + uRate L β) * s₂ β r i -
            (((i.val : ℝ) + 1) * s₂ β (r + 1) i.succ +
              ((r : ℝ) - i.val + 1) * s₂ β (r + 1) i.castSucc +
              2 * (1 + uRate L β) * c₂ β r i)
        ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        (∀ e : Fin 6,
          ‖iteratedDeriv 2 (fun u : ℝ =>
            err r i ((u / ξ) • EuclideanSpace.single e (1 : ℝ)) /
              ((G * χ * cycleUnitU L β r : ℝ) : ℂ)) 0‖ ≤ C * lam ^ c) ∧
        DifferentiableAt ℝ (fun b => s₂ b r i) (β : ℝ) ∧
        |spatialErr r i| ≤ C * lam ^ c := by
  exact Z6.spatial_cycle_normalized_curvature_equation_alt_of_inputs h_phased_cycle_merger_equation_and_error h_phased_cycle_high_derivative_moment_bounds Z6.cycle_rayleigh_rate_curvature h_phased_cycle_laplacian_beta R

end Z6
