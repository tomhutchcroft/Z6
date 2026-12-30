module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.EntryStanding

/-! # Stopped spatial clock transport -/

public section

open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace

namespace Z6

set_option linter.unusedVariables false in
/-- Combine the mass bounds and the transport equations at the same stop bound. -/
theorem stopped_spatial_clock_transport_of_inputs
    (h_stopped_spatial_clock_masses_and_transform_bounds :
    ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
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
          ‖clockSigma L β z‖ ≤ sig₀ ∧ ‖clockX L β z‖ ≤ sig₀ + 2 * H₀))
    (h_stopped_spatial_clock_transport_equations :
    ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T - 1 →
        let sig (b : ℝ) (z : ℝ) := clockSigma L b.toNNReal z
        let H (b : ℝ) (z : ℝ) := clockHTransform L b.toNNReal z
        let X (b : ℝ) (z : ℝ) := clockX L b.toNNReal z
        let lam := flowLambda L β
        0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < cycleUnitU L β 2 ∧
        0 < xiSqReal L β ∧ 0 < lam ∧ 1 ≤ clockScale L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        ∀ z ∈ Set.Ioc (0 : ℝ) (1 / 2),
          let ez := clockTest (clockScale L β) z
          let ezC := clockTest (clockScale L β) (z : ℂ)
          let spatial := (clockSpatialSource L β ezC).re
          let scalar := clockCycleSource L β ez
          let transport (F : ℝ → ℝ → ℝ) :=
            timeDeriv L (fun b => F b z) β + (1 + z) * deriv (F β) z
          (∀ w ∈ ({0, z} : Set ℝ),
            Integrable (clockTest (clockScale L β) w) (clockH L β) ∧
            Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
              ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2 * clockTest (clockScale L β) w p.2.1)
              (clockLabelledMeasure L β)) ∧
          Integrable (fun p : ℕ × ℕ × Site =>
            (1 + ‖latticeEuclid p.2.2‖ ^ 2) * ez p.1) (F18.sourceLaw L β) ∧
          ContDiffAt ℝ 2 (clockPhasedSource L β ezC) 0 ∧
          (∀ F ∈ ([sig, H, X] : List (ℝ → ℝ → ℝ)),
            DifferentiableWithinAt ℝ (fun b => F b z) (Set.Ici 0) β ∧
            DifferentiableAt ℝ (F β) z) ∧
          let ρ₁ := transport H + H β z - 2 * (H β 0 - H β z) / z - scalar
          ∃ ρ₃ : ℝ, |ρ₃| ≤ C * lam ^ (c / 2) ∧
            transport sig + 2 * sig β z = 2 * (sig β 0 - sig β z) / z + 2 * H β z + spatial + ρ₃ ∧
            transport X + 2 * X β z = 2 * (X β 0 - X β z) / z + spatial - 2 * scalar + ρ₃ - 2 * ρ₁)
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
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T - 1 →
        let sig (b : ℝ) (z : ℝ) := clockSigma L b.toNNReal z
        let H (b : ℝ) (z : ℝ) := clockHTransform L b.toNNReal z
        let X (b : ℝ) (z : ℝ) := clockX L b.toNNReal z
        let lam := flowLambda L β
        0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < cycleUnitU L β 2 ∧
        0 < xiSqReal L β ∧ 0 < lam ∧ 1 ≤ clockScale L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        sig β 0 ≤ C ∧ |X β 0| ≤ C ∧
        ∀ z ∈ Set.Ioc (0 : ℝ) (1 / 2),
          let ez := clockTest (clockScale L β) z
          let ezC := clockTest (clockScale L β) (z : ℂ)
          let spatial := (clockSpatialSource L β ezC).re
          let scalar := clockCycleSource L β ez
          let transport (F : ℝ → ℝ → ℝ) :=
            timeDeriv L (fun b => F b z) β + (1 + z) * deriv (F β) z
          (∀ w ∈ ({0, z} : Set ℝ),
            Integrable (clockTest (clockScale L β) w) (clockH L β) ∧
            Integrable (fun p : (Finset Site × Finset Bond) × ℕ × Site × Site =>
              ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2 * clockTest (clockScale L β) w p.2.1)
              (clockLabelledMeasure L β)) ∧
          Integrable (fun p : ℕ × ℕ × Site =>
            (1 + ‖latticeEuclid p.2.2‖ ^ 2) * ez p.1) (F18.sourceLaw L β) ∧
          ContDiffAt ℝ 2 (clockPhasedSource L β ezC) 0 ∧
          (∀ F ∈ ([sig, H, X] : List (ℝ → ℝ → ℝ)),
            DifferentiableWithinAt ℝ (fun b => F b z) (Set.Ici 0) β ∧
            DifferentiableAt ℝ (F β) z) ∧
          let ρ₁ := transport H + H β z - 2 * (H β 0 - H β z) / z - scalar
          ∃ ρ₃ : ℝ, |ρ₃| ≤ C * lam ^ (c / 2) ∧
            transport sig + 2 * sig β z = 2 * (sig β 0 - sig β z) / z + 2 * H β z + spatial + ρ₃ ∧
            transport X + 2 * X β z = 2 * (X β 0 - X β z) / z + spatial - 2 * scalar + ρ₃ - 2 * ρ₁ := by
  intro M_B
  obtain ⟨c, hc, τEq, hτEq, heq⟩ :=
    h_stopped_spatial_clock_transport_equations Cb CopAbs δ c₀ Ce K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨τMass, hτMass, hmass⟩ :=
    h_stopped_spatial_clock_masses_and_transform_bounds Cb CopAbs δ c₀ Ce K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth M_B
  refine ⟨c, hc, min τMass τEq, lt_min hτMass hτEq, ?_⟩
  intro τe hτe hτeLe Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cmass, hCmass, Lmass, hLmass, hMass⟩ :=
    hmass τe hτe (hτeLe.trans (min_le_left _ _)) Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
      Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
  obtain ⟨Ceq, _, Leq, _, hEq⟩ :=
    heq τe hτe (hτeLe.trans (min_le_right _ _)) Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
      Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
  refine ⟨max Cmass Ceq, hCmass.trans_le (le_max_left _ _),
    max Lmass Leq, hLmass.trans (le_max_left _ _), ?_⟩
  intro L hL T history stopped variance losses β hβ hstart hstop
  obtain ⟨hLm, hLe⟩ := max_le_iff.mp hL
  obtain ⟨_, _, _, _, hsigma, hX, _, _⟩ :=
    hMass L hLm T history stopped variance losses β hβ hstart hstop
  obtain ⟨hG, hchi, hU, hxi, hlam, hscale, hdiff, htime, htransport⟩ :=
    hEq L hLe T history stopped variance losses β hβ hstart hstop
  simp only [Real.toNNReal_coe] at htransport ⊢
  refine ⟨hG, hchi, hU, hxi, hlam, hscale, hdiff, htime,
    hsigma.trans (le_max_left _ _), hX.trans (le_max_left _ _), ?_⟩
  intro z hz
  obtain ⟨hint, hsource, hsmooth, hderiv, ρ₃, hρ₃, hsig, hXeq⟩ := htransport z hz
  refine ⟨hint, hsource, hsmooth, hderiv, ρ₃, hρ₃.trans ?_, hsig, hXeq⟩
  exact mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlam.le _)

end Z6
