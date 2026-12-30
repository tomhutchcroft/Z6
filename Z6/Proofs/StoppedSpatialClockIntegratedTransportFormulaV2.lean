module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.ClockNormalizedHomogeneousBoundaryKernels
import Z6.Proofs.StoppedSpatialClockIntegratedTransportFormulaPartAAux
import Z6.Proofs.StoppedSpatialClockIntegratedTransportFormulaPartBAux

/-!
# Integrated spatial clock transport on the stopped interval

Both estimates use the same spatial transport constant and the same stopped window.
-/

public section

open Filter MeasureTheory UnitAddTorus Classical Set
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped Pointwise ComplexConjugate BigOperators

namespace Z6

set_option linter.unusedVariables false in
theorem stopped_spatial_clock_integrated_transport_formula_of_inputs_v2
    (h_stopped_spatial_clock_transport :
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
            transport X + 2 * X β z = 2 * (X β 0 - X β z) / z + spatial - 2 * scalar + ρ₃ - 2 * ρ₁)
    (h_stopped_spatial_clock_stationary_profile_and_source :
      ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      let profile (z : ℝ) :=
        (∫ r in (0 : ℝ)..1, 3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) * clockRadialKernel z r) / 3
      let diff (z : ℝ) (f : ℝ → ℝ) :=
        if z = 0 then -deriv f 0 else (f 0 - f z) / z
      let source (z r : ℝ) := r ^ 3 * clockRadialKernel z r
      profile 0 = 3 / 20 ∧
      (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ hz : F22.IsRadialClockParameter z,
        profile z = stationarySpatialClockProfile z hz) ∧
      (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
        DifferentiableAt ℝ profile z ∧ Integrable (source z) clockRadialMeasure ∧
        IntervalIntegrable (fun r =>
          3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) * clockRadialKernel z r) volume 0 1 ∧
        (1 + z) * deriv profile z + 2 * profile z =
          2 * diff z profile + (2 * ∫ r, source z r ∂clockRadialMeasure)) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T - 1 →
        let X (b : ℝ) (z : ℝ) := clockX L b.toNNReal z
        0 < flowLambda L β ∧ DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          DifferentiableWithinAt ℝ (fun b => X b z) (Set.Ici 0) β ∧
          DifferentiableAt ℝ (X β) z ∧
          |timeDeriv L (fun b => X b z) β + (1 + z) * deriv (X β) z +
            2 * X β z - 2 * diff z (X β) - (2 * ∫ r, source z r ∂clockRadialMeasure)| ≤
              C * flowLambda L β ^ c)
    (h_clock_integrated_scalar_transport :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let h (z : ℝ) (b : ℝ≥0) := clockHTransform L b z - clockHProfile z
        let m (z : ℝ) (b : ℝ≥0) := clockMCirc L b z - clockMCircProfile z
        let JH (z : ℝ) := F18.weightedTimeIntegral L s t (h z)
        let JM (z : ℝ) := F18.weightedTimeIntegral L s t (m z)
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
        let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          IntervalIntegrable (fun b => weight b * h z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (fun b => weight b * m z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          DifferentiableAt ℝ JH z ∧ DifferentiableAt ℝ K₁ z ∧
          |JH z - K₁ z * JH 0| ≤ C * z * flowLambda L βs ^ c ∧
          |JM z - K₂ z * JM 0| ≤ C * z * flowLambda L βs ^ c ∧
          |deriv JH z - deriv K₁ z * JH 0| ≤ C * flowLambda L βs ^ c)
    (h_clock_stopped_coupling_power_integral :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ (ε : ℝ), 0 < ε → ∀ βs βt : ℝ≥0, βs ≤ βt →
        (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        let f : ℝ → ℝ := fun b => flowLambda L b ^ (1 + ε) * (flowG L b * chiReal L b)
        IntervalIntegrable f volume (βs : ℝ) (βt : ℝ) ∧
        F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt)
          (fun b => flowLambda L b ^ ε) ≤ flowLambda L βs ^ ε / (10 * ε))
    (h_clock_stopped_scale_consequences :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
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
    (h_continuation_supplies_spatial_transport_windows :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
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
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (ℓ₀ : ℝ) (hℓ₀ : 0 < ℓ₀)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
        let s := flowTime L βs
        let t := flowTime L βt
        let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
        let hzero : F22.IsRadialClockParameter (0 : ℝ) := fun _ _ => by simp
        let Xdiff (z : ℝ) (hz : F22.IsRadialClockParameter z) (b : ℝ≥0) :=
          clockX L b z - stationarySpatialClockProfile z hz
        let J (z : ℝ) (hz : F22.IsRadialClockParameter z) :=
          F18.weightedTimeIntegral L s t (Xdiff z hz)
        let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
        (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), ∃ hz : F22.IsRadialClockParameter z,
          IntervalIntegrable (fun r => r * clockRadialKernel z r) volume 0 1 ∧
          IntervalIntegrable (fun r =>
            3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) * clockRadialKernel z r) volume 0 1 ∧
          IntervalIntegrable (fun b => weight b * Xdiff z hz b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
          |J z hz - K₂ z * J 0 hzero| ≤ C * z * flowLambda L βs ^ c) ∧
        IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
        IntervalIntegrable (fun b => weight b * spatialClockDiscrepancy L b.toNNReal)
          volume (βs : ℝ) (βt : ℝ) ∧
        J 0 hzero = F18.weightedTimeIntegral L s t (spatialClockDiscrepancy L) ∧
        (F18.weightedTimeIntegral L s t (fun _ => 1) ≤ ℓ₀ →
          let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
          let profileC (z : ℂ) :=
            (∫ r in (0 : ℝ)..1,
              ((3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) : ℝ) : ℂ) * clockRadialKernel z r) / 3
          let XdiffC (z : ℂ) (b : ℝ≥0) := clockX L b z - profileC z
          let Jc (z : ℂ) := Complex.mk
            (F18.weightedTimeIntegral L s t (fun b => (XdiffC z b).re))
            (F18.weightedTimeIntegral L s t (fun b => (XdiffC z b).im))
          let K₂c (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (r : ℂ) * clockRadialKernel z r
          let E (z : ℂ) := Jc z - K₂c z * Jc 0
          (∀ z ∈ insert 0 D, ∃ hz : F22.IsRadialClockParameter z,
            profileC z = stationarySpatialClockProfile z hz ∧
            IntervalIntegrable (fun b => (weight b : ℂ) * XdiffC z b.toNNReal)
              volume (βs : ℝ) (βt : ℝ) ∧
            IntervalIntegrable (fun r => (r : ℂ) * clockRadialKernel z r) volume 0 1 ∧
            IntervalIntegrable (fun r =>
              ((3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) : ℝ) : ℂ) * clockRadialKernel z r) volume 0 1) ∧
          Jc 0 = (J 0 hzero : ℂ) ∧
          (∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), ∀ hz : F22.IsRadialClockParameter z,
            E (z : ℂ) = ((J z hz - K₂ z * J 0 hzero : ℝ) : ℂ)) ∧
          AnalyticOnNhd ℂ E D ∧ (∀ z ∈ D, ‖E z‖ ≤ C * ℓ₀)) := by
  intro M_B
  obtain ⟨_, _, hTrans⟩ := h_stopped_spatial_clock_transport Cb CopAbs δ c₀ Ce K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨τT, hτT, hTrans⟩ := hTrans
  obtain ⟨τP, hτP, hProf⟩ := h_stopped_spatial_clock_stationary_profile_and_source
    Cb CopAbs δ c₀ Ce K K' hδ hc₀ hc₀₁ Cboundary q hq rowLoss rowDecay rowWindow rowPower rowWidth M_B
  refine ⟨min τT τP, lt_min hτT hτP, ?_⟩
  intro τe hτe hτ earlyCut earlyErr Cfixed
  obtain ⟨ht, hp⟩ := le_min_iff.mp hτ
  obtain ⟨e, he, hProf⟩ := hProf τe hτe hp earlyCut earlyErr Cfixed
  let c := min 1 e
  have hc : 0 < c := lt_min zero_lt_one he
  refine ⟨c, hc, ?_⟩
  intro Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI
    Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder horder
  obtain ⟨M, hM, LT, -, hTrans⟩ := hTrans τe hτe ht Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak
    Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨E, hE, LP, -, hProf⟩ := hProf Klook rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder horder
  obtain ⟨A, _, hA, _, hScale⟩ := h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨_, _, LS, hScale⟩ := hScale 1
  obtain ⟨LI, hPow⟩ := h_clock_stopped_coupling_power_integral δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨LJ, hSmall⟩ := Auxiliary269.exists_entryJ_small hc₀ zero_lt_one
  let P (z : ℝ) :=
    (∫ r in (0 : ℝ)..1, 3 * (1 - r) ^ 2 * (r * (1 + 2 * r)) * clockRadialKernel z r) / 3
  obtain ⟨B, hB, hPB⟩ := Auxiliary2968.profile_bound P
  let CReal := 2 * (3 * M + B) + ((3 * M + B) * A + E) / (10 * c)
  let CDisk := 3 * (3 * M + 3)
  refine ⟨max CReal CDisk, lt_of_lt_of_le (by unfold CDisk; positivity) (le_max_right _ _),
    max 1 (max LT (max LP (max LS (max LI LJ)))), le_max_left _ _, ?_⟩
  intro L hL T hstand hstop hvar hloss hrank βs βt hst hcrit hstart hend s t weight hzero Xdiff J K₂
  obtain ⟨hL₁, hLT, hLP, hLS, hLI, hLJ⟩ :
      1 ≤ L ∧ LT ≤ L ∧ LP ≤ L ∧ LS ≤ L ∧ LI ≤ L ∧ LJ ≤ L := by
    simpa only [max_le_iff] using hL
  specialize hTrans L hLT T hstand hstop hvar hloss
  obtain ⟨hP0, hPeq, hP, hF⟩ := hProf L hLP T hstand hstop hvar hloss hrank
  have hPd (z) (hz : z ∈ Icc (0 : ℝ) (1 / 2)) : DifferentiableAt ℝ P z := (hP z hz).1
  have hend' := hend.trans (show T - 1 ≤ T by linarith)
  obtain ⟨hPi, hPb⟩ := hPow L hLI T hstand.1 hstop c hc βs βt hst hcrit hstart hend'
  have hab := NNReal.coe_le_coe.mpr hst
  have htc : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by simpa using hcrit
  have hco (x) (hx : x ∈ Icc (βs : ℝ) βt) : (x.toNNReal : ℝ) = x :=
    Real.coe_toNNReal _ (βs.coe_nonneg.trans hx.1)
  have hwin (x) (hx : x ∈ Icc (βs : ℝ) βt) :
      (x.toNNReal : ℝ≥0∞) < criticalIntensity L ∧
      entryS0 L ≤ flowTime L x.toNNReal ∧ flowTime L x.toNNReal ≤ T - 1 := by
    have hx' := (ENNReal.ofReal_le_ofReal hx.2).trans_lt htc
    rw [hco x hx]
    exact ⟨hx', hstart.trans (Auxiliary774.flowTime_le_of_le hL₁ βs.coe_nonneg hx.1 hx'),
      (Auxiliary774.flowTime_le_of_le hL₁ (βs.coe_nonneg.trans hx.1) hx.2 htc).trans hend⟩
  have hhalf := (Auxiliary269.lambda_le_of_stopped hL₁ hstand.1
    ((show (βs : ℝ≥0∞) ≤ βt by exact_mod_cast hst).trans_lt hcrit)
    hstart ((Auxiliary774.flowTime_le_of_le hL₁ βs.coe_nonneg hab htc).trans hend')).1
  have hs : 0 < βs := NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num) hhalf)
  obtain ⟨-, hK, hKi, -⟩ := clock_normalized_homogeneous_boundary_kernels
  let Q (z : ℝ) := 2 * ∫ r, r ^ 3 * clockRadialKernel z r ∂clockRadialMeasure
  have hQ (z) (hz : z ∈ Ioo (0 : ℝ) (1 / 2)) :
      (1 + z) * deriv P z + 2 * P z = 2 * ((P 0 - P z) / z) + Q z := by
    simpa only [hz.1.ne', ite_false] using (hP z (Ioo_subset_Icc_self hz)).2.2.2
  obtain ⟨hw, hdisc, hJ0, hJ⟩ := Auxiliary2968.window hL₁ hs hst hcrit
    (c := c) (min_le_left _ _) (min_le_right _ _) hB.le hA.le hE.le hM.le
    (K := K₂) hK hP0 hPd (hPB hPd) hQ
    (by
      intro x hx
      obtain ⟨hxc, ha, hb⟩ := hwin x hx
      obtain ⟨-, -, hu, hxi, -, hn, -, -, hsig, hX, hreg⟩ := hTrans x.toNNReal hxc ha hb
      simp only [Real.toNNReal_coe] at hsig hX
      refine Auxiliary2968.spatial_bounds hL₁ hxc hu hxi hn hsig hX ?_ ?_
      · intro z hz
        rcases hz.1.eq_or_lt with h | h
        · subst z
          exact (hreg (1 / 2) ⟨by norm_num, le_rfl⟩).1 0 (by simp)
        · exact (hreg z ⟨h, hz.2⟩).1 z (by simp)
      · intro z hz
        have h := (hreg z ⟨hz.1, hz.2.le⟩).2.2.2.1
        have h₁ := (h _ (List.mem_cons_self ..)).2
        have h₂ := (h _ (List.mem_cons_of_mem _ (List.mem_cons_self ..))).2
        simp only [Real.toNNReal_coe] at h₁ h₂
        exact ⟨h₁, h₂⟩)
    (by
      intro x hx z hz
      obtain ⟨hxc, ha, hb⟩ := hwin x hx
      have h := (hF x.toNNReal hxc ha hb).2.2.2 z hz
      rw [hco x hx] at h
      exact h)
    (by
      intro x hx
      obtain ⟨hxc, ha, hb⟩ := hwin x hx
      have hb' := hb.trans (show T - 1 ≤ T by linarith)
      have hl := (Auxiliary269.lambda_le_of_stopped hL₁ hstand.1 hxc ha hb').2.trans (hSmall L hLJ hL₁)
      have h := hScale L hLS T hstand.1 hstop x.toNNReal hxc ha hb'
      dsimp only at h
      rw [hco x hx] at h hl
      obtain ⟨-, -, -, hd, hpos, -, -, -, hlo, hup, -⟩ := h
      exact ⟨hd, hpos, hl, hlo, hup⟩)
    hPi hPb
  have he0 := hPeq 0 (by simp) hzero
  refine ⟨?_, hw, hdisc, ?_, ?_⟩
  · intro z hz
    have hr : F22.IsRadialClockParameter z := F22.isRadialClockParameter_of_re_nonneg hz.1
    refine ⟨hr, (hKi z hz.1).2, (hP z hz).2.2.1, ?_⟩
    dsimp only [J, Xdiff]
    rw [← hPeq z hz hr, ← he0]
    have hlamStart : 0 < flowLambda L βs :=
      (hF βs ((ENNReal.coe_le_coe.mpr hst).trans_lt hcrit) hstart
        ((Auxiliary269.time_mono hst (susceptibility_lt_top hcrit).ne).trans hend)).1
    exact ⟨(hJ z hz).1, (hJ z hz).2.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_max_left CReal CDisk) hz.1) (Real.rpow_nonneg hlamStart.le _))⟩
  · dsimp only [J, Xdiff]
    rw [← he0]
    exact hJ0
  · intro hMass
    have hDisk := Auxiliary2969.block_of_mass hL₁ hst hcrit hstart hM (ℓ₀ := ℓ₀) (by
      intro β hβ
      have hβcrit := (ENNReal.coe_le_coe.mpr hβ.2).trans_lt hcrit
      have hl := hstart.trans (Auxiliary269.time_mono hβ.1 (susceptibility_lt_top hβcrit).ne)
      have hr := (Auxiliary269.time_mono hβ.2 (susceptibility_lt_top hcrit).ne).trans hend
      obtain ⟨hG, hχ, hunit, hξ, hlambda, hn, _, _, hsigma, hX, hrest⟩ :=
        hTrans β hβcrit hl hr
      obtain ⟨hHint, hSint⟩ := (hrest (1 / 2) (by norm_num)).1 0 (by simp)
      have htest : clockTest (clockScale L β) (0 : ℝ) = fun _ => (1 : ℝ) :=
        funext fun _ => by simp [clockTest]
      change Integrable (clockTest (clockScale L β) (0 : ℝ)) (clockH L β) at hHint
      rw [htest] at hHint
      refine ⟨mul_nonneg hlambda.le (mul_nonneg hG.le hχ.le), hn, mul_pos hunit hξ,
        by simpa using hsigma, by simpa using hX, hHint, ?_⟩
      simpa [clockTest] using hSint) hMass
    obtain ⟨hInt, hAtZero, hAgreement, hAnalytic, hBound⟩ := hDisk
    refine ⟨hInt, hAtZero, hAgreement, hAnalytic, ?_⟩
    intro z hz
    exact (hBound z hz).trans (mul_le_mul_of_nonneg_right (le_max_right CReal CDisk) hℓ₀.le)

end Z6
