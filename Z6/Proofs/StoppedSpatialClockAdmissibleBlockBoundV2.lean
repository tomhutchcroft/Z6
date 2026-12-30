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
import Z6.Proofs.StoppedSpatialClockAdmissibleBlockBoundPartBAux
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Proofs.ClockFilteredIntegratedTransportIdentityAux
import Z6.Proofs.ClockCoupledIntegratedDiscrepancyBoundAux
import Z6.Proofs.ClockExteriorDisplacementCapAndTail

/-! # The stopped spatial clock block bound -/

public section

open Filter MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped BigOperators Pointwise ComplexConjugate

namespace Z6
open Auxiliary2970

set_option linter.unusedVariables false in
theorem stopped_spatial_clock_admissible_block_bound_of_inputs_v2
    (h_stopped_spatial_clock_integrated_transport_formula :
    ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (ℓ₀ : ℝ) (hℓ₀ : 0 < ℓ₀)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
          AnalyticOnNhd ℂ E D ∧ (∀ z ∈ D, ‖E z‖ ≤ C * ℓ₀)))
    (h_clock_filtered_scalar_mass_and_volume_clock_variance :
    ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ m ≥ 3 * q + 10,
          let lam := flowLambda L β
          let n := clockScale L β
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
          let H := ∫ N, W N ∂clockH L β
          let V (Z : ℝ) (N : ℕ) := (Z - scaledClock n N) ^ 2 * W N
          Integrable W (clockH L β) ∧
          Integrable (fun p : Finset Site × ℕ =>
            V (normalizedVolume L β p.1) p.2) (clockClosureMeasure L β) ∧
          H ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3 + clockAdmissibleError E m lam ∧
          clockClosure L β V ≤
            C * clockFilterKernel m 1 / (m : ℝ) ^ 2 + clockAdmissibleError E m lam)
    (h_clock_filtered_exterior_volume_and_displacement :
    ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ m ≥ 3 * q + 10,
          let lam := flowLambda L β
          let n := clockScale L β
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
          let Y (p : (Finset Site × Finset Bond) × ℕ × Site × Site) :=
            ‖clockDisplacement L β p.2.2.1 p.2.2.2‖ ^ 2 * W p.2.1
          Integrable W (clockK L β) ∧ Integrable Y (clockLabelledMeasure L β) ∧
          (∫ N, W N ∂clockK L β) +
              (∫ p, Y p ∂clockLabelledMeasure L β) / cycleUnitU L β 2 ≤
            C * clockFilterKernel m 1 / (m : ℝ) ^ 3 + clockAdmissibleError E m lam)
    (h_clock_filtered_radial_inverse_power_bound :
    ∀ (j : ℕ),
    ∃ C > (0 : ℝ), ∀ m ≥ 2 * j + 2,
      let f (r : ℝ) := (r ^ j)⁻¹ * clockFilterKernel m r
      Integrable f clockRadialMeasure ∧
      (∫ r, f r ∂clockRadialMeasure) ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3)
    (h_clock_filtered_kernels_and_localization :
    (∀ (m : ℕ), 1 ≤ m →
      (∀ r ∈ Set.Icc (0 : ℝ) 1,
        ContDiffAt ℝ (m : ℕ) (fun z : ℝ => clockRadialKernel z r) (1 / 4) ∧
        clockFilter m (fun z : ℝ => clockRadialKernel z r) = clockFilterKernel m r) ∧
      clockFilterKernel m 1 = 4 / 5 * (1 / 5) ^ m ∧
      (∀ j ≤ m, ∀ (k : ℕ), 1 ≤ k → ∀ r ∈ Set.Ioc (0 : ℝ) 1,
      let f (z : ℝ) := (-z) ^ j * clockRadialKernel z r
      let g (z : ℝ) := clockRadialKernel z r ^ k
      ContDiffAt ℝ (m : ℕ) f (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) g (1 / 4) ∧
      clockFilter m f = (r ^ j)⁻¹ * clockFilterKernel m r ∧
      clockFilter m g =
        ((m + k - 1).choose (k - 1) : ℝ) * clockFilterKernel m r *
          ((1 + r / 4) ^ (k - 1))⁻¹) ∧
      (let K₁ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, (1 - r) * clockRadialKernel z r
    let K₂ (z : ℝ) := 2 * ∫ r in (0 : ℝ)..1, r * clockRadialKernel z r
    let F := clockFilterKernel m 1
    let α := clockFilterAlpha m
    let κ := clockFilterKappa m
    ContDiffAt ℝ (m : ℕ) K₁ (1 / 4) ∧ ContDiffAt ℝ (m : ℕ) K₂ (1 / 4) ∧
    α = clockFilter m K₁ ∧ κ = clockFilter m K₂ ∧
    2 * F / (((m : ℝ) + 1) * ((m : ℝ) + 2)) ≤ α ∧
    α ≤ 25 * F / (8 * ((m : ℝ) + 1) * ((m : ℝ) + 2)) ∧
    8 * F / (5 * ((m : ℝ) + 2)) ≤ κ ∧
    κ ≤ 5 * F / (2 * ((m : ℝ) + 2)) ∧ α / κ ≤ 2 / ((m : ℝ) + 1))) ∧
    (∀ j : ℕ, ∃ C > (0 : ℝ), ∀ m ≥ 2 * j + 2,
      let f (r : ℝ) := (r ^ j)⁻¹ * clockFilterKernel m r
      Integrable f clockRadialMeasure ∧
      (∫ r, f r ∂clockRadialMeasure) ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3))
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
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
    ∃ terms : List ClockErrorTerm, terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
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
        let ell := F18.weightedTimeIntegral L s t (fun _ => 1)
        ell ≤ ℓ₀ →
        IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
        IntervalIntegrable (fun b => weight b * spatialClockDiscrepancy L b.toNNReal)
          volume (βs : ℝ) (βt : ℝ) ∧
        ∀ m ≥ 3 * q + 10,
          |F18.weightedTimeIntegral L s t (spatialClockDiscrepancy L)| ≤
            C * ell * (m : ℝ) ^ (-(2 : ℤ)) + clockAdmissibleError terms m (flowLambda L βs) := by
  intro M_B
  obtain ⟨τJ,hτJ,hJ⟩ := h_stopped_spatial_clock_integrated_transport_formula
    Cb CopAbs δ c₀ Ce K K' hδ hc₀ hc₀₁ Cboundary q hq ℓ₀ hℓ₀
    rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨_, _, pH, τH, hτH, hH⟩ := h_clock_filtered_scalar_mass_and_volume_clock_variance
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨_, _, pY, τY, hτY, hY⟩ := h_clock_filtered_exterior_volume_and_displacement
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τJ (min τH τY), lt_min hτJ (lt_min hτH hτY), ?_⟩
  intro τ hτ hle cut err fixC
  obtain ⟨leJ,leH,leY⟩ := (show τ ≤ τJ ∧ τ ≤ τH ∧ τ ≤ τY by simpa using hle)
  obtain ⟨c,hc,hJ⟩ := hJ τ hτ leJ cut err fixC
  -- The analytic transfer halves c. The two H copies account for X = Sigma - 2 H.
  let p := liftShape (0, ⟨8, by norm_num⟩, ⟨c/2, half_pos hc⟩)
  refine ⟨p :: (pY ++ pH ++ pH).map liftShape, ?_⟩
  intro look i j k radius a r t u ci cw op prof mark form c1 c2 c3 c4 c5 c6 c7 c8 order horder
  obtain ⟨CJ,hCJ,LJ,-,hJ⟩ := hJ look i j k radius a r t u ci cw op prof mark form
    c1 c2 c3 c4 c5 c6 c7 c8 order horder
  obtain ⟨CH,hCH,H,hpH,hH0,-,LH,hH⟩ := hH τ hτ leH look i j k radius a r t u ci cw op
    prof mark form c1 c2 c3 c4 c5 c6 c7 c8 order horder
  obtain ⟨CY,hCY,Y,hpY,hY0,-,LY,hY⟩ := hY τ hτ leY look i j k radius a r t u ci cw op
    prof mark form c1 c2 c3 c4 c5 c6 c7 c8 order horder
  obtain ⟨CR,hCR,hR⟩ := h_clock_filtered_radial_inverse_power_bound 0
  obtain ⟨_, _, LN, hN⟩ := Auxiliary663.scales δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  let Q := Y ++ H ++ H
  have hQ : ∀ e ∈ Q, 0 ≤ e.coefficient := by
    intro e he
    rcases List.mem_append.mp he with he | he
    · exact (List.mem_append.mp he).elim (hY0 e) (hH0 e)
    · exact hH0 e he
  let e := analyticTerm CJ ℓ₀ c hc
  have he0 : 0 ≤ e.coefficient := Real.sqrt_nonneg _
  let C := CY + 2 * CH + CR
  have hC : 0 < C := by unfold C; positivity
  refine ⟨3 * C, by positivity, liftTerm 1 e :: Q.map (liftTerm ℓ₀), ?_, ?_,
    1 + LJ + LH + LY + LN, by omega, ?_⟩
  · rw [← hpH, ← hpY, ← List.map_append, ← List.map_append, List.map_cons,
      List.map_map, List.map_map]
    rfl
  · intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact mul_nonneg (by norm_num : (0:ℝ) ≤ 3 * 1) he0
    · obtain ⟨b,hb,rfl⟩ := List.mem_map.mp hv
      exact mul_nonneg (by positivity : 0 ≤ 3 * ℓ₀) (hQ b hb)
  intro L hL T hentry hstop hv hloss hrank βs βt hst ht hs htT s t' weight ell hell
  have hL1 : 1 ≤ L := by omega
  have win := window hL1 hst ht hs (show flowTime L βt ≤ T by linarith) hstop
  have scales := hN L (by omega) T hentry.1
  obtain ⟨hreal, hweight, hdiscrepancy, hzero, hcomplex⟩ :=
    hJ L (by omega) T hentry hstop hv hloss hrank βs βt hst ht hs htT
  refine ⟨hweight, hdiscrepancy, ?_⟩
  intro m hm
  have hm1 : 1 ≤ m := by omega
  obtain ⟨-, -, heq, hana, hdisk⟩ := hcomplex hell
  have hx := (Auxiliary706.weight_int hL1 hst ht hs).2.1
  have han := analytic_bound hx hc hCJ hℓ₀ hm1 hana hdisk (by
    intro z hz
    obtain ⟨hz', -, -, -, he⟩ := hreal z hz
    refine (congrArg (fun v : ℂ => ‖v‖) (heq z hz hz')).le.trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs]
    exact he) h_clock_analytic_error_transfer.1
  obtain ⟨hf, -, -, -, hK, -, hκ, -, -, hk, -⟩ :=
    h_clock_filtered_kernels_and_localization.1 m hm1
  have hrad := hR m (by omega)
  simp only [pow_zero, inv_one, one_mul] at hrad
  let X := flowLambda L βs
  let F := clockFilterKernel m 1
  let A := (CY + 2 * CH) * F / (m : ℝ)^3
  have hQ0 := (err_mono hQ m hx.le le_rfl).1
  have ha0 : 0 ≤ clockAdmissibleError [e] m X := (err_mono (E := [e])
    (fun b hb => by rw [List.mem_singleton.mp hb]; exact he0) m hx.le le_rfl).1
  -- At every intensity the errors are bounded by their values at the left endpoint.
  have hpt (b : ℝ≥0) (hb : b ∈ Set.Icc βs βt) :
      1 ≤ clockScale L b ∧ 0 < cycleUnitU L b 2 ∧
      let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest (clockScale L b) z N)
      let Yb (p : (Finset Site × Finset Bond) × ℕ × Site × Site) :=
        ‖clockDisplacement L b p.2.2.1 p.2.2.2‖ ^ 2 * W p.2.1
      (∫ N, W N ∂clockK L b) + (∫ p, Yb p ∂clockLabelledMeasure L b) / cycleUnitU L b 2 +
        2 * (∫ N, W N ∂clockH L b) ≤ A + clockAdmissibleError Q m X := by
    obtain ⟨hbc,hbs,hbt,hlam⟩ := win b hb
    obtain ⟨hb0,-,hn,-⟩ := scales b hbc hbs hbt
    refine ⟨hn, (Auxiliary703.stopped_pos hL1 hentry.1 hbc hbs hbt).2.2, ?_⟩
    obtain ⟨-, -, hy⟩ := hY L (by omega) T hentry hstop hv hloss b hbc hbs hbt m hm
    obtain ⟨-, -, hh, -⟩ := hH L (by omega) T hentry hstop hv hloss b hbc hbs hbt m hm
    apply le_trans _ (add_le_add le_rfl (err_mono hQ m hb0.le hlam).2)
    apply (add_le_add hy (mul_le_mul_of_nonneg_left hh (by norm_num : (0:ℝ) ≤ 2))).trans_eq
    rw [Auxiliary708.error_append, Auxiliary708.error_append]
    unfold A F
    ring
  -- Recover the complex error function from the disk estimate without expanding its integrals.
  let errorFn {f : ℂ → ℂ} {D : Set ℂ} (_ : AnalyticOnNhd ℂ f D) := f
  have hint := integrated (E := errorFn hana) (d := F18.weightedTimeIntegral L s t' (spatialClockDiscrepancy L))
    hL1 hst ht hs (fun r hr => (hf r (Set.Ioc_subset_Icc_self hr)).2)
    hrad.1 hrad.2 hpt (by
      intro z hz
      obtain ⟨hz', -, -, hi, -⟩ := hreal z hz
      refine ⟨hz', hi, ?_⟩
      refine (congrArg Complex.re (heq z hz hz')).trans ?_
      rw [Complex.ofReal_re, hzero]) hK hκ
  refine conclude hm1 hC hk hQ0 ha0 hint.1 hell ?_ (R := A + CR * F / (m:ℝ)^3) ?_
  · apply (hint.2.trans (add_le_add le_rfl han)).trans_eq
    ring
  · unfold C A F
    ring

end Z6

end
