module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Combinatorics.PivotalMonotone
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
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.StoppedOneLoopCoefficientsAndForcings
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.CorrectedLogAmplitudeCoordinatesConvergeAux

/-!
# Limits of the three corrected logarithmic coordinates (conditional form)

The scalar remainder bound comes from the spatial transport windows input, the spatial remainder
bound from the spatial forcing expansion, and the integrability of the remainders from the
coupling-power integral.
-/

public section

open Filter MeasureTheory UnitAddTorus Asymptotics
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped ComplexConjugate

namespace Z6

open Auxiliary2988.CorrectedLogAmplitudeCoordinatesConverge

/-- Conditional form with one premise per input. -/
theorem corrected_log_amplitude_coordinates_converge_of_inputs_v2
(h_stopped_log_amplitude_triangular_derivative_identities : ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (R : ℕ) (hR : 2700 ≤ R) (hReven : Even R) (Cboundary Ce : ℝ) (q : ℕ) (hq : IsClockCutOrder q)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (γ ce Cfr : ℝ), 0 < γ → 0 < ce → 0 < Cfr →
    ∀ (earlyCut earlyErr Cfixed : ℝ),
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary R (1 / 2) γ ce 1 Cfr L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      let ell (b : ℝ) := F18.weightedTimeIntegral L (entryS0 L) (flowTime L b) (fun _ => 1)
      let calG (b : ℝ) := Real.log (flowG L b) + 3 * ell b
      let calV (b : ℝ) := Real.log (flowV L b) + vRate L b + 6 * ell b
      let calS (b : ℝ) := Real.log (flowS L b) + uRate L b + ell b / 2
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
          12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        let F_S := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β
        let g := gRate L β
        let v := vRate L β
        let u := uRate L β
        let lam := flowLambda L β
        let h := clockDiscrepancyH L β
        let d := clockDiscrepancyD L β
        let x := spatialClockDiscrepancy L β
        let rg := g + 3 * lam + 2 * lam * h
        let rv := F_V - 5 * g + 2 * lam * h + 6 * lam * d
        let rs := F_S - (13 / 6) * g - lam * (h / 3 - 2 * x)
        spatialSecondMoment L β < ⊤ ∧ 0 < s₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧ 0 < lam ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (vRate L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (uRate L) (Set.Ici 0) β ∧
        (∀ β₀ : ℝ≥0, β₀ ≤ β → flowTime L β₀ = entryS0 L →
          IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
            volume (β₀ : ℝ) (β : ℝ)) ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
        (∀ f ∈ [calG, calV, calS], DifferentiableWithinAt ℝ f (Set.Ici 0) β) ∧
        timeDeriv L calG β = -2 * lam * h + rg ∧
        timeDeriv L calV β = -6 * lam * (h + d) + rv + 2 * rg - g * v - v ^ 2 / 3 ∧
        timeDeriv L calS β = -2 * lam * x + rs + rg / 6 - g * u - u ^ 2)
(h_clock_scalar_improper_integrals_converge : ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (rankFloor momentOrder profileOrder : ℕ) (Klook : ℝ) (hKlook : 0 ≤ Klook),
1 ≤ profileOrder →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      let I₀ : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L ∧ entryS0 L ≤ flowTime L b}
      let density : ℝ → ℝ := fun b => flowLambda L b * (flowG L b * chiReal L b)
      IntegrableOn (fun b => density b * |clockDiscrepancyH L b.toNNReal|) I₀ ∧
      (∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        IntervalIntegrable (fun b => density b * clockDiscrepancyD L b.toNNReal)
          volume (β₀ : ℝ) (βt : ℝ)) ∧
      ∃ Jd : ℝ, Tendsto (clockIntegralD L (entryS0 L)) atTop (𝓝 Jd))
(h_spatial_clock_integrated_transport_block_and_limit : ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (ℓ₀ : ℝ) (hℓ₀ : 0 < ℓ₀)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
    ∃ terms : List ClockErrorTerm, terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      (∀ T ≥ entryS0 L,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst ∧ ClockStoppedBounds L δ M_B (entryS0 L) T) →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      (∀ T : ℝ,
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
          let ell := F18.weightedTimeIntegral L s t (fun _ => 1)
          ell ≤ ℓ₀ → ∀ m ≥ 3 * q + 10,
            |J 0 hzero| ≤ C * ell * (m : ℝ) ^ (-(2 : ℤ)) +
              clockAdmissibleError terms m (flowLambda L βs)) ∧
      (∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        IntervalIntegrable (fun b : ℝ => flowLambda L b * spatialClockDiscrepancy L b.toNNReal *
          (flowG L b * chiReal L b)) volume (β₀ : ℝ) (βt : ℝ)) ∧
      ∃ Jx : ℝ, Tendsto (fun t => F18.weightedTimeIntegral L (entryS0 L) t
        (spatialClockDiscrepancy L)) atTop (𝓝 Jx))
(h_clock_stopped_coupling_power_integral : ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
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
(h_stopped_spatial_forcing_clock_discrepancy_expansion : ∀ (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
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
      ∃ rs : ℝ≥0 → ℝ,
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        let F_S := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β
        spatialSecondMoment L β < ⊤ ∧ 0 < s₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        let lam := flowLambda L β
        let h := clockDiscrepancyH L β
        let x := spatialClockDiscrepancy L β
        0 < lam ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        F_S - (13 / 6) * gRate L β = lam * (h / 3 - 2 * x) + rs β ∧
        |rs β| ≤ C * lam ^ (1 + c))
    :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      let F := 𝓝[<] βc
      let ell (b : ℝ) := F18.weightedTimeIntegral L (entryS0 L) (flowTime L b) (fun _ => 1)
      (∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
          volume (β₀ : ℝ) (βt : ℝ)) ∧
      ∃ aG aV aS : ℝ, 0 < aG ∧ 0 < aV ∧ 0 < aS ∧
        Tendsto (fun β : ℝ≥0 => Real.log (flowG L β) + 3 * ell β) F (𝓝 (Real.log aG)) ∧
        Tendsto (fun β : ℝ≥0 => Real.log (flowV L β) + vRate L β + 6 * ell β) F (𝓝 (Real.log aV)) ∧
        Tendsto (fun β : ℝ≥0 => Real.log (flowS L β) + uRate L β + ell β / 2) F (𝓝 (Real.log aS)) ∧
        Tendsto (fun β : ℝ≥0 => flowG L β * Real.exp (3 * ell β)) F (𝓝 aG) ∧
        Tendsto (fun β : ℝ≥0 => flowV L β * Real.exp (6 * ell β)) F (𝓝 aV) ∧
        Tendsto (fun β : ℝ≥0 => flowS L β * Real.exp (ell β / 2)) F (𝓝 aS) := by
  let δ : ℝ := 1e-8
  have hδ : 0 < δ := by norm_num [δ]
  have hδ₁ : δ ≤ 1e-8 := le_rfl
  have hB : (1 : ℝ) < 2 := one_lt_two
  let M := 4 * (2 : ℝ)
  have hM : max 2 M = M := max_eq_right (by norm_num [M])
  let q := 2702
  have hq : IsClockCutOrder q := ⟨⟨1351, rfl⟩, by decide, by decide⟩
  -- Entry data from the windows input.
  obtain ⟨c₀, Ce, Cbdy, Cb, Co, hc₀, hc₁, -, -, K, K', hw⟩ :=
    h_continuation_supplies_spatial_transport_windows δ 2 hδ hδ₁ hB q hq ∅ ∅
      (by simp) (by simp)
  obtain ⟨t₁, ht₁, h₁⟩ := h_stopped_log_amplitude_triangular_derivative_identities Cb Co
    δ c₀ K K' hδ₁ hc₀ hc₁ 2700 le_rfl ⟨1350, rfl⟩ Cbdy Ce q hq 1 1 1 1 1 M
  obtain ⟨t₂, ht₂, h₂⟩ := h_spatial_clock_integrated_transport_block_and_limit Cb Co
    δ c₀ Ce K K' hδ₁ hc₀ hc₁ Cbdy q hq 1 one_pos 1 1 1 1 1 M
  obtain ⟨t₉, ht₉, h₉⟩ := h_stopped_spatial_forcing_clock_discrepancy_expansion Cb Co
    δ c₀ Ce K K' hδ₁ hc₀ hc₁ Cbdy q hq 1 1 1 1 1 M
  let t := min (min t₁ t₂) t₉
  have ht : 0 < t := lt_min (lt_min ht₁ ht₂) ht₉
  obtain ⟨R, hfloor, hR, heven, γ, hγ, ce, hce, Cf, hCf, c, cS, -, hcS, hw⟩ :=
    hw 1 1 t 1 1 1 one_pos one_pos ht one_pos one_pos one_pos
  have hrank : clockMaxRank q ≤ R := (le_max_left _ _).trans hfloor
  obtain ⟨r₁, a₁, r₂, a₂, -, -, -, -, hw⟩ := hw 1 1 1 1 1 le_rfl 0 le_rfl
  obtain ⟨Cσ, Cop, Cprof, Cmark, Form, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc,
    Crow, Csplit, Cenv, Chs, Cvol, Csp, Ccyc, Cs, -, -, -, hCs, Lw, -, hw⟩ :=
    hw r₁ a₁ r₂ a₂ le_rfl le_rfl le_rfl le_rfl
  have stop (L : ℕ) (h : Lw ≤ L) (T : ℝ) (ht : entryS0 L ≤ T) :
      ClockStoppedBounds L δ M (entryS0 L) T := (hw L h T ht).2.1
  have scalar (L : ℕ) (h : Lw ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (htime : entryS0 L ≤ flowTime L β) :
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
        (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
        12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
      let lam := flowLambda L β
      let h := clockDiscrepancyH L β
      let d := clockDiscrepancyD L β
      |gRate L β + 3 * lam + 2 * lam * h| +
        |F_V - 5 * gRate L β + 2 * lam * h + 6 * lam * d| ≤ Cs * lam ^ (1 + cS) := by
    obtain ⟨-, -, rB, hrB, -⟩ := hw L h (flowTime L β) htime
    obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, hbd, -⟩ := hrB β hβ ⟨htime, le_rfl⟩
    exact hbd
  obtain ⟨Lt, -, htri⟩ := h₁ t ht (min_le_of_left_le (min_le_left _ _))
    γ ce Cf hγ.1 hce hCf γ ce Cf 0 1 1 1 1 r₁ a₁ r₂ a₂ cut CI Cweak Cop Cprof Cmark Form
    Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv le_rfl
  obtain ⟨_, -, _, h₂⟩ := h₂ t ht (min_le_of_left_le (min_le_right _ _)) γ ce Cf
  obtain ⟨_, -, _, -, -, Lx, -, hX⟩ := h₂ 0 1 1 1 r₁ a₁ r₂ a₂ cut CI Cweak Cop Cprof
    Cmark Form Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv 1 le_rfl
  obtain ⟨c₉, hc₉, h₉⟩ := h₉ t ht (min_le_of_right_le (le_refl _)) γ ce Cf
  obtain ⟨C₉, hC₉, L₉, -, h₉⟩ := h₉ 0 1 1 1 r₁ a₁ r₂ a₂ cut CI Cweak Cop Cprof Cmark Form
    Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv 1 le_rfl
  obtain ⟨Li, -, hi⟩ := h_clock_scalar_improper_integrals_converge δ 2 hδ hδ₁ hB 1 1 1 0 le_rfl le_rfl
  obtain ⟨Lp, hpow⟩ := h_clock_stopped_coupling_power_integral δ M c₀ K K' hc₀ hc₁
  obtain ⟨_, cscale, -, hcscale, hsc⟩ := h_clock_stopped_scale_consequences δ M c₀ K K' hc₀ hc₁
  obtain ⟨_, -, Ld, hd⟩ := hsc 1
  obtain ⟨_, -, _, -, _, -, _, -, Lu, hu⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₁
  refine ⟨max 1 (max Lw (max Lt (max Lx (max L₉ (max Li (max Lp (max Ld Lu))))))),
    le_max_left _ _, fun L hL => ?_⟩
  simp only [max_le_iff] at hL
  obtain ⟨hl, lw, lt, lx, l9, li, lp, ld, lu⟩ := hL
  have hstop := stop L lw
  have full (T) (ht : entryS0 L ≤ T) := (hw L lw T ht).1
  obtain ⟨_, _, _, _, _, _, _, _, _, hvar, hloss, _, hfix⟩ := full (entryS0 L) le_rfl
  have hfix' := Auxiliary572.entryFixedRank_antitone hrank hfix
  have hfix2 := Auxiliary572.entryFixedRank_antitone (show 2700 ≤ R from hR) hfix
  have win (T : ℝ) (ht : entryS0 L ≤ T) :
      EntryStanding L δ (max 2 M) c₀ K K' T Cb Co 0 1 Cop Cprof Cmark Form CI Cweak
        t r₁ a₁ 1 1 1 1 1 1 1 1 r₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv ∧
      ClockStoppedBounds L δ M (entryS0 L) T := by
    obtain ⟨hh, he, hb, hw', -, ho, ht', hr, -, -, -, hcy, -⟩ := full T ht
    refine ⟨?_, hstop T ht⟩
    rw [hM]
    exact ⟨hh, he, hb, hw', ho, ht', hr, hcy⟩
  obtain ⟨-, hxi, _, hx⟩ := hX L lx win hvar hloss hfix'
  obtain ⟨hH, hD, _, hd'⟩ := hi L li
  refine finish hl hH hD hxi hd' hx ?_ ?_ hCs hC₉ hcS hc₉ ?_
  · intro e he b x hbx hxc hb
    have htt := hb.trans (Auxiliary774.flowTime_le_of_le hl b.coe_nonneg (NNReal.coe_le_coe.mpr hbx)
      (by simpa using hxc))
    obtain ⟨hw', hs'⟩ := win _ htt
    exact hpow L lp _ hw'.1 hs' e he b x hbx hxc hb le_rfl
  · intro b x hb ht hxc hxt
    have he := (full _ hxt).1
    have hrec := ((hu L lu _ he).1 b hb ht x hxc hxt le_rfl).1.1
    refine le_trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right ?_ (sub_nonneg.mpr hxt))) hrec
    norm_num [δ]
  · intro β hβ htime
    obtain ⟨H, Hstop⟩ := win _ htime
    obtain ⟨-, -, hGpos, -, -, -, -, -, -, hVpos, hSpos, -, -, -, -, -, -, -, -, -, -,
      hdiff, dG, dV, dS⟩ := htri L lt _ H Hstop hvar hloss hfix2 hfix' β hβ htime le_rfl
    obtain ⟨-, -, -, -, hlam, -, -, -, -, -, -, -⟩ :=
      hd L ld _ H.1 Hstop β hβ htime le_rfl
    have rate := ((hu L lu _ (full _ htime).1).2.1 β hβ htime le_rfl).2.1
    have hvu : |vRate L β| + |uRate L β| ≤ 10 * flowLambda L β := by
      rw [add_assoc] at rate
      exact (le_add_of_nonneg_left (abs_nonneg _)).trans rate
    have hgv := scalar L lw β hβ htime
    obtain ⟨rs, hrs⟩ := h₉ L l9 _ H Hstop hvar hloss hfix'
    obtain ⟨-, -, -, -, -, -, -, -, -, hid, hbd⟩ := hrs β hβ htime le_rfl
    refine ⟨hlam, hGpos, hVpos, hSpos, hvu, hdiff, ?_⟩
    refine triangular hlam rate hgv ?_ dG (d := clockDiscrepancyD L β)
      (x := spatialClockDiscrepancy L β) dV dS
    calc _ = |rs β| := by congr 1; linarith only [hid]
      _ ≤ _ := hbd

end Z6
