module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Assembly.StoppedScaleWindow
import Z6.Foundations.FlowVariables
import Z6.Proofs.ClockStoppedMMassBoundAux
import Z6.Proofs.CommonBoundaryEntryRemainderDSAux9
import Z6.Proofs.CommonBoundaryEntryRemainderDSAux3
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux3
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux4
import Z6.Spatial.ConditionalSecondHighDerivativeAux

/-!
# Entry and exceptional arms of the three-arm test, conditional form

The per-scale argument is `Auxiliary2568.core` in `CommonBoundaryEntryRemainderDSAux3`,
which uses `rows_part` from `CommonBoundaryEntryRemainderDSAux9`; this file only instantiates
the inputs.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem common_boundary_entry_and_exceptional_remainder_of_inputs
    (h_incoming_two_point_positive_mixture :
      ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
      (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      let x := chiReal L β
        let v₀ := flowLambda L β ^ W
        let x₀ := v₀ * x
        ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
          (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
            entryS0 L / 2 ≤ flowTime L (B y)) ∧
          let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
            (twoPointOff L (B y) U u v).toReal
          let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
          let H := fun y => Real.log (1 / flowLambda L (B y))
          let a := fun U u v y => if τ U u v y = 0 then 0
            else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
          let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
          let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
          ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
          let major := fun u v y => C * H y ^ 4 * markedKernel L (B y) (v - u)
          (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
            (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
              ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
          (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
            0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
            b U u v y ≤ major u v y + err U u y v ∧
            σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v) ∧
          let errTot := fun (U : Finset (Fin 6 → ℤ)) u v =>
            x⁻¹ * ∫ y in x₀..x, E U u v y * err U u y v
          (∀ (U : Finset (Fin 6 → ℤ)) u,
            (∀ v, IntervalIntegrable (fun y => E U u v y * err U u y v) volume x₀ x) ∧
            scaledNorm L β 2 (errTot U u) ≤ ENNReal.ofReal (C * flowLambda L β ^ (P - W / 2))) ∧
          ∃ ϖ : Measure ℝ, ϖ (Set.Icc v₀ 1)ᶜ = 0 ∧
            ϖ (Set.Icc v₀ 1) ≤ ENNReal.ofReal (C * H x ^ 5) ∧
            ∀ z : (Fin 6 → ℤ), Integrable (fun v => v * markedKernel L (B (v * x)) z) ϖ ∧
              normalizedTwoPoint L β z ≤ 2 * v₀ * normalizedTwoPoint L (B x₀) z +
                (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z)
    (h_marked_kernel_positive_norm_split :
      ∀ (ε : ℝ) (hε : 0 < ε) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
      (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∃ q₀ q₁ : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ q₀ x ∧ 0 ≤ q₁ x ∧
          markedKernel L β x = q₀ x + q₁ x) ∧
          scaledNorm L β 3 q₀ ≤ ENNReal.ofReal (C₀ * flowLambda L β ^ (-ε / 8)) ∧
          scaledNorm L β 2 q₁ ≤ ENNReal.ofReal (C₁ * flowLambda L β ^ (7 / 100 : ℝ)))
    (h_rooted_test_interpolated_tree_norm :
      ∀ (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 2 < q₀) (hq₄ : q₀ ≤ 4)
      (r : ℝ≥0∞) (hr : ENNReal.ofReal (q₀ / 2) ≤ r) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
        let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
        eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤
          ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6 *
            flowV L β ^ (1 - q₀ / (2 * r.toReal))) *
            (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ (q₀ / r.toReal) * scaledNorm L β r (fun x => (g x).toReal))
    (h_exploration_kernel_polynomial_bounds :
      ∀ (W : ℝ) (hW : 0 < W) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
      (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      let F := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y))
      scaledNorm L β (ENNReal.ofReal (3 / 2)) F ^ 3 ≤ ENNReal.ofReal
        (C * (Real.log (1 / flowLambda L β)) ^ 4 * (1 + Real.log (corrLength L β ^ 6 * entryJ L)) ^ 2) ∧
      scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ^ 3 ≤
        ENNReal.ofReal (C * flowLambda L β ^ (-3 : ℝ)) ∧
      Integrable (fun θ => phi L β θ ^ 3) (nuMeasure L β) ∧
      (∫ θ, phi L β θ ^ 3 ∂nuMeasure L β) ≤ C * flowLambda L β ^ (-3 : ℝ) ∧
      ∀ βy : ℝ≥0, βy ≤ β → entryS0 L / 2 ≤ flowTime L βy →
        flowLambda L β ^ W * chiReal L β ≤ chiReal L βy →
        let f₀ := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * markedKernel L βy (x - y))
        let f₁ := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, F y * markedKernel L β (x - y))
        ∀ g : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ g x) →
          ((∀ x, g x ≤ f₀ x) ∨ (∀ x, g x ≤ f₁ x) ∨ (∀ x, g x ≤ f₀ x * f₁ x)) →
          eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v * g v)) ≤ ENNReal.ofReal (C * flowLambda L β ^ (-A)))
    (h_rooted_test_tree_norm :
      ∀ (m : ℝ) (hm : 1 ≤ m) (q₀ : ℝ) (hq₀ : 2 < q₀) (hq₄ : q₀ ≤ 4) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
        let Hg := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2
        eLpNorm Hg (ENNReal.ofReal m) (rootedLaw L β) ≤ ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ 2 * scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal))
    (h_stopped_late_fourier_bounds :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
      (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        (latticeWeakNorm L β (3 / 2)
            (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal (C * (1 + (Real.log (1 / flowLambda L β)) ^ 4)) ∧
        Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
        (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4))
    (h_deleted_two_point_positive_source_decomposition :
      ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
      (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      let x := chiReal L β
        let v₀ := flowLambda L β ^ W
        let x₀ := v₀ * x
        ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
          (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
            entryS0 L / 2 ≤ flowTime L (B y)) ∧
          let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
            (twoPointOff L (B y) U u v).toReal
          let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
          let H := fun y => Real.log (1 / flowLambda L (B y))
          let a := fun U u v y => if τ U u v y = 0 then 0
            else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
          let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
          let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
          ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
          let major := fun u v y => C * H y ^ 4 * markedKernel L (B y) (v - u)
          (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
            (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
              ENNReal.ofReal (C * flowLambda L (B y) ^ P)) ∧
          (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
            0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
            b U u v y ≤ major u v y + err U u y v ∧
            σ U u v y ≤ τ U u v y / (y * H y ^ 2) + major u v y + err U u y v) ∧
          ((∀ (U : Finset (Fin 6 → ℤ)) u v,
            IntervalIntegrable (fun y => a U u v y / y) volume x₀ x ∧
            IntervalIntegrable (fun y => E U u v y * b U u v y) volume x₀ x ∧
            τ U u v x = E U u v x₀ * τ U u v x₀ + ∫ y in x₀..x, E U u v y * b U u v y) ∧
          (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x → 1 ≤ E U u v y ∧ E U u v y ≤ 2)) ∧
          (∀ z ∈ Set.Icc x₀ x,
            ∃ k : (Fin 6 → ℤ) → ℝ, (∀ v, 0 ≤ k v) ∧
              eLpNorm k 1 Measure.count + scaledNorm L (B z) 2 k ≤
                ENNReal.ofReal (C * (H x) ^ 4 * z) ∧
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
            scaledNorm L β 2 (errTot U u) ≤ ENNReal.ofReal (C * flowLambda L β ^ (P - W / 2))) ∧
          ∃ ϖ : Measure ℝ, ϖ (Set.Icc v₀ 1)ᶜ = 0 ∧
            ϖ (Set.Icc v₀ 1) ≤ ENNReal.ofReal (C * H x ^ 5) ∧
            ∀ z : (Fin 6 → ℤ), Integrable (fun v => v * markedKernel L (B (v * x)) z) ϖ ∧
              normalizedTwoPoint L β z ≤ 2 * v₀ * normalizedTwoPoint L (B x₀) z +
                (∫ v, v * markedKernel L (B (v * x)) z ∂ϖ) + errTot ∅ 0 z)
    (h_entry_coarse_early_regime :
      ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧
      (∀ L : ℕ, L₀ ≤ L →
        EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let J := fun z => ENNReal.ofReal (interaction L z)
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
          let d := fun θ => 1 - (Jhat θ).re
          0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
          c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
          eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
          eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
          (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
          (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
      (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
      (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
      (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
          twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)))
    (h_entry_early_analytic_estimates :
      ∃ Cabs > (0 : ℝ),
      ∀ (ε ς τ W P wide Klook C₀ : ℝ) (h r N order rankMax : ℕ),
        0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide → 0 ≤ Klook →
        0 ≤ C₀ → 1 ≤ h → 1 ≤ r →
      ∃ Cb C radius a cut A : ℝ,
        0 < Cb ∧ 0 < C ∧ 0 < radius ∧ 0 < a ∧ 0 < cut ∧ 0 < A ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        Cb * entryR L ≤ entryS0 L / 32 - max W Klook * Real.log (1 / entryJ L) ∧
        EntryEarlyRows ε ς τ W P wide h r N radius a cut C C C C C C C C L ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤
          ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)) ∧
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let j₀ := entryJ L
        let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
              (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        let ell (m : ℕ) (A D : Finset Site) :=
          ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
            (offMoment L β A m x - offMoment L β (A ∪ D) m x)
        let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' =>
          ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A
        (∀ i l : ℕ, i + l ≤ 4 → ∀ m : ℕ, m = 1 ∨ m = 2 →
          ∀ f : Set Site → ℝ≥0∞,
            (∀ (x : Site) A, f ((· + x) '' A) = f A) →
            (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
            volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal j₀ →
            E (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))) ∧
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let D (m : ℕ) := finLift (attachRate L β m)
        let Dstar := fun A => 1 + D 1 A + D 2 A
        let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
          (∫⁻ ω, ∑' D : clustersOff A ω, ((D : Set Site).encard : ℝ≥0∞) *
              mergeRate L A D * f D ∂percolationMeasure L β) /
            ENNReal.ofReal (G * χ * A.card)
        let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞)
        let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l
        let κ : ℝ := (1 / 250 : ℝ) / 8
        let ca := κ / 4
        E (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (Cabs * j₀ ^ (1 + 1 / 250 : ℝ)) ∧
        (∀ q : ℕ, 2 ≤ q → q ≤ order → E (fun A D => Y A D ^ q) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + 1 / 500 : ℝ))) ∧
        (E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
            E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
        (volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
        (E (fun A C => Y A C * (ENNReal.ofReal |D 1 A - 1| + loss 1 A C)) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + κ / 2))) ∧
        (E (fun A C => Y A C * (ENNReal.ofReal |D 2 A - 1 - vRate L β / 3| + loss 2 A C)) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + 3 * κ / 8))) ∧
        (∀ f : Finset Site → ℝ≥0∞,
          (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
          (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j₀ →
          ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
            (E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
            (E (fun A C => mark i j A C * finLift f C * loss m A C) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + (1 / 200 : ℝ)))) ∧
            (E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
            (E (fun A C => mark i j A C * loss m C A * loss m' A C) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
            (E (fun A C => mark i j A C * ratio A C * loss m A C * loss m' A C) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + ca)))) ∧
        (∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) →
          E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca)) ∧
          E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
        (flowTime L β = entryS0 L / 32 →
          let bound := entryJ L ^ (-A)
          (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ rankMax →
            (∀ i : Fin q, cycleSum L β q (markVector [0, i]) < ⊤ ∧
              |normalizedCycleSum L β q (markVector [0, i])| + |spatialCycleCoeff L β q i| ≤ bound) ∧
            ∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card →
              cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
              |normalizedCycleSum L β q (markVector (List.ofFn m))| ≤ bound) ∧
          (∀ (n : ℕ) [NeZero n], n ≤ rankMax → ∀ i : Fin n,
            |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| +
              |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤ bound)))
    (h_entry_strict_variance_bounded_moments_and_quantitative_profiles :
      ∃ Cb c Ce Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Ce ∧ 0 < Cabs ∧
      ∀ (Klook : ℝ) (momentOrder profileOrder : ℕ), 0 ≤ Klook →
      ∃ Cprofile Cmark : ℝ, 0 < Cprofile ∧ 0 < Cmark ∧
      ∃ Cform Cmom : ℕ → ℝ,
      ∀ ε > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        Cb * entryR L ≤ entryS0 L / 32 ∧
        EntryStrictVariance Ce L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
        EntryOperatorProfiles Cb Cabs Klook Cprofile L ∧
        EntryCycleProfiles Klook profileOrder Cprofile Cmark Cform L ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 4 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let lam := flowLambda L β
        let j := entryJ L
        let χ := chiReal L β
        let ζ := zetaReal L β
        let ξ := corrLength L β
        0 < lam ∧ 0 < χ ∧ 0 < ζ ∧ 0 < ξ ∧ 0 < entryQJ L ∧
        c * j ≤ lam ∧ lam ≤ Cabs * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (ε * lam) ∧
        |flowB L β - 1| ≤ ε ∧ |lam / (continuumC4 / entryQJ L ^ 3) - 1| ≤ ε ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
        (entryS0 L / 2 ≤ flowTime L β → entryS0 L / 4 ≤ flowTime L β - Klook * Real.log (1 / j)))
    (ε : ℝ) (hε : 0 < ε)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ P cSrc C : ℝ, 0 < P ∧ 0 < cSrc ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let χ := chiReal L β
        let d := flowLambda L β
        let ξ := corrLength L β
        let k : ℝ := 48
        let x₀ := d ^ k * χ
        ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
        let H (s : ℝ) := Real.log (1 / flowLambda L (atχ s))
        let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          (twoPointOff L (atχ s) A x y).toReal
        let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          if τ s A x y = 0 then 0 else min ((H s ^ 2)⁻¹)
            (s * sigmaOff L (atχ s) A x y / τ s A x y)
        let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
        let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          Real.exp (∫ r in s..χ, coeff r A x y / r)
        let e₀ (z : Fin 6 → ℤ) := 2 * d ^ k * normalizedTwoPoint L (atχ x₀) z
        scaledNorm L β 1 e₀ ≤ ENNReal.ofReal (C * d ^ k) ∧
        scaledNorm L β (6/5) e₀ ≤ ENNReal.ofReal (C * Real.log (1/d) ^ C * d ^ (k/2)) ∧
        ∃ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
          (∀ A x z, AEMeasurable (fun s => err s A x z) (volume.restrict (Set.Icc x₀ χ))) ∧
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x z, 0 ≤ err s A x z ∧ source s A x z ≤
            cSrc * H s ^ 4 * markedKernel L (atχ s) (z-x) + err s A x z) ∧
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x,
            scaledNorm L (atχ s) 2 (err s A x) ≤ ENNReal.ofReal (C * flowLambda L (atχ s) ^ P)) ∧
          let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x z : Fin 6 → ℤ) : ℝ≥0∞ :=
            if i = 0 then ENNReal.ofReal (factor x₀ A x z * τ x₀ A x z / χ)
            else ∫⁻ s in Set.Icc x₀ χ,
              let g := cSrc * H s ^ 4 * markedKernel L (atχ s) (z-x)
              let e := err s A x z
              ENNReal.ofReal (factor s A x z * source s A x z *
                (if i = 1 then g else e) / ((g+e) * χ))
          let smoothed (i : Fin 3) (x : Fin 6 → ℤ) :=
            ∑' z, ENNReal.ofReal (interaction L z) * arm i ∅ 0 (x-z)
          let Φ (i j : Fin 3) (x : Fin 6 → ℤ) := ENNReal.ofReal (ξ ^ 6) * smoothed i x *
            ∑' z, smoothed j z * ENNReal.ofReal (markedKernel L β (x-z))
          let row (t i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
            sourceRowRate L β (arm t) (Φ i j) p.1 p.2
          let size (t i j : Fin 3) :=
            (∫⁻ p, (row t i j p) ^ (100 : ℕ) ∂rootedLaw L β) ^ (1/100 : ℝ)
          (∀ t i j, t = 0 ∨ i = 0 ∨ j = 0 →
            size t i j ≤ ENNReal.ofReal (C * d ^ (k/2 - 2 - ε))) ∧
          (∑ t : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
            if t = 1 ∧ i = 1 ∧ j = 1 then 0 else size t i j) ≤ ENNReal.ofReal (C * d ^ 3) := by
  -- the standing entry clauses, from the three entry packages
  have hcoarse : ∃ B D c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryEarlyG B L ∧ EntryBoundedEnergy B D L ∧ EntryWeakThreeHalves B D L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → B * entryR L ≤ flowTime L β →
        flowTime L β ≤ entryS0 L → c * entryJ L ≤ flowLambda L β := by
    obtain ⟨Cb, C, c, _, _, hc, L₀, _, hco, -⟩ := h_entry_coarse_early_regime
    refine ⟨Cb, C, c, hc, L₀, fun L hL => ?_⟩
    obtain ⟨hg, hi, hw, hbase⟩ := hco L hL
    exact ⟨hg, hi, hw, fun β hb ht hs => (hbase β hb ht hs).2.2.2.2.2.2.2.1⟩
  have hrows : ∀ τ > (0 : ℝ), ∃ R a cut D : ℝ, 0 < R ∧ 0 < a ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, EntryEarlyRows 1 1 τ 1 1 1 1 1 0 R a cut D D D D D D D D L := by
    intro τ hτ
    obtain ⟨Cabs, _, hA⟩ := h_entry_early_analytic_estimates
    obtain ⟨Cb, C, radius, a, cut, A, _, _, hrad, ha, _, _, L₀, _, hL⟩ :=
      hA 1 1 τ 1 1 1 0 0 1 1 0 0 0 one_pos one_pos hτ one_pos one_pos one_pos le_rfl le_rfl
        le_rfl le_rfl
    exact ⟨radius, a, cut, C, hrad, ha, L₀, fun L hL' => (hL L hL').2.1⟩
  have hprofiles : ∃ B Abs P Q : ℝ, ∃ F : ℕ → ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryOperatorProfiles B Abs 0 P L ∧ EntryCycleProfiles 0 0 P Q F L := by
    obtain ⟨Cb, c, Ce', Cabs, _, _, _, _, hS⟩ :=
      h_entry_strict_variance_bounded_moments_and_quantitative_profiles
    obtain ⟨Cprof, Cmark, _, _, Cform, Cmom, hε⟩ := hS 0 0 0 le_rfl
    obtain ⟨L₀, _, hL⟩ := hε 1 one_pos
    exact ⟨Cb, Cabs, Cprof, Cmark, Cform, L₀,
      fun L hL' => ⟨(hL L hL').2.2.2.2.1, (hL L hL').2.2.2.2.2.1⟩⟩
  obtain ⟨Cb, Abs, hsup⟩ := Auxiliary1401.supply hcoarse hrows hprofiles
  -- the exponents
  obtain ⟨ε', hε'd⟩ : ∃ ε' : ℝ, ε' = min ε 1 := ⟨_, rfl⟩
  have hε'0 : 0 < ε' := by rw [hε'd]; exact lt_min hε one_pos
  have hε'1 : ε' ≤ 1 := by rw [hε'd]; exact min_le_right _ _
  have hε'ε : ε' ≤ ε := by rw [hε'd]; exact min_le_left _ _
  obtain ⟨ρ, hρd⟩ : ∃ ρ : ℝ, ρ = ε' / 288 := ⟨_, rfl⟩
  have hρ0 : 0 < ρ := by rw [hρd]; positivity
  have hρ1 : ρ ≤ 1 / 100 := by rw [hρd]; linarith
  obtain ⟨P', hP'd⟩ : ∃ P' : ℝ, P' = 30 / ρ := ⟨_, rfl⟩
  have hP' : ρ * P' = 30 := by rw [hP'd]; field_simp
  have hP'0 : 0 < P' := by rw [hP'd]; positivity
  have hρ23 : 0 < 2 / 3 - ρ := by linarith
  have hq2 : 2 < 2 * (2 / 3 - ρ)⁻¹ := by
    rw [lt_mul_iff_one_lt_right (by norm_num)]; exact (one_lt_inv₀ hρ23).2 (by linarith)
  have hq3 : 3 < 2 * (2 / 3 - ρ)⁻¹ := by
    rw [← div_eq_mul_inv, lt_div_iff₀ hρ23]; linarith
  have hq4 : 2 * (2 / 3 - ρ)⁻¹ ≤ 4 := by
    rw [← div_eq_mul_inv, div_le_iff₀ hρ23]; linarith
  -- the inputs, with their constants
  obtain ⟨τ1, hτ1, hPS⟩ := h_deleted_two_point_positive_source_decomposition 48 (by norm_num)
    (P' + 24) (by positivity) Cb Abs δ M c₀ K K' hδ hc₀ hc₀₁ 1 1 1 1 1
  obtain ⟨τ2, hτ2, hLF⟩ := h_stopped_late_fourier_bounds Cb Abs δ M c₀ K K' hδ hc₀ hc₀₁ 1 1 1 1 1
  obtain ⟨τ3, hτ3, hEX⟩ := h_exploration_kernel_polynomial_bounds 48 (by norm_num) Cb Abs
    δ M c₀ K K' hδ hc₀ hc₀₁ 1 1 1 1 1
  obtain ⟨τ4, hτ4, hQS⟩ := h_marked_kernel_positive_norm_split (ε' / 2) (by positivity) Cb Abs
    δ M c₀ K K' hδ hc₀ hc₀₁ 1 1 1 1 1
  obtain ⟨τ, hτd⟩ : ∃ τ : ℝ, τ = min (min τ1 τ2) (min τ3 τ4) := ⟨_, rfl⟩
  have hτ : 0 < τ := by rw [hτd]; exact lt_min (lt_min hτ1 hτ2) (lt_min hτ3 hτ4)
  have hτ1' : τ ≤ τ1 := by rw [hτd]; exact (min_le_left _ _).trans (min_le_left _ _)
  have hτ2' : τ ≤ τ2 := by rw [hτd]; exact (min_le_left _ _).trans (min_le_right _ _)
  have hτ3' : τ ≤ τ3 := by rw [hτd]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hτ4' : τ ≤ τ4 := by rw [hτd]; exact (min_le_right _ _).trans (min_le_right _ _)
  obtain ⟨R, a, cut, I, W', Pp, S, m', F, D, L₁, hst⟩ := hsup τ hτ
  obtain ⟨CPS, hCPS, L₂, hPS⟩ := hPS τ hτ hτ1'
    0 0 1 1 0 R a R a cut I W' Pp S m' F D D D D D D D D
  obtain ⟨CLF, hCLF, hLF1⟩ := hLF τ hτ hτ2'
    0 0 1 1 0 R a R a cut I W' Pp S m' F D D D D D D D D
  obtain ⟨Cp, hCp, L₃, hLF2⟩ := hLF1 (2 * (2 / 3 - ρ)⁻¹) hq3
  obtain ⟨CX, hCX, AX, hAX, L₄, hEX⟩ := hEX τ hτ hτ3'
    0 0 1 1 0 R a R a cut I W' Pp S m' F D D D D D D D D
  obtain ⟨C₀, hC₀, C₁, hC₁, L₈, hQS⟩ := hQS τ hτ hτ4'
    0 0 1 1 0 R a R a cut I W' Pp S m' F D D D D D D D D
  obtain ⟨CT, hCT, L₅, htr⟩ := h_rooted_test_tree_norm 100 (by norm_num) (2 * (2 / 3 - ρ)⁻¹)
    hq2 hq4 δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨cw, hcw, Ct, hCt, Cw, hCw, Ca, hCa, L₆, hwin⟩ :=
    stopped_scale_window 60 1 (by norm_num) one_pos δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨L₇, hL₇⟩ := Filter.eventually_atTop.mp
    (Auxiliary2525.eventually_entryS0_ge (Ct / Real.exp (-1)))
  have hCpos : 0 < Auxiliary2568.cFin ε' ρ CX CLF Cp CT C₀ C₁ CPS := by
    rw [Auxiliary2568.cFin_eq]
    have := Auxiliary2568.cE_nonneg hCX.le hCLF.le
    have := Auxiliary2568.cRow_nonneg hε'0 hρ0 hρ1 hCX.le hCLF.le hCp.le hCT.le hC₀.le hC₁.le hCPS.le
    positivity
  refine ⟨P' + 24, CPS, Auxiliary2568.cFin ε' ρ CX CLF Cp CT C₀ C₁ CPS, by positivity, hCPS, hCpos,
    max 1 (max L₁ (max L₂ (max L₃ (max L₄ (max L₅ (max L₆ (max L₇ L₈))))))), ?_⟩
  intro L hL T hH β hβ hs0 hT
  simp only [max_le_iff] at hL
  obtain ⟨hL1, hLL₁, hLL₂, hLL₃, hLL₄, hLL₅, hLL₆, hLL₇, hLL₈⟩ := hL
  have hstand := hst L hLL₁ δ M c₀ K K' T hH
  obtain ⟨B, hBχ, -, hBw, err, herr, hb, ⟨hdec, hE⟩, -, herrTot, -⟩ :=
    hPS L hLL₂ T hstand β hβ hs0 hT
  obtain ⟨hW, hφi, hφ⟩ := hLF2 L hLL₃ T hstand β hβ hs0 hT
  have hμ3 := (hEX L hLL₄ T hstand β hβ hs0 hT).2.1
  obtain ⟨q₀, q₁, hqx, hq₀n, hq₁n⟩ := hQS L hLL₈ T hstand β hβ hs0 hT
  -- the stopped scale: `β ∈ [1/2, 2]`, `λ ≤ e⁻¹` and `χ ≥ λ^(-60)`
  obtain ⟨-, hw2, hw3⟩ := hwin L hLL₆ T hH
  have hS0 : Ct / Real.exp (-1) ≤ entryS0 L := hL₇ L hLL₇
  have hS00 : 0 ≤ entryS0 L := le_trans (by positivity) hS0
  obtain ⟨hβh, hβ2, htime, -⟩ := hw3 β hβ (by linarith) hT
  have hβ0 : 0 < (β : ℝ) := by linarith
  have hd : 0 < flowLambda L β :=
    flowLambda_pos hL1 hβ0 (by rwa [ENNReal.ofReal_coe_nnreal])
  have hde : flowLambda L β ≤ Real.exp (-1) := by
    have h1 : Ct / Real.exp (-1) ≤ Ct / flowLambda L β := hS0.trans (hs0.trans htime)
    rwa [div_le_div_iff_of_pos_left hCt (Real.exp_pos _) hd] at h1
  have hd1 : flowLambda L β ≤ 1 := hde.trans (by
    rw [Real.exp_le_one_iff]; norm_num)
  have hℓ : 1 ≤ Real.log (1 / flowLambda L β) := by
    rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ hd]
    calc Real.exp 1 * flowLambda L β ≤ Real.exp 1 * Real.exp (-1) :=
          mul_le_mul_of_nonneg_left hde (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add]; norm_num
  have hχ0 : 0 < chiReal L β := Auxiliary2525.chiReal_pos' hβ
  have hχd : flowLambda L β ^ (-60 : ℝ) ≤ chiReal L β := by
    obtain ⟨βs, -, hβs, hts⟩ := ((hw2 β hβ hs0 hT).2.2.2.2)
    have h1 : 60 * Real.log (1 / flowLambda L β) ≤ flowTime L β := by
      have : 0 ≤ flowTime L βs := le_trans (by linarith) hβs
      linarith
    rw [← Real.log_le_log_iff (by positivity) hχ0, Real.log_rpow hd]
    have h2 : Real.log (1 / flowLambda L β) = -Real.log (flowLambda L β) := by
      rw [one_div, Real.log_inv]
    have h3 : flowTime L β = Real.log (chiReal L β) := rfl
    linarith
  have hξ : 0 < corrLength L β := Auxiliary92.corrLength_pos hL1 hβ0 hβ
  exact Auxiliary2568.core (by omega) hβ hε'0 hε'1 hε'ε hρd hP' hd hd1 hℓ hξ hχd hβ2
    hCX.le hCLF.le hCp.le hCT.le hC₀.le hC₁.le hCPS hμ3 hW hφi hφ
    (fun g hg => htr L hLL₅ T hH β hβ hs0 hT g hg) q₀ q₁ hqx hq₀n hq₁n B hBχ
    (fun y hy => ⟨(hBw y hy).1, (hBw y hy).2.1⟩) _ _ _ _ _ _
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) (fun _ => rfl) (fun _ _ _ _ => rfl)
    (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl) err herr
    (fun U u v y hy => ⟨(hb U u v y hy).1, (hb U u v y hy).2.2.1⟩) hdec hE herrTot
    (P' + 24) _ rfl le_rfl

end Z6
