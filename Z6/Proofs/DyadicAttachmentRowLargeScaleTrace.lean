module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.EntryStanding
import Z6.Proofs.DyadicAttachmentRowLargeScaleTraceAux

/-!
# Large-scale dyadic attachment trace

The row-mass input pays for the low part of the deleted source majorant. The high part uses marked
Fourier interpolation. The stopped window controls lengths and the integrating factor, and the
scale exponent gives the lower bound on G used to absorb the interpolation remainder.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
open Auxiliary358

set_option linter.unusedVariables false in
/-- The O(ς) perturbations, logarithms and arbitrarily small exploration losses are expressed by a
fixed ε loss. The exceptional contribution is absorbed at an arbitrarily high power using the
positive-source estimate. H1 and H2 supply the early energy and Fourier inputs.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem dyadic_attachment_row_large_scale_trace_of_inputs
    (h_dyadic_attachment_row_mass : ∀ (ε : ℝ) (hε : 0 < ε) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        let x₀ := flowLambda L β ^ (48 : ℝ) * x
        ∀ B : ℝ → ℝ≥0, B x = β → ContinuousOn B (Set.Icc x₀ x) →
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
          entryS0 L / 2 ≤ flowTime L (B y)) →
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
            (twoPointOff L (B y) U u v).toReal
          let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
          let H := fun y => Real.log (1 / flowLambda L (B y))
          let a := fun U u v y => if τ U u v y = 0 then 0
            else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
          let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
          let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ∀ z ∈ Set.Icc x₀ x, ∀ l ∈ Set.Icc (max x₀ (z / 2)) z,
        let u := z / x
        let s := fun (A : Finset (Fin 6 → ℤ)) (v : (Fin 6 → ℤ)) =>
          ∑' i : {i : (Fin 6 → ℤ) // i ∉ A}, ENNReal.ofReal (attachWeight L A i) *
            ENNReal.ofReal (∫ y in l..z, E A i v y * b A i v y)
        volumeBiased L β (finLift fun A => ∑' v, s A v) ≤
          ENNReal.ofReal (C * flowLambda L β ^ (-ε) * flowG L β * z * zetaReal L β))
    (h_marked_row_fourier_interpolation : ∀ (ε : ℝ) (hε : 0 < ε) (hεsmall : ε < 1 / 10) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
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
      ∀ k : (Fin 6 → ℤ) → ℝ, Summable (fun x => |k x|) → Summable (fun x => k x ^ 2) →
        let m := ∑' x, |k x|
        let N := (scaledNorm L β 2 k).toReal
        let f := fun θ : UnitAddTorus (Fin 6) =>
          (markedKernelHat L β θ).re * ‖(∑' x : Fin 6 → ℤ, ((k x : ℝ) : ℂ) • mFourier x θ)‖ ^ 2
        Integrable f (nuMeasure L β) ∧
        (∫ θ, f θ ∂nuMeasure L β) ≤ C * m ^ ((4 - ε) / 3) * N ^ ((2 + ε) / 3) +
          C * flowLambda L β ^ (3 / 5 - ε) * N ^ 2)
    (h_dyadic_deleted_source_block_bounds : ∀ (W : ℝ) (hW : 0 < W) (P : ℝ) (hP : 0 < P) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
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
              (∫ y in l..z, E U u v y * good y) ≤ k (v - u)))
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
    (h_scale_exponent_lower_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hδ : δ ≤ 1e-8),
      ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
          c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt)
    (ε : ℝ) (hε : 0 < ε) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
      let x₀ := flowLambda L β ^ (48 : ℝ) * x
      ∀ B : ℝ → ℝ≥0, B x = β → ContinuousOn B (Set.Icc x₀ x) →
      (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y ∧
        entryS0 L / 2 ≤ flowTime L (B y)) →
      let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := fun y => Real.log (1 / flowLambda L (B y))
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H y ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
      ∀ z ∈ Set.Icc x₀ x, ∀ l ∈ Set.Icc (max x₀ (z / 2)) z,
      let u := z / x
      let s := fun (A : Finset (Fin 6 → ℤ)) (v : (Fin 6 → ℤ)) =>
        ∑' i : {i : (Fin 6 → ℤ) // i ∉ A}, ENNReal.ofReal (attachWeight L A i) *
          ENNReal.ofReal (∫ y in l..z, E A i v y * b A i v y)
      flowG L β ≤ u →
      let t := ENNReal.ofReal (corrLength L β ^ 6 / (flowG L β ^ 2 * x ^ 2 * zetaReal L β)) *
        volumeBiased L β (finLift fun A =>
          (A.card : ℝ≥0∞)⁻¹ * ∑' v, s A v ^ 2)
      let height := max 1 (u / Real.sqrt (flowG L β))
      t ≤ ENNReal.ofReal (C * flowLambda L β ^ (-ε) *
        (flowG L β ^ (-3 / 2 : ℝ) + (flowG L β)⁻¹ ^ 2 *
          (u * height ^ (-4 / 3 : ℝ) + flowLambda L β ^ (3 / 5 : ℝ) * u⁻¹))) ∧
      t ≤ ENNReal.ofReal (C * flowG L β ^ (-3 / 2 : ℝ) *
        (flowLambda L β ^ (-ε) + flowLambda L β ^ (3 / 5 - 3 * (2 / 7 + 8 * δ) / 2 - ε))) := by
  let η := min (ε/6) (1/20)
  have hη : 0 < η := by unfold η; positivity
  have hη1 : η < 1/10 := lt_of_le_of_lt (min_le_right _ _) (by norm_num)
  have hη2 : 6*η ≤ ε := by linarith [show η ≤ ε/6 from min_le_left _ _]
  obtain ⟨tm,htm,hm⟩ := h_dyadic_attachment_row_mass η hη Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨tf,htf,hf⟩ := h_marked_row_fourier_interpolation η hη hη1 Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨ts,hts,hs⟩ := h_dyadic_deleted_source_block_bounds 48 (by norm_num) 7 (by norm_num)
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min tm (min tf ts), lt_min htm (lt_min htf hts), ?_⟩
  intro τe hτ hτ' Klook po co mo to' Re ae rr rt rc CI Cweak Cop Cp Cm' Cf'
    cutC pairC tailC pivC srcC trC splitC envC
  obtain ⟨ht1,ht⟩ := le_min_iff.mp hτ'
  obtain ⟨ht2,ht3⟩ := le_min_iff.mp ht
  obtain ⟨Cm,_,Lm,hm⟩ := hm τe hτ ht1 Klook po co mo to' Re ae rr rt rc CI Cweak Cop Cp Cm'
    Cf' cutC pairC tailC pivC srcC trC splitC envC
  obtain ⟨Cf,_,Lf,hf⟩ := hf τe hτ ht2 Klook po co mo to' Re ae rr rt rc CI Cweak Cop Cp Cm'
    Cf' cutC pairC tailC pivC srcC trC splitC envC
  obtain ⟨Cs,hCs,Ls,hs⟩ := hs τe hτ ht3 Klook po co mo to' Re ae rr rt rc CI Cweak Cop Cp Cm'
    Cf' cutC pairC tailC pivC srcC trC splitC envC
  obtain ⟨_,_,Ct,_,Cw,_,_,_,Lw,hw⟩ := h_stopped_scale_window 48 1 (by norm_num) zero_lt_one
    δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c,hc,Lg,hg⟩ := h_scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀1 hδ
  have hθ : 2/7 + 8*δ < 1/3 := by linarith
  obtain ⟨La,ha⟩ := small hη hθ hc Ct Cw Cm Cf Cs
  refine ⟨518, by norm_num, Lm+Lf+Ls+Lw+Lg+La+1, ?_⟩
  intro L hL T hst β hβ htime hT
  have hL1 : 1 ≤ L := by omega
  specialize hm L (by omega) T hst β hβ htime hT
  specialize hf L (by omega) T hst β hβ htime hT
  specialize hs L (by omega) T hst β hβ htime hT
  specialize hw L (by omega) T hst.1
  specialize hg L (by omega) T hst.1 β hβ htime hT
  have ht0 : entryS0 L/2 ≤ flowTime L β :=
    le_trans (half_le_self (sq_nonneg (entryR L))) htime
  have hwβ := hw.2.2 β hβ ht0 hT
  have hwin := (hw.2.1 β hβ htime hT).2.2.2.1
  let d := flowLambda L β
  let g := flowG L β
  have hd : 0 < d := flowLambda_pos hL1 (by linarith [hwβ.1]) (by rwa [ENNReal.ofReal_coe_nnreal])
  obtain ⟨hd8,hdE,hcw,hcm,hcf,hcs,hcp,hcg⟩ :=
    ha L (by omega) d hd (htime.trans hwβ.2.2.1)
  have hd1 : d ≤ 1 := by linarith
  have hdg : d ≤ g := by
    refine le_trans ?_ (hcg.trans hg)
    simpa using Real.rpow_le_rpow_of_exponent_ge hd hd1 (show (1:ℝ)/3 ≤ 1 by norm_num)
  have hg0 := hd.trans_le hdg
  have hx : 0 < chiReal L β := Auxiliary214.chiReal_pos' hβ
  have hR : 0 < corrLength L β ^ 6 := length_pos hd
  intro x x₀ B hBx hBc hB τ σ H a b E z hz l hl u s hu t height
  have hu0 := hg0.trans_le hu
  have hux : u*x = z := div_mul_cancel₀ _ hx.ne'
  have hu1 : u ≤ 1 := (div_le_one hx).mpr hz.2
  have hzx : z ≤ x := hz.2
  have hz0 : 0 < z := hux ▸ mul_pos hu0 hx
  have hl0 : 0 ≤ l := (half_pos hz0).le.trans ((le_max_right _ _).trans hl.1)
  have hli : x₀ ≤ l := (le_max_left _ _).trans hl.1
  have hmass := hm B hBx hBc hB z hz l hl
  obtain ⟨B',hBx',_,hB',err,herr,hb,hk⟩ := hs
  obtain ⟨k,hk0,hkn,hblock⟩ := hk z hz
  specialize hblock l hl
  have hEq (y : ℝ) (hy : y ∈ Set.Icc x₀ x) : B y = B' y :=
    inverse_unique hL1 hβ (hB y hy).1 (hB' y hy).1
      ((hB y hy).2.1.trans (hB' y hy).2.1.symm)
  have hwindow (y : ℝ) (hy : y ∈ Set.Icc x₀ x) :
      0 < flowLambda L (B' y) ∧ flowLambda L (B' y) ≤ 2*d ∧
      (y/x)^3 * corrLength L β ^ 6 / 8 ≤ corrLength L (B' y) ^ 6 := by
    obtain ⟨hby,hyχ,hyt⟩ := hB' y hy
    have hsub : (B' y : ℝ≥0∞) < criticalIntensity L :=
      lt_of_le_of_lt (by exact_mod_cast hby) hβ
    have hy0 := Auxiliary214.chiReal_pos' hsub
    have hT' : flowTime L (B' y) ≤ T := by
      refine le_trans ?_ hT
      exact Real.log_le_log hy0 (hyχ.trans_le hy.2)
    have hby0 : 0 < (B' y : ℝ) := by linarith [(hw.2.2 _ hsub hyt hT').1]
    refine ⟨flowLambda_pos hL1 hby0 (by rwa [ENNReal.ofReal_coe_nnreal]), ?_⟩
    have hww := length_window hd hx hy0 hR (fun ht => by
      have h := hwin _ hby ht
      exact ⟨h.1, h.2.2.1.trans hcw⟩) (hyχ.symm ▸ hy.1)
    rw [hyχ] at hww
    exact hww
  apply finish hd hd1 hη2 hg0 hu0
  refine combine hL1 hβ hx hd hd1 (hcg.trans hg) hu hu1 hη hη1 hcf hR
    (hwindow z hz).2.2 hk0 ?_ ?_ hf ?_
  · refine hkn.trans (ENNReal.ofReal_le_ofReal ?_)
    beta_reduce
    rw [hBx', mul_assoc (d^(-η)), hux]
    exact mul_le_mul_of_nonneg_right hcs hz0.le
  · refine hmass.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hux, sq]
    have hZ := Auxiliary214.zetaReal_pos' hβ
    gcongr
  · intro cutoff j hj A
    let τ' := fun (i v : Auxiliary214.Site) y => (twoPointOff L (B' y) A i v).toReal
    let σ' := fun (i v : Auxiliary214.Site) y => sigmaOff L (B' y) A i v
    let H' := fun y => Real.log (1 / flowLambda L (B' y))
    let a' := fun i v y => if τ' i v y = 0 then 0
      else min ((H' y ^ 2)⁻¹) (y * σ' i v y / τ' i v y)
    let b' := fun i v y => σ' i v y - a' i v y * τ' i v y / y
    let E' := fun i v y => Real.exp (∫ w in y..x, a' i v w / w)
    let major := fun i v y => Cs * H' y ^ 4 * markedKernel L (B' y) (v-i)
    let F := fun (i : {i : Auxiliary214.Site // i ∉ A}) v y => E' i v y * b' i v y
    let G := fun (i : {i : Auxiliary214.Site // i ∉ A}) v y =>
      E' i v y * (b' i v y * (major i v y / (major i v y + err A i y v)))
    have hsub (y : ℝ) (hy : y ∈ Set.Icc l z) : y ∈ Set.Icc x₀ x :=
      ⟨hli.trans hy.1, hy.2.trans hzx⟩
    have heqa (i v : Auxiliary214.Site) (y) (hy : y ∈ Set.Icc x₀ x) : a A i v y = a' i v y := by
      simp only [a, τ, σ, H, a', τ', σ', H', hEq y hy]
    have heqs (v) : s A v =
        ∑' i, ENNReal.ofReal (attachWeight L A i.val) * ENNReal.ofReal (∫ y in l..z, F i v y) := by
      refine tsum_congr fun i => congrArg (ENNReal.ofReal (attachWeight L A i.val) * ·)
        (congrArg ENNReal.ofReal (intervalIntegral.integral_congr ?_))
      rw [Set.uIcc_of_le hl.2]
      intro y hy
      have hyy := hsub y hy
      have heqb : b A i v y = b' i v y := by
        simp only [b, b', heqa i v y hyy, τ, τ', σ, σ', hEq y hyy]
      have heqe : E A i v y = E' i v y := by
        apply congrArg Real.exp
        apply intervalIntegral.integral_congr
        rw [Set.uIcc_of_le hyy.2]
        intro w hw
        exact congrArg (· / w) (heqa i v w ⟨hyy.1.trans hw.1, hw.2⟩)
      exact congrArg₂ (· * ·) heqe heqb
    simp_rw [heqs]
    refine split_row hL1 hl0 hl.2 hzx hd hR A j F G ?_ ?_
    · intro i v
      have hh := hblock A i v
      exact ⟨hh.1,hh.2.1,hh.2.2.2.2.2.trans (hj _)⟩
    intro i y hy
    have hyy := hsub y hy
    obtain ⟨hp,hLam,hr⟩ := hwindow y hyy
    have hy2 : u*x/2 ≤ y := by rw [hux]; exact ((le_max_right _ _).trans hl.1).trans hy.1
    obtain ⟨hyx,hRy⟩ := block_scale hx hd hd8 (hdg.trans hu) hy2 hR hr
    obtain ⟨hr0,hrb⟩ := herr A i y hyy
    have her : scaledNorm L (B' y) 2 (err A i y) ≤ ENNReal.ofReal (d^6) := by
      refine hrb.trans (ENNReal.ofReal_le_ofReal (le_trans ?_ hcp))
      rw [show (7:ℝ) = ↑(7:ℕ) by norm_num, Real.rpow_natCast]
      gcongr
    apply bad_sum hd hR hRy her
    intro v
    have hE : E' i v y ≤ (d^2)⁻¹ := by
      apply exp_control hd hx hyx hyy.2
      intro w hw'
      obtain ⟨hp',hLam',_⟩ := hwindow w ⟨hyy.1.trans hw'.1, hw'.2⟩
      have hH : 1 ≤ H' w := by
        rw [show H' w = -Real.log (flowLambda L (B' w)) by unfold H'; rw [one_div, Real.log_inv]]
        linarith only [(Real.log_le_iff_le_exp hp').mpr (hLam'.trans hdE)]
      unfold a'
      split
      · exact zero_le_one
      · exact le_trans (min_le_left _ _) (inv_le_one_of_one_le₀ (one_le_pow₀ hH))
    have hm0 : 0 ≤ major i v y := mul_nonneg (mul_nonneg hCs.le (by positivity))
      (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    have hpv := hb A i v y hyy
    exact (bad_point hpv.1 hm0 (hr0 v) hpv.2.2.1 (Real.exp_pos _).le).trans
      (mul_le_mul_of_nonneg_right hE (hr0 v))

end Z6
