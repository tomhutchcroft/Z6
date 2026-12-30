module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.SquareDiagram
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.RankOnePathDeficitLossIdentities

/-! # Stopped one-loop scalar forcing bounds -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate RealInnerProductSpace

namespace Z6

private theorem aux30_entryPower_small {c₀ c B ε : ℝ} (hc : 0 < c) (hB : 0 ≤ B) (hε : 0 < ε) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ d : ℝ, 0 < d → d ≤ c₀⁻¹ * entryJ L →
      B * d ^ (1 + c) ≤ (ε / 2) * d := by
  have hj : Tendsto entryJ atTop (𝓝 0) := Auxiliary521.tendsto_entryJ.mono_right nhdsWithin_le_nhds
  have hscaled : Tendsto (fun L => c₀⁻¹ * entryJ L) atTop (𝓝 0) := by
    simpa only [mul_zero] using hj.const_mul c₀⁻¹
  have hpow : Tendsto (fun x : ℝ => x ^ c) (𝓝 0) (𝓝 0) := by
    simpa only [Real.zero_rpow hc.ne'] using (Real.continuous_rpow_const hc.le).tendsto 0
  have hlimit : Tendsto (fun L => B * (c₀⁻¹ * entryJ L) ^ c) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, mul_zero] using (hpow.comp hscaled).const_mul B
  obtain ⟨L₀, hlarge⟩ := eventually_atTop.mp (hlimit.eventually (gt_mem_nhds (half_pos hε)))
  refine ⟨L₀, fun L hL d hd hdupper => ?_⟩
  have h := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd.le hdupper hc.le) hB
  rw [add_comm (1 : ℝ) c, Real.rpow_add hd, Real.rpow_one, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.trans (hlarge L hL).le) hd.le

private theorem aux30_scalarForcing_bound {f e x D lam k ε : ℝ}
    (hlam : 0 < lam) (hf : f = e - x / D) (he : |e| ≤ (ε / 2) * lam)
    (hx : |x / (D * lam) - k| < ε / 2) :
    |f + k * lam| < ε * lam := by
  have hscale : x / (D * lam) * lam = x / D := by
    rw [div_mul_eq_div_div, div_mul_cancel₀ _ hlam.ne']
  have hrew : f + k * lam = e - (x / (D * lam) - k) * lam := by
    rw [hf, sub_mul, hscale]
    ring
  rw [hrew]
  calc
    _ ≤ |e| + |(x / (D * lam) - k) * lam| := abs_sub _ _
    _ < (ε / 2) * lam + (ε / 2) * lam := by
      rw [abs_mul, abs_of_pos hlam]
      exact add_lt_add_of_le_of_lt he (mul_lt_mul_of_pos_right hx hlam)
    _ = ε * lam := by ring

private theorem aux30_variance_nonneg (L : ℕ) (β : ℝ≥0) (f : Finset (Fin 6 → ℤ) → ℝ) :
    0 ≤ secondBiasedVar L β f := by
  unfold secondBiasedVar secondBiasedMean clusterAverageReal
  refine div_nonneg (integral_nonneg fun ω =>
    div_nonneg (mul_nonneg (pow_nonneg ENNReal.toReal_nonneg _) ?_) ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg
  unfold finLift
  split_ifs
  · exact sq_nonneg _
  · exact le_rfl

set_option linter.unusedVariables false in
theorem stopped_one_loop_scalar_forcing_bounds_of_inputs
    (h_stopped_one_loop_loss_coefficient_bounds :
      ∀ (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
        (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∀ ε > (0 : ℝ), ∃ N : ℕ, 2701 ≤ N ∧ Odd N ∧
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let U := cycleUnitU L β 2
          let ζ := zetaReal L β
          let P := (lossP L β).toReal
          let Q := lossQ L β
          let P₂ := (lossP2 L β).toReal
          let A := markedPathDeficit L β 1 0
          let H₂ := secondMomentPathDeficit L β 1
          let r₂ := fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z
          lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧ Summable r₂ ∧
          ContDiffAt ℝ 2 (phasedCycleSum L β 2 1) 0 ∧
          ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0 ∧
          |P / U - 1| + |Q / U - 1| + |P₂ / (U * ζ) - 3 / 2| +
            |A / (U * ζ) - 1 / 4| + |H₂ / (U * ζ) - 3 / 2| < ε ∧
          |spatialCycleCoeff L β 2 1 - 11 / 5| + |spatialPathDeficitCoeff L β 1 - 43 / 20| < ε ∧
          |(P + 2 * Q) / U - 3| < ε ∧
          |(3 * P₂ + 6 * (A + H₂)) / (U * ζ) - 15| < ε ∧
          |(∑' z, r₂ z) / (U * xiSqReal L β) - 13 / 2| < ε)
    (h_exact_forcing_identities :
      ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      (DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
        lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
        Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
          ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
        gRate L β = 2 * (eta1 L β).toReal -
          ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3)) ∧
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        lossP2 L β < ⊤ ∧
        Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
            boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
          (percolationMeasure L β) ∧
        derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
            2 / 3 * vRate L β ^ 2 =
          6 * secondBiasedVar L β (attachRate L β 1) +
            6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
            (3 * (lossP2 L β).toReal +
                6 * clusterAverageReal L β (finLift fun A => (A.card : ℝ) *
                  boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)) /
              (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β)) ∧
      ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        Integrable (fun ω => finLift (fun A =>
            ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
            ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) ∧
        derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β =
          (4 * clusterAverageReal L β (finLift fun A =>
                ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                    ((attachSecondMoment L β A).toReal -
                      flowG L β * chiReal L β * clusterInertia A) -
                  ‖attachFirstMoment L β A‖ ^ 2) -
              ∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
            (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β)))
    (h_stopped_attachment_and_fourier_concentration :
      ∀ (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ),
        0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
      ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ c > (0 : ℝ), c = ((1 / 250 : ℝ) / 8) / 32 ∧
      ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          EntryStrictVariance Ce L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let lam := flowLambda L β
            let D₁ := attachRate L β 1
            let D₂ := attachRate L β 2
            let mean₁ := secondBiasedMean L β D₁
            let n₁ := fun A => D₁ A - volumeBiasedReal L β (finLift D₁)
            let n₂ := fun A => D₂ A - volumeBiasedReal L β (finLift D₂)
            let root (ω : Bond → Bool) := cluster ω (0 : Fin 6 → ℤ)
            let b (f : Finset (Fin 6 → ℤ) → ℝ) := fun ω =>
              ((root ω).encard : ℝ≥0∞).toReal ^ 2 * finLift f (root ω)
            let p (f : Finset (Fin 6 → ℤ) → ℝ) := fun ω =>
              ((root ω).encard : ℝ≥0∞).toReal * finLift f (root ω)
            (eta1 L β + eta2 L β + (⨆ θ : UnitAddTorus (Fin 6), markVariance L β θ) ≤
              ENNReal.ofReal (C * lam ^ (1 + c))) ∧
            Integrable (b D₁) (percolationMeasure L β) ∧
            Integrable (b (fun A => (D₁ A - mean₁) ^ 2)) (percolationMeasure L β) ∧
            Integrable (p D₁) (percolationMeasure L β) ∧ Integrable (p D₂) (percolationMeasure L β) ∧
            Integrable (p (fun A => n₁ A * n₂ A)) (percolationMeasure L β) ∧
            secondBiasedVar L β D₁ + |vbCov L β D₁ D₂| ≤ C * lam ^ (1 + c))
    (h_spatial_forcing_from_mark_concentration :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
        (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          EntryStrictVariance Ce L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let lam := flowLambda L β
            let c : ℝ := ((1 / 250 : ℝ) / 8) / 32
            let f := finLift (fun A =>
              ((attachMoment L β A 1).toReal - G * χ * A.card) *
                ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
                ‖attachFirstMoment L β A‖ ^ 2)
            (∀ A : Finset Site, attachSecondMoment L β A < ⊤ ∧
              Summable (fun z => (attachMeasure L β A z).toReal • (latticeEuclid z - clusterCentre A))) ∧
            Integrable (fun ω => f (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
              (percolationMeasure L β) ∧
            |clusterAverageReal L β f / (G ^ 2 * χ ^ 3 * xiSqReal L β)| ≤ C * lam ^ (1 + c))
    (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ M c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, 2701 ≤ N ∧ Odd N ∧
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
      EntryStrictVariance Cvar L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        let V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
        let S := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β + 3 * lam| < ε * lam ∧
        |V + 15 * lam| < ε * lam ∧
        |S + (13 / 2) * lam| < ε * lam := by
  intro ε hε
  obtain ⟨N, hN, hNodd, τloss, hτloss, hloss⟩ :=
    h_stopped_one_loop_loss_coefficient_bounds Cboundary hCboundary Cb CopAbs δ M c₀ K K'
      hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth (ε / 2) (half_pos hε)
  obtain ⟨c, hc, hc_eq, hconc⟩ :=
    h_stopped_attachment_and_fourier_concentration δ c₀ Cvar K K' hc₀ hc₀₁ hδ
      Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τconc, hτconc, hconc⟩ := hconc M
  obtain ⟨τspace, hτspace, hspace⟩ :=
    h_spatial_forcing_from_mark_concentration Cb CopAbs δ M c₀ Cvar K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨N, hN, hNodd, min τloss (min τconc τspace), lt_min hτloss (lt_min hτconc hτspace), ?_⟩
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hprofile γ ce Ce hγ hce hCe
  obtain ⟨hτl, hτcs⟩ := le_min_iff.mp hτe₀
  obtain ⟨hτc, hτs⟩ := le_min_iff.mp hτcs
  obtain ⟨Lloss, hloss⟩ :=
    hloss τe hτe hτl Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
      Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
      rowTraceConst rowSplitConst rowEnvelopeConst hprofile γ ce Ce hγ hce hCe
  obtain ⟨C, hC, Lconc, hconc⟩ :=
    hconc τe hτe hτc Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
      Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
      rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cspace, hCspace, Lspace, hspace⟩ :=
    hspace τe hτe hτs Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
      Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
      rowTraceConst rowSplitConst rowEnvelopeConst
  -- A single threshold makes all three concentration errors at most (ε / 2) * lam.
  obtain ⟨Lpower, hpower⟩ := aux30_entryPower_small (c₀ := c₀) (B := 6 * C + 4 * Cspace)
    hc (by positivity) hε
  refine ⟨max (max 1 Lloss) (max Lconc (max Lspace Lpower)), ?_⟩
  intro L hL T hstanding hrank hstrict β hβ hs0 hsT lam G χ m₂ s₂ V S
  have hL₁ : 1 ≤ L := by omega
  have hhistory : EntryHistory L δ M c₀ K K' T := hstanding.1
  obtain ⟨hβhalf, hlamBound⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hhistory hβ hs0 hsT
  have hβ0 : 0 < β := NNReal.coe_pos.mp (by linarith only [hβhalf])
  have hlam : 0 < lam := flowLambda_pos hL₁ (NNReal.coe_pos.mpr hβ0) (by simpa using hβ)
  have hsmall := hpower L (by omega) lam hlam hlamBound
  obtain ⟨_, _, _, _, _, _, _, hGloss, hVloss, hSloss⟩ :=
    hloss L (by omega) T hstanding hrank β hβ hs0 hsT
  obtain ⟨⟨_, _, _, _, hg⟩, ⟨hm, hm', _, _, hV⟩, hs, hs', _, _, hS⟩ :=
    h_exact_forcing_identities L hL₁ β hβ0 hβ
  obtain ⟨hEta, _, _, _, _, _, hVar⟩ := hconc L (by omega) T hstanding hstrict β hβ hs0 hsT
  obtain ⟨_, _, hSpace⟩ := hspace L (by omega) T hstanding hstrict β hβ hs0 hsT
  obtain ⟨_, _, _, _, _, _, hVolDef, _, _⟩ := rank_one_path_deficit_loss_identities L β hβ 0

  have hpow_nonneg : 0 ≤ lam ^ (1 + c) := Real.rpow_nonneg hlam.le _
  have hEtaReal : (eta1 L β).toReal ≤ C * lam ^ (1 + c) := by
    exact ENNReal.toReal_le_of_le_ofReal (mul_nonneg hC.le hpow_nonneg)
      ((le_self_add.trans le_self_add).trans hEta)
  have hGerr : |2 * (eta1 L β).toReal| ≤ (ε / 2) * lam := by
    rw [abs_of_nonneg (mul_nonneg (by norm_num) ENNReal.toReal_nonneg)]
    calc
      _ ≤ 2 * (C * lam ^ (1 + c)) := mul_le_mul_of_nonneg_left hEtaReal (by norm_num)
      _ ≤ (6 * C + 4 * Cspace) * lam ^ (1 + c) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [hC, hCspace]) hpow_nonneg
      _ ≤ _ := hsmall
  have hVerr :
      |6 * secondBiasedVar L β (attachRate L β 1) +
        6 * vbCov L β (attachRate L β 1) (attachRate L β 2)| ≤ (ε / 2) * lam := by
    rw [← mul_add, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    calc
      _ ≤ 6 * (secondBiasedVar L β (attachRate L β 1) +
        |vbCov L β (attachRate L β 1) (attachRate L β 2)|) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        exact (abs_add_le _ _).trans_eq (by rw [abs_of_nonneg (aux30_variance_nonneg L β _)])
      _ ≤ 6 * (C * lam ^ (1 + c)) := mul_le_mul_of_nonneg_left hVar (by norm_num)
      _ ≤ (6 * C + 4 * Cspace) * lam ^ (1 + c) := by
        rw [← mul_assoc]
        exact mul_le_mul_of_nonneg_right (by linarith only [hCspace]) hpow_nonneg
      _ ≤ _ := hsmall
  rw [hVolDef] at hV
  rw [sub_div, mul_div_assoc] at hS
  rw [← hc_eq] at hSpace
  rw [cycleUnitU_two] at hGloss
  rw [cycleUnitU_two, mul_right_comm (flowG L β ^ 2 * chiReal L β ^ 3)] at hVloss hSloss
  refine ⟨hm, hm', hs, hs', aux30_scalarForcing_bound hlam hg hGerr hGloss,
    aux30_scalarForcing_bound hlam hV hVerr hVloss, aux30_scalarForcing_bound hlam hS ?_ hSloss⟩
  rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 4)]
  calc
    _ ≤ 4 * (Cspace * lam ^ (1 + c)) := mul_le_mul_of_nonneg_left hSpace (by norm_num)
    _ ≤ (6 * C + 4 * Cspace) * lam ^ (1 + c) := by
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (by linarith only [hC]) hpow_nonneg
    _ ≤ _ := hsmall

end Z6
end
