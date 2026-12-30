module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Sec7
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.SquareDiagram
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Strict variance and volume concentration on the stopped interval

The concentration estimate supplies both variance bounds and all integrability clauses. The entry
history in the standing assumptions already gives uniform smallness of the coupling, so the
first-exit and strict-start premises need no further specialization.
-/

public section

open Filter MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Classical
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped NNReal ENNReal Topology ComplexConjugate
open Classical

namespace Z6

/-- Choose the range cutoff so that the extra power absorbs the concentration constant
throughout the stopped interval. -/
private theorem strict_power_on_stopped_history {c₀ C c : ℝ}
    (hc₀ : 0 < c₀) (hC : 0 < C) (hc : 0 < c) :
    ∃ N : ℕ, ∀ L ≥ N, 1 ≤ L → ∀ {δ M : ℝ} {K K' : ℕ → ℝ} {T : ℝ},
      EntryHistory L δ M c₀ K K' T → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ENNReal.ofReal (C * flowLambda L β ^ (1 + c)) < ENNReal.ofReal (flowLambda L β) := by
  have hhalf : 0 < (1 / 2 : ℝ) / C := by positivity
  obtain ⟨N, hN⟩ := Auxiliary269.exists_entryJ_small hc₀ (Real.rpow_pos_of_pos hhalf c⁻¹)
  refine ⟨N, ?_⟩
  intro L hLN hL δ M K K' T hist β hβ hs ht
  obtain ⟨hb, hupper⟩ := Auxiliary269.lambda_le_of_stopped hL hist hβ hs ht
  have hpos : 0 < flowLambda L β :=
    flowLambda_pos hL (by linarith only [hb]) (by simpa using hβ)
  have hpow := Real.rpow_le_rpow hpos.le (hupper.trans (hN L hLN hL)) hc.le
  rw [Real.rpow_inv_rpow hhalf.le hc.ne'] at hpow
  have hsmall : C * flowLambda L β ^ c ≤ 1 / 2 := by
    rw [mul_comm]
    exact (le_div_iff₀ hC).mp hpow
  rw [ENNReal.ofReal_lt_ofReal_iff hpos, Real.rpow_add hpos, Real.rpow_one,
    mul_left_comm C]
  exact mul_lt_of_lt_one_right hpos (hsmall.trans_lt (by norm_num))

set_option linter.unusedVariables false in
/-- Conditional on concentration, the closed interval at a possible first exit, and strict start with
entry history. -/
theorem continuation_strict_variance_and_volume_concentration_of_inputs_v2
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
    (h_continuation_closed_interval_at_possible_first_exit :
    ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar),
    let M := 4 * Bbar
    ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∀ rankFloor : ℕ,
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
    ∀ (momentOrder pivotalOrder h r N profileOrder : ℕ),
    1 ≤ profileOrder →
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cfixed > (0 : ℝ),
    ∃ Cvol Csp CpivMoment : ℝ, 0 < Cvol ∧ 0 < Csp ∧ 0 < CpivMoment ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ βT : ℝ≥0,
      (βT : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βT →
        let strict (β : ℝ≥0) : Prop :=
          let lam := flowLambda L β
          |gRate L β / lam + 3| < δ ∧ |vRate L β / lam + 6| < δ ∧
          |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| < δ ∧
          eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal lam ∧
          flowB L β < M
        (∀ β : ℝ≥0, β < βT → entryS0 L ≤ flowTime L β → strict β) →
        let T := flowTime L βT
        ClockStoppedBounds L δ M (entryS0 L) T ∧
        EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          flowTime L β ∈ Set.Icc (entryS0 L / 2) T →
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cvol) ∧
          (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
            twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Csp * corrLength L β ^ (2 * k)) ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ pivotalOrder → ∀ U : Finset (Fin 6 → ℤ), ∀ u : Fin 6 → ℤ,
            let A := (β : ℝ) * switchingFactor L β
            let z := volumeBiased L β (fun D =>
              ((D.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
            (∫⁻ ω, ∑' v : clusterOff U ω u,
                ENNReal.ofReal ((A * pivotalDist (closeAt U ω) u v) ^ j)
                ∂percolationMeasure L β) ≤
              ENNReal.ofReal (CpivMoment * zetaReal L β ^ ((j : ℝ) / 2)) *
                susceptibility L β * (1 + z) ^ (1 / 2 : ℝ)))
    (h_continuation_entry_history_and_strict_start :
    ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20),
    let M := 4 * Bbar
    Tendsto (fun L : ℕ => entryS0 L / Real.log (rangeCount L : ℝ)) atTop atTop ∧
    (∀ A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀,
      Real.exp (-(entryS0 L) / 4) ≤ entryJ L ^ A) ∧
    (∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
    ∃ K K' : ℕ → ℝ,
    ∀ (ε ς τ W P wide : ℝ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
    ∀ rankFloor : ℕ,
    ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
    ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
    ∀ (momentOrder h r N profileOrder : ℕ),
    ∀ Klook : ℝ, 0 ≤ Klook →
    ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
      0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
    ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
      radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
    ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
    ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
    ∃ Cfixed > (0 : ℝ),
    ∃ Ccoarse Cmom : ℝ, 0 < Ccoarse ∧ 0 < Cmom ∧
    ∀ η > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L (entryS0 L) ∧
      ProvisionalBounds L δ M (entryS0 L) (entryS0 L) ∧
      (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (flowTime L ((1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal)) (entryS0 L) →
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (Cb * entryR L) (entryS0 L) →
        let j := entryJ L
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ₂ := twoPoint L β ⋆ᵣ₊ twoPoint L β
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < entryQJ L ∧
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ η ∧
        c₀ * j ≤ flowLambda L β ∧ flowLambda L β ≤ c₀⁻¹ * j ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ Ccoarse * j ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Ccoarse * j ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (Ccoarse * j ^ 2 * entryR L ^ 2) ∧
        (∀ θ, 0 < 1 + chiReal L β * d θ ∧ phi L β θ ≤ Ccoarse / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ₂ ⋆ᵣ₊ τ₂)) z) ≤ ENNReal.ofReal (Ccoarse * j * chiReal L β) ∧
        (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) ∧
        ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
          volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
          twoPointMoment L β (2 * k) ≤ Cmom * corrLength L β ^ (2 * k)) ∧
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        flowTime L β ∈ Set.Icc (entryS0 L / 4) (entryS0 L) →
        let lam := flowLambda L β
        0 < lam ∧
        0 < entryQJ L ∧ |flowB L β - 1| ≤ η ∧
        |lam / (continuumC4 / entryQJ L ^ 3) - 1| ≤ η ∧
        DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        |gRate L β / lam + 3| + |vRate L β / lam + 6| + |uRate L β / lam + 1 / 2| +
          |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| ≤ δe / 4) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L →
        let lam := flowLambda L β
        c₀ * entryJ L ≤ lam ∧ lam ≤ c₀⁻¹ * entryJ L ∧ 0 < lam ∧
        |gRate L β / lam + 3| < δ ∧ |vRate L β / lam + 6| < δ ∧
        |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| < δ ∧
        |vRate L β + 6 * lam| + |uRate L β + lam / 2| ≤ (δe / 4) * lam ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal lam ∧
        flowB L β ≤ Bbar))
    (Cb CopAbs : ℝ) (δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
      EntryStrictVariance Cvar L →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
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
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * lam ^ (1 + c)) ∧
        ENNReal.ofReal (C * lam ^ (1 + c)) < ENNReal.ofReal lam ∧
        Integrable (b D₁) (percolationMeasure L β) ∧
        Integrable (b (fun A => (D₁ A - mean₁) ^ 2)) (percolationMeasure L β) ∧
        Integrable (p D₁) (percolationMeasure L β) ∧ Integrable (p D₂) (percolationMeasure L β) ∧
        Integrable (p (fun A => n₁ A * n₂ A)) (percolationMeasure L β) ∧
        secondBiasedVar L β D₁ + |vbCov L β D₁ D₂| ≤ C * lam ^ (1 + c) := by
  obtain ⟨c, hc, _, hM⟩ := h_stopped_attachment_and_fourier_concentration
    δ c₀ Cvar K K' hc₀ hc₀₁ hδ Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨c, hc, ?_⟩
  intro M_B
  obtain ⟨τe₀, hτe₀, hτ⟩ := hM (max 2 M_B)
  refine ⟨τe₀, hτe₀, ?_⟩
  intro τe hτe hle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨C, hC, L₀, hconc⟩ := hτ τe hτe hle Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨N, hstrict⟩ := strict_power_on_stopped_history hc₀ hC hc
  refine ⟨C, hC, max 1 (max L₀ N), le_max_left _ _, ?_⟩
  intro L hL T hstanding hvar _hclock β hβ hs ht
  obtain ⟨hL1, hL₀, hN⟩ := (max_le_iff.mp hL).imp_right max_le_iff.mp
  have h := hconc L hL₀ T hstanding hvar β hβ hs ht
  exact ⟨h.1, hstrict L hN hL1 hstanding.1 β hβ hs ht, h.2⟩

end Z6
