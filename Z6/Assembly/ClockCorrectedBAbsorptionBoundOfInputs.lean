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
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.ClockCorrectedBAbsorptionBound

public section

open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped BigOperators ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- Absorption combines clock_halving_block_discrepancy_bound,
clock_stopped_bridge_discrepancy_lower_bound and the corrected scalar forcings. -/
theorem clock_corrected_B_absorption_bound_of_inputs
    (h_clock_scalar_forcings_and_corrected_B :
      ∀ (R : ℕ) (hR : 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ) (Cboundary δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (γ : ℝ) (ce : ℝ) (Ce : ℝ), 0 < γ → 0 < ce → 0 < Ce →
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryStrictVariance Cvar L → EntryFixedRank Cboundary R (1 / 2) γ ce 1 Ce L →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∃ rg rv rB : ℝ≥0 → ℝ,
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
          let F_V := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) -
            12 - 6 * vRate L β - (2 / 3) * vRate L β ^ 2
          let lam := flowLambda L β
          let h := clockDiscrepancyH L β
          let d := clockDiscrepancyD L β
          volumeSecondMoment L β < ⊤ ∧ 0 < m₂ β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
          0 < lam ∧ DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
          (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
          DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
          gRate L β + 3 * lam = -2 * lam * h + rg β ∧
          F_V - 5 * gRate L β = -2 * lam * h - 6 * lam * d + rv β ∧
          |rg β| + |rv β| ≤ C * lam ^ (1 + c) ∧
          let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
          0 < flowB L β ∧ DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ Q (Set.Ici 0) β ∧
          timeDeriv L Q β = F_V - 5 * gRate L β - gRate L β * vRate L β - vRate L β ^ 2 / 3 ∧
          timeDeriv L Q β = -2 * lam * h - 6 * lam * d + rB β ∧
          rB β = rv β - gRate L β * vRate L β - vRate L β ^ 2 / 3) ∧
      (∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        IntervalIntegrable (fun b : ℝ => |rB b.toNNReal| * (flowG L b * chiReal L b))
          volume (βs : ℝ) (βt : ℝ) ∧
        (∫ b in (βs : ℝ)..(βt : ℝ), |rB b.toNNReal| * (flowG L b * chiReal L b)) ≤
          C * (flowLambda L βs ^ c + flowLambda L βs)))
    (h_clock_halving_block_discrepancy_bound :
      ∀ (δ c₀ Ce Cboundary Cb CopAbs : ℝ) (rankMax : ℕ) (K K' : ℕ → ℝ)
    (q : ℕ) (hq : IsClockCutOrder q) (hrank : clockMaxRank q ≤ rankMax)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∀ (M_B ε ς W P wide : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
    ∀ (γ ce Cfixed : ℝ), 0 < Cfixed →
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∀ (h r N : ℕ)
      (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∃ terms : List ClockErrorTerm, terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistoryFull δ (max 2 M_B) c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ (a : ℝ), 2 / 3 < a → a < 1 → ∀ mBase ≥ m₀, ∀ j : ℕ,
      ∀ β₀ βs βt : ℝ≥0, β₀ ≤ βs → βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L → flowTime L βt ≤ T - 1 →
        let level := (2 : ℝ) ^ (- (j : ℝ)) * flowLambda L β₀
        flowLambda L βs = level → level / 2 ≤ flowLambda L βt →
        let m : ℕ := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
        let s := flowTime L βs
        let t := flowTime L βt
        IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyH L b.toNNReal *
          (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
        IntervalIntegrable (fun b : ℝ => flowLambda L b * clockDiscrepancyD L b.toNNReal *
          (flowG L b * chiReal L b)) volume (βs : ℝ) (βt : ℝ) ∧
        |clockIntegralD L s t| ≤ C / (m : ℝ) * |clockIntegralH L s t| +
          (C * (Real.log 2 / 10) * (m : ℝ) ^ (-3 / 2 : ℝ) +
            clockAdmissibleError terms m level))
    (h_clock_filter_order_and_range_for_absorption :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (a c κ C C_a : ℝ) (ha : 2 / 3 < a) (ha₁ : a < 1)
    (hc : 0 < c) (hκ : 0 < κ) (hC : 0 < C) (hCa : 0 < C_a)
    (m₀ : ℕ) (terms : List ClockErrorTerm),
    ∀ η > (0 : ℝ), ∃ m₁ : ℕ, max 1 m₀ ≤ m₁ ∧ ∀ mBase ≥ m₁,
      let m (j : ℕ) := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
      (⨆ j, C / (m j : ℝ)) ≤ 1 / 6 ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
          let lamStar := flowLambda L β₀
          let error (j : ℕ) := clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * lamStar)
          Summable error ∧
          C * lamStar ^ κ + 6 * C_a * (Real.log 2 / 10) * (mBase : ℝ) ^ (-3 / 2 : ℝ) +
            6 * (∑' j, error j) + C * (lamStar ^ c + lamStar) ≤ η)
    (h_clock_stopped_bridge_discrepancy_lower_bound :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Cboundary : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ κ > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β) ∧
        -C * flowLambda L β ^ κ ≤ clockDiscrepancyH L β ∧
        (∀ β₀ : ℝ≥0, β₀ ≤ β → flowTime L β₀ = entryS0 L →
          let neg (b : ℝ≥0) := max 0 (-clockDiscrepancyH L b)
          let f (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b) * neg b.toNNReal
          IntervalIntegrable f volume (β₀ : ℝ) (β : ℝ) ∧
          F18.weightedTimeIntegral L (entryS0 L) (flowTime L β) neg ≤
            C * flowLambda L β₀ ^ κ / (10 * κ)))
    (δ c₀ Ce Cboundary Cb CopAbs : ℝ) (rankMax : ℕ) (K K' : ℕ → ℝ)
    (q : ℕ) (hq : IsClockCutOrder q) (hrank : clockMaxRank q ≤ rankMax)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∀ (M_B ε ς W P wide : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
    ∀ (γ ce Cfixed : ℝ), 0 < γ → 0 < ce → 0 < Cfixed →
    ∃ c > (0 : ℝ), ∃ κ > (0 : ℝ), ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∀ (h r N : ℕ)
      (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
    1 ≤ profileOrder →
    ∀ a : ℝ, 2 / 3 < a → a < 1 →
    ∃ C > (0 : ℝ), ∃ C_a > (0 : ℝ), ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∃ terms : List ClockErrorTerm, terms.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ terms, 0 ≤ e.coefficient) ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistoryFull δ (max 2 M_B) c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ mBase ≥ m₀,
      let m (j : ℕ) := ⌈(mBase : ℝ) * ((j : ℝ) + 1) ^ a⌉₊
      let epsStar := ⨆ j, C / (m j : ℝ)
      epsStar ≤ 1 / 6 →
      ∃ rB : ℝ≥0 → ℝ, ∀ β₀ βt : ℝ≥0, β₀ ≤ βt →
        (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L → flowTime L βt ≤ T - 1 →
        let lamStar := flowLambda L β₀
        let error (j : ℕ) := clockAdmissibleError terms (m j) ((2 : ℝ) ^ (- (j : ℝ)) * lamStar)
        let δj (j : ℕ) := C * (Real.log 2 / 10) * (m j : ℝ) ^ (-3 / 2 : ℝ) + error j
        let t := flowTime L βt
        let hPos := fun b => max (clockDiscrepancyH L b) 0
        let hNeg := fun b => max (-clockDiscrepancyH L b) 0
        let A := F18.weightedTimeIntegral L (entryS0 L) t hPos
        let Nneg := F18.weightedTimeIntegral L (entryS0 L) t hNeg
        let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
        let rho : ℝ → ℝ := fun b => |rB b.toNNReal| * (flowG L b * chiReal L b)
        let bnd := C * lamStar ^ κ + 6 * C_a * (Real.log 2 / 10) * (mBase : ℝ) ^ (-3 / 2 : ℝ) +
          6 * (∑' j, error j) + C * (lamStar ^ c + lamStar)
        0 < flowB L β₀ ∧ 0 < flowB L βt ∧ Summable error ∧
        (∀ f ∈ [hPos, hNeg], IntervalIntegrable (fun b : ℝ => flowLambda L b *
          f b.toNNReal * (flowG L b * chiReal L b)) volume (β₀ : ℝ) (βt : ℝ)) ∧
        IntervalIntegrable rho volume (β₀ : ℝ) (βt : ℝ) ∧
        (∀ b : ℝ≥0, β₀ ≤ b → b ≤ βt →
          DifferentiableWithinAt ℝ Q (Set.Ici 0) b ∧
          timeDeriv L Q b = -2 * flowLambda L b * clockDiscrepancyH L b -
            6 * flowLambda L b * clockDiscrepancyD L b + rB b) ∧
        ∃ n : ℕ, ∃ b : Fin (n + 1) → ℝ≥0,
          b 0 = β₀ ∧ b (Fin.last n) = βt ∧ StrictMono b ∧
          (∀ i : Fin n,
            let level := (2 : ℝ) ^ (- (i.val : ℝ)) * lamStar
            flowLambda L (b i.castSucc) = level ∧ level / 2 ≤ flowLambda L (b i.succ) ∧
            (i.val + 1 < n → flowLambda L (b i.succ) = level / 2)) ∧
          let rhs := -(2 - 6 * epsStar) * A + (2 + 6 * epsStar) * Nneg +
            6 * (∑ j : Fin n, δj j.val) + ∫ x in (β₀ : ℝ)..(βt : ℝ), rho x
          Q βt - Q β₀ ≤ rhs ∧ rhs ≤ bnd := by
  exact Z6.clock_corrected_B_absorption_bound_d63_of_inputs
    h_clock_scalar_forcings_and_corrected_B h_clock_halving_block_discrepancy_bound
    h_clock_filter_order_and_range_for_absorption h_clock_stopped_bridge_discrepancy_lower_bound
    δ c₀ Ce Cboundary Cb CopAbs rankMax K K' q hq hrank hδ hc₀ hc₀₁

end Z6
