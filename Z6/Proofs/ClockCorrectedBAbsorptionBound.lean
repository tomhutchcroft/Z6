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
import Z6.Proofs.ClockCorrectedBAbsorptionBoundAux
import Z6.Proofs.ClockSublinearFilterOrderSummability
import Z6.Proofs.ClockCouplingHalvingPartitionAlt

/-! The conditional form of `clock_corrected_B_absorption_bound`. -/

public section

open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped BigOperators ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- Absorption combines clock_halving_block_discrepancy_bound,
clock_stopped_bridge_discrepancy_lower_bound and the corrected scalar forcings. -/
theorem clock_corrected_B_absorption_bound_d63_of_inputs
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
  intro M_B ε ς W P wide
  obtain ⟨hqe, hq2700, hq16⟩ := hq
  have hR1 : 2700 ≤ clockMaxRank q := by unfold clockMaxRank; omega
  have hR2 : Even (clockMaxRank q) := by
    unfold clockMaxRank
    obtain ⟨k, hk⟩ := hqe
    exact ⟨3 * k + 4, by omega⟩
  obtain ⟨τf, hτf, hforce⟩ := h_clock_scalar_forcings_and_corrected_B (clockMaxRank q) hR1 hR2
    Cb CopAbs Cboundary δ c₀ Ce K K' hδ hc₀ hc₀₁ ε ς W P wide M_B
  obtain ⟨τh, hτh, hhalv⟩ := h_clock_halving_block_discrepancy_bound δ c₀ Ce Cboundary Cb CopAbs
    rankMax K K' q ⟨hqe, hq2700, hq16⟩ hrank hδ hc₀ hc₀₁ M_B ε ς W P wide
  obtain ⟨τb, hτb, hbridge⟩ := h_clock_stopped_bridge_discrepancy_lower_bound Cb CopAbs δ M_B c₀
    K K' hδ hc₀ hc₀₁ q ⟨hqe, hq2700, hq16⟩ Cboundary ε ς W P wide
  obtain ⟨Lp, hLp1, hpart⟩ := clock_coupling_halving_partition δ M_B c₀ K K' hc₀ hc₀₁
  refine ⟨min τf (min τh τb), lt_min hτf (lt_min hτh hτb), ?_⟩
  intro τ hτ hτle γ ce Cfixed hγ hce hCfixed
  obtain ⟨cf, hcf, hforce2⟩ := hforce τ hτ (hτle.trans (min_le_left _ _)) γ ce Cfixed hγ hce hCfixed
  obtain ⟨κ, hκ, hbr2⟩ := hbridge τ hτ (hτle.trans ((min_le_right _ _).trans (min_le_right _ _)))
    γ ce Cfixed
  obtain ⟨powers, hhalv2⟩ := hhalv τ hτ (hτle.trans ((min_le_right _ _).trans (min_le_left _ _)))
    γ ce Cfixed hCfixed
  refine ⟨cf, hcf, κ, hκ, powers, ?_⟩
  intro h r N Klook profileOrder Cσ Cop Cprofile Cmark Cform CI Cweak radius₁ a₁ radius₂ a₂ cut
    Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs hpo a ha ha1
  obtain ⟨Cf, hCf, Lf, hLf1, hforce3⟩ := hforce2 Klook profileOrder h r N radius₁ a₁ radius₂ a₂ cut
    CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv hpo
  obtain ⟨Cb', hCb', Lb, hbr3⟩ := hbr2 Klook h r N radius₁ a₁ radius₂ a₂ cut CI Cweak Cop Cprofile
    Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv profileOrder hpo
  obtain ⟨Ch, hCh, m₀, hm₀, terms, hterms, hcoef, Lh, hLh1, hhalv3⟩ := hhalv2 h r N Klook
    profileOrder Cσ Cop Cprofile Cmark Cform CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail
    Cpiv Csrc Crow Csplit Cenv Chs hpo
  obtain ⟨Ca', hCa', hsub⟩ := clock_sublinear_filter_order_summability a ha ha1
  obtain ⟨C, hCC⟩ : ∃ C : ℝ, C = max (max Cf Ch) (3 * Cb' / (10 * κ)) := ⟨_, rfl⟩
  have hCf' : Cf ≤ C := hCC ▸ (le_max_left _ _).trans (le_max_left _ _)
  have hCh' : Ch ≤ C := hCC ▸ (le_max_right _ _).trans (le_max_left _ _)
  have hCb'' : 3 * Cb' / (10 * κ) ≤ C := hCC ▸ le_max_right _ _
  have hCpos : 0 < C := lt_of_lt_of_le hCf hCf'
  refine ⟨C, hCpos, C * Ca', mul_pos hCpos hCa', m₀, hm₀, terms, hterms, hcoef,
    max Lf (max Lb (max Lh Lp)), le_max_of_le_left hLf1, ?_⟩
  intro L hL T hist hstop mBase hmB m epsStar heps
  have hLf : Lf ≤ L := le_of_max_le_left hL
  have hLb : Lb ≤ L := le_of_max_le_left (le_of_max_le_right hL)
  have hLh : Lh ≤ L := le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hL))
  have hLp : Lp ≤ L := le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hL))
  have hL1 : 1 ≤ L := hLf1.trans hLf
  have hmB1 : 1 ≤ mBase := hm₀.trans hmB
  obtain ⟨hH, hEG, hBE, hW, hSig, hOP, hTFT, hER, hLC, hSV, hPL, hCP, hFR⟩ := id hist
  have hstand : EntryStanding L δ (max 2 M_B) c₀ K K' T Cb CopAbs Klook profileOrder Cop Cprofile
      Cmark Cform CI Cweak τ radius₁ a₁ ε ς W P wide h r N radius₂ a₂ cut Ccut Cpair Ctail Cpiv
      Csrc Crow Csplit Cenv := ⟨hH, hEG, hBE, hW, hOP, hTFT, hER, hCP⟩
  have hFR' := ClockCorrectedBAbsorptionBound.fixedRank_mono hFR hrank
  obtain ⟨rg, rv, rB, hF1, hF2⟩ := hforce3 L hLf T hstand hSV hFR' hstop
  have hbr4 := hbr3 L hLb T hstand hstop hPL hFR'
  refine ⟨rB, ?_⟩
  intro β₀ βt hβ hcrit hT0 hTt lamStar error δj t hPos hNeg A Nneg Q rho bnd
  have hTt' : flowTime L βt ≤ T := by linarith only [hTt]
  have hsubc : ∀ β : ℝ≥0, β ≤ βt → (β : ℝ≥0∞) < criticalIntensity L := fun β hβ' =>
    lt_of_le_of_lt (ENNReal.coe_le_coe.2 hβ') hcrit
  have hwinT : ∀ β : ℝ≥0, β₀ ≤ β → β ≤ βt →
      entryS0 L ≤ flowTime L β ∧ flowTime L β ≤ T := fun β h0 h1 =>
    ⟨hT0 ▸ (ClockCorrectedBAbsorptionBound.window_time hL1 h0 h1 hcrit).1,
      (ClockCorrectedBAbsorptionBound.window_time hL1 h0 h1 hcrit).2.trans hTt'⟩
  have hfacts : ∀ β : ℝ≥0, β₀ ≤ β → β ≤ βt →
      0 < flowLambda L β ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
      DifferentiableWithinAt ℝ Q (Set.Ici 0) β ∧
      timeDeriv L Q β = -2 * flowLambda L β * clockDiscrepancyH L β -
        6 * flowLambda L β * clockDiscrepancyD L β + rB β ∧ 0 < flowB L β := by
    intro β h0 h1
    obtain ⟨hw1, hw2⟩ := hwinT β h0 h1
    obtain ⟨-, -, hG, hχ, hlam, -, -, -, -, -, -, hBpos, -, -, hQd, -, htd, -⟩ :=
      hF1 β (hsubc β h1) hw1 hw2
    exact ⟨hlam, hG, hχ, hQd, htd, hBpos⟩
  obtain ⟨hlam, n, b, hb0, hbl, hbst, hblocks⟩ :=
    hpart L hLp T hH hstop β₀ βt hβ hcrit hT0 hTt'
  have hbm : Monotone b := hbst.monotone
  have hbge : ∀ i : Fin (n + 1), β₀ ≤ b i := fun i => hb0 ▸ hbm (Fin.zero_le _)
  have hble : ∀ i : Fin (n + 1), b i ≤ βt := fun i => hbl ▸ hbm (Fin.le_last _)
  have hhal : ∀ i : Fin n,
      IntervalIntegrable (fun x : ℝ => flowLambda L x * clockDiscrepancyH L x.toNNReal *
        (flowG L x * chiReal L x)) volume (b i.castSucc) (b i.succ) ∧
      IntervalIntegrable (fun x : ℝ => flowLambda L x * clockDiscrepancyD L x.toNNReal *
        (flowG L x * chiReal L x)) volume (b i.castSucc) (b i.succ) ∧
      |clockIntegralD L (flowTime L (b i.castSucc)) (flowTime L (b i.succ))| ≤
        Ch / (m i.val : ℝ) * |clockIntegralH L (flowTime L (b i.castSucc))
          (flowTime L (b i.succ))| +
        (Ch * (Real.log 2 / 10) * (m i.val : ℝ) ^ (-3 / 2 : ℝ) + error i.val) := by
    intro i
    obtain ⟨hlev1, hlev2, -, -, -⟩ := hblocks i
    have hle : b i.castSucc ≤ b i.succ := hbm (Fin.castSucc_le_succ _)
    exact hhalv3 L hLh T hist hstop a ha ha1 mBase hmB i.val β₀ (b i.castSucc) (b i.succ)
      (hbge _) hle (hsubc _ (hble _)) hT0
      (((ClockCorrectedBAbsorptionBound.window_time hL1 (hbge _) (hble _) hcrit).2).trans hTt)
      hlev1 hlev2
  obtain ⟨hrhoI, hrhoB⟩ := hF2 β₀ βt hβ hcrit (hwinT β₀ le_rfl hβ).1 hTt'
  have hε : ∀ j, Ch / (m j : ℝ) ≤ epsStar := by
    intro j
    have h1 : epsStar = C / (mBase : ℝ) :=
      ClockCorrectedBAbsorptionBound.filter_sup hCpos.le (by linarith) hmB1
    rw [h1]
    exact (div_le_div_of_nonneg_right hCh' (Nat.cast_nonneg _)).trans
      (ClockCorrectedBAbsorptionBound.filter_le hCpos.le (by linarith) hmB1 j)
  obtain ⟨hI1, hI2, hA0, hN0, hQle⟩ := ClockCorrectedBAbsorptionBound.assemble hL1 hβ hcrit Q rB
    (fun β h0 h1 => by
      obtain ⟨a1, a2, a3, a4, a5, -⟩ := hfacts β h0 h1
      exact ⟨a1, a2, a3, a4, a5⟩) hrhoI n b hb0 hbl hbm Ch C epsStar m error hCh.le hCh' hε hhal
  obtain ⟨hs1, hs2, hs3, -, -, hs6⟩ := hsub mBase hmB1
  have hSumm : Summable error := (hs6 terms).1 lamStar hlam
  have hnn : ∀ k, 0 ≤ error k := fun k => ClockCorrectedBAbsorptionBound.err_nonneg hcoef _
    (mul_nonneg (Real.rpow_nonneg (by norm_num) _) hlam.le)
  have hS_err : ∑ k ∈ Finset.range n, error k ≤ ∑' j, error j :=
    hSumm.sum_le_tsum _ fun k _ => hnn k
  have hS_m : ∑ k ∈ Finset.range n, (m k : ℝ) ^ (-3 / 2 : ℝ) ≤
      Ca' * (mBase : ℝ) ^ (-3 / 2 : ℝ) :=
    (hs2.sum_le_tsum _ fun k _ => Real.rpow_nonneg (Nat.cast_nonneg _) _).trans hs3
  have hA_eq : A = ∫ x in (β₀ : ℝ)..(βt : ℝ), flowLambda L x *
      max (clockDiscrepancyH L x.toNNReal) 0 * (flowG L x * chiReal L x) := by
    show F18.weightedTimeIntegral L (entryS0 L) (flowTime L βt) hPos = _
    rw [← hT0]
    exact ClockCorrectedBAbsorptionBound.weighted_eq_interval' hL1 (hsubc _ hβ) hcrit hβ hPos
  have hN_eq : Nneg = ∫ x in (β₀ : ℝ)..(βt : ℝ), flowLambda L x *
      max (-clockDiscrepancyH L x.toNNReal) 0 * (flowG L x * chiReal L x) := by
    show F18.weightedTimeIntegral L (entryS0 L) (flowTime L βt) hNeg = _
    rw [← hT0]
    exact ClockCorrectedBAbsorptionBound.weighted_eq_interval' hL1 (hsubc _ hβ) hcrit hβ hNeg
  have hN_le : Nneg ≤ Cb' * flowLambda L β₀ ^ κ / (10 * κ) := by
    obtain ⟨-, -, hbb⟩ := hbr4 βt hcrit (hwinT βt hβ le_rfl).1 hTt'
    obtain ⟨-, hNb⟩ := hbb β₀ hβ hT0
    have e : Nneg = F18.weightedTimeIntegral L (entryS0 L) (flowTime L βt)
        (fun b => max 0 (-clockDiscrepancyH L b)) := by
      show F18.weightedTimeIntegral L (entryS0 L) (flowTime L βt)
        (fun b => max (-clockDiscrepancyH L b) 0) = _
      congr 1
      funext b
      exact max_comm _ _
    rw [e]
    exact hNb
  have hsumδ : ∑ j : Fin n, δj j.val = ∑ k ∈ Finset.range n,
      (C * (Real.log 2 / 10) * (m k : ℝ) ^ (-3 / 2 : ℝ) + error k) :=
    Fin.sum_univ_eq_sum_range (fun k => δj k) n
  have hQle' : Q βt - Q β₀ ≤ -(2 - 6 * epsStar) * A + (2 + 6 * epsStar) * Nneg +
      6 * (∑ j : Fin n, δj j.val) + ∫ x in (β₀ : ℝ)..(βt : ℝ), rho x := by
    rw [hsumδ, hA_eq, hN_eq]
    exact hQle
  have heps0 : 0 ≤ epsStar := (div_nonneg hCh.le (Nat.cast_nonneg _)).trans (hε 0)
  have hrhs : -(2 - 6 * epsStar) * A + (2 + 6 * epsStar) * Nneg +
      6 * (∑ j : Fin n, δj j.val) + (∫ x in (β₀ : ℝ)..(βt : ℝ), rho x) ≤ bnd := by
    rw [hsumδ]
    have hA0' : 0 ≤ A := hA_eq ▸ hA0
    have hN0' : 0 ≤ Nneg := hN_eq ▸ hN0
    have e1 : 0 ≤ (2 - 6 * epsStar) * A := mul_nonneg (by linarith) hA0'
    have e2 : (2 + 6 * epsStar) * Nneg ≤ 3 * Nneg := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - 6 * epsStar) hN0'
      linarith only [this]
    have hlk : 0 ≤ flowLambda L β₀ ^ κ := Real.rpow_nonneg hlam.le _
    have e3 : 3 * Nneg ≤ C * lamStar ^ κ := by
      have h1 : 3 * (Cb' * flowLambda L β₀ ^ κ / (10 * κ)) =
          (3 * Cb' / (10 * κ)) * flowLambda L β₀ ^ κ := by ring
      have h2 := mul_le_mul_of_nonneg_right hCb'' hlk
      change 3 * Nneg ≤ C * flowLambda L β₀ ^ κ
      linarith only [hN_le, h1, h2]
    have e4 : (∫ x in (β₀ : ℝ)..(βt : ℝ), rho x) ≤ C * (lamStar ^ cf + lamStar) := by
      have h1 : 0 ≤ lamStar ^ cf + lamStar := add_nonneg (Real.rpow_nonneg hlam.le _) hlam.le
      have := mul_le_mul_of_nonneg_right hCf' h1
      exact hrhoB.trans this
    have e5 : ∑ k ∈ Finset.range n, (C * (Real.log 2 / 10) * (m k : ℝ) ^ (-3 / 2 : ℝ) + error k) ≤
        C * (Real.log 2 / 10) * (Ca' * (mBase : ℝ) ^ (-3 / 2 : ℝ)) + ∑' j, error j := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      have hl : 0 ≤ C * (Real.log 2 / 10) :=
        mul_nonneg hCpos.le (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
      have := mul_le_mul_of_nonneg_left hS_m hl
      linarith only [this, hS_err]
    have e6 : 6 * (C * Ca') * (Real.log 2 / 10) * (mBase : ℝ) ^ (-3 / 2 : ℝ) =
        6 * (C * (Real.log 2 / 10) * (Ca' * (mBase : ℝ) ^ (-3 / 2 : ℝ))) := by ring
    show -(2 - 6 * epsStar) * A + (2 + 6 * epsStar) * Nneg +
      6 * (∑ k ∈ Finset.range n, (C * (Real.log 2 / 10) * (m k : ℝ) ^ (-3 / 2 : ℝ) + error k)) +
      (∫ x in (β₀ : ℝ)..(βt : ℝ), rho x) ≤ C * lamStar ^ κ +
        6 * (C * Ca') * (Real.log 2 / 10) * (mBase : ℝ) ^ (-3 / 2 : ℝ) + 6 * ∑' j, error j +
        C * (lamStar ^ cf + lamStar)
    linarith only [e1, e2, e3, e4, e5, e6]
  refine ⟨(hfacts β₀ le_rfl hβ).2.2.2.2.2, (hfacts βt hβ le_rfl).2.2.2.2.2, hSumm, ?_, hrhoI,
    fun x h0 h1 => ⟨(hfacts x h0 h1).2.2.2.1, (hfacts x h0 h1).2.2.2.2.1⟩,
    n, b, hb0, hbl, hbst, ?_, ?_⟩
  · intro f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    exacts [hI1, hI2]
  · intro i
    obtain ⟨h1, h2, h3, -, -⟩ := hblocks i
    exact ⟨h1, h2, h3⟩
  · intro rhs
    exact ⟨hQle', hrhs⟩

end Z6

end
