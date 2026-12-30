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
import Z6.Proofs.TripleContactPairMoments

/-!
# Scalar forcing and the corrected clock coordinate

The expansion supplies the two pointwise errors. The corrected coordinate supplies the derivative
and integrated error. On the stopped window the scale is at most one for large L, so the smaller
of the two exponents works in both estimates.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

theorem clock_scalar_forcings_and_corrected_B_of_inputs_v2
    (h_clock_scalar_forcing_expansions :
      ∀ (R : ℕ) (_hR : 2700 ≤ R) (_hReven : Even R) (Cb CopAbs : ℝ) (Cboundary δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
      (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
          ∃ rg rv : ℝ≥0 → ℝ,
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
              F_V + 15 * lam + 12 * lam * h + 6 * lam * d = 5 * rg β + rv β ∧
              |rg β| + |rv β| ≤ C * lam ^ (1 + c)))
    (h_clock_corrected_B_derivative_and_error :
      ∀ (R : ℕ) (_hR : 2700 ≤ R) (_hReven : Even R) (Cb CopAbs : ℝ) (Cboundary δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
      (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
          ∃ rB : ℝ≥0 → ℝ,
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
              let Q : ℝ → ℝ := fun b => 2 * Real.log (flowB L b) + vRate L b
              0 < flowB L β ∧ DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
              0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
              DifferentiableWithinAt ℝ Q (Set.Ici 0) β ∧
              timeDeriv L Q β = F_V - 5 * gRate L β - gRate L β * vRate L β - vRate L β ^ 2 / 3 ∧
              timeDeriv L Q β = -2 * lam * h - 6 * lam * d + rB β) ∧
          (∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
            IntervalIntegrable (fun b : ℝ => |rB b.toNNReal| * (flowG L b * chiReal L b))
              volume (βs : ℝ) (βt : ℝ) ∧
            (∫ b in (βs : ℝ)..(βt : ℝ), |rB b.toNNReal| * (flowG L b * chiReal L b)) ≤
              C * (flowLambda L βs ^ c + flowLambda L βs)))
    (R : ℕ) (hR : 2700 ≤ R) (hReven : Even R) (Cb CopAbs : ℝ) (Cboundary δ c₀ Cvar : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
          C * (flowLambda L βs ^ c + flowLambda L βs)) := by
  intro M_B
  obtain ⟨τF, hτF, hF⟩ := h_clock_scalar_forcing_expansions R hR hReven Cb CopAbs
    Cboundary δ c₀ Cvar K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth M_B
  obtain ⟨τB, hτB, hB⟩ := h_clock_corrected_B_derivative_and_error R hR hReven Cb CopAbs
    Cboundary δ c₀ Cvar K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth M_B
  refine ⟨min τF τB, lt_min hτF hτB, ?_⟩
  intro τe hτe hτ γ ce Ce hγ hce hCe
  obtain ⟨cF, hcF, hF⟩ := hF τe hτe (le_min_iff.mp hτ).1 γ ce Ce hγ hce hCe
  obtain ⟨cB, hcB, hB⟩ := hB τe hτe (le_min_iff.mp hτ).2 γ ce Ce hγ hce hCe
  refine ⟨min cF cB, lt_min hcF hcB, ?_⟩
  intro Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hProfile
  obtain ⟨CF, hCF, LF, hLF, hF⟩ := hF Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hProfile
  obtain ⟨CB, hCB, LB, _, hB⟩ := hB Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hProfile
  refine ⟨max CF CB, hCF.trans_le (le_max_left _ _), max (max LF LB) ⌈c₀⁻¹⌉₊,
    hLF.trans ((le_max_left _ _).trans (le_max_left _ _)), ?_⟩
  intro L hL T hEntry hVar hRank hStop
  obtain ⟨hBoth, hLc⟩ := max_le_iff.mp hL
  obtain ⟨hLF', hLB'⟩ := max_le_iff.mp hBoth
  have hL₁ := hLF.trans hLF'
  obtain ⟨rg, rv, hforce⟩ := hF L hLF' T hEntry hVar hRank hStop
  obtain ⟨rB, hderiv, hint⟩ := hB L hLB' T hEntry hVar hRank hStop
  refine ⟨rg, rv, rB, ?_, ?_⟩
  · intro β hβ hs ht
    obtain ⟨hm, hmpos, hG, hχ, hlam, hlog, hnear, hdiff, hg, hv, _, herr⟩ :=
      hforce β hβ hs ht
    obtain ⟨_, _, _, _, _, _, _, _, hBpos, htime, htimepos, hQ, hexact, hcorr⟩ :=
      hderiv β hβ hs ht
    refine ⟨hm, hmpos, hG, hχ, hlam, hlog, hnear, hdiff, hg, hv, ?_,
      hBpos, htime, htimepos, hQ, hexact, hcorr, ?_⟩
    · have hle := (Auxiliary242.lambda_le_one hL₁ hLc hEntry.1 hβ hs ht).2
      exact herr.trans (mul_le_mul (le_max_left _ _)
        (Real.rpow_le_rpow_of_exponent_ge hlam hle (add_le_add le_rfl (min_le_left _ _)))
        (Real.rpow_nonneg hlam.le _) (hCF.le.trans (le_max_left _ _)))
    · have heq := hcorr.symm.trans hexact
      rw [hv, add_sub_assoc, add_sub_assoc] at heq
      exact add_left_cancel heq
  · intro βs βt hst ht hs hT
    obtain ⟨hi, hbound⟩ := hint βs βt hst ht hs hT
    have hsub := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
    have htime := (Auxiliary269.time_mono hst (susceptibility_lt_top ht).ne).trans hT
    obtain ⟨hlam, hle⟩ := Auxiliary242.lambda_le_one hL₁ hLc hEntry.1 hsub hs htime
    refine ⟨hi, hbound.trans ?_⟩
    exact mul_le_mul (le_max_right _ _)
      (add_le_add (Real.rpow_le_rpow_of_exponent_ge hlam hle (min_le_right _ _)) le_rfl)
      (add_nonneg (Real.rpow_nonneg hlam.le _) hlam.le) (hCB.le.trans (le_max_right _ _))

end Z6
