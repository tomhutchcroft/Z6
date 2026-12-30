module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
import Z6.Proofs.TripleContactPairMoments

/-!
# Stopped clock masses and transport errors

On the window with a full forward unit, the two mass bounds absorb the mass-dependent terms in the
scalar transport errors.
-/

public section

open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

namespace Z6

set_option linter.unusedVariables false in
/-- Conditional on the full-window H bound, the shorter-window M bound, and scalar transport. -/
theorem clock_stopped_masses_and_transport_errors_of_inputs
    (h_clock_stopped_H_mass_bound :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryHistory L δ (max 2 M_B) c₀ K K' T →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            clockH L β Set.univ < ⊤ ∧ clockHTransform L β (0 : ℝ) ≤ 3)
    (h_clock_stopped_M_mass_bound :
      ∀ (δ M_B c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
        (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryHistory L δ (max 2 M_B) c₀ K K' T →
          ClockStoppedBounds L δ M_B (entryS0 L) T → EntryStrictVariance Ce L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T - 1 →
            clockM L β Set.univ < ⊤ ∧ clockMTransform L β (0 : ℝ) ≤ C)
    (h_clock_stopped_scalar_transport :
      ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
        (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ c > (0 : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryStanding L δ (max 2 M_B) c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            ∀ z : ℝ, 0 < z → z ≤ 1 / 2 →
              let H (b : ℝ) (w : ℝ) := clockHTransform L b.toNNReal w
              let M (b : ℝ) (w : ℝ) := clockMTransform L b.toNNReal w
              let ez := clockTest (clockScale L β) z
              let lam := flowLambda L β
              DifferentiableAt ℝ (fun b => H b z) (β : ℝ) ∧
              DifferentiableAt ℝ (fun b => M b z) (β : ℝ) ∧
              DifferentiableAt ℝ (H β) z ∧ DifferentiableAt ℝ (M β) z ∧
              Integrable ez (clockH L β) ∧ Integrable ez (clockM L β) ∧
              Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β) ∧
              Integrable (fun _ : ℕ => (1 : ℝ)) (clockM L β) ∧
              Integrable (fun p : ℕ × ℕ × Site => ez p.1) (F18.sourceLaw L β) ∧
              Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * ez p.1) (F18.sourceLaw L β) ∧
              ∃ ρ₁ ρ₂ : ℝ,
                timeDeriv L (fun b => H b z) β + (1 + z) * deriv (H β) z + H β z =
                  2 * (H β 0 - H β z) / z + clockCycleSource L β ez + ρ₁ ∧
                timeDeriv L (fun b => M b z) β + (1 + z) * deriv (M β) z + 2 * M β z =
                  2 * (M β 0 - M β z) / z + H β z + clockVolumeSource L β ez + ρ₂ ∧
                |ρ₁| ≤ C * (lam ^ c + lam * H β 0) ∧
                |ρ₂| ≤ C * (lam ^ c + lam * (H β 0 + M β 0)))
    (Cb CopAbs : ℝ) (δ M_B c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T → EntryStrictVariance Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        clockH L β Set.univ < ⊤ ∧ clockHTransform L β (0 : ℝ) ≤ 3 ∧
        (flowTime L β ≤ T - 1 →
          clockM L β Set.univ < ⊤ ∧ clockMTransform L β (0 : ℝ) ≤ C ∧
          ∀ z : ℝ, 0 < z → z ≤ 1 / 2 →
            let H (b : ℝ) (w : ℝ) := clockHTransform L b.toNNReal w
            let M (b : ℝ) (w : ℝ) := clockMTransform L b.toNNReal w
            let ez := clockTest (clockScale L β) z
            let lam := flowLambda L β
            DifferentiableAt ℝ (fun b => H b z) (β : ℝ) ∧
            DifferentiableAt ℝ (fun b => M b z) (β : ℝ) ∧
            DifferentiableAt ℝ (H β) z ∧ DifferentiableAt ℝ (M β) z ∧
            Integrable ez (clockH L β) ∧ Integrable ez (clockM L β) ∧
            Integrable (fun _ : ℕ => (1 : ℝ)) (clockH L β) ∧
            Integrable (fun _ : ℕ => (1 : ℝ)) (clockM L β) ∧
            Integrable (fun p : ℕ × ℕ × Site => ez p.1) (F18.sourceLaw L β) ∧
            Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * ez p.1) (F18.sourceLaw L β) ∧
            ∃ ρ₁ ρ₂ : ℝ,
              timeDeriv L (fun b => H b z) β + (1 + z) * deriv (H β) z + H β z =
                2 * (H β 0 - H β z) / z + clockCycleSource L β ez + ρ₁ ∧
              timeDeriv L (fun b => M b z) β + (1 + z) * deriv (M β) z + 2 * M β z =
                2 * (M β 0 - M β z) / z + H β z + clockVolumeSource L β ez + ρ₂ ∧
              |ρ₁| ≤ C * lam ^ c ∧ |ρ₂| ≤ C * lam ^ c) := by
  obtain ⟨LH, hH⟩ := h_clock_stopped_H_mass_bound δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨CM, hCM, LM, hM⟩ := h_clock_stopped_M_mass_bound δ M_B c₀ Ce K K' hδ hc₀ hc₀₁
  obtain ⟨ct, hct, τe₀, hτe₀, htransport⟩ :=
    h_clock_stopped_scalar_transport Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  let c := min ct 1
  have hc : 0 < c := lt_min hct zero_lt_one
  refine ⟨c, hc, τe₀, hτe₀, ?_⟩
  intro τe hτe hτe_le Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Ct, hCt, Lt, htransport⟩ :=
    htransport τe hτe hτe_le Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
      Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
  let C := max CM (Ct * (4 + CM))
  refine ⟨C, hCM.trans_le (le_max_left _ _), max LH (max LM (max Lt (max 1 ⌈c₀⁻¹⌉₊))), ?_⟩
  intro L hL T hstanding hstopped hvariance β hβ hs ht
  have hhistory : EntryHistory L δ (max 2 M_B) c₀ K K' T := hstanding.1
  obtain ⟨hLH, hLM, hLt, hLone, hLceil⟩ :
      LH ≤ L ∧ LM ≤ L ∧ Lt ≤ L ∧ 1 ≤ L ∧ ⌈c₀⁻¹⌉₊ ≤ L := by
    simpa only [max_le_iff] using hL
  obtain ⟨hHfinite, hHmass⟩ := hH L hLH T hhistory hstopped β hβ hs ht
  refine ⟨hHfinite, hHmass, ?_⟩
  intro htShort
  obtain ⟨hMfinite, hMmass⟩ := hM L hLM T hhistory hstopped hvariance β hβ hs htShort
  refine ⟨hMfinite, hMmass.trans (le_max_left _ _), ?_⟩
  obtain ⟨hlamPos, hlamLe⟩ := Auxiliary242.lambda_le_one hLone hLceil hhistory hβ hs ht
  have hpow : flowLambda L β ^ ct ≤ flowLambda L β ^ c :=
    Real.rpow_le_rpow_of_exponent_ge hlamPos hlamLe (min_le_left _ _)
  have hlinear : flowLambda L β ≤ flowLambda L β ^ c := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hlamPos hlamLe (min_le_right ct 1))
  have habsorb (mass : ℝ) (hmass : mass ≤ 3 + CM) :
      Ct * (flowLambda L β ^ ct + flowLambda L β * mass) ≤ C * flowLambda L β ^ c := by
    calc
      _ ≤ Ct * (flowLambda L β ^ c + flowLambda L β ^ c * (3 + CM)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add hpow
            ((mul_le_mul_of_nonneg_left hmass hlamPos.le).trans
              (mul_le_mul_of_nonneg_right hlinear (by positivity)))) hCt.le
      _ = (Ct * (4 + CM)) * flowLambda L β ^ c := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg hlamPos.le _)
  intro z hz hzHalf
  obtain ⟨hHb, hMb, hHz, hMz, hHe, hMe, hHone, hMone, hcycle, hvolume,
      ρ₁, ρ₂, heqH, heqM, hρ₁, hρ₂⟩ :=
    htransport L hLt T hstanding hstopped β hβ hs ht z hz hzHalf
  refine ⟨hHb, hMb, hHz, hMz, hHe, hMe, hHone, hMone, hcycle, hvolume,
    ρ₁, ρ₂, heqH, heqM, ?_, ?_⟩
  · apply hρ₁.trans
    simpa only [Real.toNNReal_coe] using
      habsorb (clockHTransform L β 0) (hHmass.trans (le_add_of_nonneg_right hCM.le))
  · apply hρ₂.trans
    simpa only [Real.toNNReal_coe] using
      habsorb (clockHTransform L β 0 + clockMTransform L β 0) (add_le_add hHmass hMmass)

end Z6
