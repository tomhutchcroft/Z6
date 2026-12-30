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
public import Z6.Defs.EntryStanding
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2

/-!
# Late Fourier bounds on the stopped interval

Start feedback at the intensity with time exactly s₀. The marked energy barrier then bounds the
whole past supremum in both estimates.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary340

/-- The scale bound in the feedback hypotheses holds at entry for all large ranges. -/
private theorem entry_scale {c₀ Ce : ℝ} (hc₀ : 0 < c₀) (hCe : 0 < Ce) :
    ∀ᶠ L : ℕ in atTop, entryS0 L * (c₀⁻¹ * entryJ L) ≤ Ce := by
  filter_upwards [eventually_ge_atTop 1,
    (Auxiliary616.tendsto_mul_entryJ_entryR_pow_four c₀⁻¹).eventually (gt_mem_nhds hCe)] with L hL h
  have hj := entryJ_pos hL
  calc
    entryS0 L * (c₀⁻¹ * entryJ L) = c₀⁻¹ * (entryJ L * entryR L ^ 2) := by
      rw [entryS0]
      ring
    _ ≤ c₀⁻¹ * (entryJ L * entryR L ^ 4) := by
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (one_le_entryR hL) (by decide : 2 ≤ 4)) hj.le) (by positivity)
    _ ≤ Ce := le_of_lt h

/-- At the entry intensity the history supplies the remaining bounds for feedback. -/
private theorem entry_data {L : ℕ} (hL : 1 ≤ L) {δ M c₀ Ce T : ℝ} {K K' : ℕ → ℝ}
    (hc₀ : 0 < c₀) (hscale : entryS0 L * (c₀⁻¹ * entryJ L) ≤ Ce)
    (hh : EntryHistory L δ M c₀ K K' T) (hT : entryS0 L ≤ T)
    {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (ht : flowTime L b = entryS0 L) :
    1 / 2 ≤ (b : ℝ) ∧ flowB L b ≤ M ∧ flowTime L b ≤ Ce / flowLambda L b ∧
      c₀ * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L := by
  have hs : 0 ≤ entryS0 L := sq_nonneg _
  have ht' : entryS0 L / 2 ≤ flowTime L b := by rw [ht]; linarith
  obtain ⟨_, hlo, hhi, hb', _⟩ := hh.2 b hb ht' ht.le
  have hbR : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hB := (hh.1.2.2.2 b b.2 hbR ht' (ht.le.trans hT)).2.2.2.2
  refine ⟨hb', hB, ?_, hlo, hhi⟩
  rw [ht, le_div_iff₀ ((mul_pos hc₀ (entryJ_pos hL)).trans_le hlo)]
  exact (mul_le_mul_of_nonneg_left hhi hs).trans hscale

/-- Absorb the uniform bound for the past energy into either feedback constant. -/
private theorem absorb {C I H : ℝ} (hC : 0 < C) (hI : 0 < I) {E : ℝ≥0∞}
    (hE : E ≤ ENNReal.ofReal I) :
    ENNReal.ofReal C * (1 + ENNReal.ofReal (H ^ 4) * (1 + E)) ≤
      ENNReal.ofReal (C * (1 + I) * (1 + H ^ 4)) := by
  have hH : 0 ≤ H ^ 4 := by positivity
  calc
    _ ≤ ENNReal.ofReal C * (1 + ENNReal.ofReal (H ^ 4) * (1 + ENNReal.ofReal I)) :=
      mul_le_mul_right (add_le_add le_rfl (mul_le_mul_right (add_le_add le_rfl hE) _)) _
    _ = ENNReal.ofReal (C * (1 + H ^ 4 * (1 + I))) := by
      rw [ENNReal.ofReal_mul hC.le, ENNReal.ofReal_add zero_le_one (by positivity),
        ENNReal.ofReal_mul hH, ENNReal.ofReal_add zero_le_one hI.le, ENNReal.ofReal_one]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal
      rw [mul_assoc C]
      apply mul_le_mul_of_nonneg_left _ hC.le
      linarith

end Auxiliary340

set_option linter.unusedVariables false in
/-- P is fixed before the range. H1 supplies the early energy and weak norm, and H2 the preliminary
threshold below entry.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem stopped_late_fourier_bounds_of_inputs
    (h_stopped_marked_energy_barrier : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ Cᵢ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      markedSquareIntegral L β ≤ Cᵢ)
    (h_endpoint_and_fourier_energy_feedback : ∀ (Cb Ce : ℝ) (hCe : 0 < Ce)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∀ p > (3 : ℝ), ∃ Cₚ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      EntryEarlyG Cb L → EntryWeakThreeHalves Cb Ce L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ βe : ℝ≥0, βe ≤ β → entryS0 L / 4 ≤ flowTime L βe →
      flowTime L βe ≤ entryS0 L →
      (∀ b₁ b₂ : ℝ≥0, βe ≤ b₁ → b₁ ≤ b₂ → b₂ ≤ β → flowTime L b₂ ≤ entryS0 L →
        flowS L b₂ ≤ flowS L b₁) →
      (∀ b : ℝ≥0, βe ≤ b → b ≤ β → flowTime L b ≤ entryS0 L →
        1 / 2 ≤ (b : ℝ) ∧ flowB L b ≤ M ∧ flowTime L b ≤ Ce / flowLambda L b ∧
        c₀ * entryJ L ≤ flowLambda L b ∧ flowLambda L b ≤ c₀⁻¹ * entryJ L) →
    let Past := {b : ℝ≥0 // βe ≤ b ∧ b ≤ β}
      let J := 1 + ⨆ b : Past, ENNReal.ofReal (markedSquareIntegral L b.1)
      let H := Real.log (1 / flowLambda L β)
      (⨆ b : Past, (latticeWeakNorm L b.1 (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L b.1 (x - y))) ^ 3) ≤
        ENNReal.ofReal C * (1 + ENNReal.ofReal (H ^ 4) * J) ∧
      Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
      ENNReal.ofReal (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤
        ENNReal.ofReal Cₚ * (1 + ENNReal.ofReal (H ^ 4) * J))
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
      (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤ Cₚ * (1 + (Real.log (1 / flowLambda L β)) ^ 4) := by
  obtain ⟨τe₀, hτe₀, barrier⟩ := h_stopped_marked_energy_barrier Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτe₀, ?_⟩
  intro τe hτe hτ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨I, hI, Li, hbar⟩ := barrier τe hτe hτ Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
    Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  let Ce := max 1 Cweak
  have hCe : 0 < Ce := zero_lt_one.trans_le (le_max_left _ _)
  obtain ⟨C, hC, feedback⟩ := h_endpoint_and_fourier_energy_feedback Cb Ce hCe
    δ M c₀ K K' hc₀ hc₀1
  refine ⟨C * (1 + I), by positivity, ?_⟩
  intro p hp
  obtain ⟨Cp, hCp, Lp, hfeedback⟩ := feedback p hp
  obtain ⟨Ls, hs⟩ := eventually_atTop.1 (Auxiliary340.entry_scale hc₀ hCe)
  refine ⟨Cp * (1 + I), by positivity, max (max 1 Ls) (max Li Lp), ?_⟩
  intro L hL T hstand β hβ hentry hT
  obtain ⟨⟨hL1, hLs⟩, hLi, hLp⟩ := by
    simpa only [max_le_iff] using hL
  have hweak : EntryWeakThreeHalves Cb Ce L := by
    intro b hb ht hu
    exact (hstand.2.2.2.1 b hb ht hu).trans (ENNReal.ofReal_le_ofReal (le_max_right _ _))
  have hβR : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  -- Start the past interval at s₀, so its part at or below entry is a singleton.
  obtain ⟨e, ⟨he0, heβ⟩, he⟩ := Auxiliary774.exists_start hL1 β.2 hβR hentry
  let βe : ℝ≥0 := ⟨e, he0⟩
  have heβ' : βe ≤ β := heβ
  have he' : flowTime L βe = entryS0 L := he
  have sub (b : ℝ≥0) (hb : b ≤ β) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hb).trans_lt hβ
  have eq_start (b : ℝ≥0) (hlo : βe ≤ b) (hhi : b ≤ β) (ht : flowTime L b ≤ entryS0 L) :
      b = βe := by
    have hbR : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
      rw [ENNReal.ofReal_coe_nnreal]
      exact sub b hhi
    exact le_antisymm (NNReal.coe_le_coe.mp
      (Auxiliary774.le_of_flowTime_le hL1 hbR βe.2 (ht.trans he'.ge))) hlo
  have he4 : entryS0 L / 4 ≤ flowTime L βe := by
    rw [he']
    linarith [show 0 ≤ entryS0 L from sq_nonneg _]
  have hf := hfeedback L hLp T hstand.1 hstand.2.1 hweak β hβ hentry hT
    βe heβ' he4 he'.le
    (by
      intro b₁ b₂ h₁ h₁₂ h₂ ht
      have h₂e := eq_start b₂ (h₁.trans h₁₂) h₂ ht
      have h₁e := le_antisymm (h₁₂.trans h₂e.le) h₁
      rw [h₁e, h₂e])
    (by
      intro b hlo hhi ht
      exact Auxiliary340.entry_data hL1 hc₀ (hs L hLs) hstand.1 (hentry.trans hT) (sub b hhi)
        (by rw [eq_start b hlo hhi ht, he']))
  -- The energy barrier applies to every time in the feedback supremum.
  let Past := {b : ℝ≥0 // βe ≤ b ∧ b ≤ β}
  have hE : (⨆ b : Past, ENNReal.ofReal (markedSquareIntegral L b.1)) ≤ ENNReal.ofReal I := by
    refine iSup_le fun b => ENNReal.ofReal_le_ofReal
      (hbar L hLi T hstand b.1 (sub b.1 b.2.2) ?_ ?_)
    · have hbR : ENNReal.ofReal (b.1 : ℝ) < criticalIntensity L := by
        rw [ENNReal.ofReal_coe_nnreal]
        exact sub b.1 b.2.2
      exact he'.ge.trans (Auxiliary774.flowTime_le_of_le hL1 βe.2 b.2.1 hbR)
    · exact (Auxiliary774.flowTime_le_of_le hL1 b.1.2 b.2.2 hβR).trans hT
  refine ⟨?_, hf.2.1, ?_⟩
  · exact (le_iSup _ (⟨β, heβ', le_rfl⟩ : Past)).trans
      (hf.1.trans (Auxiliary340.absorb hC hI hE))
  · exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
      (hf.2.2.trans (Auxiliary340.absorb hCp hI hE))

end Z6
