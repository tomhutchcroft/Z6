module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Scale exponent lower bound -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem scale_exponents {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1e-8) :
    0 ≤ (3 + δ) / (21 / 2 - δ) ∧ (3 + δ) / (21 / 2 - δ) ≤ 2 / 7 + 8 * δ := by
  have hden : 0 < 21 / 2 - δ := by linarith only [hδ]
  refine ⟨div_nonneg (by linarith only [hδ0]) hden.le, (div_le_iff₀ hden).2 ?_⟩
  have hquad : 0 ≤ δ * (1e-8 - δ) := mul_nonneg hδ0.le (sub_nonneg.mpr hδ)
  nlinarith only [hδ0, hquad]

set_option linter.unusedVariables false in
/-- **Scale comparison.** Under SH with `δ ≤ 10⁻⁸` there are `c > 0` and `L₀` such that `G ≥ c λ^θ`,
`θ = 2/7 + 8δ`, on the stopped history. -/
theorem scale_exponent_lower_bound_of_inputs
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (hδ : δ ≤ 1e-8) :
    ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        c * flowLambda L βt ^ (2 / 7 + 8 * δ) ≤ flowG L βt := by
  obtain ⟨_, _, _, _, _, _, _, _, Lwindow, hwindow⟩ :=
    h_stopped_scale_window 0 1 le_rfl zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Lsmall, hsmall⟩ := Auxiliary269.exists_entryJ_small hc₀ (zero_lt_one : (0 : ℝ) < 1)
  refine ⟨1 / 2, by norm_num, max 1 (max Lwindow Lsmall), ?_⟩
  intro L hL T history βt hβt ht hT
  simp only [max_le_iff] at hL
  obtain ⟨hLpos, hLwindow, hLsmall⟩ := hL
  obtain ⟨b₀, hb₀half, hb₀le, hb₀time⟩ := Auxiliary269.exists_entry_time hLpos hβt ht
  let β₀ : ℝ≥0 := ⟨b₀, by linarith only [hb₀half]⟩
  have hβ₀le : β₀ ≤ βt := NNReal.coe_le_coe.mp hb₀le
  have hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hβ₀le).trans_lt hβt
  have hstart : flowTime L β₀ = entryS0 L := hb₀time
  have hs₀ : 0 ≤ entryS0 L := sq_nonneg (entryR L)
  have hhalf : entryS0 L / 2 ≤ flowTime L β₀ := by linarith only [hs₀, hstart]
  obtain ⟨hG₀, hlambda₀_lower, hlambda₀_upper, _⟩ := history.2 β₀ hβ₀ hhalf hstart.le
  have hlambda₀_pos : 0 < flowLambda L β₀ :=
    (mul_pos hc₀ (entryJ_pos hLpos)).trans_le hlambda₀_lower
  have hlambda₀_le_one : flowLambda L β₀ ≤ 1 := hlambda₀_upper.trans (hsmall L hLsmall hLpos)
  have hβtpos : (0 : ℝ) < βt := by linarith only [hb₀half, hb₀le]
  have hlambdat_pos : 0 < flowLambda L βt :=
    flowLambda_pos hLpos hβtpos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβt)
  have hwindowL := hwindow L hLwindow T history
  have hmono := ((hwindowL.2.1 βt hβt ht hT).2.2.1 β₀ hβ₀le hstart.ge).2.2.2
  have hlambdat_le_one : flowLambda L βt ≤ 1 := hmono.trans hlambda₀_le_one
  have hcompare := (hwindowL.1 β₀ hβ₀ hstart βt hβt ht hT).2.2.1
  let θ₀ : ℝ := (3 + δ) / (21 / 2 - δ)
  obtain ⟨hθ₀, hθ⟩ := scale_exponents history.1.1 hδ
  have hratio : flowLambda L βt ≤ flowLambda L βt / flowLambda L β₀ := by
    apply (le_div_iff₀ hlambda₀_pos).2
    exact mul_le_of_le_one_right hlambdat_pos.le hlambda₀_le_one
  calc
    _ ≤ (1 / 2 : ℝ) * flowLambda L βt ^ θ₀ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlambdat_pos hlambdat_le_one hθ)
        (by norm_num)
    _ ≤ (1 / 2 : ℝ) * (flowLambda L βt / flowLambda L β₀) ^ θ₀ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hlambdat_pos.le hratio hθ₀) (by norm_num)
    _ ≤ flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ :=
      mul_le_mul_of_nonneg_right hG₀ (Real.rpow_nonneg (div_nonneg hlambdat_pos.le hlambda₀_pos.le) _)
    _ ≤ flowG L βt := hcompare

end Z6

end
