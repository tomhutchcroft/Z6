module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.FlowVariables
import Z6.Proofs.ClockStoppedScaleConsequencesAux

/-!
# Clock stopped scale consequences

Conditional form: the scale window (`base:window`) and the growth lower bound
(`clk:stopped-consequences#scale-lower-bound`) are premises.
-/

public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology

namespace Z6

/-- The final inverse-scale constant and the range threshold may depend on A. Conditional on
`stopped_scale_window` and `clock_stopped_growth_lower_bound`. -/
theorem clock_stopped_scale_consequences_of_inputs
    (h_stopped_scale_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
    (h_clock_stopped_growth_lower_bound : ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀)
    (_hc₀₁ : c₀ ≤ 1),
    ∃ cₑ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        cₑ * flowLambda L β ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β)
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
      ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let dlam := timeDeriv L (flowLambda L) β
          DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
          0 < lam ∧ 0 < clockScale L β ∧
          0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
          10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
          cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
          (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
            C_A * lam ^ A := by
  obtain ⟨cₑ, hcₑ, L₁, hgrow⟩ := h_clock_stopped_growth_lower_bound δ M_B c₀ K K' hc₀ hc₀₁
  refine ⟨11, cₑ, by norm_num, hcₑ, fun A => ?_⟩
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₂, hwin⟩ :=
    h_stopped_scale_window 0 (max A 1) le_rfl (lt_of_lt_of_le one_pos (le_max_right _ _))
      δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  have hCt1 : 0 < max Ct 1 := lt_of_lt_of_le one_pos (le_max_right _ _)
  refine ⟨Ca * max Ct 1 ^ (max A 1 - A), mul_pos hCa (Real.rpow_pos_of_pos hCt1 _),
    max (max L₁ L₂) 1, fun L hL T hE hB β hβ hs hT => ?_⟩
  have hL1 : 1 ≤ L := le_trans (le_max_right _ _) hL
  have hLa : L₁ ≤ L := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hL
  have hLb : L₂ ≤ L := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hL
  have hR := one_le_entryR hL1
  have hS1 : 1 ≤ entryS0 L := by
    unfold entryS0; nlinarith
  have hs0 : entryS0 L / 2 ≤ flowTime L β := by linarith
  obtain ⟨-, h2, h3⟩ := hwin L hLb T hE
  obtain ⟨hb1, -, hct, hcG, -, -, hinv⟩ := h3 β hβ hs0 hT
  obtain ⟨-, hsum, -⟩ := h2 β hβ hs hT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hβ0 : (0 : ℝ) < β := by linarith
  have hlam : 0 < flowLambda L β := flowLambda_pos hL1 hβ0 hβ'
  have hG : 0 < flowG L β :=
    lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hlam _)) hcG
  have hV : 0 < flowV L β := flowV_pos hβ'
  have hSp : 0 < flowS L β := flowS_pos hL1 hβ0 hβ'
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hdiffG := Auxiliary645.differentiableAt_flowG hβ0 hβ'
  have hdiffV := Auxiliary645.differentiableAt_flowV hβ0 hβ'
  have hdiffS := Auxiliary645.differentiableAt_flowS hβ0 hβ'
  have hrange : (0 : ℝ) < (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos hL1
  have hJ := entryJ_pos hL1
  have hexp : 0 < Real.exp ((β : ℝ) * entryJ L) - 1 := by
    have : 1 < Real.exp ((β : ℝ) * entryJ L) := Real.one_lt_exp_iff.2 (mul_pos hβ0 hJ)
    linarith
  have hsw : 0 < switchingFactor L β := by
    unfold switchingFactor; exact div_pos hJ hexp
  have hclock : 0 < clockScale L β := by
    unfold clockScale; exact div_pos (mul_pos hG hχ) hsw
  have hPB := hB.1.2.2.2 (β : ℝ) β.coe_nonneg hβ' hs hT
  obtain ⟨-, -, hd, -, -⟩ := hPB
  have hδ : δ ≤ 1e-5 := hB.1.2.1
  have hlam2 : 0 < flowLambda L β ^ 2 := pow_pos hlam 2
  have hd' := abs_le.1 hd
  have hdl1 : 10 * flowLambda L β ^ 2 ≤ -timeDeriv L (flowLambda L) β := by
    have h1 := hd'.2
    have h2 : timeDeriv L (flowLambda L) β / flowLambda L β ^ 2 ≤ -10 := by linarith
    rw [div_le_iff₀ hlam2] at h2
    linarith
  have hdl2 : -timeDeriv L (flowLambda L) β ≤ 11 * flowLambda L β ^ 2 := by
    have h1 := hd'.1
    have h2 : -11 ≤ timeDeriv L (flowLambda L) β / flowLambda L β ^ 2 := by linarith
    rw [le_div_iff₀ hlam2] at h2
    linarith
  have hup : flowLambda L β ≤ max Ct 1 := by
    have h1 : flowTime L β * flowLambda L β ≤ Ct := by
      rwa [le_div_iff₀ hlam, ] at hct
    have h2 : 1 ≤ flowTime L β := by linarith
    nlinarith [le_max_left Ct 1]
  have hpow : flowLambda L β ^ (max A 1) ≤
      max Ct 1 ^ (max A 1 - A) * flowLambda L β ^ A := by
    have e : flowLambda L β ^ (max A 1) = flowLambda L β ^ (max A 1 - A) * flowLambda L β ^ A := by
      rw [← Real.rpow_add hlam]; congr 1; ring
    rw [e]
    exact mul_le_mul_of_nonneg_right
      (Real.rpow_le_rpow hlam.le hup (sub_nonneg.2 (le_max_left _ _)))
      (Real.rpow_nonneg hlam.le _)
  intro lam dlam
  refine ⟨?_, ?_, ?_, ?_, hlam, hclock, mul_pos (mul_pos hrange hG) hχ, ?_, hdl1, ?_,
    hgrow L hLa T hE hB β hβ hs hT, ?_⟩
  · exact hdiffG.log hG.ne'
  · exact hdiffV.log hV.ne'
  · exact hdiffS.log hSp.ne'
  · have := (hdiffV.pow 2).div (hdiffS.pow 3) (pow_ne_zero 3 hSp.ne')
    exact this.const_mul continuumC4
  · linarith
  · exact hdl2
  · have h1 : (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
        Ca * flowLambda L β ^ (max A 1) := hinv
    calc _ ≤ Ca * flowLambda L β ^ (max A 1) := h1
      _ ≤ Ca * (max Ct 1 ^ (max A 1 - A) * flowLambda L β ^ A) :=
          mul_le_mul_of_nonneg_left hpow hCa.le
      _ = _ := by ring

end Z6

end
