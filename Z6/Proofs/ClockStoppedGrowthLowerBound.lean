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
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.AttachmentRateVolumeShellTail

/-!
# Lower bound for the growth on the stopped interval

Conditional on `stopped_scale_window`: the reciprocal comparison with the entry time gives
`G ≥ (1/2) λ^θ₀` and `θ₀ ≤ 2/7 + δ/8`, `λ ≤ 1`.
-/

public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology

namespace Z6

/-- The exponent is `δ/8`. -/
theorem clock_stopped_growth_lower_bound_of_inputs
    (h_stopped_scale_window :
    ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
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
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ cₑ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        cₑ * flowLambda L β ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β := by
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₀, hL₀⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  obtain ⟨L₁, hL₁⟩ := Auxiliary269.exists_entryJ_small hc₀ one_pos
  refine ⟨1 / 2, by norm_num, max (max L₀ L₁) 1, ?_⟩
  intro L hL T hist _hcl β hβ hs hT
  have hL0 : L₀ ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hL1 : L₁ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hL1' : 1 ≤ L := (le_max_right _ _).trans hL
  obtain ⟨hA, hB, hC⟩ := hL₀ L hL0 T hist
  have hδ := hist.1.2.1
  have hδ' := hist.1.1
  have hentry_one : 1 ≤ entryS0 L := one_le_pow₀ (one_le_entryR hL1')
  have hβ12 : (1 / 2 : ℝ) ≤ β :=
    (hC β hβ (by linarith only [hs, hentry_one]) hT).1
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχpos := chiReal_pos hβ'
  have hy2 : (2 : ℝ) ≤ Real.exp (entryS0 L) :=
    (by linarith only [Real.add_one_le_exp (entryS0 L), hentry_one])
  have hyχ : Real.exp (entryS0 L) ≤ chiReal L β := by
    have : Real.exp (flowTime L β) = chiReal L β := Real.exp_log hχpos
    rw [← this]; exact Real.exp_le_exp.mpr hs
  obtain ⟨β₀, hβ₀le, hβ₀χ⟩ := Auxiliary293.exists_beta_chi hL1' hβ hβ12 hy2 hyχ
  have hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hβ₀le) hβ
  have ht₀ : flowTime L β₀ = entryS0 L := by
    rw [flowTime, hβ₀χ, Real.log_exp]
  have hentry := hist.2 β₀ hβ₀ (by linarith only [ht₀, hentry_one]) ht₀.le
  have hβ₀12 : (1 / 2 : ℝ) ≤ β₀ := hentry.2.2.2.1
  have hβ₀' : ENNReal.ofReal (β₀ : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hlam0 : 0 < flowLambda L β₀ := flowLambda_pos hL1' (by linarith only [hβ₀12]) hβ₀'
  have hlamt : 0 < flowLambda L β := flowLambda_pos hL1' (by linarith only [hβ12]) hβ'
  have hlam01 : flowLambda L β₀ ≤ 1 := hentry.2.2.1.trans (hL₁ L hL1 hL1')
  have hmono : flowLambda L β ≤ flowLambda L β₀ :=
    ((hB β hβ hs hT).2.2.1 β₀ hβ₀le (by linarith only [ht₀])).2.2.2
  have hgrow := ((hA β₀ hβ₀ ht₀ β hβ hs hT).2).2.1
  have hθ : (3 + δ) / (21 / 2 - δ) ≤ 2 / 7 + δ / 8 := by
    rw [div_le_iff₀ (by linarith only [hδ])]
    nlinarith only [hδ, hδ']
  have hθ0 : 0 ≤ (3 + δ) / (21 / 2 - δ) :=
    div_nonneg (by linarith only [hδ']) (by linarith only [hδ])
  have h1 : flowLambda L β ^ (2 / 7 + δ / 8 : ℝ) ≤ flowLambda L β ^ ((3 + δ) / (21 / 2 - δ)) :=
    Real.rpow_le_rpow_of_exponent_ge hlamt (hmono.trans hlam01) hθ
  have h2 : flowLambda L β ^ ((3 + δ) / (21 / 2 - δ)) ≤
      (flowLambda L β / flowLambda L β₀) ^ ((3 + δ) / (21 / 2 - δ)) := by
    apply Real.rpow_le_rpow hlamt.le _ hθ0
    rw [le_div_iff₀ hlam0]
    nlinarith only [hlamt, hlam01]
  have h3 : (1 / 2 : ℝ) ≤ flowG L β₀ := hentry.1
  have h4 : 0 ≤ (flowLambda L β / flowLambda L β₀) ^ ((3 + δ) / (21 / 2 - δ)) :=
    Real.rpow_nonneg (div_nonneg hlamt.le hlam0.le) _
  calc 1 / 2 * flowLambda L β ^ (2 / 7 + δ / 8 : ℝ)
      ≤ 1 / 2 * (flowLambda L β / flowLambda L β₀) ^ ((3 + δ) / (21 / 2 - δ)) := by
        gcongr
        exact h1.trans h2
    _ ≤ flowG L β₀ * (flowLambda L β / flowLambda L β₀) ^ ((3 + δ) / (21 / 2 - δ)) :=
        mul_le_mul_of_nonneg_right h3 h4
    _ ≤ flowG L β := hgrow

end Z6

end
