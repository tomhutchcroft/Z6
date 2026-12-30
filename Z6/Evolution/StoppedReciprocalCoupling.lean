module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Foundations.FlowVariables

/-! # Stopped reciprocal coupling -/

public section

open MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

private theorem reciprocal_derivatives {L : ℕ} {δ x : ℝ} (hδ : δ ≤ 1e-5)
    (h : |timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 + 21 / 2| ≤ δ) :
    let speed := derivWithin (flowTime L) (Ici 0) x
    let slope := -(timeDeriv L (flowLambda L) x / flowLambda L x ^ 2)
    speed ≠ 0 ∧ HasDerivWithinAt (flowTime L) speed (Ici 0) x ∧
      HasDerivWithinAt (fun b => (flowLambda L b)⁻¹) (slope * speed) (Ici 0) x := by
  dsimp only
  have hratio : timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 ≠ 0 := by
    intro hz
    linarith only [(abs_le.mp h).2, hz, hδ]
  rw [timeDeriv] at hratio
  have hspeed : derivWithin (flowTime L) (Ici 0) x ≠ 0 := by
    intro hz
    exact hratio (by simp [hz])
  have hlambda : flowLambda L x ≠ 0 := by
    intro hz
    exact hratio (by simp [hz])
  have hlambda' : derivWithin (flowLambda L) (Ici 0) x ≠ 0 := by
    intro hz
    exact hratio (by simp [hz])
  refine ⟨hspeed, (differentiableWithinAt_of_derivWithin_ne_zero hspeed).hasDerivWithinAt, ?_⟩
  have hinv := (differentiableWithinAt_of_derivWithin_ne_zero hlambda').hasDerivWithinAt.fun_inv
    hlambda
  convert hinv using 1
  rw [timeDeriv]
  field_simp

set_option linter.unusedVariables false in
theorem stopped_reciprocal_coupling
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ := by
  refine ⟨0, ?_⟩
  intro L _ T history β₀ hβ₀ hstart βt hβt hstop hT
  by_cases heq : (β₀ : ℝ) = βt
  · simp [← heq, hstart]
  let I := uIcc (β₀ : ℝ) (βt : ℝ)
  have hnonneg (x : ℝ) (hx : x ∈ I) : 0 ≤ x :=
    (le_min β₀.coe_nonneg βt.coe_nonneg).trans hx.1
  have hmax : ENNReal.ofReal (max (β₀ : ℝ) βt) < criticalIntensity L := by
    rcases le_total (β₀ : ℝ) βt with h | h
    · simpa only [max_eq_right h, ENNReal.ofReal_coe_nnreal] using hβt
    · simpa only [max_eq_left h, ENNReal.ofReal_coe_nnreal] using hβ₀
  have hsub (x : ℝ) (hx : x ∈ I) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hmax
  have hmono : MonotoneOn (flowTime L) I := by
    intro x hx y hy hxy
    exact Real.log_le_log (chiReal_pos (hsub x hx))
      (ENNReal.toReal_mono (susceptibility_lt_top (hsub y hy)).ne
        (susceptibility_mono L (Real.toNNReal_le_toNNReal hxy)))
  have hs₀ : 0 ≤ entryS0 L := sq_nonneg _
  obtain ⟨_, hδ, _, hpb⟩ := history.1
  have hbound (x : ℝ) (hx : x ∈ I) :
      |timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 + 21 / 2| ≤ δ := by
    have ht := hmono.mapsTo_uIcc hx
    rw [hstart, uIcc_of_le hstop] at ht
    have hhalf : entryS0 L / 2 ≤ entryS0 L := by linarith only [hs₀]
    exact (hpb x (hnonneg x hx) (hsub x hx) (hhalf.trans ht.1) (ht.2.trans hT)).2.2.1
  let f := fun x : ℝ => (flowLambda L x)⁻¹
  let speed := fun x : ℝ => derivWithin (flowTime L) (Ici 0) x
  let slope := fun x : ℝ => -(timeDeriv L (flowLambda L) x / flowLambda L x ^ 2)
  have hd (x : ℝ) (hx : x ∈ I) :
      speed x ≠ 0 ∧ HasDerivWithinAt (flowTime L) (speed x) (Ici 0) x ∧
        HasDerivWithinAt f (slope x * speed x) (Ici 0) x :=
    reciprocal_derivatives hδ (hbound x hx)
  let a := min (β₀ : ℝ) βt
  let b := max (β₀ : ℝ) βt
  have hpos (x : ℝ) (hx : x ∈ Ioo a b) : Ici 0 ∈ nhds x :=
    Ici_mem_nhds ((le_min β₀.coe_nonneg βt.coe_nonneg).trans_lt hx.1)
  have hI : Icc a b ⊆ Ici (0 : ℝ) := fun x hx => hnonneg x hx
  obtain ⟨x, hx, hmean⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f
    (fun y => slope y * speed y) (min_lt_max.mpr heq)
    (fun y hy => (hd y hy).2.2.continuousWithinAt.mono hI)
    (fun y hy => (hd y (Ioo_subset_Icc_self hy)).2.2.hasDerivAt (hpos y hy))
    (flowTime L) speed
    (fun y hy => (hd y hy).2.1.continuousWithinAt.mono hI)
    (fun y hy => (hd y (Ioo_subset_Icc_self hy)).2.1.hasDerivAt (hpos y hy))
  have hsecant : (flowTime L βt - flowTime L β₀) * (slope x * speed x) =
      (f βt - f β₀) * speed x := by
    rcases le_total (β₀ : ℝ) βt with h | h
    · simpa only [min_eq_left h, max_eq_right h] using hmean
    · rw [min_eq_right h, max_eq_left h] at hmean
      linear_combination -hmean
  rw [← mul_assoc] at hsecant
  have hxI : x ∈ I := Ioo_subset_Icc_self hx
  have hchange := mul_right_cancel₀ (hd x hxI).1 hsecant
  have hlo : 21 / 2 - δ ≤ slope x := by
    dsimp only [slope]
    linarith only [(abs_le.mp (hbound x hxI)).2]
  have hhi : slope x ≤ 21 / 2 + δ := by
    dsimp only [slope]
    linarith only [(abs_le.mp (hbound x hxI)).1]
  have hgap : 0 ≤ flowTime L βt - flowTime L β₀ := sub_nonneg.mpr (hstart.le.trans hstop)
  have hlower := mul_le_mul_of_nonneg_left hlo hgap
  have hupper := mul_le_mul_of_nonneg_left hhi hgap
  change f β₀ + (21 / 2 - δ) * (flowTime L βt - entryS0 L) ≤ f βt ∧
    f βt ≤ f β₀ + (21 / 2 + δ) * (flowTime L βt - entryS0 L)
  rw [← hstart]
  constructor
  · linarith only [hlower, hchange]
  · linarith only [hupper, hchange]

end Z6

end
