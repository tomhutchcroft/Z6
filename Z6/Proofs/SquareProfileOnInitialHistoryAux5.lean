module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.FlowVariables
import Z6.Proofs.SquareProfileOnInitialHistoryAux
import Z6.Proofs.LargeContactLowFrequencyCap
public import Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Assembly.PhiBounds
import all Z6.Foundations.SquareDiagram

/-!
# Window comparisons

Comparison of the correlation length along a window, from the bound on the rate of the scale S.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2980

open Auxiliary265

/-- The correlation length changes by at most `exp((1 + B) Δ / 2)` over a clock interval `Δ`. -/
theorem xi_compare {L : ℕ} (hL : 1 ≤ L) {b β : ℝ≥0} (hbβ : b ≤ β) (hb0 : 0 < (b : ℝ))
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {B : ℝ}
    (hG : ∀ x ∈ Icc (b : ℝ) β, 0 < flowG L x) (hu : ∀ x ∈ Icc (b : ℝ) β, |uRate L x| ≤ B) :
    corrLength L β ≤
      Real.exp ((1 + B) * (flowTime L β - flowTime L b) / 2) * corrLength L b := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hbR : (b : ℝ) ≤ β := NNReal.coe_le_coe.mpr hbβ
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hbR).trans_lt hβ'
  have hχb := chiReal_pos hb'
  have hχβ := chiReal_pos hβ'
  have hSb := flowS_pos hL hb0 hb'
  have hSβ := flowS_pos hL (hb0.trans_le hbR) hβ'
  have hv := logS_variation hL hbR hb0 hβ' hG hu
  have hB : 0 ≤ B := le_trans (abs_nonneg _) (hu b ⟨le_rfl, hbR⟩)
  have hΔ : 0 ≤ flowTime L β - flowTime L b := by
    unfold flowTime
    rw [sub_nonneg]
    exact Real.log_le_log hχb (by
      simp only [chiReal_coe]
      exact ENNReal.toReal_mono (susceptibility_lt_top hβ).ne (susceptibility_mono L hbβ))
  rw [abs_of_nonneg hΔ] at hv
  have hlogS : Real.log (flowS L β) - Real.log (flowS L b) ≤
      (flowTime L β - flowTime L b) * B := (le_abs_self _).trans hv
  have hS : flowS L β ≤ flowS L b * Real.exp ((flowTime L β - flowTime L b) * B) := by
    have h := Real.exp_le_exp.mpr (show Real.log (flowS L β) ≤
      Real.log (flowS L b) + (flowTime L β - flowTime L b) * B by linarith only [hlogS])
    rwa [Real.exp_log hSβ, Real.exp_add, Real.exp_log hSb] at h
  have hχ : chiReal L β = chiReal L b * Real.exp (flowTime L β - flowTime L b) := by
    unfold flowTime
    rw [Real.exp_sub, Real.exp_log hχβ, Real.exp_log hχb]
    field_simp
  have hxi (c : ℝ≥0) (hc : 0 < chiReal L c) : xiSqReal L c = flowS L c * chiReal L c := by
    unfold flowS
    field_simp
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.exp_pos _).le (corrLength_nonneg _ _))
  rw [mul_pow, corrLength_sq, corrLength_sq, ← Real.exp_nat_mul, hxi β hχβ, hxi b hχb, hχ]
  calc flowS L β * (chiReal L b * Real.exp (flowTime L β - flowTime L b))
      ≤ (flowS L b * Real.exp ((flowTime L β - flowTime L b) * B)) *
          (chiReal L b * Real.exp (flowTime L β - flowTime L b)) := by
        gcongr
    _ = _ := by
        rw [show ((2 : ℕ) : ℝ) * ((1 + B) * (flowTime L β - flowTime L b) / 2) =
          (flowTime L β - flowTime L b) * B + (flowTime L β - flowTime L b) by push_cast; ring,
          Real.exp_add]
        ring

theorem half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

theorem of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  have hh := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] using hh

theorem projection_bound {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : UnitAddTorus (Fin 6))
    (f : Set (Fin 6 → ℤ) → ℂ) (hf : nsq L b f ≤ 1) :
    nsq L b (markProjection L b k f) ≤ 1 := by
  let u := normalizedMark L b k
  obtain ⟨_, _, h₀, h₁⟩ := phi_bounds hL hb k
  have hu : nsq L b u = 1 := nsq_normalizedMark hb k (h₀.trans_le h₁)
  have h := norm_inner_le hb (show nsq L b u ≠ ⊤ by simp [hu])
    (ne_top_of_le_ne_top ENNReal.one_ne_top hf)
  rw [hu, ENNReal.toReal_one, Real.one_rpow, one_mul] at h
  have hf' : (nsq L b f).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hf
  have hle := h.trans (Real.rpow_le_one ENNReal.toReal_nonneg hf' (by norm_num))
  change nsq L b (fun A => clusterInner L b u f * u A) ≤ 1
  rw [nsq_const_mul hb, hu, mul_one]
  have ht : (‖clusterInner L b u f‖₊ : ℝ≥0∞) ≤ 1 := by
    change ‖clusterInner L b u f‖ₑ ≤ 1
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hle
  simpa using pow_le_pow_left' ht 2

theorem op_block_le {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : UnitAddTorus (Fin 6))
    (hψ : F22.psiAtFrequency L b k ^ 2 ≤ 1 / 1000)
    (herr : F22.clusterOperatorNorm L b k (fun f => markedBlock L b (fun _ _ _ _ => 1) f -
      (F22.psiAtFrequency L b k ^ 2) • markProjection L b k f) ≤ ENNReal.ofReal (1 / 200)) :
    F22.clusterOperatorNorm L b k (markedBlock L b (fun _ _ _ _ => 1)) ≤ 1 / 100 := by
  let B := markedBlock L b (fun _ _ _ _ => 1)
  let a := F22.psiAtFrequency L b k ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  refine iSup_le fun f => iSup_le fun hf => ?_
  let u := markProjection L b k f.1
  have hf' : nsq L b f.1 ≤ 1 := by
    rw [← half_sq (nsq L b f.1)]
    change nsq L b f.1 ^ (1 / 2 : ℝ) ≤ 1 at hf
    simpa only [one_pow] using pow_le_pow_left' hf 2
  have hu : nsq L b u ≤ 1 := projection_bound hL hb k _ hf'
  have hsu : nsq L b (a • u) ≤ ENNReal.ofReal (1 / 200) ^ 2 := by
    simp only [Pi.smul_def, Complex.real_smul]
    rw [nsq_const_mul hb]
    refine (mul_le_of_le_one_right' hu).trans (pow_le_pow_left' ?_ 2)
    change ‖(a : ℂ)‖ₑ ≤ _
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ha]
    exact ENNReal.ofReal_le_ofReal (hψ.trans (by norm_num))
  have he : nsq L b (B f.1 - a • u) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (1 / 200) :=
    by
      unfold F22.clusterOperatorNorm at herr
      refine le_trans ?_ herr
      refine le_iSup_of_le f ?_
      refine le_iSup_of_le hf ?_
      exact le_rfl
  have he' := pow_le_pow_left' he 2
  rw [half_sq] at he'
  apply of_sq_le
  change (nsq L b (B f.1) ^ (1 / 2 : ℝ)) ^ 2 ≤ _
  rw [half_sq]
  have hadd : nsq L b (B f.1) ≤ 2 * nsq L b (B f.1 - a • u) + 2 * nsq L b (a • u) := by
    have h := nsq_add_le hb (B f.1 - a • u) (a • u)
    simpa only [Pi.sub_apply, sub_add_cancel] using h
  refine hadd.trans ((add_le_add (mul_le_mul_right he' 2) (mul_le_mul_right hsu 2)).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div]

/-- The square diagram is finite below criticality. -/
theorem square_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) * twoPoint L β (-z)) < ⊤ := by
  have hχ := susceptibility_lt_top hβ
  have hc : ∀ y, Auxiliary22.convT L β y ≤ susceptibility L β := fun y => by
    rw [← tsum_twoPoint]
    unfold Auxiliary22.convT
    exact tsum_le_tsum fun x => mul_le_of_le_one_right zero_le (twoPoint_le_one L β _)
  have hsum : ∑' y, Auxiliary22.convT L β (-y) = susceptibility L β * susceptibility L β := by
    rw [show ∑' y, Auxiliary22.convT L β (-y) = ∑' y, Auxiliary22.convT L β y from
      (Equiv.neg (Fin 6 → ℤ)).tsum_eq (fun y => Auxiliary22.convT L β y)]
    unfold Auxiliary22.convT
    rw [tsum_comm]
    simp_rw [ENNReal.tsum_mul_left]
    simp_rw [show ∀ x : Fin 6 → ℤ, (∑' y, twoPoint L β (y - x)) = susceptibility L β from fun x => by
      rw [← tsum_twoPoint]
      exact (Equiv.subRight x).tsum_eq (fun y => twoPoint L β y)]
    rw [ENNReal.tsum_mul_right, tsum_twoPoint]
  rw [Auxiliary22.enn_quad]
  calc ∑' y, Auxiliary22.convT L β y * Auxiliary22.convT L β (-y)
      ≤ ∑' y, susceptibility L β * Auxiliary22.convT L β (-y) :=
        tsum_le_tsum fun y => by gcongr; exact hc y
    _ = susceptibility L β * (susceptibility L β * susceptibility L β) := by
        rw [ENNReal.tsum_mul_left, hsum]
    _ < ⊤ := ENNReal.mul_lt_top hχ (ENNReal.mul_lt_top hχ hχ)

end Auxiliary2980
end Z6
