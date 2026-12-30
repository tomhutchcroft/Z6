module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Foundations.FlowVariables

/-!
# One-contact polynomial moments: stopped-history facts and elementary algebra

Positivity facts on the stopped interval, and the real inequality that turns
`(1 + t) G⁻¹ B^e` into a multiple of `λ^(-2)`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary530

theorem stopped_facts {L : ℕ} (hL : 1 ≤ L) {δ M c₀ : ℝ} {K K' : ℕ → ℝ} {T : ℝ}
    (H : EntryHistory L δ M c₀ K K' T) (hc₀ : 0 < c₀) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (hT : flowTime L β ≤ T) :
    0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < flowLambda L β ∧ flowLambda L β ≤ c₀⁻¹ ∧
      0 ≤ zetaReal L β ∧ 0 ≤ clockScale L β ∧ flowB L β ≤ M ∧ 0 ≤ flowB L β ∧
      0 ≤ flowTime L β := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hG := Auxiliary282.flowG_pos_stopped hL H hβ hs hT
  have hχ := chiReal_pos hβ'
  obtain ⟨hb12, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL H hβ hs hT
  have hx : (0 : ℝ) < β := by linarith
  have hl := flowLambda_pos hL hx hβ'
  have hJ : entryJ L ≤ 1 := by
    unfold entryJ
    have : (1 : ℝ) ≤ (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos hL
    exact inv_le_one_of_one_le₀ this
  have hlam' : flowLambda L β ≤ c₀⁻¹ := by
    refine hlam.trans ?_
    calc c₀⁻¹ * entryJ L ≤ c₀⁻¹ * 1 := mul_le_mul_of_nonneg_left hJ (by positivity)
      _ = c₀⁻¹ := mul_one _
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hJ0 := entryJ_pos hL
  have hκ : 0 ≤ clockScale L β := by
    unfold clockScale switchingFactor
    refine div_nonneg (mul_nonneg hG.le hχ.le) (div_nonneg hJ0.le ?_)
    have : 0 ≤ (β : ℝ) * entryJ L := mul_nonneg hx.le hJ0.le
    have := Real.add_one_le_exp ((β : ℝ) * entryJ L)
    linarith
  obtain ⟨-, -, hM, hpb⟩ := H.1
  have hs' : entryS0 L / 2 ≤ flowTime L β := by linarith [Auxiliary269.one_le_entryS0 hL]
  have hB := (hpb (β : ℝ) hx.le hβ' hs' hT).2.2.2.2
  have hB0 : 0 ≤ flowB L β := by
    unfold flowB
    exact div_nonneg (Real.sqrt_nonneg _) hG.le
  exact ⟨hG, hχ, hl, hlam', hζ.le, hκ, hB, hB0, flowTime_nonneg hβ'⟩

theorem alg_scale {t lam G B Ct cw Λ M C : ℝ} (e : ℕ)
    (hlam : 0 < lam) (hΛ : lam ≤ Λ) (ht0 : 0 ≤ t) (ht : t ≤ Ct / lam)
    (hcw : 0 < cw) (hG : cw * lam ^ (0.287 : ℝ) ≤ G) (hB0 : 0 ≤ B) (hBM : B ≤ M)
    (hC : 0 ≤ C) :
    C * (1 + t) * G⁻¹ * B ^ e ≤
      (C * (Λ + Ct) * cw⁻¹ * M ^ e * Λ ^ (1 - 0.287 : ℝ)) * lam ^ (-(2 : ℝ)) := by
  have hGpos : 0 < cw * lam ^ (0.287 : ℝ) := mul_pos hcw (Real.rpow_pos_of_pos hlam _)
  have hCt : 0 ≤ Ct := by
    have := ht0.trans ht
    have h2 : 0 ≤ Ct / lam := this
    exact (div_nonneg_iff.mp h2).elim (fun h => h.1) (fun h => absurd h.2 (not_le.mpr hlam))
  have h1 : (1 + t) ≤ (Λ + Ct) / lam := by
    have : t * lam ≤ Ct := by
      calc t * lam ≤ Ct / lam * lam := mul_le_mul_of_nonneg_right ht hlam.le
        _ = Ct := div_mul_cancel₀ _ hlam.ne'
    rw [le_div_iff₀ hlam]
    nlinarith
  have h2 : G⁻¹ ≤ (cw * lam ^ (0.287 : ℝ))⁻¹ := inv_anti₀ hGpos hG
  have h3 : B ^ e ≤ M ^ e := pow_le_pow_left₀ hB0 hBM e
  have hΛ0 : 0 < Λ := hlam.trans_le hΛ
  have h4 : lam ^ (1 - 0.287 : ℝ) ≤ Λ ^ (1 - 0.287 : ℝ) :=
    Real.rpow_le_rpow hlam.le hΛ (by norm_num)
  have hid : lam ^ (-(2 : ℝ)) * lam ^ (1 - 0.287 : ℝ) = (lam * lam ^ (0.287 : ℝ))⁻¹ := by
    rw [← Real.rpow_add hlam]
    have : (lam * lam ^ (0.287 : ℝ))⁻¹ = lam ^ (-(1 + 0.287 : ℝ)) := by
      rw [Real.rpow_neg hlam.le, Real.rpow_add hlam, Real.rpow_one]
    rw [this]
    congr 1
    norm_num
  have hlp : 0 < lam ^ (0.287 : ℝ) := Real.rpow_pos_of_pos hlam _
  have hGp : 0 < G := hGpos.trans_le hG
  have hGi : 0 ≤ G⁻¹ := inv_nonneg.2 hGp.le
  have hq : 0 ≤ C * (Λ + Ct) * cw⁻¹ * M ^ e :=
    mul_nonneg (mul_nonneg (mul_nonneg hC (by linarith)) (inv_nonneg.2 hcw.le))
      (pow_nonneg (hB0.trans hBM) e)
  have hm2 : 0 < lam ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hlam _
  calc C * (1 + t) * G⁻¹ * B ^ e
      ≤ C * ((Λ + Ct) / lam) * (cw * lam ^ (0.287 : ℝ))⁻¹ * M ^ e := by
        gcongr
    _ = (C * (Λ + Ct) * cw⁻¹ * M ^ e) * (lam * lam ^ (0.287 : ℝ))⁻¹ := by
        field_simp
    _ = (C * (Λ + Ct) * cw⁻¹ * M ^ e) * (lam ^ (-(2 : ℝ)) * lam ^ (1 - 0.287 : ℝ)) := by
        rw [hid]
    _ ≤ (C * (Λ + Ct) * cw⁻¹ * M ^ e) * (lam ^ (-(2 : ℝ)) * Λ ^ (1 - 0.287 : ℝ)) := by
        gcongr
    _ = _ := by ring

theorem one_const_eq_pair (L : ℕ) (β : ℝ≥0) (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    rootBracket L β (fun ω A =>
      ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
        (A.encard : ℝ≥0∞) * ∑' b : A, ∑' c : F.val,
          ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) * ∑' _y : F.val, f A F) =
    rootBracket L β (fun ω A =>
      ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
        (A.encard : ℝ≥0∞) * ((F : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A F * f A F) := by
  unfold rootBracket
  refine lintegral_congr fun ω => ?_
  congr 1
  refine tsum_congr fun F => ?_
  rw [ENNReal.tsum_set_const]
  have h : (∑' b : (cluster ω 0), ∑' c : F.val,
      ENNReal.ofReal (interaction L ((c : Fin 6 → ℤ) - b)) *
        ((F.val.encard : ℝ≥0∞) * f (cluster ω 0) F)) =
      mergeRate L (cluster ω 0) F * ((F.val.encard : ℝ≥0∞) * f (cluster ω 0) F) := by
    unfold mergeRate
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun b => ?_
    rw [← ENNReal.tsum_mul_right]
  rw [h]
  ring

theorem final_calc {num susc : ℝ≥0∞} {χ G Cs Cm t Bp C : ℝ} (hχ : 0 < χ) (hG : 0 < G)
    (ht : 0 ≤ t) (hB : 0 ≤ Bp) (hCs : 0 ≤ Cs) (hsusc : susc = ENNReal.ofReal χ)
    (h : num ≤ ENNReal.ofReal (Cs * χ * (1 + t) * Bp) * (susc * ENNReal.ofReal Cm))
    (hC : Cs * Cm ≤ C) :
    num / ENNReal.ofReal (G * χ ^ 2) ≤ ENNReal.ofReal (C * (1 + t) * G⁻¹ * Bp) := by
  refine (ENNReal.div_le_div_right h _).trans ?_
  rw [hsusc, ← ENNReal.ofReal_mul hχ.le, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : Cs * χ * (1 + t) * Bp * (χ * Cm) / (G * χ ^ 2) = Cs * Cm * (1 + t) * G⁻¹ * Bp := by
    field_simp
  rw [h1]
  have : 0 ≤ (1 + t) * G⁻¹ * Bp := by positivity
  calc Cs * Cm * (1 + t) * G⁻¹ * Bp = (Cs * Cm) * ((1 + t) * G⁻¹ * Bp) := by ring
    _ ≤ C * ((1 + t) * G⁻¹ * Bp) := mul_le_mul_of_nonneg_right hC this
    _ = _ := by ring

end Auxiliary530
end Z6

end
