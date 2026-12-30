module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux3
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux4
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.CommonBoundaryWeightForm

/-!
# Polynomial merger forms: the attachment rate in the volume-biased law

`Ê D₁ = 1`, `Ê D₁² = 1 + η₁` and the Cauchy-Schwarz bound `Ê[D₁ φ] ≤ (1+η₁)^(1/2) (Ê φ²)^(1/2)`.
-/

public section

open MeasureTheory ProbabilityTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2671

open Auxiliary93

theorem amgm_ennreal (x y : ℝ≥0∞) (l : ℝ) (hl : 0 < l) :
    x * y ≤ ENNReal.ofReal (l / 2) * x ^ 2 + ENNReal.ofReal (1 / (2 * l)) * y ^ 2 := by
  have hc1 : ENNReal.ofReal (l / 2) ≠ 0 := by simpa using hl
  have hc2 : ENNReal.ofReal (1 / (2 * l)) ≠ 0 := by simpa using hl
  by_cases hx : x = ⊤
  · subst hx
    simp [hc1]
  by_cases hy : y = ⊤
  · subst hy
    rw [ENNReal.top_pow (by norm_num), ENNReal.mul_top hc2, add_top]
    exact le_top
  have := amgm_enorm (x.toReal : ℂ) (y.toReal : ℂ) l hl
  rwa [enorm_real x hx, enorm_real y hy] at this

theorem vb_mul_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Set Site → ℝ≥0∞) (hF : volumeBiased L β (fun K => F K ^ 2) ≠ ⊤)
    (hG : volumeBiased L β (fun K => G K ^ 2) ≠ ⊤) :
    volumeBiased L β (fun K => F K * G K) ≤
      volumeBiased L β (fun K => F K ^ 2) ^ (1 / 2 : ℝ) *
        volumeBiased L β (fun K => G K ^ 2) ^ (1 / 2 : ℝ) := by
  refine enn_cs_of_amgm hF hG fun l hl => ?_
  calc volumeBiased L β (fun K => F K * G K)
      ≤ volumeBiased L β (fun K => ENNReal.ofReal (l / 2) * F K ^ 2 +
          ENNReal.ofReal (1 / (2 * l)) * G K ^ 2) :=
        vb_mono hβ fun K => amgm_ennreal _ _ l hl
    _ = _ := by
      rw [vb_add hβ, vb_const_mul hβ, vb_const_mul hβ]

theorem vb_D_eq_one {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K)) = 1 := by
  have hG : 0 < flowG L β := Auxiliary45.flowG_pos_of_attachment_mean hβ hmean
  have hb := Auxiliary45.finLift_attachRate_one_bounds hL hβ hG
  have h := Auxiliary49.volumeBiasedReal_eq_toReal hβ (finLift (attachRate L β 1)) fun K => (hb K).1
  rw [hmean] at h
  have hne : volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := volumeBiased L β (fun _ => ENNReal.ofReal (flowG L β)⁻¹)) ?_
      (vb_mono hβ fun K => ENNReal.ofReal_le_ofReal (hb K).2)
    have := vb_const_mul hβ (ENNReal.ofReal (flowG L β)⁻¹) (fun _ => 1)
    simp only [mul_one] at this
    rw [this, Auxiliary265.volumeBiased_one hβ, mul_one]
    exact ENNReal.ofReal_ne_top
  rw [← ENNReal.ofReal_toReal hne, ← h, ENNReal.ofReal_one]

theorem vb_D_sq {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) ^ 2) =
      1 + eta1 L β ∧
    eta1 L β < ⊤ := by
  have hG : 0 < flowG L β := Auxiliary45.flowG_pos_of_attachment_mean hβ hmean
  have hb := Auxiliary45.finLift_attachRate_one_bounds hL hβ hG
  have hD1 := vb_D_eq_one hL hβ hmean
  have hone := Auxiliary265.volumeBiased_one hβ (L := L)
  have heta : eta1 L β = volumeBiased L β (finLift fun A => ENNReal.ofReal
      ((attachRate L β 1 A - 1) ^ 2)) := by
    rw [eta1, hmean]
  have key : volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) ^ 2 + 1) =
      volumeBiased L β (fun K => finLift (fun A => ENNReal.ofReal
          ((attachRate L β 1 A - 1) ^ 2)) K +
        2 * ENNReal.ofReal (finLift (attachRate L β 1) K)) := by
    refine vb_congr_fin hβ fun A => ?_
    rw [finLift_coe, finLift_coe]
    have h0 : 0 ≤ attachRate L β 1 A := by
      have := (hb (A : Set Site)).1
      rwa [finLift_coe] at this
    rw [← ENNReal.ofReal_pow h0, show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity)
      (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    ring
  rw [vb_add hβ, vb_add hβ, vb_const_mul hβ, hD1, hone, ← heta] at key
  have hfin : volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) ^ 2) ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := volumeBiased L β (fun _ => ENNReal.ofReal ((flowG L β)⁻¹ ^ 2))) ?_
      (vb_mono hβ fun K => ?_)
    · have := vb_const_mul hβ (ENNReal.ofReal ((flowG L β)⁻¹ ^ 2)) (fun _ => 1)
      simp only [mul_one] at this
      rw [this, hone, mul_one]
      exact ENNReal.ofReal_ne_top
    · rw [← ENNReal.ofReal_pow (hb K).1]
      exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hb K).1 (hb K).2 2)
  have hetafin : eta1 L β ≠ ⊤ := by
    intro h
    rw [h] at key
    simp only [top_add, mul_one] at key
    exact (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.one_ne_top⟩) key
  refine ⟨?_, lt_top_iff_ne_top.mpr hetafin⟩
  have h3 : volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) ^ 2) + 1 =
      (1 + eta1 L β) + 1 := by
    rw [key]
    rw [mul_one, show (2 : ℝ≥0∞) = 1 + 1 from one_add_one_eq_two.symm]
    ring
  exact (ENNReal.add_left_inj ENNReal.one_ne_top).mp h3

theorem B_le_eta {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
    (f : Set Site → ℂ) (hU : volumeBiased L β (fun K => ‖f K‖ₑ ^ 4) ≠ ⊤) :
    Bq L β (fun K => ‖f K‖ₑ ^ 2) ≤ (1 + eta1 L β) ^ (1 / 2 : ℝ) *
      volumeBiased L β (fun K => ‖f K‖ₑ ^ 4) ^ (1 / 2 : ℝ) := by
  obtain ⟨h1, h2⟩ := vb_D_sq hL hβ hmean
  rw [Bq_eq]
  have := vb_mul_le hβ (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K))
    (fun K => ‖f K‖ₑ ^ 2) (by rw [h1]; exact (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, h2⟩).ne)
    (by simpa only [← pow_mul] using hU)
  rw [h1] at this
  simpa only [← pow_mul] using this

end Auxiliary2671
end Z6
