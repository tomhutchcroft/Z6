module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.UnmarkedRunFrequencyIntegralOfInputsAux
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Frequency integral for unmarked runs on a history window -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2743

open Auxiliary2115.UnmarkedRunFrequencyIntegral

/-- The gain from the lower bound on `G` on the tail region. -/
theorem gain_hist {q : ℕ} (hq : 352 ≤ q) {g d c : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hc : 0 < c) (hg : c ≤ g) :
    g ^ (-(4 : ℤ)) * d ^ (((q : ℝ) - 2) / 288) ≤ (c ^ 4)⁻¹ := by
  have hg₀ : 0 < g := lt_of_lt_of_le hc hg
  have he : (0 : ℝ) ≤ ((q : ℝ) - 2) / 288 := by
    have hq' : (352 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  rw [zpow_neg]
  change (g ^ (4 : ℕ))⁻¹ * d ^ (((q : ℝ) - 2) / 288) ≤ _
  calc
    _ ≤ (c ^ 4)⁻¹ * 1 :=
      mul_le_mul (inv_anti₀ (by positivity) (pow_le_pow_left₀ hc.le hg 4))
        (Real.rpow_le_one hd.le hd₁ he) (by positivity) (by positivity)
    _ = _ := mul_one _

/-- Integrate the two pointwise frequency estimates at the scale `d`. -/
theorem run_integral_hist (q : ℕ) (hq : 352 ≤ q)
    (A E D c : ℝ) (hA : 0 < A) (hE : 0 < E) (hD : 0 < D) (hc : 0 < c) :
    ∃ C > (0 : ℝ), ∃ C' > (0 : ℝ), C * (c ^ 4)⁻¹ ≤ C' ∧ ∀ {L : ℕ} {β : ℝ≥0} {d : ℝ},
      1 ≤ L → 0 < β → (β : ℝ≥0∞) < criticalIntensity L →
      0 < corrLength L β → 0 < d → d ≤ 1 →
      c ≤ flowG L β →
      (∀ θ, torusFreqNorm θ * corrLength L β ≤ d ^ (-1 / 128 : ℝ) →
        F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1)) ≤ ENNReal.ofReal (A * d ^ (1 / 288 : ℝ)) ∨
        F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1)) ^ q ≤ ENNReal.ofReal A ^ q *
          ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2) ^ 2) →
      (∀ θ, d ^ (-1 / 128 : ℝ) < torusFreqNorm θ * corrLength L β →
        F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1)) ≤ ENNReal.ofReal (E * d ^ (1 / 288 : ℝ))) →
      (let hsB θ := volumeBiased L β (finLift fun U => volumeBiased L β (finLift fun V =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
          markedContactKernel L β (fun _ _ _ _ => 1) U (V.image (· + z))) /
          ((flowG L β ^ 2 * chiReal L β * U.card * V.card : ℝ) : ℂ)‖ₑ ^ 2))
       (∫⁻ θ, hsB θ ∂nuMeasure L β) ≤ ENNReal.ofReal (D * flowG L β ^ (-(4 : ℤ)))) →
      let G := flowG L β
      let sq := fun (v : Set (Fin 6 → ℤ) → ℂ) => volumeBiased L β (fun U => ‖v U‖ₑ ^ 2)
      let B := markedBlock L β (fun _ _ _ _ => 1)
      let op := fun θ => ⨆ (v : clusterHilbert L β θ) (_ : sq v.val ≤ 1),
        (sq (B v.val)) ^ (1 / 2 : ℝ)
      let ball := {θ | torusFreqNorm θ * corrLength L β ≤ d ^ (-1 / 128 : ℝ)}
      let ν := nuMeasure L β
      let h := fun θ => op θ ^ q
      (∫⁻ θ in ball, h θ ∂ν) ≤ ENNReal.ofReal (C * (1 + d ^ ((q : ℝ) / 288 - 6 / 128))) ∧
      (∫⁻ θ in ballᶜ, h θ ∂ν) ≤ ENNReal.ofReal (C * G ^ (-(4 : ℤ)) * d ^ (((q : ℝ) - 2) / 288)) ∧
      C * G ^ (-(4 : ℤ)) * d ^ (((q : ℝ) - 2) / 288) ≤ C' ∧
      (∫⁻ θ, h θ ∂ν) ≤ ENNReal.ofReal C' := by
  let P := (576 * 216 : ℝ) ^ 2
  let U := A ^ q * (P + 1)
  let V := D * E ^ (q - 2)
  let C := U + V
  let C' := C * 2 + C * (c ^ 4)⁻¹
  have hU : 0 < U := by dsimp only [U, P]; positivity
  have hV : 0 < V := by dsimp only [V]; positivity
  have hC : 0 < C := add_pos hU hV
  refine ⟨C, hC, C', by dsimp only [C']; positivity, le_add_of_nonneg_left (by positivity), ?_⟩
  intro L β d hL hb hβ hξ hd hd₁ hg hwide htail hhs G sq B op ball ν h
  have hq₂ : 2 ≤ q := by omega
  have hG₀ : 0 < G := lt_of_lt_of_le hc hg
  have hhs' : (∫⁻ θ, (volumeBiased L β (finLift fun U => volumeBiased L β (finLift fun V =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
          markedContactKernel L β (fun _ _ _ _ => 1) U (V.image (· + z))) /
          ((flowG L β ^ 2 * chiReal L β * U.card * V.card : ℝ) : ℂ)‖ₑ ^ 2))) ∂nuMeasure L β) ≤
      ENNReal.ofReal (D / G ^ 4) := by
    have he : D * G ^ (-(4 : ℤ)) = D / G ^ 4 := by
      rw [zpow_neg, div_eq_mul_inv]; norm_cast
    rw [← he]; exact hhs
  have hop (θ : Freq) : op θ = blockNorm L β θ := by
    unfold op blockNorm F22.clusterOperatorNorm
    congr with f
    exact iSup_congr_Prop (unit_ball_iff (sq f.1)).symm fun _ => rfl
  have hnear := inside_integral (q := q) hξ hd hA.le op fun θ hθ => by
    rw [hop]
    exact inside_bound hA (hwide θ hθ)
  have hfar := outside_integral hq₂ hd hE.le op _
    (fun θ hθ => (hop θ).symm ▸ htail θ hθ) (fun θ => by
      rw [hop θ]
      let p : Auxiliary386.Point L := (⟨β, hb, hβ⟩, θ)
      exact (hs_square_le hL p).trans_eq (hs_square_eq hβ θ)) hhs'
  have hnear' : (∫⁻ θ in ball, h θ ∂ν) ≤
      ENNReal.ofReal (C * (1 + d ^ ((q : ℝ) / 288 - 6 / 128))) := by
    refine hnear.trans (ENNReal.ofReal_le_ofReal ?_)
    let x := d ^ ((q : ℝ) / 288 - 6 / 128)
    change A ^ q * (P + x) ≤ C * (1 + x)
    have hx : 0 ≤ x := by unfold x; positivity
    calc
      _ ≤ A ^ q * ((P + 1) * (1 + x)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        nlinarith [mul_nonneg (show 0 ≤ P by unfold P; positivity) hx]
      _ = U * (1 + x) := by unfold U; ring
      _ ≤ C * (1 + x) :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hV.le) (by positivity)
  have hfar' : (∫⁻ θ in ballᶜ, h θ ∂ν) ≤
      ENNReal.ofReal (C * G ^ (-(4 : ℤ)) * d ^ (((q : ℝ) - 2) / 288)) := by
    refine hfar.trans (ENNReal.ofReal_le_ofReal ?_)
    change V * G ^ (-(4 : ℤ)) * d ^ (((q : ℝ) - 2) / 288) ≤ _
    gcongr
    exact le_add_of_nonneg_left hU.le
  have hgain : C * G ^ (-(4 : ℤ)) * d ^ (((q : ℝ) - 2) / 288) ≤ C * (c ^ 4)⁻¹ := by
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (gain_hist hq hd hd₁ hc hg) hC.le
  have hexp : 0 ≤ (q : ℝ) / 288 - 6 / 128 := by
    have hq' : (352 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hnearLe : C * (1 + d ^ ((q : ℝ) / 288 - 6 / 128)) ≤ C * 2 :=
    mul_le_mul_of_nonneg_left (show 1 + _ ≤ (2 : ℝ) by
      linarith only [Real.rpow_le_one hd.le hd₁ hexp]) hC.le
  refine ⟨hnear', hfar', hgain.trans (le_add_of_nonneg_left (by positivity)), ?_⟩
  rw [← lintegral_add_compl h (radius_measurable _ _)]
  calc
    _ ≤ ENNReal.ofReal (C * 2) + ENNReal.ofReal (C * (c ^ 4)⁻¹) :=
      add_le_add (hnear'.trans (ENNReal.ofReal_le_ofReal hnearLe))
        (hfar'.trans (ENNReal.ofReal_le_ofReal hgain))
    _ = ENNReal.ofReal C' := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- Pointwise estimate on the inner ball at the scale `d`. -/
theorem wide_hist {L : ℕ} {β : ℝ≥0} {θ : UnitAddTorus (Fin 6)} {q : ℕ} {d C₀ : ℝ}
    (hq : 352 ≤ q) (hL : 1 ≤ L) (hb : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : 0 < d) (hC : 0 < C₀)
    (h : F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * d ^ (1 / 288 : ℝ))) :
    F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1)) ≤
        ENNReal.ofReal (2 * (1 + C₀) * d ^ (1 / 288 : ℝ)) ∨
      F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1)) ^ q ≤
        ENNReal.ofReal (2 * (1 + C₀)) ^ q *
          ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2) ^ 2 := by
  have hx₀ : 0 ≤ d ^ (1 / 288 : ℝ) := by positivity
  have h' := profile_norm_le hL hb hβ θ (by positivity) h
  let x := d ^ (1 / 288 : ℝ)
  let y := F22.psiAtFrequency L β θ ^ 2
  have hy : 0 ≤ y := sq_nonneg _
  change blockNorm L β θ ≤ ENNReal.ofReal (y + C₀ * x) at h'
  change blockNorm L β θ ≤ ENNReal.ofReal (2 * (1 + C₀) * x) ∨
    blockNorm L β θ ^ q ≤ ENNReal.ofReal (2 * (1 + C₀)) ^ q * ENNReal.ofReal y ^ 2
  rcases le_total y (C₀ * x) with hxy | hxy
  · left
    refine h'.trans (ENNReal.ofReal_le_ofReal ?_)
    nlinarith [mul_nonneg hC.le hx₀]
  · right
    have hy₁ : ENNReal.ofReal y ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      unfold y F22.psiAtFrequency
      rw [Auxiliary460.psi_eq]
      exact pow_le_one₀ (by positivity)
        (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
    have hu : blockNorm L β θ ≤ ENNReal.ofReal (2 * (1 + C₀) * y) := by
      refine h'.trans (ENNReal.ofReal_le_ofReal ?_)
      nlinarith [mul_nonneg hC.le hy]
    refine (pow_le_pow_left' hu q).trans ?_
    rw [ENNReal.ofReal_mul (by linarith : 0 ≤ 2 * (1 + C₀)), mul_pow]
    exact mul_le_mul_right (pow_le_pow_right_of_le_one' hy₁ (by omega : 2 ≤ q)) _

end Auxiliary2743
end Z6
