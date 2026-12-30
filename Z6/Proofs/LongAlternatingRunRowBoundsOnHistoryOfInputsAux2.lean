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
import all Z6.Proofs.UnmarkedRunFrequencyIntegralAux
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Long alternating run rows on a history: the frequency integral at the history scale

The history block has the wide-ball profile on the ball of radius twice the scale j to the power
minus one over 128, the tail bound beyond it and the integrated Hilbert-Schmidt bound, so the
integral estimate is run at d equal to j.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2974
namespace UnmarkedRunFrequencyIntegral

private theorem of_profile_d {L : ℕ} {β : ℝ≥0} {θ : Freq} {q : ℕ}
    {A B d : ℝ} (hq : 352 ≤ q) (hd : 0 < d) (hA : 0 < A)
    (hB : 2 * (1 + A) ≤ B)
    (h : blockNorm L β θ ≤ ENNReal.ofReal
      (F22.psiAtFrequency L β θ ^ 2 + A * d ^ (1 / 288 : ℝ))) :
    blockNorm L β θ ≤ ENNReal.ofReal (B * d ^ (1 / 288 : ℝ)) ∨
    blockNorm L β θ ^ q ≤ ENNReal.ofReal B ^ q *
      ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2) ^ 2 := by
  let x := d ^ (1 / 288 : ℝ)
  let y := F22.psiAtFrequency L β θ ^ 2
  have hx : 0 ≤ x := by unfold x; positivity
  have hy : 0 ≤ y := sq_nonneg _
  rcases le_total y (A * x) with hxy | hxy
  · left
    refine h.trans (ENNReal.ofReal_le_ofReal ?_)
    change y + A * x ≤ B * x
    nlinarith [mul_le_mul_of_nonneg_right hB hx]
  · right
    have hy₁ : ENNReal.ofReal y ≤ 1 := by
      rw [← ENNReal.ofReal_one]
      apply ENNReal.ofReal_le_ofReal
      unfold y F22.psiAtFrequency
      rw [Auxiliary460.psi_eq]
      exact pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity)))
    have hu : blockNorm L β θ ≤ ENNReal.ofReal (B * y) := by
      refine h.trans (ENNReal.ofReal_le_ofReal ?_)
      change y + A * x ≤ B * y
      nlinarith [mul_le_mul_of_nonneg_right (show 2 ≤ B by linarith) hy]
    refine (pow_le_pow_left' hu q).trans ?_
    rw [ENNReal.ofReal_mul (by linarith : 0 ≤ B), mul_pow]
    exact mul_le_mul_right (pow_le_pow_right_of_le_one' hy₁ (by omega : 2 ≤ q)) _

/-- Integrate the two pointwise frequency estimates at the scale d. -/
private theorem run_integral_d (q : ℕ) (hq : 352 ≤ q)
    (A E D c : ℝ) (hA : 0 < A) (hE : 0 < E) (hD : 0 < D) (hc : 0 < c) :
    ∃ C' > (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0} {d : ℝ},
      1 ≤ L → 0 < β → (β : ℝ≥0∞) < criticalIntensity L →
      0 < corrLength L β → 0 < d → d ≤ 1 →
      c * d ^ (0.287 : ℝ) ≤ flowG L β →
      (∀ θ, torusFreqNorm θ * corrLength L β ≤ d ^ (-1 / 128 : ℝ) →
        blockNorm L β θ ≤ ENNReal.ofReal (A * d ^ (1 / 288 : ℝ)) ∨
        blockNorm L β θ ^ q ≤ ENNReal.ofReal A ^ q *
          ENNReal.ofReal (F22.psiAtFrequency L β θ ^ 2) ^ 2) →
      (∀ θ, d ^ (-1 / 128 : ℝ) < torusFreqNorm θ * corrLength L β →
        blockNorm L β θ ≤ ENNReal.ofReal (E * d ^ (1 / 288 : ℝ))) →
      (let hsB θ := volumeBiased L β (finLift fun U => volumeBiased L β (finLift fun V =>
        ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
          markedContactKernel L β (fun _ _ _ _ => 1) U (V.image (· + z))) /
          ((flowG L β ^ 2 * chiReal L β * U.card * V.card : ℝ) : ℂ)‖ₑ ^ 2))
       (∫⁻ θ, hsB θ ∂nuMeasure L β) ≤ ENNReal.ofReal (D / flowG L β ^ 4)) →
      let sq := fun (v : Set (Fin 6 → ℤ) → ℂ) => volumeBiased L β (fun U => ‖v U‖ₑ ^ 2)
      let B := markedBlock L β (fun _ _ _ _ => 1)
      let op := fun θ => ⨆ (v : clusterHilbert L β θ) (_ : sq v.val ≤ 1),
        (sq (B v.val)) ^ (1 / 2 : ℝ)
      let ν := nuMeasure L β
      let h := fun θ => op θ ^ q
      (∫⁻ θ, h θ ∂ν) ≤ ENNReal.ofReal C' := by
  let P := (576 * 216 : ℝ) ^ 2
  let U := A ^ q * (P + 1)
  let V := D * E ^ (q - 2)
  let C := U + V
  let C' := C * 2 + C * (c ^ 4)⁻¹
  have hU : 0 < U := by dsimp only [U, P]; positivity
  have hV : 0 < V := by dsimp only [V]; positivity
  have hC : 0 < C := add_pos hU hV
  refine ⟨C', by dsimp only [C']; positivity, ?_⟩
  intro L β d hL hb hβ hξ hd hd₁ hg hwide htail hhs sq B op ν h
  let G := flowG L β
  have hq₂ : 2 ≤ q := by omega
  let ball := {θ : Freq | torusFreqNorm θ * corrLength L β ≤ d ^ (-1 / 128 : ℝ)}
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
      exact (hs_square_le hL p).trans_eq (hs_square_eq hβ θ)) hhs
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
    exact mul_le_mul_of_nonneg_left (gain_of_scale hq hd hd₁ hc hg) hC.le
  have hexp : 0 ≤ (q : ℝ) / 288 - 6 / 128 := by
    have hq' : (352 : ℝ) ≤ q := by exact_mod_cast hq
    linarith
  have hnearLe : C * (1 + d ^ ((q : ℝ) / 288 - 6 / 128)) ≤ C * 2 :=
    mul_le_mul_of_nonneg_left (show 1 + _ ≤ (2 : ℝ) by
      linarith only [Real.rpow_le_one hd.le hd₁ hexp]) hC.le
  rw [← lintegral_add_compl h (radius_measurable _ _)]
  calc
    _ ≤ ENNReal.ofReal (C * 2) + ENNReal.ofReal (C * (c ^ 4)⁻¹) :=
      add_le_add (hnear'.trans (ENNReal.ofReal_le_ofReal hnearLe))
        (hfar'.trans (ENNReal.ofReal_le_ofReal hgain))
    _ = ENNReal.ofReal C' := by rw [← ENNReal.ofReal_add (by positivity) (by positivity)]

/-- The integral of the 352nd power of the block norm from the history block at scale j. -/
theorem _root_.Z6.integral_352_on_history (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ D > (0 : ℝ), ∀ (L : ℕ) (β : ℝ≥0) (j : ℝ), 1 ≤ L → (β : ℝ≥0∞) < criticalIntensity L →
      (1 / 2 : ℝ) ≤ β → 0 < j → j ≤ 1 → c₀ ≤ flowG L β →
      (∀ θ, torusFreqNorm θ * corrLength L β ≤ 2 * j ^ (-(1 / 128 : ℝ)) →
        F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) →
      (∀ θ, j ^ (-(1 / 128 : ℝ)) < torusFreqNorm θ * corrLength L β →
        F22.clusterOperatorNorm L β θ (markedBlock L β (fun _ _ _ _ => 1)) ≤
          ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) →
      (∫⁻ θ, volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun D =>
          ‖(∑' z : Fin 6 → ℤ, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((flowG L β ^ 2 * chiReal L β * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
          ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * flowG L β ^ (-(4 : ℤ))) →
      (∫⁻ θ, (⨆ (v : clusterHilbert L β θ)
          (_ : volumeBiased L β (fun A => ‖v.val A‖ₑ ^ 2) ≤ 1),
        (volumeBiased L β (fun A => ‖markedBlock L β (fun _ _ _ _ => 1) v.val A‖ₑ ^ 2)) ^
          (1 / 2 : ℝ)) ^ 352 ∂nuMeasure L β) ≤ ENNReal.ofReal D := by
  obtain ⟨D, hD, hmain⟩ := run_integral_d 352 le_rfl (2 * (1 + C₀)) C₀ C₀ c₀
    (by positivity) hC₀ hC₀ hc₀
  refine ⟨D, hD, ?_⟩
  intro L β j hl hβ hhalf hj hj1 hG hprof htail hhs
  have hβ₀ : 0 < β := NNReal.coe_pos.mp (by linarith)
  obtain ⟨-, -, hξ, -⟩ := Auxiliary269.stopped_facts hl hβ hhalf
  have hscale : c₀ * j ^ (0.287 : ℝ) ≤ flowG L β :=
    (mul_le_of_le_one_right hc₀.le (Real.rpow_le_one hj.le hj1 (by norm_num))).trans hG
  refine hmain hl hβ₀ hβ hξ hj hj1 hscale ?_ ?_ ?_
  · intro θ hθ
    rw [neg_div] at hθ
    have h2 : torusFreqNorm θ * corrLength L β ≤ 2 * j ^ (-(1 / 128 : ℝ)) :=
      hθ.trans (le_mul_of_one_le_left (by positivity) (by norm_num))
    have hx := profile_norm_le hl hβ₀ hβ θ (by positivity) (hprof θ h2)
    exact of_profile_d (q := 352) le_rfl hj hC₀ le_rfl hx
  · intro θ hθ
    rw [neg_div] at hθ
    exact htail θ hθ
  · have e : C₀ * flowG L β ^ (-(4 : ℤ)) = C₀ / flowG L β ^ 4 := by
      simp [zpow_neg, div_eq_mul_inv]
    rw [e] at hhs
    exact hhs

end UnmarkedRunFrequencyIntegral
end Auxiliary2974
end Z6
