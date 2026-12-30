module

import all Z6.Proofs.PositiveTwoContactKernelAndBoundaryAux
public import Mathlib
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux7
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux5
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux4
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.ShiftedRunFrequencyTailsAlt
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.ScalarFourierProfileComparison
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.LeadingMarkedTraceWordAux
import all Z6.Proofs.LeadingMarkedTraceWordAux2
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux5
import all Z6.Defs.Sec6
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux8
public import Z6.Proofs.TwoFrequencyMarkedCycleProfileAux8
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux2
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux6
import all Z6.Proofs.LeadingMarkedTraceWord
import Z6.Proofs.MarkedRowCrudeSquareBound
import all Z6.Proofs.MixedContactTranslationKernelBound
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux3
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux9
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileOnHistoryOfInputsAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileOnHistoryOfInputsAux2

/-! # Exterior integral and the wide-ball data at a free small parameter -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Pointwise

namespace Z6
namespace Auxiliary2707

open Auxiliary2984.TwoFrequencyMarkedCycleProfile
open Auxiliary1208 (Freq Shape)
open Auxiliary2974.WideBallTraceWordExpansion (Op mask sandwich_square good_shift mask_energy)
open Auxiliary2988.ShiftedRunFrequencyTails (op energy)
open Classical
variable {m L : ℕ} [NeZero m] {β : ℝ≥0} {d : ℝ}
noncomputable section

private def outerRegionD (L : ℕ) (β : ℝ≥0) (d : ℝ) :=
  {p : Freq | d ^ (-1/128 : ℝ) < torusFreqNorm p * corrLength L β}

private theorem exterior_integralD (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : 0 < d) (hm : 1424 ≤ 2*m)
    (D : ℝ≥0∞) {X : ℝ} (hX : 1 ≤ X)
    (h0 : Op L β 0 (mask L β D (fun _ => 1) (Auxiliary77.kernel L β 0)) X)
    (a b : Fin m → ℕ) (hdeg : ∑ j, (a j + b j) = 2) (i : Fin (2*m))
    (hbo : ∀ j, j ≠ Auxiliary170.half i → b j = 0) (k : Freq) (t : Fin m → ℕ → ℝ≥0)
    (ht : ∀ j n, t j n ≤ 1) (J : Finset (Fin m)) (hJ : J.card ≤ 1)
    (hout : ∀ j ∉ J, ∀ n, t j n = 1) (Ct : ℝ)
    (hf : ∀ p ∈ outerRegionD L β d, op L β p ≠ ⊤ ∧ op L β (p+k) ≠ ⊤)
    (htail : ∀ (n : ℕ) (s : Fin n → Bool) (a b : Bool), 350 ≤ n → n + 2 ≤ m →
       let freq := fun (θ : Freq) (u : Bool) => if u then θ + k else θ
       ENNReal.ofReal (d ^ (-2 / 28800 : ℝ)) *
         (∫⁻ θ in outerRegionD L β d, energy L β (freq θ a) ^ (1/2:ℝ) * energy L β (freq θ b) ^ (1/2:ℝ) *
           ∏ j, op L β (freq θ (s j)) ∂nuMeasure L β) ≤
           ENNReal.ofReal (Ct * d ^ (1/100 : ℝ))) :
    let R := d ^ (-1/28800 : ℝ)
    (∫⁻ p in outerRegionD L β d, ‖∑' A : Fin m → Shape, ∏ l, (shapeWeight L β (A l) : ℂ) *
      rows L β D R a b i k t p l (A l) (A (l+1))‖ₑ ∂nuMeasure L β) ≤
      ENNReal.ofReal (X^m * (Ct * d ^ (1/100:ℝ))) := by
  intro R
  have hX0 := zero_le_one.trans hX
  let P := (insert (Auxiliary170.half i) J)ᶜ
  obtain ⟨hc,j,hj,hn⟩ := small_set i J hJ hm
  have hjn : j+1 ≠ j := by
    intro he
    have hz : (1 : Fin m) = 0 := add_left_cancel (a := j) (by simpa only [add_zero] using he)
    have := congrArg Fin.val hz
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)] at this
  let U := (P.erase j).erase (j+1)
  have hU : U.card + 2 = P.card := by
    have hp : j+1 ∈ P.erase j := Finset.mem_erase.mpr ⟨hjn,hn⟩
    change j ∈ P at hj
    unfold U
    rw [Finset.card_erase_of_mem hp, Finset.card_erase_of_mem hj]
    change m + 698 ≤ 2*P.card at hc
    omega
  let σ := fun l : Fin m => decide (l ∈ Finset.Iio (Auxiliary170.half i))
  have hu : P.card ≤ m := by simpa using Finset.card_le_univ P
  change m + 698 ≤ 2*P.card at hc
  have hh := htail U.card (fun l => σ (U.equivFin.symm l).val) (σ (j+1)) (σ j) (by omega) (by omega)
  let freq := fun (θ : Freq) (u : Bool) => if u then θ + k else θ
  have ha (p : Freq) l : freq p (σ l) = arc i p k l := by simp [freq,σ,arc]
  have he (p : Freq) :
      (∏ l, op L β (freq p (σ (U.equivFin.symm l).val))) = ∏ l ∈ U, op L β (arc i p k l) := by
    simp only [ha]
    rw [Equiv.prod_comp U.equivFin.symm (fun l : U => op L β (arc i p k l.val))]
    exact Finset.prod_attach U (fun l => op L β (arc i p k l))
  change ENNReal.ofReal _ * (∫⁻ p in outerRegionD L β d, energy L β (freq p (σ (j+1))) ^ (1/2:ℝ) *
    energy L β (freq p (σ j)) ^ (1/2:ℝ) * ∏ l, op L β (freq p (σ (U.equivFin.symm l).val))
      ∂nuMeasure L β) ≤ _ at hh
  simp_rw [he,ha] at hh
  rw [ENNReal.ofReal_mul (pow_nonneg hX0 _)]
  refine le_trans ?_ (mul_le_mul_right hh _)
  rw [← mul_assoc, ← ENNReal.ofReal_mul (pow_nonneg hX0 _), ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hm' : MeasurableSet (outerRegionD L β d) := by
    apply measurableSet_lt measurable_const
    unfold torusFreqNorm; fun_prop
  refine setLIntegral_mono' hm' fun p hp => ?_
  have hR : R^2 = d ^ (-2/28800 : ℝ) := by
    unfold R; rw [← Real.rpow_mul_natCast hd.le]; norm_num
  rw [← hR]
  exact exterior_at hL hb hm D (Real.rpow_nonneg hd.le _) hX h0 a b hdeg i hbo k t ht J hout j P
    (by simp [P]) hj hn p (fun l => by
      unfold arc
      split_ifs
      · exact (hf p hp).2
      · exact (hf p hp).1)

open Auxiliary2974.WideBallTraceWordExpansion (Bdd psi rk rank_energy from_energy)

private theorem far_errorD (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hd : 0 < d) (hd1 : d ≤ 1)
    {Ct C : ℝ} (ht : 0 ≤ Ct) (hc : 2*(Ct+2304) ≤ C) (θ : Freq)
    (hθ : wideD d < position L β θ)
    (hop : op L β θ ≤ ENNReal.ofReal (Ct * d ^ (1/288:ℝ))) :
    normalError L β (cutD d) θ (C * d ^ (1/288:ℝ)) := by
  intro M D hD hM
  let a := cutD d
  let e := d ^ (1/288:ℝ)
  have hd' : 0 ≤ e := Real.rpow_nonneg hd.le _
  have hk : Bdd (Auxiliary77.kernel L β θ) := by
    refine ⟨1/flowG L β^2,by positivity,fun A E => ?_⟩
    rw [← shapeBlock_one hb]
    exact (shapeBlock_domination hL hb θ A E _ _ (fun _ => le_rfl) zero_le_one (fun _ => by simp)).2
  have h₁ : Op L β θ (mask L β a M (Auxiliary77.kernel L β θ)) (D*((Ct+2304)*e)) := by
    intro v hv hn hf
    refine (mask_op hL hb θ (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hop) a hD hM v hv hn hf).trans
      (mul_le_mul_left (pow_le_pow_left' ?_ _) _)
    rw [ENNReal.ofReal_mul hD]
    exact mul_le_mul_right (hop.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (by linarith) hd'))) _
  have hp : psi L β θ ≤ (Ct+2304)*e := by
    rw [psi,F22.psiAtFrequency,Auxiliary460.psi_eq,← one_div]
    exact (Auxiliary2988.ShiftedRunFrequencyTails.annular_decay hd hd1
      ((half_le_self (Real.rpow_nonneg hd.le _)).trans hθ.le)).trans
        (mul_le_mul_of_nonneg_right (by linarith) hd')
  have h₂ : Op L β θ (mask L β a M (rk L β θ (psi L β θ))) (D*((Ct+2304)*e)) := by
    have hE := rank_energy hb θ (psi L β θ)
    rw [← ofReal_norm,Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)] at hE
    apply from_energy
    refine (mask_energy hD hM a _).trans ((mul_le_mul_right hE _).trans ?_)
    rw [← mul_pow,← ENNReal.ofReal_mul hD]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hp hD)) _
  rw [← mask_sub]
  exact (Op.diff hb (by positivity) (hk.masked a hD hM)
    ((Auxiliary2974.WideBallTraceWordExpansion.rk_bdd ..).masked a hD hM) h₁ h₂).mono
      (by
        rw [mul_left_comm,← mul_assoc 2]
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hc hd') hD)

private theorem makeWideD {Cw Cc Ct c D : ℝ} (h : CoeffDataD L β d D) (hξ : 0 < corrLength L β)
    (hw : 0 < Cw) (hc : 0 < Cc) (ht : 0 < Ct) (hs : 0 < c)
    (hG : c * d ^ (0.287 : ℝ) ≤ flowG L β)
    (hwide : ∀ θ, position L β θ ≤ wideD d → ∀ v ∈ clusterHilbert L β θ,
      Auxiliary1208.sq L β (fun A => markedBlock L β (fun _ _ _ _ => 1) v A -
        ((profilePsi (Auxiliary727.freq L β θ)^2 : ℝ) : ℂ) * markProjection L β θ v A) ≤
        ENNReal.ofReal ((Cw * d ^ (1/288:ℝ))^2) * Auxiliary1208.sq L β v)
    (hcomp : ∀ η θ, position L β η ≤ 2 * wideD d → position L β θ ≤ 2 * wideD d →
      ∀ (f : Auxiliary1208.Mark) (b : ℝ≥0), IsCovariant (η - θ) f →
        (∀ A : Finset Site, A.Nonempty → ‖f A‖ ≤ b) →
        ∀ v ∈ clusterHilbert L β θ, let Q := Auxiliary1208.cut L β (cutD d)
          let u := normalizedMark L β
          Auxiliary1208.sq L β (fun A => Q (markedBlock L β (fun _ E _ _ => f E) (Q v)) A -
            bridge L β η θ f * Q (u η) A * clusterInner L β (Q (u θ)) v) ≤
            ENNReal.ofReal ((Cc*b)^2 * d ^ (1/288:ℝ)) * Auxiliary1208.sq L β v)
    (hop : ∀ θ, wideD d < position L β θ →
      op L β θ ≤ ENNReal.ofReal (Ct * d ^ (1/288:ℝ))) :
    WideD L β d (rowConstant Cw Cc Ct) (scaleConstant c) := by
  let C := rowConstant Cw Cc Ct
  have hd := h.hd
  have hC : 4 ≤ C := by unfold C rowConstant; linarith
  have hCw : Cw ≤ C := by unfold C rowConstant; linarith
  have hCc : Cc ≤ C := by unfold C rowConstant; linarith
  have he : (d ^ (1/576:ℝ))^2 = d ^ (1/288:ℝ) := by
    rw [← Real.rpow_mul_natCast hd.le]; norm_num
  refine ⟨h.hL,h.hb,hd,h.hd1,hξ,hC,le_add_of_nonneg_right (by positivity),?_,?_,?_,?_⟩
  · rw [one_div]
    refine (inv_anti₀ (by positivity) (pow_le_pow_left₀ (by positivity) hG 2)).trans ?_
    rw [mul_pow,mul_inv,← Real.rpow_mul_natCast hd.le,← Real.rpow_neg hd.le]
    norm_num
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)
  · have hz : position L β 0 ≤ wideD d := by simp [position,torusFreqNorm,wideD]; positivity
    refine zero_bound h.hL h.hb (by positivity) (profile_mem _) (hwide 0 hz) _ ?_
    have h1 := mul_le_of_le_one_right hw.le (Real.rpow_le_one hd.le h.hd1 (by norm_num : (0:ℝ) ≤ 1/288))
    unfold rowConstant; linarith
  · intro θ
    rw [he]
    rcases le_or_gt (position L β θ) (wideD d) with hθ|hθ
    · intro M A ha hm
      have hp := hwide θ hθ
      rw [← Auxiliary727.psi_eq] at hp
      exact (ordinary_error h.hL h.hb θ _ ha hm (by positivity) hp).mono
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hCw (by positivity)) ha)
    exact far_errorD h.hL h.hb hd h.hd1 ht.le (by unfold rowConstant; linarith) θ hθ (hop θ hθ)
  intro η θ hη hθ f b hf hbf v hv
  refine (hcomp η θ hη hθ f b hf hbf v hv).trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _)
  rw [mul_right_comm (rowConstant ..), mul_pow (rowConstant .. * (b:ℝ)), he]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity)
    (mul_le_mul_of_nonneg_right hCc b.coe_nonneg) _) (by positivity)
end
end Auxiliary2707
end Z6
