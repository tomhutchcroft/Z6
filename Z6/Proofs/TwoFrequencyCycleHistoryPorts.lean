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
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux3
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux9
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileOnHistoryOfInputsAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileOnHistoryOfInputsAux2
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileOnHistoryOfInputsAux3
import all Z6.Proofs.TwoFrequencyCycleHistoryPortsAux

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Pointwise

namespace Z6
namespace Auxiliary2707

open Auxiliary2984.TwoFrequencyMarkedCycleProfile
open Auxiliary1208 (Freq Shape)
open Auxiliary2974.WideBallTraceWordExpansion (Op mask sandwich_square good_shift mask_energy capWeight)
open Auxiliary2988.ShiftedRunFrequencyTails (op energy)
open Classical
noncomputable section

/-- The model comparison at a free small parameter `d`. -/
private theorem aux18_compare_modelD {m L : ℕ} [NeZero m] {β : ℝ≥0} {d : ℝ}
    (hξ : 0 < corrLength L β) (hd : 0 < d)
    (hchart : omegaD d < Real.pi * corrLength L β)
    {i : Fin (2*m)} (hi : 0 < i.val) {k : Auxiliary1208.Freq} (hk : position L β k ≤ 1)
    (J : Finset (Fin m)) (profile : Fin m → Vec → ℝ)
    (hp : ∀ j ∈ J, Measurable (profile j) ∧ ∀ p, 0 ≤ profile j p ∧ profile j p ≤ 1)
    (f : Auxiliary1208.Freq → ℂ) (hgood_cont : Continuous f)
    {Bq Bt ε : ℝ} (hBq : 0 ≤ Bq) (hBt : 0 ≤ Bt) (hε : 0 ≤ ε)
    (htailc : ∀ v : Vec, ‖v‖ ≤ 1 →
      ∫ z in {z : Vec | ‖z‖ ≤ innerD d}ᶜ, |profilePsi z ^ (2*m-i.val+1) *
        profilePsi (z+v) ^ (i.val+1) * ∏ j ∈ J, profile j z| ∂omegaMeasure ≤ Bt * littleD d)
    (hpieces : let s := {p | position L β p ≤ innerD d}
      (∫ p in s, ‖f p - continuumModel L β i k J profile p‖ ∂nuMeasure L β) / continuumC4 ≤
        Bq * (ε + littleD d) ∧
      (∫ p in sᶜ, ‖f p‖ ∂nuMeasure L β) / continuumC4 ≤ Bq * littleD d) :
    let w := Auxiliary727.freq L β
    let model := fun p => profilePsi p ^ (2*m-i.val+1) *
      profilePsi (p+w k) ^ (i.val+1) * ∏ j ∈ J, profile j p
    ‖(∫ p, f p ∂nuMeasure L β) / (continuumC4 : ℂ) -
      ((profilePsi (w k)^2 * ∫ p, model p ∂omegaMeasure : ℝ) : ℂ)‖ ≤
      (Bq+Bq+Bt) * (ε+littleD d) := by
  intro w model
  let Ω₀ := omegaD d
  let R := Ω₀ / 2
  let c := profilePsi (w k) ^ 2
  have hR : R < Real.pi * corrLength L β := by
    have hΩ : 0 < Ω₀ := Real.rpow_pos_of_pos hd _
    exact (half_le_self hΩ.le).trans_lt hchart
  have hc : |c| ≤ 1 := by
    have h := profile_mem (w k)
    rw [abs_of_nonneg (pow_nonneg h.1 2)]
    exact pow_le_one₀ h.1 h.2
  have hwk : ‖w k‖ ≤ 1 := (frequency_chart_norm hξ.le k).trans_le hk
  have hw_meas : Measurable w := by
    refine (MeasurableEquiv.toLp 2 (Fin 6 → ℝ)).measurable.comp (measurable_pi_iff.mpr fun j => ?_)
    exact measurable_const.mul (measurable_subtype_coe.comp
      ((AddCircle.measurableEquivIoc 1 (-(1/2 : ℝ))).measurable.comp (measurable_pi_apply j)))
  have hmodel_meas : Measurable model := by
    have hψ : Measurable profilePsi := by unfold profilePsi; fun_prop
    exact ((hψ.pow_const _).mul ((hψ.comp (measurable_id.add_const _)).pow_const _)).mul
      (Finset.measurable_prod J fun j hj => (hp j hj).1)
  have hmodel_le (z : Vec) : ‖model z‖ ≤ 1 := by
    have h₁ := profile_mem z
    have h₂ := profile_mem (z + w k)
    have hprod := Finset.prod_le_one₀ (s := J) (f := fun j => profile j z)
      (fun j hj => ((hp j hj).2 z).1) (fun j hj => ((hp j hj).2 z).2)
    have hn := Finset.prod_nonneg (s := J) (f := fun j => profile j z) fun j hj => ((hp j hj).2 z).1
    have ha := pow_nonneg h₁.1 (2*m-i.val+1)
    have hb' := pow_nonneg h₂.1 (i.val+1)
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg ha hb') hn)]
    have hm1 : ∀ a b : ℝ, a ≤ 1 → 0 ≤ b → b ≤ 1 → a * b ≤ 1 :=
      fun _ _ ha hb hb1 => (mul_le_of_le_one_left hb ha).trans hb1
    exact hm1 _ _ (hm1 _ _ (pow_le_one₀ h₁.1 h₁.2) hb' (pow_le_one₀ h₂.1 h₂.2)) hn hprod
  have hFw : IntegrableOn (fun θ => model (w θ)) {θ : UnitAddTorus (Fin 6) |
      torusFreqNorm θ * corrLength L β ≤ R} (nuMeasure L β) :=
    (integrable_const (1 : ℝ)).mono' (hmodel_meas.comp hw_meas).aestronglyMeasurable
      (ae_of_all _ fun θ => hmodel_le (w θ))
  have hT : ∫ z in {z : Vec | ‖z‖ ≤ R}ᶜ, |model z| ∂omegaMeasure ≤
      Bt * d ^ (0.000002 : ℝ) :=
    htailc (w k) hwk
  exact split_bound hξ R hR _ hgood_cont model
    (integrable_profile i hi (w k) J profile hp) c hc
    Bq Bq Bt ε (d ^ (0.000002 : ℝ)) hBq hBt hε hFw hpieces.1 hpieces.2 hT

variable {m L : ℕ} [NeZero m] {β : ℝ≥0} {d : ℝ}

/-- The good-shape trace at level `d`. -/
private abbrev aux18_goodTraceD (L : ℕ) (β : ℝ≥0) (d : ℝ) (i : Fin (2*m)) (k : Freq) (t : Fin m → ℕ → ℝ≥0) :=
  phaseWord L β i k t (fun j A => if boundaryOverlapWeight L β A ≤ cutD d then
    capWeight L β (radD d) (evenN i j) A else 0)
      (fun j A => capWeight L β (radD d) (oddN i j) A)

/-- The interior and exterior pieces at a free small parameter `d`. -/
private theorem aux18_piecesD {D C X Ct : ℝ} (h : CoeffDataD L β d D) (w : WideD L β d C X)
    {i : Fin (2*m)} {t : Fin m → ℕ → ℝ≥0} {J : Finset (Fin m)} (P : Pattern i t J)
    (hdeg : ∑ j, (evenN i j + oddN i j) = 2)
    (hout : ∀ j ∉ J, ∀ n, t j n = 1)
    (hs : ∀ j A E, Summable (Auxiliary170.term L β 0 (oddN i j) (t j) A E))
    (hw : Summable (Auxiliary170.word L β (evenN i) (oddN i) t 0))
    (hr : d ≤ (1/2:ℝ)^(1000000:ℝ))
    (hchart : omegaD d < Real.pi * corrLength L β)
    {k : Freq} (hk : position L β k ≤ 1)
    (hshift : ∀ p, position L β p ≤ innerD d → coreD L β d p ∧ coreD L β d (p+k))
    (hCt : 0 ≤ Ct)
    (hf : ∀ p ∈ outerRegionD L β d, op L β p ≠ ⊤ ∧ op L β (p+k) ≠ ⊤)
    (htail : ∀ (n : ℕ) (s : Fin n → Bool) (a b : Bool), 350 ≤ n → n + 2 ≤ m →
       let freq := fun (θ : Freq) (u : Bool) => if u then θ + k else θ
       ENNReal.ofReal (d ^ (-2 / 28800 : ℝ)) *
         (∫⁻ θ in outerRegionD L β d, energy L β (freq θ a) ^ (1/2:ℝ) *
           energy L β (freq θ b) ^ (1/2:ℝ) * ∏ j, op L β (freq θ (s j)) ∂nuMeasure L β) ≤
           ENNReal.ofReal (Ct * d ^ (1/100 : ℝ)))
    {ε : ℝ} (he : 0 ≤ ε) (profile : Fin m → Vec → ℝ)
    (hprofile : ∀ j ∈ J, Measurable (profile j) ∧ ∀ z, 0 ≤ profile j z ∧ profile j z ≤ 1)
    (ha : ∀ j ∈ J, ∀ p, coreD L β d p → ‖clusterInner L β (normalizedMark L β p)
      (markedBlock L β (fun η _ x y => (t j (pivotalDist η x y) : ℂ)) (normalizedMark L β p)) -
        ((profilePsi (Auxiliary727.freq L β p)^2 * profile j (Auxiliary727.freq L β p) : ℝ) : ℂ)‖ ≤ ε) :
    let s := {p | position L β p ≤ innerD d}
    let B := totalCost m C X (innerConst m D) Ct
    let f := aux18_goodTraceD L β d i k t
    (∫ p in s, ‖f p - continuumModel L β i k J profile p‖ ∂nuMeasure L β) / continuumC4 ≤
      B * (ε + littleD d) ∧
    (∫ p in sᶜ, ‖f p‖ ∂nuMeasure L β) / continuumC4 ≤ B * littleD d := by
  have ho j (hj : ¬ isOddMark i j) : oddN i j = 0 := by rw [oddN_eq,ite_eq_right hj]
  have hf' := aux18_goodTrace_eq h P k hs hw
  have hR := (Auxiliary2988.ShiftedRunFrequencyTails.radii h.hd h.hd1 hr).1
  refine w.reduce P.hm (evenN i) (oddN i) hdeg i ho k hk t P.ht J P.card hout _ _ hf'
    (inner_nonneg m h.hD) hCt he
    (aux18_interior h P w.hξ hR hchart hk hshift he profile hprofile ha) ?_
  simp_rw [hf']
  exact exterior_integralD h.hL h.hb h.hd P.hm (cutD d) (le_trans (by norm_num) w.hC) w.zero
    (evenN i) (oddN i) hdeg i (fun j hj => ho j (fun h => hj h.1)) k t P.ht J P.card hout Ct hf
    htail

end
end Auxiliary2707
end Z6
