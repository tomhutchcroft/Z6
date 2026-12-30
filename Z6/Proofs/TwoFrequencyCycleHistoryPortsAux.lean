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
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileOnHistoryOfInputsAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileOnHistoryOfInputsAux2

/-! # Interior comparison of the cyclic trace at a free small parameter -/

public section

open MeasureTheory UnitAddTorus Classical
open scoped NNReal ENNReal Pointwise ComplexConjugate

namespace Z6
namespace Auxiliary2707

open Auxiliary2984.TwoFrequencyMarkedCycleProfile
open Auxiliary1208 (Freq Shape)
open Auxiliary2974.WideBallTraceWordExpansion (terms wt mask sandwich cm psi capWeight)
open Auxiliary2986.LeadingMarkedTraceWord (vec tester elem Close yp)
open Auxiliary2975.AlternatingMarkedTraceProfiles (cutLevel radius)
variable {L m : ℕ} [NeZero m] {β : ℝ≥0} {D d : ℝ}
noncomputable section

private abbrev aux18_ampD (L : ℕ) (β : ℝ≥0) (d : ℝ) (i : Fin (2*m)) (k : Freq) :=
  evenAmp L β (radD d) (evenN i) i k

private theorem aux18_ampD_one (L : ℕ) (β : ℝ≥0) (d : ℝ) (i : Fin (2*m)) (k : Freq) (j : Fin m)
    (hj : j ≠ 0) (he : ¬isEvenMark i j) (A : Shape) :
    aux18_ampD L β d i k j A = 1 := by
  simp only [aux18_ampD,evenAmp,evenN_eq,ite_eq_right he,ite_eq_right hj,Nat.add_zero,cm,true_or,
    ite_true,pow_zero,mul_one]

variable {i : Fin (2*m)} {t : Fin m → ℕ → ℝ≥0} {J : Finset (Fin m)}

private theorem aux18_amplitudes (P : Pattern i t J) (L : ℕ) (β : ℝ≥0) (d : ℝ) (k : Freq)
    (j : Fin m) (hj : j ∈ J) (A : Shape) :
    aux18_ampD L β d i k j A = 1 ∧ aux18_ampD L β d i k (j+1) A = 1 := by
  obtain ⟨h,h',g,g'⟩ := P.locate hj
  exact ⟨aux18_ampD_one _ _ _ _ _ _ g (fun he => h.ne' he.1) _,
    aux18_ampD_one _ _ _ _ _ _ g' (fun he => h'.ne' he.1) _⟩

private abbrev aux18_diagAtD (L : ℕ) (β : ℝ≥0) (d : ℝ) (i : Fin (2*m)) (p k : Freq) (j : Fin m) :=
  diagPair L β (qvecD L β d (incoming i p k j)) (aux18_ampD L β d i k j)
    (qvecD L β d (leftFreq i p k j))

private abbrev aux18_partAtD (L : ℕ) (β : ℝ≥0) (d : ℝ) (i : Fin (2*m)) (p k : Freq)
    (t : Fin m → ℕ → ℝ≥0) (J : Finset (Fin m)) (j : Fin m) :=
  if j ∈ J then elem L β p (t j) (qvecD L β d p)
  else (if j-1 ∈ J then 1 else aux18_diagAtD L β d i p k j) *
    coeffAt L β (radD d) (oddN i) i p k j

private theorem aux18_test_row (P : Pattern i t J) (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (d : ℝ) (p k : Freq) {j : Fin m} (hj : j ∈ J) :
    rows L β (cutD d) (radD d) (evenN i) (oddN i) i k t p j =
      mask L β (cutD d) (aux18_ampD L β d i k j) (tester L β p (t j)) := by
  have hn := (P.locate hj).1.ne'
  have hn' : ¬ isOddMark i j := fun h => hn h.1
  have hodd : oddAmp L β (radD d) (oddN i) i k j = cm L β (radD d) 0 := by
    funext E; simp [oddAmp, oddN_eq,hn',hn]
  rw [rows,hodd,(P.freqs p k hj).2.2]
  have hcap : capWeight L β (radD d) 0 = capWeight L β (radius L β) 0 := by
    funext A; simp [capWeight]
  have he : shapeBlock L β p (cm L β (radD d) 0) (t j) = tester L β p (t j) := by
    funext A C
    refine (Auxiliary2974.WideBallTraceWordExpansion.cappedBlock_eq hL hb
      (radD d) 0 (t j) (P.ht j) p A C).symm.trans ?_
    rw [hcap]
  rw [he]

private theorem aux18_factor (P : Pattern i t J) (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hlam : 0 < flowLambda L β) (hd : 0 < d) (p k : Freq) :
    mainTraceD L β d (evenN i) (oddN i) i k t J p = ∏ j, aux18_partAtD L β d i p k t J j := by
  let u j := qvecD L β d (leftFreq i p k j)
  let v j := qvecD L β d (incoming i p k j)
  let M := aux18_ampD L β d i k
  let K j := tester L β p (t j)
  let c := coeffAt L β (radD d) (oddN i) i p k
  have hm (j) : Auxiliary2986.LeadingMarkedTraceWord.Bounded (M j) := by
    have hr : 0 ≤ radD d := Real.rpow_nonneg hd.le _
    exact ⟨_,pow_nonneg hr _,evenAmp_le hr _ _ _ _⟩
  have hK j (_ : j ∈ J) : Auxiliary2974.WideBallTraceWordExpansion.Bdd (K j) :=
    Auxiliary2974.WideBallTraceWordExpansion.act_bdd hL hb p (Real.rpow_nonneg hlam.le _) 0 (t j) (P.ht j)
  have huv j (hj : j ∈ J) : u (j+1) = v j := by
    simp only [u,v,(P.freqs p k hj).1,(P.freqs p k hj).2.1]
  have hf := factor_mixed hb J P.next u v M K c (fun _ => (QD_data (d:=d) hb _).1)
    (fun _ => (QD_data (d:=d) hb _).1) hm hK (aux18_amplitudes P L β d k) huv
  have he j : leading L β (cutD d) (radD d) (evenN i) (oddN i) i k t J p j =
      mask L β (cutD d) (M j) (if j ∈ J then K j else
        mixedRank L β (leftFreq i p k j) (incoming i p k (j+1)) (c j)) := by
    by_cases hj : j ∈ J
    · rw [leading,ite_eq_left hj,ite_eq_left hj]; exact aux18_test_row P hL hb d p k hj
    rw [leading,ite_eq_right hj,ite_eq_right hj,incoming_next]
  apply Eq.trans _ (hf.trans ?_)
  · refine tsum_congr fun A => ?_
    unfold terms
    simp_rw [he]
    by_cases hg : ∀ j, boundaryOverlapWeight L β (A j).val ≤ cutD d
    · refine Finset.prod_congr rfl fun j _ => ?_
      by_cases hj : j ∈ J <;> simp [mask,sandwich,hg,hj,u,v,qvecD,QD,vec,mixedRank]
    push Not at hg
    obtain ⟨j,hj⟩ := hg
    have hn := not_le.mpr hj
    rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [mask,sandwich,hn])]
    symm
    by_cases h : j ∈ J
    · have hh : j-1 ∉ J := fun hp => (show j ∉ J by simpa using P.next _ hp) h
      apply Finset.prod_eq_zero (Finset.mem_univ (j-1))
      simp [hh,v,qvecD,QD,hn]
    apply Finset.prod_eq_zero (Finset.mem_univ j)
    simp [h,u,qvecD,QD,hn]
  · refine Finset.prod_congr rfl fun j _ => ?_
    by_cases hj : j ∈ J
    · simp only [aux18_partAtD,hj,ite_true,v,(P.freqs p k hj).1]; rfl
    simp only [aux18_partAtD,hj,ite_false]; rfl

private theorem aux18_diag_close (h : CoeffDataD L β d D) (P : Pattern i t J)
    {p k : Freq} (hp : coreD L β d p) (hk : coreD L β d k) (hq : coreD L β d (p+k)) (j : Fin m) :
    Close (if j-1 ∈ J then 1 else aux18_diagAtD L β d i p k j)
      (diagModel i (vertex L β p k) j : ℂ) (allowed D) (littleD d) := by
  by_cases hprev : j-1 ∈ J
  · have hh : Auxiliary170.half i < j := by simpa using (P.locate hprev).2.1
    have hj : j ≠ 0 := by simpa using (P.locate hprev).2.2.2
    have hn : ¬ isEvenMark i j := fun h => hh.ne' h.1
    simp only [hprev,ite_true,diagModel,ite_eq_right hn,ite_eq_right hj,mul_one,Complex.ofReal_one]
    exact Auxiliary2986.LeadingMarkedTraceWord.Close.same (by rw [norm_one]; linarith [h.ap]) h.ep.le
  rw [ite_eq_right hprev,aux18_diagAtD]
  by_cases hroot : j = 0
  · subst j
    have hn := no_root_even P.hi
    have ha : aux18_ampD L β d i k 0 = fun A => conj (clipXD L β d k A) := by
      funext A
      rw [aux18_ampD,evenAmp,evenN_eq,ite_eq_right hn,ite_eq_right hn]
      simp only [clipXD,cm,ite_true, Nat.add_zero,mul_one,map_mul,pow_one]
      split_ifs <;> simp
    rw [ha,root_left P.hi,show incoming i p k 0 = p by simp [incoming]]
    simp only [diagModel,ite_true,ite_eq_right hn,mul_one]
    exact h.reverse_marked hp hk hq
  by_cases he : isEvenMark i j
  · have ha : aux18_ampD L β d i k j = clipXD L β d k := by
      funext A
      rw [aux18_ampD,evenAmp,evenN_eq,ite_eq_left he,ite_eq_left he,ite_eq_right hroot,
        ite_eq_right hroot]
      simp only [clipXD,Nat.zero_add,mul_one]
    have hl : leftFreq i p k j = p := by simp [leftFreq,arc,delta,he.1,he.2]
    have hr : incoming i p k j = p+k := ite_eq_left ⟨hroot,he.1.le⟩
    rw [ha,hl,hr]
    simp only [diagModel,ite_eq_right hroot,ite_eq_left he,one_mul]
    exact h.marked hp hk hq
  rw [show aux18_ampD L β d i k j = fun _ => 1 from funext (aux18_ampD_one L β d i k j hroot he),
    leftFreq_eq i p k j hroot he]
  simp only [diagModel,ite_eq_right hroot,ite_eq_right he,one_mul,Complex.ofReal_one]
  exact h.unit (by unfold incoming; split_ifs <;> assumption)

private theorem aux18_odd_close (h : CoeffDataD L β d D) {p k : Freq}
    (hp : coreD L β d p) (hk : coreD L β d k) (hq : coreD L β d (p+k)) (j : Fin m)
    (ho : isOddMark i j) :
    Close (coeffAt L β (radD d) (oddN i) i p k j)
      (oddModel L β i p k j : ℂ) (allowed D * allowed D * allowed D)
      (littleD d + littleD d + littleD d) := by
  let f := finLift (oddAmp L β (radD d) (oddN i) i k j)
  have hf (A : Shape) : f A.val = clipXD L β d k A := by
    rw [show f A.val = _ from finLift_coe _ _,oddAmp,oddN_eq,ite_eq_left ho]
    unfold isOddMark at ho
    rw [ite_eq_left ho]
  have hu := (Auxiliary1208.mark_fin h.hb p).trans_lt ENNReal.one_lt_top
  have hb : ∀ A : Shape, ‖f A.val‖ ≤ radD d := fun A => (hf A ▸ clipXD_le h.hd k A)
  have he : clusterInner L β (normalizedMark L β (p+k)) (fun A => f A * normalizedMark L β p A) =
      diagPair L β (vec L β (p+k)) (clipXD L β d k) (vec L β p) := by
    rw [Auxiliary1208.inner_sum h.hb ((Auxiliary1208.mark_fin h.hb _).trans_lt ENNReal.one_lt_top)
      ((Auxiliary1208.size_bound h.hb (Real.rpow_nonneg h.hd.le _) hb).trans_lt
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hu))]
    refine tsum_congr fun A => ?_
    simp only [hf,wt,vec,mul_assoc]
  have hθ : arc i p k j = p := by simp [arc,ho.1]
  have hδ : delta i k j = k := ite_eq_left ho
  simp only [oddModel,coeffAt,ite_eq_left ho,hθ,hδ,add_comm k p,bridge,Complex.ofReal_mul]
  rw [he,← Complex.ofReal_mul (F22.psiAtFrequency L β k)]
  exact ((h.ray hq).mul (h.ray hp)).mul (h.capped hp hk hq)

open Auxiliary2974.WideBallTraceWordExpansion (major psi_le)

private theorem aux18_part_close (h : CoeffDataD L β d D) (P : Pattern i t J)
    {p k : Freq} (hp : coreD L β d p) (hk : coreD L β d k) (hq : coreD L β d (p+k))
    {ε : ℝ} (he : 0 ≤ ε) (f : Fin m → ℝ) (hf : ∀ j ∈ J, 0 ≤ f j ∧ f j ≤ 1)
    (ha : ∀ j ∈ J, ‖clusterInner L β (normalizedMark L β p)
      (markedBlock L β (fun η _ x y => (t j (pivotalDist η x y) : ℂ)) (normalizedMark L β p)) -
        ((psi L β p * f j : ℝ) : ℂ)‖ ≤ ε) (j : Fin m) :
    Close (aux18_partAtD L β d i p k t J j)
      (idealAt i J f (F22.psiAtFrequency L β p) (F22.psiAtFrequency L β (p+k)) (vertex L β p k) j : ℂ)
      (budgetAt L β D i p k J j) (4*(ε + littleD d)) := by
  rw [P.ideal,aux18_partAtD,budgetAt]
  have hA : 1 ≤ allowed D := by linarith [h.ap]
  have h3 := one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hA hA) hA
  have hl := h.ep
  by_cases hj : j ∈ J
  · have hn : j ∉ plain i J := by simp [plain,hj]
    rw [ite_eq_left hj,ite_eq_left hj,ite_eq_right hn,mul_one]
    have hy : ‖((psi L β p * f j : ℝ) : ℂ)‖ ≤ 1 := by
      rw [Complex.norm_real,Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hf j hj).1)]
      exact (mul_le_of_le_one_right (sq_nonneg _) (hf j hj).2).trans (psi_le L β p)
    exact (h.test hp (t j) (P.ht j) hy he (ha j hj)).mono
      (le_mul_of_one_le_right (by linarith) h3) (by positivity) (by linarith)
  rw [ite_eq_right hj,ite_eq_right hj,Complex.ofReal_mul]
  have hd := aux18_diag_close h P hp hk hq j
  by_cases ho : isOddMark i j
  · have hn : j ∉ plain i J := by simp [plain,ho]
    rw [ite_eq_right hn,mul_one]
    exact (hd.mul (aux18_odd_close h hp hk hq j ho)).mono le_rfl (by positivity) (by linarith)
  have hn : j ∈ plain i J := by simp [plain,hj,ho]
  simp only [ite_eq_left hn,oddModel,coeffAt,ite_eq_right ho,envelope,mul_assoc]
  have hv : ‖(psi L β (arc i p k j) : ℂ)‖ ≤
      (allowed D * allowed D * allowed D) * psi L β (arc i p k j) := by
    rw [Complex.norm_real,Real.norm_of_nonneg (sq_nonneg _)]
    exact le_mul_of_one_le_left (sq_nonneg _) h3
  exact (hd.mul (Auxiliary2986.LeadingMarkedTraceWord.Close.same hv (le_refl 0))).mono
    (by simp only [mul_assoc]; exact le_rfl) (by positivity) (by linarith)

private theorem aux18_budget_prod (h : CoeffDataD L β d D) (P : Pattern i t J)
    (hξ : 0 < corrLength L β) {p k : Freq} (hk : position L β k ≤ 1)
    (hp : position L β p ≤ wideD d) :
    (∏ j, budgetAt L β D i p k J j) ≤ envelope D ^ m * (4^2 * 24^4) * major L β p := by
  have hA : 0 ≤ allowed D := by linarith [h.ap]
  have hn : 0 ≤ psi L β p := sq_nonneg _
  have hc : 2 ≤ (plain i J).card := by have := plain_many i J P.card P.hm; omega
  unfold budgetAt
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_fin,Finset.prod_ite_mem,Finset.univ_inter,
    mul_assoc (envelope D ^ m)]
  apply mul_le_mul_of_nonneg_left _ (by unfold envelope; positivity)
  calc
    _ ≤ ∏ _j ∈ plain i J, min 1 (4*psi L β p) :=
      Finset.prod_le_prod₀ (fun _ _ => sq_nonneg _)
        (fun _ _ => le_min (psi_le ..) (psi_arc hξ i p k hk _ le_rfl))
    _ ≤ min 1 (4*psi L β p) ^ 2 := by
      rw [Finset.prod_const]
      exact pow_le_pow_of_le_one (by positivity) (min_le_left ..) hc
    _ ≤ (4*psi L β p) ^ 2 := pow_le_pow_left₀ (by positivity) (min_le_right ..) _
    _ ≤ _ := by
      rw [mul_pow,mul_assoc]
      exact mul_le_mul_of_nonneg_left (major_boundD hξ h.hd h.hd1 p hp) (by positivity)

open Auxiliary727 (freq)

private theorem aux18_interior (h : CoeffDataD L β d D) (P : Pattern i t J)
    (hξ : 0 < corrLength L β) (hr : 2 ≤ omegaD d)
    (hchart : omegaD d < Real.pi * corrLength L β)
    {k : Freq} (hk : position L β k ≤ 1)
    (hshift : ∀ p, position L β p ≤ innerD d → coreD L β d p ∧ coreD L β d (p+k))
    {ε : ℝ} (he : 0 ≤ ε) (profile : Fin m → Vec → ℝ)
    (hf : ∀ j ∈ J, Measurable (profile j) ∧ ∀ z, 0 ≤ profile j z ∧ profile j z ≤ 1)
    (ha : ∀ j ∈ J, ∀ p, coreD L β d p → ‖clusterInner L β (normalizedMark L β p)
      (markedBlock L β (fun η _ x y => (t j (pivotalDist η x y) : ℂ)) (normalizedMark L β p)) -
        ((profilePsi (freq L β p)^2 * profile j (freq L β p) : ℝ) : ℂ)‖ ≤ ε)
    (p : Freq) (hp : position L β p ≤ innerD d) :
    ‖mainTraceD L β d (evenN i) (oddN i) i k t J p - continuumModel L β i k J profile p‖ ≤
      innerConst m D * (ε + littleD d) * major L β p := by
  have hpk : freq L β (p+k) = freq L β p + freq L β k := by
    apply frequency_chart_add hξ
    rw [frequency_chart_norm hξ.le p,frequency_chart_norm hξ.le k]
    apply lt_of_le_of_lt _ hchart
    change position L β p + position L β k ≤ omegaD d
    change position L β p ≤ omegaD d / 2 at hp
    linarith
  let f j := profile j (freq L β p)
  obtain ⟨hp₁,hq⟩ := hshift p hp
  have hk' : coreD L β d k := hk.trans (le_trans (by norm_num) hr)
  have hc := Auxiliary2986.LeadingMarkedTraceWord.Close.prod (aux18_part_close h P hp₁ hk' hq he f
    (fun j hj => (hf j hj).2 _) (fun j hj => by rw [psi,Auxiliary727.psi_eq]; exact ha j hj p hp₁))
  have hid : (∏ j, (idealAt i J f (F22.psiAtFrequency L β p) (F22.psiAtFrequency L β (p+k))
      (vertex L β p k) j : ℂ)) = continuumModel L β i k J profile p := by
    rw [← Complex.ofReal_prod,vertex,ideal_product i J f (yp ..) (yp ..),
      Auxiliary727.psi_eq,Auxiliary727.psi_eq,Auxiliary727.psi_eq,hpk]
  have hpw := hp.trans ((half_le_self (Real.rpow_nonneg h.hd.le _)).trans
    (Real.rpow_le_rpow_of_exponent_ge h.hd h.hd1 (by norm_num) : omegaD d ≤ wideD d))
  rw [aux18_factor P h.hL h.hb h.hlam h.hd,← hid]
  have hl := h.ep
  exact hc.diff.trans ((mul_le_mul_of_nonneg_right (aux18_budget_prod h P hξ hk hpw)
    (by positivity)).trans_eq (by unfold innerConst; ring))

private theorem aux18_goodTrace_eq (h : CoeffDataD L β d D) (P : Pattern i t J) (k : Freq)
    (hs : ∀ j A C, Summable (Auxiliary170.term L β 0 (oddN i j) (t j) A C))
    (hw : Summable (Auxiliary170.word L β (evenN i) (oddN i) t 0)) (p : Freq) :
    phaseWord L β i k t (fun j A => if boundaryOverlapWeight L β A ≤ cutD d then
      capWeight L β (radD d) (evenN i j) A else 0)
        (fun j A => capWeight L β (radD d) (oddN i j) A) p =
      exactTraceD L β d (evenN i) (oddN i) i k t p := by
  have he (a : Fin m → ℕ) j A : capWeight L β (radD d) (a j) A ≤ fullAt L β a j A := by
    unfold capWeight
    split <;> [exact le_rfl; exact bot_le]
  rw [phaseWord_eq_trace h.hL h.hb i k (evenN i) (oddN i) t P.ht hs hw _ _
    (fun j A => by split <;> [exact he _ _ _; exact bot_le]) (he _)]
  exact trace_rows L β (cutD d) (radD d) (evenN i) (oddN i) i k t p

end
end Auxiliary2707
end Z6
