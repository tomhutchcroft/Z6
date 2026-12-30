module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Combinatorics.PivotalOrder
public import Z6.Proofs.FixedRankScalarCycleLawsOnHistoryV2OfInputsAux
public import Z6.Proofs.CycleGeneratorChordBoundAux
public import Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import Z6.Proofs.PairNormalizedContactMomentAux
public import Z6.Proofs.CycleGeneratorRootResidualBoundAux
import Z6.Proofs.PivotalPairAllPowerTail
import Z6.Proofs.JoiningPairMomentsAndPowerTails
import Z6.Assembly.MomentGenerator
import Z6.Assembly.GForcingIdentity
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Proofs.PairFirstDeletionMeanIdentity
import Z6.Evolution.DeficitPositivity
import Z6.Assembly.DeficitPositivity
public import Z6.Evolution.FutureSeedPairMassErrorAux
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Proofs.HigherTripleContactPairMoment
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.SecondDeletionCappedByFirstDeletion
import all Z6.Proofs.SecondAttachmentPairContactError
import all Z6.Proofs.AttachmentRowMarginalAndLossBounds
import all Z6.Proofs.PairNormalizedContactMoment
import all Z6.Evolution.StoppedNormalizedVolumeMoments

import all Z6.Proofs.CycleGeneratorChordBound
import Z6.Proofs.TwoSeededCycleSwitching
import Z6.Assembly.SwitchingLemma
import Z6.Assembly.ResolvedTwoContactMassAndMarginal
import Z6.Proofs.TwoContactPolynomialReductionToOne
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.UnmarkedFirstPairContactLossBound
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5

import all Z6.Proofs.FixedRankCrudeCycleBoundAux
import all Z6.Proofs.FixedRankCrudeCycleBound

/-! # Root contact estimates for scalar cycles -/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2654
noncomputable section
open Auxiliary366
variable {L N : ℕ} {β : ℝ≥0} {M c₀ C₀ j : ℝ} {Cmom Cpiv : ℕ → ℝ}

private theorem pair_one (H : Moments L β M Cmom Cpiv N) :
    Auxiliary367.pairs L β (fun _ _ => 1) = 1 := by
  have hG := Auxiliary243.flowG_pos H.large H.sub
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using H.sub)
  obtain ⟨_, hm, ha, _⟩ := moment_generator H.large H.sub
  have he := (Auxiliary84.attachment_marginal_bounds H.sub hG H.large hm).1
  let D := ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
  change Auxiliary415.pairNum L β (fun _ _ => 1) / D = 1
  have h : Auxiliary415.pairNum L β (fun _ _ => 1) = D * volumeBiased L β
      (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A) * 1) := ha (fun _ => 1)
  simp only [mul_one] at h
  rw [h, he, mul_one, ENNReal.div_self (by positivity) ENNReal.ofReal_ne_top]

theorem tail (r : ℕ) (α : ℝ) (hα : 0 < α) (M c₀ : ℝ) (hc : 0 < c₀)
    (Cmom Cpiv : ℕ → ℝ) :
    ∃ N₀ : ℕ, ∃ C > (0:ℝ), ∀ {L β N j}, Moments L β M Cmom Cpiv N →
      N₀ ≤ N → c₀ ≤ flowG L β → 0 < j →
      let c := ENNReal.ofReal ((j:ℝ) ^ (-α))
      let γ := ENNReal.ofReal (flowG L β)⁻¹
      oneContact L β (fun ω A H x v =>
        tailTest c γ r (marks L β (clockScale L β) ω A H x v)) ≤ ENNReal.ofReal (C * j ^ 2) := by
  obtain ⟨k, hk⟩ := exists_nat_gt ((r : ℝ) + 1 + 2 / α)
  have hk1 : 1 ≤ (k:ℝ) := by linarith [show 0 < 2 / α by positivity, Nat.cast_nonneg (α := ℝ) r]
  have hk' : 1 ≤ k := by exact_mod_cast hk1
  obtain ⟨D, hD, hd⟩ := pair_moments k hk' M Cmom Cpiv
  obtain ⟨E, hE, he⟩ := rate_bound k hk' M Cmom
  let B := ((1 + 4 : ℕ) : ℝ) ^ ((k:ℝ) - 1) * (1 + D + D + E + ((1:ℕ):ℝ) * (D/c₀))
  refine ⟨2*k+2, c₀⁻¹ * B, by unfold B; positivity, ?_⟩
  intro L β N j H hN hG hj c γ
  let n := clockScale L β
  let μ := marksLaw L β n
  let ν := μ.map Auxiliary1197.regroup
  have hp (f : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) (hf : Measurable f) :
      (∫⁻ p, f p.1 ∂ν) = Auxiliary367.pairs L β (fun A B =>
        f (Auxiliary367.Z (zetaReal L β) A, Auxiliary367.Z (zetaReal L β) B,
          Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A B)) := by
    rw [Auxiliary1197.group_pair μ hf, marks_integral H.sub n (fun p => f (p.1,p.2.1,p.2.2.1))
      (hf.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst)))]
    exact oneContact_base (fun A B => f (Auxiliary367.Z (zetaReal L β) A, Auxiliary367.Z (zetaReal L β) B,
      Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A B))
  have hs := hd H hN
  have hz := hp (fun p => p.1 ^ (k:ℝ) + p.2.1 ^ (k:ℝ)) (by fun_prop)
  simp only [ENNReal.rpow_natCast] at hz
  have hy := hp (fun p => p.2.2 ^ (k:ℝ)) (by fun_prop)
  simp only [ENNReal.rpow_natCast] at hy
  have ht := Auxiliary1006.tail_bound 1 ν j α ((r:ℝ)+1) 0 (2/α) k (flowG L β) 1 hj
    (by positivity) le_rfl (by positivity) (by linarith) hk1
    (ENNReal.ofReal 1) (ENNReal.ofReal D) (ENNReal.ofReal E) (ENNReal.ofReal (D/c₀))
    (by rw [ENNReal.ofReal_one]; exact (hp (fun _ => 1) measurable_const).le.trans (pair_one H).le)
    (by simp only [ENNReal.rpow_natCast]; exact (lintegral_mono (fun _ => le_add_right le_rfl)).trans (hz.le.trans hs.1))
    (by simp only [ENNReal.rpow_natCast]; exact (lintegral_mono (fun _ => le_add_left le_rfl)).trans (hz.le.trans hs.1))
    (by simp only [ENNReal.rpow_natCast]; exact hy.le.trans (he H (by omega))) (fun i => by
      rw [Auxiliary1197.group_single μ i (Auxiliary1006.meas_pow k), marks_integral H.sub n (fun p => p.2.2.2 i ^ (k:ℝ))
        ((Auxiliary1006.meas_pow _).comp ((measurable_pi_apply i).comp measurable_snd.snd.snd))]
      simp only [ENNReal.rpow_natCast]
      exact hs.2.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hD.le hc hG)))
  have hg := hc.trans_le hG
  rw [Auxiliary1006.assemble _ _ _ _ _ _ _ _ (by positivity) (by positivity) hk1
    zero_le_one hD.le hE.le (by positivity), mul_div_cancel₀ _ hα.ne', Real.rpow_two] at ht
  have hx := (Auxiliary1197.tail_transport μ (flowG L β) r 1 1 (hc.le.trans hG)
    (by positivity) zero_le_one c).trans ht
  apply marks_tail H.sub
  simp only [ENNReal.rpow_natCast, ENNReal.rpow_one, Real.rpow_neg_one, Real.rpow_one] at hx
  refine hx.trans (ENNReal.ofReal_le_ofReal ?_)
  change j ^ 2 * (flowG L β)⁻¹ * B ≤ _
  rw [mul_assoc, mul_comm (j ^ 2)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (by simpa only [one_div] using (one_div_le_one_div_of_le hc hG)) (by unfold B; positivity))
    (by positivity)

open Auxiliary60 (pairEval)

abbrev loss (L : ℕ) (β : ℝ≥0) (m : ℕ) (A H : Set Site) :=
  finLift (fun B => finLift (fun C =>
    (∑' x : Site, ENNReal.ofReal (attachWeight L B x) *
      (offMoment L β B m x - offMoment L β (B ∪ C) m x)) /
    ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * B.card)) H) A

theorem loss_row (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (A B : Finset Site) (ha : A.Nonempty) (hd : Disjoint A B) (m : ℕ) (hm : m = 1 ∨ m = 2) :
    0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ (flowG L β)⁻¹ ∧
    ENNReal.ofReal (contactLoss L β m A B) = loss L β m A B := by
  have hG := Auxiliary243.flowG_pos hL hb
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hb'
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hb')
  have hm1 : 1 ≤ m := by omega
  obtain ⟨_, ht, _, he, hn, _⟩ := exterior_deletion_loss_nonneg hL hb A B hd m hm1
  have hnum : (∑' x, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A m x - offMoment L β (A ∪ B) m x)).toReal =
      contactLossNum L β m A B := he
  have hnn : 0 ≤ contactLossNum L β m A B := hnum ▸ hn
  have hD := Auxiliary1004.denominator_eq hb m hm A
  have hDnn : 0 ≤ flowG L β * chiReal L β * zetaReal L β ^ (m - 1) * A.card := by positivity
  refine ⟨div_nonneg hnn hDnn, le_trans ?_ (Auxiliary1004.attachRate_le_inv hL hb hG m A), ?_⟩
  · rw [attachRate, contactLoss, hD]
    rw [hD] at hDnn
    exact div_le_div_of_nonneg_right (Auxiliary1004.num_le hL hb A B m hm1 hnum) hDnn
  · unfold loss
    have hp : 0 < flowG L β * chiReal L β * zetaReal L β ^ (m-1) * A.card := by
      have : (0:ℝ) < A.card := by exact_mod_cast ha.card_pos
      positivity
    rw [finLift_coe, finLift_coe, contactLoss, ← hnum,
      ENNReal.ofReal_div_of_pos hp, ENNReal.ofReal_toReal ht.ne, hD, mul_right_comm]

theorem loss_one (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C₀ * j) :
    pairEval L β (loss L β 1) ≤ ENNReal.ofReal (C₀ * j) := by
  have hG := Auxiliary243.flowG_pos hL hb
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  obtain ⟨_, _, _, hint, _⟩ := g_forcing_identity hL hb
  have hdef := (deficit_positivity hL hb).1
  have h := Auxiliary1018.key_mean hb (fun C x E hE => cluster_conditioning_indep L β C x hE) hdef
    (fun A C hAC y => ((exterior_deletion_loss_nonneg hL hb A C hAC 1 le_rfl).1 y).1) hG hχ hint
  exact h.le.trans (ENNReal.ofReal_le_ofReal ((div_le_div_of_nonneg_right
    (le_add_of_nonneg_left ENNReal.toReal_nonneg) (by positivity)).trans hl))

theorem pair_marginal (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hc : 0 < c₀) (hG : c₀ ≤ flowG L β) (F : Set Site → ℝ≥0∞) :
    pairEval L β (fun A _ => F A) ≤ ENNReal.ofReal c₀⁻¹ * volumeBiased L β F := by
  have hg := hc.trans_le hG
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hN := (ENNReal.ofReal_pos.mpr (mul_pos hg (sq_pos_of_pos hχ))).ne'
  unfold pairEval
  rw [(moment_generator hL hb).2.2.1 F,
    Auxiliary416.mul_div_cancel_left_ennreal _ hN ENNReal.ofReal_ne_top]
  unfold volumeBiased
  rw [← mul_div_assoc, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply ENNReal.div_le_div_right
  refine lintegral_mono fun ω => ?_
  rw [mul_left_comm (ENNReal.ofReal c₀⁻¹)]
  apply mul_le_mul_right
  apply mul_le_mul_left
  apply ENNReal.ofReal_le_ofReal
  by_cases hf : (cluster ω 0).Finite
  · rw [← hf.coe_toFinset, finLift_coe]
    exact (Auxiliary1004.attachRate_le_inv hL hb hg 1 _).trans (by simpa only [one_div] using (one_div_le_one_div_of_le hc hG))
  · simp only [finLift, dite_eq_right hf]
    positivity

theorem loss_mean (H : Moments L β M Cmom Cpiv N)
    (hc : 0 < c₀) (hC : 0 < C₀) (hj : 0 < j) (hj1 : j ≤ 1) (hG : c₀ ≤ flowG L β)
    (hl : ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C₀ * j)
    {D : ℝ} (hd : 0 < D)
    (hv : pairEval L β (fun A B =>
      Auxiliary367.Z (zetaReal L β) A ^ 1002 + Auxiliary367.Z (zetaReal L β) B ^ 1002) ≤ ENNReal.ofReal D)
    (m : ℕ) (hm : m = 1 ∨ m = 2) :
    pairEval L β (loss L β m) ≤
      ENNReal.ofReal ((2 * C₀ + c₀⁻¹ * D) * j ^ (1 - 1/1000:ℝ)) := by
  let h := j ^ (-(1/1000:ℝ))
  have hh : 1 ≤ h := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj1 (by norm_num)
  have hh0 : 0 < h := zero_lt_one.trans_le hh
  let Z := Auxiliary367.Z (zetaReal L β)
  let f (_ B : Set Site) := if ENNReal.ofReal h < Z B then Z B else 0
  have hf : pairEval L β f ≤ ENNReal.ofReal j * ENNReal.ofReal D := by
    refine le_trans ?_ (mul_le_mul_right hv _)
    rw [← contact_pair_const_mul _ ENNReal.ofReal_ne_top]
    refine contact_pair_mono H.sub ?_
    intro A B _ _
    change (if ENNReal.ofReal h < Z B then Z B else 0) ≤
      ENNReal.ofReal j * (Z A ^ 1002 + Z B ^ 1002)
    have hsq := Auxiliary381.g_sq_le 1000 h hh (Z B)
    have he : h ^ (-((1000:ℕ):ℝ)) = j := by
      unfold h
      rw [← Real.rpow_mul hj.le]
      norm_num
    rw [he, ENNReal.rpow_natCast] at hsq
    refine le_trans ?_ (hsq.trans (mul_le_mul_right (le_add_left le_rfl) _))
    split
    · next hlt => exact le_self_pow₀ (le_trans (ENNReal.one_le_ofReal.mpr hh) hlt.le) (by decide)
    · simp
  have ht : pairEval L β (fun A _ => attachmentRow L β f A) ≤
      ENNReal.ofReal c₀⁻¹ * (ENNReal.ofReal j * ENNReal.ofReal D) := by
    refine (pair_marginal H.large H.sub hc hG _).trans (mul_le_mul_right ?_ _)
    rw [Auxiliary1004.volumeBiased_attachmentRow H.sub (hc.le.trans hG)
      (fun A _ hE => cluster_conditioning_indep L β A 0 hE)]
    exact hf
  have hpt : pairEval L β (loss L β m) ≤
      pairEval L β (fun A B => ENNReal.ofReal (2*h) * loss L β 1 A B + attachmentRow L β f A) := by
    refine contact_pair_mono H.sub ?_
    intro A B _ _
    rcases hm with rfl | rfl
    · exact le_add_right (le_mul_of_one_le_left' (ENNReal.one_le_ofReal.mpr (by linarith)))
    · simp only [loss, finLift_coe, attachmentRow_coe]
      exact Auxiliary381.loss_comparison H.sub h hh A B
  rw [contact_pair_add H.sub (fun A B => ENNReal.ofReal (2*h) * loss L β 1 A B)
    (fun A _ => attachmentRow L β f A), contact_pair_const_mul _ ENNReal.ofReal_ne_top] at hpt
  refine hpt.trans ((add_le_add (mul_le_mul_right (loss_one H.large H.sub hl) _) ht).trans ?_)
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hj.le,
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [add_mul, Real.rpow_sub hj, Real.rpow_one]
  unfold h
  rw [Real.rpow_neg hj.le]
  have hle : j ≤ j / j ^ (1/1000:ℝ) := le_div_iff₀ (by positivity) |>.mpr
    (mul_le_of_le_one_right hj.le (Real.rpow_le_one hj.le hj1 (by norm_num)))
  exact add_le_add (by apply le_of_eq; ring) (by
    rw [mul_comm j D, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hle (by positivity))

abbrev bracket (L : ℕ) (β : ℝ≥0) (m : ℕ) (A H : Set Site) :=
  finLift (fun B => finLift (Auxiliary155.residualBound L β m B) H) A

private theorem young (y : ℝ≥0∞) (x z b d : ℝ) (hz : 0 ≤ z) (hb : z ≤ b) (hd : 0 < d) :
    y * ENNReal.ofReal (|x| + z) ≤
    ENNReal.ofReal (2*d⁻¹) * y^2 + ENNReal.ofReal d *
      (ENNReal.ofReal (x^2) + ENNReal.ofReal b * ENNReal.ofReal z) := by
  have hb' := hz.trans hb
  by_cases hy : y = ⊤
  · rw [hy, ENNReal.top_pow (by decide : (2:ℕ) ≠ 0),
      ENNReal.mul_top (by positivity), top_add]
    exact le_top
  rw [← ENNReal.ofReal_toReal hy, ← ENNReal.ofReal_pow ENNReal.toReal_nonneg,
    ← ENNReal.ofReal_mul ENNReal.toReal_nonneg, ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul hb', ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hd.le, ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have step (a : ℝ) : y.toReal * a ≤ d⁻¹ * y.toReal ^ 2 + d * a^2 := by
    apply le_of_mul_le_mul_left _ hd
    field_simp
    nlinarith only [sq_nonneg (y.toReal - d*a), sq_nonneg y.toReal, sq_nonneg (d*a)]
  have h := step |x|
  rw [sq_abs] at h
  nlinarith only [h, step z, mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hb hz) hd.le]

theorem contact_mean (M c₀ C₀ : ℝ) (hc : 0 < c₀) (hC : 0 < C₀) (Cmom Cpiv : ℕ → ℝ) :
    ∃ C > (0:ℝ), ∀ {L β N j}, Moments L β M Cmom Cpiv N → 2006 ≤ N →
      0 < j → j ≤ 1 → c₀ ≤ flowG L β →
      eta1 L β + eta2 L β ≤ ENNReal.ofReal (C₀*j) →
      ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C₀ * j →
      let Y := Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β))
      pairEval L β (fun A B => Y A B ^ 2) ≤ ENNReal.ofReal (C₀*j ^ (1 + 1/250:ℝ)) →
      ∀ m, m = 1 ∨ m = 2 →
      pairEval L β (fun A B => Y A B * ENNReal.ofReal (bracket L β m A B)) ≤
        ENNReal.ofReal (C * j ^ (1 + 1/1000:ℝ)) := by
  obtain ⟨D, hd, hv⟩ := pair_moments 1002 (by decide) M Cmom Cpiv
  let E := 2*C₀ + c₀⁻¹ * D
  have he : 0 < E := by unfold E; positivity
  refine ⟨2*C₀ + (c₀⁻¹*C₀ + c₀⁻¹*E), by positivity, ?_⟩
  intro L β N j H hN hj hj1 hG hη hl Y hY m hm
  let d := j ^ (1/500:ℝ)
  have hd' : 0 < d := by unfold d; positivity
  let F := finLift fun A => ENNReal.ofReal
    ((attachRate L β m A - volumeBiasedReal L β (finLift (attachRate L β m))) ^ 2)
  have hF : pairEval L β (fun A _ => F A) ≤ ENNReal.ofReal c₀⁻¹ * ENNReal.ofReal (C₀*j) := by
    refine (pair_marginal H.large H.sub hc hG _).trans (mul_le_mul_right (le_trans ?_ hη) _)
    rcases hm with rfl | rfl
    · exact le_add_right le_rfl
    · exact le_add_left le_rfl
  have hℓ := loss_mean H hc hC hj hj1 hG hl hd (hv H hN).1 m hm
  let B := ENNReal.ofReal c₀⁻¹
  have hpt : pairEval L β (fun A H => Y A H * ENNReal.ofReal (bracket L β m A H)) ≤
      pairEval L β (fun A H => ENNReal.ofReal (2*d⁻¹) * Y A H ^ 2 +
        ENNReal.ofReal d * (F A + B * loss L β m A H)) := by
    refine contact_pair_mono H.sub ?_
    intro A H' ha hdis
    obtain ⟨hn, hle, heq⟩ := loss_row H.large H.sub A H' ha hdis m hm
    simp only [F, bracket, finLift_coe, ← heq]
    exact young _ _ _ _ d hn (hle.trans (by simpa only [one_div] using (one_div_le_one_div_of_le hc hG))) hd'
  rw [contact_pair_add H.sub (fun A H => ENNReal.ofReal (2*d⁻¹) * Y A H ^ 2)
      (fun A H => ENNReal.ofReal d * (F A + B * loss L β m A H)),
    contact_pair_const_mul _ ENNReal.ofReal_ne_top, contact_pair_const_mul _ ENNReal.ofReal_ne_top,
    contact_pair_add H.sub (fun A _ => F A) (fun A H => B * loss L β m A H),
    contact_pair_const_mul B ENNReal.ofReal_ne_top] at hpt
  refine hpt.trans ((add_le_add (mul_le_mul_right hY _)
    (mul_le_mul_right (add_le_add hF (mul_le_mul_right hℓ B)) _)).trans ?_)
  change _ + _ * (_ + _ * ENNReal.ofReal (E * _)) ≤ _
  unfold B
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_add d, add_mul (2*C₀) (c₀⁻¹*C₀ + c₀⁻¹*E), add_mul (c₀⁻¹*C₀)]
  unfold d
  rw [← Real.rpow_neg hj.le (1/500:ℝ)]
  have hpow : j ^ (1 + 1/500:ℝ) ≤ j ^ (1 + 1/1000:ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num)
  refine add_le_add ?_ (add_le_add ?_ ?_)
  · convert mul_le_mul_of_nonneg_left hpow (show 0 ≤ 2*C₀ by positivity) using 1
    rw [show (1+1/500:ℝ) = -(1/500) + (1+1/250) by norm_num, Real.rpow_add hj (-(1/500)) (1+1/250)]
    ring
  · convert mul_le_mul_of_nonneg_left hpow (show 0 ≤ c₀⁻¹*C₀ by positivity) using 1
    rw [Real.rpow_add hj, Real.rpow_one]
    ring
  · apply le_of_eq
    rw [show (1+1/1000:ℝ) = 1/500 + (1-1/1000) by norm_num, Real.rpow_add hj]
    ring

-- The history provides the contact bound directly, without any stopped-window data.
theorem residual (r : ℕ) [NeZero r] (hr : 2 ≤ r) (M c₀ C₀ : ℝ)
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) (Cmom Cpiv : ℕ → ℝ) :
    ∃ J : ℕ, ∃ K > (0:ℝ), ∀ {L β N j}, Moments L β M Cmom Cpiv N → J ≤ N →
    0 < j → j ≤ 1 → c₀ ≤ flowG L β → c₀ * j ≤ flowLambda L β →
    eta1 L β + eta2 L β ≤ ENNReal.ofReal (C₀*j) →
    ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C₀ * j →
    Auxiliary367.pairs L β (fun A B =>
      Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A B ^ 2) ≤
      ENNReal.ofReal (C₀ * j ^ (1 + 1/250 : ℝ)) →
    ∀ (i : Fin r), i ≠ 0 → ∀ extra m, m = 1 ∨ m = 2 →
    Auxiliary155.mass L β 0 (Auxiliary155.residualTerm L β (Auxiliary155.seedMarks i extra) m 0) ≤
      ENNReal.ofReal (Auxiliary155.seedNorm L β r extra * (K * j ^ (Auxiliary367.kappa / 16))) := by
  let κ : ℝ := (1 / 250 : ℝ) / 8
  let α : ℝ := κ / (16 * r)
  have hκ : 0 < κ := by norm_num [κ]
  have hα : 0 < α := by
    have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
    positivity
  obtain ⟨Ce,hCe,he⟩ := contact_mean M c₀ C₀ hc₀ hC₀ Cmom Cpiv
  obtain ⟨J,Ct,hCt,ht⟩ := tail r α hα M c₀ hc₀ Cmom Cpiv
  let Cr := (1:ℝ)
  have hCr : 0 < Cr := zero_lt_one
  let C : ℝ := 2 ^ (r - 2) * 2 * (Ce + (2 + Cr) * Ct)
  have hC : 0 < C := by unfold C; positivity
  refine ⟨max 2006 J, c₀⁻¹ * C, by positivity, ?_⟩
  intro L β N j H hN hj hj1 hG0 hl hη hloss hsq i hi extra m hm
  have hL₁ := H.large
  have hβ := H.sub
  have hβR : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hβpos : 0 < β := NNReal.coe_pos.mp (by linarith only [H.half])
  have hG := hc₀.trans_le hG0
  have hχ := chiReal_pos hβR
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hβR)
  have hlam := (mul_pos hc₀ hj).trans_le hl
  let lam := flowLambda L β
  let G := flowG L β
  let χ := chiReal L β
  let ζ := zetaReal L β
  let Z := fun A : Set Site => normalizedVolume L β A
  let nχ := clockScale L β
  let a := Auxiliary155.seedMarks i extra
  let norm := Auxiliary155.seedNorm L β r extra
  let bracket := Auxiliary2654.bracket L β m
  let poly := fun (ω : Bond → Bool) (y y' v : Site) =>
    (1 + ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ) / nχ) ^ (r - 2)
  let mass := rootBracket L β fun ω K =>
    ∑' A : {A : Fin r → Finset Site //
      (fun j => (A j : Set Site)) ∈ cycleTuples r ω K},
      cycleWeight L (fun j => (A.val j : Set Site)) *
        (∏ l, ((A.val l).card : ℝ≥0∞) ^ a l) *
        ENNReal.ofReal (bracket (A.val 0) (otherClustersUnion A.val 0))
  let bound := Auxiliary366.contactBracket L β (fun ω A H y y' v =>
    ENNReal.ofReal (poly ω y y' v * bracket A H * (if extra.isSome then Z A + Z H else 1)))
  have hn : 0 < nχ := Auxiliary367.clock_pos hL₁ hβpos hG hβ
  have hnorm : 0 < norm := by
    have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
    unfold norm Auxiliary155.seedNorm
    refine mul_pos hu ?_
    split <;> positivity
  have hZ (A : Set (Fin 6 → ℤ)) : 0 ≤ Z A := div_nonneg ENNReal.toReal_nonneg hζ.le
  let V (A H : Set (Fin 6 → ℤ)) := if extra.isSome then Z A + Z H else 1
  have hV (A H : Set (Fin 6 → ℤ)) : 0 ≤ V A H := by
    unfold V
    split
    · exact add_nonneg (hZ A) (hZ H)
    · exact zero_le_one
  have hmass : mass / ENNReal.ofReal norm ≤ (ENNReal.ofReal lam)⁻¹ * bound := by
    let g (_ : Bond → Bool) (A H : Set (Fin 6 → ℤ)) (_ _ : Fin 6 → ℤ) (_ _ : Fin 2 → Fin 6 → ℤ) :=
      ENNReal.ofReal (bracket A H) * ENNReal.ofReal (V A H)
    have hi' : (0 : Fin r) < i := Fin.pos_iff_ne_zero.mpr hi
    have hsw := two_seeded_cycle_switching_of_inputs @switching_lemma
      resolved_two_contact_mass_and_marginal @pivotal_path_order L hL₁ β hβpos hβ r hr i hi
      g (fun _ _ _ _ _ _ => measurable_const) 0 0 le_rfl hi'
    dsimp only at hsw
    simp only [g, Fin.val_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hsw
    have hSource := Auxiliary366.cycle_input_le hζ i extra (fun A H => ENNReal.ofReal (bracket A H))
    let u := ENNReal.ofReal (cycleUnitU L β r)
    let e := ENNReal.ofReal (if extra.isSome then ζ else 1)
    have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
    have heq : ENNReal.ofReal norm = u * e := ENNReal.ofReal_mul hu.le
    have hd : mass / ENNReal.ofReal norm = mass / e / u := by
      rw [heq, mul_comm u e]
      simp only [div_eq_mul_inv, ENNReal.mul_inv
        (.inr ENNReal.ofReal_ne_top : e ≠ 0 ∨ u ≠ ⊤)
        (.inr (ENNReal.ofReal_pos.mpr hu).ne' : e ≠ ⊤ ∨ u ≠ 0), mul_assoc]
    rw [hd]
    refine (ENNReal.div_le_div_right hSource _).trans ?_
    rw [hsw]
    rw [show bound = Auxiliary366.contactBracket L β (fun ω A H y y' v =>
        ENNReal.ofReal (poly ω y y' v * bracket A H * V A H)) from rfl,
      Auxiliary366.contact_eq_arrows]
    refine mul_le_mul' le_rfl (ENNReal.div_le_div_right (Auxiliary532.rb_mono L β ?_) _)
    intro ω A
    refine tsum_le_tsum fun H => tsum_le_tsum fun v => tsum_le_tsum fun w =>
      tsum_le_tsum fun x => tsum_le_tsum fun y => mul_le_mul' le_rfl ?_
    have hp (y y' v : Fin 6 → ℤ) : 0 ≤ poly ω y y' v := by
      dsimp [poly]
      positivity
    rw [ENNReal.ofReal_mul' (hV _ _), ENNReal.ofReal_mul (hp _ _ _), ← mul_assoc]
    refine mul_le_mul' (mul_le_mul' ?_ le_rfl) le_rfl
    exact Auxiliary366.count_choose_bound hr i hi ω (y 0) (y 1) w nχ hn
  have hbound : bound ≤ ENNReal.ofReal (C * j ^ (1 + κ / 16)) := by
    let Y (A H : Set (Fin 6 → ℤ)) := mergeRate L A H / ENNReal.ofReal (G * χ)
    let f (ω : Bond → Bool) (A H : Set (Fin 6 → ℤ)) (x v : Fin 6 → ℤ) :=
      ENNReal.ofReal ((1 + ((pivotalDist ω x v : ℝ) / nχ)) ^ (r - 2) * bracket A H * V A H)
    have hsplit : bound ≤ (2 : ℝ≥0∞) ^ (r - 2) * 2 *
        Auxiliary366.oneContact L β (fun ω A H x v => Y A H * f ω A H x v) := by
      refine Auxiliary366.contact_reduce hG hχ ((2 : ℝ≥0∞) ^ (r - 2)) (by simp)
        (fun ω A H y y' v => ENNReal.ofReal (poly ω y y' v * bracket A H * V A H)) f ?_
      intro ω A H y y' v
      have h := Auxiliary532.ofReal_poly_le (P := bracket A H * V A H)
        (D := ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ))
        (D₁ := (pivotalDist ω y v : ℝ)) (D₂ := (pivotalDist ω y' v : ℝ)) (r - 2) hn.le
        (by push_cast; exact le_rfl) (by positivity) (by positivity) (by positivity)
      simpa only [f, poly, mul_assoc, mul_comm, mul_left_comm] using h
    have hRow (A B : Finset Site) (k : ℕ) (ha : A.Nonempty) (hd : Disjoint A B)
        (hk : k = 1 ∨ k = 2) :
        attachRate L β k A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β k A B ∧ contactLoss L β k A B ≤ Cr / G := by
      obtain ⟨hn, hu, _⟩ := loss_row hL₁ hβ A B ha hd k hk
      exact ⟨Auxiliary1004.attachRate_le_inv hL₁ hβ hG k A, hn, by simpa only [Cr,one_div] using hu⟩
    have hMean := Auxiliary366.attachment_mean_bound hβ hG hχ m (fun A hA =>
      (hRow A ∅ m hA (by simp) hm).1)
    have hbr (A H : Set (Fin 6 → ℤ)) (hA : A.Finite) (hH : H.Finite)
        (hAn : A.Nonempty) (hdis : Disjoint A H) :
        ENNReal.ofReal (bracket A H) ≤ ENNReal.ofReal (2 + Cr) * ENNReal.ofReal G⁻¹ := by
      have hne : hA.toFinset.Nonempty := by simpa [← Finset.coe_nonempty, hA.coe_toFinset] using hAn
      have hd : Disjoint hA.toFinset hH.toFinset := by
        simpa [← Finset.disjoint_coe, hA.coe_toFinset, hH.coe_toFinset] using hdis
      obtain ⟨hDa, hLoss, hLoss'⟩ := hRow _ _ m hne hd hm
      have hDa₀ := Auxiliary280.finLift_attach_nonneg hG.le m (hA.toFinset : Set (Fin 6 → ℤ))
      rw [finLift_coe] at hDa₀
      unfold bracket Auxiliary2654.bracket Auxiliary155.residualBound
      rw [← hA.coe_toFinset, ← hH.coe_toFinset, finLift_coe, finLift_coe,
        ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 + Cr)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hab := abs_sub_le (attachRate L β m hA.toFinset) 0
        (volumeBiasedReal L β (finLift (attachRate L β m)))
      rw [sub_zero, zero_sub, abs_neg, abs_of_nonneg hDa₀, abs_of_nonneg hMean.1] at hab
      calc
        _ ≤ G⁻¹ + G⁻¹ + Cr / G := by linarith [hMean.2]
        _ = _ := by rw [div_eq_mul_inv]; ring
    let B := fun A H => Y A H * ENNReal.ofReal (bracket A H)
    let c := ENNReal.ofReal (j ^ (-α))
    let gamma := ENNReal.ofReal G⁻¹
    have hcap := Auxiliary366.oneContact_cutoff hβ hζ r hr nχ hn.le bracket extra.isSome c
      (ENNReal.ofReal (2 + Cr)) gamma hbr
    have htail := ht H (le_trans (le_max_right _ _) hN) hG0 hj
    have hsmall := he H (le_trans (le_max_left _ _) hN) hj hj1 hG0 hη hloss hsq m hm
    have hBD : oneContact L β (fun _ A H _ _ => B A H) ≤
        ENNReal.ofReal (Ce * j ^ (1 + 1/1000:ℝ)) := by
      rw [oneContact_base]
      exact hsmall
    have hc : c ^ r = ENNReal.ofReal (j ^ (-(κ / 16))) := by
      change ENNReal.ofReal (j ^ (-α)) ^ r = _
      rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast,
        ← Real.rpow_mul (show 0 ≤ j from hj.le)]
      congr 2
      have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
      unfold α
      field_simp
    have htotal := hsplit.trans (mul_le_mul' le_rfl (hcap.trans
      (add_le_add (mul_le_mul' le_rfl hBD) (mul_le_mul' le_rfl htail))))
    refine htotal.trans ?_
    rw [hc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ j ^ (-(κ / 16))),
      ← ENNReal.ofReal_mul (by positivity : 0 ≤ 2 + Cr), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    have hpow : (2 : ℝ≥0∞) ^ (r - 2) * 2 = ENNReal.ofReal (2 ^ (r - 2) * 2) := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
      norm_num
    rw [hpow, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    unfold C
    rw [mul_assoc (2 ^ (r - 2) * 2 : ℝ) (Ce + (2 + Cr) * Ct)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have he₁ : j ^ (-(κ / 16)) * ((Ce) * j ^ (1 + 1/1000:ℝ)) ≤
        (Ce) * j ^ (1 + κ / 16) := by
      rw [mul_left_comm, ← Real.rpow_add (show 0 < j from hj)]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num [κ])) (by positivity)
    have he₂ : (2 + Cr) * (Ct * j ^ 2) ≤ (2 + Cr) * Ct * j ^ (1 + κ / 16) := by
      rw [← mul_assoc, ← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num [κ])) (by positivity)
    rw [add_mul (Ce) ((2 + Cr) * Ct)]
    exact add_le_add he₁ he₂
  have hbf : bound < ⊤ := hbound.trans_lt ENNReal.ofReal_lt_top
  have hmf : mass < ⊤ := by
    have ht : mass / ENNReal.ofReal norm < ⊤ := hmass.trans_lt
      (ENNReal.mul_lt_top (ENNReal.inv_lt_top.mpr (ENNReal.ofReal_pos.mpr hlam)) hbf)
    by_contra! h
    rw [top_le_iff.mp h, ENNReal.top_div_of_ne_top ENNReal.ofReal_ne_top] at ht
    exact (lt_irrefl _ ht)
  refine Auxiliary155.mass_le_of_div_le ?_ hnorm ?_
  · simp only [Auxiliary155.mass_eq_rootBracket, Auxiliary155.residualTerm, Auxiliary155.markedWeight]
    simpa only [mass, bracket, Auxiliary2654.bracket,
      finLift_coe] using hmf
  · have ht' : (ENNReal.ofReal lam)⁻¹ * bound ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.inv_ne_top.mpr (ENNReal.ofReal_pos.mpr hlam).ne') hbf.ne
    have hreal := ENNReal.toReal_mono ht' hmass
    rw [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_ofReal hnorm.le, ENNReal.toReal_ofReal (show 0 ≤ lam from hlam.le)] at hreal
    have hb := ENNReal.toReal_mono ENNReal.ofReal_ne_top hbound
    rw [ENNReal.toReal_ofReal (by positivity)] at hb
    have hi' : lam⁻¹ ≤ (c₀*j)⁻¹ := by simpa only [one_div] using (one_div_le_one_div_of_le
      (mul_pos hc₀ hj) hl)
    have hx := hreal.trans (mul_le_mul hi' hb ENNReal.toReal_nonneg (by positivity))
    rw [Real.rpow_add hj, Real.rpow_one, mul_inv_rev] at hx
    have hy : mass.toReal / norm ≤ c₀⁻¹ * C * j ^ (κ / 16) := by
      convert hx using 1
      field_simp
    simp only [Auxiliary155.mass_eq_rootBracket, Auxiliary155.residualTerm, Auxiliary155.markedWeight]
    simpa only [mass, bracket, Auxiliary2654.bracket,
      finLift_coe] using! hy

/-- Uniform control of every generator needed for the finite descent.
The moment order and constant are fixed before the window and the spread. -/
theorem seeds (R : ℕ) (M c₀ C₀ : ℝ) (hc : 0 < c₀) (hC : 0 < C₀) (Cmom Cpiv : ℕ → ℝ) :
    ∃ J : ℕ, ∃ D > (0:ℝ), ∀ {L β N j}, Moments L β M Cmom Cpiv N → J ≤ N →
    0 < j → j ≤ 1 → c₀ ≤ flowG L β → c₀ * j ≤ flowLambda L β →
    eta1 L β + eta2 L β ≤ ENNReal.ofReal (C₀*j) →
    ((lossP L β).toReal + lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3) ≤ C₀ * j →
    Auxiliary367.pairs L β (fun A B =>
      Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β)) A B ^ 2) ≤
      ENNReal.ofReal (C₀ * j ^ (1 + 1/250 : ℝ)) →
    ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ B : ℝ, D * j ^ (Auxiliary367.kappa / 16) ≤ B →
      Auxiliary155.SeedControl L β r B := by
  induction R with
  | zero =>
    refine ⟨1, 1, zero_lt_one, ?_⟩
    intro L β N j H hN hj hj1 hG hl hη hloss hsq r inst hr hrR
    omega
  | succ R ih =>
    obtain ⟨J,D,hD,ha⟩ := ih
    by_cases hR : 2 ≤ R+1
    · obtain ⟨J₁,D₁,hD₁,h₁⟩ := residual (R+1) hR M c₀ C₀ hc hC Cmom Cpiv
      obtain ⟨J₂,D₂,hD₂,h₂⟩ := chord_bound (R+1) hR M c₀ C₀ hc hC Cmom Cpiv
      refine ⟨max J (max J₁ J₂), max D (max D₁ D₂), lt_max_of_lt_left hD, ?_⟩
      intro L β N j H hN hj hj1 hG hl hη hloss hsq r inst hr hrR B hb
      simp only [max_le_iff] at hN
      rw [max_mul_of_nonneg _ _ (by positivity), max_mul_of_nonneg _ _ (by positivity)] at hb
      simp only [max_le_iff] at hb
      rcases Nat.lt_or_eq_of_le hrR with h | h
      · exact ha H hN.1 hj hj1 hG hl hη hloss hsq r hr (by omega) B hb.1
      subst r
      have hsub : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using H.sub
      have hg := mul_pos (hc.trans_le hG) (chiReal_pos hsub)
      have hlam := (mul_pos hc hj).trans_le hl
      have hn (e : Option (Fin (R+1))) : 0 < Auxiliary155.seedNorm L β (R+1) e := by
        have hu : 0 < cycleUnitU L β (R+1) := mul_pos
          (mul_pos (chiReal_pos hsub) (pow_pos hg _)) hlam
        have hζ := zero_lt_one.trans_le (one_le_zetaReal hsub)
        unfold Auxiliary155.seedNorm
        split <;> positivity
      exact ⟨fun i hi e m hm => (h₁ H hN.2.1 hj hj1 hG hl hη hloss hsq i hi e m hm).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb.2.1 (hn e).le)),
        fun i hi e k l hkl => (h₂ H hN.2.2 hj hj1 hG hl hsq i hi e k l hkl).trans
          (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hb.2.2 (mul_pos hg (hn e)).le))⟩
    · refine ⟨1, 1, zero_lt_one, ?_⟩
      intro L β N j H hN hj hj1 hG hl hη hloss hsq r inst hr hrR
      omega

-- A fresh polynomial bound allows the comparison of the high ranks to
-- start later than the initial point of the history, if needed.
theorem crude (r : ℕ) [NeZero r] (hr : 2 ≤ r) (M c₀ : ℝ) (hc : 0 < c₀)
    (Cmom Cpiv : ℕ → ℝ) :
    ∃ D > (0:ℝ), ∀ {L β N j}, Moments L β M Cmom Cpiv N → 4*r+2 ≤ N →
    0 < j → c₀ ≤ flowG L β → c₀ * j ≤ flowLambda L β →
    (∀ i : Fin r, i ≠ 0 →
      |normalizedCycleSum L β r (markVector [0,i])| ≤ D / j) ∧
    (∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
      |normalizedCycleSum L β r (markVector (List.ofFn m))| ≤ D / j) := by
  obtain ⟨C,hC,hv⟩ := pair_moments (r*2) (by omega) M Cmom Cpiv
  obtain ⟨A,hA,ha⟩ := rate_bound 1 le_rfl M Cmom
  obtain ⟨B,hB,hb⟩ := rate_bound 2 (by decide) M Cmom
  let W := A + (C + B*4) + (C/c₀)*2
  have hw : 0 < W := by unfold W; positivity
  refine ⟨W/c₀ + W/c₀, by positivity, ?_⟩
  intro L β N j H hN hj hG hl
  have hg := hc.trans_le hG
  have hd := (mul_pos hc hj).trans_le hl
  have hsub : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using H.sub
  have hχ := chiReal_pos hsub
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hsub)
  have hu : 0 < cycleUnitU L β r := by unfold cycleUnitU; positivity
  have hβ₀ : 0 < β := NNReal.coe_pos.mp (by linarith only [H.half])
  have hn := Auxiliary372.scale_pos H.large hβ₀ hg hχ
  have raw (i : Fin r) (hi : i ≠ 0) :
      Auxiliary372.raw L β i (ENNReal.ofReal (zetaReal L β)) / ENNReal.ofReal (cycleUnitU L β r) ≤
        ENNReal.ofReal (W/c₀/j) := by
    have hs := Auxiliary372.switched
      (fun L hL β hβ hs r _ hr =>
        two_seeded_cycle_switching_of_inputs @switching_lemma
          resolved_two_contact_mass_and_marginal @pivotal_path_order L hL β hβ hs r hr)
      H.large hβ₀ H.sub hg hr hi (ENNReal.ofReal (zetaReal L β))
    have ht := Auxiliary372.contact_bound H.sub hg hi hn (ENNReal.ofReal (zetaReal L β))
      1 1 le_rfl 0 (by simp) (by simp) (by simp)
    simp only [Auxiliary372.pair_eq, Nat.add_zero, one_pow, mul_one] at ht
    obtain ⟨hvol,hpiv⟩ := hv H (by omega)
    have h1 := ha H (by omega)
    simp only [pow_one] at h1
    have hp := hpiv.trans (ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hC.le hc hG))
    have hbound := ht.trans (add_le_add (add_le_add h1
      (add_le_add hvol (mul_le_mul_left (hb H (by omega)) _))) (mul_le_mul_left hp _))
    rw [hs]
    refine (mul_le_mul_right hbound _).trans ?_
    have he : ENNReal.ofReal A + (ENNReal.ofReal C + ENNReal.ofReal B * 4) +
        ENNReal.ofReal (C/c₀) * 2 = ENNReal.ofReal W := by
      unfold W
      simp only [ENNReal.ofReal_add (by positivity : 0 ≤ A) (by positivity : 0 ≤ C+B*4),
        ENNReal.ofReal_add hC.le (by positivity : 0 ≤ B*4), ENNReal.ofReal_mul hB.le,
        ENNReal.ofReal_mul (by positivity : 0 ≤ C/c₀), ENNReal.ofReal_ofNat,
        ENNReal.ofReal_add (by positivity : 0 ≤ A+(C+B*4)) (by positivity : 0 ≤ (C/c₀)*2)]
    rw [he, mul_comm, ← div_eq_mul_inv, ← ENNReal.ofReal_div_of_pos hd, div_div]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left hw.le (mul_pos hc hj) hl)
  have hnonneg (a : Fin r → ℕ) : 0 ≤ normalizedCycleSum L β r a := by
    unfold normalizedCycleSum
    positivity
  rw [add_div]
  constructor
  · intro i hi
    rw [abs_of_nonneg (hnonneg _)]
    exact (Auxiliary372.rooted_bound (a := markVector [0,i]) hi
      (by simp [markVector, hi]) (by simp [markVector, hi.symm])
      (by simp [sum_markVector]) (by simp [sum_markVector]) hζ hu (by positivity)
      (raw i hi)).2.trans (le_add_of_nonneg_right (by positivity))
  · intro m hm
    obtain ⟨u,hu',v,hv',hne⟩ := Auxiliary155.spread_of_image m hm
    let i : Fin r := ⟨1, by omega⟩
    have hi : i ≠ 0 := by simp [i, Fin.ext_iff]
    have h := Auxiliary372.result H.sub hu (by positivity) raw i (markVector (List.ofFn m)) hi
      (by simp [sum_markVector]) ⟨u,v,hne,List.count_pos_iff.mpr hu',List.count_pos_iff.mpr hv'⟩
    rw [abs_of_nonneg (hnonneg _)]
    exact (le_add_of_nonneg_left (hnonneg _)).trans h.2.2

end
end Auxiliary2654
end Z6
