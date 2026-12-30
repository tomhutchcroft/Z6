module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Proofs.ProjectedAttachmentOperatorTransportAux
public import Z6.Proofs.AdmissibleKernelSchurBoundsAux
public import Z6.Proofs.MixedContactPathSeriesDominationAux
public import Z6.Evolution.MarkedAttachmentMeansAux
public import Z6.Proofs.FourierVarianceThresholds
public import Z6.Proofs.BackwardAdditiveMarkDissipationAux
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.MixedContactMassIncrementAux
import Z6.Evolution.GeneratorAux
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Model.Monotonicity
import Z6.Evolution.PhiBounds
import Z6.Bridge.Moments
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import all Z6.Evolution.StoppedHistoryAvailability
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.BoxTruncation
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.ClusterShapeScoreDifference
public import Z6.Proofs.TwoStageClusterExplorationTranscriptAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureFourierMarkTransportAux
import all Z6.Proofs.EarlierClusterContactExposureTail
import all Z6.Proofs.ProjectedAttachmentOperatorTransport

/-!
# Dissipation of the backward additive mark

The auxiliary module reduces a fixed pair of earlier and present shape events to finitely many
incident bonds. Thus the merger-generator premise is unnecessary. Backward averaging normalizes
these sums and preserves the Fourier mark.

The lower differential bound on pair probabilities gives a summable upper bound on their supremum
over a compact interval by integrating backwards from the right endpoint. This justifies summing
derivatives even at the start of the transport.
-/

@[expose] public section
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary831
open Classical
open Auxiliary77 (Site Shape shift weight rawWeight)
open Auxiliary150 (atom)
open Auxiliary120 (present coupling Sample)
noncomputable section

variable {L : ℕ} {s b t : ℝ≥0} {a : Shape → Site}

open Auxiliary77 (covariant shift_shift shift_zero rep)
variable {k : freq} {f : Shape → ℂ}

theorem probLower (D : Data L s a f k) (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (A : Shape) : ∃ r, HasDerivAt (fun x : ℝ => P L x.toNNReal A) r b ∧
      - (P L b A * (vol A * (susceptibility L b).toReal)) ≤ r := by
  obtain ⟨r,hr,_,hr'⟩ := probD D hs hb A
  have hW : (∑' B, rate L A B * Auxiliary93.shapeProb L b A.1 B.1) ≤ n A * susceptibility L b := by
    refine le_trans (tsum_le_tsum fun B => ?_) ((Auxiliary153.attach_bound hb A (Finset.Subset.refl A.1)).trans (Auxiliary49.attachMoment_one_le D.hL b A.1))
    rw [mul_comm]; exact mul_le_mul_right (le_mul_of_one_le_left' (npos B)) _
  have htop := ENNReal.mul_ne_top (nfin A) (susceptibility_lt_top hb).ne
  have hu : Summable (fun B => W L b (A,B)) := by
    simpa only [ENNReal.toReal_mul] using ENNReal.summable_toReal (ne_top_of_le_ne_top htop hW)
  have hv : (∑' B, W L b (A,B)) ≤ vol A * (susceptibility L b).toReal := by
    simpa only [ENNReal.tsum_toReal_eq (fun i => ne_top_of_tsum_ne_top (ne_top_of_le_ne_top htop hW) i), ENNReal.toReal_mul,n,ENNReal.toReal_natCast]
      using ENNReal.toReal_mono htop hW
  have hu' : HasSum (fun p : AB => if p.1 = A then R L b p else 0) (P L b A * ∑' B, W L b (A,B)) := by
    have hi : Function.Injective (fun B : Shape => (A,B)) := fun _ _ h => (Prod.mk.inj h).2
    refine (hi.hasSum_iff ?_).mp ((hu.hasSum.mul_left (P L b A)).congr_fun fun i => by change (if A = A then R L b (A,i) else 0) = _; simp [R,P,mul_comm])
    rintro ⟨i,j⟩ h; simp at h; simp [Ne.symm h]
  refine ⟨_,hr,(neg_le_neg (mul_le_mul_of_nonneg_left hv ENNReal.toReal_nonneg)).trans (hasSum_le (fun p => ?_) hu'.neg hr')⟩
  dsimp only [jump]; have hn : 0 ≤ R L b p := by unfold R W; positivity
  by_cases h : p.1 = A
  · simp only [← h,ite_true,mul_div_cancel_right₀ _ (show vol p.1 ≠ 0 by exact_mod_cast p.1.2.card_pos.ne')]
    split <;> linarith
  simp only [ite_eq_right h,sub_zero,neg_zero]
  exact div_nonneg (mul_nonneg (mul_nonneg (by split <;> norm_num) hn) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

theorem QLower (D : Data L s a f k) (hs : s ≤ b) (ht : (b : ℝ≥0∞) < criticalIntensity L) (p : AB) : ∃ r, HasDerivAt (fun x : ℝ => Q L x.toNNReal a p) r b ∧
      -(Q L b a p * (d p * (susceptibility L b).toReal)) ≤ r := by
  let c := (rate L p.1 p.2).toReal
  let w := if a p.1 = 0 ∧ Disjoint p.2.1 p.1.1 then c else 0
  have eq (u : ℝ≥0) (hu : (u : ℝ≥0∞) < criticalIntensity L) : Q L u a p = P L u p.1 * P L u p.2 * (Real.exp (u * c) * w) := by
    rw [Qval hu D.ha]; by_cases h : Disjoint p.2.1 p.1.1
    · have he := congrArg ENNReal.toReal (Auxiliary93.shapeProb_delete D.hL u h)
      rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (Real.exp_pos _).le,Auxiliary45.mergeRate_symm,neg_mul, Real.exp_neg] at he
      change P L u p.2 = (Real.exp (u * c))⁻¹ * _ at he; rw [he]; by_cases h₀ : a p.1 = 0
      · simp only [w,h₀,h,ite_true,and_self,R,W,c,P]
        field_simp
      simp [w,h₀]
    simp [w,h,R,W,Auxiliary93.shapeProb_eq_zero h]
  obtain ⟨r,hr,hr'⟩ := probLower D hs ht p.1; obtain ⟨v,hv,hv'⟩ := probLower D hs ht p.2
  have h := (hr.mul hv).mul (((hasDerivAt_id' (b : ℝ)).mul_const c).exp.mul_const w)
  refine ⟨_,h.congr_of_eventuallyEq ?_,?_⟩
  · have hu : ∀ᶠ x : ℝ in 𝓝 (b : ℝ), (x.toNNReal : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.continuous_coe.comp continuous_real_toNNReal).continuousAt.eventually (gt_mem_nhds (by simpa using ht))
    filter_upwards [hu,Ici_mem_nhds (show (0 : ℝ) < b from D.hpos.trans_le hs)] with y hy hy'
    rw [eq _ hy,Real.coe_toNNReal _ hy']; rfl
  simp only [eq b ht,Real.toNNReal_coe,Pi.mul_apply,one_mul]; have hc : 0 ≤ c := ENNReal.toReal_nonneg
  have hw : 0 ≤ w := by unfold w; split <;> positivity
  refine le_trans ?_ (le_add_of_nonneg_right (by unfold P; positivity))
  convert mul_le_mul_of_nonneg_right (add_le_add (mul_le_mul_of_nonneg_right hr' (show 0 ≤ P L b p.2 from ENNReal.toReal_nonneg))
    (mul_le_mul_of_nonneg_left hv' (show 0 ≤ P L b p.1 from ENNReal.toReal_nonneg)))
    (show 0 ≤ Real.exp (b * c) * w by positivity) using 1
  unfold d vol; ring

abbrev M (p : AB) : ℝ := vol p.1 ^ 2 * vol p.2
abbrev N (p : AB) : ℝ := vol p.1 ^ 3 * vol p.2 ^ 2
theorem pos (A : Shape) : 1 ≤ vol A := by exact_mod_cast A.2.card_pos
theorem MN (p : AB) : M p ≤ N p ∧ M p * d p ≤ 2 * N p := by
  have h₁ : vol p.1 ≤ vol p.1 * vol p.2 := le_mul_of_one_le_right (Nat.cast_nonneg _) (pos _)
  have h₂ : vol p.2 ≤ vol p.1 * vol p.2 := le_mul_of_one_le_left (Nat.cast_nonneg _) (pos _)
  have he : M p * (vol p.1 * vol p.2) = N p := by unfold M N; ring
  have hm : 0 ≤ M p := by unfold M vol; positivity
  rw [← he]
  exact ⟨le_mul_of_one_le_right hm ((pos _).trans h₁), by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left (by change vol p.1 + vol p.2 ≤ _; linarith) hm⟩

/-- The error in the capped free-box moment is bounded by the weighted exit and volume tails.
These are the second and third moments used in the pair bound below. -/
theorem box_moment_transfer (L : ℕ) (t : ℝ≥0) (j : ℕ)
    (cfg : ℕ → (Bond → Bool) → Bond → Bool) (hcfg : ∀ n, Measurable (cfg n))
    (hinside : ∀ (R : ℕ) ω, (∀ y ∈ cluster ω 0, ∀ i, |y i| ≤ (R : ℤ)) →
      cluster (cfg (R + L) ω) 0 = cluster ω 0)
    (hexit : Tendsto (fun R : ℕ => ⨆ (b : ℝ≥0) (_ : b ≤ t),
      ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
        ((cluster ω 0).encard : ℝ≥0∞) ^ j ∂percolationMeasure L b) atTop (𝓝 0))
    (htail : Tendsto (fun R : ℕ => ⨆ (b : ℝ≥0) (_ : b ≤ t),
      ∫⁻ ω in {ω | (R : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ j},
        ((cluster ω 0).encard : ℝ≥0∞) ^ j ∂percolationMeasure L b) atTop (𝓝 0)) :
    volumeMoment L t j ≠ ⊤ := by
  let μ := percolationMeasure L t
  let v (ω : Bond → Bool) := ((cluster ω 0).encard : ℝ≥0∞) ^ j
  obtain ⟨R,hR,hR'⟩ := ((hexit.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞))).and
    (htail.eventually (gt_mem_nhds (zero_lt_one' ℝ≥0∞)))).exists
  let E := {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|}
  let V := {ω | (R : ℝ≥0∞) ≤ v ω}
  let g (ω : Bond → Bool) := min (v (cfg (R+L) ω)) (R : ℝ≥0∞)
  have hE : (∫⁻ ω in E, v ω ∂μ) < 1 := by refine lt_of_le_of_lt ?_ hR; exact le_iSup₂_of_le t le_rfl le_rfl
  have hV : (∫⁻ ω in V, v ω ∂μ) < 1 := by refine lt_of_le_of_lt ?_ hR'; exact le_iSup₂_of_le t le_rfl le_rfl
  have hg : Measurable g :=
    (((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).pow_const j).comp (hcfg _)).min measurable_const
  have he : volumeMoment L t j ≤ (∫⁻ ω, g ω ∂μ) + ((∫⁻ ω in E, v ω ∂μ) + ∫⁻ ω in V, v ω ∂μ) := by
    change (∫⁻ ω, v ω ∂μ) ≤ _
    have hu : (E ∪ V)ᶜ ∪ (E ∪ V) = univ := compl_union_self _
    conv_lhs => rw [← setLIntegral_univ, ← hu]
    refine (lintegral_union_le ..).trans (add_le_add ((setLIntegral_mono hg ?_).trans
      (setLIntegral_le_lintegral _ _)) (lintegral_union_le ..))
    intro ω hω
    have hi := not_or.mp (show ¬ (ω ∈ E ∨ ω ∈ V) from hω)
    have hiy : ∀ y ∈ cluster ω 0, ∀ i, |y i| ≤ (R : ℤ) :=
      fun y hy i => le_of_not_gt fun h => hi.1 ⟨y,hy,i,h⟩
    exact le_min (by unfold v; rw [hinside R ω hiy]) (le_of_not_ge hi.2)
  have hfin : (∫⁻ ω, g ω ∂μ) ≠ ⊤ := ne_top_of_le_ne_top (b := ∫⁻ _ : Bond → Bool, (R : ℝ≥0∞) ∂μ)
    (by simp [μ]) (lintegral_mono fun _ => min_le_right _ _)
  exact ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.add_ne_top.mpr
    ⟨(hE.trans ENNReal.one_lt_top).ne,(hV.trans ENNReal.one_lt_top).ne⟩⟩) he

abbrev MomentControl (L : ℕ) := ∀ t : ℝ≥0, (t : ℝ≥0∞) < criticalIntensity L →
  ∀ j, volumeMoment L t j ≠ ⊤

theorem momentBound (hmom : MomentControl L) (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (hbt : b ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L) (a : Shape → Site) (S : Finset AB) :
    ∑ p ∈ S, Q L b a p * N p ≤ (volumeMoment L t 3 * volumeMoment L t 2).toReal := by
  have hc : ∑' A, mass L b a A * n A ^ 4 = volumeMoment L b 3 := by
    simp_rw [show ∀ A, n A ^ 4 = n A ^ 2 * n A ^ 2 from fun _ => by ring, ← mul_assoc, mass_n hb, mul_right_comm _ (susceptibility L b)]
    rw [ENNReal.tsum_mul_right,Auxiliary77.rawWeight_test hb,volumeBiased,
      ENNReal.div_mul_cancel (zero_lt_one.trans_le (one_le_susceptibility L b)).ne' (susceptibility_lt_top hb).ne]
    apply lintegral_congr_ae; filter_upwards [ae_encard_cluster_ne_top hb] with ω hω
    have hf := Set.encard_ne_top_iff.1 (ENat.toENNReal_ne_top.1 hω)
    have hn : hf.toFinset.Nonempty := ⟨0, hf.mem_toFinset.mpr (mem_cluster_self ω 0)⟩
    simp [finLift,hf,hn,n,Auxiliary77.rep,shift,hf.encard_eq_coe_toFinset_card]; ring
  have hm (k : ℕ) : volumeMoment L b k ≤ volumeMoment L t k := lintegral_cluster_mono L hbt (Bridge.measurable_coe_encard.pow_const k) fun _ _ h =>
      pow_le_pow_left' (ENat.toENNReal_le.2 (Set.encard_le_encard h)) _
  let G (p : AB) := pair L b a p.1 p.2 * (n p.1 ^ 3 * n p.2 ^ 2)
  have h : ∑' p, G p ≤ volumeMoment L t 3 * volumeMoment L t 2 := by
    refine le_trans ?_ (mul_le_mul (hm 3) (hm 2) zero_le zero_le)
    rw [tsum_prod (f := fun A B => pair L b a A B * (n A ^ 3 * n B ^ 2)),← hc,← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun A => ?_; simp_rw [mul_left_comm _ (n A ^ 3)]
    rw [ENNReal.tsum_mul_left, pow_succ (n A) 3]
    exact (mul_le_mul_right (pair_row hL hb a A) _).trans_eq (by ac_rfl)
  have ht' := ENNReal.mul_ne_top (hmom t ht 3) (hmom t ht 2)
  have hu := ENNReal.toReal_mono ht' ((sum_le_tsum (f := G) S).trans h)
  rw [ENNReal.toReal_sum (fun i _ => ne_top_of_tsum_ne_top (ne_top_of_le_ne_top ht' h) i)] at hu
  simpa only [G,n,ENNReal.toReal_mul,ENNReal.toReal_pow,ENNReal.toReal_natCast] using hu

theorem envelope (hmom : MomentControl L) (D : Data L s a f k) (hs : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L) : ∃ u : AB → ℝ, Summable u ∧ ∀ p (b : ℝ≥0), s ≤ b → b ≤ t → Q L b a p * M p ≤ u p := by
  let C := (susceptibility L t).toReal
  let B := (volumeMoment L t 3 * volumeMoment L t 2).toReal
  let G (p : AB) (x : ℝ) := Q L x.toNNReal a p * M p
  let K (p : AB) (x : ℝ) := Q L x.toNNReal a p * N p * (2 * C)
  have hC : 0 ≤ C := ENNReal.toReal_nonneg
  have hK (p x) : 0 ≤ K p x := by unfold K Q N vol; positivity
  have hx (x : ℝ) (h : x ∈ Icc (s : ℝ) t) : s ≤ x.toNNReal ∧ x.toNNReal ≤ t ∧ (x.toNNReal : ℝ≥0∞) < criticalIntensity L := by
    have h₁ : x.toNNReal ≤ t := by simpa using Real.toNNReal_le_toNNReal h.2
    exact ⟨by simpa using Real.toNNReal_le_toNNReal h.1,h₁,(ENNReal.coe_le_coe.mpr h₁).trans_lt ht⟩
  have hd (p : AB) (x : ℝ) (h : x ∈ Icc (s : ℝ) t) : ∃ r, HasDerivAt (fun y : ℝ => Q L y.toNNReal a p) r x ∧
        -(Q L x.toNNReal a p * (d p * (susceptibility L x.toNNReal).toReal)) ≤ r := by
    obtain ⟨r,hr,he⟩ := QLower D (hx x h).1 (hx x h).2.2 p
    rw [Real.coe_toNNReal _ (s.coe_nonneg.trans h.1)] at hr; exact ⟨r,hr,he⟩
  choose r hr hr' using hd
  have hkc (p : AB) : ContinuousOn (K p) (Icc (s : ℝ) t) :=
    fun x h => (((hr p x h).continuousAt.mul continuousAt_const).mul continuousAt_const).continuousWithinAt
  have hi (p) := (hkc p).intervalIntegrable_of_Icc (μ := volume) (show (s : ℝ) ≤ t from hs)
  refine ⟨fun p => G p t + ∫ x in (s : ℝ)..t, K p x, ?_, ?_⟩
  · refine summable_of_sum_le (fun p => add_nonneg (by unfold G M vol Q; positivity)
      (intervalIntegral.integral_nonneg_of_forall hs (hK p))) (c := B + ∫ _ in (s : ℝ)..t, B * (2*C)) fun S => ?_
    rw [Finset.sum_add_distrib,← intervalIntegral.integral_finsetSum (fun p _ => hi p)]; apply add_le_add
    · simp only [G,Real.toNNReal_coe]
      exact (Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_left (MN p).1 ENNReal.toReal_nonneg).trans (momentBound hmom D.hL ht le_rfl ht a S)
    have hsum : ContinuousOn (fun x => ∑ p ∈ S, K p x) (Icc (s : ℝ) t) := continuousOn_finsetSum _ fun p _ => hkc p
    apply intervalIntegral.integral_mono_on hs (hsum.intervalIntegrable_of_Icc hs) intervalIntegrable_const
    intro x h; simp only [K,← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (momentBound hmom D.hL (hx _ h).2.2 (hx _ h).2.1 ht a S) (by positivity)
  intro p b hb hbt; have sub : Icc (b : ℝ) t ⊆ Icc (s : ℝ) t := Icc_subset_Icc_left hb
  have hg : ContinuousOn (G p) (Icc (b : ℝ) t) := fun x h =>
    ((hr p x (sub h)).continuousAt.mul continuousAt_const).continuousWithinAt
  have hl := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le (show (b : ℝ) ≤ t from hbt) hg (g' := fun x => deriv (G p) x)
    (fun x h => ((hr p x (sub (Ioo_subset_Icc_self h))).mul_const (M p)).differentiableAt.hasDerivAt.hasDerivWithinAt)
    ((hkc p).neg.mono sub |>.integrableOn_Icc) (by
      intro x h; have h' := sub (Ioo_subset_Icc_self h)
      rw [Pi.neg_apply,show deriv (G p) x = _ from ((hr p x h').mul_const (M p)).deriv]
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (hr' p x h') (show 0 ≤ M p by unfold M vol; positivity))
      rw [neg_mul,neg_le_neg_iff]; have hm : (susceptibility L x.toNNReal).toReal ≤ C :=
        ENNReal.toReal_mono (susceptibility_lt_top ht).ne (susceptibility_mono L (hx _ h').2.1)
      convert mul_le_mul_of_nonneg_left (mul_le_mul (MN p).2 hm ENNReal.toReal_nonneg
        (by unfold N vol; positivity)) (show 0 ≤ Q L x.toNNReal a p from ENNReal.toReal_nonneg) using 1 <;> (try unfold K) <;> ring)
  simp only [Pi.neg_apply,intervalIntegral.integral_neg] at hl
  have hh := intervalIntegral.integral_mono_interval hb hbt (le_refl (t : ℝ)) (ae_of_all _ (hK p)) (hi p)
  change Q _ _ _ _ * _ ≤ G p t + _; rw [show Q L b a p * M p = G p b by simp [G]]; linarith! only [hh,hl]

abbrev part (g : AB → Shape) (w : AB → ℝ) (A : Shape) := ∑' p, fiber g w A p
theorem partition (g : AB → Shape) {w : AB → ℝ} (hw : Summable w) :
    HasSum (part g w) (∑' p, w p) := by
  apply (hw.hasSum.tsum_fiberwise g).congr_fun
  intro A; rw [tsum_subtype]; exact tsum_congr fun p => by simp [fiber,Set.indicator]

theorem part_bound (g : AB → Shape) {w u : AB → ℝ} (hu : Summable u)
    (hw : ∀ p, ‖w p‖ ≤ u p) (A : Shape) : ‖part g w A‖ ≤ part g u A := by
  have h : Summable (fiber g u A) :=
    (hu.indicator {p | g p = A}).congr fun p => by simp [fiber,Set.indicator]
  have hi (p) : ‖fiber g w A p‖ ≤ fiber g u A p := by unfold fiber; split; exact hw p; simp
  have hs := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hi h
  exact (norm_tsum_le_tsum_norm hs).trans (hs.tsum_le_tsum hi h)

theorem estimate (D : Data L s a f k) (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (z : ℂ) (p : AB) (A : Shape) (hA : vol A ≤ d p) :
    ‖Q L b a p * T (F L s b f k z) A p.1‖ ≤ Q L b a p * M p * (6 * (1 + ‖z‖)^2) := by
  rw [norm_mul,Real.norm_of_nonneg (show 0 ≤ Q L b a p from ENNReal.toReal_nonneg),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ ENNReal.toReal_nonneg
  let H := F L s b f k z
  let C := 1 + ‖z‖
  have hv : 0 < vol A := lt_of_lt_of_le zero_lt_one (pos A)
  have hp : 0 ≤ vol p.1 := Nat.cast_nonneg _
  have hc : 0 ≤ C := by unfold C; positivity
  have he : ‖(conj (H A) * H p.1).re‖ ≤ vol A * C * (vol p.1 * C) := by
    rw [Real.norm_eq_abs]
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul,RCLike.norm_conj]
    exact mul_le_mul (Fbound D hs hb z _) (Fbound D hs hb z _) (norm_nonneg _) (by positivity)
  refine (norm_sub_le ..).trans ?_
  rw [norm_mul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2),Real.norm_of_nonneg
    (mul_nonneg (div_nonneg hp hv.le) (sq_nonneg _))]
  refine (add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (Fbound D hs hb z A) 2)
      (div_nonneg hp hv.le))).trans ?_
  have hd : vol A ≤ 2 * (vol p.1 * vol p.2) := hA.trans (by
    change vol p.1 + vol p.2 ≤ _; rw [two_mul]
    exact add_le_add (le_mul_of_one_le_right hp (pos _)) (le_mul_of_one_le_left (Nat.cast_nonneg _) (pos _)))
  calc
    _ = vol A * (3 * vol p.1 * C^2) := by dsimp [C]; field_simp; ring
    _ ≤ _ := (mul_le_mul_of_nonneg_right hd (by positivity : 0 ≤ 3 * vol p.1 * C^2)).trans_eq (by unfold M C; ring)

theorem diff_sum {ι : Type*} {g g' : ι → ℝ → ℝ} {u : ι → ℝ} {x l r : ℝ}
    (hx : l ≤ x) (hr : x < r) (hu : Summable u)
    (hd : ∀ i, ∀ y ∈ Icc l r, HasDerivWithinAt (g i) (g' i y) (Ici l) y ∧ ‖g' i y‖ ≤ u i)
    (hg : ∀ y ∈ Icc l r, Summable fun i => g i y) :
    HasDerivWithinAt (fun y => ∑' i, g i y) (∑' i, g' i x) (Ici l) x := by
  have h : ∀ᶠ y in 𝓝[Ici l \ {x}] x, y ∈ Icc l r ∧ y ≠ x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hr)] with y hy hz
    exact ⟨⟨hy.1,le_of_lt hz⟩,hy.2⟩
  rw [hasDerivWithinAt_iff_tendsto_slope]
  refine (tendsto_tsum_of_dominated_convergence (f := fun y i => slope (g i) x y) hu
    (fun i => hasDerivWithinAt_iff_tendsto_slope.mp (hd i x ⟨hx,hr.le⟩).1) ?_).congr' ?_
  · filter_upwards [h] with y hy; intro i
    rw [slope_def_field,norm_div,div_le_iff₀ (norm_sub_pos_iff.mpr hy.2)]
    exact (convex_Icc l r).norm_image_sub_le_of_norm_hasDerivWithin_le
      (fun z hz => (hd i z hz).1.mono Icc_subset_Ici_self) (fun z hz => (hd i z hz).2) ⟨hx,hr.le⟩ hy.1
  filter_upwards [h] with y hy
  simp only [slope_def_field,tsum_div_const,(hg y hy.1).tsum_sub (hg x ⟨hx,hr.le⟩)]

theorem sym (D : Data L s a f k) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {H : Shape → ℂ} (hH : Cov k H) (hi : Summable (inc L b a H)) (ho : Summable (out L b a H))
    (hg : Summable (gain L b a H)) (hl : loss L b a H < ⊤) :
    (∑' p, inc L b a H p) - (∑' p, out L b a H p) =
    (∑' p, gain L b a H p) - (loss L b a H).toReal / 2 := by
  let e := (changeRoot D.ha Prod.snd (fun _ _ => rfl)).trans (Equiv.prodComm Shape Shape)
  let r := (∑' p, inc L b a H p) - (∑' p, out L b a H p)
  have h := hi.hasSum.sub ho.hasSum
  have hh := (h.add (e.hasSum_iff.mpr h)).div_const 2
  have h' := hg.hasSum.sub ((ENNReal.summable_toReal hl.ne).hasSum.div_const 2)
  rw [loss,ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hl.ne)]
  suffices h'' : HasSum (fun p => gain L b a H p - (pair L b a p.1 p.2 *
      ‖H (dst p) - H p.1 - H p.2‖ₑ ^ 2).toReal / 2) ((r+r)/2) by
    exact (show r = (r+r)/2 by ring).trans (h''.unique h')
  apply hh.congr_fun
  intro p
  let y := -(a p.1 + a p.2)
  have he : e p = move p.swap y := rfl
  have eq : Q L b a (e p) = Q L b a p := by
    rw [Qval hb D.ha,Qval hb D.ha,he,Rmove,Rswap D.hL]
    rw [show a (move p.swap y).1 = -a p.1 by change a (shift p.2 y) = _; rw [D.ha _ _]; unfold y; abel]; simp only [neg_eq_zero]
  have hi' : T H (dst (e p)) (e p).1 = T H (dst p) p.2 := by
    rw [he,dst_move,show dst p.swap = dst p from Subtype.ext (Finset.union_comm ..)]; exact Tinvar hH _ _ _
  have ho' : T H (e p).1 (e p).1 = T H p.2 p.2 := Tinvar hH _ _ _
  simp only [Function.comp_apply,inc,out,gain,eq,hi',ho',ENNReal.toReal_mul,
    ENNReal.toReal_pow,← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _)]
  by_cases hd : Disjoint p.1.1 p.2.1
  · have hv : vol (dst p) = vol p.1 + vol p.2 := by simp [vol,Finset.card_union_of_disjoint hd]
    have ht (A : Shape) : T H A A = ‖H A‖^2 := by
      have hn : vol A ≠ 0 := by exact_mod_cast A.2.card_pos.ne'
      simp [T,div_self hn, Complex.sq_norm,Complex.normSq_apply]; ring
    rw [ht,ht]
    have hl' := complete_square (H p.1) (H p.2) (H (dst p))
    rw [mul_add,Complex.add_re] at hl'
    have hn : vol p.1 + vol p.2 ≠ 0 := by linarith [pos p.1,pos p.2]
    rw [show (pair L b a p.1 p.2).toReal = Q L b a p from rfl]
    simp only [T,hv]
    rw [show (conj (H p.1) * H p.2).re = _ from (sub_eq_iff_eq_add.mp hl')]
    field_simp; ring
  have hz : Q L b a p = 0 := by
    rw [Qval hb D.ha]; simp [R,W,Auxiliary93.shapeProb_eq_zero (fun h => hd h.symm)]
  simp [← show Q L b a p = (pair L b a p.1 p.2).toReal from rfl,hz]

abbrev EZ (a : Shape → Site) (L : ℕ) (s : ℝ≥0) (f : Shape → ℂ) (k : freq) (z : ℂ) (x : ℝ) :=
  (energy L x.toNNReal a (F L s x.toNNReal f k z)).toReal

theorem fixedFin (D : Data L s a f k) (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (z : ℂ) : let H := F L s b f k z
    Summable (gain L b a H) ∧ loss L b a H < ⊤ ∧ energy L b a H < ⊤ := by
  apply finite_terms D.hL hb a (ENNReal.ofReal_ne_top (r := 1 + ‖z‖))
  intro A; simpa only [ENNReal.ofReal_mul (show 0 ≤ vol A from Nat.cast_nonneg _),ofReal_norm,vol,ENNReal.ofReal_natCast] using ENNReal.ofReal_le_ofReal (Fbound D hs hb z A)

theorem fixed (hmom : MomentControl L) (D : Data L s a f k) (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (z : ℂ) : let H := F L s b f k z
    HasDerivWithinAt (EZ a L s f k z) ((∑' p, gain L b a H p) -
      (loss L b a H).toReal / 2) (Ici (s : ℝ)) b := by
  intro H
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hbt' := ENNReal.coe_lt_coe.mp hbt
  obtain ⟨u,hu,hu'⟩ := envelope hmom D (hs.trans hbt'.le) ht
  let U := fun p => u p * (6 * (1 + ‖z‖)^2)
  have hU : Summable U := hu.mul_right _
  let I := rep a ∘ dst
  let g (A : Shape) (x : ℝ) := part I (inc L x.toNNReal a (F L s x.toNNReal f k z)) A -
    part Prod.fst (out L x.toNNReal a (F L s x.toNNReal f k z)) A
  have hle (x : ℝ≥0) (hx : s ≤ x) (hx' : x ≤ t) (p : AB) :
      ‖inc L x a (F L s x f k z) p‖ ≤ U p ∧ ‖out L x a (F L s x f k z) p‖ ≤ U p := by
    have h (A : Shape) (hA : vol A ≤ d p) := (estimate D hx ((ENNReal.coe_le_coe.mpr hx').trans_lt ht) z p A hA).trans
      (mul_le_mul_of_nonneg_right (hu' p x hx hx') (by positivity))
    exact ⟨h _ (by unfold vol dst join d; dsimp; exact_mod_cast Finset.card_union_le p.1.1 p.2.1),
      h _ (le_add_of_nonneg_right (Nat.cast_nonneg _))⟩
  have hi : Summable (inc L b a H) := .of_norm_bounded hU (fun p => (hle b hs hbt'.le p).1)
  have ho : Summable (out L b a H) := .of_norm_bounded hU (fun p => (hle b hs hbt'.le p).2)
  obtain ⟨hg,hl,_⟩ := fixedFin D hs hb z
  rw [← sym D hb (FCov D b z) hi ho hg hl]
  have he : EZ a L s f k z = fun x => ∑' A, eTerm a L s f k z A x := by
    funext x
    rw [EZ,energy,ENNReal.tsum_toReal_eq (fun A => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.pow_ne_top eNorm_ne_top))]
    simp only [eTerm,ENNReal.toReal_mul,ENNReal.toReal_pow,← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _)]
  rw [he,← (partition I hi).tsum_eq,← (partition Prod.fst ho).tsum_eq,←
    (partition I hi).summable.tsum_sub (partition Prod.fst ho).summable]
  have hx (x : ℝ) (h : x ∈ Icc (s : ℝ) t) : s ≤ x.toNNReal ∧ x.toNNReal ≤ t ∧
      (x.toNNReal : ℝ≥0∞) < criticalIntensity L := by
    have h₁ : x.toNNReal ≤ t := by simpa using Real.toNNReal_le_toNNReal h.2
    exact ⟨by simpa using Real.toNNReal_le_toNNReal h.1,h₁,(ENNReal.coe_le_coe.mpr h₁).trans_lt ht⟩
  have h := diff_sum (g' := g) (g := eTerm a L s f k z) (show (s : ℝ) ≤ b from hs) (show (b : ℝ) < t from hbt')
    ((partition I hU).summable.add (partition Prod.fst hU).summable)
  simp only [g,Real.toNNReal_coe] at h
  apply h
  · intro A x h'
    obtain ⟨h₁,h₂,h₃⟩ := hx x h'
    have hd := reindex D h₁ h₃ z A (.of_norm_bounded hU fun p => (hle _ h₁ h₂ p).2)
    rw [Real.coe_toNNReal _ (s.coe_nonneg.trans h'.1)] at hd
    exact ⟨hd,(norm_sub_le ..).trans (add_le_add (part_bound I hU (fun p => (hle _ h₁ h₂ p).1) A)
      (part_bound Prod.fst hU (fun p => (hle _ h₁ h₂ p).2) A))⟩
  intro x h'
  have hfin := (fixedFin D (hx x h').1 (hx x h').2.2 z).2.2
  simpa only [energy,ENNReal.toReal_mul,ENNReal.toReal_pow,← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _)]
    using ENNReal.summable_toReal hfin.ne

abbrev pr (L : ℕ) (s b : ℝ≥0) (f : Shape → ℂ) (k : freq) :=
  clusterInner L b (fourierMark k) (lift (back L s b f)) / (phi L b k : ℂ)

theorem phiPos (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : freq) : 0 < phi L b k :=
  let h := phi_bounds_of_inputs (fun _ _ h => fourier_mark_norm h) hL hb k
  h.2.2.1.trans_le h.2.2.2

theorem quad (D : Data L s a f k) (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : ℂ) :
    EZ a L s f k z b = EZ a L s f k 0 b + chiReal L b * phi L b k *
      (‖z‖^2 - 2 * (conj z * pr L s b f k).re) := by
  let w := weight L b a
  let y := back L s b f
  let B := clusterInner L b (fourierMark k) (lift y)
  have hw (A) : 0 ≤ w A := ENNReal.toReal_nonneg
  have bound {g : Shape → ℂ} (hg : ∀ A, ‖g A‖ ≤ 1) : Auxiliary77.sqIntegrable w g :=
    Summable.of_nonneg_of_le (fun A => mul_nonneg (hw A) (sq_nonneg _)) (fun A =>
      mul_le_of_le_one_right (hw A) (pow_le_one₀ (norm_nonneg _) (hg A))) (Auxiliary77.weight_hasSum hb a).summable
  have hy : Auxiliary77.sqIntegrable w y := bound (bounded_back D.hf (D.av s b hs hb))
  have hx : Auxiliary77.sqIntegrable w (X k) := bound fun A => Auxiliary265.norm_fourierMark_le k _
  have hly (A : Shape) : lift y A.1 = y A := by simp [lift,finLift_coe,A.2]
  have hpair : Auxiliary77.pairing w (X k) y = B := by
    have h := Auxiliary120.anchored_pairing hb a k (fourierMark k) (lift y) (Auxiliary77.mark_translate k)
      (by simp only [hly]; exact cov_back D.cov L s b) hx (by simp only [hly]; exact hy)
    simp only [hly] at h; exact h
  have hx' : HasSum (fun A => w A * ‖X k A‖^2) (phi L b k) := by
    have h : Auxiliary77.pairing w (X k) (X k) = (phi L b k : ℂ) :=
      (Auxiliary120.anchored_pairing hb a k _ _ (Auxiliary77.mark_translate k) (Auxiliary77.mark_translate k) hx hx).trans
      (Auxiliary265.inner_fourierMark_self hb k)
    rw [Auxiliary77.pairing_self,Complex.ofReal_inj] at h; exact h ▸ hx.hasSum
  have hsum : HasSum (fun A => (w A : ℂ) * conj (X k A) * y A) B := hpair ▸ (Auxiliary77.pair_abs hw hx hy).hasSum
  have hc : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  have ee (v : ℂ) : EZ a L s f k v b = chiReal L b * ∑' A, w A * ‖y A - v * X k A‖ ^ 2 := by
    have hfin := (fixedFin D hs hb v).2.2
    rw [EZ,Real.toNNReal_coe,energy,ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top hfin.ne),← tsum_mul_left]
    apply tsum_congr; intro A
    rw [show mass L b a A * ‖F L s b f k v A‖ₑ ^ 2 = _ from
      Auxiliary120.energy_factor _ _ (hw A) hc.le _ A.2.card_pos.ne' (y A - v * X k A)]
    simp only [ENNReal.toReal_mul,ENNReal.toReal_ofReal hc.le,ENNReal.toReal_ofReal (hw A),ENNReal.toReal_pow,
      ← ofReal_norm,ENNReal.toReal_ofReal (norm_nonneg _)]
  have add := hy.hasSum.add ((hx'.mul_right (‖z‖^2)).sub ((Complex.reCLM.hasSum
    (hsum.mul_left (conj z))).mul_left 2))
  have he : (∑' A, w A * ‖y A - z * X k A‖^2) =
      (∑' A, w A * ‖y A‖^2) + (phi L b k * ‖z‖^2 - 2 * (conj z * B).re) := by
    apply HasSum.tsum_eq; apply add.congr_fun; intro A
    simp [Complex.sq_norm,Complex.normSq_apply]; ring
  have hφ := phiPos D.hL hb k
  have hB : B = (phi L b k : ℂ) * pr L s b f k := (mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hφ.ne')).symm
  rw [ee,ee,he,hB,mul_left_comm (conj z) (phi L b k : ℂ)]
  simp; ring

theorem envelope_rule {S : Set ℝ} {x : ℝ} {E : ℂ → ℝ → ℝ} {r : ℝ → ℂ} {c : ℝ → ℝ} {dE : ℂ → ℝ}
    (hx : x ∈ S) (hd : ∀ z, HasDerivWithinAt (E z) (dE z) S x)
    (he : ∀ᶠ y in 𝓝[S] x, 0 < c y ∧ ∀ z, E z y = E 0 y + c y * (‖z‖^2 - 2 * (conj z * r y).re)) :
    HasDerivWithinAt (fun y => E (r y) y) (dE (r x)) S x := by
  have hc : DifferentiableWithinAt ℝ c S x := by
    have eq : ∀ᶠ y in 𝓝[S] x, c y = (E 1 y + E (-1) y) / 2 - E 0 y := by
      filter_upwards [he] with y h; rw [h.2 1,h.2 (-1)]; simp; ring
    exact (((((hd 1).add (hd (-1))).div_const 2).sub (hd 0)).differentiableWithinAt).congr_of_eventuallyEq
      eq (eq.self_of_nhdsWithin hx)
  have h (z : ℂ) : DifferentiableWithinAt ℝ (fun y => (E (-z) y - E z y) / (4 * c y)) S x :=
    ((hd (-z)).sub (hd z)).differentiableWithinAt.div (hc.const_mul _) (by
      have := (he.self_of_nhdsWithin hx).1; positivity)
  have hr : DifferentiableWithinAt ℝ r S x := by
    have eq : ∀ᶠ y in 𝓝[S] x, r y = ↑((E (-1) y - E 1 y) / (4 * c y)) +
        ↑((E (-Complex.I) y - E Complex.I y) / (4 * c y)) * Complex.I := by
      filter_upwards [he] with y hy
      rw [hy.2 1,hy.2 (-1),hy.2 Complex.I,hy.2 (-Complex.I)]
      have := hy.1
      apply Complex.ext <;> simp only [Complex.add_re,Complex.add_im,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im] <;> simp <;> field_simp <;> ring
    exact ((h 1).hasDerivWithinAt.ofReal_comp.add
      ((h Complex.I).hasDerivWithinAt.ofReal_comp.mul_const Complex.I)).differentiableWithinAt.congr_of_eventuallyEq
        eq (eq.self_of_nhdsWithin hx)
  have eq : ∀ᶠ y in 𝓝[S] x, E (r y) y = E (r x) y - c y * ‖r y - r x‖ ^ 2 := by
    filter_upwards [he] with y hy
    rw [hy.2 (r y),hy.2 (r x)]; simp [Complex.sq_norm,Complex.normSq_apply]; ring
  have hh := (hd (r x)).sub (hc.hasDerivWithinAt.mul (hr.hasDerivWithinAt.sub_const (r x)).norm_sq)
  apply (hh.congr_of_eventuallyEq eq (eq.self_of_nhdsWithin hx)).congr_deriv; simp

theorem mark_eq (L : ℕ) (s b : ℝ≥0) (k : freq) (p : Bool) (f : Shape → ℂ) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    mark L b k p (back L s b f) = F L s b f k (if p then pr L s b f k else 0) := by
  funext A
  simp only [mark,F,size,lift,finLift_coe,A.2,dite_true]
  cases p
  · simp
  simp only [ite_true,markProjection,Auxiliary265.normalizedMark_eq,Auxiliary265.inner_const_mul_left,Complex.conj_ofReal]
  rw [mul_mul_mul_comm,← sq,← Complex.ofReal_pow, inv_pow,Real.sq_sqrt (Auxiliary265.nsq_fourierMark hb k).2]
  simp only [pr, X,lift,Complex.ofReal_inv,div_eq_inv_mul,mul_assoc]

theorem dissipate (hmom : MomentControl L) (D : Data L s a f k) (hs : s ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L) (p : Bool) :
    let H u := mark L u k p (back L s u f)
    HasDerivWithinAt (fun x : ℝ => (energy L x.toNNReal a (H x.toNNReal)).toReal)
      ((∑' q, gain L b a (H b) q) - (loss L b a (H b)).toReal / 2) (Ici (s : ℝ)) b := by
  intro H
  let r (x : ℝ) := if p then pr L s x.toNNReal f k else 0
  have h : ∀ᶠ x : ℝ in 𝓝[Ici (s : ℝ)] b, s ≤ x.toNNReal ∧ (x.toNNReal : ℝ≥0∞) < criticalIntensity L := by
    have ht : ∀ᶠ x : ℝ in 𝓝 (b : ℝ), (x.toNNReal : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.continuous_coe.comp continuous_real_toNNReal).continuousAt.eventually (gt_mem_nhds (by simpa using hb))
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds ht] with x hx hx'
    exact ⟨by simpa using Real.toNNReal_le_toNNReal (show (s : ℝ) ≤ x from hx),hx'⟩
  have hv : H b = F L s b f k (r b) := by simpa only [r,Real.toNNReal_coe] using mark_eq L s b k p f hb
  rw [hv]
  suffices h' : HasDerivWithinAt (fun x => EZ a L s f k (r x) x)
      ((∑' q, gain L b a (F L s b f k (r b)) q) -
        (loss L b a (F L s b f k (r b))).toReal / 2) (Ici (s : ℝ)) b by
    apply h'.congr_of_eventuallyEq
    · filter_upwards [h] with x hx; simp only [H,mark_eq L s _ k p f hx.2]; rfl
    · simp only [EZ,Real.toNNReal_coe,hv]
  cases p
  · exact fixed hmom D hs hb 0
  apply envelope_rule (c := fun x => chiReal L x.toNNReal * phi L x.toNNReal k)
    (show (b : ℝ) ∈ Ici (s : ℝ) from hs) (fixed hmom D hs hb)
  filter_upwards [h,self_mem_nhdsWithin] with x hx hx₀
  have hx' : (x.toNNReal : ℝ) = x := Real.coe_toNNReal _ (s.coe_nonneg.trans hx₀)
  have hχ : 0 < chiReal L (x.toNNReal : ℝ) := chiReal_pos (by rw [ENNReal.ofReal_coe_nnreal]; exact hx.2)
  refine ⟨mul_pos hχ (phiPos D.hL hx.2 k),fun z => ?_⟩
  simpa only [hx',r,ite_true] using quad D hx.1 hx.2 z

theorem start_positive {δ M c₀ : ℝ} {K K' : ℕ → ℝ} (hc : 0 < c₀) (hc' : c₀ ≤ 1) :
    ∃ N : ℕ, ∀ L ≥ N, 1 ≤ L ∧ ∀ T, EntryHistory L δ M c₀ K K' T →
    ∀ s t : ℝ≥0, (t : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L t → flowTime L t ≤ T →
    flowTime L t - flowTime L s ≤ Real.log (1 / flowLambda L t) / 2 → 0 < s := by
  obtain ⟨N,hN⟩ := history_entry_threshold (c := 1) (by norm_num : (0:ℝ) ≤ 1/2) hc hc'
  refine ⟨max 1 N,fun L h => ⟨(le_max_left ..).trans h,?_⟩⟩
  intro T H s t ht he hT hlook
  have hL := (le_max_left 1 N).trans h
  obtain ⟨_,hB,hlog,_⟩ := hN L ((le_max_right ..).trans h) hL
  have hentry : 1 ≤ entryS0 L := one_le_pow₀ (one_le_entryR hL)
  obtain ⟨b,hb,hbt,h₀⟩ := Auxiliary269.exists_entry_time hL ht he
  have ht' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have hb' := (ENNReal.ofReal_le_ofReal hbt).trans_lt ht'
  have hbe : entryS0 L / 2 ≤ flowTime L b := by linarith only [h₀,hentry]
  have hcoe : (b.toNNReal : ℝ) = b := Real.coe_toNNReal _ (by linarith only [hb])
  have hl := (H.2 b.toNNReal hb' (by rwa [hcoe]) (by rw [hcoe,h₀])).2.1
  rw [hcoe] at hl
  have hinv : (flowLambda L b)⁻¹ ≤ (rangeCount L : ℝ) / c₀ := by
    have hi := (inv_le_inv₀ (flowLambda_pos hL (by linarith only [hb]) hb') (mul_pos hc (entryJ_pos hL))).mpr hl
    simpa only [entryJ,mul_inv,inv_inv,div_eq_mul_inv,mul_comm] using hi
  have hr := Auxiliary244.reciprocal_step hL H (by linarith only [hb]) hbt ht' hbe hT
  rw [h₀] at hr
  have hp := flowLambda_pos hL (by linarith only [hb,hbt]) ht'
  have hlog' := history_log_lookback (by norm_num : (0 : ℝ) ≤ 1/2) (by linarith only [hB] :
    0 < (rangeCount L : ℝ) / c₀) hB hlog he (inv_pos.mpr hp) (by linarith only [hr,hinv])
  rw [one_div] at hlook
  by_contra! hn
  rw [show s = 0 from le_bot_iff.mp hn,NNReal.coe_zero,Auxiliary745.flowTime_zero] at hlook
  linarith only [hlook,hlog',hentry]

end
end Auxiliary831
open Auxiliary831

set_option linter.unusedVariables false in
/-- The derivative at the start of backward transport is the right intensity derivative. The per-site
pair sum uses the hatted shape weight times χ divided by squared volume, then conditions the other
cluster on the first. -/
theorem backward_additive_mark_dissipation_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type*) (instFintype : Fintype Λ) (instDecidableEq : DecidableEq Λ) (J : Sym2 Λ → ℝ)
    (hJ : ∀ e, 0 ≤ J e) (f : Finset (Finset Λ) → ℝ) (β : ℝ) (hβ : 0 ≤ β),
    let weight : ℝ → ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → ℝ := fun b ω =>
      ∏ e, if ω e = true then 1 - Real.exp (-(b * J e.1)) else Real.exp (-(b * J e.1))
    let part : ({e : Sym2 Λ // ¬ e.IsDiag} → Bool) → Finset (Finset Λ) := fun ω =>
      open Classical in
      Finset.univ.image fun x => Finset.univ.filter fun y =>
        Relation.ReflTransGen (fun a c => ∃ h : ¬ (s(a, c)).IsDiag, ω ⟨s(a, c), h⟩ = true) x y
    let W : Finset Λ → Finset Λ → ℝ := fun A B => ∑ a ∈ A, ∑ b ∈ B, J s(a, b)
    let gen : Finset (Finset Λ) → ℝ := fun π =>
      (1 / 2) * ∑ p ∈ π.offDiag,
        W p.1 p.2 * (f (insert (p.1 ∪ p.2) ((π.erase p.1).erase p.2)) - f π)
    HasDerivAt (fun b => ∑ ω, weight b ω * f (part ω)) (∑ ω, weight β ω * gen (part ω)) β)
    (h_backward_averaging_fourier_adjoint : ∀ (L : ℕ) (hL : 1 ≤ L) (βs β : ℝ≥0)
    (hst : βs ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let law (s t : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (t - s))
    let present (q : (Bond → Bool) × (Bond → Bool)) (e : Bond) := q.1 e || q.2 e
    let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
    let coeff (s t : ℝ≥0) (A D : Shape) :=
      D.1.card / (A.1.card : ℝ) *
      ((law s t) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
      ((percolationMeasure L t) {ω | occurs A ω}).toReal
    let back (s t : ℝ≥0) (f : Shape → ℂ) (A : Shape) := ∑' D, (coeff s t A D : ℂ) * f D
    let seedLaw := (percolationMeasure L β).prod (percolationMeasure L (β - βs))
    let later (A : Shape) (q : (Bond → Bool) × (Bond → Bool)) :=
      ⋃ a ∈ A.1, cluster (seedConfig A.1 q.1 q.2) a
    let Pc (f : Set Site → ℂ) (A : Shape) :=
      (chiReal L βs / (chiReal L β * A.1.card)) •
        ∫ q, ((later A q).encard : ℝ≥0∞).toReal • f (later A q) ∂seedLaw
    (∀ A, 0 < ((percolationMeasure L β) {ω | occurs A ω}) →
      Summable (coeff βs β A) ∧ (∑' D, coeff βs β A D) = 1 ∧
      (∀ D, 0 ≤ coeff βs β A D) ∧ ∀ k : UnitAddTorus (Fin 6),
        back βs β (fun D => fourierMark k (D.1 : Set Site)) A = fourierMark k (A.1 : Set Site)) ∧
    ∀ (k : UnitAddTorus (Fin 6)) (f g : Set Site → ℂ), f ∈ clusterHilbert L βs k → g ∈ clusterHilbert L β k →
      let lhs A := (w β A : ℂ) * conj (back βs β (fun D => f (D.1 : Set Site)) A) * g (A.1 : Set Site)
      let rhs A := (w βs A : ℂ) * conj (f (A.1 : Set Site)) * Pc g A
      (∀ A, 0 < w βs A → Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal • g (later A q)) seedLaw) ∧
      Summable lhs ∧ Summable rhs ∧ (∑' A, lhs A) = ∑' A, rhs A)
    (h_box_truncation : ∀ (L : ℕ),
    let cfg : ℕ → (Bond → Bool) → Bond → Bool := fun n ω e =>
      open Classical in if ∀ a ∈ (e : Bond).1, ∀ i, |a i| ≤ (n : ℤ) then ω e else false
    (∀ (n R : ℕ) (x : Fin 6 → ℤ) (ω : Bond → Bool), (∀ i, |x i| + R + L ≤ (n : ℤ)) →
      ((∀ e : Bond, ω e = true → ∀ a ∈ e.1, ∀ b ∈ e.1, ∀ i, |a i - b i| ≤ (L : ℤ)) →
        ((∃ y ∈ cluster (cfg n ω) x, ∃ i, (R : ℤ) < |y i - x i|) ↔
          (∃ y ∈ cluster ω x, ∃ i, (R : ℤ) < |y i - x i|))) ∧
      ((∀ y ∈ cluster ω x, ∀ i, |y i - x i| ≤ (R : ℤ)) → cluster (cfg n ω) x = cluster ω x)) ∧
    (∀ R : ℕ, Tendsto (fun n : ℕ =>
        (((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).filter
            fun x => ¬ ∀ i, |x i| + R + L ≤ (n : ℤ)).card : ℝ) /
          ((Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) fun _ => (n : ℤ)).card : ℝ))
        atTop (𝓝 0)) ∧
    (∀ β₂ : ℝ≥0, (β₂ : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ,
      Tendsto (fun R : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
          ∫⁻ ω in {ω | ∃ y ∈ cluster ω 0, ∃ i, (R : ℤ) < |y i|},
            ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β)
        atTop (𝓝 0)))
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0)
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
      susceptibility L β ≤ ENNReal.ofReal C ∧
      (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
      (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
          ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
          ∂percolationMeasure L β) atTop (𝓝 0)))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let law (s t : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (t - s))
    let present (q : (Bond → Bool) × (Bond → Bool)) (e : Bond) := q.1 e || q.2 e
    let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
    let coeff (s t : ℝ≥0) (A D : Shape) :=
      D.1.card / (A.1.card : ℝ) *
      ((law s t) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
      ((percolationMeasure L t) {ω | occurs A ω}).toReal
    let back (s t : ℝ≥0) (f : Shape → ℂ) (A : Shape) := ∑' D, (coeff s t A D : ℂ) * f D
    let ϑ := Real.exp (-h)
    let D (A : Shape) := attachRate L βs 1 A.1
    let U (A : Shape) := ((seedSpatialMoment L βs β 0 A.1).toReal - ϑ) / (1 - ϑ)
    let q := 1 + ϑ / 4
    let law := (percolationMeasure L βs).prod (percolationMeasure L (β - βs))
    let good (A C : Shape) (u v : Site) (p : (Bond → Bool) × (Bond → Bool)) : Prop :=
      let live (B : Shape) := (B.1 : Set Site) ∈ clustersOff (A.1 ∪ C.1) p.1 ∧ D B ≤ q
      let edge (B E : Shape) := live B ∧ live E ∧ ∃ x ∈ B.1, ∃ y ∈ E.1, ∃ hxy : x ≠ y,
        p.2 ⟨s(x,y), Sym2.mk_isDiag_iff.not.mpr hxy⟩ = true
      ∃ B E : Shape, u ∈ B.1 ∧ v ∈ E.1 ∧ live B ∧ live E ∧ U E ≤ 2 ∧ Relation.ReflTransGen edge B E
    let plusContact (A C : Shape) :=
      if D A ≤ 2 ∧ D C ≤ 2 ∧ attachRate L β 1 C.1 ≤ 2 then
        ∑' u : Site, ∑' v : Site, attachWeight L A.1 u * (law {p | good A C u v p}).toReal * attachWeight L C.1 v
      else 0
    let plus (k : UnitAddTorus (Fin 6)) (A C : Shape) :=
      (∑' z : Site, mFourier z k * (plusContact A (shift C z) : ℂ)) /
        ((chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)
    ∀ (k : UnitAddTorus (Fin 6)) (v : Shape → ℂ), (∑' A, ENNReal.ofReal (w β A) * ‖v A‖ₑ ^ 2) = 1 →
    let Kv A := ∑' C, (w β C : ℂ) * plus k A C * v C
    let transported (b : ℝ≥0) := finLift fun A => if hA : A.Nonempty then back βs b Kv ⟨A,hA⟩ else 0
    let H (projected : Bool) (b : ℝ≥0) (A : Shape) := (A.1.card : ℂ) *
      (transported b A.1 - (if projected then markProjection L b k (transported b) A.1 else 0))
    let energy (p : Bool) (b : ℝ≥0) := ∑' A, ENNReal.ofReal (w b A * chiReal L b / (A.1.card : ℝ) ^ 2) *
      ‖H p b A‖ₑ ^ 2
    ∀ (p : Bool) (b : ℝ≥0), b ∈ Set.Icc βs β →
    let pair (A B : Shape) := if A = B then 0 else
      ENNReal.ofReal (w b A * chiReal L b / (A.1.card : ℝ) ^ 2) * mergeRate L A.1 B.1 *
        percolationMeasure L b {ω | occurs A ω ∧ occurs B ω} /
        percolationMeasure L b {ω | occurs A ω}
    let union (A B : Shape) : Shape := ⟨A.1 ∪ B.1, A.2.mono Finset.subset_union_left⟩
    let gain (ab : Shape × Shape) := (pair ab.1 ab.2).toReal * (conj (H p b ab.1) * H p b ab.2).re
    let loss := ∑' ab : Shape × Shape, pair ab.1 ab.2 *
      ‖H p b (union ab.1 ab.2) - H p b ab.1 - H p b ab.2‖ₑ ^ 2
    (∀ A, 0 < w b A → Summable (fun C => (w β C : ℂ) * plus k A C * v C)) ∧
    Summable gain ∧ loss < ⊤ ∧ energy p b < ⊤ ∧
    HasDerivWithinAt (fun x : ℝ => (energy p x.toNNReal).toReal)
      ((∑' ab, gain ab) - loss.toReal / 2) (Set.Ici (βs : ℝ)) (b : ℝ) := by
  
  -- This avoids needing a partition observable for the earlier configuration.
  obtain ⟨N,hN⟩ := start_positive (δ := δ) (M := M) (K := K) (K' := K') hc₀ hc₀₁
  refine ⟨N, ?_⟩
  intro L hn
  obtain ⟨hL,hpos⟩ := hN L hn
  intro T hT s t hst ht he htT h d hh Site Shape shift a ha w law present occurs coeff back θ D U q law' good plusContact plus k v hv Kv transported H E p b hb pair join gain loss
  have hb' := (ENNReal.coe_le_coe.mpr hb.2).trans_lt ht
  obtain ⟨hr,hK⟩ := rows hL hst.le ht D q (fun A => U A ≤ 2) a k v hv
  have hc := (h_backward_averaging_fourier_adjoint L hL s b hb.1 hb' a ha).1
  have hf : ∀ A, ‖back s b Kv A‖ ≤ 1 :=
    bounded_back (L := L) (s := s) (b := b) (f := Kv) hK fun A hA =>
      ⟨(hc A hA).1, (hc A hA).2.1, (hc A hA).2.2.1⟩
  obtain ⟨C,hC,hH⟩ := bounded_mark L b k p hf
  have hp : pair = Auxiliary831.pair L b a := by
    funext A B
    have ho (A : Shape) : {ω | occurs A ω} = Auxiliary150.atom ∅ A :=
      Set.ext fun _ => Auxiliary150.atom_empty_iff.symm
    have hj : {ω | occurs A ω ∧ occurs B ω} = Auxiliary150.atom ∅ A ∩ Auxiliary150.atom ∅ B :=
      congrArg₂ (· ∩ ·) (ho A) (ho B)
    dsimp only [pair]
    rw [ho, hj]
    rfl
  have hfin : Summable gain ∧ loss < ⊤ ∧ E p b < ⊤ := by
    dsimp only [gain, loss]
    rw [hp]
    exact finite_terms hL hb' a (H := H p b) hC hH
  refine ⟨fun A _ => hr A, hfin.1, hfin.2.1, hfin.2.2, ?_⟩
  have hdata : Data L s a Kv k := by
    refine ⟨hL,hpos T hT s t ht he htT hh,ha,hK,?_,?_,?_⟩
    · apply cov_op L s t q (fun A => U A ≤ 2) _ a k v
      intro A z
      dsimp only [U]
      rw [Auxiliary153.shift_image,Auxiliary149.seed_zero_shift]
    · intro u y huy hy A hA
      have h' := (h_backward_averaging_fourier_adjoint L hL u y huy hy a ha).1 A hA
      exact ⟨h'.1,h'.2.1,h'.2.2.1⟩
    · intro y hy hy' A hA
      have h₁ : 0 < percolationMeasure L y {ω | occurs A ω} := by
        rw [show {ω | occurs A ω} = Auxiliary150.atom ∅ A from Set.ext fun _ => Auxiliary150.atom_empty_iff.symm]
        exact hA
      exact ((h_backward_averaging_fourier_adjoint L hL s y hy hy' a ha).1 A h₁).2.2.2 k
  dsimp only [gain,loss]
  rw [hp]
  have hmom : MomentControl L := by
    classical
    intro u hu j
    let cfg (n : ℕ) (ω : Bond → Bool) (e : Bond) :=
      if ∀ x ∈ e.1, ∀ i, |x i| ≤ (n : ℤ) then ω e else false
    refine box_moment_transfer L u j cfg ?_ ?_ ((h_box_truncation L).2.2 u hu j)
      ((h_subcritical_uniform_integrability L hL u hu).2.1 j)
    · intro n; apply measurable_pi_iff.mpr; intro e
      by_cases h : ∀ x ∈ e.1, ∀ i, |x i| ≤ (n : ℤ) <;> simp only [cfg,h,ite_false] <;> fun_prop
    · intro R ω hr'
      exact ((h_box_truncation L).1 (R+L) R 0 ω (by simp)).2 (by simpa using hr')
  exact dissipate hmom hdata hb.1 hb' p

end Z6
