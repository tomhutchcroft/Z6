module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import all Z6.Proofs.LabelledRhsContinuityAux
import all Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux
import all Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import Z6.Proofs.ClockHMassDominatesPairBridgeClosure
import Z6.Proofs.ClockHMassDominatesPairBridgeClosureAux
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Proofs.ExteriorDeficitByRootExposureAux
import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.FlowVariables

/-!
# Continuity of the labelled generator

Conditioning on finite exterior clusters reduces the attachment, domain and source terms to
absolutely convergent sums of attachment kernels. The two logarithmic derivatives cancel before
taking limits.
-/

public section
open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology RealInnerProductSpace
open Z6.TreeWitnesses (Site)

namespace Z6
namespace Auxiliary884
open Classical Set Auxiliary545 Auxiliary671
noncomputable section
variable {L : ℕ} {b t : ℝ≥0}

private theorem shapeIntegral (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U A : Block) (μ : Measure Ω) [IsFiniteMeasure μ] {r : ℝ} (hr : 0 ≤ r)
    (hμ : ∀ B : Block, μ.real {ω | (B : Set Site) ∈ clustersOff U ω} = r * p L b U B)
    {f : Block → ℂ} {C : ℝ} {k : ℕ} (hC : 0 ≤ C) (hf : ∀ B, ‖f B‖ ≤ C * sz B ^ k) :
    let g := fun ω => ∑' B : clustersOff U ω, ((mergeRate L A B).toReal : ℂ) * finLift f B
    Integrable g μ ∧ (∫ ω, g ω ∂μ) = (r : ℂ) * T L b U A f ∧
      (∫ ω, ‖g ω‖ ∂μ) ≤ r * C * (sz A * M L b k) := by
  intro g
  let S := fun B : Block => {ω | (B : Set Site) ∈ clustersOff U ω}
  let G := fun B : Block => (S B).indicator (fun _ => (w L A B : ℂ) * f B)
  have hm B : MeasurableSet (S B) := Auxiliary45.measurableSet_mem_clustersOff U _
  have hG B : Measurable (G B) := measurable_const.indicator (hm B)
  have he : g = fun ω => ∑' B, G B ω := funext fun ω => shape_sum L U A ω f
  have hs := qm hL hb le_rfl U A k
  let d := fun B => r * C * (q L b U A B * sz B ^ k)
  have hd B : 0 ≤ d B := mul_nonneg (mul_nonneg hr hC) (mul_nonneg (qp ..) (by unfold sz; positivity))
  have hn B : (∫⁻ ω, ‖G B ω‖ₑ ∂μ) ≤ ENNReal.ofReal (d B) := by
    have hh : (fun ω => ‖G B ω‖ₑ) = (S B).indicator (fun _ => ‖(w L A B : ℂ) * f B‖ₑ) := by
      ext ω
      by_cases h : ω ∈ S B <;> simp [G,h]
    rw [hh, lintegral_indicator_const (hm B), ← ofReal_norm, ←
      (show ENNReal.ofReal (μ.real (S B)) = μ (S B) from ENNReal.ofReal_toReal (measure_ne_top _ _))]
    rw [← ENNReal.ofReal_mul (norm_nonneg _),hμ B,norm_mul,Complex.norm_real,
      Real.norm_of_nonneg (show 0 ≤ w L A B from ENNReal.toReal_nonneg)]
    apply ENNReal.ofReal_le_ofReal
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hf B)
      (show 0 ≤ w L A B from ENNReal.toReal_nonneg)) (mul_nonneg hr ENNReal.toReal_nonneg)).trans_eq
        (by unfold d q p; ring)
  have hsum : (∑' B, ∫⁻ ω, ‖G B ω‖ₑ ∂μ) ≤ ENNReal.ofReal (r * C * (sz A * M L b k)) := by
    refine (tsum_le_tsum hn).trans ?_
    rw [← ENNReal.ofReal_tsum_of_nonneg hd (hs.1.mul_left (r*C))]
    apply ENNReal.ofReal_le_ofReal
    unfold d
    rw [tsum_mul_left]
    exact mul_le_mul_of_nonneg_left hs.2 (mul_nonneg hr hC)
  have hbound : (∫⁻ ω, ‖g ω‖ₑ ∂μ) ≤ ENNReal.ofReal (r * C * (sz A * M L b k)) := by
    rw [he]
    refine (lintegral_mono (fun ω => eNorm_tsum_le_tsum_eNorm (f := fun B => G B ω))).trans ?_
    rw [lintegral_tsum (fun B => (hG B).eNorm.aemeasurable)]
    exact hsum
  have hi : Integrable g μ := ⟨he.symm ▸ (Measurable.tsum hG).aestronglyMeasurable,
    hbound.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hi,?_,?_⟩
  · rw [he,integral_tsum (fun B => (hG B).aestronglyMeasurable)
      (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hsum),T,← tsum_mul_left]
    refine tsum_congr fun B => ?_
    unfold G
    rw [integral_indicator_const _ (hm B),hμ B,Complex.real_smul,q]
    push_cast
    ring
  · rw [← ofReal_integral_norm_eq_lintegral_eNorm hi] at hbound
    exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg (mul_nonneg hr hC)
      (mul_nonneg (Nat.cast_nonneg _) (mp ..)))).mp hbound

private theorem domainCont (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {f : Site → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {φ : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hφ : ∀ n, ‖φ n‖ ≤ D) :
    ContinuousOn (fun b => labelledDomainLoss L b f φ) (Iic t) := by
  let H (b : ℝ≥0) (F : Block) (a c : Site) (A : Block) :=
    contraction L f b F a c - contraction L f b (F ∪ A) a c
  let C := M L t 1 * M L t 1 + M L t 1 * M L t 1
  have hC : 0 ≤ C := add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)
  have hH (F a c A) : Reg t (C * sz A ^ 0) (fun b => H b F a c A) := by
    rw [pow_zero,mul_one]
    exact (contractionReg hL ht hf F a c).sub (contractionReg hL ht hf (F ∪ A) a c)
  let W := fun b F a c => ∫ ω, ∑' A : clustersOff F ω, ((mergeRate L F A).toReal : ℂ) *
    finLift (H b F a c) A ∂percolationMeasure L b
  apply seedTest ht W φ (j := 1) (k := 0) (mul_nonneg hC (mp L t 0)) hD _ (by simpa using hφ)
  intro F a c
  have hr := regT hL ht F F hC (hH F a c)
  have he (b : ℝ≥0) (hb : b ≤ t) : W b F a c = T L b F F (H b F a c) := by
    have hi := shapeIntegral hL (subcrit hb ht) F F (percolationMeasure L b) zero_le_one
      (by intro B; rw [one_mul]; rfl) hC (fun A => (hH F a c A).2 b hb)
    simpa only [Complex.ofReal_one,one_mul] using hi.2.1
  rw [pow_one,mul_right_comm,mul_assoc]
  exact ⟨hr.1.congr (fun b hb => he b hb), fun b hb => (congrArg norm (he b hb)).trans_le (hr.2 b hb)⟩

private theorem offReg (ht : (t : ℝ≥0∞) < criticalIntensity L) (U : Block) (x : Site)
    {f : ℝ≥0 → Block → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf : ∀ A, Reg t (C * sz A ^ 1) (fun b => f b A)) :
    Reg t (C * M L t 1) (fun b => ∫ ω, finLift (f b) (clusterOff U ω x) ∂percolationMeasure L b) := by
  let H (b : ℝ≥0) (u : Clocks) := finLift (f b) (clusterOff U (threshold L b u) x)
  let G (u : Clocks) := ((cluster (threshold L t u) x).encard : ℝ≥0∞).toReal ^ 1
  have hmeas b : Measurable (H b) :=
    ((Auxiliary52.meas_finLift _).comp (Auxiliary47.measurable_clusterOff' _ _)).comp (threshold_law L b).measurable
  have he b : (∫ ω, finLift (f b) (clusterOff U ω x) ∂percolationMeasure L b) =
      ∫ u, H b u ∂clockLaw := by
    rw [← (threshold_law L b).map_eq]
    exact integral_map (threshold_law L b).measurable.aemeasurable
      ((Auxiliary52.meas_finLift _).comp (Auxiliary47.measurable_clusterOff' _ _)).aestronglyMeasurable
  have hg : Integrable (fun u => C * G u) clockLaw :=
    ((threshold_law L t).integrable_comp_of_integrable (moment ht x 1).1).const_mul _
  have hb b (h : b ≤ t) : ∀ᵐ u ∂clockLaw, ‖H b u‖ ≤ C * G u := by
    filter_upwards [(threshold_law L t).quasiMeasurePreserving.ae
      (Auxiliary45.ae_all_clusters_finite ht)] with u hu
    exact lift_le hC (fun A => (hf A).2 b h) (threshold_mono L h u) U x (hu x)
  simp_rw [he]
  constructor
  · intro b hbt
    apply tendsto_integral_filter_of_dominated_convergence (fun u => C * G u)
      (Eventually.of_forall fun i => (hmeas i).aestronglyMeasurable)
      (by filter_upwards [self_mem_nhdsWithin] with i hi using hb i hi) hg
    filter_upwards [clocks_ne L b, (threshold_law L t).quasiMeasurePreserving.ae
      (Auxiliary45.ae_all_clusters_finite ht)] with u hn hu
    have hv : Tendsto id (𝓝[Iic t] b) (𝓝 b) := tendsto_id'.2 nhdsWithin_le_nhds
    have hv' : ∀ᶠ i in 𝓝[Iic t] b, threshold L i u ≤ threshold L t u := by
      filter_upwards [self_mem_nhdsWithin] with i hi using threshold_mono L hi u
    have hh := off_stable hv' (threshold_mono L hbt u) (fun e => threshold_stable hv L (hn e)) U x (hu x)
    refine Tendsto.congr' (f₁ := fun v => finLift (f v) (clusterOff U (threshold L b u) x)) ?_ ?_
    · filter_upwards [hh] with i hi; simp [H,hi]
    · unfold H finLift
      split
      · exact (hf _).1 b hbt
      · exact tendsto_const_nhds
  · intro b hbt
    refine (norm_integral_le_of_norm_le hg (hb b hbt)).trans_eq ?_
    rw [integral_const_mul,← (moment ht x 1).2,← (threshold_law L t).map_eq]
    exact congrArg (C * ·) (integral_map (threshold_law L t).measurable.aemeasurable
      (show AEStronglyMeasurable _ _ from
        (((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).ennreal_toReal).pow_const 1
          ).aestronglyMeasurable)).symm

private theorem appendIntegral (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Block) (x : {x : Site // x ∉ U}) (H : Block → Block → ℂ)
    {C : ℝ} (hC : 0 ≤ C) (hH : ∀ A B, ‖H A B‖ ≤ C * sz B ^ 1) :
    (∫ ω, finLift (fun A => ∑' B : {B : Set Site // B ∈ clustersOff U ω ∧ B ≠ ↑A},
      ((mergeRate L A B).toReal : ℂ) * finLift (H A) B) (clusterOff U ω x)
      ∂percolationMeasure L b) =
    ∫ ω, finLift (fun A => T L b (U ∪ A) A (H A)) (clusterOff U ω x) ∂percolationMeasure L b := by
  let μ := percolationMeasure L b
  let S := fun A : Block => {ω | clusterOff U ω x = (A : Set Site)}
  have hm A : MeasurableSet (S A) := Auxiliary47.measurable_clusterOff' U x (measurableSet_singleton _)
  have hd : Pairwise (Function.onFun Disjoint S) := fun _ _ h =>
    Set.disjoint_left.mpr fun _ ha hb => h (Finset.coe_inj.mp (Eq.trans (Eq.symm ha) hb))
  have hcov : (⋃ A, S A) =ᵐ[μ] univ := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
    obtain ⟨A,hA⟩ := ((hw x).subset (off_subset le_rfl U x)).exists_finset_coe
    simp only [mem_iUnion, S, mem_ofPred_eq, mem_univ, iff_true]
    exact ⟨A,hA.symm⟩
  have hx (A) {ω} (h : ω ∈ S A) : x.val ∈ A := by
    have he : clusterOff U ω x = (A : Set Site) := h
    rw [clusterOff_of_notMem x.property] at he
    exact Finset.mem_coe.mp (he ▸ mem_cluster_self (closeAt U ω) x)
  have hμ A (B : Block) :
      (μ.restrict (S A)).real {ω | (B : Set Site) ∈ clustersOff (U ∪ A) ω} =
        μ.real (S A) * p L b (U ∪ A) B := by
    rw [measureReal_def, Measure.restrict_apply (Auxiliary45.measurableSet_mem_clustersOff ..), inter_comm]
    by_cases h : x.val ∈ A
    · have he : S A = {ω | (A : Set Site) ∈ clustersOff U ω} :=
        Set.ext fun _ => (Auxiliary93.mem_shape_event h).symm
      rw [he]
      exact (congrArg ENNReal.toReal (shape_indep L b U A B)).trans ENNReal.toReal_mul
    · have he : S A = ∅ := Set.eq_empty_of_forall_notMem fun _ hw => h (hx A hw)
      simp [he]
  let G (ω : Ω) := finLift (fun A => ∑' B : {B : Set Site // B ∈ clustersOff U ω ∧ B ≠ ↑A},
      ((mergeRate L A B).toReal : ℂ) * finLift (H A) B) (clusterOff U ω x)
  let Z (A : Block) := T L b (U ∪ A) A (H A)
  let g (A : Block) (ω : Ω) := ∑' B : clustersOff (U ∪ A) ω,
    ((mergeRate L A B).toReal : ℂ) * finLift (H A) B
  have hg A : G =ᵐ[μ.restrict (S A)] g A := by
    filter_upwards [ae_restrict_mem (hm A)] with ω hw
    have h : clusterOff U ω x = (A : Set Site) := hw
    have he := restClusters ((Auxiliary93.mem_shape_event (hx A hw)).mpr h)
    unfold G g
    rw [h,finLift_coe,← he]
    rfl
  have hi A := shapeIntegral hL hb (U ∪ A) A (μ.restrict (S A)) measureReal_nonneg (hμ A) hC (hH A)
  have hs : Summable fun A => μ.real (S A) * sz A := by
    have hi' := lint (f := sz) hb (k := 1) zero_le_one (by intro A; simp [sz]) U x
    refine (hasSum_integral_iUnion hm hd hi'.integrableOn).summable.congr fun A => ?_
    rw [setIntegral_congr_fun (hm A) (g := fun _ => sz A) (by
      intro ω hw; simp only [show clusterOff U ω x = _ from hw,finLift_coe]),setIntegral_const,smul_eq_mul]
  have hiG : IntegrableOn G (⋃ A, S A) μ := by
    refine integrableOn_iUnion_of_summable_integral_norm
      (fun A => (hi A).1.congr (hg A).symm) ?_
    refine Summable.of_nonneg_of_le (fun A => integral_nonneg (fun _ => norm_nonneg _))
      (fun A => ?_) (hs.mul_right (C * M L b 1))
    exact (integral_congr_ae ((hg A).fun_comp norm)).trans_le ((hi A).2.2.trans_eq (by ring))
  have hZ A : ‖Z A‖ ≤ (C * M L b 1) * sz A ^ 1 :=
    (series hL hb le_rfl (U ∪ A) A hC (hH A)).2.trans_eq (by ring)
  have h₁ := hasSum_integral_iUnion hm hd hiG
  have h₂ := hasSum_integral_iUnion hm hd
    (lint hb (mul_nonneg hC (mp ..)) hZ U x).integrableOn
  rw [setIntegral_congr_set hcov,setIntegral_univ] at h₁ h₂
  refine (h₁.congr_fun (g := fun A => ∫ ω in S A, finLift Z (clusterOff U ω x) ∂μ) ?_).unique h₂
  intro A
  rw [integral_congr_ae (hg A),setIntegral_congr_fun (hm A) (g := fun _ => Z A)
    (by intro ω hw; simp only [show clusterOff U ω x = _ from hw,finLift_coe]),
    setIntegral_const,Complex.real_smul]
  exact (hi A).2.1.symm

private theorem attachmentReg (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {f : Site → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (U : Block) (x y : {x : Site // x ∉ U}) :
    Reg t (((M L t 1 + M L t 1) * M L t 1) * M L t 1)
      (fun b => ∫ ω, labelledRootAttachment L b U ω x y f ∂percolationMeasure L b) := by
  let H (b : ℝ≥0) (A B : Block) := ∑ z ∈ B, ∑' v : Site, f (v-z) *
    (((twoPointOff L b U y v).toReal - (twoPointOff L b (U ∪ A) y v).toReal : ℝ) : ℂ)
  let C := M L t 1 + M L t 1
  have hC : 0 ≤ C := add_nonneg (mp ..) (mp ..)
  have hH A B : Reg t (C * sz B ^ 1) (fun b => H b A B) := by
    refine ⟨continuousOn_finsetSum _ (fun z _ => (sinkReg ht hf U A y z).1), fun b hb => ?_⟩
    refine (norm_sum_le ..).trans ((Finset.sum_le_sum
      (fun z _ => (sinkReg ht hf U A y z).2 b hb)).trans_eq ?_)
    simp [C,sz,mul_comm,add_mul]
  let Z := fun b A => T L b (U ∪ A) A (H b A)
  have hZ A : Reg t (C * M L t 1 * sz A ^ 1) (fun b => Z b A) := by
    rw [pow_one,mul_right_comm,mul_assoc]
    exact regT hL ht (U ∪ A) A hC (hH A)
  have hr := offReg ht U x (mul_nonneg hC (mp ..)) hZ
  have he b (hb : b ≤ t) : (∫ ω, labelledRootAttachment L b U ω x y f ∂percolationMeasure L b) =
      ∫ ω, finLift (Z b) (clusterOff U ω x) ∂percolationMeasure L b :=
    appendIntegral hL (subcrit hb ht) U x (H b) hC (fun A B => (hH A B).2 b hb)
  exact ⟨hr.1.congr (fun b hb => he b hb), fun b hb => (congrArg norm (he b hb)).trans_le (hr.2 b hb)⟩

private theorem attachmentCont (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {f : Site → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {φ : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D)
    (hφ : ∀ n, ‖φ n‖ ≤ D) :
    ContinuousOn (fun b => labelledAttachmentX L b f φ) (Iic t) := by
  let W := fun b (F : Block) (a c : Site) =>
    ∑' x : {x : Site // x ∉ F}, ∑' y : {x : Site // x ∉ F},
      (interaction L (x.val-a) : ℂ) * (interaction L (y.val-c) : ℂ) *
        ∫ ω, labelledRootAttachment L b F ω x y f ∂percolationMeasure L b
  have h := mp L t 1
  have hC := mul_nonneg (mul_nonneg (add_nonneg h h) h) h
  apply seedTest ht W φ (j := 0) (k := 0) hC hD _ (by simpa using hφ)
  intro F a c
  rw [pow_zero,mul_one]
  exact contactReg hL F a c hC (fun x y => attachmentReg hL ht hf F x y)

private abbrev SourcePoint := ℕ × ℕ × Site

private def marks (F A B : Block) (N : ℕ) : Measure SourcePoint :=
  ∑ x ∈ A, ∑ y ∈ B, Measure.dirac (N, F.card+B.card, y-x)

private def weight (L : ℕ) (b : ℝ≥0) (F : Block) (a c : Site) (A B : Block) : ℝ :=
  q L b F {a} A * q L b (F ∪ A) {c} B * w L A B

private def rawSource (L : ℕ) (b : ℝ≥0) (F : Block) (_E : Finset Bond) (a c : Site)
    (N : ℕ) : Measure SourcePoint :=
  Measure.sum fun A : Block => Measure.sum fun B : Block =>
    ENNReal.ofReal (weight L b F a c A B) • marks F A B N

private theorem weight_nonneg (L : ℕ) (b : ℝ≥0) (F : Block) (a c : Site) (A B : Block) :
    0 ≤ weight L b F a c A B :=
  mul_nonneg (mul_nonneg (qp ..) (qp ..)) ENNReal.toReal_nonneg

private theorem weight_eq (L : ℕ) (b : ℝ≥0) (F : Block) (a c : Site) (A B : Block)
    (h : B ≠ A) :
    ENNReal.ofReal (weight L b F a c A B) =
      percolationMeasure L b {ω | (A : Set Site) ∈ clustersOff F ω ∧ (B : Set Site) ∈ clustersOff F ω} *
        ENNReal.ofReal (attachWeight L A a * attachWeight L B c) * mergeRate L A B := by
  have hw (u : Site) (X : Block) : w L {u} X = attachWeight L X u := by
    rw [ws,wsum,Finset.sum_singleton]
  have hn : mergeRate L A B ≠ ⊤ :=
    ne_top_of_le_ne_top (by simp) (Auxiliary631.mergeRate_le_encard L A B)
  rw [shape_pair L b F A B h,weight,q,q,hw,hw,p,p]
  rw [ENNReal.ofReal_mul (mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (attachWeight_nonneg ..))
      (mul_nonneg ENNReal.toReal_nonneg (attachWeight_nonneg ..))),w,ENNReal.ofReal_toReal hn]
  congr 1
  rw [mul_mul_mul_comm,ENNReal.ofReal_mul (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg),
    ← ENNReal.toReal_mul, ENNReal.ofReal_toReal (ENNReal.mul_ne_top
      (show Auxiliary93.shapeProb L b F A ≠ ⊤ from measure_ne_top _ _)
    (show Auxiliary93.shapeProb L b (F ∪ A) B ≠ ⊤ from measure_ne_top _ _))]

private theorem weight_diag (L : ℕ) (b : ℝ≥0) (F : Block) (a c : Site) (A : Block) :
    weight L b F a c A A = 0 := by
  have h : q L b (F ∪ A) {c} A = 0 := by
    by_contra hn
    obtain ⟨hd,x,hx⟩ := valid hn
    exact Finset.disjoint_left.mp hd hx (Finset.mem_union_right _ hx)
  simp [weight,h]

private theorem source_measure (L : ℕ) (b : ℝ≥0) :
    F18.sourceLaw L b = ENNReal.ofReal (cycleUnitU L b 3)⁻¹ •
      F18.seedClockSum L b (rawSource L b) := by
  ext s hs
  simp only [F18.sourceLaw,F18.seedClockSum,Measure.sum_apply _ hs, _root_.sum_apply,
    smul_apply,smul_eq_mul,← ENNReal.tsum_mul_left,Finset.mul_sum]
  refine tsum_congr fun F => Finset.sum_congr rfl fun E _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun c _ => tsum_congr fun N => ?_
  rw [mul_left_comm (ENNReal.ofReal _)]
  simp only [rawSource,Measure.sum_apply _ hs,smul_apply,smul_eq_mul,← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => ?_
  let g (B : Block) := F18.seedClockMass L b F E a c N * (ENNReal.ofReal (cycleUnitU L b 3)⁻¹ *
    (ENNReal.ofReal (weight L b F a c A B) * marks F A B N s))
  have he : (∑' B : {B : Block // B ≠ A}, g B) = ∑' B, g B := by
    refine (tsum_subtype {B | B ≠ A} g).trans (tsum_congr fun B => ?_)
    by_cases h : B = A <;> simp [h,g,weight_diag]
  refine Eq.trans ?_ he
  refine tsum_congr fun B => ?_
  unfold g
  rw [weight_eq L b F a c A B B.property]
  simp only [marks,_root_.sum_apply,← Finset.mul_sum]
  ac_rfl

private theorem rawMass (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (F : Block) (E : Finset Bond) (a c : Site) (N : ℕ) :
    rawSource L b F E a c N univ ≤ ENNReal.ofReal (M L b 2 * M L b 1) := by
  have hs (U : Block) (z : Site) (k : ℕ) :
      (∑' A : Block, ENNReal.ofReal (q L b U {z} A * sz A ^ k)) ≤ ENNReal.ofReal (M L b k) := by
    have h := qm hL hb le_rfl U {z} k
    rw [← ENNReal.ofReal_tsum_of_nonneg
      (fun A => mul_nonneg (qp ..) (by unfold sz; positivity)) h.1]
    exact ENNReal.ofReal_le_ofReal (by simpa [sz] using h.2)
  have hm A B : marks F A B N univ = ENNReal.ofReal (sz A * sz B) := by
    simp [marks,_root_.sum_apply,sz,ENNReal.ofReal_mul]
  simp only [rawSource,Measure.sum_apply _ MeasurableSet.univ,smul_apply,smul_eq_mul,hm]
  rw [ENNReal.ofReal_mul (mp L b 2)]
  refine le_trans ?_ (mul_le_mul' (hs F a 2) (le_refl _))
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun A => le_trans ?_ (mul_le_mul' le_rfl (hs (F ∪ A) c 1))
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun B => ?_
  rw [← ENNReal.ofReal_mul (weight_nonneg ..), ← ENNReal.ofReal_mul
    (mul_nonneg (qp ..) (by unfold sz; positivity))]
  apply ENNReal.ofReal_le_ofReal
  have h : w L A B ≤ sz A := (le_abs_self _).trans (by simpa using wl hL A B)
  unfold weight
  exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h
    (mul_nonneg (qp ..) (qp ..))) (by unfold sz; positivity)).trans_eq (by ring)

private def pairMark (L : ℕ) (f : Site → ℂ) (A B : Block) : ℂ :=
  (w L A B : ℂ) * (∑ x ∈ A, ∑ y ∈ B, f (y-x))

private def sourceWeight (L : ℕ) (f : Site → ℂ) (b : ℝ≥0) (F : Block) (a c : Site) :=
  T L b F {a} (fun A => T L b (F ∪ A) {c} (pairMark L f A))

private theorem sourceReg (hL : 1 ≤ L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    {f : Site → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) (F : Block) (a c : Site) :
    Reg t (M L t 1 * M L t 2) (fun b => sourceWeight L f b F a c) := by
  have hm (A B : Block) : ‖pairMark L f A B‖ ≤ sz A ^ 2 * sz B ^ 1 := by
    have hs : ‖∑ x ∈ A, ∑ y ∈ B, f (y-x)‖ ≤ sz A * sz B := by
      refine (norm_sum_le ..).trans ?_
      calc
        _ ≤ ∑ _x ∈ A, ∑ _y ∈ B, (1 : ℝ) :=
          Finset.sum_le_sum fun _ _ => (norm_sum_le ..).trans (Finset.sum_le_sum fun _ _ => hf _)
        _ = _ := by simp [sz]
    rw [pairMark,norm_mul]
    exact (mul_le_mul (wl hL A B) hs (norm_nonneg _) (Nat.cast_nonneg _)).trans_eq (by ring)
  have hr (A : Block) : Reg t (M L t 1 * sz A ^ 2)
      (fun b => T L b (F ∪ A) {c} (pairMark L f A)) := by
    simpa only [sz,Finset.card_singleton,Nat.cast_one,one_mul,mul_comm (M L t 1)] using
      regT (f := fun _ => pairMark L f A) hL ht (F ∪ A) {c} (sq_nonneg (sz A))
        (k := 1) (fun B => ⟨continuousOn_const,fun _ _ => hm A B⟩)
  simpa only [sourceWeight,sz,Finset.card_singleton,Nat.cast_one,one_mul] using
    regT hL ht F {a} (mp L t 1) hr

private theorem rawIntegral (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {f : Site → ℂ} (hf : ∀ z, ‖f z‖ ≤ 1) {φ : ℕ → ℂ} {D : ℝ}
    (hφ : ∀ n, ‖φ n‖ ≤ D) :
    (∫ p : SourcePoint, f p.2.2 * φ p.1 ∂F18.seedClockSum L b (rawSource L b)) =
      rootBracketComplex L b fun ω => finLift fun F =>
        ∑ a ∈ F, ∑ c ∈ F, φ (pivotalDist ω a c) * sourceWeight L f b F a c := by
  let test := fun p : SourcePoint => f p.2.2 * φ p.1
  have ht (p : SourcePoint) : ‖test p‖ ≤ D := by
    unfold test
    rw [norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (hf _)).trans (hφ _)
  refine seedIntegral (rawSource L b) hb ENNReal.ofReal_ne_top (rawMass hL hb) test
    (measurable_of_countable _) ht (fun F a c N => φ N * sourceWeight L f b F a c) ?_
  intro F E a c N
  have hfin : IsFiniteMeasure (rawSource L b F E a c N) :=
    ⟨(rawMass hL hb F E a c N).trans_lt ENNReal.ofReal_lt_top⟩
  have hi := Integrable.of_bound (μ := rawSource L b F E a c N)
    (measurable_of_countable test).aestronglyMeasurable D (ae_of_all _ ht)
  unfold rawSource at hi ⊢
  rw [integral_sum_measure hi, sourceWeight,T,← tsum_mul_left]
  refine tsum_congr fun A => ?_
  rw [integral_sum_measure (integrable_sum_measure_iff.mp hi |>.1 A), T,← tsum_mul_left,← tsum_mul_left]
  refine tsum_congr fun B => ?_
  rw [integral_smul_measure,ENNReal.toReal_ofReal (weight_nonneg ..), Complex.real_smul]
  have hm : (∫ p, test p ∂marks F A B N) = (∑ x ∈ A, ∑ y ∈ B, f (y-x)) * φ N := by
    unfold marks
    rw [integral_finsetSum_measure (fun x _ => integrable_finsetSum_measure.mpr fun y _ =>
      integrable_dirac (eNorm_lt_top)),Finset.sum_mul]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_finsetSum_measure (fun y _ => integrable_dirac eNorm_lt_top),Finset.sum_mul]
    exact Finset.sum_congr rfl fun y _ => integral_dirac test _
  rw [hm,weight,pairMark]
  push_cast
  ring

private theorem sourceCont (hL : 1 ≤ L) {s : ℝ≥0} (hs : 0 < s)
    (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)) {φ : ℕ → ℂ} {D : ℝ} (hD : 0 ≤ D) (hφ : ∀ n, ‖φ n‖ ≤ D) :
    ContinuousOn (fun b => (cycleUnitU L b 3 : ℂ) * clockPhasedSource L b φ k) (Icc s t) := by
  let f (z : Site) := Complex.exp (Complex.I * (inner ℝ k (latticeEuclid z) : ℝ))
  have hf z : ‖f z‖ ≤ 1 := by
    unfold f
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hc := seedTest ht (sourceWeight L f) φ (j := 0) (k := 0)
    (mul_nonneg (mp L t 1) (mp L t 2)) hD (by simpa using sourceReg hL ht hf) (by simpa using hφ)
  refine (hc.mono Icc_subset_Iic_self).congr fun b hbt => ?_
  have hb := subcrit hbt.2 ht
  have hu : 0 < cycleUnitU L b 3 := by
    rw [cycleUnitU_succ L b 2]
    exact mul_pos (mul_pos (Auxiliary243.flowG_pos hL hb) (chiReal_pos (by simpa using hb)))
      (Auxiliary710.cycleUnit_pos hL (hs.trans_le hbt.1) hb)
  have hn : (cycleUnitU L b 3 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hu.ne'
  rw [clockPhasedSource,source_measure,integral_smul_measure,ENNReal.toReal_ofReal (inv_pos.mpr hu).le,
    Complex.real_smul, Complex.ofReal_inv,mul_inv_cancel_left₀ hn]
  exact rawIntegral hL hb hf hφ

private theorem switchCont (hL : 1 ≤ L) {s : ℝ≥0} (hs : 0 < s) (t : ℝ≥0) :
    ContinuousOn (fun b => (switchingFactor L b : ℂ)) (Icc s t) := by
  apply Complex.continuous_ofReal.comp_continuousOn
  unfold switchingFactor
  refine continuousOn_const.div (by fun_prop) fun b hb => ?_
  exact (sub_pos.mpr (Real.one_lt_exp_iff.mpr
    (mul_pos (NNReal.coe_pos.mpr (hs.trans_le hb.1)) (entryJ_pos hL)))).ne'

end
end Auxiliary884

open scoped ContDiff
open Auxiliary884

theorem labelled_clock_lattice_integral_and_derivative_c2
    {L : ℕ} (hL : 1 ≤ L) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6))
    (hk : ∀ β ∈ Set.Icc β₁ β₂, ‖k‖ * corrLength L β ≤ 1)
    (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖)) :
    let θ := F19.rescaledTorusFrequency 1 k
    let phase : Site → ℂ := fun d => mFourier d θ
    let μ (b : ℝ) := labelledPhasedClockH L b.toNNReal θ φ
    let logTau (b : ℝ) := Real.log (chiReal L b * phi L b.toNNReal θ)
    let Λ (b : ℝ) := derivWithin logTau (Set.Ici 0) b
    let R (b : ℝ) :=
      let β := b.toNNReal
      labelledAttachmentX L β phase φ + labelledAttachmentY L β phase φ -
        (2 * Λ b : ℝ) * clockLabelledH L β phase φ -
        labelledDomainLoss L β phase φ + labelledInternalOpening L β phase φ
    let rhs (b : ℝ) :=
      let β := b.toNNReal
      (2 * Λ b : ℝ) * μ b + (switchingFactor L β : ℂ) *
        labelledPhasedClockH L β θ (clockGeneratorTest φ) +
        (cycleUnitU L β 3 : ℂ) * clockPhasedSource L β φ k + R b
    ContinuousOn rhs (Set.Icc (β₁ : ℝ) (β₂ : ℝ)) := by
  intro θ phase μ logTau Λ R rhs
  -- The cancellation is algebraic and does not require a frequency restriction.
  have _hinterval := hβ₁₂
  have _hfrequency := hk
  obtain ⟨D,hD⟩ := hφ
  have hφ n : ‖φ n‖ ≤ D := hD (Set.mem_range_self n)
  have hD₀ := (norm_nonneg _).trans (hφ 0)
  have hf z : ‖phase z‖ ≤ 1 := Auxiliary23.norm_mFourier_apply_le θ z
  have hsub : Set.Icc β₁ β₂ ⊆ Set.Iic β₂ := Set.Icc_subset_Iic_self
  have hstep := (switchCont hL hβ₁ β₂).mul ((clockStep hL hβ₂ θ hD₀ hφ).mono hsub)
  have hsource := sourceCont hL hβ₁ hβ₂ k hD₀ hφ
  have hX := attachmentCont hL hβ₂ hf hD₀ hφ
  have hY : ContinuousOn (fun β => labelledAttachmentY L β phase φ) (Set.Iic β₂) :=
    attachmentCont hL hβ₂ (fun z => hf (-z)) hD₀ hφ
  have hrem := (((hX.add hY).sub (domainCont hL hβ₂ hf hD₀ hφ)).add
    (internal hL hβ₂ hf hD₀ hφ)).mono hsub
  have hm : Set.MapsTo Real.toNNReal (Set.Icc (β₁ : ℝ) (β₂ : ℝ)) (Set.Icc β₁ β₂) :=
    fun _ hb => ⟨by simpa using Real.toNNReal_mono hb.1, by simpa using Real.toNNReal_mono hb.2⟩
  refine (((hstep.add hsource).add hrem).comp continuous_real_toNNReal.continuousOn hm).congr ?_
  intro b hb
  have he : clockLabelledH L b.toNNReal phase φ = μ b :=
    clock_eq hL (Auxiliary545.subcrit (hm hb).2 hβ₂) θ hφ
  dsimp only [Function.comp_apply,rhs,R,Pi.add_apply,Pi.mul_apply,Pi.sub_apply]
  rw [he]
  ring

theorem labelled_clock_lattice_integral_and_derivative_c3
    {L : ℕ} (hL : 1 ≤ L) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6))
    (hk : ∀ β ∈ Set.Icc β₁ β₂, ‖k‖ * corrLength L β ≤ 1)
    (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖)) :
    let θ := F19.rescaledTorusFrequency 1 k
    let phase : Site → ℂ := fun d => mFourier d θ
    let μ (b : ℝ) := labelledPhasedClockH L b.toNNReal θ φ
    let logTau (b : ℝ) := Real.log (chiReal L b * phi L b.toNNReal θ)
    let Λ (b : ℝ) := derivWithin logTau (Set.Ici 0) b
    let R (b : ℝ) :=
      let β := b.toNNReal
      labelledAttachmentX L β phase φ + labelledAttachmentY L β phase φ -
        (2 * Λ b : ℝ) * clockLabelledH L β phase φ -
        labelledDomainLoss L β phase φ + labelledInternalOpening L β phase φ
    let rhs (b : ℝ) :=
      let β := b.toNNReal
      (2 * Λ b : ℝ) * μ b + (switchingFactor L β : ℂ) *
        labelledPhasedClockH L β θ (clockGeneratorTest φ) +
        (cycleUnitU L β 3 : ℂ) * clockPhasedSource L β φ k + R b
    IntervalIntegrable rhs volume (β₁ : ℝ) (β₂ : ℝ) := by
  exact (labelled_clock_lattice_integral_and_derivative_c2 hL hβ₁ hβ₁₂ hβ₂ k hk φ hφ
    ).intervalIntegrable_of_Icc (NNReal.coe_le_coe.mpr hβ₁₂)

end Z6
