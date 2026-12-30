module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.ClockGeneratorLatticeIntegralIdentities
import all Z6.Proofs.ClockGeneratorLatticeIntegralIdentitiesAux
import all Z6.Proofs.ClockGeneratorNormalizedErrorBound
import all Z6.Proofs.ClockGeneratorNormalizedErrorBoundAux
import all Z6.Proofs.ClockGeneratorSeedMergerTerms
import all Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import all Z6.Proofs.ClockGeneratorInternalBondBoundAux3
import all Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux
import Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import Z6.Proofs.ExteriorDeficitByRootExposure
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.CovarianceSign
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
import all Z6.Common.FlowRatesContinuous
import all Z6.Proofs.LabelledRhsContinuity
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux8
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.ClockOrderedContactSwitchingAux
import all Z6.Proofs.ClockGenuineTwoContactPathIdentityAux
import Z6.Proofs.TwoStageClusterExplorationTranscriptAux
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import all Z6.Proofs.MixedWindowEarlierRateExceptionAux
import all Z6.Proofs.ClockGeneratorRawVolumeEquationAux

/-!
# The raw volume equation

We re-root twice. The signed gain uses both orientations for the appended pieces. For the internal
bound we keep the ordered pair, charging all bonds across each cut. Switching the latter sum also
proves pair integrability.
-/

public section
open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary1316
noncomputable section
open Classical Auxiliary545 Auxiliary629 Auxiliary633 Auxiliary631 Function
open TreeWitnesses (toBonds mem_toBonds)
variable {L : ℕ} {β : ℝ≥0}

-- The gain has both orientations only for the signed calculation.
private theorem meanObs (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) : obs (meanM L β) φ = obs (mass L β) φ := by
  funext ω; simp only [obs,weighted,finLift];split
  · rename_i h; let U := h.toFinset
    have hf : (∑ b ∈ U, ∑ c ∈ U, mass L β U c b * φ (pivotalDist ω b c)) =
        ∑ b ∈ U, ∑ c ∈ U, mass L β U b c * φ (pivotalDist ω b c) := by
      rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by rw [sym_dist]
    simp only [meanM,div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib]; rw [hf];ring
  rfl
private def avgRow (p : Bool) (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) (U : Block) :=
  (∑ e ∈ bonds ω U, ∑ b ∈ U, ∑ c ∈ U, score p L β φ ω e U (blk (update ω e false) b) b c) / sz U
private def cover (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) := avgRow true L β φ ω (blk ω 0)
private theorem meanRow (p : Bool) (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) {ω : Config} (hf : (cluster ω 0).Finite) :
    let U := blk ω 0
    (∑ x ∈ U, ∑' e, edge p L β φ ω x e) / (U.card : ℝ) = avgRow p L β φ ω U := by
  intro U; have hu : ↑U = cluster ω 0 := blk_eq hf
  have he (x) (hx : x ∈ U) : (∑' e, edge p L β φ ω x e) = ∑ e ∈ bonds ω U, vr p L β φ ω e U (blk (update ω e false) x) := by
    have hx' : blk ω x = U := by unfold blk; rw [cluster_eq_of_mem (show x ∈ cluster ω 0 by rw [← hu];exact hx)]; rfl
    simp only [edge,hx'];rw [tsum_eq_sum (s := bonds ω U) (fun e he => ite_eq_right he)]; exact Finset.sum_congr rfl fun _ he => ite_eq_left he
  rw [Finset.sum_congr rfl he,Finset.sum_comm]; exact congrArg (· / sz U) (Finset.sum_congr rfl fun e _ => distribute hu e (fun A b => ∑ c ∈ U, score p L β φ ω e U A b c))
private theorem meanGain (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) {ω : Config} (hf : (cluster ω 0).Finite) :
    let U := blk ω 0
    (∑ x ∈ U, ∑' e, edge false L β φ ω x e) / (U.card : ℝ) =
      ((bonds ω U).card : ℝ) * obs (mass L β) φ ω - obs (mass L β) (clockGeneratorTest φ) ω := by
  intro U; have hu : ↑U = cluster ω 0 := blk_eq hf
  have h (b) (hb : b ∈ U) : cluster ω b = ↑U := (cluster_eq_of_mem (show b ∈ cluster ω 0 by rw [← hu];exact hb)).trans hu.symm
  rw [meanRow false L β φ hf,← meanObs,← meanObs L β (clockGeneratorTest φ)]
  simp only [avgRow,score,Bool.false_eq_true,ite_false,obs,weighted,← hu,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast,← mul_div_assoc,← sub_div,sz]
  congr 1; rw [Finset.sum_comm,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun b hb => ?_; rw [Finset.sum_comm,Finset.mul_sum,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun c hc => ?_
  have hc' : c ∈ cluster ω b := by rw [h b hb];exact hc
  have hs := gap_sum φ hc' (fun e => blk (update ω e false) b)
    (fun e => (blk_eq (((h b hb).symm ▸ U.finite_toSet : (cluster ω b).Finite).subset (cluster_mono (update_le ω e) b))).symm)
    (bonds ω U) (fun _ he => (Finset.mem_filter.mp he).2) (by
      intro e he; obtain ⟨u,v,hed,hu',-⟩ := cut_ends he; have hh := cluster_update_true_merge hed hu' (mem_cluster_self _ v)
      rw [update_idem,update_eq_self_iff.mpr he.1.symm,h b hb] at hh
      exact Finset.mem_filter.mpr ⟨mem_toBonds.mpr (hed.symm ▸ Finset.mk_mem_sym2_iff.mpr
        ⟨show u ∈ (U : Set Site) by rw [hh];exact Or.inl hu',show v ∈ (U : Set Site) by rw [hh];exact Or.inr (mem_cluster_self ..)⟩),he.1⟩)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at hs; rw [← Finset.mul_sum,← hs];ring

private theorem swappedV (p : Bool) (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) :
    let μ := percolationMeasure L β
    let f := obs (mass L β) φ
    let d := obs (mass L β) (clockGeneratorTest φ)
    Integrable (incV p L β φ) μ ∧ Integrable (if p then cover L β φ else jumps f - d) μ ∧ (∫ ω, incV p L β φ ω ∂μ) = switchingFactor L β * ∫ ω, (if p then cover L β φ else jumps f - d) ω ∂μ := by
  intro μ f d; obtain ⟨hi,ht⟩ := fluxBound hL hb hφ p
  have hm (e) : Measurable fun ω => fluxV p L β φ ω e := by
    have h : MeasurableSet {ω | e ∈ bonds ω (blk ω 0)} := by
      simp only [bonds,Finset.mem_filter]; exact ((blk_meas 0) (Set.to_countable {U : Block | e ∈ toBonds U.sym2} |>.measurableSet)).inter (ms_open e)
    exact (edgeMeas p L β φ 0 e).sub (Measurable.ite h (by cases p; exact (Auxiliary633.obs_meas ..).comp (measurable_update_const e false); exact measurable_const) measurable_const)
  obtain ⟨ho,he⟩ := switch hL hp hm (fun ω e hw => by simp [fluxV,edge,bonds,hw]) ht
  let Z (ω : Config) (x : Site) := ∑' e, edge p L β φ ω x e
  obtain ⟨hr,hr'⟩ := reroot hb (Z := Z) (fun x => Measurable.tsum (edgeMeas p L β φ x)) (fun z ω x => by
    unfold Z;rw [← (bondTranslate z).tsum_eq];exact tsum_congr (edgeShift p L β φ z ω x)) hi
  let Y := fun ω => (∑ x ∈ blk ω 0, Z ω x) / ((blk ω 0).card : ℝ)
  have hF : (fun ω => ∑' e, fluxV p L β φ ω e) =ᵐ[μ] (fun ω => Z ω 0 - Y ω + (if p then cover L β φ else jumps f - d) ω) := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw; let U := blk ω 0; have h : ↑U = cluster ω 0 := blk_eq (hw 0)
    have hj : jumps f ω = ∑ e ∈ bonds ω U, (f ω - f (update ω e false)) := by
      rw [jumps_eq le_rfl h.symm,bonds,Finset.sum_filter];rfl
    cases p
    · rw [tsum_eq_sum (s := bonds ω U) (fun e he => by simp [fluxV,edge,show e ∉ bonds ω (blk ω 0) from he])]
      simp only [Bool.false_eq_true,ite_false,Pi.sub_apply,hj,Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
      unfold Z Y; rw [meanGain L β φ (hw 0),tsum_eq_sum (s := bonds ω U) (fun e he => by simp [edge,show e ∉ bonds ω (blk ω 0) from he])]
      simp only [fluxV,Finset.sum_sub_distrib,Bool.false_eq_true,ite_false]; rw [Finset.sum_congr (s₁ := bonds ω U) rfl (fun e he => ite_eq_left (t := f (update ω e false)) (e := 0) he)]
      unfold f d U;ring
    · simp only [Z,Y,ite_true,fluxV,ite_self,sub_zero,← meanRow true L β φ (hw 0),cover,sub_add_cancel]
  have hf : Integrable (fun ω => ∑' e, fluxV p L β φ ω e) μ := ⟨(Measurable.tsum hm).aestronglyMeasurable,
    (lintegral_mono fun _ => eNorm_tsum_le_tsum_eNorm).trans_lt (lt_top_iff_ne_top.mpr ht)⟩
  have hd : Integrable (if p then cover L β φ else jumps f - d) μ := ((hf.congr hF).sub (hi.sub hr)).congr (ae_of_all _ fun ω => add_sub_cancel_left _ _)
  refine ⟨ho,hd,he.trans ?_⟩; erw [integral_congr_ae hF,integral_add (hi.sub hr) hd,integral_sub hi hr,hr',sub_self,zero_add]

open Auxiliary218 (mkBond mkBond_val)
private def cross (L : ℕ) (β : ℝ≥0) (U X : Block) := w L U X * ∑ b ∈ U, ∑ c ∈ X, mass L β (U ∪ X) b c
private def changeV (p : Bool) (L : ℕ) (β : ℝ≥0) (U : Block) (t : Site → Site → ℝ) (u : Site) (X : Block) :=
  if p then -cross L β U X else ∑ b ∈ U, ((∑ c ∈ U, dif L β U c b X * t c b) + Y L β U b X * t u b)
private def outside (p : Bool) (L : ℕ) (β : ℝ≥0) (U : Block) (t : Site → Site → ℝ) (ω : Config) :=
  ∑ v ∈ sites L U U, ∑ u ∈ U, interaction L (v-u) * finLift (changeV p L β U t u) (cluster ω v)
private def insideV (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) (U : Block) :=
  (∑ e ∈ (toBonds U.sym2).filter (fun e => ω e = false), bondRate L e * ∑ b ∈ U, ∑ c ∈ U, mass L β U b c *
      (φ (pivotalDist (update ω e true) b c) - φ (pivotalDist ω b c))) / sz U
private def intV (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) := insideV L β φ ω (blk ω 0)
private theorem symMean (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) (ω : Config) (V U : Block) :
    (∑ b ∈ U, ∑ c ∈ U, meanM L β V b c * φ (pivotalDist ω b c)) =
    ∑ b ∈ U, ∑ c ∈ U, mass L β V c b * φ (pivotalDist ω c b) := by
  have hf : (∑ b ∈ U, ∑ c ∈ U, mass L β V b c * φ (pivotalDist ω b c)) = ∑ b ∈ U, ∑ c ∈ U, mass L β V c b * φ (pivotalDist ω c b) := Finset.sum_comm
  simp only [meanM,div_mul_eq_mul_div,add_mul,← Finset.sum_div,Finset.sum_add_distrib]; rw [hf]
  have h : (∑ b ∈ U, ∑ c ∈ U, mass L β V c b * φ (pivotalDist ω b c)) = ∑ b ∈ U, ∑ c ∈ U, mass L β V c b * φ (pivotalDist ω c b) :=
    Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by rw [sym_dist]
  rw [h];ring

private theorem inc_eq (p : Bool) {ω : Config} {U : Block} (hu : cluster ω 0 = ↑U) (hw : ∀ x, (cluster ω x).Finite) (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) :
    incV p L β φ ω = (if p then 0 else intV L β φ ω) - outside p L β U (fun c b => φ (pivotalDist ω c b))
      (if p then ω else closeAt U ω) / sz U := by
  have eq (e : Bond) (h : ω e = false) {V : Block} (hv : cluster (update ω e true) 0 = ↑V) (he : e ∈ toBonds V.sym2) :
      opened L (fluxV p L β φ) ω e = bondRate L e * (vr p L β φ (update ω e true) e V U - (if p then 0 else obs (mass L β) φ ω)) := by
    have hb : blk (update ω e true) 0 = V := by simp [blk,hv]
    have ha : blk ω 0 = U := by simp [blk,hu]
    simp [opened,h,fluxV,edge,hb,bonds,he,show update ω e false = ω from update_eq_self_iff.mpr h.symm,ha]
  have hs (e : Bond) (h : bondRate L e = 0 ∨ (∀ x ∈ e.val, x ∉ U)) : opened L (fluxV p L β φ) ω e = 0 := by
    rcases h with h|h
    · simp [opened,h]
    have he : cluster (update ω e true) 0 = ↑U :=
      (Set.Subset.antisymm (cluster_update_true_subset (Or.inr (by rw [hu];exact h))) (cluster_mono (le_update_true _ _) 0)).trans hu
    have hn : e ∉ toBonds U.sym2 := by
      obtain ⟨⟨u,v⟩,hv⟩ := Quot.exists_rep e.val
      exact fun hm => h u (hv ▸ Sym2.mem_mk_left ..) (Finset.mem_sym2_iff.mp (mem_toBonds.mp hm) _ (hv ▸ Sym2.mem_mk_left ..))
    simp [opened,fluxV,edge,bonds,show blk (update ω e true) 0 = U by simp [blk,he],hn]
  rw [incV,split_edges L U _ hs,sub_eq_add_neg]; congr 1
  · have ha : blk ω 0 = U := by simp [blk,hu]
    have h0 (e) (he : e ∈ toBonds U.sym2) : opened L (fluxV p L β φ) ω e =
        if ω e = false then bondRate L e * (vr p L β φ (update ω e true) e U U - (if p then 0 else obs (mass L β) φ ω)) else 0 := by
      split
      · exact eq e ‹_› ((Set.Subset.antisymm (cluster_update_true_subset (Or.inl (by rw [hu];exact Finset.mem_sym2_iff.mp (mem_toBonds.mp he)))) (cluster_mono (le_update_true _ _) 0)).trans hu) he
      simp [opened,‹¬ω e = false›]
    rw [Finset.sum_congr rfl h0]; cases p
    · simp only [intV,ha,insideV,Bool.false_eq_true,ite_false,← Finset.sum_filter,Finset.sum_div]
      refine Finset.sum_congr rfl fun e he => ?_
      simp +contextual only [vr,score,Auxiliary633.gain,ite_true,Bool.false_eq_true,ite_false]
      rw [symMean,Finset.sum_comm]
      simp only [obs,weighted,hu,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast,sz,
        ← sub_div,← mul_div_assoc,mul_sub,Finset.sum_sub_distrib]
    · simp +contextual [vr,score]
  rw [outside,Finset.sum_div,← Finset.sum_neg_distrib]; refine Finset.sum_congr rfl fun v hv => ?_; rw [Finset.sum_div,← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun u hu' => ?_; have hn := (Finset.mem_filter.mp hv).2; let e := mkBond u v
  have he : e.val = s(u,v) := mkBond_val fun h => hn (h ▸ hu')
  have hu₀ : u ∈ cluster ω 0 := by rw [hu];exact hu'
  have hv₀ : v ∉ cluster ω 0 := by rw [hu];exact hn
  have hm := cluster_update_true_merge he hu₀ (mem_cluster_self ω v)
  have h : ω e = false := Bool.eq_false_iff.mpr fun ho => hv₀ (by
    rw [← show update ω e true = ω from update_eq_self_iff.mpr ho.symm,hm];exact Or.inr (mem_cluster_self ..))
  obtain ⟨X,hX⟩ := (hw v).exists_finset_coe
  have hx : v ∈ X := by rw [← Finset.mem_coe,hX];exact mem_cluster_self ..
  have hd : Disjoint U X := Finset.disjoint_left.mpr fun z hz hz' => hv₀ (by
    have hh : z ∈ cluster ω 0 := by rw [hu];exact hz
    rw [← cluster_eq_of_mem hh,cluster_eq_of_mem (show z ∈ cluster ω v by rw [← hX];exact hz')];exact mem_cluster_self ..)
  have ho : cluster (if p then ω else closeAt U ω) v = ↑X := by
    split
    · exact hX.symm
    have hh : ω ∈ Auxiliary558.clusterEvent ∅ 0 U := by change cluster (closeAt ∅ ω) 0 = _;rw [Auxiliary678.empty_close,hu]
    simpa only [Auxiliary678.empty_off,Finset.empty_union,clusterOff_of_notMem hn,hX] using (Auxiliary558.pt_out hh hn).symm
  rw [hu,← hX,← Finset.coe_union] at hm
  rw [eq e h hm (mem_toBonds.mpr (by
    rw [he];exact Finset.mk_mem_sym2_iff.mpr ⟨Finset.mem_union_left _ hu',Finset.mem_union_right _ hx⟩)),rate_of he,ho,finLift_coe]
  cases p
  · simp only [obs,weighted,hu,finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast,vr,score,
      Bool.false_eq_true,ite_false,sz,← sub_div,← mul_div_assoc,← neg_div,← mul_neg]
    have hh (b) (hb : b ∈ U) : cluster ω b = cluster ω 0 := cluster_eq_of_mem (by rw [hu];exact hb)
    have h1 (b) (hb : b ∈ U) (c) (hc : c ∈ U) : Auxiliary633.gain φ (update ω e true) e U b c = φ (pivotalDist ω b c) := by
      rw [Auxiliary633.gain,ite_eq_left hc,unchanged he (by rw [hh b hb];exact hu₀) (by rw [hh b hb];exact hv₀) (by rw [hh b hb,hu];exact hc)]
    have h2 (b c) (hc : c ∈ X) : Auxiliary633.gain φ (update ω e true) e U b c = -2 * φ (pivotalDist ω u b) := by
      rw [Auxiliary633.gain,ite_eq_right (Finset.disjoint_right.mp hd hc),update_idem,update_eq_self_iff.mpr h.symm,near_eq he hu' hn,sym_dist]
    congr 2; simp only [Finset.sum_union hd,Finset.sum_add_distrib]
    simp +contextual only [h1,h2]
    rw [symMean,Finset.sum_comm (f := fun b c => mass L β U b c * φ _)]
    simp only [changeV,Bool.false_eq_true,ite_false,dif,sub_mul,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    have h3 (b) : (∑ c ∈ X, meanM L β (U ∪ X) b c * (-2 * φ (pivotalDist ω u b))) = -(Y L β U b X * φ (pivotalDist ω u b)) := by
      rw [Y,Finset.sum_mul,← Finset.sum_neg_distrib];exact Finset.sum_congr rfl fun _ _ => by unfold meanM;ring
    simp_rw [h3,Finset.sum_neg_distrib];ring
  · have hl : (U ∪ X) \ U = X := by ext x; simp only [Finset.mem_sdiff,Finset.mem_union]; exact ⟨fun h => h.1.resolve_left h.2, fun h => ⟨Or.inr h,Finset.disjoint_right.mp hd h⟩⟩
    simp only [vr,score,ite_true,hl,sub_zero,changeV,cross,sz,← mul_div_assoc,← neg_div,← mul_neg,neg_neg,Finset.sum_union hd]
    simp +contextual [fun c (hc : c ∈ X) => Finset.disjoint_right.mp hd hc,Finset.mul_sum]

private theorem outside_eq (L : ℕ) (β : ℝ≥0) (U : Block) (t : Site → Site → ℝ) (ω : Config) : outside false L β U t (closeAt U ω) =
      ∑ b ∈ U, ∑ c ∈ U, ((∑ v ∈ sites L U U, attachWeight L U v * finLift (dif L β U c b) (clusterOff U ω v)) +
        ∑ v ∈ sites L U U, attachWeight L {c} v * finLift (Y L β U b) (clusterOff U ω v)) * t c b := by
  simp only [Finset.sum_mul,← Finset.sum_add_distrib]; simp_rw [Finset.sum_comm (s := U) (t := sites L U U)]; unfold outside
  refine Finset.sum_congr rfl fun v hv => ?_; rw [clusterOff_of_notMem (Finset.mem_filter.mp hv).2]; simp only [finLift];split
  · simp only [changeV,Bool.false_eq_true,ite_false,Finset.mul_sum,mul_add,add_mul,Finset.sum_add_distrib,attachWeight,Finset.sum_singleton]
    rw [Finset.sum_comm,Finset.sum_comm (f := fun u b => interaction L (v-u) * (Y L β U b _ * t u b))]; congr 1
    · refine Finset.sum_congr rfl fun b _ => ?_
      rw [Finset.sum_comm];simp only [Finset.sum_mul,mul_assoc]
    · exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring
  simp

private theorem outside_av (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {U : Block} (hu : U.Nonempty) (t : Site → Site → ℝ) :
    (∫ ω, outside false L β U t (closeAt U ω) ∂percolationMeasure L β) = ∑ b ∈ U, ∑ c ∈ U, (same L β U c b + ap L β U c b) * t c b := by
  have hc := cv L β; have hn := Auxiliary1049.sz_nonneg U
  have h₁ (c b X) : ‖dif L β U c b X‖ ≤ (capV L β * (2 * sz U + 1)) * sz X ^ 1 := difb hL hb hu c b X
  have h₂ (b X) : ‖Y L β U b X‖ ≤ 2 * (capV L β * (sz U + 1)) * sz X ^ 2 := yb hL hb U b X
  let V := sites L U U; have i₁ c b v := (lint hb (by positivity) (h₁ c b) U v).const_mul (attachWeight L U v)
  have i₂ c b v := (lint hb (by positivity) (h₂ b) U v).const_mul (attachWeight L {c} v)
  have i c b := (((integrable_finsetSum V (fun v _ => i₁ c b v)).add (integrable_finsetSum V (fun v _ => i₂ c b v))).mul_const (t c b))
  simp_rw [outside_eq]; erw [integral_finsetSum U (fun b _ => integrable_finsetSum U (fun c _ => i c b))]; refine Finset.sum_congr rfl fun b _ => ?_
  erw [integral_finsetSum U (fun c _ => i c b)]; refine Finset.sum_congr rfl fun c hc' => ?_
  erw [integral_mul_const,integral_add (integrable_finsetSum V (fun v _ => i₁ c b v))
    (integrable_finsetSum V (fun v _ => i₂ c b v)),
    integral_finsetSum V (fun v _ => i₁ c b v),integral_finsetSum V (fun v _ => i₂ c b v)]
  simp_rw [integral_const_mul]
  exact congrArg (· * t c b) (congrArg₂ (· + ·) ((eval_sites hL hb (le_refl U) (by positivity) (h₁ c b)).2 rfl).symm
    (eval_sites hL hb (Finset.singleton_subset_iff.mpr hc') (by positivity) (h₂ b)).1.symm)

private theorem zeroMean (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (D : Config → ℝ) (hi : Integrable D (percolationMeasure L β))
    (he : ∀ ω (U : Block), cluster ω 0 = (U : Set Site) → D ω =
      incV false L β φ ω - intV L β φ ω +
      (∑ b ∈ U, ∑ c ∈ U, (same L β U c b + ap L β U c b) * φ (pivotalDist ω c b)) / (U.card : ℝ)) :
    (∫ ω, D ω ∂percolationMeasure L β) = 0 := by
  let μ := percolationMeasure L β
  have hd : Pairwise (Function.onFun Disjoint seed) := by
    rintro ⟨U,E⟩ ⟨V,F⟩ h
    refine Set.disjoint_left.mpr fun ω ⟨hu,he⟩ ⟨hv,hf⟩ => ?_
    have e : U = V := Finset.coe_inj.mp (hu.symm.trans hv)
    subst V;exact h (Prod.ext rfl (he.symm.trans hf))
  have hc : (⋃ i, seed i) =ᵐ[μ] Set.univ := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
    simp only [Set.mem_univ,iff_true,Set.mem_iUnion]
    exact ⟨(blk ω 0,bonds ω (blk ω 0)),(blk_eq (hw 0)).symm,rfl⟩
  have hs := (hasSum_integral_iUnion seed_meas' hd hi.integrableOn).tsum_eq
  rw [setIntegral_congr_set hc,setIntegral_univ] at hs
  rw [← hs];refine Eq.trans (tsum_congr (g := fun _ => (0:ℝ)) ?_) (tsum_zero); intro i
  rcases (seed i).eq_empty_or_nonempty with h|⟨η,hη⟩
  · simp [h]
  let U := i.1
  have hu : 0 ∈ U := by rw [← Finset.mem_coe,← show cluster η 0 = ↑U from hη.1];exact mem_cluster_self ..
  let t (c b : Site) := φ (pivotalDist (fun e => decide (e ∈ i.2)) c b)
  let m := ∑ b ∈ U, ∑ c ∈ U, (same L β U c b + ap L β U c b) * t c b
  have hm : Measurable (outside false L β U t) := Finset.measurable_fun_sum _ fun v _ =>
    Finset.measurable_fun_sum _ fun _ _ => ((Auxiliary52.meas_finLift _).comp (Bridge.measurable_cluster v)).const_mul _
  have hh := condition L β i hu hm
  have ha : (fun ω => m / (U.card : ℝ) - D ω) =ᵐ[μ.restrict (seed i)]
      (fun ω => outside false L β U t (closeAt U ω) / (U.card : ℝ)) := by
    filter_upwards [ae_restrict_mem (seed_meas' i),(Auxiliary45.ae_all_clusters_finite hb).filter_mono (ae_restrict_le ..)] with ω hw hf
    have hg : cluster ω 0 = ↑U := hw.1
    rw [he ω U hg,inc_eq false hg hf]; simp only [Bool.false_eq_true,ite_false,sz,outside_eq]
    have ht (c) (hc : c ∈ U) (b) : φ (pivotalDist ω c b) = t c b := congrArg φ (seed_clock hw hc b)
    unfold m
    simp +contextual only [ht];ring
  have h := integral_congr_ae ha
  rw [integral_sub (integrable_const _) hi.integrableOn,integral_const,integral_div,hh,outside_av hL hb ⟨0,hu⟩] at h
  simp only [Measure.restrict_apply_univ,Measure.real,smul_eq_mul] at h
  exact sub_eq_self.mp (by simpa only [mul_div_assoc,μ,U,m,measureReal_def] using h)

-- On each side of a cut, bound the rate of all closed contacts crossing it.
private abbrev closed (ω : Config) (U : Block) := (toBonds U.sym2).filter (fun e => ω e = false)
private theorem cutRate (L : ℕ) {ω : Config} {U : Block} {b c : Site} (hu : cluster ω b = ↑U) (_hc : c ∈ U) :
    ∑ e ∈ closed ω U, bondRate L e * ((jset ω b c e).ncard : ℝ) ≤
    ∑ d ∈ bonds ω U, let A := blk (update ω d false) b; if c ∈ A then 0 else w L A (U \ A) := by
  have hs (e) : ↑((bonds ω U).filter (· ∈ jset ω b c e)) = jset ω b c e := by
    ext d; simp only [Finset.mem_coe,Finset.mem_filter,and_iff_right_iff_imp]
    intro hd; obtain ⟨x,y,h,hx,-⟩ := cut_ends hd.1; have hh := cluster_update_true_merge h hx (mem_cluster_self _ y)
    rw [update_idem,update_eq_self_iff.mpr hd.1.1.symm,hu] at hh
    exact Finset.mem_filter.mpr ⟨mem_toBonds.mpr (h.symm ▸ Finset.mk_mem_sym2_iff.mpr
      ⟨show x ∈ (U : Set Site) by rw [hh];exact Or.inl hx,show y ∈ (U : Set Site) by rw [hh];exact Or.inr (mem_cluster_self ..)⟩),hd.1.1⟩
  have he (e) : bondRate L e * ((jset ω b c e).ncard : ℝ) = ∑ d ∈ bonds ω U, if d ∈ jset ω b c e then bondRate L e else 0 := by
    rw [← Finset.sum_filter,Finset.sum_const,nsmul_eq_mul,mul_comm,← Set.ncard_coe_finset,hs]
  simp_rw [he];rw [Finset.sum_comm];refine Finset.sum_le_sum fun d _ => ?_
  let A := blk (update ω d false) b
  have ha : ↑A = cluster (update ω d false) b := blk_eq ((show (cluster ω b).Finite by rw [hu]; exact U.finite_toSet).subset (cluster_mono (update_le ω d) b))
  split
  · rename_i h; exact le_of_eq (Finset.sum_eq_zero fun e _ => ite_eq_right (fun hd => hd.1.2.2 (by rw [← ha];exact h)))
  have hh := sum_bonds_between_le L (A : Set Site) (↑(U \ A) : Set Site) (by rw [Finset.coe_sdiff];exact Set.disjoint_left.mpr fun _ h h' => h'.2 h)
  have ht : mergeRate L A (↑(U \ A) : Set Site) ≠ ⊤ := ne_top_of_le_ne_top (by simp) (mergeRate_le_encard L _ _)
  change _ ≤ (mergeRate L A (↑(U \ A) : Set Site)).toReal
  rw [← ENNReal.ofReal_le_iff_le_toReal ht,ENNReal.ofReal_sum_of_nonneg (fun e _ => by split; exact bondRate_nonneg ..; exact le_rfl)]
  refine le_trans ?_ hh; refine le_trans ?_ (sum_le_tsum (closed ω U))
  refine Finset.sum_le_sum fun e he => ?_;split
  · rename_i h; obtain ⟨u,hu',v,hv',huA,hvA⟩ := h.2
    have hv : v ∈ U := Finset.mem_sym2_iff.mp (mem_toBonds.mp (Finset.mem_filter.mp he).1) v hv'
    rw [← ha] at huA hvA
    exact le_of_eq (ite_eq_left ⟨u,hu',v,hv',huA,Finset.mem_sdiff.mpr ⟨hv,hvA⟩⟩).symm
  simp
private theorem internal_le (hb : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ)
    (hl : ∀ (ω : Config) (b c : Site) (e : Bond), c ∈ cluster ω b → ω e = false → (∀ u ∈ e.val, u ∈ cluster ω b) →
      |φ (pivotalDist (update ω e true) b c) - φ (pivotalDist ω b c)| ≤ (clockDiscreteLip φ).toReal * (jset ω b c e).ncard)
    (ω : Config) (hw : (cluster ω 0).Finite) : ‖intV L β φ ω‖ ≤ (clockDiscreteLip φ).toReal * cover L β φ ω := by
  let U := blk ω 0; have hu : ↑U = cluster ω 0 := blk_eq hw
  rw [intV,insideV,norm_div,Real.norm_of_nonneg (Nat.cast_nonneg _),cover,avgRow,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  simp only [Finset.mul_sum,score,ite_true]; rw [Finset.sum_comm,Finset.sum_comm (s := bonds ω U)]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun b hb' => ?_); rw [Finset.sum_comm,Finset.sum_comm (s := bonds ω U)]
  refine (norm_sum_le ..).trans (Finset.sum_le_sum fun c hc => ?_)
  have h : cluster ω b = ↑U := (cluster_eq_of_mem (show b ∈ cluster ω 0 by rw [← hu];exact hb')).trans hu.symm
  let m := mass L β U b c; let l := (clockDiscreteLip φ).toReal
  have hm : 0 ≤ m := mpos hb ..; have hp : 0 ≤ l := ENNReal.toReal_nonneg
  refine (norm_sum_le ..).trans (le_trans ?_ (le_trans (mul_le_mul_of_nonneg_left (cutRate L h hc) (mul_nonneg hp hm)) ?_))
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun e he => ?_; obtain ⟨he₁,he₂⟩ := Finset.mem_filter.mp he
    have hh := hl ω b c e (by rw [h]; exact hc) he₂ (by rw [h];exact Finset.mem_sym2_iff.mp (mem_toBonds.mp he₁))
    rw [norm_mul,norm_mul,Real.norm_of_nonneg (bondRate_nonneg ..),Real.norm_of_nonneg hm]
    exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hh hm) (bondRate_nonneg L e)).trans_eq (by unfold m l U;ring)
  · rw [Finset.mul_sum]; refine Finset.sum_le_sum fun d _ => ?_; dsimp only [m,l,U]; split <;> exact le_of_eq (by ring)
private theorem intMeas (L : ℕ) (β : ℝ≥0) (φ : ℕ → ℝ) : Measurable (intV L β φ) := by
  suffices h : Measurable (fun p : Config × Block => insideV L β φ p.1 p.2) from h.comp (f := fun ω => (ω,blk ω 0)) (measurable_id.prodMk (blk_meas 0))
  apply measurable_from_prod_countable_left;intro U
  simp only [insideV,Finset.sum_filter]
  refine (Finset.measurable_fun_sum _ fun e _ => Measurable.ite ((measurable_pi_apply (X := fun _ : Bond => Bool) e) (measurableSet_singleton false)) ?_ measurable_const).div_const _
  exact (Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun c _ =>
    (((measurable_phi_pivotalDist φ b c).comp (measurable_update_const e true)).sub (measurable_phi_pivotalDist φ b c)).const_mul _).const_mul _

-- Summing over both ordered contact sites recovers the pair deficit.
private theorem contract (L : ℕ) (β : ℝ≥0) (A B : Block) (j : ℕ+) :
    (∑' x : Site, ∑' y : Site, attachWeight L A x * attachWeight L B y * offDeficit L β (A ∪ B) 1 j x y) =
      ∑ b ∈ A, ∑ c ∈ B, g L β j (A ∪ B) b c := by
  let U := A ∪ B; let f := offDeficit L β U 1 j
  have hz (x y) (h : x ∈ U ∨ y ∈ U) : f x y = 0 := by
    rcases h with h|h
    · simp [f,offDeficit,offMoment_of_mem L β h (by decide : 1 ≠ 0),clusterOff_of_mem h]
    · simp [f,offDeficit,offMoment_of_mem L β h j.ne_zero,clusterOff_of_mem h,j.ne_zero]
  have hr (V : Block) (p : Site → ℝ) (h : ∀ x, attachWeight L V x = 0 → p x = 0) (h' : ∀ x ∈ U, p x = 0) :
      (∑' x, p x) = ∑ x ∈ sites L U V, p x := by
    erw [Auxiliary1049.sites_tsum L U V p h,tsum_subtype {x | x ∉ U} p];exact tsum_congr fun x => by by_cases hx : x ∈ U <;> simp [hx,h']
  have hw (V : Block) (a : Site) (ha : a ∈ V) (x) (h : attachWeight L V x = 0) : interaction L (x-a) = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Bridge.interaction_nonneg ..)).mp h _ ha
  have he (a) (ha : a ∈ A) (c) (hc : c ∈ B) : g L β j U a c =
      ∑ x ∈ sites L U A, ∑ y ∈ sites L U B, interaction L (x-a) * interaction L (y-c) * f x y := by
    rw [Auxiliary1049.sites_tsum L U A _ (by intro x hx; simp [hw A a ha x hx])]
    refine tsum_congr fun x => ?_; rw [Auxiliary1049.sites_tsum L U B _ (by intro y hy; simp [hw B c hc y hy])];rfl
  change (∑' x, ∑' y, attachWeight L A x * attachWeight L B y * f x y) = ∑ b ∈ A, ∑ c ∈ B, g L β j U b c
  rw [hr A _ (by intro x hx;simp [hx]) (by intro x hx;simp [fun y => hz x y (.inl hx)])]
  have h (x) := hr B (fun y => attachWeight L A x * attachWeight L B y * f x y) (by intro y hy;simp [hy]) (by intro y hy;simp [hz x y (.inr hy)])
  simp_rw [h];simp +contextual only [he,attachWeight,Finset.sum_mul,Finset.mul_sum]
  simp_rw [Finset.sum_comm (s := B) (t := A), Finset.sum_comm (s := sites L U B) (t := A), Finset.sum_comm (s := sites L U A) (t := A),
    Finset.sum_comm (s := sites L U B) (t := B), Finset.sum_comm (s := sites L U A) (t := B)]

private def markV (L : ℕ) (β : ℝ≥0) (A B : Set Site) :=
  let md (j : ℕ+) := ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β j F) B) A)
  (ENNReal.ofReal (normalizedVolume L β A) + ENNReal.ofReal (normalizedVolume L β B)) * md 1 + md 2
private def termV (L : ℕ) (β : ℝ≥0) (A B : Set Site) :=
  mergeRate L A B ^ 2 * ENNReal.ofReal ((flowG L β * chiReal L β) ^ 2) * (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * markV L β A B
private theorem groupV (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {A B : Block} (ha : A.Nonempty) (hc : B.Nonempty) (hd : Disjoint A B) :
    mergeRate L A B * ENNReal.ofReal (cross L β A B) = ENNReal.ofReal (zetaReal L β) * termV L β A B := by
  have hG := Auxiliary243.flowG_pos hL hb
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hA : 0 < sz A := by exact_mod_cast ha.card_pos
  have hB : 0 < sz B := by exact_mod_cast hc.card_pos
  let C := (flowG L β * chiReal L β)^2 * sz A * sz B; have hp : 0 < C := by unfold C;positivity
  have he j : clockPairDeficit L β j A B = (∑ a ∈ A, ∑ c ∈ B, g L β j (A ∪ B) a c) / (C * zetaReal L β ^ ((j:ℕ)-1)) := by rw [clockPairDeficit,contract]
  have hn (j) : 0 ≤ clockPairDeficit L β j A B := by
    rw [he];exact div_nonneg (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => gp hb ..) (by positivity)
  have H : (∑ b ∈ A, ∑ c ∈ B, mass L β (A ∪ B) b c) =
      zetaReal L β * C * ((sz A / zetaReal L β + sz B / zetaReal L β) * clockPairDeficit L β 1 A B + clockPairDeficit L β 2 A B) := by
    simp only [mass,Finset.sum_add_distrib,← Finset.mul_sum,he,show sz (A ∪ B) = sz A + sz B by simp [sz,Finset.card_union_of_disjoint hd]]
    norm_num; field_simp
  have hw : mergeRate L A B ≠ ⊤ := ne_top_of_le_ne_top (by simp) (mergeRate_le_encard L A B)
  rw [cross,w,ENNReal.ofReal_mul ENNReal.toReal_nonneg,ENNReal.ofReal_toReal hw,H,ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_add (mul_nonneg (by positivity) (hn 1)) (hn 2),ENNReal.ofReal_mul (show 0 ≤ sz A / zetaReal L β + sz B / zetaReal L β by positivity),ENNReal.ofReal_add (by positivity) (by positivity)]
  simp only [termV,markV,finLift_coe,normalizedVolume,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,ENNReal.toReal_natCast,C,sz]
  rw [ENNReal.ofReal_mul hz.le,ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_natCast,ENNReal.ofReal_natCast]; ring

private def pairRow (L : ℕ) (β : ℝ≥0) (ω : Config) (A : Set Site) :=
  ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, termV L β A B
private theorem pairPoint (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ) (ω : Config) (hw : ∀ x, (cluster ω x).Finite) :
    0 ≤ incV true L β φ ω ∧ ENNReal.ofReal (incV true L β φ ω) =
    ENNReal.ofReal (zetaReal L β) * (pairRow L β ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞)) := by
  let U := blk ω 0; have hu : ↑U = cluster ω 0 := blk_eq (hw 0)
  have hn : U.Nonempty := ⟨0,by rw [← Finset.mem_coe,hu];exact mem_cluster_self ..⟩
  have hp : 0 < sz U := by exact_mod_cast hn.card_pos
  let f (x : Site) := attachWeight L U x * cross L β U (blk ω x)
  have hf x : 0 ≤ f x := mul_nonneg (attachWeight_nonneg ..) (mul_nonneg ENNReal.toReal_nonneg
    (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mpos hb ..))
  have he : incV true L β φ ω = (∑ x ∈ sites L U U, f x) / sz U := by
    rw [inc_eq true hu.symm hw];simp only [ite_true,zero_sub,← neg_div,outside,← Finset.sum_neg_distrib]
    congr 1; refine Finset.sum_congr rfl fun x _ => ?_
    rw [← blk_eq (hw x)];simp [changeV,finLift_coe,f,attachWeight,Finset.sum_mul]
  rw [he]; refine ⟨div_nonneg (Finset.sum_nonneg fun x _ => hf x) hp.le,?_⟩
  rw [ENNReal.ofReal_div_of_pos hp,← mul_div_assoc,← hu,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,sz,ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun x _ => hf x)]
  congr 1
  let H (B : Set Site) (x : Site) := ENNReal.ofReal (attachWeight L U x * finLift (cross L β U) B)
  have H' : (∑ x ∈ sites L U U, ENNReal.ofReal (f x)) = ∑' x, if x ∉ (U : Set Site) then H (cluster ω x) x else 0 := by
    rw [Auxiliary1049.sites_tsum L U U _ (by intro x hx; simp [f,hx])]
    refine (tsum_subtype {x | x ∉ U} (fun x => ENNReal.ofReal (f x))).trans (tsum_congr fun x => ?_)
    rw [← blk_eq (hw x)];simp [Set.indicator_apply,H,f,finLift_coe]
  refine H'.trans (Eq.trans ?_ ((tsum_group_clusters ω U ⟨0,hu.symm⟩ H).trans ?_))
  · exact tsum_congr fun x => by by_cases h : x ∈ (U : Set Site) <;> simp only [h,not_true_eq_false,not_false_eq_true,ite_true,ite_false]
  rw [pairRow,← ENNReal.tsum_mul_left]
  refine tsum_congr fun B => ?_; obtain ⟨x,hx⟩ := B.property.1
  let V := blk ω x; have hv : ↑V = B.val := (blk_eq (hw x)).trans hx
  have hV : V.Nonempty := ⟨x,by rw [← Finset.mem_coe,blk_eq (hw x)];exact mem_cluster_self ..⟩
  have hd : Disjoint U V := by
    rw [← Finset.disjoint_coe,hu,hv,← hx]; exact cluster_disjoint_of_ne (fun h => B.property.2 (hx.symm.trans (h.symm.trans hu.symm)))
  rw [← hv,← groupV hL hb hn hV hd,Auxiliary49.mergeRate_finite_left,← ENNReal.tsum_mul_right]
  erw [tsum_subtype (V : Set Site) (fun x => ENNReal.ofReal (attachWeight L U x) * ENNReal.ofReal (cross L β U V))]
  exact tsum_congr fun y => by simp [Set.indicator_apply,H,finLift_coe,ENNReal.ofReal_mul (attachWeight_nonneg ..)]

private def pairV (L : ℕ) (β : ℝ≥0) := rootBracket L β (fun ω A =>
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B *
      (mergeRate L A B / ENNReal.ofReal (gx L β) * markV L β A B)) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
private theorem intBound (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ) (hφ : BddAbove (range fun N => |φ N|))
    (hl : ∀ (ω : Config) (b c : Site) (e : Bond), c ∈ cluster ω b → ω e = false → (∀ u ∈ e.val, u ∈ cluster ω b) →
      |φ (pivotalDist (update ω e true) b c) - φ (pivotalDist ω b c)| ≤ (clockDiscreteLip φ).toReal * (jset ω b c e).ncard) :
    pairV L β < ⊤ ∧ Integrable (intV L β φ) (percolationMeasure L β) ∧
    |∫ ω, intV L β φ ω ∂percolationMeasure L β| ≤ clockScale L β * (clockDiscreteLip φ).toReal * flowG L β ^ 3 * chiReal L β ^ 4 * zetaReal L β * (pairV L β).toReal := by
  obtain ⟨hi,hc,he⟩ := swappedV true hL hp hb φ hφ
  simp only [ite_true] at hc he
  let μ := percolationMeasure L β; let R := rootBracket L β (pairRow L β)
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hn : 0 ≤ᵐ[μ] incV true L β φ := (Auxiliary45.ae_all_clusters_finite hb).mono fun ω hw => (pairPoint hL hb φ ω hw).1
  have hv : (∫⁻ ω, ENNReal.ofReal (incV true L β φ ω) ∂μ) = ENNReal.ofReal (zetaReal L β) * R := by
    unfold R rootBracket;rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_congr_ae ((Auxiliary45.ae_all_clusters_finite hb).mono fun ω hw => (pairPoint hL hb φ ω hw).2)
  have ht : R < ⊤ := by
    have h := (hasFiniteIntegral_iff_ofReal hn).mp hi.hasFiniteIntegral; rw [hv] at h
    by_contra! h';rw [top_le_iff.mp h',ENNReal.mul_top (ENNReal.ofReal_pos.mpr hz).ne'] at h; exact (lt_irrefl _) h
  have hi' : ∀ᵐ ω ∂μ, ‖intV L β φ ω‖ ≤ (clockDiscreteLip φ).toReal * cover L β φ ω :=
    (Auxiliary45.ae_all_clusters_finite hb).mono fun ω hw => internal_le hb φ hl ω (hw 0)
  have hd := hc.const_mul (clockDiscreteLip φ).toReal
  obtain ⟨hf,hq⟩ := pair_identity hL hp hb (markV L β)
  refine ⟨hf ht,hd.mono' (intMeas ..).aestronglyMeasurable hi',?_⟩
  have h := norm_integral_le_of_norm_le hd hi'
  have ha := switchingFactor_pos hL hp
  rw [integral_const_mul,← inv_mul_cancel_left₀ ha.ne' (∫ ω, cover L β φ ω ∂μ),← he,
    integral_eq_lintegral_of_nonneg_ae hn hi.1,hv,ENNReal.toReal_mul,ENNReal.toReal_ofReal hz.le] at h
  change (switchingFactor L β)⁻¹ * R.toReal = clockScale L β * flowG L β ^ 3 * chiReal L β ^ 4 * (pairV L β).toReal at hq
  exact h.trans_eq (by linear_combination (clockDiscreteLip φ).toReal * zetaReal L β * hq)

private theorem volumeSource (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {φ : ℕ → ℝ} {C : ℝ} (hc : 0 ≤ C) (hf : ∀ n, |φ n| ≤ C) :
    Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * φ p.1) (F18.sourceLaw L β) ∧
    Integrable (obs (Auxiliary1049.sourceWeight L true β) φ) (percolationMeasure L β) ∧
    cycleUnitU L β 3 * zetaReal L β * clockVolumeSource L β φ =
      ∫ ω, obs (Auxiliary1049.sourceWeight L true β) φ ω ∂percolationMeasure L β := by
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hh := Auxiliary1049.sourceTests hL hb le_rfl hp true hc hf
  have h (p : ℕ × ℕ × Site) : (p.2.1 : ℝ) / zetaReal L β * φ p.1 =
      (zetaReal L β)⁻¹ * (Auxiliary1049.sourceTest true p * φ p.1) := by simp [Auxiliary1049.sourceTest,div_eq_mul_inv];ring
  simp_rw [clockVolumeSource,h]
  refine ⟨hh.1.const_mul _,obsInt hb (by have := mp L β 1; have := mp L β 2;positivity) hc
    (fun U _ a c => (Auxiliary1049.sourceWeight_reg hL hb true U a c).2 β le_rfl) (j := 0) (by simpa using hf),?_⟩
  change cycleUnitU L β 3 * zetaReal L β * (∫ p, (p.2.1 : ℝ) / zetaReal L β * φ p.1 ∂F18.sourceLaw L β) = _
  simp_rw [h];rw [integral_const_mul,mul_assoc,mul_inv_cancel_left₀ hz.ne'];exact hh.2
private theorem stepB {φ : ℕ → ℝ} {C : ℝ} (hf : ∀ n, |φ n| ≤ C) (n : ℕ) :
    |clockGeneratorTest φ n| ≤ (3*C) * (n : ℝ) ^ 1 := by
  have hs : |∑ j ∈ Finset.range n, φ j| ≤ (n : ℝ) * C := by
    refine (Finset.abs_sum_le_sum_abs ..).trans ?_;simpa using Finset.sum_le_sum (s := Finset.range n) (fun i _ => hf i)
  refine (abs_add_le ..).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_of_pos (by norm_num : (0:ℝ) < 2),pow_one]
  linarith only [hs,mul_le_mul_of_nonneg_left (hf n) (Nat.cast_nonneg n : (0:ℝ) ≤ n)]

-- Cancel the conditional mean after switching, before taking absolute values.
private theorem exchangeV (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ)
    (hφ : BddAbove (range fun N => |φ N|)) (hd : Integrable (obs (dm L β) φ) (percolationMeasure L β))
    (ht : Integrable (obs (mass L β) (clockGeneratorTest φ)) (percolationMeasure L β)) :
    let a := switchingFactor L β
    let step := obs (mass L β) (clockGeneratorTest φ)
    let R := (3 * gx L β) • obs (mass L β) φ + a • step + gy L β • obs (g L β 1) φ +
      obs (Auxiliary1049.sourceWeight L true β) φ + (obs (rem L β) φ + intV L β φ)
    Integrable R (percolationMeasure L β) →
      (∫ ω, (obs (dm L β) φ + a • jumps (obs (mass L β) φ)) ω ∂percolationMeasure L β) =
        ∫ ω, R ω ∂percolationMeasure L β := by
  intro a step R hr
  obtain ⟨hin,hj,hs⟩ := swappedV false hL hp hb φ hφ
  simp only [Bool.false_eq_true,ite_false] at hj hs
  let B := obs (dm L β) φ + a • step
  have hi := hd.add (ht.smul a)
  have hz := zeroMean hL hb φ (B + incV false L β φ - R) ((hi.add hin).sub hr) (by
    intro ω U hu
    simp only [B,R,Pi.sub_apply,Pi.add_apply,Pi.smul_apply,smul_eq_mul,combineV hL hb φ ω U hu,step];ring)
  rw [integral_sub' (hi.add hin) hr,integral_add' hi hin,hs,← integral_const_mul,← integral_add hi (hj.const_mul a)] at hz
  refine (integral_congr_ae ?_).trans (sub_eq_zero.mp hz)
  filter_upwards with ω
  simp only [a,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul];ring

private theorem assemble (hL : 1 ≤ L) (hp : 0 < β) (hb : (β : ℝ≥0∞) < criticalIntensity L) (φ : ℕ → ℝ)
    (hφ : BddAbove (range fun N => |φ N|)) (hi : Integrable φ (clockMuH L β)) (hj : Integrable (intV L β φ) (percolationMeasure L β)) :
    let H := ∫ N, φ N ∂clockMuH L β
    let V (b : ℝ) := ∫ N, φ N ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)
    let S := ∫ N, clockGeneratorTest φ N ∂(clockMuZH L β + clockMuK L β)
    let R := (∫ ω, obs (rem L β) φ ω ∂percolationMeasure L β) + ∫ ω, intV L β φ ω ∂percolationMeasure L β
    Integrable φ (clockMuZH L β + clockMuK L β) ∧ Integrable (clockGeneratorTest φ) (clockMuZH L β + clockMuK L β) ∧
    Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * φ p.1) (F18.sourceLaw L β) ∧
    HasDerivAt V (3 * flowG L β * chiReal L β * V β + switchingFactor L β * S +
      gy L β * H + cycleUnitU L β 3 * zetaReal L β * clockVolumeSource L β φ + R) (β : ℝ) := by
  intro H V S R
  let C := ⨆ n, |φ n|; have hf (n) : |φ n| ≤ C := le_ciSup hφ _
  have hc := (abs_nonneg _).trans (hf 0)
  have hf' : ∀ n, |φ n| ≤ C * (n : ℝ)^0 := by simpa using hf
  obtain ⟨hv,iv,ev⟩ := rawTest hL hb hc hf'
  obtain ⟨ht,it,et⟩ := rawTest hL hb (by positivity) (stepB hf)
  obtain ⟨hs,is,es⟩ := volumeSource hL hp hb hc hf
  obtain ⟨ih,eh⟩ := signed_average hb hi
  obtain ⟨hd,der⟩ := volumeDer hL hp hb hc hf'
  have ir := (remainder hL hb hφ).1
  have i₁ := iv.smul (3 * gx L β); have i₂ := it.smul (switchingFactor L β); have i₃ := ih.smul (gy L β)
  have h := exchangeV hL hp hb φ hφ hd it ((((i₁.add i₂).add i₃).add is).add (ir.add hj))
  refine ⟨hv,ht,hs,der.congr_deriv ?_⟩
  rw [h]; unfold V S H R
  erw [integral_add' (((i₁.add i₂).add i₃).add is) (ir.add hj), integral_add' ((i₁.add i₂).add i₃) is,
    integral_add' (i₁.add i₂) i₃,integral_add' i₁ i₂,integral_add' ir hj]
  simp only [Pi.smul_apply,smul_eq_mul,integral_const_mul,Real.toNNReal_coe,ev,et,es,eh,gx]
  ring

end
end Auxiliary1316

open Auxiliary1316
-- The fixed-seed premise supplies H integrability. The internal premise gives
-- the pivotal loss and finite Lipschitz constant. The scalar seed estimate
-- is replaced by the ordered volume calculation, and conditioning is applied

set_option linter.unusedVariables false in
/-- The raw volume law adds the seed and second exterior root marks. -/
theorem clock_generator_raw_volume_equation_of_inputs
    (h_clock_generator_seed_merger_terms : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)),
    open Classical in
    let opposite (ω : Bond → Bool) (A : Set Site) :=
      finLift (fun F =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, finLift (fun C =>
          ∑ b ∈ F, ∑ c ∈ C, ∑ e ∈ (TreeWitnesses.toBonds (F ∪ C).sym2).filter (fun e =>
            ω e = false ∧ ∃ u ∈ F, ∃ v ∈ C, e.val = s(u, v)),
            bondRate L e * clockDeficit L β (F ∪ C) 1 1 b c *
              φ (pivotalDist (Function.update ω e true) b c)) B.val) A
    let same (ω : Bond → Bool) (A : Set Site) :=
      finLift (fun F =>
        ∑ b ∈ F, ∑ c ∈ F, φ (pivotalDist ω b c) *
          (∫ η, ∑' C : clustersOff F η, (mergeRate L F C).toReal *
            finLift (fun C' => clockDeficit L β F 1 1 b c -
              clockDeficit L β (F ∪ C') 1 1 b c) C ∂percolationMeasure L β)) A
    let sameBound := clusterAverageReal L β (finLift fun F =>
      ∑ b ∈ F, ∑ c ∈ F, F18.mergerError L β F
        (fun C => F18.deficitChange L β F C 1 b c))
    let w (f : (Bond → Bool) → Set Site → ℝ) (ω : Bond → Bool) :=
      f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal
    Integrable (w opposite) (percolationMeasure L β) ∧
    Integrable (w same) (percolationMeasure L β) ∧
    Integrable (fun N : ℕ => (N : ℝ) * φ N) (clockMuH L β) ∧
    rootBracketReal L β opposite =
      switchingFactor L β * (∫ N, (N : ℝ) * φ N ∂clockMuH L β) ∧
    |-rootBracketReal L β same| ≤ (⨆ N, |φ N|) * sameBound)
    (h_clock_generator_fixed_seed_exterior_derivative : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)),
    let mixed (b : ℝ≥0) := F18.seedClockSum L β fun F _ x y N =>
      ENNReal.ofReal (clockDeficit L b F 1 1 x y) • Measure.dirac N
    let rootBound := clusterAverageReal L β (finLift fun F =>
      let f := fun A y => clockSigmaOne L β F A * momentDeletionIncrement L β F A 1 y
      ∑ b ∈ F, ∑ c ∈ F, F18.rootErrors L β F b c f f)
    let gaps (N : ℕ) := ∑ j ∈ Finset.range N, φ j
    Integrable φ (clockMuH L β) ∧ Integrable gaps (clockMuH L β) ∧
    Integrable (fun p : ℕ × ℕ × Site => φ p.1) (F18.sourceLaw L β) ∧
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → Integrable φ (mixed b)) ∧
    ∃ R : ℝ,
      HasDerivWithinAt (fun b : ℝ => ∫ N, φ N ∂mixed b.toNNReal)
        (cycleUnitU L β 3 * clockCycleSource L β φ +
          2 * flowG L β * chiReal L β * (∫ N, φ N ∂clockMuH L β) +
          2 * switchingFactor L β * (∫ N, gaps N ∂clockMuH L β) + R)
        (Set.Ici 0) (β : ℝ) ∧
      |R| ≤ (⨆ N, |φ N|) * rootBound)
    (h_clock_generator_internal_bond_bound : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)),
    open Classical in
    let joined (ω : Bond → Bool) (b c : Site) (e : Bond) : Set Bond :=
      {d ∈ pivotalBonds ω b c |
        ∃ u ∈ e.val, ∃ v ∈ e.val,
          u ∈ cluster (Function.update ω d false) b ∧
          v ∉ cluster (Function.update ω d false) b}
    let internal (ω : Bond → Bool) (A : Set Site) := finLift (fun F =>
      ∑ e ∈ (TreeWitnesses.toBonds F.sym2).filter (fun e => ω e = false),
        bondRate L e * ∑ b ∈ F, ∑ c ∈ F, clockDeficit L β F 1 1 b c *
          (φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c))) A
    let G := flowG L β
    let χ := chiReal L β
    let pair (f : Set Site → Set Site → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
        ENNReal.ofReal (G * χ ^ 2)
    let Y (A B : Set Site) := mergeRate L A B / ENNReal.ofReal (G * χ)
    let Md (A B : Set Site) :=
      ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β 1 F) B) A)
    let p := pair (fun A B => Y A B * Md A B)
    let raw := rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        mergeRate L A B ^ 2 * ENNReal.ofReal ((G * χ) ^ 2) *
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * Md A B)
    (∀ (ω : Bond → Bool) (b c : Site) (e : Bond), c ∈ cluster ω b →
      ω e = false → (∀ u ∈ e.val, u ∈ cluster ω b) →
      pivotalDist ω b c =
        pivotalDist (Function.update ω e true) b c + (joined ω b c e).ncard ∧
      |φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)| ≤
        (clockDiscreteLip φ).toReal * (joined ω b c e).ncard) ∧
    Integrable (fun ω => internal ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) ∧
    clockDiscreteLip φ < ⊤ ∧ raw < ⊤ ∧ p < ⊤ ∧
    (switchingFactor L β)⁻¹ * raw.toReal = clockScale L β * G ^ 3 * χ ^ 4 * p.toReal ∧
    |rootBracketReal L β internal| ≤
      clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * p.toReal)
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) :
    let H (b : ℝ) := ∫ N, φ N ∂clockMuH L b.toNNReal
    let M (b : ℝ) := ∫ N, φ N ∂(clockMuZH L b.toNNReal + clockMuK L b.toNNReal)
    let Mstep (b : ℝ≥0) := ∫ N, clockGeneratorTest φ N ∂(clockMuZH L b + clockMuK L b)
    let Mrhs (b : ℝ≥0) :=
      3 * flowG L b * chiReal L b * M b + switchingFactor L b * Mstep b +
        flowG L b * (volumeMoment L b 2).toReal * (1 + vRate L b / 3) * H b +
        cycleUnitU L b 3 * zetaReal L b * clockVolumeSource L b φ
    let G := flowG L β
    let χ := chiReal L β
    let ζ := zetaReal L β
    let pair (f : Set Site → Set Site → ℝ≥0∞) :=
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * f A B) /
        ENNReal.ofReal (G * χ ^ 2)
    let Y (A B : Set Site) := mergeRate L A B / ENNReal.ofReal (G * χ)
    let Md (j : ℕ+) (A B : Set Site) :=
      ENNReal.ofReal (finLift (fun F => finLift (clockPairDeficit L β j F) B) A)
    let Z (A : Set Site) := ENNReal.ofReal (normalizedVolume L β A)
    let pairM := pair (fun A B => Y A B * ((Z A + Z B) * Md 1 A B + Md 2 A B))
    Integrable φ (clockMuH L β) ∧
    Integrable φ (clockMuZH L β + clockMuK L β) ∧
    Integrable (clockGeneratorTest φ) (clockMuZH L β + clockMuK L β) ∧
    Integrable (fun p : ℕ × ℕ × Site => (p.2.1 : ℝ) / zetaReal L β * φ p.1)
      (F18.sourceLaw L β) ∧
    DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
    clockDiscreteLip φ < ⊤ ∧ pairM < ⊤ ∧
    ∃ RM : ℝ,
      HasDerivWithinAt M (Mrhs β + RM) (Set.Ici 0) (β : ℝ) ∧
      |RM| ≤ (⨆ N, |φ N|) * clockRhoM L β +
        clockScale L β * (clockDiscreteLip φ).toReal * G ^ 3 * χ ^ 4 * ζ * pairM.toReal := by
  intro H M Mstep Mrhs G χ ζ pair Y Md Z pairM
  have hi := (h_clock_generator_fixed_seed_exterior_derivative L hL β hβ0 hβ φ hφ).1
  have hI := h_clock_generator_internal_bond_bound L hL β hβ0 hβ φ hφ
  obtain ⟨hf,hj,hb⟩ := intBound hL hβ0 hβ φ hφ (fun ω b c e hc he hu => (hI.1 ω b c e hc he hu).2)
  obtain ⟨hv,ht,hs,hd⟩ := assemble hL hβ0 hβ φ hφ hi hj
  have hlog : DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) := by
    have h : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
    exact ((Auxiliary929.analytic_flowV L _ ⟨NNReal.coe_pos.mpr hβ0,h⟩).differentiableAt).log (flowV_pos h).ne'
  refine ⟨hi,hv,ht,hs,hlog,hI.2.2.1,hf,
    (∫ ω, Auxiliary633.obs (rem L β) φ ω ∂percolationMeasure L β) + ∫ ω, intV L β φ ω ∂percolationMeasure L β,?_,?_⟩
  · unfold Mrhs H; rw [Real.toNNReal_coe]; exact hd.hasDerivWithinAt
  · exact (abs_add_le ..).trans (add_le_add (remainder hL hβ hφ).2 hb)

end Z6
