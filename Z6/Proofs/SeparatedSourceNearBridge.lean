module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
import all Z6.Proofs.SeparatedTripleLatticeVolume
import all Z6.Proofs.SeparatedTripleLatticeVolumeAux
import all Z6.Proofs.TripleGeneratorFreeBoxLimit
import all Z6.Proofs.TripleGeneratorFreeBoxLimitAux
import all Z6.Proofs.CycleLongStretchSmallPieceMassAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux4
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Spatial.PivotalPathSwitchingAux
import all Z6.Proofs.SeparatedSourceNearBridgeAux
import all Z6.Proofs.MarkedContactTestBound
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux

/-! # Near-bridge and short-stretch bounds for the separated source -/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1010

open Auxiliary839 (Site Config ClockPair cap late joint moved marks weight testedSource)
open Auxiliary2965 (size)
open Auxiliary888 (Tuple dropBond label_component mem_cluster_meas cluster_ne_meas)

private noncomputable abbrev whole (L : ℕ) (M : ℝ) (A B : Set Site) :=
  cap M A * cap M B * mergeRate L A B ^ 3

private theorem cube (L : ℕ) (A B : Set Site) :
    (∑' u : Fin 3 → A, raw L B (fun i => (u i).1)) = mergeRate L A B ^ 3 :=
  Auxiliary243.tsum_pi_prod (fun (a : A) (b : B) => ENNReal.ofReal (interaction L (b.1 - a.1))) 3

private theorem near_point (L : ℕ) (M : ℝ) (m : ℕ) (p : ClockPair) (B : Finset Site)
    (hB : cluster (late p) 0 = (B : Set Site)) :
    (∑' u : Tuple, post L M (fun σ x y => pivotalDist σ x y < m) B u (late p)) ≤
      (m : ℝ≥0∞) * row p (fun B A => whole L M A B) := by
  let σ := late p
  let T : Test := fun σ x y => pivotalDist σ x y < m
  let F (A : Set Site) (u : Tuple) := (m : ℝ≥0∞) * (cap M A * cap M B * raw L B u / size B)
  rw [row_eq, Auxiliary888.row]
  rw [hB]
  trans ∑' u : Tuple, ∑' A : Auxiliary888.others σ B, if ∀ i, u i ∈ A.1 then F A u else 0
  · refine tsum_le_tsum fun u => (post_le L M T B u σ).trans ?_
    rw [Auxiliary888.tsum_choose_tuple σ B ⟨0,hB⟩ u (fun A => F A u)]
    by_cases h : valid B u σ
    case neg => rw [ite_eq_right h]; exact bot_le
    rw [ite_eq_left h]
    split
    case isFalse hn => exact (hn h.2).elim
    have hu := (mem_cluster_comm _ _ _).mp (h.2.2 2)
    obtain ⟨q,hq⟩ := (Auxiliary374.reach_iff.mpr hu).exists_isPath
    let Q := {e ∈ pivotalBonds σ (u 2) (u 0) | (Auxiliary888.rankSet q e).ncard ≤ m}
    have hsub : bridges T u σ ⊆ Q := by
      rintro e ⟨he,t,_,s,hs,hT,heq⟩
      exact ⟨he,(near_rank he (by rw [heq]; exact Sym2.mem_mk_right ..) q hq hs).trans hT⟩
    have hfin : Q.Finite := (pivotalBonds_finite hu).subset fun _ he => he.1
    apply mul_le_mul_of_nonneg_right _ bot_le
    apply le_trans (ENat.toENNReal_le.mpr (Set.encard_le_encard hsub))
    rw [hfin.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card Q hfin, ENat.toENNReal_coe]
    exact_mod_cast Auxiliary888.rank_small_count hu q m
  · rw [tsum_comm, div_eq_mul_inv, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
    refine le_of_eq (tsum_congr fun A => ?_)
    rw [← Auxiliary888.tuple_tsum A.1 (F A), whole, ← cube]
    simp only [F, div_eq_mul_inv, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

private theorem near_integral {L : ℕ} {y b : ℝ≥0} (hy : y ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (M : ℝ) (m : ℕ) :
    (∫⁻ p, ∑' B : Finset Site, ∑' u : Tuple,
      post L M (fun σ x y => pivotalDist σ x y < m) B u (late p) ∂joint L y b) ≤
      (m : ℝ≥0∞) * ∫⁻ p, row p (whole L M) ∂joint L y b := by
  simp_rw [row_eq]
  rw [Auxiliary888.reroot_pair_joint hy hb (fun _ => whole L M) (fun _ _ => aemeasurable_const)
    (by intro p z A B; unfold whole; rw [Auxiliary839.cap_shift, Auxiliary839.cap_shift,
      show mergeRate L (moved z A) (moved z B) = _ from Auxiliary45.mergeRate_shift L A B z]),
    ← lintegral_const_mul' _ _ (ENNReal.natCast_ne_top m)]
  apply lintegral_mono_ae
  filter_upwards [Auxiliary888.ae_finite_late hy hb] with p hp
  rw [tsum_eq_single (hp 0).toFinset, ← row_eq]
  · exact near_point L M m p _ (hp 0).coe_toFinset.symm
  intro B hB
  refine tsum_eq_zero_iff.mpr fun u => le_bot_iff.mp ((post_le _ _ _ _ _ _).trans ?_)
  exact le_of_eq (ite_eq_right (fun h => hB (Finset.coe_injective
    (h.1.symm.trans (hp 0).coe_toFinset.symm))))

private noncomputable abbrev missed (L : ℕ) (ω : Config) (A B : Set Site) :=
  size A * size B * (mergeRate L A B ^ 3 - marks A B (Auxiliary839.contacts L ω))

private theorem hh_meas {L : ℕ} {y b : ℝ≥0} (hy : y ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (M : ℝ) :
    AEMeasurable (fun p => row p (Auxiliary839.hhK L M p.1)) (joint L y b) := by
  have hf := Auxiliary888.ae_finite_late hy hb
  let F (A B : Set Site) (p : ClockPair) :=
    if B = A then 0 else Auxiliary839.hhK L M p.1 A B / size B
  have hm (x : Site) : AEMeasurable (fun p => F (cluster (late p) 0) (cluster (late p) x) p)
      (joint L y b) := by
    refine Auxiliary888.ae_cluster_elim 0 (hf.mono fun p hp => hp 0)
      (fun A p => F A (cluster (late p) x) p) fun A => ?_
    refine Auxiliary888.ae_cluster_elim x (hf.mono fun p hp => hp x) (F A) fun B => ?_
    unfold F
    split_ifs
    · exact aemeasurable_const
    exact (measurable_const.mul ((Auxiliary888.marks_meas L A B).comp measurable_fst)).aemeasurable.div_const _
  have hsum : AEMeasurable (fun p => ∑' x : Site,
      F (cluster (late p) 0) (cluster (late p) x) p) (joint L y b) := AEMeasurable.tsum hm
  refine (hsum.div
    (((Auxiliary888.size_meas 0).comp Auxiliary243.measurable_late).aemeasurable)).congr ?_
  filter_upwards [hf] with p hp
  refine congrArg (· / size (cluster (late p) 0)) ?_
  unfold F
  refine (Auxiliary45.tsum_cluster_partition_except (late p) (cluster (late p) 0)
    (fun B => Auxiliary839.hhK L M p.1 (cluster (late p) 0) B / size B)).trans ?_
  refine tsum_congr fun B => ENNReal.mul_div_cancel ?_ ?_
  · obtain ⟨x,hx⟩ := B.2.1; rw [← hx]; exact Auxiliary888.size_ne_zero _ _
  · obtain ⟨x,hx⟩ := B.2.1; rw [← hx]; exact Auxiliary888.size_ne_top (hp x)

private theorem whole_le {L : ℕ} {y b : ℝ≥0} (hy : y ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {M : ℝ} (hM : 0 < M) :
    (∫⁻ p, row p (whole L M) ∂joint L y b) ≤
      (∫⁻ p, row p (Auxiliary839.hhK L M p.1) ∂joint L y b) +
      ∫⁻ p, row p (missed L p.1) ∂joint L y b := by
  rw [← lintegral_add_left' (hh_meas hy hb M)]
  refine lintegral_mono fun p => ?_
  unfold row
  rw [← ENNReal.add_div, ← tsum_add]
  refine ENNReal.div_le_div_right (tsum_le_tsum fun B => ?_) _
  let A := cluster (late p) 0
  have h : marks A B (Auxiliary839.contacts L p.1) ≤ mergeRate L A B ^ 3 := by
    rw [← cube]
    exact tsum_le_tsum fun u => tsum_le_tsum fun v => by unfold Auxiliary839.contacts; split_ifs <;> simp
  unfold whole Auxiliary839.hhK missed
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right
    (mul_le_mul (Auxiliary888.cap_le_size hM A) (Auxiliary888.cap_le_size hM B) bot_le bot_le) bot_le))
  rw [← mul_add, add_tsub_cancel_of_le h]

private noncomputable abbrev errTest (i j : Fin 3) (k : ℕ) (R : ℝ) (σ : Config) (u : Tuple) (w : Site) :=
  if Auxiliary374.shortStretch σ (u j) w k R then (pivotalDist σ (u i) w : ℝ≥0∞) else 0

private noncomputable abbrev exteriorRow (L : ℕ) (i j : Fin 3) (k : ℕ) (R : ℝ) (B : Finset Site) (σ : Config) :=
  ∑' u : Tuple, ∑' w : Site,
    if u 0 ∉ B ∧ w ∈ cluster σ (u 0) ∧ (∀ i, u i ∈ cluster σ (u 0)) then
      (∏ i, ENNReal.ofReal (attachWeight L B (u i))) * errTest i j k R σ u w
    else 0

private theorem exterior_meas (L : ℕ) (i j : Fin 3) (k : ℕ) (R : ℝ) (B : Finset Site) :
    Measurable (exteriorRow L i j k R B) := by
  apply Measurable.tsum
  intro u
  apply Measurable.tsum
  intro w
  have hp : Measurable (fun σ : Config => (pivotalDist σ (u i) w : ℝ≥0∞)) :=
    (measurable_of_countable (f := fun n : ℕ => (n : ℝ≥0∞))).comp (Auxiliary107.pivotalDist_measurable (u i) w)
  have hg : MeasurableSet {σ : Config | ∀ i, u i ∈ cluster σ (u 0)} := by
    simpa only [← Set.ofPred_forall] using MeasurableSet.iInter
      (fun i : Fin 3 => mem_cluster_meas (u 0) (u i))
  exact (measurable_const.mul (hp.ite
    (Auxiliary374.measurableSet_shortStretch (u j) w k R) measurable_const)).ite
      ((MeasurableSet.const (u 0 ∉ B)).inter ((mem_cluster_meas (u 0) w).inter hg)) measurable_const

private theorem raw_eq (L : ℕ) (u : Tuple) (B : Finset Site) :
    raw L B u = ∏ i, ENNReal.ofReal (attachWeight L B (u i)) := by
  unfold raw weight
  rw [Auxiliary556.prod_tsum_weights (fun (i : Fin 3) (v : (B : Set Site)) =>
    ENNReal.ofReal (interaction L (v.1 - u i)))]
  apply Finset.prod_congr rfl
  intro i _
  rw [attachWeight, ENNReal.ofReal_sum_of_nonneg]
  · refine (tsum_congr fun v : (B : Set Site) => ?_).trans (Finset.tsum_subtype B _)
    rw [show v.1 - u i = -(u i - v.1) by abel, Bridge.interaction_neg]
  · exact fun v _ => Bridge.interaction_nonneg L _

private noncomputable abbrev errorRow (L : ℕ) (i j : Fin 3) (k : ℕ) (R : ℝ) (σ : Config) :=
  ∑' B : Finset Site, if cluster σ 0 = (B : Set Site) then exteriorRow L i j k R B (closeAt B σ) else 0

private theorem errorRow_meas (L : ℕ) (i j : Fin 3) (k : ℕ) (R : ℝ) :
    Measurable (errorRow L i j k R) :=
  Measurable.tsum fun B => ((exterior_meas L i j k R B).comp (measurable_closeAt B)).ite
    (measurableSet_cluster_eq 0 B) measurable_const

private theorem exterior_eq_marked (L : ℕ) (i j : Fin 3) (k : ℕ) (R : ℝ) (B : Finset Site)
    (ω : Config) :
    exteriorRow L i j k R B (closeAt B ω) =
      ∑' A : clustersOff B ω, ∑' u : Fin 3 → A.1,
        (∏ i, ENNReal.ofReal (attachWeight L B (u i))) *
          ∑' w : A.1, errTest i j k R (closeAt B ω) (fun i => u i) w := by
  let σ := closeAt B ω
  let F (A : Set Site) (u : Tuple) :=
    (∏ i, ENNReal.ofReal (attachWeight L B (u i))) * ∑' w : A, errTest i j k R σ u w
  symm
  calc
    _ = ∑' A : clustersOff B ω, ∑' u : Tuple, if ∀ i, u i ∈ A.1 then F A u else 0 :=
      tsum_congr fun A => Auxiliary888.tuple_tsum A.1 (F A)
    _ = ∑' u : Tuple, if u 0 ∉ B ∧ (∀ i, u i ∈ cluster σ (u 0)) then F (cluster σ (u 0)) u else 0 := by
      rw [tsum_comm]
      apply tsum_congr
      intro u
      have hcluster (A : clustersOff B ω) (hu : u 0 ∈ A.1) : cluster σ (u 0) = A.1 := by
        obtain ⟨x, _, hA⟩ := A.2
        exact (cluster_eq_of_mem (hA ▸ hu)).trans hA.symm
      by_cases hu : u 0 ∉ B
      · let A : clustersOff B ω := ⟨cluster σ (u 0), u 0, hu, rfl⟩
        rw [tsum_eq_single A]
        · by_cases hU : ∀ i, u i ∈ cluster σ (u 0) <;> simp [A, hu, hU]
        · intro D hD
          exact ite_eq_right (fun hh => hD (Subtype.ext (hcluster D (hh 0)).symm))
      · rw [ite_eq_right (fun h => hu h.1)]
        refine tsum_eq_zero_iff.mpr fun A => ite_eq_right fun h => hu ?_
        obtain ⟨x,hx,hA⟩ := A.2
        exact Auxiliary257.notMem_of_mem_cluster_closeAt hx (hA.symm ▸ h 0)
    _ = _ := by
      apply tsum_congr
      intro u
      by_cases hu : u 0 ∉ B ∧ (∀ i, u i ∈ cluster σ (u 0))
      · rw [ite_eq_left hu]
        simp only [show closeAt B ω = σ from rfl, hu.1, hu.2, F,
          ← ENNReal.tsum_mul_left]
        refine (tsum_subtype (cluster σ (u 0)) (fun w =>
          (∏ i, ENNReal.ofReal (attachWeight L B (u i))) * errTest i j k R σ u w)).trans ?_
        exact tsum_congr fun w => by by_cases hw : w ∈ cluster σ (u 0) <;> simp [hw]
      · rw [ite_eq_right hu]
        exact (tsum_eq_zero_iff.mpr fun w => ite_eq_right
          (fun h => hu ⟨h.1,h.2.2⟩)).symm

private theorem error_expose {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (i j : Fin 3) (k : ℕ) (R : ℝ) :
    (∫⁻ σ, errorRow L i j k R σ ∂percolationMeasure L b) =
      rootBracket L b (fun _ B => finLift (fun B : Finset Site =>
        (B.card : ℝ≥0∞) * ∫⁻ ω, ∑' A : clustersOff B ω,
          ∑' u : Fin 3 → A.1, (∏ i, ENNReal.ofReal (attachWeight L B (u i))) *
            ∑' w : A.1, errTest i j k R (closeAt B ω) (fun i => u i) w
          ∂percolationMeasure L b) B) := by
  rw [rootBracket_card_finLift hb]
  unfold errorRow
  rw [lintegral_tsum (f := fun B : Finset Site => fun σ =>
    if cluster σ 0 = (B : Set Site) then exteriorRow L i j k R B (closeAt B σ) else 0)
    (fun B => (((exterior_meas L i j k R B).comp (measurable_closeAt B)).ite
      (measurableSet_cluster_eq 0 B) measurable_const).aemeasurable)]
  apply tsum_congr
  intro B
  rw [show (fun ω : Config => if cluster ω 0 = (B : Set Site) then
        exteriorRow L i j k R B (closeAt B ω) else 0) =
      fun ω => exteriorRow L i j k R B (closeAt B ω) *
        {σ : Config | cluster σ 0 = (B : Set Site)}.indicator (fun _ => (1 : ℝ≥0∞)) ω by
        funext ω
        by_cases h : cluster ω 0 = (B : Set Site) <;> simp [h]]
  rw [Auxiliary49.lintegral_closeAt_mul_cluster_indicator L b B 0
    (fun E hE => cluster_conditioning_indep L b B 0 hE) _ (exterior_meas L i j k R B), mul_comm]
  exact congrArg (_ * ·) (lintegral_congr (exterior_eq_marked L i j k R B))

private abbrev ends : Finset (Fin 3) := {0,2}
private abbrev Triangle := ∀ (σ : Config) (x y w : Site),
  y ∈ cluster σ x → w ∈ cluster σ x →
    pivotalDist σ x y ≤ pivotalDist σ x w + pivotalDist σ y w

private theorem marked_count (tri : Triangle) {m k : ℕ} (hk : 2 ≤ k) (hkm : 6*k + 3 ≤ m)
    (R : ℝ) {B : Finset Site} {u : Tuple} {σ : Config} (hv : valid B u σ)
    {w : Site} (hw : w ∈ cluster σ (u 0)) :
    ((bridges (far m R) u σ).encard : ℝ≥0∞) ≤
      ∑ i ∈ ends, ∑ j ∈ ends, errTest i j k R (closeAt B σ) u w := by
  let τ := closeAt B σ
  have hcl : cluster τ (u 0) = cluster σ (u 0) :=
    Auxiliary49.cluster_closeAt_eq_of_root_cluster_eq σ B hv.1 hv.2.1
  have hu : u 2 ∈ cluster τ (u 0) := hcl.symm ▸ hv.2.2 2
  have huv := (mem_cluster_comm _ _ _).mp hu
  have hwu := Auxiliary374.mem_same_cluster (hv.2.2 2) hw
  by_cases hn : (bridges (far m R) u σ).Nonempty
  case neg => simp [Set.not_nonempty_iff_eq_empty.mp hn]
  obtain ⟨e,he,t,ht,s,hs,hT,heq⟩ := hn
  have hE : ∃ j ∈ ends, Auxiliary374.shortStretch τ (u j) w k R := by
    rcases far_stretch he heq hs ht hwu hk hkm hT with h|h
    · exact ⟨2,by simp [ends],Auxiliary374.stretch_closeAt B (fun _ => Auxiliary888.outside_cluster hv.1
        (Auxiliary888.outside_cluster hv.1 hv.2.1 (hv.2.2 2))) h⟩
    · exact ⟨0,by simp [ends],Auxiliary374.stretch_closeAt B (fun _ => Auxiliary888.outside_cluster hv.1 hv.2.1) h⟩
  obtain ⟨j,hj,hE⟩ := hE
  have hsub : bridges (far m R) u σ ⊆ pivotalBonds τ (u 2) (u 0) :=
    fun _ h => pivotalBonds_antitone (Auxiliary374.closeAt_le B σ) huv h.1
  apply le_trans (ENat.toENNReal_le.mpr (Set.encard_le_encard hsub))
  have hf := pivotalBonds_finite huv
  rw [hf.encard_eq_coe_toFinset_card, ← Set.ncard_eq_toFinset_card _ hf, ENat.toENNReal_coe]
  trans ∑ i ∈ ends, errTest i j k R τ u w
  · rw [ends, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
    simp only [errTest, hE, ite_true]
    have hh := tri τ (u 2) (u 0) w huv (Auxiliary374.mem_same_cluster hu (hcl.symm ▸ hw))
    rw [add_comm] at hh
    unfold pivotalDist at hh ⊢
    exact_mod_cast hh
  exact Finset.sum_le_sum fun i _ => Finset.single_le_sum (f := fun j => errTest i j k R τ u w)
    (fun _ _ => bot_le) hj

private noncomputable abbrev term (L : ℕ) (i j : Fin 3) (k : ℕ) (R : ℝ) (B : Finset Site)
    (σ : Config) (u : Tuple) (w : Site) :=
  let τ := closeAt B σ
  if u 0 ∉ B ∧ w ∈ cluster τ (u 0) ∧ (∀ i, u i ∈ cluster τ (u 0)) then
    (∏ i, ENNReal.ofReal (attachWeight L B (u i))) * errTest i j k R τ u w else 0

private theorem far_point (tri : Triangle) {m k : ℕ} (hk : 2 ≤ k) (hkm : 6*k + 3 ≤ m)
    (L : ℕ) {M : ℝ} (hM : 0 < M) (R : ℝ) (B : Finset Site) (σ : Config)
    (hB : cluster σ 0 = (B : Set Site)) (u : Tuple) :
    post L M (far m R) B u σ ≤
      ∑ i ∈ ends, ∑ j ∈ ends, ∑' w : Site, term L i j k R B σ u w := by
  refine (post_le _ _ _ _ _ _).trans ?_
  by_cases hv : valid B u σ
  case neg => rw [ite_eq_right hv]; exact bot_le
  rw [ite_eq_left hv]
  let D := cluster σ (u 0)
  let N : ℝ≥0∞ := (bridges (far m R) u σ).encard
  have hb : size B ≠ 0 := hB ▸ Auxiliary888.size_ne_zero σ 0
  have hcl := Auxiliary49.cluster_closeAt_eq_of_root_cluster_eq σ B hB hv.2.1
  trans ∑' w : D, raw L B u * N
  · rw [ENNReal.tsum_set_const, ENNReal.div_eq_inv_mul]
    calc
      _ = (size B)⁻¹ * cap M B * (cap M D * (raw L B u * N)) := by ac_rfl
      _ ≤ (size B)⁻¹ * size B * (size D * (raw L B u * N)) := by
        gcongr
        · exact Auxiliary888.cap_le_size hM _
        · exact Auxiliary888.cap_le_size hM _
      _ = _ := by rw [ENNReal.inv_mul_cancel hb (Auxiliary888.size_ne_top B.finite_toSet),one_mul]
  · trans ∑' w : Site, ∑ i ∈ ends, ∑ j ∈ ends, term L i j k R B σ u w
    · rw [tsum_subtype D (fun _ => raw L B u * N)]
      refine tsum_le_tsum fun w => ?_
      by_cases hw : w ∈ D
      · rw [Set.indicator_of_mem hw]
        refine (mul_le_mul_of_nonneg_left (marked_count tri hk hkm R hv hw) bot_le).trans ?_
        rw [raw_eq, Finset.mul_sum]
        refine Finset.sum_le_sum fun i _ => ?_
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun j _ => le_of_eq (ite_eq_left
          (show u 0 ∉ B ∧ w ∈ cluster (closeAt B σ) (u 0) ∧
            (∀ i, u i ∈ cluster (closeAt B σ) (u 0)) from
            by rw [hcl]; exact ⟨hv.2.1, hw, hv.2.2⟩)).symm
      · rw [Set.indicator_of_notMem hw]; exact bot_le
    · rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      exact le_of_eq (Finset.sum_congr rfl fun _ _ =>
        Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable))

private theorem far_integral {L : ℕ} {y b : ℝ≥0} (hy : y ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {M : ℝ} (hM : 0 < M)
    (tri : Triangle) {m k : ℕ} (hk : 2 ≤ k) (hkm : 6*k + 3 ≤ m) (R : ℝ) :
    (∫⁻ p, ∑' B : Finset Site, ∑' u : Tuple, post L M (far m R) B u (late p) ∂joint L y b) ≤
      ∑ i ∈ ends, ∑ j ∈ ends, ∫⁻ σ, errorRow L i j k R σ ∂percolationMeasure L b := by
  let H (i j : Fin 3) (p : ClockPair) := errorRow L i j k R (late p)
  have hm (i j) : Measurable (H i j) := (errorRow_meas L i j k R).comp Auxiliary243.measurable_late
  trans ∫⁻ p, ∑ i ∈ ends, ∑ j ∈ ends, H i j p ∂joint L y b
  · apply lintegral_mono_ae
    filter_upwards [Auxiliary888.ae_finite_late hy hb] with p hp
    let B := (hp 0).toFinset
    have hB : cluster (late p) 0 = (B : Set Site) := (hp 0).coe_toFinset.symm
    have hn (D : Finset Site) (hd : D ≠ B) : cluster (late p) 0 ≠ (D : Set Site) :=
      fun h => hd (Finset.coe_injective (h.symm.trans hB))
    rw [tsum_eq_single B]
    · refine (tsum_le_tsum fun u => far_point tri hk hkm L hM R B (late p) hB u).trans ?_
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine Finset.sum_le_sum fun i _ => ?_
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      refine Finset.sum_le_sum fun j _ => ?_
      unfold H errorRow
      rw [tsum_eq_single B (fun D hd => ite_eq_right (hn D hd)),ite_eq_left hB]
    · intro D hd
      refine tsum_eq_zero_iff.mpr fun u => le_bot_iff.mp ((post_le _ _ _ _ _ _).trans ?_)
      exact le_of_eq (ite_eq_right fun h => hn D hd h.1)
  · rw [lintegral_finsetSum ends (fun i _ => Finset.measurable_fun_sum ends (fun j _ => hm i j))]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [lintegral_finsetSum ends (fun j _ => hm i j)]
    refine Finset.sum_le_sum fun j _ => le_of_eq ?_
    rw [← show (joint L y b).map late = percolationMeasure L b from Auxiliary59.superposition_law L y b hy]
    exact (lintegral_map (errorRow_meas L i j k R) Auxiliary243.measurable_late).symm

private theorem ceil_scale {m : ℕ} (hm : 64 ≤ m) :
    2 ≤ ⌈(m : ℝ)/8⌉₊ ∧ 6 * ⌈(m : ℝ)/8⌉₊ + 3 ≤ m := by
  have h : (64 : ℝ) ≤ m := by exact_mod_cast hm
  have hl := Nat.le_ceil ((m : ℝ)/8)
  have hu := Nat.ceil_lt_add_one (show (0 : ℝ) ≤ m / 8 by positivity)
  exact_mod_cast (by constructor <;> linarith :
    (2 : ℝ) ≤ ⌈(m : ℝ)/8⌉₊ ∧ 6 * (⌈(m : ℝ)/8⌉₊ : ℝ) + 3 ≤ m)

end Auxiliary1010

open Auxiliary1010

set_option linter.unusedVariables false in
/-- Middle-cut ranks start at one and are counted by inclusion of the u-side after shutting the cut.
excess is the unnormalized nonseparated triple mass. -/
theorem separated_source_near_bridge_of_inputs
    (h_switching_lemma : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let j : ℝ := entryJ L
    let aβ : ℝ := j / (Real.exp (β * j) - 1)
    (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
      ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β ∧
          ENNReal.ofReal (j ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (aβ ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
    (∀ x : Fin 6 → ℤ,
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
    ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β = flowG L β * chiReal L β / aβ)
    (h_separated_triple_contact_initial_value : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let κM := 4 * κ + 3 * ι₀
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        let M₀ := zetaReal L β * d ^ κM
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
            ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
              if Function.Injective (fun i => cluster ω (u i)) ∧
                  Function.Injective (fun i => cluster ω (v i)) then
                ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
          let count (b : ℝ≥0) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            (∫⁻ p, let A := cluster (late p) 0
                   (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                     F p.1 A B) / (A.encard : ℝ≥0∞) ∂joint b) /
              ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
          let cap (a : ℝ) := ENNReal.ofReal (M₀ * (1 - Real.exp (-a / M₀)))
          let h (b : ℝ≥0) := count b (fun ω A B =>
            cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal * triples ω A B)
          let separated (b : ℝ≥0) := count b (fun ω A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * triples ω A B)
          let total (b : ℝ≥0) := count b (fun _ A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B) ^ 3)
          let ns (b : ℝ≥0) := total b - separated b
          (∀ A : Finset (Fin 6 → ℤ),
            let marks := Measure.pi (fun _ : A => ProbabilityTheory.poissonMeasure (M₀⁻¹.toNNReal))
            cap A.card = ENNReal.ofReal M₀ * marks {n | ∃ i : A, 0 < n i}) ∧
          h βy = 0 ∧ ∀ b ∈ Set.Icc βy β, separated b ≤ total b ∧ ns b + separated b = total b ∧ total b < ⊤)
    (h_separated_triple_transport_parameters : ∀ (L : ℕ) (β b : ℝ≥0),
        let d := flowLambda L β
        let n (b : ℝ≥0) := flowG L b * chiReal L b /
          (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1))
        let x := chiReal L β
        let y := x * d ^ (2 * (11/5000) : ℝ)
        chiReal L b ∈ Set.Icc y x →
        ∃ (mV mS : ℕ) (RV RS : ℝ), mV = ⌈n b / 100⌉₊ ∧
          mS = ⌈n b * d ^ (23/1000 : ℝ)⌉₊ ∧
          RV = zetaReal L b * d ^ (2/100000 : ℝ) ∧
          RS = zetaReal L b * d ^ (2*(23/1000) + 2/100000 : ℝ))
    (h_two_contact_ends_pivotal_bounds : ∀ (r : ℕ) (hr : 1 ≤ r)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C₁ C₂ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
        let ν (j : ℕ)
            (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
              (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
            (C.card : ℝ≥0∞) * ∫⁻ ω,
              ∑' A : clustersOff C ω,
                ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                  (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                    ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
              ∂percolationMeasure L β) C) /
            ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let E (ω : Bond → Bool) (u v : Fin 6 → ℤ) (m : ℕ) (R : ℝ) : Prop :=
          ∃ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath ∧
            ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
              p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
              m ≤ ({e ∈ pivotalBonds ω u v |
                p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                  p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
              ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) u ∧
                ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                  ℝ≥0∞) ≤ ENNReal.ofReal R
        let m' (m : ℕ) := (m + 1) / 2 - 1
        (∀ (ω : Bond → Bool) (u₁ u₂ w : Fin 6 → ℤ),
          u₂ ∈ cluster ω u₁ → w ∈ cluster ω u₁ →
          pivotalDist ω u₁ u₂ ≤ pivotalDist ω u₁ w + pivotalDist ω u₂ w ∧
            ∀ (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R → E ω u₁ u₂ m R →
              E ω u₁ w (m' m) R ∨ E ω u₂ w (m' m) R) ∧
          ∀ (j : ℕ), 1 ≤ j → ∀ i₁ i₂ : Fin (j + 1),
            (ν j (fun ω _ u _ =>
                ENNReal.ofReal (((pivotalDist ω (u i₁) (u i₂) : ℝ) / nχ) ^ r)) ≤
              ENNReal.ofReal (C₁ * G ^ (-(1 / 2) : ℝ) * flowB L β ^ r) *
                (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
                (1 + z (2 * r + 2)) ^ (1 / 4 : ℝ)) ∧
            ∀ (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
              ν j (fun ω _ u _ =>
                  if E ω (u i₁) (u i₂) m R then
                    ENNReal.ofReal ((1 + (pivotalDist ω (u i₁) (u i₂) : ℝ) / nχ) ^ r) else 0) ≤
                ENNReal.ofReal (C₂ * G⁻¹ * (1 + flowB L β) ^ r *
                  (nχ / (m' m : ℝ)) ^ (1 / 2 : ℝ) *
                  Real.exp (-((β : ℝ) * a * (m' m : ℝ) / (32 * Real.sqrt R)))) *
                  (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
                  (1 + z (4 * r + 2)) ^ (1 / 8 : ℝ))
    (h_pivotal_path_order : ∀ (ω : Bond → Bool) (u v : Fin 6 → ℤ) (huv : v ∈ cluster ω u),
    (∀ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath →
      ∀ e ∈ pivotalBonds ω u v, e.1 ∈ p.edges) ∧
    (∀ p q : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath → q.IsPath →
      ∀ e ∈ pivotalBonds ω u v, ∀ e' ∈ pivotalBonds ω u v,
        p.edges.idxOf e.1 < p.edges.idxOf e'.1 → q.edges.idxOf e.1 < q.edges.idxOf e'.1))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let κM := 4 * κ + 3 * ι₀
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        let M₀ := zetaReal L β * d ^ κM
        let n (b : ℝ≥0) := flowG L b * chiReal L b /
          (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1))
        let mS (b : ℝ≥0) := ⌈n b * d ^ (23/1000 : ℝ)⌉₊
        let RS (b : ℝ≥0) := zetaReal L b * d ^ (2 * (23/1000 : ℝ) + 2 * ι₀)
        let switch (b : ℝ≥0) := entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
            ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
              if Function.Injective (fun i => cluster ω (u i)) ∧
                  Function.Injective (fun i => cluster ω (v i)) then
                ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
          let bracket (b : ℝ≥0)
              (F : (Bond → Bool) → (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            ∫⁻ p, let A := cluster (late p) 0
                  (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                    F p.1 (late p) A B) / (A.encard : ℝ≥0∞) ∂joint b
          let cap (A : Set (Fin 6 → ℤ)) := ENNReal.ofReal
            (M₀ * (1 - Real.exp (-(A.encard : ℝ≥0∞).toReal / M₀)))
          let HH (b : ℝ≥0) := bracket b (fun ω _ A B => cap A * cap B * triples ω A B)
          let excess (b : ℝ≥0) := bracket b (fun ω _ A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B ^ 3 - triples ω A B))
          let sourceTerm (b : ℝ≥0) (test : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop) :=
            open Classical in
            6 * bracket b (fun ω σ A B =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B},
                cap (A ∪ C.1) * cap B *
                  ∑' u : Fin 3 → (A ∪ C.1 : Set (Fin 6 → ℤ)),
                  ∑' v : Fin 3 → B, ∑' s : C.1,
                    if (u 0).1 ∈ A ∧ (u 1).1 ∈ A ∧ (u 2).1 ∈ C.1 ∧
                        Function.Injective (fun i => cluster ω (u i)) ∧
                        Function.Injective (fun i => cluster ω (v i)) ∧ test σ (u 2) s then
                      (∑' t : A, ENNReal.ofReal (interaction L (s.1 - t.1))) *
                        ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1))
                    else 0)
          let ν₂ (b : ℝ≥0) (F : (Bond → Bool) → (Fin 3 → Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) :=
            rootBracket L b (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
              (C.card : ℝ≥0∞) * ∫⁻ ω, ∑' A : clustersOff C ω,
                ∑' u : Fin 3 → (A : Set (Fin 6 → ℤ)), (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                  ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) (fun i => (u i).1) w
                ∂percolationMeasure L b) C) / ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
          let E (ω : Bond → Bool) (u v : Fin 6 → ℤ) (m : ℕ) (R : ℝ) : Prop :=
            ∃ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath ∧
              ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
                p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                m ≤ ({e ∈ pivotalBonds ω u v |
                  p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                    p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) u ∧
                  ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                    ℝ≥0∞) ≤ ENNReal.ofReal R
          ∀ b ∈ Set.Icc βy β,
            let smallCut (σ : Bond → Bool) (u s : Fin 6 → ℤ) :=
              ∃ e ∈ pivotalBonds σ u s,
                let side (g : Bond) := cluster (Function.update σ g false) u
                let rank := ({g ∈ pivotalBonds σ u s | side g ⊆ side e} : Set Bond).ncard
                mS b ≤ 3 * rank ∧ 3 * rank ≤ 2 * mS b ∧
                ((side e).encard : ℝ≥0∞) ⊓
                  ((cluster (Function.update σ e false) s).encard : ℝ≥0∞) ≤ ENNReal.ofReal (RS b)
            let m'' := ⌈(mS b : ℝ)/8⌉₊
            sourceTerm b (fun σ u s => pivotalDist σ u s < mS b) ≤
              ENNReal.ofReal (6 * switch b * mS b) * (HH b + excess b) ∧
            sourceTerm b (fun σ u s => mS b ≤ pivotalDist σ u s ∧ smallCut σ u s) ≤
              ENNReal.ofReal (6 * switch b * flowG L b ^ 3 * chiReal L b ^ 4) *
                ∑ i ∈ ({0,2} : Finset (Fin 3)), ∑ j ∈ ({0,2} : Finset (Fin 3)),
                  ν₂ b (fun σ u w => if E σ (u j) w m'' (RS b) then
                    (pivotalDist σ (u i) w : ℝ≥0∞) else 0) := by
  obtain ⟨N,hN,hpar⟩ := parameters δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨_,_,N',htri⟩ := h_two_contact_ends_pivotal_bounds 1 le_rfl δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨max N N', fun L hL T H β hβ hs ht => ?_⟩
  obtain ⟨hn,hn'⟩ := max_le_iff.mp hL
  have h1 := hN.trans hn
  have tri : Triangle := fun σ u v w hu hw =>
    ((htri L hn' T H β hβ hs ht).1 σ u v w hu hw).1
  intro d κ ι₀ κM x y M₀ n mS RS switch βy _ hy joint late triples bracket cap HH excess
    sourceTerm ν₂ E b hb smallCut k
  obtain ⟨hd,half,hG,hm⟩ := hpar L hn T H β hβ hs ht βy hy b hb
  have hb0 : 0 < b := NNReal.coe_pos.mp (by linarith)
  have hbc := (ENNReal.coe_le_coe.mpr hb.2).trans_lt hβ
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hbc)
  have hM : 0 < M₀ := mul_pos (zero_lt_one.trans_le
    (one_le_zetaReal (by simpa using hβ))) (Real.rpow_pos_of_pos hd _)
  have ha : 0 < switch b := (rate_bounds h1 half).1
  have h6 : 0 ≤ 6 * switch b := by positivity
  have hrate : ENNReal.ofReal (6 * switch b) = 6 * ENNReal.ofReal (rate L b) := by
    rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 6), ENNReal.ofReal_ofNat]
    rfl
  constructor
  · have hpost := (near_integral hb.1 hbc M₀ (mS b)).trans
      (mul_le_mul_of_nonneg_left (whole_le hb.1 hbc hM) bot_le)
    have h := (switch_bound h1 hb.1 hbc hb0 M₀ (near_regular (mS b))).trans
      (mul_le_mul_of_nonneg_left hpost bot_le)
    rw [ENNReal.ofReal_mul h6,hrate,ENNReal.ofReal_natCast,mul_assoc,mul_assoc]
    exact mul_le_mul_of_nonneg_left h bot_le
  · obtain ⟨hk,hkm⟩ := ceil_scale (show 64 ≤ mS b from hm)
    have h := (switch_bound h1 hb.1 hbc hb0 M₀ (far_regular (mS b) (RS b))).trans
      (mul_le_mul_of_nonneg_left (far_integral hb.1 hbc hM tri hk hkm (RS b)) bot_le)
    let D := ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
    have hd0 : D ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    have heq : D * (∑ i ∈ ends, ∑ j ∈ ends, ν₂ b (errTest i j k (RS b))) =
        ∑ i ∈ ends, ∑ j ∈ ends, ∫⁻ σ, errorRow L i j k (RS b) σ ∂percolationMeasure L b := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [error_expose hbc]
      exact ENNReal.mul_div_cancel hd0 ENNReal.ofReal_ne_top
    rw [mul_assoc (6 * switch b), ENNReal.ofReal_mul h6, hrate, mul_assoc, mul_assoc]
    have hE : E = Auxiliary374.shortStretch := rfl
    rw [hE]
    unfold D ends errTest at heq
    rw [heq]
    exact mul_le_mul_of_nonneg_left h bot_le

end Z6
