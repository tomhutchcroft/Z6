module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Analysis.EvenPower
import all Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Assembly.FutureVolumeSprinkling
import Z6.Assembly.AttachmentNormalization
import all Z6.Spatial.MarkProfileDerivativeBoundsAux
import all Z6.Proofs.ContinuationFiniteCatalogueChoiceOrderAux
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Evolution.FutureSeedPairMassErrorAux
import Z6.Foundations.ClusterConditioning
import all Z6.Proofs.GForcingIdentityAux
import all Z6.Evolution.AttachmentNormalization
import all Z6.Proofs.SpatialForcingIdentityAux
import Z6.Proofs.MomentGenerator
import Z6.Spatial.AttachmentSquareCurvatureAux

/-!
# Joining-pair transport for the three-term spatial moment bound

The joining-pair score is transported from the terminal configuration to two earlier seeds
before applying the even-power splitting inequality.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary1190

open Set
open Auxiliary2965 (rate)
open Auxiliary59 (Site Sample)
open Auxiliary103 (radial)

private abbrev Config := Bond → Bool

private noncomputable def den (L : ℕ) (b : ℝ≥0) :=
  ENNReal.ofReal (flowG L b * chiReal L b ^ 2)

private noncomputable def rawPair (L : ℕ) (b : ℝ≥0) (F : Set Site → Set Site → ℝ≥0∞) :=
  rootBracket L b (fun ω A =>
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B.1 * F A B.1)

private noncomputable def pairFin (L : ℕ) (b : ℝ≥0) (f : Finset Site → Finset Site → ℝ≥0∞) :=
  rootBracket L b (fun ω A =>
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
      (A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 * Auxiliary60.pairLift f A B.1) /
    den L b

private theorem pairFin_mono {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {f g : Finset Site → Finset Site → ℝ≥0∞}
    (h : ∀ A B, A.Nonempty → B.Nonempty → Disjoint A B → f A B ≤ g A B) :
    pairFin L b f ≤ pairFin L b g := by
  classical
  apply ENNReal.div_le_div_right
  apply lintegral_mono_ae
  filter_upwards [Auxiliary2965.ae_finite_clusters hb] with ω hω
  apply ENNReal.div_le_div_right
  apply tsum_le_tsum
  intro B
  apply mul_le_mul_right
  obtain ⟨x, hx⟩ := B.2.1
  let A' := (hω 0).toFinset
  let B' := (hω x).toFinset
  have hA : cluster ω 0 = (A' : Set Site) := (hω 0).coe_toFinset.symm
  let S := B.1
  have hB : S = (B' : Set Site) := hx.symm.trans (hω x).coe_toFinset.symm
  change Auxiliary60.pairLift f (cluster ω 0) S ≤ Auxiliary60.pairLift g (cluster ω 0) S
  simp only [hA, hB, Auxiliary60.pairLift, finLift_coe]
  refine h A' B' ⟨0, ?_⟩ ⟨x, ?_⟩ (Finset.disjoint_left.mpr ?_)
  · exact Finset.mem_coe.mp (hA ▸ mem_cluster_self ω 0)
  · exact Finset.mem_coe.mp ((hx.trans hB) ▸ mem_cluster_self ω x)
  · intro y hyA hyB
    have h₁ : y ∈ cluster ω 0 := hA.symm ▸ Finset.mem_coe.mpr hyA
    have h₂ : y ∈ cluster ω x := (hx.trans hB).symm ▸ Finset.mem_coe.mpr hyB
    exact B.2.2 (hx.symm.trans ((cluster_eq_of_mem h₂).symm.trans (cluster_eq_of_mem h₁)))

private noncomputable def score (p : ℕ) (C D : Set Site) : ℝ≥0∞ :=
  open Classical in
  ∑' v : Site, ∑' w : Site, if v ∈ C ∧ w ∈ D ∧ C ≠ D then radial p (v - w) else 0

private theorem measurable_score (p : ℕ) : Measurable (fun q : Set Site × Set Site => score p q.1 q.2) := by
  classical
  have heq : {q : Set Site × Set Site | q.1 = q.2} =
      ⋂ v : Site, {q | v ∈ q.1 ↔ v ∈ q.2} := by
    ext q
    simp only [Set.mem_ofPred_eq, Set.mem_iInter]
    exact Set.ext_iff
  have hne : MeasurableSet {q : Set Site × Set Site | q.1 ≠ q.2} := by
    change MeasurableSet ({q : Set Site × Set Site | q.1 = q.2}ᶜ)
    rw [heq]
    exact (MeasurableSet.iInter fun v =>
      MeasurableSet.iff (measurable_fst (measurableSet_mem v))
        (measurable_snd (measurableSet_mem v))).compl
  unfold score
  exact Measurable.tsum fun v => Measurable.tsum fun w =>
    measurable_const.ite (((measurableSet_mem v).preimage measurable_fst).inter
      (((measurableSet_mem w).preimage measurable_snd).inter hne)) measurable_const

private theorem score_shift (p : ℕ) (C D : Set Site) (z : Site) :
    score p ((· + z) '' C) ((· + z) '' D) = score p C D := by
  classical
  unfold score
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun v => ?_
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun w => ?_
  have hC : v + z ∈ (· + z) '' C ↔ v ∈ C := (add_left_injective z).mem_set_image
  have hD : w + z ∈ (· + z) '' D ↔ w ∈ D := (add_left_injective z).mem_set_image
  have hCD : (· + z) '' C ≠ (· + z) '' D ↔ C ≠ D :=
    not_congr (Set.image_injective.mpr (add_left_injective z)).eq_iff
  simp only [Equiv.coe_addRight, hC, hD, hCD, add_sub_add_right_eq_sub]

private noncomputable def merged (A B : Finset Site) (q : Sample) :=
  ⋃ a ∈ A, cluster (seedConfig A (seedConfig B q.1 q.2) q.2) a

private noncomputable def seedScore (L : ℕ) (s t : ℝ≥0) (p : ℕ) (A B : Finset Site) :=
  ∫⁻ q, score p (merged A B q) (merged B A q) ∂
    (percolationMeasure L t).prod (percolationMeasure L (t - s))

private theorem weighted_conditioning (L : ℕ) (s t : ℝ≥0) (hst : s ≤ t)
    (p : ℕ) (A B : Finset Site) (hAB : Disjoint A B)
    (x y : Site) (hx : x ∈ A) (hy : y ∈ B) :
    let P : Set Config := {ω | cluster ω x = (A : Set Site) ∧ cluster ω y = (B : Set Site)}
    (∫⁻ q in P ×ˢ Set.univ, score p (cluster (Auxiliary59.fullConfig q) x)
        (cluster (Auxiliary59.fullConfig q) y) ∂(percolationMeasure L s).prod
          (percolationMeasure L (t - s))) =
      percolationMeasure L s P * seedScore L s t p A B := by
  classical
  intro P
  let W : Sample → Config := fun q => Auxiliary59.forcedUnion (Auxiliary59.innerSeedEdges A B)
    (closeAt (A ∪ B) q.1) q.2
  let S : Sample → Config := fun q => seedConfig A (seedConfig B q.1 q.2) q.2
  let F : Config → ℝ≥0∞ := fun ξ => score p (cluster ξ x) (cluster ξ y)
  have hmF : Measurable F := (measurable_score p).comp
    ((Bridge.measurable_cluster x).prodMk (Bridge.measurable_cluster y))
  have hmW : Measurable W := (Auxiliary59.measurable_forcedUnion (Auxiliary59.innerSeedEdges A B)).comp
    (((measurable_closeAt (A ∪ B)).comp measurable_fst).prodMk measurable_snd)
  have hmS : Measurable S := (Auxiliary59.measurable_seedConfig A).comp
    ((Auxiliary59.measurable_seedConfig B).prodMk measurable_snd)
  have he := congrArg (fun ρ : Measure Config => ∫⁻ ξ, F ξ ∂ρ)
    (Auxiliary59.conditioned_pair_growth_law L s t hst A B hAB x y hx hy)
  change (∫⁻ ξ, F ξ ∂((_ : Measure Sample).restrict (P ×ˢ Set.univ)).map W) =
    ∫⁻ ξ, F ξ ∂(percolationMeasure L s P • (_ : Measure Sample).map S) at he
  rw [lintegral_map hmF hmW, lintegral_smul_measure, lintegral_map hmF hmS, smul_eq_mul] at he
  have hP : MeasurableSet P := (measurableSet_cluster_eq x (A : Set Site)).inter
    (measurableSet_cluster_eq y (B : Set Site))
  convert he using 1
  · apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem (hP.prod MeasurableSet.univ)] with q hq
    have hq' : cluster q.1 x = (A : Set Site) ∧ cluster q.1 y = (B : Set Site) := hq.1
    have hcx : cluster (Auxiliary59.fullConfig q) x = cluster (W q) x :=
      Auxiliary59.full_cluster_eq_wired q.1 q.2 A B x y x hq'.1 hq'.2
    have hcy : cluster (Auxiliary59.fullConfig q) y = cluster (W q) y :=
      Auxiliary59.full_cluster_eq_wired q.1 q.2 A B x y y hq'.1 hq'.2
    change score p _ _ = score p (cluster (W q) x) (cluster (W q) y)
    rw [hcx, hcy]
  · congr 1
    apply lintegral_congr
    intro q
    simp only [F, S, merged]
    rw [Auxiliary59.merged_eq_cluster A B q.1 q.2 hx, Auxiliary59.merged_eq_cluster B A q.1 q.2 hy,
      ← Auxiliary59.seedConfig_comm A B hAB q.1 q.2]

private theorem edgeMean_rawPair {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (F : Set Site → Set Site → ℝ≥0∞)
    (hm : Measurable (fun q : Set Site × Set Site => F q.1 q.2))
    (hz : ∀ A B (z : Site), F ((· + z) '' A) ((· + z) '' B) = F A B) :
    open Classical in
    Auxiliary819.edgeMean L b (fun y ω => if y ∈ cluster ω 0 then 0
      else F (cluster ω 0) (cluster ω y)) = rawPair L b F := by
  classical
  let f (x y : Site) (ω : Config) :=
    if y ∈ cluster ω x then 0 else F (cluster ω x) (cluster ω y)
  rw [show (fun y ω => if y ∈ cluster ω 0 then 0 else F (cluster ω 0) (cluster ω y)) =
    f 0 from rfl, Auxiliary857.reroot L f]
  · apply lintegral_congr
    intro ω
    congr 1
    change Auxiliary857.rowSum L f ω = (∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
      mergeRate L (cluster ω 0) B.1 * F (cluster ω 0) B.1)
    rw [Auxiliary59.pair_weighted_as_sites L ω (F (cluster ω 0)), Auxiliary857.rowSum]
    exact tsum_congr fun a => tsum_congr fun y => by
      unfold Auxiliary857.weighted f
      rw [cluster_eq_of_mem a.2]
      split_ifs <;> simp
  · intro a y
    exact measurable_const.mul (measurable_const.ite (Auxiliary2965.measurable_mem a y)
      (hm.comp ((Bridge.measurable_cluster a).prodMk (Bridge.measurable_cluster y))))
  · intro ω a y z
    simp only [Auxiliary857.weighted, f, rate, add_sub_add_right_eq_sub,
      add_mem_cluster_shiftConfig_iff]
    rw [cluster_shiftConfig, cluster_shiftConfig, hz]
  · exact hb

private noncomputable def send (L p : ℕ) (ω : Config) (v a : Site) :=
  open Classical in
  ∑' b : Site, ∑' w : Site,
    if a ∈ cluster ω v ∧ b ∉ cluster ω v ∧ w ∈ cluster ω b
      then rate L a b * radial p (v - w) else 0

private theorem measurable_send (L p : ℕ) (v a : Site) :
    Measurable (fun ω => send L p ω v a) := by
  classical
  exact Measurable.tsum fun b => Measurable.tsum fun w => measurable_const.ite
    ((Auxiliary2965.measurable_mem v a).inter
      ((Auxiliary2965.measurable_mem v b).compl.inter (Auxiliary2965.measurable_mem b w))) measurable_const

private theorem send_shift (L p : ℕ) (ω : Config) (v a z : Site) :
    send L p (shiftConfig z ω) (v + z) (a + z) = send L p ω v a := by
  classical
  unfold send
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun b => ?_
  rw [← (Equiv.addRight z).tsum_eq]
  simp only [Equiv.coe_addRight, add_mem_cluster_shiftConfig_iff, rate, add_sub_add_right_eq_sub]

private noncomputable def pointRow (L : ℕ) (ω : Config) (w : Site) :=
  open Classical in
  ∑' a : Site, ∑' b : Site,
    if a ∈ cluster ω 0 ∧ b ∉ cluster ω 0 ∧ w ∈ cluster ω b then rate L a b else 0

private theorem pointRow_eq (L : ℕ) (ω : Config) (w : Site) (A : Finset Site)
    (hA : cluster ω 0 = (A : Set Site)) :
    open Classical in
    pointRow L ω w = ∑' b : ↥((A : Set Site)ᶜ),
      if w ∈ clusterOff A ω b then ENNReal.ofReal (attachWeight L A b) else 0 := by
  classical
  unfold pointRow
  let f (b : Site) := if w ∈ clusterOff A ω b then ENNReal.ofReal (attachWeight L A b) else 0
  change _ = ∑' b : ↥((A : Set Site)ᶜ), f b
  rw [tsum_comm, tsum_subtype (A : Set Site)ᶜ f]
  unfold f
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ A
  · simp [hA, hb]
  · rw [Set.indicator_of_mem (show b ∈ (A : Set Site)ᶜ from hb)]
    rw [clusterOff_of_notMem hb, exterior_cluster ω A hA hb]
    by_cases hw : w ∈ cluster ω b
    · rw [ite_eq_left hw, ← Auxiliary819.weight_eq,
        tsum_subtype (A : Set Site) (fun a => rate L a b)]
      exact tsum_congr fun a => by simp [hA, hb, hw, Set.indicator_apply]
    · simp [hw]

private theorem lintegral_pointRow {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (w : Site) :
    (∫⁻ ω, pointRow L ω w ∂percolationMeasure L b) =
      ∑' A, Auxiliary103.rootProb L b A * attachMeasure L b A w := by
  classical
  let g (A : Finset Site) (ξ : Config) := ∑' y : ↥((A : Set Site)ᶜ),
    if w ∈ cluster ξ y then ENNReal.ofReal (attachWeight L A y) else 0
  have hg (A) : Measurable (g A) := Measurable.tsum fun y =>
    measurable_const.ite (Auxiliary2965.measurable_mem _ w) measurable_const
  have he : (fun ω => pointRow L ω w) =ᵐ[percolationMeasure L b]
      fun ω => finLift (fun A => g A (closeAt A ω)) (cluster ω 0) := by
    filter_upwards [Auxiliary2965.ae_finite_clusters hb] with ω hω
    let A := (hω 0).toFinset
    have hA : cluster ω 0 = (A : Set Site) := (hω 0).coe_toFinset.symm
    rw [pointRow_eq L ω w A hA, hA, finLift_coe]
    exact tsum_congr fun y => by rw [clusterOff_of_notMem (show y.val ∉ A from y.2)]
  rw [lintegral_congr_ae he, lintegral_congr_ae (ae_eq_tsum_indicator_cluster hb _)]
  simp only [finLift_coe]
  rw [lintegral_tsum (f := fun (A : Finset Site) ω =>
    {ξ | cluster ξ 0 = (A : Set Site)}.indicator (fun ξ => g A (closeAt A ξ)) ω)
    (fun A => (((hg A).comp (measurable_closeAt A)).indicator
      (measurableSet_cluster_eq 0 A)).aemeasurable)]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator (measurableSet_cluster_eq 0 A),
    integral_on_cluster L b A (fun E hE => cluster_conditioning_indep L b A 0 hE) _ (hg A)]
  congr 1
  unfold g attachMeasure
  rw [lintegral_tsum (f := fun (y : ↥((A : Set Site)ᶜ)) ω =>
    if w ∈ cluster (closeAt A ω) (y : Site) then ENNReal.ofReal (attachWeight L A y) else 0)
      (fun y => (measurable_const.ite
        ((Auxiliary2965.measurable_mem (y : Site) w).preimage (measurable_closeAt A))
        measurable_const).aemeasurable)]
  refine tsum_congr fun y => ?_
  let E : Set Config := {ω | w ∈ cluster (closeAt A ω) (y : Site)}
  have hE : MeasurableSet E :=
    (Auxiliary2965.measurable_mem (y : Site) w).preimage (measurable_closeAt A)
  rw [show (fun ω => if w ∈ cluster (closeAt A ω) (y : Site) then
    ENNReal.ofReal (attachWeight L A y) else 0) =
    E.indicator (fun _ => ENNReal.ofReal (attachWeight L A y)) by
      funext ω
      rw [Set.indicator_apply]
      rfl,
    lintegral_indicator_const hE]
  congr 1
  unfold twoPointOff
  congr 1
  ext ω
  change w ∈ cluster (closeAt A ω) (y : Site) ↔ w ∈ clusterOff A ω (y : Site)
  rw [clusterOff_of_notMem (show y.val ∉ A from y.2)]

private theorem rawPair_eq_sigma {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L b) (p : ℕ) :
    rawPair L b (score p) / den L b = ENNReal.ofReal (sigmaMoment L b p) := by
  classical
  have hmean := (attachment_normalization hL hb).2.2.2.1
  have hσ := Auxiliary103.sigma_eq_atoms hL hb hG hmean
  rw [sigmaMoment, ENNReal.ofReal_tsum_of_nonneg
    (fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _) (hσ z).1)
    (Auxiliary1098.spatialSeries hL hb p).2.1]
  simp_rw [ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _), (hσ _).2,
    Auxiliary103.root_attachment hb hG, div_eq_mul_inv, ENNReal.tsum_mul_right]
  change rawPair L b (score p) * (den L b)⁻¹ =
    ∑' w, radial p w * ((∑' A, Auxiliary103.rootProb L b A * attachMeasure L b A w) * (den L b)⁻¹)
  simp_rw [← mul_assoc]
  rw [ENNReal.tsum_mul_right]
  congr 1
  have hw (w : Site) : radial p w * (∑' A, Auxiliary103.rootProb L b A * attachMeasure L b A w) =
      ∫⁻ ω, radial p w * pointRow L ω w ∂percolationMeasure L b := by
    rw [lintegral_const_mul' _ _ (show radial p w ≠ ⊤ from ENNReal.ofReal_ne_top),
      lintegral_pointRow hb]
  simp_rw [hw]
  have hm (w : Site) : Measurable (fun ω => radial p w * pointRow L ω w) :=
    measurable_const.mul (Measurable.tsum fun a => Measurable.tsum fun b =>
      measurable_const.ite ((Auxiliary2965.measurable_mem 0 a).inter
        ((Auxiliary2965.measurable_mem 0 b).compl.inter (Auxiliary2965.measurable_mem b w))) measurable_const)
  rw [← lintegral_tsum (fun w => (hm w).aemeasurable), ← edgeMean_rawPair hb _ (measurable_score p) (score_shift p)]
  have hsend := Auxiliary818.lintegral_swap L b (send L p) (measurable_send L p) (send_shift L p)
  have h₁ (ω : Config) : (∑' a, send L p ω 0 a) = ∑' w, radial p w * pointRow L ω w := by
    let g (a b w : Site) := if a ∈ cluster ω 0 ∧ b ∉ cluster ω 0 ∧ w ∈ cluster ω b
      then rate L a b * radial p w else 0
    calc
      _ = ∑' a : Site, ∑' b : Site, ∑' w : Site, g a b w := by
        simp only [send, g, zero_sub, radial, Auxiliary103.lattice_neg, norm_neg]
      _ = ∑' w : Site, ∑' a : Site, ∑' b : Site, g a b w := by
        simp_rw [tsum_comm (f := fun b w => g _ b w)]
        exact tsum_comm
      _ = _ := by
        simp only [pointRow, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
        exact tsum_congr fun w => tsum_congr fun a => tsum_congr fun b => by
          simp only [g, mul_comm]
  have h₂ (ω : Config) : (∑' v, send L p ω v 0) = ∑' y : Site,
      rate L 0 y * (if y ∈ cluster ω 0 then 0 else score p (cluster ω 0) (cluster ω y)) := by
    unfold send
    rw [tsum_comm]
    refine tsum_congr fun y => ?_
    have hv (v : Site) : 0 ∈ cluster ω v ↔ v ∈ cluster ω 0 := mem_cluster_comm ω v 0
    by_cases hy : y ∈ cluster ω 0
    · simp only [hy, ite_true, mul_zero]
      refine (tsum_congr fun v => (tsum_congr fun w => ?_).trans tsum_zero).trans tsum_zero
      by_cases h : v ∈ cluster ω 0
      · simp only [cluster_eq_of_mem h, hy, not_true_eq_false, false_and, and_false, ite_false]
      · simp only [hv v, h, false_and, ite_false]
    · have hne : cluster ω 0 ≠ cluster ω y := fun e => hy (e ▸ mem_cluster_self ω y)
      rw [ite_eq_right hy]
      simp only [score, ← ENNReal.tsum_mul_left, mul_ite, mul_zero]
      exact tsum_congr fun v => tsum_congr fun w => by
        by_cases h : v ∈ cluster ω 0
        · by_cases hw : w ∈ cluster ω y <;>
            simp [h, cluster_eq_of_mem h, hy, hw, hne, mem_cluster_self]
        · simp only [hv v, h, false_and, ite_false]
  simpa only [Auxiliary819.edgeMean, h₁, h₂] using hsend.symm

private theorem score_self (p : ℕ) (A : Set Site) : score p A A = 0 := by
  classical
  simp [score]

private theorem merged_shift (A B : Finset Site) (q : Sample) (z : Site) :
    merged (A.map (Equiv.addRight z).toEmbedding) (B.map (Equiv.addRight z).toEmbedding)
      (shiftConfig z q.1, shiftConfig z q.2) = (· + z) '' merged A B q := by
  classical
  ext u
  obtain ⟨v, rfl⟩ := (Equiv.addRight z).surjective u
  change v + z ∈ merged _ _ _ ↔ v + z ∈ (· + z) '' merged A B q
  rw [(add_left_injective z).mem_set_image]
  simp only [merged, Set.mem_iUnion, Auxiliary60.shift_seed]
  constructor
  · rintro ⟨a, ha, hv⟩
    obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp ha
    exact ⟨u, hu, (add_mem_cluster_shiftConfig_iff z _ u v).mp hv⟩
  · rintro ⟨u, hu, hv⟩
    exact ⟨u + z, Finset.mem_map.mpr ⟨u, hu, rfl⟩,
      (add_mem_cluster_shiftConfig_iff z _ u v).mpr hv⟩

private theorem seedScore_shift (L : ℕ) (s t : ℝ≥0) (p : ℕ) (z : Site) (A B : Finset Site) :
    seedScore L s t p (A.map (Equiv.addRight z).toEmbedding) (B.map (Equiv.addRight z).toEmbedding) =
      seedScore L s t p A B := by
  let U := A.map (Equiv.addRight z).toEmbedding
  let V := B.map (Equiv.addRight z).toEmbedding
  have hm : Measurable (fun q => score p (merged U V q) (merged V U q)) :=
    (measurable_score p).comp ((Auxiliary59.measurable_merged U V).prodMk (Auxiliary59.measurable_merged V U))
  unfold seedScore
  refine (((measurePreserving_shiftConfig L t z).prod
    (measurePreserving_shiftConfig L (t - s) z)).lintegral_comp hm).symm.trans ?_
  apply lintegral_congr
  intro q
  change score p (merged U V (shiftConfig z q.1, shiftConfig z q.2))
    (merged V U (shiftConfig z q.1, shiftConfig z q.2)) = _
  dsimp only [U, V]
  rw [merged_shift, merged_shift, score_shift]

private theorem liftPair_shift (f : Finset Site → Finset Site → ℝ≥0∞)
    (hf : ∀ z A B, f (A.map (Equiv.addRight z).toEmbedding)
      (B.map (Equiv.addRight z).toEmbedding) = f A B)
    (A B : Set Site) (z : Site) :
    Auxiliary60.pairLift f ((· + z) '' A) ((· + z) '' B) = Auxiliary60.pairLift f A B := by
  classical
  by_cases hA : A.Finite
  · let U := hA.toFinset
    have hU : A = (U : Set Site) := hA.coe_toFinset.symm
    rw [hU]
    change finLift _ ((Equiv.addRight z).toEmbedding '' (U : Set Site)) = _
    rw [← Finset.coe_map, finLift_coe]
    change finLift (f (U.map (Equiv.addRight z).toEmbedding)) ((· + z) '' B) = _
    unfold Auxiliary60.pairLift
    rw [finLift_coe]
    by_cases hB : B.Finite
    · let V := hB.toFinset
      have hV : B = (V : Set Site) := hB.coe_toFinset.symm
      rw [hV]
      change finLift (f (U.map (Equiv.addRight z).toEmbedding))
        ((Equiv.addRight z).toEmbedding '' (V : Set Site)) = _
      rw [← Finset.coe_map, finLift_coe, finLift_coe, hf]
    · have h' : ¬ ((· + z) '' B).Finite :=
        fun h' => hB (h'.of_finite_image (add_left_injective z).injOn)
      simp only [finLift, dite_eq_right hB, dite_eq_right h']
  · have h' : ¬ ((· + z) '' A).Finite :=
      fun h' => hA (h'.of_finite_image (add_left_injective z).injOn)
    simp only [Auxiliary60.pairLift, finLift, dite_eq_right hA, dite_eq_right h']

private theorem measurable_liftPair (f : Finset Site → Finset Site → ℝ≥0∞) :
    Measurable (fun q : Set Site × Set Site => Auxiliary60.pairLift f q.1 q.2) := by
  classical
  have he (q : Set Site × Set Site) : Auxiliary60.pairLift f q.1 q.2 =
      ∑' A : Finset Site, if q.1 = (A : Set Site) then finLift (f A) q.2 else 0 := by
    by_cases h : q.1.Finite
    · rw [← h.coe_toFinset, Auxiliary60.pairLift, finLift_coe, tsum_eq_single h.toFinset]
      · simp
      · intro B hB
        rw [ite_eq_right (show (h.toFinset : Set Site) ≠ (B : Set Site) from
          fun he => hB (Finset.coe_injective he.symm))]
    · simp only [Auxiliary60.pairLift, finLift, dite_eq_right h]
      have hn (A : Finset Site) : q.1 ≠ (A : Set Site) :=
        fun he => h (he.symm ▸ A.finite_toSet)
      simp only [hn, ite_false, tsum_zero]
  simp_rw [he]
  exact Measurable.tsum fun A =>
    ((Auxiliary59.measurable_finLift_ennreal (f A)).comp measurable_snd).ite
      ((measurableSet_singleton (A : Set Site)).preimage measurable_fst) measurable_const

private theorem seed_contact_transfer {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (p : ℕ) (y : Site) :
    open Classical in
    (∫⁻ ω, score p (cluster ω 0) (cluster ω y) ∂percolationMeasure L t) =
      ∫⁻ ω, (if y ∈ cluster ω 0 then 0 else
        Auxiliary60.pairLift (seedScore L s t p) (cluster ω 0) (cluster ω y)) ∂percolationMeasure L s := by
  classical
  let μ := (percolationMeasure L s).prod (percolationMeasure L (t - s))
  let F (A B : Finset Site) (q : Sample) :=
    if y ∈ A then 0 else score p (cluster (Auxiliary59.fullConfig q) 0) (cluster (Auxiliary59.fullConfig q) y)
  let G (A B : Finset Site) (_q : Sample) :=
    if y ∈ A then 0 else seedScore L s t p A B
  let X (q : Sample) := score p (cluster (Auxiliary59.fullConfig q) 0) (cluster (Auxiliary59.fullConfig q) y)
  let Y (ω : Config) := if y ∈ cluster ω 0 then 0 else
    Auxiliary60.pairLift (seedScore L s t p) (cluster ω 0) (cluster ω y)
  have hs : (s : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hmX : Measurable X := (measurable_score p).comp
    (((Bridge.measurable_cluster 0).comp Auxiliary59.measurable_fullConfig).prodMk
      ((Bridge.measurable_cluster y).comp Auxiliary59.measurable_fullConfig))
  have hmY : Measurable Y := measurable_const.ite (Auxiliary2965.measurable_mem 0 y)
    ((measurable_liftPair _).comp ((Bridge.measurable_cluster 0).prodMk (Bridge.measurable_cluster y)))
  have hfst : MeasurePreserving Prod.fst μ (percolationMeasure L s) := measurePreserving_fst
  have hmap : μ.map Auxiliary59.fullConfig = percolationMeasure L t :=
    Auxiliary59.superposition_law L s t hst
  rw [← hmap, lintegral_map (f := fun ω => score p (cluster ω 0) (cluster ω y))
    ((measurable_score p).comp ((Bridge.measurable_cluster 0).prodMk (Bridge.measurable_cluster y)))
    Auxiliary59.measurable_fullConfig, ← hfst.lintegral_comp hmY]
  have hfin : ∀ᵐ q : Sample ∂μ, ∀ b : Site, (cluster q.1 b).Finite :=
    ae_of_ae_map measurable_fst.aemeasurable (hfst.map_eq.symm ▸ Auxiliary2965.ae_finite_clusters hs)
  have hF : X =ᵐ[μ] fun q => finLift (fun A => finLift (fun B => F A B q) (cluster q.1 y))
      (cluster q.1 0) := by
    filter_upwards [hfin] with q hq
    let A := (hq 0).toFinset
    let B := (hq y).toFinset
    have hA : cluster q.1 0 = (A : Set Site) := (hq 0).coe_toFinset.symm
    have hB : cluster q.1 y = (B : Set Site) := (hq y).coe_toFinset.symm
    have he (hy : y ∈ A) : cluster (Auxiliary59.fullConfig q) y = cluster (Auxiliary59.fullConfig q) 0 :=
      cluster_eq_of_mem (Auxiliary59.old_cluster_subset_full q 0 (hA.symm ▸ Finset.mem_coe.mpr hy))
    simp only [hA, hB, finLift_coe, F, X]
    by_cases hy : y ∈ A
    · simp only [hy, ite_true, he hy, score_self]
    · rw [ite_eq_right hy]
  have hG : (fun q => Y q.1) =ᵐ[μ] fun q =>
      finLift (fun A => finLift (fun B => G A B q) (cluster q.1 y)) (cluster q.1 0) := by
    filter_upwards [hfin] with q hq
    simp only [Y, G, Auxiliary60.pairLift]
    rw [show cluster q.1 0 = ((hq 0).toFinset : Set Site) from (hq 0).coe_toFinset.symm,
      show cluster q.1 y = ((hq y).toFinset : Set Site) from (hq y).coe_toFinset.symm]
    simp only [finLift_coe, Finset.mem_coe]
  change (∫⁻ q, X q ∂μ) = ∫⁻ q, Y q.1 ∂μ
  rw [lintegral_congr_ae hF, lintegral_congr_ae hG,
    Auxiliary59.pair_cluster_atom_lintegral hs 0 y F (fun A _ => by
      unfold F
      split_ifs
      · exact measurable_const
      · exact hmX),
    Auxiliary59.pair_cluster_atom_lintegral hs 0 y G (fun _ _ => measurable_const)]
  refine tsum_congr fun A => tsum_congr fun B => ?_
  simp only [F, G]
  by_cases hy : y ∈ A
  · simp [hy]
  simp only [hy, ite_false]
  let P : Set Config := {ω | cluster ω 0 = (A : Set Site) ∧ cluster ω y = (B : Set Site)}
  by_cases hp : P.Nonempty
  · obtain ⟨ω, hω⟩ := hp
    have hx : 0 ∈ A := Finset.mem_coe.mp (hω.1 ▸ mem_cluster_self ω 0)
    have hyB : y ∈ B := Finset.mem_coe.mp (hω.2 ▸ mem_cluster_self ω y)
    have hAB : Disjoint A B := Finset.disjoint_left.mpr fun z ha hb => by
      have h₁ := cluster_eq_of_mem (hω.1.symm ▸ Finset.mem_coe.mpr ha)
      have h₂ := cluster_eq_of_mem (hω.2.symm ▸ Finset.mem_coe.mpr hb)
      exact hy (Finset.mem_coe.mp (hω.1 ▸ (h₂.symm.trans h₁ ▸ mem_cluster_self ω y)))
    rw [weighted_conditioning L s t hst p A B hAB 0 y hx hyB]
    rw [setLIntegral_const, Measure.prod_prod, measure_univ, mul_one, mul_comm]
  · have he : P = ∅ := Set.not_nonempty_iff_eq_empty.mp hp
    change (∫⁻ q in P ×ˢ Set.univ, X q ∂μ) = ∫⁻ _ in P ×ˢ Set.univ, _ ∂μ
    simp [he]

private theorem rawPair_transport {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    rawPair L s (Auxiliary60.pairLift (seedScore L s t p)) = rawPair L t (score p) := by
  classical
  have hs : (s : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  rw [← edgeMean_rawPair hs _ (measurable_liftPair _) (liftPair_shift _ (seedScore_shift L s t p)),
    ← edgeMean_rawPair ht _ (measurable_score p) (score_shift p)]
  unfold Auxiliary819.edgeMean
  rw [lintegral_tsum, lintegral_tsum]
  · refine tsum_congr fun y => ?_
    rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← seed_contact_transfer hst ht p y]
    congr 1
    exact lintegral_congr fun ω => by
      by_cases hy : y ∈ cluster ω 0
      · simp [hy, cluster_eq_of_mem hy, score_self]
      · simp [hy]
  · exact fun y => (measurable_const.mul (measurable_const.ite
      (Auxiliary2965.measurable_mem 0 y) ((measurable_score p).comp
        ((Bridge.measurable_cluster 0).prodMk (Bridge.measurable_cluster y))))).aemeasurable
  · exact fun y => (measurable_const.mul (measurable_const.ite
      (Auxiliary2965.measurable_mem 0 y) ((measurable_liftPair _).comp
        ((Bridge.measurable_cluster 0).prodMk (Bridge.measurable_cluster y))))).aemeasurable

private theorem pairFin_scaled {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {c : ℝ≥0∞} (hc : c ≠ ⊤)
    (f : Finset Site → Finset Site → ℝ≥0∞) :
    pairFin L b (fun A B => c / ((A.card : ℝ≥0∞) * (B.card : ℝ≥0∞)) * f A B) =
      c * (rawPair L b (Auxiliary60.pairLift f) / den L b) := by
  classical
  simp only [pairFin, rawPair, ← mul_div_assoc]
  congr 1
  unfold rootBracket
  rw [← lintegral_const_mul' _ _ hc]
  apply lintegral_congr_ae
  filter_upwards [Auxiliary2965.ae_finite_clusters hb] with ω hω
  rw [← mul_div_assoc, ← ENNReal.tsum_mul_left]
  congr 1
  refine tsum_congr fun B => ?_
  obtain ⟨x, hx⟩ := B.2.1
  let A' := (hω 0).toFinset
  let B' := (hω x).toFinset
  let V := B.1
  have hA : cluster ω 0 = (A' : Set Site) := (hω 0).coe_toFinset.symm
  have hB : V = (B' : Set Site) := hx.symm.trans (hω x).coe_toFinset.symm
  have ha : A'.Nonempty := ⟨0, Finset.mem_coe.mp (hA ▸ mem_cluster_self ω 0)⟩
  have hb' : B'.Nonempty := ⟨x, Finset.mem_coe.mp ((hx.trans hB) ▸ mem_cluster_self ω x)⟩
  change ((cluster ω 0).encard : ℝ≥0∞) * (V.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) V *
      Auxiliary60.pairLift _ (cluster ω 0) V = c * (mergeRate L (cluster ω 0) V * Auxiliary60.pairLift f (cluster ω 0) V)
  simp only [hA, hB, Auxiliary60.pairLift, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  have hzero : (A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞) ≠ 0 := by
    apply mul_ne_zero
    · exact_mod_cast ha.card_ne_zero
    · exact_mod_cast hb'.card_ne_zero
  have htop : (A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞) ≠ ⊤ :=
    ENNReal.mul_ne_top (by simp) (by simp)
  calc
    _ = ((c / ((A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞))) *
        ((A'.card : ℝ≥0∞) * (B'.card : ℝ≥0∞))) *
        (mergeRate L (A' : Set Site) B' * f A' B') := by ring
    _ = _ := by rw [ENNReal.div_mul_cancel hzero htop]

private theorem liftPair_score (p : ℕ) (A B : Finset Site) (hAB : Disjoint A B)
    (ha : A.Nonempty) :
    score p (A : Set Site) B = ∑ u ∈ A, ∑ v ∈ B, radial p (u - v) := by
  classical
  have hne : (A : Set Site) ≠ (B : Set Site) := by
    obtain ⟨u, hu⟩ := ha
    exact fun he => (Finset.disjoint_left.mp hAB hu) (Finset.mem_coe.mp (he ▸ Finset.mem_coe.mpr hu))
  unfold score
  let f (u v : Site) := radial p (u - v)
  rw [← Finset.tsum_subtype' A (fun u => ∑ v ∈ B, f u v),
    tsum_subtype (A : Set Site) (fun u => ∑ v ∈ B, f u v)]
  refine tsum_congr fun u => ?_
  by_cases hu : u ∈ (A : Set Site)
  · rw [Set.indicator_of_mem hu, ← Finset.tsum_subtype' B (f u), tsum_subtype (B : Set Site) (f u)]
    simp only [hu, true_and, Set.indicator_apply]
    exact tsum_congr fun w => by simp [hne, f]
  · simp [hu]

private theorem liftPair_score_ae {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    rawPair L b (Auxiliary60.pairLift (fun A B => ∑ u ∈ A, ∑ v ∈ B, radial p (u - v))) =
      rawPair L b (score p) := by
  classical
  unfold rawPair rootBracket
  apply lintegral_congr_ae
  filter_upwards [Auxiliary2965.ae_finite_clusters hb] with ω hω
  congr 1
  refine tsum_congr fun B => ?_
  obtain ⟨x, hx⟩ := B.2.1
  let A' := (hω 0).toFinset
  let B' := (hω x).toFinset
  let V := B.1
  have hA : cluster ω 0 = (A' : Set Site) := (hω 0).coe_toFinset.symm
  have hB : V = (B' : Set Site) := hx.symm.trans (hω x).coe_toFinset.symm
  have ha : A'.Nonempty := ⟨0, Finset.mem_coe.mp (hA ▸ mem_cluster_self ω 0)⟩
  have hdisj : Disjoint A' B' := Finset.disjoint_left.mpr fun y hyA hyB => by
    have h₁ : y ∈ cluster ω 0 := hA.symm ▸ Finset.mem_coe.mpr hyA
    have h₂ : y ∈ cluster ω x := (hx.trans hB).symm ▸ Finset.mem_coe.mpr hyB
    exact B.2.2 (hx.symm.trans ((cluster_eq_of_mem h₂).symm.trans (cluster_eq_of_mem h₁)))
  change mergeRate L (cluster ω 0) V * Auxiliary60.pairLift _ (cluster ω 0) V =
    mergeRate L (cluster ω 0) V * score p (cluster ω 0) V
  simp only [hA, hB, Auxiliary60.pairLift, finLift_coe, liftPair_score p A' B' hdisj ha]

end Auxiliary1190

end Z6

end
