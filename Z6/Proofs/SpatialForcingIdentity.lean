module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters

import Z6.Proofs.SpatialForcingIdentityAux
import all Z6.Proofs.GForcingIdentity
import all Z6.Proofs.GForcingIdentityAux
import all Z6.Proofs.SpatialMassFirstDerivative
import all Z6.Evolution.AttachmentNormalization
import all Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Spatial.AttachmentSquareCurvatureAux
import all Z6.Spatial.AttachmentSquareCurvature
import all Z6.Spatial.CurvatureIdentity
import Z6.Evolution.GeneratorAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.FlowVariables
/-!
# Spatial forcing identity

Reroot the differentiated pair of the auxiliary module at its middle cluster, then disintegrate
the two exterior attachments. The lost pair contributes P, and subtracting the joint exterior law
from the product contributes Q.
-/
public section
open Filter MeasureTheory Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary857
noncomputable section
open Classical Auxiliary2965 Auxiliary818
open Auxiliary821 (sqDist)
open Auxiliary819 (rel vol edgeMean)
variable {L : ℕ} {β : ℝ≥0}

-- Reroot the flux of pairs, then sum over the two marked vertices.
private def oneRow (L : ℕ) (A : Finset Site) (ω : Config) :=
  ∑' y : ↥((A : Set Site)ᶜ), ENNReal.ofReal (attachWeight L A y) * cross A (cluster ω y)
private theorem meas_oneRow (A : Finset Site) : Measurable (oneRow L A) := by
  unfold oneRow
  simp only [cross_eq]
  refine Measurable.tsum fun y => measurable_const.mul (Measurable.tsum fun u =>
    Measurable.tsum fun v => ?_)
  by_cases hu : u ∈ A
  · simp only [Finset.mem_coe, hu, true_and]
    exact measurable_const.ite (measurable_mem y v) measurable_const
  · simp [hu]
private theorem oneRow_eq (A : Finset Site) (ω : Config) (h : cluster ω 0 = (A : Set Site)) :
    rowSum L score ω = oneRow L A (closeAt A ω) := by
  rw [row_out L score A ω h (fun b => cross A (cluster (closeAt A ω) b))]
  · rfl
  intro a ha b
  by_cases hb : b ∈ A
  · simp [score, value, rel, ha, hb]
  · simp [score, value, rel, dst, ha, hb, Z6.exterior_cluster ω A h hb]

private theorem mean_oneRow (A : Finset Site) :
    expec L β (oneRow L) A = ENNReal.ofReal (clusterInertia A) * attachMoment L β A 1 +
        (A.card : ℝ≥0∞) * attachSecondMoment L β A := by
  let μ := percolationMeasure L β
  let W (y : Site) := ENNReal.ofReal (attachWeight L A y)
  let f (u y v : Site) (ω : Config) :=
    if v ∈ clusterOff A ω y then sqDist (v-u) else 0
  have hm (u y v) : Measurable (f u y v) := measurable_const.ite
    (Auxiliary47.measurable_clusterOff' A y (measurableSet_mem v)) measurable_const
  have he (ω) : oneRow L A (closeAt A ω) =
      ∑' u : (A : Set Site), ∑' v, ∑' y : ↥((A : Set Site)ᶜ), W y * f u y v ω := by
    unfold oneRow cross
    simp_rw [← ENNReal.tsum_mul_left]
    rw [tsum_comm]
    refine tsum_congr fun u => ?_
    rw [tsum_comm]
    refine tsum_congr fun y => ?_
    rw [tsum_subtype (cluster (closeAt A ω) y) (fun v => W y * sqDist (v-u.val))]
    simp [f, clusterOff_of_notMem (show y.val ∉ A from y.2), indicator_apply, W, mul_ite]
  have hi (u y v) : (∫⁻ ω, f u y v ω ∂μ) = sqDist (v-u) * twoPointOff L β A y v := by
    rw [show f u y v = {ω | v ∈ clusterOff A ω y}.indicator (fun _ => sqDist (v-u)) by
          ext; simp [indicator_apply, f],
      lintegral_indicator (show MeasurableSet {ω | v ∈ clusterOff A ω y} from Auxiliary47.measurable_clusterOff' A y (measurableSet_mem v)),
      setLIntegral_const]
    rfl
  rw [expec, ← Z6.sum_spatialGain, ← Finset.tsum_subtype' A (Z6.spatialGain L β A)]
  simp_rw [he]
  have m (u v : Site) (y : ↥((A : Set Site)ᶜ)) :
      Measurable (fun ω => W y * f u y v ω) := measurable_const.mul (hm ..)
  rw [lintegral_tsum fun u : (A : Set Site) => (Measurable.tsum fun v => Measurable.tsum (m u v)).aemeasurable]
  refine tsum_congr fun u => ?_
  rw [lintegral_tsum fun v => (Measurable.tsum (m u v)).aemeasurable]
  unfold Z6.spatialGain
  refine tsum_congr fun v => ?_
  rw [lintegral_tsum fun y => (m u v y).aemeasurable, attachMeasure, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => by rw [lintegral_const_mul _ (hm _ _ _), hi, mul_left_comm]

private theorem first_eq (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hc : ∀ (A : Finset Site) (E : Set Config), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω 0 = (A : Set Site)} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
          percolationMeasure L β (closeAt A ⁻¹' E)) :
    edgeMean L β (score 0) = clusterAverage L β (finLift fun A =>
      ENNReal.ofReal (clusterInertia A) * attachMoment L β A 1 +
        (A.card : ℝ≥0∞) * attachSecondMoment L β A) := by
  rw [conditioning L score (oneRow L) (fun a b => measurable_const.mul (measurable_score a b))
    (by intros; simp [weighted, score, value, rel, rate, add_mem_cluster_shiftConfig_iff, dst_shift])
    meas_oneRow oneRow_eq hb hc]
  exact congrArg (fun g => clusterAverage L β (finLift g)) (funext mean_oneRow)

variable (L : ℕ)
-- Only distinct exterior clusters survive the positive merger increment.
-- The contraction below adapts the volume calculation in GForcingIdentityAux.
private def apart (A : Finset Site) (ω : Config) :=
  ∑' y : ↥((A : Set Site)ᶜ), ∑' b : ↥((A : Set Site)ᶜ),
    ENNReal.ofReal (attachWeight L A y) * ENNReal.ofReal (attachWeight L A b) * score y b ω

private theorem measurable_apart (A : Finset Site) : Measurable (apart L A) :=
  Measurable.tsum fun _ => Measurable.tsum fun _ => measurable_const.mul (measurable_score _ _)

private theorem total_out (x y : Site) (A : Finset Site) (ω : Config) (hx : cluster ω x = (A : Set Site)) :
    total L false x y ω = if y ∈ A then 0 else
      ∑' b : ↥((A : Set Site)ᶜ), ENNReal.ofReal (attachWeight L A b) * score y b ω := by
  by_cases hy : y ∈ A
  · simp [total, partRow, term, rel, hx, hy]
  rw [ite_eq_right hy, total, tsum_comm]
  simp_rw [← Auxiliary819.weight_eq]
  rw [tsum_subtype (A : Set Site)ᶜ (fun b => (∑' a : (A : Set Site), rate L a b) * score y b ω)]
  refine tsum_congr fun b => ?_
  by_cases hb : b ∈ A
  · simp [partRow, term, rel, hx, hb]
  rw [indicator_of_mem (show b ∈ (A : Set Site)ᶜ from hb), ← ENNReal.tsum_mul_right,
    tsum_subtype (A : Set Site) (fun a => rate L a b * score y b ω)]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ A <;> by_cases he : b ∈ cluster ω y <;>
    simp [partRow, term, score, value, rel, hx, hy, ha, hb, he, dst, cross_symm]

private theorem row_apart (A : Finset Site) (ω : Config) (h : cluster ω 0 = (A : Set Site)) :
    rowSum L (total L false) ω = apart L A (closeAt A ω) := by
  rw [row_out L _ A ω h (fun y =>
    ∑' b : ↥((A : Set Site)ᶜ), ENNReal.ofReal (attachWeight L A b) * score y b ω)
    (fun a ha y => total_out L a y A ω ha)]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun b => ?_
  simp only [score, value, rel, dst, Z6.exterior_cluster ω A h (show a.val ∉ A from a.2),
    Z6.exterior_cluster ω A h (show b.val ∉ A from b.2), mul_assoc]

-- The negative increment removes the pair itself. Summing over the two
-- marked bonds gives the square of the merger rate in the displacement loss.
private theorem loss_row (ω : Config) (x y : Site) :
    total L true x y ω = if y ∈ cluster ω x then 0
      else mergeRate L (cluster ω x) (cluster ω y) * dst ω x y := by
  by_cases hy : y ∈ cluster ω x
  · simp [total, partRow, term, rel, hy]
  rw [ite_eq_right hy, mergeRate, ← ENNReal.tsum_mul_right, tsum_subtype (cluster ω x)
    (fun a => (∑' b : cluster ω y, rate L a b) * dst ω x y)]
  refine tsum_congr fun a => ?_
  by_cases ha : a ∈ cluster ω x
  · rw [indicator_of_mem ha, ← ENNReal.tsum_mul_right, tsum_subtype (cluster ω y)
        (fun b => rate L a b * dst ω x y)]
    exact tsum_congr fun b => by simp [partRow, term, rel, hy, ha, indicator_apply]
  · simp [partRow, term, rel, ha]

private theorem loss_sum (ω : Config) :
    rowSum L (total L true) ω =
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        mergeRate L (cluster ω 0) B ^ 2 * cross (cluster ω 0) B := by
  let A := cluster ω 0
  let G (B : Set Site) := mergeRate L A B * cross A B
  have e : rowSum L (total L true) ω =
      ∑' a : A, ∑' b : ↥(Aᶜ), rate L a b * G (cluster ω b) := by
    refine tsum_congr fun a => ?_
    rw [tsum_subtype Aᶜ (fun b => rate L a b * G (cluster ω b))]
    exact tsum_congr fun b => by
      have ha : cluster ω a = A := cluster_eq_of_mem a.2
      by_cases hb : b ∈ A <;> simp [weighted, loss_row, dst, ha, hb, G]
  rw [e, tsum_comm]
  change (∑' b : {b : Site // b ∉ cluster ω 0}, ∑' a : A, rate L a b * G (cluster ω b)) = _
  rw [← (Z6.clusterOutsideEquiv ω 0).tsum_eq, tsum_sigma']
  refine tsum_congr fun B => ?_
  rw [tsum_comm, sq, mul_assoc, mergeRate, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun a => ?_
  rw [← ENNReal.tsum_mul_right]
  refine tsum_congr fun b => ?_
  have hB : cluster ω b = B.1 := by
    rcases B.2.1 with ⟨u, hu⟩
    exact (cluster_eq_of_mem (hu.symm ▸ b.2)).trans hu
  change rate L a b * G (cluster ω b) = _
  rw [hB]; rfl

private theorem loss_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    edgeMean L β (total L true 0) = lossPSpatial L β := by
  have hs (ω : Config) (u v z : Site) :
      weighted L (total L true) (shiftConfig z ω) (u+z) (v+z) =
        weighted L (total L true) ω u v := by
    simp only [weighted, rate, add_sub_add_right_eq_sub, loss_row, add_mem_cluster_shiftConfig_iff,
      dst_shift]
    rw [cluster_shiftConfig, cluster_shiftConfig, Auxiliary45.mergeRate_shift]
  rw [reroot L _ (fun a b => measurable_const.mul (measurable_total L a b true)) hs hb,
    lossPSpatial]
  have hp (z) : ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * lossPDisp L β z =
      ∫⁻ ω, sqDist z * Auxiliary47.pSection L β z ω ∂percolationMeasure L β := by
    rw [lintegral_const_mul'' _ (Auxiliary47.pSection_aemeasurable hb z),
      lintegral_congr_ae (Auxiliary47.pSection_eq_raw_ae hb z)]
    rfl
  simp_rw [hp]
  have hm (z) : AEMeasurable (fun ω => sqDist z * Auxiliary47.pSection L β z ω) (percolationMeasure L β) :=
    aemeasurable_const.mul (Auxiliary47.pSection_aemeasurable hb z)
  rw [← lintegral_tsum hm]
  apply lintegral_congr_ae
  filter_upwards [ae_all_iff.2 (Auxiliary47.pSection_eq_raw_ae hb)] with ω hw
  simp only [loss_sum, hw, div_eq_mul_inv, ← mul_assoc (sqDist _) _ (_⁻¹), vol, size]
  rw [ENNReal.tsum_mul_right]
  congr 1
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun B => ?_
  simp_rw [mul_left_comm (sqDist _) (mergeRate _ _ _ ^ 2), ENNReal.tsum_mul_left]
  congr 1
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun u => ?_
  rw [tsum_comm]
  exact tsum_congr fun v => by simp [mul_ite]

variable {L}
private abbrev Outside (A : Finset Site) := ↥((A : Set Site)ᶜ)
private abbrev w (L : ℕ) (A : Finset Site) (x : Site) := ENNReal.ofReal (attachWeight L A x)
private def joint (L : ℕ) (β : ℝ≥0) (A : Finset Site) (x y u v : Site) :=
  percolationMeasure L β {ω | u ∈ clusterOff A ω x ∧ v ∈ clusterOff A ω y ∧ y ∉ clusterOff A ω x}
private theorem deficit_split (A : Finset Site) (x y u v : Site) :
    twoPointOff L β A x u * twoPointOff L β A y v =
      joint L β A x y u v + ENNReal.ofReal (vertexDeficit L β A x u y v) := by
  have h := Auxiliary47.vertexDeficit_nonneg L β A x u y v
  have hf : twoPointOff L β A x u * twoPointOff L β A y v ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hj : joint L β A x y u v ≠ ⊤ := measure_ne_top _ _
  apply (ENNReal.toReal_eq_toReal_iff' hf (ENNReal.add_ne_top.2 ⟨hj, ENNReal.ofReal_ne_top⟩)).mp
  rw [ENNReal.toReal_add hj ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal h, vertexDeficit]
  unfold joint; ring

private theorem joint_sum (A : Finset Site) (x y : Outside A) :
    (∫⁻ ω, score x y (closeAt A ω) ∂percolationMeasure L β) =
    ∑' u, ∑' v, sqDist (v-u) * joint L β A x y u v := by
  let E (u v : Site) : Set Config :=
    {ω | u ∈ clusterOff A ω x ∧ v ∈ clusterOff A ω y ∧ y.val ∉ clusterOff A ω x}
  have hm (u v) : MeasurableSet (E u v) := by
    have hm (a b : Site) : MeasurableSet {ω | b ∈ clusterOff A ω a} :=
      Auxiliary47.measurable_clusterOff' A a (measurableSet_mem b)
    exact (hm x u).inter ((hm y v).inter (hm x y).compl)
  let f (u v : Site) := (E u v).indicator (fun _ => sqDist (v-u))
  have h (ω) : score x y (closeAt A ω) = ∑' u, ∑' v, f u v ω := by
    by_cases hy : y.val ∈ cluster (closeAt A ω) x
    · simp [score, value, rel, hy, f, E, clusterOff_of_notMem (show x.val ∉ A from x.2)]
    simp [score, value, rel, hy, dst, cross_eq, f, E, indicator_apply,
      clusterOff_of_notMem (show x.val ∉ A from x.2), clusterOff_of_notMem (show y.val ∉ A from y.2)]
  have mf (u v) : Measurable (f u v) := measurable_const.indicator (hm u v)
  simp_rw [h]
  rw [lintegral_tsum fun u => (Measurable.tsum (mf u)).aemeasurable]
  refine tsum_congr fun u => ?_
  rw [lintegral_tsum fun v => (mf u v).aemeasurable]
  refine tsum_congr fun v => ?_
  unfold f
  rw [lintegral_indicator (hm u v), setLIntegral_const]
  rfl

private theorem mean_apart (A : Finset Site) :
    expec L β (apart L) A = ∑' x : Outside A, ∑' y : Outside A, w L A x * w L A y *
      ∑' u, ∑' v, sqDist (v-u) * joint L β A x y u v := by
  have hm (x y : Outside A) : Measurable (fun ω => w L A x * w L A y * score x y (closeAt A ω)) :=
    measurable_const.mul ((measurable_score _ _).comp (measurable_closeAt A))
  rw [expec]
  unfold apart
  rw [lintegral_tsum fun x => (Measurable.tsum (hm x)).aemeasurable]
  refine tsum_congr fun x => ?_
  rw [lintegral_tsum fun y => (hm x y).aemeasurable]
  refine tsum_congr fun y => ?_
  rw [← joint_sum A x y, lintegral_const_mul _ (show Measurable (fun ω => score x y (closeAt A ω))
    from (measurable_score _ _).comp (measurable_closeAt A))]

private theorem line_sum (f : Site → Site → ℝ) (z : Site)
    (h : Summable (fun p : Site × Site => f p.1 p.2)) :
    Summable (fun u => f u (u+z)) := by
  have hi : Function.Injective (fun u : Site => (u, u+z)) := fun _ _ h => congrArg Prod.fst h
  exact h.comp_injective hi

private theorem q_term (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (z x y : Site) :
    ENNReal.ofReal (attachWeight L A x * attachWeight L A y *
      ∑' u, vertexDeficit L β A x u y (u+z)) = w L A x * w L A y *
      ∑' u, ENNReal.ofReal (vertexDeficit L β A x u y (u+z)) := by
  have hu := line_sum (fun a b => vertexDeficit L β A x a y b) z
    (Auxiliary47.offDeficit_one_eq_tsum_vertex hb A x y).1
  rw [ENNReal.ofReal_mul (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L A y)),
    ENNReal.ofReal_mul (attachWeight_nonneg L A x),
    ENNReal.ofReal_tsum_of_nonneg (fun u => Auxiliary47.vertexDeficit_nonneg L β A x u y (u+z)) hu]

private theorem q_section (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (z : Site) :
    ENNReal.ofReal (Auxiliary47.qDispAt L β A z) =
      ∑' x : {x : Site // x ∉ A}, ∑' y : {x : Site // x ∉ A}, w L A x * w L A y *
        ∑' u, ENNReal.ofReal (vertexDeficit L β A x u y (u+z)) := by
  let S := Auxiliary47.attachCandidatesOff L A
  let f (x y : {x : Site // x ∉ A}) := attachWeight L A x * attachWeight L A y *
    ∑' u, vertexDeficit L β A x u y (u+z)
  have hf (x y) : 0 ≤ f x y :=
    mul_nonneg (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L A y))
      (tsum_nonneg fun u => Auxiliary47.vertexDeficit_nonneg L β A x u y (u+z))
  have h1 (x : {x : Site // x ∉ A}) : Summable (f x) := summable_of_ne_finset_zero
    (s := S) fun y hy => by simp [f, Auxiliary47.attachWeight_zero_of_notMem_off L A y hy]
  have h2 : Summable (fun x => ∑' y, f x y) := summable_of_ne_finset_zero
    (s := S) fun x hx => by simp [f, Auxiliary47.attachWeight_zero_of_notMem_off L A x hx]
  change ENNReal.ofReal (∑' x, ∑' y, f x y) = _
  rw [ENNReal.ofReal_tsum_of_nonneg (fun x => tsum_nonneg (hf x)) h2]
  refine tsum_congr fun x => ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (hf x) (h1 x)]
  refine tsum_congr fun y => ?_
  exact q_term hb A z x y

private theorem quad {X Y : Type} (f : X → X → Y → Y → ℝ≥0∞) :
    (∑' x, ∑' y, ∑' u, ∑' v, f x y u v) = ∑' u, ∑' v, ∑' x, ∑' y, f x y u v := by
  have h := tsum_comm (f := fun (p : X × X) (q : Y × Y) => f p.1 p.2 q.1 q.2)
  simpa only [tsum_prod'] using h

-- Work in the nonnegative extended reals until finiteness of the full
-- product moment gives finiteness of both the distinct part and the deficit.
private def qMoment (L : ℕ) (β : ℝ≥0) (A : Finset Site) :=
  ∑' z, sqDist z * ENNReal.ofReal (Auxiliary47.qDispAt L β A z)
private theorem q_expand (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    qMoment L β A = ∑' x : Outside A, ∑' y : Outside A, w L A x * w L A y *
      ∑' u, ∑' v, sqDist (v-u) * ENNReal.ofReal (vertexDeficit L β A x u y v) := by
  unfold qMoment
  simp_rw [q_section hb A, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun x => ?_
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  rw [tsum_comm]
  refine tsum_congr fun u => ?_
  conv_rhs => rw [← (Equiv.addLeft u).tsum_eq]
  exact tsum_congr fun z => by simp [mul_left_comm]

private theorem row_expand (A : Finset Site) :
    Z6.rowDisplacementMoment L β A =
      ∑' x : Outside A, ∑' y : Outside A, w L A x * w L A y *
        ∑' u, ∑' v, sqDist (v-u) * (twoPointOff L β A x u * twoPointOff L β A y v) := by
  rw [Z6.rowDisplacementMoment, tsum_prod']
  simp_rw [← ENNReal.tsum_mul_left]
  symm
  rw [quad (fun (x y : Outside A) u v => w L A x * w L A y *
    (sqDist (v-u) * (twoPointOff L β A x u * twoPointOff L β A y v)))]
  refine tsum_congr fun u => tsum_congr fun v => ?_
  change _ = sqDist (u-v) * (attachMeasure L β A u * attachMeasure L β A v)
  rw [flip u v, attachMeasure, attachMeasure, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => by unfold w; ac_rfl
private theorem row_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    Z6.rowDisplacementMoment L β A = expec L β (apart L) A + qMoment L β A := by
  rw [row_expand, mean_apart, q_expand hb]
  simp_rw [deficit_split, mul_add, tsum_add, mul_add, tsum_add]

private theorem average_atoms (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Finset Site → ℝ≥0∞) :
    clusterAverage L β (finLift f) = ∑' A, Auxiliary105.bracketAtom L β A * f A := by
  unfold clusterAverage
  rw [lintegral_comp_cluster_eq_tsum hb (fun K => finLift f K / (K.encard : ℝ≥0∞))]
  refine tsum_congr fun A => ?_
  simp only [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    Auxiliary105.bracketAtom, div_eq_mul_inv]
  ac_rfl
private abbrev square (L : ℕ) (β : ℝ≥0) :=
  clusterAverage L β (finLift (Z6.rowDisplacementMoment L β))
private theorem square_fin (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    square L β < ⊤ := by
  rw [square, average_atoms hb]
  apply lt_of_eq_of_lt _ (Auxiliary105.square_radial_lt_top hL hb)
  rw [tsum_prod']
  refine tsum_congr fun A => ?_
  rw [Z6.rowDisplacementMoment, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun p => mul_left_comm _ _ _

private def qRow (L : ℕ) (β : ℝ≥0) (z : Site) :=
  clusterAverage L β (finLift fun A => ENNReal.ofReal (Auxiliary47.qDispAt L β A z))
private theorem q_real (hb : (β : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    (qRow L β z).toReal = lossQDisp L β z := by
  let F (K : Set Site) := finLift (fun A => ENNReal.ofReal (Auxiliary47.qDispAt L β A z)) K /
    (K.encard : ℝ≥0∞)
  have ha : ∀ᵐ ω ∂percolationMeasure L β, F (cluster ω 0) < ⊤ := by
    refine ae_of_all _ fun ω => ENNReal.div_lt_top ?_ (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
    unfold finLift
    split <;> simp
  rw [Auxiliary47.lossQDisp_eq_average_qDispAt, clusterAverageReal]
  change (∫⁻ ω, F (cluster ω 0) ∂percolationMeasure L β).toReal = _
  rw [← integral_toReal (aemeasurable_comp_cluster' hb F) ha]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  simp only [F, ENNReal.toReal_div, finLift]
  split <;> simp [ENNReal.toReal_ofReal (Auxiliary47.qDispAt_nonneg _ _ _ _)]

private theorem square_split (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hc : ∀ (A : Finset Site) (E : Set Config), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω 0 = (A : Set Site)} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
          percolationMeasure L β (closeAt A ⁻¹' E)) :
    square L β = gain L β + ∑' z, sqDist z * qRow L β z := by
  rw [square, gain, conditioning L _ _ (meas_grow L) (grow_shift L)
    (measurable_apart L) (row_apart L) hb hc]
  simp only [qRow, average_atoms hb, row_eq hb, mul_add, tsum_add]
  congr 1
  simp_rw [qMoment, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  exact tsum_congr fun _ => tsum_congr fun _ => mul_left_comm _ _ _

private theorem weighted_sum (f : Site → ℝ≥0∞) (hf : (∑' z, sqDist z * f z) < ⊤) :
    HasSum (fun z => ‖latticeEuclid z‖ ^ 2 * (f z).toReal)
      (∑' z, sqDist z * f z).toReal := by
  let g (z : Site) := sqDist z * f z
  have h : HasSum (fun z => (g z).toReal) (∑' z, g z).toReal := by
    rw [ENNReal.tsum_toReal_eq fun z => ((le_tsum g z).trans_lt hf).ne]
    exact (ENNReal.summable_toReal hf.ne).hasSum
  convert h using 1
  funext z
  dsimp only [g]
  rw [ENNReal.toReal_mul, sqDist, ENNReal.toReal_ofReal (sq_nonneg _)]

private theorem weighted_loss (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : square L β < ⊤) (hs : square L β = gain L β + ∑' z, sqDist z * qRow L β z)
    (hp : lossPSpatial L β < ⊤) :
    HasSum (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z)
      ((lossPSpatial L β).toReal + 2 * ((square L β).toReal - (gain L β).toReal)) := by
  rw [hs] at hf ⊢
  obtain ⟨h₁,h₂⟩ := ENNReal.add_lt_top.1 hf
  rw [ENNReal.toReal_add h₁.ne h₂.ne, add_sub_cancel_left]
  have h := (weighted_sum (lossPDisp L β) hp).add ((weighted_sum (qRow L β) h₂).mul_left 2)
  convert h using 1 <;> try rfl
  funext z
  simp only [q_real hb, lossRDisp]
  ring

private abbrev B (L : ℕ) (β : ℝ≥0) (A : Finset Site) :=
  ENNReal.ofReal (clusterInertia A) * attachMoment L β A 1 + (A.card : ℝ≥0∞) * attachSecondMoment L β A
private abbrev H (A : Finset Site) := (A.card : ℝ≥0∞) * ENNReal.ofReal (clusterInertia A)
private abbrev center (L : ℕ) (β : ℝ≥0) (A : Finset Site) :=
  ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
    ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
      ‖attachFirstMoment L β A‖ ^ 2
private theorem center_row (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (hf : Z6.rowDisplacementMoment L β A < ⊤) :
    let c := flowG L β * chiReal L β
    center L β A = 1/2 * (Z6.rowDisplacementMoment L β A).toReal -
      c * (B L β A).toReal + c ^ 2 * (H A).toReal := by
  intro c
  have hS : attachMoment L β A 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (susceptibility_lt_top hb).ne) (Auxiliary49.attachMoment_one_le hL β A)
  have hT := Z6.secondMoment_lt_top hL hb A hf
  have hI : 0 ≤ clusterInertia A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  rw [Z6.row_variance hL hb A hf, B, H, center,
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hS)
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) hT.ne)]
  simp only [c, ENNReal.toReal_mul, ENNReal.toReal_ofReal hI, ENNReal.toReal_natCast]
  ring

-- The same integrable majorants justify the signed bracket and its expansion.
private theorem center_average (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hf : square L β < ⊤)
    (hB : clusterAverage L β (finLift (B L β)) < ⊤)
    (hH : clusterAverage L β (finLift H) < ⊤) :
    let c := flowG L β * chiReal L β
    Integrable (fun ω => finLift (center L β) (cluster ω 0) / (vol ω 0).toReal)
      (percolationMeasure L β) ∧
    clusterAverageReal L β (finLift (center L β)) =
      1/2 * (square L β).toReal - c * (clusterAverage L β (finLift (B L β))).toReal +
      c ^ 2 * (clusterAverage L β (finLift H)).toReal := by
  intro c
  let R := Z6.rowDisplacementMoment L β
  let g (f : Finset Site → ℝ≥0∞) (ω : Config) :=
    finLift (fun A => (f A).toReal) (cluster ω 0) / (vol ω 0).toReal
  let μ := percolationMeasure L β
  have hr := Z6.clusterAverage_real hb R hf
  have hi := Z6.clusterAverage_real hb (B L β) hB
  have hh := Z6.clusterAverage_real hb H hH
  have i₁ : Integrable (fun ω => (1/2:ℝ) * g R ω) μ := hr.1.const_mul _
  have i₂ : Integrable (fun ω => c * g (B L β) ω) μ := hi.1.const_mul _
  have i₃ : Integrable (fun ω => c ^ 2 * g H ω) μ := hh.1.const_mul _
  let f (ω : Config) := finLift (center L β) (cluster ω 0) / (vol ω 0).toReal
  have h : f =ᵐ[μ] fun ω => 1/2 * g R ω - c * g (B L β) ω + c ^ 2 * g H ω := by
    have ha := ae_lt_top' (aemeasurable_comp_cluster' hb
      (fun C => finLift R C / (C.encard : ℝ≥0∞))) hf.ne
    filter_upwards [ae_finite_clusters hb, ha] with ω hω ht
    let A := (hω 0).toFinset
    have he : cluster ω 0 = (A : Set Site) := (hω 0).coe_toFinset.symm
    simp only [f, g, he, vol, size, finLift_coe, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe] at ht ⊢
    have hA : R A < ⊤ := by
      by_contra! htop
      simp [top_unique htop, div_eq_mul_inv, ENNReal.top_mul] at ht
    rw [center_row hL hb A hA]
    dsimp only [c, R]
    ring
  refine ⟨((i₁.sub i₂).add i₃).congr h.symm, ?_⟩
  change (∫ ω, f ω ∂μ) = _
  have hi₁₂ : Integrable (fun ω => 1/2 * g R ω - c * g (B L β) ω) μ := i₁.sub i₂
  rw [integral_congr_ae h, integral_add hi₁₂ i₃, integral_sub i₁ i₂,
    integral_const_mul, integral_const_mul, integral_const_mul]
  exact congrArg₂ (· + ·) (congrArg₂ (· - ·) (congrArg ((1/2:ℝ) * ·) hr.2)
    (congrArg (c * ·) hi.2)) (congrArg (c ^ 2 * ·) hh.2)

private abbrev mass (L : ℕ) (b : ℝ) := (spatialSecondMoment L b.toNNReal).toReal

private theorem mass_rate (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hχd : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) β)
    (ht : HasDerivWithinAt (flowTime L) (flowG L β * chiReal L β) (Ici 0) β)
    {d : ℝ} (hd : HasDerivWithinAt (mass L) d (Ici 0) β) (hs : 0 < flowS L β)
    (hg : flowG L β ≠ 0) :
    d = (2 + uRate L β) * (flowG L β * chiReal L β) * mass L β := by
  have hχ : 0 < chiReal L β := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  have hχ' : derivWithin (chiReal L) (Ici 0) β = flowG L β * chiReal L β ^ 2 := by
    rw [flowG, div_mul_cancel₀ _ (pow_ne_zero _ hχ.ne')]
  have hmass : mass L β ≠ 0 := by
    intro h
    change 0 < mass L β / chiReal L β / chiReal L β at hs
    simp [h] at hs
  have he := ((hd.div hχd.hasDerivWithinAt hχ.ne').div hχd.hasDerivWithinAt hχ.ne').log hs.ne'
  have hu := uniqueDiffOn_Ici (0 : ℝ) β β.coe_nonneg
  have hv := he.derivWithin hu
  change derivWithin (fun t => Real.log (flowS L t)) (Ici 0) β = _ at hv
  rw [uRate, timeDeriv, ht.derivWithin hu, hv]
  simp only [Pi.div_apply, hχ']
  field_simp
  ring

private theorem normalize (s G χ u g p w d : ℝ) (hd : 0 < G ^ 2 * χ ^ 2 * s)
    (he : d = (2 + u) * (G * χ) * s) :
    (2 * g - p) / (G ^ 2 * χ ^ 2 * s) - 6 - 4 * u =
    (4 * (1/2 * w - G * χ * d + (G * χ)^2 * (s / 2)) - (p + 2 * (w-g))) /
      (G ^ 2 * χ ^ 3 * (s / χ)) := by
  have hχ : χ ≠ 0 := by intro h; simp [h] at hd
  rw [show G ^ 2 * χ ^ 3 * (s / χ) = G ^ 2 * χ ^ 2 * s by field_simp, he]
  generalize h : G ^ 2 * χ ^ 2 * s = a at hd ⊢
  field_simp
  rw [← h]
  ring

end
end Auxiliary857
open Auxiliary857

set_option linter.unusedVariables false in
/-- The merger and independence premises supply susceptibility differentiability. Independence also
conditions both the pair and the triple. Truncation and uniform integrability supply agreement in
free boxes and the second volume moment. The first derivative premise identifies the
differentiated quantity and the definition premise supplies the positive denominator and the time
change. -/
theorem spatial_forcing_identity_of_inputs
    (h_merger_generator_deriv : ∀ (Λ : Type*) (instF : Fintype Λ) (instD : DecidableEq Λ) (J : Sym2 Λ → ℝ)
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
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
      (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (h_spatial_forcing_definition_identity : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
      let denom := flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β
      (∀ᶠ b in 𝓝[Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Ici 0) b) →
      DifferentiableWithinAt ℝ (derivWithin s₂ (Ici 0)) (Ici 0) β →
      spatialSecondMoment L β < ⊤ ∧ susceptibility L β < ⊤ ∧
      0 < denom ∧ 0 < flowS L β ∧
      s₂ β = chiReal L β * corrLength L β ^ 2 ∧
      s₂ β = chiReal L β ^ 2 * flowS L β ∧
      HasDerivWithinAt (flowTime L) (flowG L β * chiReal L β) (Ici 0) β ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Ici 0) β ∧
      uRate L β = timeDeriv L (fun b => Real.log (flowS L b)) β ∧
      ∀ F_S : ℝ,
        F_S = derivWithin (derivWithin s₂ (Ici 0)) (Ici 0) β / denom - 6 - 4 * uRate L β ↔
          HasDerivWithinAt (derivWithin s₂ (Ici 0))
            ((F_S + 6 + 4 * uRate L β) * denom) (Ici 0) β)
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
    (h_spatial_mass_first_derivative : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      spatialSecondMoment L β =
        2 * clusterAverage L β (finLift fun A =>
          (A.card : ℝ≥0∞) * ENNReal.ofReal (clusterInertia A)) ∧
      clusterAverage L β (finLift fun A => ENNReal.ofReal (clusterInertia A) * attachMoment L β A 1 +
        (A.card : ℝ≥0∞) * attachSecondMoment L β A) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (spatialSecondMoment L b.toNNReal).toReal)
        (clusterAverage L β (finLift fun A =>
          ENNReal.ofReal (clusterInertia A) * attachMoment L β A 1 +
            (A.card : ℝ≥0∞) * attachSecondMoment L β A)).toReal
        (Set.Ici 0) β)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
    (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
    DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
    Integrable (fun ω => finLift (fun A =>
        ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
            ((attachSecondMoment L β A).toReal - flowG L β * chiReal L β * clusterInertia A) -
          ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
    Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) ∧
    derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β =
      (4 * clusterAverageReal L β (finLift fun A =>
            ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                ((attachSecondMoment L β A).toReal -
                  flowG L β * chiReal L β * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2) -
          ∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
        (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β) := by
  intro s₂
  have hag : ∀ (ω : Auxiliary2965.Config) (x : Auxiliary2965.Site), (cluster ω x).Finite →
      ∀ᶠ n in atTop, cluster (Auxiliary818.window (Auxiliary818.boxSites n) ω) x = cluster ω x := by
    apply Auxiliary819.agree_of_box (L := L)
    intro n R x ω hm hr
    have h := ((h_box_truncation L).1 n R x ω hm).2 hr
    convert h using 2
    funext e
    classical
    unfold Auxiliary818.window
    exact if_congr (forall_congr' fun a => forall_congr' fun _ => Auxiliary818.mem_boxSites n a) rfl rfl
  have hm₂ (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) : volumeMoment L b 2 < ⊤ :=
    Auxiliary819.second_moment_of_tail ((h_subcritical_uniform_integrability L hL b hb).2.1 2)
  have hfirst (t : ℝ≥0) (ht : (t : ℝ≥0∞) < criticalIntensity L) :
      HasDerivWithinAt s₂ (Auxiliary819.edgeMean L t (Auxiliary857.score 0)).toReal (Ici 0) t := by
    rw [Auxiliary857.first_eq ht (fun A => h_cluster_conditioning_indep L t A 0)]
    exact (h_spatial_mass_first_derivative L hL t ht).2.2
  have hev : ∀ᶠ t in 𝓝[Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Ici 0) t := by
    have hcont : Continuous (fun t : ℝ => (t.toNNReal : ℝ≥0∞)) :=
      ENNReal.continuous_coe.comp continuous_real_toNNReal
    have h₀ : ((β : ℝ).toNNReal : ℝ≥0∞) < criticalIntensity L := by simpa
    filter_upwards [self_mem_nhdsWithin, (hcont.continuousWithinAt
      (s := Ici 0) (x := (β : ℝ))).eventually (gt_mem_nhds h₀)] with t ht hs
    simpa only [Real.coe_toNNReal t ht] using (hfirst t.toNNReal hs).differentiableWithinAt
  obtain ⟨hp, -, hd⟩ := second_deriv L s₂ hag hm₂ hL hβ hfirst
  rw [Auxiliary857.loss_eq L hβ] at hp hd
  have hd₂ := hd.differentiableWithinAt
  obtain ⟨hfin, -, hden, hS, -, -, ht, -⟩ :=
    h_spatial_forcing_definition_identity L hL β hβ0 hβ hev hd₂
  have hg : flowG L β ≠ 0 := by intro h; simp [h] at hden
  have hχd := (attachment_normalization_of_inputs h_merger_generator_deriv
    h_cluster_conditioning_indep hL hβ).2.1.differentiableWithinAt
  obtain ⟨hH, hB, hd₁⟩ := h_spatial_mass_first_derivative L hL β hβ
  have hrate := mass_rate hβ hχd ht hd₁ hS hg
  have hs : s₂ β = 2 * (clusterAverage L β (finLift H)).toReal := by
    simp only [s₂, Real.toNNReal_coe, hH, ENNReal.toReal_mul, ENNReal.toReal_ofNat]
  have hHf : clusterAverage L β (finLift H) < ⊤ := by
    rw [hH] at hfin
    exact lt_of_le_of_lt (le_mul_of_one_le_left' (by norm_num : (1:ℝ≥0∞) ≤ 2)) hfin
  have hf := square_fin hL hβ
  have hsplit := square_split hβ (fun A => h_cluster_conditioning_indep L β A 0)
  have hR := weighted_loss hβ hf hsplit hp
  obtain ⟨hi, hc⟩ := center_average hL hβ hf hB hHf
  refine ⟨hev, hd₂, hi, hR.summable, ?_⟩
  change derivWithin (derivWithin s₂ (Ici 0)) (Ici 0) β /
      (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β =
    (4 * clusterAverageReal L β (finLift (center L β)) -
      ∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
      (flowG L β ^ 2 * chiReal L β ^ 3 * (s₂ β / chiReal L β))
  rw [hd.derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg), hR.tsum_eq, hc,
    show (clusterAverage L β (finLift H)).toReal = s₂ β / 2 by linarith only [hs]]
  exact Auxiliary857.normalize _ _ _ _ _ _ _ _ hden hrate

end Z6
