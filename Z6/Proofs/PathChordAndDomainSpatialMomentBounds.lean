module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters

import all Z6.Proofs.PathChordAndDomainSpatialMomentBoundsAux
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import all Z6.Proofs.FixedPathChordTwoContactReductionAux
import all Z6.Proofs.CycleGeneratorChordBound
import all Z6.Proofs.CycleGeneratorChordBoundAux
import all Z6.Proofs.TwoEndDeficitAndPathChordBoundsAux
import all Z6.Proofs.PathAndAttachmentSpatialMomentBoundsAux
import all Z6.Proofs.PathAndAttachmentSpatialMomentBounds
import Z6.Proofs.CollapsedPathDomainChangeTailBoundsAux
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux2
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux2
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux5
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Foundations.TwoPoint.Translation

/-!
# Spatial moments of path chords and exterior domain change

The two switches and the cut below adapt FixedPathChordTwoContactReductionAux to keep the spatial
weight on the two end labels. The domain estimate uses the pointwise identity and the path
collapse. Both estimates use the pair moments. No generator differentiation is needed for these
absolute bounds.
-/
public section
open Classical MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary582
noncomputable section
open Auxiliary556 (Ω Test Exterior Switch valid valid_meas before siteWeight left_expand pair_meas
  pairSum collapse rooted component included rightFn)
open Auxiliary537 (countR count_meas pre pre_meas switch_R bij cutAt cut_inj cut_prod)
variable {L n d k : ℕ} {β : ℝ≥0}

private def num (L : ℕ) (W : Site → ℝ≥0∞) (F B : Shape) (b x y c : Site) :=
  Auxiliary367.J L x y * mergeRate L F B * W (b-c)

private def test (L : ℕ) (W : Site → ℝ≥0∞) (k : ℕ) : Test ℝ≥0∞ :=
  fun F b x η => ∑' B : Shape, if Disjoint F B then
    ∑ y ∈ B, ∑ c ∈ B, num L W F B b x y c * countR k B y c η else 0

private theorem ext_test (L : ℕ) (W : Site → ℝ≥0∞) (k : ℕ) :
    Exterior (test L W k) := by
  constructor
  · intro F b x
    exact Measurable.tsum fun B => Measurable.ite (MeasurableSet.const _)
      (Finset.measurable_fun_sum _ fun y _ => Finset.measurable_fun_sum _ fun c _ =>
        (count_meas k B y c).const_mul _) measurable_const
  intro F b x η z
  unfold test
  rw [← (Equiv.addRight z).finsetCongr.tsum_eq]
  refine tsum_congr fun B => ?_
  have hi : Function.Injective (fun t : Site => t + z) := add_left_injective z
  have hd : Disjoint (F.image (· + z)) (B.image (· + z)) ↔ Disjoint F B := by
    rw [Finset.disjoint_image hi]
  have he : (Equiv.addRight z).finsetCongr B = B.image (· + z) := by
    simp [Equiv.finsetCongr, Finset.map_eq_image]
  simp only [he,
    hd, Finset.sum_image hi.injOn, num, Auxiliary367.J, Finset.coe_image, Auxiliary45.mergeRate_shift,
    add_sub_add_right_eq_sub,
    countR, cluster_shiftConfig, hi.image_injective.eq_iff, Auxiliary533.pivotal_shift]

private def initTest (L : ℕ) (W : Site → ℝ≥0∞) (k : ℕ) : Test ℝ≥0∞ :=
  fun F b x ω => ∑' B : Shape, if Disjoint F B then
    ∑ y ∈ B, ∑ c ∈ B, num L W F B b x y c * pre L k B y c ω else 0

private theorem init_meas (L : ℕ) (W : Site → ℝ≥0∞) (k : ℕ) (F : Shape) (b x : Site) :
    Measurable (initTest L W k F b x) :=
  Measurable.tsum fun B => Measurable.ite (MeasurableSet.const _)
    (Finset.measurable_fun_sum _ fun y _ => Finset.measurable_fun_sum _ fun c _ =>
      (pre_meas L k B y c).const_mul _) measurable_const

private theorem int_test (hs : Switch L β) (W : Site → ℝ≥0∞) (k : ℕ) (U : Tuple (d+1))
    (b x : Site) :
    (∫⁻ ω in valid U, initTest L W k (pathUnion U) b x ω ∂percolationMeasure L β) =
    ENNReal.ofReal (switchingFactor L β ^ k) *
      ∫⁻ ω in valid U, test L W k (pathUnion U) b x (closeAt (pathUnion U) ω)
        ∂percolationMeasure L β := by
  let F := pathUnion U
  let w := num L W F
  have hp (B : Shape) (y c : Site) := (pre_meas L k B y c).const_mul (w B b x y c)
  have hq (B : Shape) (y c : Site) : Measurable fun ω => w B b x y c * countR k B y c (closeAt F ω) := ((count_meas k B y c).comp
    (measurable_closeAt F)).const_mul (w B b x y c)
  unfold initTest test
  rw [lintegral_tsum (fun B => (Measurable.ite (MeasurableSet.const _)
    (Finset.measurable_fun_sum _ fun y _ => Finset.measurable_fun_sum _ fun c _ => hp B y c)
    measurable_const).aemeasurable), lintegral_tsum (fun B => (Measurable.ite (MeasurableSet.const _)
    (Finset.measurable_fun_sum _ fun y _ => Finset.measurable_fun_sum _ fun c _ => hq B y c)
    measurable_const).aemeasurable), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun B => ?_
  by_cases hd : Disjoint (pathUnion U) B
  · simp only [hd, ↓reduceIte]
    rw [lintegral_finsetSum _ (fun y _ => Finset.measurable_fun_sum _ fun c _ => hp B y c),
      lintegral_finsetSum _ (fun y _ => Finset.measurable_fun_sum _ fun c _ => hq B y c), Finset.mul_sum]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [lintegral_finsetSum _ (fun c _ => hp B y c), lintegral_finsetSum _ (fun c _ => hq B y c),
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    erw [lintegral_const_mul _ (pre_meas _ _ _ _ _),
      lintegral_const_mul _ ((count_meas _ _ _ _).comp (measurable_closeAt _)), mul_left_comm]
    have hh := switch_R hs k U B hd y c hc
    rw [lintegral_indicator (valid_meas _),lintegral_indicator (valid_meas _)] at hh
    rw [hh]
  simp [hd]

private def first (L : ℕ) (W : Site → ℝ≥0∞) (k : ℕ) (U : Tuple (d+1)) (ω : Ω) :=
  ∑ b ∈ U 0, ∑ x ∈ U (Fin.rev 0), initTest L W k (pathUnion U) b x ω

private def transFn (L : ℕ) (W : Site → ℝ≥0∞) (d k : ℕ) (ω : Ω) :=
  ∑' U : Tuple (d+1), siteWeight (U 0) 0 *
    (pathWeight L U * (valid U).indicator (first L W k U) ω)

-- Switch the right subpath under the left validity event, then collapse the left.
private theorem switches (hs : Switch L β) (W : Site → ℝ≥0∞) (d k : ℕ) :
    (∫⁻ ω, transFn L W d k ω ∂percolationMeasure L β) =
    ENNReal.ofReal (switchingFactor L β ^ k) * (ENNReal.ofReal (switchingFactor L β ^ d) *
      ∫⁻ ω, rightFn d (test L W k) ω ∂percolationMeasure L β) := by
  have h := ext_test L W k
  have hp (U : Tuple (d+1)) (b x : Site) := init_meas L W k (pathUnion U) b x
  have hq (U : Tuple (d+1)) (b x : Site) : Measurable fun ω => test L W k (pathUnion U) b x (closeAt (pathUnion U) ω) :=
    (h.1 (pathUnion U) b x).comp (measurable_closeAt (pathUnion U))
  have hf (U : Tuple (d+1)) : Measurable (first L W k U) :=
    Finset.measurable_fun_sum _ fun b _ => Finset.measurable_fun_sum _ fun x _ => hp U b x
  rw [← collapse hs bij d h]
  simp only [transFn, left_expand, mul_one]
  rw [lintegral_tsum (fun U => ((((hf U).indicator (valid_meas U)).const_mul _).const_mul _).aemeasurable),
    lintegral_tsum (fun U => ((((pair_meas h U).indicator (valid_meas U)).const_mul _).const_mul _).aemeasurable),
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun U => ?_
  have hm := (hf U).indicator (valid_meas U)
  have hn := (pair_meas h U).indicator (valid_meas U)
  rw [lintegral_const_mul _ (hm.const_mul _), lintegral_const_mul _ hm,
    lintegral_const_mul _ (hn.const_mul _), lintegral_const_mul _ hn,
    lintegral_indicator (valid_meas _),lintegral_indicator (valid_meas _),
    mul_left_comm (ENNReal.ofReal _), mul_left_comm (ENNReal.ofReal _) (pathWeight _ _)]
  congr 2
  unfold first pairSum
  rw [lintegral_finsetSum _ (fun b _ => Finset.measurable_fun_sum _ fun x _ => hp U b x),
    lintegral_finsetSum _ (fun b _ => Finset.measurable_fun_sum _ fun x _ => hq U b x), Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [lintegral_finsetSum _ (fun x _ => hp U b x),lintegral_finsetSum _ (fun x _ => hq U b x),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => int_test hs W k U b x

private def pay (L : ℕ) (W : Site → ℝ≥0∞) (F : Shape) (b x : Site)
    (ω : Ω) (V : Tuple (k+1)) :=
  if Disjoint F (pathUnion V) ∧ ω ∈ valid V then
    ∑ y ∈ V 0, ∑ c ∈ V (Fin.last k),
      num L W F (pathUnion V) b x y c * pathWeight L V else 0

private theorem pay_le (L : ℕ) (W : Site → ℝ≥0∞) (F : Shape) (b x : Site)
    (ω : Ω) (k : ℕ) :
    (∑' V : Tuple (k+1), pay L W F b x ω V) ≤ initTest L W k F b x ω := by
  let t (B : Shape) (V : Tuple (k+1)) := if Disjoint F B then
    ∑ y ∈ B, ∑ c ∈ B, num L W F B b x y c *
      (pathWeight L V * (before B y c V).indicator (fun _ => (1 : ℝ≥0∞)) ω) else 0
  have e : initTest L W k F b x ω = ∑' B, ∑' V, t B V := by
    refine tsum_congr fun B => ?_
    by_cases h : Disjoint F B <;> simp only [t, h, ↓reduceIte, pre, Auxiliary533.tsum_finsum_comm,
      ENNReal.tsum_mul_left, tsum_zero]
  rw [e,tsum_comm]
  refine tsum_le_tsum fun V => le_trans ?_ (le_tsum (t · V) (pathUnion V))
  unfold pay t
  split
  next h =>
    rw [ite_eq_left h.1]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset (included V 0))
    refine Finset.sum_le_sum fun y hy => le_trans ?_ (Finset.sum_le_sum_of_subset (included V (Fin.last k)))
    exact Finset.sum_le_sum fun c hc => by simp [before,h.2,hy,hc]
  exact zero_le

private def gain (L : ℕ) (W : Site → ℝ≥0∞) (ω : Ω)
    (p : Tuple (d+1) × Tuple (k+1)) :=
  siteWeight (p.1 0) 0 * (pathWeight L p.1 * if ω ∈ valid p.1 then
    ∑ b ∈ p.1 0, ∑ x ∈ p.1 (Fin.rev 0), pay L W (pathUnion p.1) b x ω p.2 else 0)

private theorem gain_le (L : ℕ) (W : Site → ℝ≥0∞) (d k : ℕ) (ω : Ω) :
    (∑' p : Tuple (d+1) × Tuple (k+1), gain L W ω p) ≤ transFn L W d k ω := by
  rw [tsum_prod']
  refine tsum_le_tsum fun U => ?_
  by_cases h : ω ∈ valid U
  · simp only [gain, h, ↓reduceIte, ENNReal.tsum_mul_left, Auxiliary533.tsum_finsum_comm, indicator_of_mem]
    exact mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun x _ => pay_le L W _ b x ω k) _) _
  simp [gain,h]

private theorem cut_gain (L : ℕ) (W : Site → ℝ≥0∞)
    (j l : Fin (d+1+k+1)) (hj : j.val = d) (hl : j < l)
    (ω : Ω) (A : rooted (d+1+k+1) ω) :
    pathWeight L A.val * ends W A.val * mergeRate L (A.val j) (A.val l) / ((cluster ω 0).encard : ℝ≥0∞) ≤
      gain L W ω (cutAt d k A.val) := by
  let U := (cutAt d k A.val).1
  let V := (cutAt d k A.val).2
  have hu : ω ∈ valid U := ⟨fun _ _ e => Fin.castAdd_injective _ _ (A.property.2.1
    (congrArg (fun S : Shape => (S : Set Site)) e)), fun t => A.property.1 _⟩
  have hv : ω ∈ valid V := ⟨fun _ _ e => Fin.natAdd_injective _ _ (A.property.2.1
    (congrArg (fun S : Shape => (S : Set Site)) e)), fun t => A.property.1 _⟩
  have hd : Disjoint (pathUnion U) (pathUnion V) := by
    rw [Finset.disjoint_left]
    intro x hx hy
    obtain ⟨p,_,hp⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨q,_,hq⟩ := Finset.mem_biUnion.mp hy
    have he : p.castAdd (k+1) = q.natAdd (d+1) :=
      A.property.2.1 ((component (hu.2 p) hp).trans (component (hv.2 q) hq).symm)
    have := congrArg Fin.val he
    simp only [Fin.val_castAdd,Fin.val_natAdd] at this
    omega
  have h0 : (U 0 : Set Site) = cluster ω 0 := A.property.2.2
  have he : A.val (Fin.rev 0) = V (Fin.last k) := by
    unfold V cutAt
    exact congrArg A.val (Fin.ext (by simp))
  have hj' : A.val j = U (Fin.rev 0) := congrArg A.val (Fin.ext (by simp [hj]))
  have hl' : A.val l ⊆ pathUnion V := by
    let q : Fin (k+1) := ⟨l.val-(d+1),by omega⟩
    rw [show l = q.natAdd (d+1) from Fin.ext (by simp [q]; omega)]
    exact included V q
  have hr := Auxiliary367.merge_le (L := L) (Finset.coe_subset.mpr (included U (Fin.rev 0)))
    (Finset.coe_subset.mpr hl')
  have hJ : mergeRate L (U (Fin.rev 0)) (V 0) =
      ∑ x ∈ U (Fin.rev 0), ∑ y ∈ V 0, Auxiliary367.J L x y := by
    rw [← Finset.tsum_subtype _ (fun x => ∑ y ∈ V 0, Auxiliary367.J L x y)]
    exact tsum_congr fun x => Finset.tsum_subtype _ (Auxiliary367.J L x)
  have hw : pathWeight L A.val = pathWeight L U * mergeRate L (U (Fin.rev 0)) (V 0) *
      pathWeight L V := cut_prod L d k A.val
  rw [hj', hw, ends, he, div_eq_mul_inv, ← h0, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  refine (mul_le_mul' (mul_le_mul' le_rfl hr) le_rfl).trans_eq ?_
  change _ = siteWeight (U 0) 0 * (pathWeight L U * if ω ∈ valid U then
    ∑ b ∈ U 0, ∑ x ∈ U (Fin.rev 0), pay L W (pathUnion U) b x ω V else 0)
  have hz : (0 : Site) ∈ U 0 := show (0 : Site) ∈ (U 0 : Set Site) by rw [h0]; exact mem_cluster_self _ _
  simp only [hu, pay, hd, hv, and_self, ↓reduceIte, siteWeight, hz, hJ, num]
  rw [mul_comm _ ((U 0).card : ℝ≥0∞)⁻¹]
  congr 1
  simp only [Finset.mul_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ =>
    Finset.sum_congr rfl fun _ _ => by ac_rfl

private theorem switched (hs : Switch L β) (W : Site → ℝ≥0∞)
    (j l : Fin (d+1+k+1)) (hj : j.val = d) (hl : j < l) :
    pathSum L β (d+1+k+1) (fun A => pathWeight L A * ends W A * mergeRate L (A j) (A l)) ≤
    ENNReal.ofReal (switchingFactor L β ^ k) * (ENNReal.ofReal (switchingFactor L β ^ d) *
      ∫⁻ ω, rightFn d (test L W k) ω ∂percolationMeasure L β) := by
  rw [← switches hs]
  refine lintegral_mono fun ω => le_trans ?_ (gain_le L W d k ω)
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  exact le_trans (tsum_le_tsum (fun A => cut_gain L W j l hj hl ω A))
    (tsum_comp_le_tsum_of_injective ((cut_inj d k).comp Subtype.val_injective) _)

private def out (L : ℕ) (W : Site → ℝ≥0∞) (d k : ℕ) (ω : Ω) (F B : Shape) :=
  ∑ b ∈ F, ∑ x ∈ F, ((pivotalDist ω b x).choose d : ℝ≥0∞) *
    (if Disjoint F B then ∑ y ∈ B, ∑ c ∈ B,
      num L W F B b x y c * countR k B y c (closeAt F ω) else 0)

-- A term with positive weight indexes an actual cluster distinct from the root.
private theorem out_zero (L : ℕ) (W : Site → ℝ≥0∞) (d k : ℕ) (ω : Ω) (F B : Shape)
    (hF : cluster ω 0 = (F : Set Site)) (h : ¬ ((B : Set Site) ∈ clusters ω ∧
      (B : Set Site) ≠ (F : Set Site))) : out L W d k ω F B = 0 := by
  by_cases hd : Disjoint F B
  · have hn (y : Site) (hy : y ∈ B) : cluster (closeAt F ω) y ≠ (B : Set Site) := by
      have hny := Finset.disjoint_right.mp hd hy
      rw [Auxiliary538.cluster_closeAt_eq (Auxiliary538.avoids_of_not_mem hF hny)]
      exact fun e => h ⟨⟨y,e⟩,fun he => hny (show y ∈ (F : Set Site) by rw [← he]; exact hy)⟩
    simp only [out,hd,↓reduceIte]
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      rw [Finset.sum_eq_zero (fun y hy => by simp [countR, hn y hy]),mul_zero]
  simp [out,hd]

private theorem pair_reduce (hb : (β : ℝ≥0∞) < criticalIntensity L) (W : Site → ℝ≥0∞) (d k : ℕ) :
    (∫⁻ ω, rightFn d (test L W k) ω ∂percolationMeasure L β) ≤ rawPair L β (pairWeight L W d k) := by
  unfold rawPair Auxiliary367.rows rootBracket
  refine lintegral_mono_ae ((Auxiliary538.ae_all_cluster_finite hb).mono fun ω hw => ?_)
  obtain ⟨F,hF⟩ := (hw 0).exists_finset_coe
  unfold rightFn
  dsimp only
  rw [← hF,finLift_coe]
  apply ENNReal.div_le_div_right
  let S := {B : Shape | (B : Set Site) ∈ clusters ω ∧ (B : Set Site) ≠ (F : Set Site)}
  let g := fun B : {B : Set Site // B ∈ clusters ω ∧ B ≠ (F : Set Site)} =>
    contact L (pairWeight L W d k) ω F B
  let e : S → {B : Set Site // B ∈ clusters ω ∧ B ≠ (F : Set Site)} := fun B => ⟨B.val,B.property⟩
  have hi : Function.Injective e := fun _ _ he => Subtype.ext (Finset.coe_injective (congrArg Subtype.val he))
  refine le_trans ?_ (tsum_comp_le_tsum_of_injective hi g)
  have he : (∑ b ∈ F, ∑ x ∈ F, ((pivotalDist ω b x).choose d : ℝ≥0∞) * 1 *
      test L W k F b x (closeAt F ω)) = ∑' B : S, out L W d k ω F B := by
    rw [tsum_subtype_eq_of_support_subset (s := S) (f := out L W d k ω F)
      (fun B h => by_contra fun hn => h (out_zero L W d k ω F B hF.symm hn))]
    simp only [test,out,Auxiliary533.tsum_finsum_comm,mul_one,ENNReal.tsum_mul_left]
  rw [he]
  refine tsum_le_tsum fun B => ?_
  change _ ≤ contact L (pairWeight L W d k) ω F B.val
  rw [contact_fin]
  by_cases hd : Disjoint F B.val
  · simp only [out, hd, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ =>
      Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun c _ => ?_
    rw [countR]
    split
    · rw [Auxiliary530.pivotalDist_closeAt ω F hF.symm (Finset.disjoint_right.mp hd hy)]
      exact le_of_eq (by unfold num Auxiliary367.J pairWeight; ac_rfl)
    simp
  simp [out,hd]

private theorem chord_estimate (hb : (β : ℝ≥0∞) < criticalIntensity L) (hsw : Switch L β)
    (n : ℕ) [NeZero n] (w : Site → ℝ) (hw : ∀ z, 0 ≤ w z) (W : Site → ℝ≥0∞)
    (he : W = fun z => ENNReal.ofReal (w z)) (hW : ∀ x y, W (x+y) ≤ W x * W y)
    (hn : ∀ x, W (-x) = W x) {D C E : ℝ} (hD : 0 < D) (hC : 0 < C) (hE : 0 < E)
    (hS : (∑' z, twoPoint L β z * W z) ≤ ENNReal.ofReal (C * chiReal L β))
    (hJ : (∑' z, ENNReal.ofReal (interaction L z) * W z) ≤ ENNReal.ofReal D)
    (hg : 0 < flowG L β) (hc : 0 < chiReal L β) (ha : 0 < switchingFactor L β)
    (hp : PairBound L β W n D E) :
    (pathFn L β n (chordKernel L β w)).re ≤
      ((n : ℝ) ^ 2 * D ^ 3 * C ^ 2 * E) * chiReal L β ^ (n+3) * flowG L β ^ ((n : ℝ) - 1 / 2) := by
  let G := flowG L β
  let χ := chiReal L β
  let R := if 2 ≤ n then ENNReal.ofReal ((G * χ) ^ (n-2) * D * (G * χ) * (G * χ ^ 2)) *
    ENNReal.ofReal (E / Real.sqrt G) else 0
  have h (j l : Fin n) (hl : j < l) :
      pathSum L β n (fun A => pathWeight L A * ends W A * mergeRate L (A j) (A l)) ≤ R := by
    unfold R
    rw [ite_eq_left (by omega : 2 ≤ n)]
    obtain ⟨d,k,heq,hj⟩ : ∃ d k : ℕ, n = d+1+k+1 ∧ j.val = d := ⟨j.val,n-j.val-2,by omega,rfl⟩
    subst n
    refine (switched hsw W j l hj hl).trans ?_
    rw [← mul_assoc, mul_comm (ENNReal.ofReal _), ← ENNReal.ofReal_mul (pow_nonneg ha.le _),
      ← pow_add, show d+1+k+1-2 = d+k by omega]
    exact (mul_le_mul' le_rfl (pair_reduce hb W d k)).trans (hp d k (by omega))
  have hu := Auxiliary536.sum_chords_le L β (fun A : Tuple n => pathWeight L A * ends W A) R h
  refine Auxiliary581.re_le_of_norm_le ((chord_norm n w hw W he hW hn hS hJ).trans
    ((mul_le_mul' le_rfl hu).trans ?_)) (by positivity)
  unfold R
  split
  next h2 =>
      have hχ : 0 < χ := hc
      have hG : 0 < G := hg
      rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hD.le,
        ← ENNReal.ofReal_pow (Nat.cast_nonneg n), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity), chord_powers (Nat.sub_add_cancel h2) hg]
  · simp

end
end Auxiliary582

set_option linter.unusedVariables false in
/-- The additional chord is a rate between distinct path clusters; the domain term integrates the
nonnegative pointwise deletion difference. -/
theorem path_chord_and_domain_spatial_moment_bounds_of_inputs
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
    (h_path_switching_collapse_identity : ∀
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (inst : NeZero n),
    let Site := Fin 6 → ℤ
    let shift (x : Site) (e : Bond) : Bond :=
      ⟨e.val.map (x + ·), fun h => e.property ((Sym2.isDiag_map (Equiv.addLeft x).injective).mp h)⟩
    let exteriorTest {E : Type} [MeasurableSpace E]
        (ψ : Finset Site → Site → Site → (Bond → Bool) → E) :=
      (∀ F b c, Measurable (ψ F b c)) ∧
      (∀ F b c (ω : Bond → Bool) x,
        ψ (F.map (Equiv.addLeft x).toEmbedding) (x + b) (x + c) (ω ∘ shift (-x)) = ψ F b c ω)
    let left (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
        (mark : (Fin n → Finset Site) → ℝ≥0∞) :=
      rootBracket L β (fun ω K =>
        ∑' A : {A : Fin n → Finset Site //
            (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
          let F := pathUnion A.val
          pathWeight L A.val * mark A.val *
            ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω))
    let right (ψ : Finset Site → Site → Site → (Bond → Bool) → ℝ≥0∞)
        (mark : Finset Site → ℝ≥0∞) :=
      rootBracket L β (fun ω K =>
        finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
          ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * mark F * ψ F b c (closeAt F ω)) K)
    let switch := switchingFactor L β
    (∀ ψ, exteriorTest ψ →
      left ψ (fun _ => 1) = ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun _ => 1) ∧
      ∀ i : Fin n, left ψ (fun A => (A i).card) ≤
        ENNReal.ofReal (switch ^ (n - 1)) * right ψ (fun F => F.card)) ∧
    ∀ ψ : Finset Site → Site → Site → (Bond → Bool) → ℂ, exteriorTest ψ →
      let absTest := fun F b c ω => ‖ψ F b c ω‖ₑ
      right absTest (fun _ => 1) < ⊤ →
      let lhs := fun (ω : Bond → Bool) (K : Set Site) =>
        ∑' A : {A : Fin n → Finset Site //
            (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
          let F := pathUnion A.val
          (pathWeight L A.val).toReal *
            ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0), ψ F b c (closeAt F ω)
      let rhs := fun (ω : Bond → Bool) (K : Set Site) =>
        finLift (fun F => ∑ b ∈ F, ∑ c ∈ F,
          ((pivotalDist ω b c).choose (n - 1) : ℂ) * ψ F b c (closeAt F ω)) K
      left absTest (fun _ => 1) < ⊤ ∧
      Integrable (fun ω => lhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      Integrable (fun ω => rhs ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      rootBracketComplex L β lhs = (switch : ℂ) ^ (n - 1) * rootBracketComplex L β rhs)
    (h_additive_weighted_exterior_domain_change : ∀
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Finset (Fin 6 → ℤ)) (j₁ j₂ j₃ : (Fin 6 → ℤ) → ℝ≥0),
    let Site := Fin 6 → ℤ
    let μ := percolationMeasure L β
    let claim (q : Finset Site → Site → Site → ℝ)
        (a b d e : Finset Site → Site → ℝ) :=
      let summed (f : Finset Site → Site → Site → ℝ) :=
        ∑' u : Site, ∑' v : Site, ∑' w : Site,
          (j₁ u : ℝ≥0∞) * (j₂ v : ℝ≥0∞) * (j₃ w : ℝ≥0∞) *
            ∫⁻ ω, finLift (fun C => ENNReal.ofReal (f C u v)) (clusterOff F ω w) ∂μ
      let loss := summed (fun C u v => q F u v - q (F ∪ C) u v)
      let left := summed (fun C u v => a C u * e C v)
      let right := summed (fun C u v => b C v * d C u)
      let cross := summed (fun C u v => d C u * e C v)
      loss + cross = left + right ∧ loss ≤ left + right ∧
      (left + right < ⊤ → loss.toReal = left.toReal + right.toReal - cross.toReal)
    (∀ s p : ℕ+, claim (fun U => offDeficit L β U s p)
      (fun C u => if u ∈ C then (C.card : ℝ) ^ (s : ℕ) else 0)
      (fun C v => if v ∈ C then (C.card : ℝ) ^ (p : ℕ) else 0)
      (fun C => momentDeletionIncrement L β F C s)
      (fun C => momentDeletionIncrement L β F C p)) ∧
    ∀ z y : Site, claim (fun U u v => vertexDeficit L β U u z v y)
      (fun C u => if u ∈ C ∧ z ∈ C then 1 else 0)
      (fun C v => if v ∈ C ∧ y ∈ C then 1 else 0)
      (fun C u => (twoPointOff L β F u z).toReal - (twoPointOff L β (F ∪ C) u z).toReal)
      (fun C v => (twoPointOff L β F v y).toReal - (twoPointOff L β (F ∪ C) v y).toReal))
    (h_spatial_weight_and_resolved_contact_pair_moments : ∀
    (j p : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let w := fun x : Site => (1 + ‖latticeEuclid x‖ / ξ) ^ (2 * j)
        let Q (f : (Bond → Bool) → Set Site → Set Site → Site → Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              ∑' (b : A) (x : A) (c : F.val) (y : F.val),
                ENNReal.ofReal (interaction L (c.val - x.val)) * f ω A F.val b x c y) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        (∀ x y, w (x + y) ≤ w x * w y) ∧
        (∀ x, 0 < interaction L x → w x ≤ (4 : ℝ) ^ j) ∧
        Summable (fun x => (twoPoint L β x).toReal * w x) ∧
        Summable (fun x => sigmaLaw L β x * w x) ∧
        (∑' x, (twoPoint L β x).toReal * w x) ≤ C * χ ∧
        (∑' x, sigmaLaw L β x * w x) ≤ C ∧
        Q (fun _ A F _ _ _ _ => Y A F ^ 2) ≤ ENNReal.ofReal C ∧
        Q (fun ω _ _ b x _ _ => ENNReal.ofReal (((pivotalDist ω b x : ℝ) / clockScale L β) ^ p)) +
          Q (fun ω _ _ _ _ c y => ENNReal.ofReal (((pivotalDist ω c y : ℝ) / clockScale L β) ^ p)) ≤
            ENNReal.ofReal (C / G) ∧
        Q (fun _ _ _ b x _ _ => ENNReal.ofReal (w (x - b))) +
          Q (fun _ _ _ _ _ c y => ENNReal.ofReal (w (y - c))) ≤ ENNReal.ofReal (C / G))
    (h_phased_path_generator_positive_term_expansion : ∀ (L : ℕ) (hL : 1 ≤ L)
    (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) (inst : NeZero n),
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
        let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
          X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
            Ch w (phased k) - DD w (phased k)

        (∀ f : Site → ℝ≥0,
          let f' := fun z => (f z : ℂ)
          0 ≤ (H one f').re ∧ 0 ≤ (Ch one f').re ∧ 0 ≤ (DD one f').re ∧
            0 ≤ (X one f').re ∧ 0 ≤ (Y one f').re) ∧
        ∀ k : EuclideanSpace ℝ (Fin 6),
          0 < phi L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle)) →
          let Hβ := fun b : ℝ => phasedPathDeficit L b.toNNReal n k
          H one (phased k) = Hβ β ∧
          DifferentiableWithinAt ℝ Hβ (Set.Ici 0) β ∧
          derivWithin Hβ (Set.Ici 0) β - (2 * G * χ : ℝ) * r k * Hβ β -
            (n + 2 : ℕ) * phasedPathDeficit L β (n + 1) k - phasedCycleSum L β (n + 2) 1 k =
              E one k)
    (n : ℕ) [NeZero n] (j : ℕ) (hj : 1 ≤ j)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let weight := fun z : Site => (((1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j) : ℝ) : ℂ)
        let B := flowB L β

        (Ch one weight).re ≤ C * χ ^ (n + 3) * G ^ ((n : ℝ) - 1 / 2) * B ^ (n - 1) ∧
        (DD one weight).re ≤ C * χ ^ (n + 3) * G ^ ((n : ℝ) + 1 / 2) * B ^ n ∧
        (n = 1 → (labelledDomainLoss L β weight (fun _ => 1)).re ≤
          C * χ ^ 4 * G ^ (3 / 2 : ℝ) * B) := by
  classical
  intro M
  let m := n - 1
  let p := 2 * (m + 2)
  have hp : 1 ≤ p := by dsimp [p]; omega
  obtain ⟨Cw, hCw, Lw, hwBounds⟩ :=
    h_spatial_weight_and_resolved_contact_pair_moments j p hj δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cp, hCp, Lp, hpBounds⟩ :=
    h_spatial_weight_and_resolved_contact_pair_moments (j * p) p
      (Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (by omega) (by omega)))
      δ M c₀ K K' hδ hc₀ hc₀₁
  let d : ℝ := 4 ^ j
  let E := 2 * Cw + Cp
  let Cd := 2 * d ^ 2 * Cw * E
  let Cc := (n : ℝ) ^ 2 * d ^ 3 * Cw ^ 2 * E
  let C := Cc + Cd
  have hd : 0 < d := by dsimp [d]; positivity
  have hE : 0 < E := by dsimp [E]; positivity
  have hCd : 0 < Cd := by unfold Cd; positivity
  have hCc : 0 ≤ Cc := by unfold Cc; positivity
  have hC : 0 < C := add_pos_of_nonneg_of_pos hCc hCd
  refine ⟨2 ^ n * C, by positivity, max 1 (max Lw Lp), ?_⟩
  intro L hL₀ T hist β hβ hs ht Site Shape Tuple Test LabelWeight one G χ ξ U path D Ch DD weight B
  have hL : 1 ≤ L := by omega
  have hLw : Lw ≤ L := by omega
  have hLp : Lp ≤ L := by omega
  have hβhalf := (Auxiliary269.lambda_le_of_stopped hL hist hβ hs ht).1
  have hb0 : 0 < β := by exact_mod_cast (show (0 : ℝ) < β by linarith)
  have hG : 0 < G := Auxiliary282.flowG_pos_stopped hL hist hβ hs ht
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hξ : 0 < ξ := (Auxiliary269.stopped_facts hL hβ hβhalf).2.2.1
  have hB : (1 / 2 : ℝ) ≤ B := Auxiliary582.flowB_lower hL β hβ hβhalf
  have ha := Auxiliary631.switchingFactor_pos hL hb0
  have hk : 0 < clockScale L β := div_pos (mul_pos hG hχ) ha
  obtain ⟨hwadd, hwbond, hτsm, -, hτ, -, hYM, hNM, -⟩ := hwBounds L hLw T hist β hβ hs ht
  obtain ⟨-, -, -, -, -, -, -, -, hWM⟩ := hpBounds L hLp T hist β hβ hs ht
  let w : Site → ℝ := fun z => (1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j)
  let W : Site → ℝ≥0∞ := fun z => ENNReal.ofReal (w z)
  have h1w (z : Site) : 1 ≤ w z :=
    one_le_pow₀ (le_add_of_nonneg_right (div_nonneg (norm_nonneg _) hξ.le))
  have hw (z : Site) : 0 ≤ w z := zero_le_one.trans (h1w z)
  have h1W (z : Site) : 1 ≤ W z := by simpa [W] using ENNReal.ofReal_le_ofReal (h1w z)
  have hW (z y : Site) : W (z + y) ≤ W z * W y := by
    change ENNReal.ofReal (w (z + y)) ≤ ENNReal.ofReal (w z) * ENNReal.ofReal (w y)
    rw [← ENNReal.ofReal_mul (hw z)]
    exact ENNReal.ofReal_le_ofReal (hwadd z y)
  have hneg (z : Site) : W (-z) = W z := congrArg ENNReal.ofReal (Auxiliary582.weight_even ξ j z)
  have hbond (z : Site) (hz : 0 < interaction L z) : W z ≤ ENNReal.ofReal d :=
    ENNReal.ofReal_le_ofReal (hwbond z hz)
  have hJ := Auxiliary581.weighted_interaction_mass hL W _ hbond
  have hmass := Auxiliary581.twoPoint_weighted_mass L β w hw hτsm hτ
  have hsw : Auxiliary556.Switch L β := fun R hR f hf => ((h_switching_lemma L hL β hb0 hβ).1 R hR f hf).2
  have hdel : ∀ F b c, Auxiliary582.DeletionBound L β F b c := fun F b c z y =>
    ((h_additive_weighted_exterior_domain_change L β hβ F (Auxiliary1300.J L b) (Auxiliary1300.J L c) (Auxiliary1300.JF L F)).2 z y).2.1
  have hcollapse := ((h_path_switching_collapse_identity L hL β hb0 hβ n inferInstance).1
    (fun F b c _ => Auxiliary1300.row L β F (Auxiliary582.hits L W b c))
    ⟨fun _ _ _ => measurable_const, fun F b c _ a => Auxiliary582.hits_tr hβ W F b c a⟩).1
  simp only [mul_one] at hcollapse
  let Y : Auxiliary582.PairTest := fun _ A F _ _ _ _ => mergeRate L A F / ENNReal.ofReal (G * χ)
  let X₁ : Auxiliary582.PairTest := fun ω _ _ b x _ _ =>
    ENNReal.ofReal ((pivotalDist ω b x : ℝ) / clockScale L β)
  let X₂ : Auxiliary582.PairTest := fun ω _ _ _ _ c y =>
    ENNReal.ofReal ((pivotalDist ω c y : ℝ) / clockScale L β)
  let W₁ : Auxiliary582.PairTest := fun _ _ _ b x _ _ => W (x - b)
  let W₂ : Auxiliary582.PairTest := fun _ _ _ _ _ c y => W (y - c)
  have hY : Auxiliary582.MeasTest Y := fun _ _ _ _ _ _ => measurable_const
  have hX₁ : Auxiliary582.MeasTest X₁ := fun _ _ b x _ _ =>
    (measurable_of_countable (fun t : ℕ => ENNReal.ofReal ((t : ℝ) / clockScale L β))).comp
      (Auxiliary107.pivotalDist_measurable b x)
  have hX₂ : Auxiliary582.MeasTest X₂ := fun _ _ _ _ c y =>
    (measurable_of_countable (fun t : ℕ => ENNReal.ofReal ((t : ℝ) / clockScale L β))).comp
      (Auxiliary107.pivotalDist_measurable c y)
  have hnPow (ω : Auxiliary582.Config) (a b : Site) :
      ENNReal.ofReal ((pivotalDist ω a b : ℝ) / clockScale L β) ^ p =
        ENNReal.ofReal (((pivotalDist ω a b : ℝ) / clockScale L β) ^ p) :=
    (ENNReal.ofReal_pow (div_nonneg (Nat.cast_nonneg _) hk.le) p).symm
  have hwPow (z : Site) : W z ^ p =
      ENNReal.ofReal ((1 + ‖latticeEuclid z‖ / ξ) ^ (2 * (j * p))) := by
    change ENNReal.ofReal (w z) ^ p = _
    rw [← ENNReal.ofReal_pow (hw z), show w z ^ p =
      (1 + ‖latticeEuclid z‖ / ξ) ^ (2 * (j * p)) by
        dsimp only [w]
        rw [← pow_mul, Nat.mul_assoc]]
  -- Young’s inequality at scale √G uses the second merger-rate moment and higher mark moments.
  have hsG : 0 < Real.sqrt G := Real.sqrt_pos.mpr hG
  have hYoung : (ENNReal.ofReal (Real.sqrt G))⁻¹ * ENNReal.ofReal Cw +
      ENNReal.ofReal (Real.sqrt G) * (ENNReal.ofReal (Cw / G) + ENNReal.ofReal (Cp / G)) =
      ENNReal.ofReal (E / Real.sqrt G) := by
    rw [← ENNReal.ofReal_inv_of_pos hsG, ← ENNReal.ofReal_add
      (div_nonneg hCw.le hG.le) (div_nonneg hCp.le hG.le),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr hsG.le), ← ENNReal.ofReal_mul hsG.le,
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    unfold E
    have hsq := Real.sq_sqrt hG.le
    field_simp [hsG.ne', hG.ne']
    rw [hsq]
    ring
  have hpairs : Auxiliary582.PairBound L β W n d E := by
    intro i l hil
    have hQ := Auxiliary582.pair_product_bound hβ Y X₁ X₂ W₁ W₂ hY hX₁ hX₂
      (fun _ _ _ _ _ _ => measurable_const) (fun _ _ _ b x _ _ => h1W (x-b))
      (a := i) (b := l) (p := p) (by unfold p m; omega)
      (r := ENNReal.ofReal (Real.sqrt G)) (ENNReal.ofReal_pos.mpr hsG).ne' ENNReal.ofReal_ne_top
      (CY := ENNReal.ofReal Cw) (CX := ENNReal.ofReal (Cw / G)) (CW := ENNReal.ofReal (Cp / G))
      hYM (by simpa only [Auxiliary582.pairNorm, Auxiliary582.rawPair, Auxiliary367.rows, Auxiliary582.contact, X₁, X₂, hnPow] using hNM)
      (by simpa only [Auxiliary582.pairNorm, Auxiliary582.rawPair, Auxiliary367.rows, Auxiliary582.contact, W₁, W₂, hwPow] using hWM)
    rw [hYoung] at hQ
    exact (Auxiliary582.scale_pair_bound L β i l W hd.le hW hneg hbond hG hχ ha).trans (mul_le_mul' le_rfl hQ)
  have hchord := Auxiliary582.chord_estimate hβ hsw n w hw W rfl hW hneg hd hCw hE hmass hJ hG hχ ha hpairs
  have hdomain := Auxiliary582.domain_estimates hβ n w hw W rfl hW hneg hd hCw hE hmass hJ hG hχ hdel hpairs hcollapse
  have hcc : Cc ≤ C := le_add_of_nonneg_right hCd.le
  have hcd : Cd ≤ C := le_add_of_nonneg_left hCc
  refine ⟨?_, ?_, ?_⟩
  · simp only [Ch, path, one, NNReal.coe_one, Complex.ofReal_one, one_mul]
    exact Auxiliary582.restore_B (Nat.sub_le n 1) hCc hcc hχ hG hB hchord
  · simp only [DD, path, one, NNReal.coe_one, Complex.ofReal_one, one_mul]
    exact Auxiliary582.restore_B (le_refl n) hCd.le hcd hχ hG hB hdomain.1
  · intro hn
    have h := Auxiliary582.restore_B (le_refl n) hCd.le hcd hχ hG hB (hdomain.2 hn)
    rw [hn, show ((1 : ℕ) : ℝ) + 1 / 2 = 3 / 2 by norm_num] at h
    rw [hn, ← pow_one B]
    exact h

end Z6
