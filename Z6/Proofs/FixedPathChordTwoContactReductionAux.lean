module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.CycleGeneratorChordBound
import all Z6.Proofs.CycleGeneratorChordBoundAux
import Z6.Proofs.ClockExteriorVolumeTailByBiasedMoment
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.Rerooting
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import Z6.Proofs.PathContactPivotalSubsetBijection
import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux2
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux4
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux
import Z6.Proofs.FiniteRankPathDeficitCrudeAndWeightedBoundsAux
import Z6.Proofs.FirstTwoEndDeficitPairMeanAux2
import Z6.Proofs.SecondTwoEndDeficitPairMeanAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.LastVisitPairDeletionBound
import Z6.Evolution.DeficitPositivity

/-!
# Fixed path chord reduction

Cut after position j. The left subpath has d edges and contains the root. The right subpath has k
edges. Their contact is retained. In the test for the left collapse, b and x are its end and
contact labels, y and c are the contact and end labels on the right. The factor num includes both
the retained contact and the bound on the chord.

The proof goes from cut_gain to switched, then from out_total to chord_le. The first switch sums
right subpaths with a fixed union against the event that the left subpath is present. This makes
the second switch an application of the rooted collapse identity, including its change of root
weight.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary537
noncomputable section
open Auxiliary556
variable {L n d k : ℕ} {β : ℝ≥0}

private theorem bij : Bijection := path_contact_pivotal_subset_bijection_of_inputs
  (fun _ _ _ => pivotal_path_order)

private def ends (L : ℕ) (β : ℝ≥0) (m : ℕ+) (U : Shape) (b c : Site) :=
  ∑' u, ∑' v, interaction L (u-b) * interaction L (v-c) * offDeficit L β U 1 m u v

private theorem ends_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ+) (U : Shape) (b c : Site) :
    ENNReal.ofReal (ends L β m U b c) =
      ∑' u, ∑' v, Auxiliary568.J L b u * Auxiliary568.J L c v * ENNReal.ofReal (offDeficit L β U 1 m u v) := by
  have h := Summable.mul_of_nonneg (Auxiliary533.summable_int L b) (Auxiliary533.summable_int L c)
    (fun _ => Bridge.interaction_nonneg L _) (fun _ => Bridge.interaction_nonneg L _)
  have hp (u v : Site) := mul_nonneg (Bridge.interaction_nonneg L (u-b))
    (Bridge.interaction_nonneg L (v-c))
  have h0 (u v : Site) := mul_nonneg (hp u v) (Auxiliary47.offDeficit_nonneg hb U 1 m le_rfl m.pos u v)
  unfold ends
  rw [Auxiliary533.ofReal_double_tsum _ h0 (Summable.of_nonneg_of_le (fun _ => h0 _ _)
    (fun _ => mul_le_mul_of_nonneg_left (Auxiliary271.offDeficit_le hb _ 1 m le_rfl m.pos _ _)
      (hp _ _)) (h.mul_right _))]
  simp only [Auxiliary568.J, ENNReal.ofReal_mul (hp _ _), ENNReal.ofReal_mul (Bridge.interaction_nonneg L _)]

private theorem end_sum [NeZero n] (hb : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ+) (A : Tuple n) :
    ENNReal.ofReal (Auxiliary568.D L β A m) =
      ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0), ENNReal.ofReal (ends L β m (pathUnion A) b c) := by
  rw [Auxiliary568.D_eq hb, Auxiliary568.expand]
  simp_rw [ends_eq hb]

private theorem ends_tr (L : ℕ) (β : ℝ≥0) (m : ℕ+) (U : Shape) (b c z : Site) :
    ends L β m (U.image (· + z)) (b+z) (c+z) = ends L β m U b c := by
  unfold ends
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [Equiv.coe_addRight, add_sub_add_right_eq_sub]
  congr 1
  unfold offDeficit
  rw [Auxiliary227.offMoment_image, Auxiliary227.offMoment_image]
  congr 2
  rw [← lintegral_indicator (Auxiliary47.measurable_off_distinct _ _ _),
    ← lintegral_indicator (Auxiliary47.measurable_off_distinct _ _ _),
    ← (measurePreserving_shiftConfig L β z).lintegral_comp_emb (shiftConfig z).measurableEmbedding]
  refine lintegral_congr fun ω => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Auxiliary227.clusterOff_shiftConfig,
    (add_left_injective z).encard_image]
  exact if_congr (not_congr (add_left_injective z).image_injective.eq_iff) rfl rfl

private def num (L : ℕ) (β : ℝ≥0) (m : ℕ+) (a : Bool) (F B : Shape) (b x y c : Site) :=
  Auxiliary367.J L x y * mergeRate L F B * ENNReal.ofReal (ends L β m (F ∪ B) b c) *
    (if a then ((F.card : ℝ≥0∞) + B.card) else 1)

private def countR (k : ℕ) (B : Shape) (y c : Site) (η : Ω) : ℝ≥0∞ :=
  if cluster η y = (B : Set Site) then ((pivotalDist η y c).choose k : ℝ≥0∞) else 0

private theorem count_meas (k : ℕ) (B : Shape) (y c : Site) : Measurable (countR k B y c) :=
  Measurable.ite (measurableSet_cluster_eq y _) ((measurable_of_countable
    (fun i : ℕ => (i.choose k : ℝ≥0∞))).comp (Auxiliary107.pivotalDist_measurable y c)) measurable_const

private def test (L : ℕ) (β : ℝ≥0) (m : ℕ+) (a : Bool) (k : ℕ) : Test ℝ≥0∞ :=
  fun F b x η => ∑' B : Shape, if Disjoint F B then
    ∑ y ∈ B, ∑ c ∈ B, num L β m a F B b x y c * countR k B y c η else 0

private theorem ext_test (L : ℕ) (β : ℝ≥0) (m : ℕ+) (a : Bool) (k : ℕ) :
    Exterior (test L β m a k) := by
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
    add_sub_add_right_eq_sub, ← Finset.image_union, ends_tr, Finset.card_image_of_injective _ hi,
    countR, cluster_shiftConfig, hi.image_injective.eq_iff, Auxiliary533.pivotal_shift]

private theorem valid_close {U : Tuple (d+1)} {B : Shape} {ω : Ω}
    (hd : Disjoint (pathUnion U) B) (hv : ω ∈ valid U) :
    closeAt B ω ∈ valid U := by
  refine ⟨hv.1, fun i => ?_⟩
  obtain ⟨x,hx⟩ := hv.2 i
  exact ⟨x,(Auxiliary538.cluster_closeAt_eq (fun y hy =>
    Finset.disjoint_left.mp hd (included U i (show y ∈ (U i : Set Site) from hx ▸ hy)))).trans hx⟩

private theorem avoid {U : Tuple (d+1)} {ω : Ω} {y : Site}
    (h : ω ∈ valid U) (hy : y ∉ pathUnion U) : ∀ w ∈ cluster ω y, w ∉ pathUnion U := by
  intro w hw hw'
  obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp hw'
  have e := (component (h.2 j) hj).trans (cluster_eq_of_mem hw)
  exact hy (included U j (show y ∈ (U j : Set Site) by rw [e]; exact mem_cluster_self _ _))

private theorem valid_restore {U : Tuple (d+1)} {B : Shape} {ω : Ω}
    (hd : Disjoint (pathUnion U) B) (ha : ∀ x ∉ B, ∀ w ∈ cluster ω x, w ∉ B)
    (hv : closeAt B ω ∈ valid U) : ω ∈ valid U := by
  refine ⟨hv.1, fun i => ?_⟩
  obtain ⟨x,hx⟩ := hv.2 i
  have hn := Finset.disjoint_left.mp hd (included U i
    (show x ∈ (U i : Set Site) from hx ▸ mem_cluster_self (closeAt B ω) x))
  exact ⟨x,(Auxiliary538.cluster_closeAt_eq (ha x hn)).symm.trans hx⟩

private theorem piv_close {ω : Ω} {U : Shape} {y : Site}
    (ha : ∀ w ∈ cluster ω y, w ∉ U) (c : Site) :
    pivotalDist (closeAt U ω) y c = pivotalDist ω y c := by
  unfold pivotalDist
  congr 1
  ext e
  have hup : cluster (closeAt U (Function.update ω e false)) y =
      cluster (Function.update ω e false) y := by
    refine Auxiliary538.cluster_closeAt_eq fun w hw => ha w (cluster_mono (fun f => ?_) y hw)
    by_cases h : f = e <;> simp [h]
  have he := Auxiliary538.cluster_closeAt_eq ha
  simp only [pivotalBonds, Set.mem_ofPred_eq, Auxiliary530.update_closeAt, hup, he]
  refine ⟨fun h => ⟨?_,h.2⟩, fun h => ⟨?_,h.2⟩⟩
  · have h1 := h.1
    rw [Auxiliary538.closeAt_apply] at h1
    split at h1 <;> simp_all only [Bool.false_eq_true]
  by_contra hn
  have hf : closeAt U ω e = false := by simpa using hn
  apply h.2.2
  rw [← hup, ← Auxiliary530.update_closeAt, Function.update_eq_self_iff.mpr hf.symm,he]
  exact h.2.1

private def pre (L : ℕ) (k : ℕ) (B : Shape) (y c : Site) (ω : Ω) :=
  ∑' V : Tuple (k+1), pathWeight L V * (before B y c V).indicator (fun _ => (1 : ℝ≥0∞)) ω

private theorem pre_meas (L k : ℕ) (B : Shape) (y c : Site) : Measurable (pre L k B y c) :=
  Measurable.tsum fun _ => (measurable_const.indicator (before_meas _ _ _ _)).const_mul _

private theorem switch_R (hs : Switch L β) (k : ℕ) (U : Tuple (d+1)) (B : Shape)
    (hd : Disjoint (pathUnion U) B) (y c : Site) (hc : c ∈ B) :
    (∫⁻ ω, (valid U).indicator (pre L k B y c) ω ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ k) *
        ∫⁻ ω, (valid U).indicator (countR k B y c ∘ closeAt (pathUnion U)) ω
          ∂percolationMeasure L β := by
  let g := (valid U).indicator (fun _ => (1 : ℝ≥0∞))
  have hg : Measurable g := measurable_const.indicator (valid_meas _)
  refine Eq.trans ?_ ((fixed hs bij B y c hc k g hg).trans (congrArg (_ * ·) ?_))
  · have hm (V : Tuple (k+1)) := (hg.comp (measurable_closeAt B)).indicator (before_meas B y c V)
    simp_rw [← lintegral_const_mul _ (hm _)]
    rw [← lintegral_tsum (fun V => ((hm V).const_mul _).aemeasurable)]
    refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ valid U
    · simp [h,pre,g,indicator_apply,valid_close hd h]
    rw [indicator_of_notMem h]
    symm
    refine tsum_eq_zero_iff.mpr fun V => ?_
    by_cases hv : ω ∈ before B y c V
    · have hv' : closeAt B ω ∉ valid U := by
        intro hu
        exact h (valid_restore hd (by rw [← hv.2.1]; exact fun _ => avoid hv.1) hu)
      simp [hv,g,hv']
    simp [hv]
  · refine lintegral_congr fun ω => ?_
    by_cases h : ω ∈ valid U
    · rw [indicator_of_mem h, Function.comp_apply, countR]
      have he : cluster (closeAt (pathUnion U) ω) y = (B : Set Site) ↔
          cluster ω y = (B : Set Site) := by
        by_cases hy' : y ∈ pathUnion U
        · have hn := Finset.disjoint_left.mp hd hy'
          exact iff_of_false (fun e => hn (show y ∈ (B : Set Site) from e ▸ mem_cluster_self _ _))
            (fun e => hn (show y ∈ (B : Set Site) from e ▸ mem_cluster_self _ _))
        rw [Auxiliary538.cluster_closeAt_eq (avoid h hy')]
      simp only [he]
      split
      next ht =>
        have ha : ∀ w ∈ cluster ω y, w ∉ pathUnion U := by
          rw [ht]; exact fun _ hw => Finset.disjoint_right.mp hd hw
        simp [g,valid_close hd h,piv_close ha]
      rfl
    rw [indicator_of_notMem h]
    split
    next ht =>
      have ha : ∀ x ∉ B, ∀ w ∈ cluster ω x, w ∉ B := by
        intro x hx w hw hw'
        have he := (cluster_eq_of_mem hw).symm.trans (cluster_eq_of_mem
          (show w ∈ cluster ω y by rw [ht]; exact hw'))
        exact hx (show x ∈ (B : Set Site) by rw [← ht, ← he]; exact mem_cluster_self _ _)
      simp [g,show closeAt B ω ∉ valid U from fun h' => h (valid_restore hd ha h')]
    rfl
private def initTest (L : ℕ) (β : ℝ≥0) (m : ℕ+) (a : Bool) (k : ℕ) : Test ℝ≥0∞ :=
  fun F b x ω => ∑' B : Shape, if Disjoint F B then
    ∑ y ∈ B, ∑ c ∈ B, num L β m a F B b x y c * pre L k B y c ω else 0

private theorem init_meas (L : ℕ) (β : ℝ≥0) (m : ℕ+) (a : Bool) (k : ℕ) (F : Shape) (b x : Site) :
    Measurable (initTest L β m a k F b x) :=
  Measurable.tsum fun B => Measurable.ite (MeasurableSet.const _)
    (Finset.measurable_fun_sum _ fun y _ => Finset.measurable_fun_sum _ fun c _ =>
      (pre_meas L k B y c).const_mul _) measurable_const

private theorem int_test (hs : Switch L β) (m : ℕ+) (a : Bool) (k : ℕ) (U : Tuple (d+1))
    (b x : Site) :
    (∫⁻ ω in valid U, initTest L β m a k (pathUnion U) b x ω ∂percolationMeasure L β) =
    ENNReal.ofReal (switchingFactor L β ^ k) *
      ∫⁻ ω in valid U, test L β m a k (pathUnion U) b x (closeAt (pathUnion U) ω)
        ∂percolationMeasure L β := by
  let F := pathUnion U
  let w := num L β m a F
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

private def first (L : ℕ) (β : ℝ≥0) (m : ℕ+) (a : Bool) (k : ℕ) (U : Tuple (d+1)) (ω : Ω) :=
  ∑ b ∈ U 0, ∑ x ∈ U (Fin.rev 0), initTest L β m a k (pathUnion U) b x ω

private def transFn (L : ℕ) (β : ℝ≥0) (m : ℕ+) (a : Bool) (d k : ℕ) (ω : Ω) :=
  ∑' U : Tuple (d+1), siteWeight (U 0) 0 *
    (pathWeight L U * (valid U).indicator (first L β m a k U) ω)

private theorem switches (hs : Switch L β) (m : ℕ+) (a : Bool) (d k : ℕ) :
    (∫⁻ ω, transFn L β m a d k ω ∂percolationMeasure L β) =
    ENNReal.ofReal (switchingFactor L β ^ k) * (ENNReal.ofReal (switchingFactor L β ^ d) *
      ∫⁻ ω, rightFn d (test L β m a k) ω ∂percolationMeasure L β) := by
  have h := ext_test L β m a k
  have hp (U : Tuple (d+1)) (b x : Site) := init_meas L β m a k (pathUnion U) b x
  have hq (U : Tuple (d+1)) (b x : Site) : Measurable fun ω => test L β m a k (pathUnion U) b x (closeAt (pathUnion U) ω) :=
    (h.1 (pathUnion U) b x).comp (measurable_closeAt (pathUnion U))
  have hf (U : Tuple (d+1)) : Measurable (first L β m a k U) :=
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
  exact Finset.sum_congr rfl fun x _ => int_test hs m a k U b x

private def pay (L : ℕ) (β : ℝ≥0) (m : ℕ+) (a : Bool) (F : Shape) (b x : Site)
    (ω : Ω) (V : Tuple (k+1)) :=
  if Disjoint F (pathUnion V) ∧ ω ∈ valid V then
    ∑ y ∈ V 0, ∑ c ∈ V (Fin.last k),
      num L β m a F (pathUnion V) b x y c * pathWeight L V else 0

private theorem pay_le (L : ℕ) (β : ℝ≥0) (m : ℕ+) (a : Bool) (F : Shape) (b x : Site)
    (ω : Ω) (k : ℕ) :
    (∑' V : Tuple (k+1), pay L β m a F b x ω V) ≤ initTest L β m a k F b x ω := by
  let t (B : Shape) (V : Tuple (k+1)) := if Disjoint F B then
    ∑ y ∈ B, ∑ c ∈ B, num L β m a F B b x y c *
      (pathWeight L V * (before B y c V).indicator (fun _ => (1 : ℝ≥0∞)) ω) else 0
  have e : initTest L β m a k F b x ω = ∑' B, ∑' V, t B V := by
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

private def gain (L : ℕ) (β : ℝ≥0) (m : ℕ+) (a : Bool) (ω : Ω)
    (p : Tuple (d+1) × Tuple (k+1)) :=
  siteWeight (p.1 0) 0 * (pathWeight L p.1 * if ω ∈ valid p.1 then
    ∑ b ∈ p.1 0, ∑ x ∈ p.1 (Fin.rev 0), pay L β m a (pathUnion p.1) b x ω p.2 else 0)

private theorem gain_le (L : ℕ) (β : ℝ≥0) (m : ℕ+) (a : Bool) (d k : ℕ) (ω : Ω) :
    (∑' p : Tuple (d+1) × Tuple (k+1), gain L β m a ω p) ≤ transFn L β m a d k ω := by
  rw [tsum_prod']
  refine tsum_le_tsum fun U => ?_
  by_cases h : ω ∈ valid U
  · simp only [gain, h, ↓reduceIte, ENNReal.tsum_mul_left, Auxiliary533.tsum_finsum_comm, indicator_of_mem]
    exact mul_le_mul_right (mul_le_mul_right (Finset.sum_le_sum fun b _ =>
      Finset.sum_le_sum fun x _ => pay_le L β m a _ b x ω k) _) _
  simp [gain,h]

private theorem path_prod (L : ℕ) (A : Tuple (d+1)) :
    pathWeight L A = ∏ i : Fin d, mergeRate L (A i.castSucc) (A i.succ) := by
  symm
  unfold pathWeight
  rw [Fin.rev_zero]
  refine Finset.prod_bij (fun i _ => i.castSucc) (fun i _ =>
    Finset.mem_erase.mpr ⟨Fin.castSucc_ne_last _, Finset.mem_univ _⟩)
    (fun _ _ _ _ t => Fin.castSucc_injective _ t) ?_ ?_
  · intro j hj
    exact ⟨j.castPred (Finset.mem_erase.mp hj).1, Finset.mem_univ _, by simp⟩
  · intro i _
    rw [show finRotate (d+1) i.castSucc = i.succ from finRotate_of_lt i.isLt]

private def cutAt (d k : ℕ) (A : Tuple (d+1+k+1)) : Tuple (d+1) × Tuple (k+1) :=
  (fun i => A (i.castAdd (k+1)), fun i => A (i.natAdd (d+1)))

private theorem cut_inj (d k : ℕ) : Function.Injective (cutAt d k) := by
  intro A B h
  funext i
  refine Fin.addCases (m := d+1) (n := k+1) (fun j => ?_) (fun j => ?_) i
  · exact congrFun (congrArg Prod.fst h) j
  · exact congrFun (congrArg Prod.snd h) j

private theorem cut_prod (L d k : ℕ) (A : Tuple (d+1+k+1)) :
    let (U,V) := cutAt d k A
    pathWeight L A = pathWeight L U * mergeRate L (U (Fin.rev 0)) (V 0) * pathWeight L V := by
  simp only [cutAt, path_prod, Fin.rev_zero]
  rw [Fin.prod_univ_add, Fin.prod_univ_castSucc]
  congr 2

private theorem cut_union (d k : ℕ) (A : Tuple (d+1+k+1)) :
    pathUnion A = pathUnion (cutAt d k A).1 ∪ pathUnion (cutAt d k A).2 := by
  ext x
  simp only [pathUnion, cutAt, Finset.mem_union, Finset.mem_biUnion, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i,hi⟩
    induction i using Fin.addCases (m := d+1) (n := k+1) with
    | left j => exact Or.inl ⟨j,hi⟩
    | right j => exact Or.inr ⟨j,hi⟩
  · rintro (⟨j,h⟩|⟨j,h⟩) <;> exact ⟨_,h⟩

private def tag [NeZero n] (i : Fin n) (a : Bool) (A : Tuple n) : ℝ≥0∞ :=
  if a then (A i).card else 1

private theorem cut_gain (hb : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ+) (a : Bool)
    (j l i : Fin (d+1+k+1)) (hj : j.val = d) (hl : j < l)
    (ω : Ω) (A : rooted (d+1+k+1) ω) :
    pathWeight L A.val * tag i a A.val * mergeRate L (A.val j) (A.val l) *
      ENNReal.ofReal (Auxiliary568.D L β A.val m) / ((cluster ω 0).encard : ℝ≥0∞) ≤
      gain L β m a ω (cutAt d k A.val) := by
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
  have ht : tag i a A.val ≤ (if a then ((pathUnion U).card : ℝ≥0∞) + (pathUnion V).card else 1) := by
    cases a
    · exact le_rfl
    have h := Finset.card_le_card (included A.val i)
    rw [cut_union d k] at h
    simp only [tag, ↓reduceIte]
    exact_mod_cast h.trans (Finset.card_union_le _ _)
  have hJ : mergeRate L (U (Fin.rev 0)) (V 0) =
      ∑ x ∈ U (Fin.rev 0), ∑ y ∈ V 0, Auxiliary367.J L x y := by
    rw [← Finset.tsum_subtype _ (fun x => ∑ y ∈ V 0, Auxiliary367.J L x y)]
    exact tsum_congr fun x => Finset.tsum_subtype _ (Auxiliary367.J L x)
  have hw : pathWeight L A.val = pathWeight L U * mergeRate L (U (Fin.rev 0)) (V 0) *
      pathWeight L V := cut_prod L d k A.val
  have hD : ENNReal.ofReal (Auxiliary568.D L β A.val m) =
      ∑ b ∈ U 0, ∑ c ∈ V (Fin.last k), ENNReal.ofReal (ends L β m (pathUnion U ∪ pathUnion V) b c) := by
    rw [end_sum hb, he, cut_union d k]; rfl
  rw [hj', hw, hD, div_eq_mul_inv, ← h0, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  refine (mul_le_mul_left (mul_le_mul_left (mul_le_mul (mul_le_mul_right ht _) hr zero_le zero_le)
    _) _).trans_eq ?_
  change _ = siteWeight (U 0) 0 * (pathWeight L U * if ω ∈ valid U then
    ∑ b ∈ U 0, ∑ x ∈ U (Fin.rev 0), pay L β m a (pathUnion U) b x ω V else 0)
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

private def chord (L : ℕ) (β : ℝ≥0) [NeZero n] (j l : Fin n) (m : ℕ+)
    (f : Tuple n → ℝ≥0∞) := rootBracket L β fun ω K =>
  ∑' A : {A : Tuple n // (fun j => (A j : Set Site)) ∈ cycleTuples n ω K},
    pathWeight L A.val * f A.val * mergeRate L (A.val j) (A.val l) *
      ENNReal.ofReal (Auxiliary568.D L β A.val m)

private theorem switched (hs : Switch L β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ+) (a : Bool) (j l i : Fin (d+1+k+1)) (hj : j.val = d) (hl : j < l) :
    chord L β j l m (tag i a) ≤ ENNReal.ofReal (switchingFactor L β ^ k) *
      (ENNReal.ofReal (switchingFactor L β ^ d) *
        ∫⁻ ω, rightFn d (test L β m a k) ω ∂percolationMeasure L β) := by
  rw [← switches hs]
  refine lintegral_mono fun ω => le_trans ?_ (gain_le L β m a d k ω)
  rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  exact le_trans (tsum_le_tsum (fun A => cut_gain hb m a j l i hj hl ω A))
    (tsum_comp_le_tsum_of_injective ((cut_inj d k).comp Subtype.val_injective) _)

private abbrev Lab := Ω → Set Site → Set Site → Site → Site → Site → Site → ℝ≥0∞

private def row (L : ℕ) (A B : Set Site) (f : Site → Site → Site → Site → ℝ≥0∞) :=
  ∑' (v : A) (w : B) (x : Fin 2 → A) (y : Fin 2 → B),
    (∏ j, Auxiliary367.J L (x j) (y j)) * f v w (x 0) (y 0)

private def two (L : ℕ) (β : ℝ≥0) (f : Lab) :=
  Auxiliary367.rows L β (fun ω A B => row L A B (f ω A B)) / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)

private theorem row_eq (L : ℕ) (A B : Set Site) (f : Site → Site → Site → Site → ℝ≥0∞) :
    row L A B f = ∑' b : A, ∑' c : B, ∑' x : A, ∑' y : B,
      Auxiliary367.J L x y * mergeRate L A B * f b c x y := by
  simp only [row, Fin.prod_univ_two]
  refine tsum_congr fun b => tsum_congr fun c => ?_
  rw [Auxiliary538.tsum_fin_two_eq (fun x x' : A => ∑' y : Fin 2 → B,
    Auxiliary367.J L x (y 0) * Auxiliary367.J L x' (y 1) * f b c x (y 0))]
  refine tsum_congr fun x => ?_
  simp_rw [show ∀ x' : A, (∑' y : Fin 2 → B,
    Auxiliary367.J L x (y 0) * Auxiliary367.J L x' (y 1) * f b c x (y 0)) = _ from fun x' =>
      Auxiliary538.tsum_fin_two_eq (fun y y' : B => Auxiliary367.J L x y * Auxiliary367.J L x' y' * f b c x y)]
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  rfl

private def dst (L : ℕ) (β : ℝ≥0) (ω : Ω) (b c x y : Site) :=
  ((pivotalDist ω x b + pivotalDist ω y c : ℕ) : ℝ) / clockScale L β

private def den (L : ℕ) (β : ℝ≥0) (m : ℕ+) :=
  (flowG L β * chiReal L β) ^ 2 * zetaReal L β ^ ((m : ℕ) - 1)

private def wt (L : ℕ) (β : ℝ≥0) (a : Bool) (A B : Set Site) :=
  if a then normalizedVolume L β A + normalizedVolume L β B else 1

private def density (L : ℕ) (β : ℝ≥0) (n : ℕ) (m : ℕ+) (a : Bool) : Lab :=
  fun ω A B b c x y => ENNReal.ofReal
    (finLift (fun F => finLift (fun H => ends L β m (F ∪ H) b c) B) A / den L β m *
      (1 + dst L β ω b c x y) ^ (n - 2) * wt L β a A B)

private def extra (ζ : ℝ) (m : ℕ+) (a : Bool) :=
  ζ ^ ((m : ℕ) - 1) * if a then ζ else 1

private def factor (L : ℕ) (β : ℝ≥0) (n : ℕ) (m : ℕ+) (a : Bool) :=
  (flowG L β * chiReal L β) ^ n * extra (zetaReal L β) m a

private theorem choose_bound {s t E z : ℝ} (hs : 0 < s) (ht : 0 < t) (hz : 0 < z)
    (a : Bool) (m : ℕ+) (p q u v d k : ℕ) :
    ENNReal.ofReal (t^k) * (ENNReal.ofReal (t^d) * ((p.choose d : ℝ≥0∞) *
      (ENNReal.ofReal E * (if a then (u : ℝ≥0∞) + v else 1) * (q.choose k : ℝ≥0∞)))) ≤
    ENNReal.ofReal (s^(d+1+k+1) * extra z m a) *
      ENNReal.ofReal (E / (s^2*z^((m : ℕ)-1)) * (1 + ((p+q : ℕ) : ℝ) / (s/t))^(d+k) *
        (if a then u/z + v/z else 1)) := by
  have hc : (p.choose d : ℝ≥0∞) * (q.choose k : ℝ≥0∞) ≤
      ENNReal.ofReal (((p+q : ℕ) : ℝ)^(d+k)) := by
    rw [ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_natCast, pow_add]
    exact_mod_cast Nat.mul_le_mul ((Nat.choose_le_pow p d).trans (Nat.pow_le_pow_left (by omega) _))
      ((Nat.choose_le_pow q k).trans (Nat.pow_le_pow_left (by omega) _))
  have hp : 0 ≤ (if a then (u : ℝ)/z + v/z else 1) := by split <;> positivity
  have h1 : 0 ≤ s^(d+1+k+1) * extra z m a := by unfold extra; split <;> positivity
  rw [← ENNReal.ofReal_mul h1]
  by_cases h : E < 0
  · simp [ENNReal.ofReal_of_nonpos h.le]
  have he := le_of_not_gt h
  have hw : (if a then (u : ℝ≥0∞)+v else 1) = ENNReal.ofReal (if a then (u : ℝ)+v else 1) := by
    split <;> simp [ENNReal.ofReal_add]
  rw [hw]
  simp only [mul_assoc (G := ℝ≥0∞)]
  rw [mul_left_comm (p.choose d : ℝ≥0∞), mul_left_comm (p.choose d : ℝ≥0∞)]
  refine (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right (mul_le_mul_right hc _) _) _) _).trans ?_
  simp only [← ENNReal.ofReal_mul (by positivity : 0 ≤ t ^ k),
    ← ENNReal.ofReal_mul (by positivity : 0 ≤ t ^ d), ← ENNReal.ofReal_mul he,
    ← ENNReal.ofReal_mul (show 0 ≤ (if a then (u : ℝ)+v else 1) by split <;> positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hle : ((p+q : ℕ) : ℝ)/(s/t) ≤ 1 + ((p+q : ℕ) : ℝ)/(s/t) := le_add_of_nonneg_left zero_le_one
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hle (d+k))
      (by positivity)) hp) h1)
  cases a <;> simp only [extra, Bool.false_eq_true, ↓reduceIte, pow_add, pow_one, div_pow] <;>
    field_simp <;> ring_nf <;> exact le_rfl

private theorem finite_row (L : ℕ) (F B : Shape) (f : Site → Site → Site → Site → ℝ≥0∞) :
    row L F B f = ∑ b ∈ F, ∑ x ∈ F, ∑ y ∈ B, ∑ c ∈ B,
      Auxiliary367.J L x y * mergeRate L F B * f b c x y := by
  rw [row_eq]
  have he (A : Shape) (g : Site → ℝ≥0∞) :
      (∑' t : (A : Set Site), g t) = ∑ t ∈ A, g t := Finset.tsum_subtype A g
  let t (b c x y : Site) := Auxiliary367.J L x y * mergeRate L F B * f b c x y
  rw [he F (fun b => ∑' c : (B : Set Site), ∑' x : (F : Set Site), ∑' y : (B : Set Site), t b c x y)]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [he B (fun c => ∑' x : (F : Set Site), ∑' y : (B : Set Site), t b c x y)]
  simp_rw [show ∀ c, (∑' x : (F : Set Site), ∑' y : (B : Set Site), t b c x y) =
      ∑ x ∈ F, ∑ y ∈ B, t b c x y from fun c => by
        rw [he F (fun x => ∑' y : (B : Set Site), t b c x y)]
        exact Finset.sum_congr rfl fun x _ => he B (t b c x)]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private def out (L : ℕ) (β : ℝ≥0) (m : ℕ+) (a : Bool) (d k : ℕ) (ω : Ω) (F B : Shape) :=
  ∑ b ∈ F, ∑ x ∈ F, ((pivotalDist ω b x).choose d : ℝ≥0∞) *
    (if Disjoint F B then ∑ y ∈ B, ∑ c ∈ B,
      num L β m a F B b x y c * countR k B y c (closeAt F ω) else 0)

private theorem out_le (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) (hz : 0 < zetaReal L β)
    (ht : 0 < switchingFactor L β) (m : ℕ+) (a : Bool) (d k : ℕ) (ω : Ω) (F B : Shape)
    (hF : cluster ω 0 = (F : Set Site)) :
    ENNReal.ofReal (switchingFactor L β ^ k) * (ENNReal.ofReal (switchingFactor L β ^ d) *
      out L β m a d k ω F B) ≤ ENNReal.ofReal (factor L β (d+1+k+1) m a) *
        row L F B (density L β (d+1+k+1) m a ω F B) := by
  rw [finite_row]
  by_cases hd : Disjoint F B
  · simp only [out, hd, ↓reduceIte, Finset.mul_sum]
    refine Finset.sum_le_sum fun b _ => Finset.sum_le_sum fun x _ =>
      Finset.sum_le_sum fun y hy => Finset.sum_le_sum fun c _ => ?_
    have hp : pivotalDist ω b x = pivotalDist ω x b := by
      unfold pivotalDist
      congr 1
      ext e
      simp only [pivotalBonds, Set.mem_ofPred_eq, mem_cluster_comm ω b x,
        mem_cluster_comm (Function.update ω e false) b x]
    rw [countR]
    split
    · rw [hp,Auxiliary530.pivotalDist_closeAt ω F hF (Finset.disjoint_right.mp hd hy)]
      simp only [num,density,finLift_coe,wt,normalizedVolume,Set.encard_coe_eq_coe_finsetCard,
        ENat.toENNReal_coe,ENNReal.toReal_natCast,dst,den,factor,clockScale,
        show d+1+k+1-2 = d+k by omega]
      refine le_trans ?_ ((mul_le_mul_right (choose_bound (mul_pos hG hχ) ht hz a m
        (pivotalDist ω x b) (pivotalDist ω y c) F.card B.card d k
        (E := ends L β m (F ∪ B) b c)) (Auxiliary367.J L x y * mergeRate L F B)).trans_eq (by ac_rfl))
      exact le_of_eq (by ac_rfl)
    simp
  simp [out,hd]

-- A term with positive weight indexes an actual cluster distinct from the root.
private theorem out_zero (L : ℕ) (β : ℝ≥0) (m : ℕ+) (a : Bool) (d k : ℕ) (ω : Ω) (F B : Shape)
    (hF : cluster ω 0 = (F : Set Site)) (h : ¬ ((B : Set Site) ∈ clusters ω ∧
      (B : Set Site) ≠ (F : Set Site))) : out L β m a d k ω F B = 0 := by
  by_cases hd : Disjoint F B
  · have hn (y : Site) (hy : y ∈ B) : cluster (closeAt F ω) y ≠ (B : Set Site) := by
      have hny := Finset.disjoint_right.mp hd hy
      rw [Auxiliary538.cluster_closeAt_eq (Auxiliary538.avoids_of_not_mem hF hny)]
      exact fun e => h ⟨⟨y,e⟩,fun he => hny (show y ∈ (F : Set Site) by rw [← he]; exact hy)⟩
    simp only [out,hd,↓reduceIte]
    exact Finset.sum_eq_zero fun _ _ => Finset.sum_eq_zero fun _ _ => by
      rw [Finset.sum_eq_zero (fun y hy => by simp [countR, hn y hy]),mul_zero]
  simp [out,hd]

private theorem out_total (hb : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (ht : 0 < switchingFactor L β) (m : ℕ+) (a : Bool) (d k : ℕ) :
    ENNReal.ofReal (switchingFactor L β ^ k) * (ENNReal.ofReal (switchingFactor L β ^ d) *
      ∫⁻ ω, rightFn d (test L β m a k) ω ∂percolationMeasure L β) ≤
      ENNReal.ofReal (factor L β (d+1+k+1) m a) *
        Auxiliary367.rows L β (fun ω A B => row L A B (density L β (d+1+k+1) m a ω A B)) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hz := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb))
  unfold Auxiliary367.rows rootBracket
  rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_mono_ae ((Auxiliary538.ae_all_cluster_finite hb).mono fun ω hw => ?_)
  obtain ⟨F,hF⟩ := (hw 0).exists_finset_coe
  unfold rightFn
  dsimp only
  rw [← hF,finLift_coe,← mul_div_assoc,← mul_div_assoc,← mul_div_assoc]
  apply ENNReal.div_le_div_right
  let S := {B : Shape | (B : Set Site) ∈ clusters ω ∧ (B : Set Site) ≠ (F : Set Site)}
  let g := fun B : {B : Set Site // B ∈ clusters ω ∧ B ≠ (F : Set Site)} =>
    row L F B.val (density L β (d+1+k+1) m a ω F B)
  let e : S → {B : Set Site // B ∈ clusters ω ∧ B ≠ (F : Set Site)} := fun B => ⟨B.val,B.property⟩
  have hi : Function.Injective e := fun _ _ he => Subtype.ext
    (Finset.coe_injective (congrArg Subtype.val he))
  refine le_trans ?_ (mul_le_mul_right (tsum_comp_le_tsum_of_injective hi g) _)
  have he : (∑ b ∈ F, ∑ x ∈ F, ((pivotalDist ω b x).choose d : ℝ≥0∞) * 1 *
      test L β m a k F b x (closeAt F ω)) = ∑' B : S, out L β m a d k ω F B := by
    rw [tsum_subtype_eq_of_support_subset (s := S) (f := out L β m a d k ω F)
      (fun B h => by_contra fun hn => h (out_zero L β m a d k ω F B hF.symm hn))]
    simp only [test,out,Auxiliary533.tsum_finsum_comm,mul_one,ENNReal.tsum_mul_left]
  rw [he, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun B => out_le hG hχ hz ht m a d k ω F B hF.symm

private def N (L : ℕ) (β : ℝ≥0) (n : ℕ) :=
  flowG L β ^ (n+2) * chiReal L β ^ (n+3)

private theorem chord_le [NeZero n] (hs : Switch L β) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (ht : 0 < switchingFactor L β)
    (m : ℕ+) (a : Bool) (j l i : Fin n) (hl : j < l) :
    chord L β j l m (tag i a) ≤ ENNReal.ofReal (N L β n * extra (zetaReal L β) m a) *
      two L β (density L β n m a) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hz := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb))
  have he : ENNReal.ofReal (N L β n * extra (zetaReal L β) m a) =
      ENNReal.ofReal (factor L β n m a) * ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) := by
    have hp : 0 ≤ factor L β n m a := by unfold factor extra; split <;> positivity
    rw [← ENNReal.ofReal_mul hp]
    unfold N factor
    rw [mul_pow,pow_add,pow_add]
    congr 1
    ring
  rw [he,two,mul_assoc,ENNReal.mul_div_cancel (ENNReal.ofReal_pos.mpr (by positivity)).ne'
    ENNReal.ofReal_ne_top]
  obtain ⟨d,k,h,hj⟩ : ∃ d k : ℕ, n = d+1+k+1 ∧ j.val = d :=
    ⟨j.val,n-j.val-2,by omega,rfl⟩
  subst n
  exact (switched hs hb m a j l i hj hl).trans (out_total hb hG ht m a d k)

private def one (L : ℕ) (A B : Set Site) (f : Site → Site → Site → Site → ℝ≥0∞) :=
  ∑' b : A, ∑' c : B, ∑' x : A, ∑' y : B, Auxiliary367.J L x y * f b c x y

private def avg (L : ℕ) (β : ℝ≥0) (f : Lab) :=
  Auxiliary367.rows L β (fun ω A B => one L A B (f ω A B)) / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)

private def Y (L : ℕ) (β : ℝ≥0) := Auxiliary367.Y L (ENNReal.ofReal (flowG L β * chiReal L β))

-- Summing the second contact replaces it by the normalized joining rate Y.
private theorem two_eq (hg : 0 < flowG L β) (hc : 0 < chiReal L β) (f : Lab) :
    two L β f = avg L β (fun ω A B b c x y => Y L β A B * f ω A B b c x y) := by
  have he : ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) =
      ENNReal.ofReal (flowG L β * chiReal L β ^ 2) * ENNReal.ofReal (flowG L β * chiReal L β) := by
    rw [← ENNReal.ofReal_mul (by positivity)]; congr 1; ring
  have hs := (ENNReal.ofReal_pos.mpr (mul_pos hg hc)).ne'
  unfold two avg
  rw [he, div_eq_mul_inv, ENNReal.mul_inv (.inr ENNReal.ofReal_ne_top) (.inr hs),
    mul_comm _ (ENNReal.ofReal (flowG L β * chiReal L β))⁻¹, ← mul_assoc, ← Auxiliary367.rows_mul _ (ENNReal.inv_ne_top.mpr hs), div_eq_mul_inv]
  congr 2
  funext ω A B
  rw [row_eq]
  simp only [one, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => tsum_congr fun _ => by
    unfold Y Auxiliary367.Y
    rw [div_eq_mul_inv]; ac_rfl

private theorem rows_plus (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Ω → Set Site → Set Site → ℝ≥0∞)
    (hm : ∀ A B, Measurable fun ω => F ω A B) :
    Auxiliary367.rows L β (fun ω A B => F ω A B + G ω A B) = Auxiliary367.rows L β F + Auxiliary367.rows L β G := by
  unfold Auxiliary367.rows rootBracket
  simp only [tsum_add, ENNReal.add_div]
  apply lintegral_add_left'
  let t := fun ω A B => if B = A then 0 else F ω A B / (Auxiliary367.size A * Auxiliary367.size B)
  have h (x : Site) : AEMeasurable (fun ω => t ω (cluster ω 0) (cluster ω x))
      (percolationMeasure L β) := by
    refine Auxiliary538.aemeasurable_comp_cluster_two hb 0 x t fun A B => ?_
    exact Measurable.ite (MeasurableSet.const _) measurable_const ((hm A B).div_const _)
  refine (show AEMeasurable (fun ω => ∑' x : Site, t ω (cluster ω 0) (cluster ω x))
    (percolationMeasure L β) from AEMeasurable.tsum h).congr ?_
  filter_upwards [Auxiliary538.ae_all_cluster_finite hb] with ω hω
  exact Auxiliary538.tsum_sites_ne ω hω _ (F ω (cluster ω 0)) _

private theorem ends_le (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ+) (hm : m = 1 ∨ m = 2) (U : Shape) (b c : Site) :
    ends L β m U b c / den L β m ≤ (flowG L β ^ 2)⁻¹ := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
  have hz := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb))
  have ht : ends L β m U b c ≤ chiReal L β ^ 2 * zetaReal L β ^ ((m : ℕ)-1) := by
    rw [← ENNReal.ofReal_le_ofReal_iff (by positivity),ends_eq hb]
    have hv : (volumeMoment L β 1).toReal * (volumeMoment L β m).toReal =
        chiReal L β ^ 2 * zetaReal L β ^ ((m : ℕ)-1) := by
      rcases hm with rfl | rfl <;>
        norm_num [volumeMoment_one, volumeMoment_two, volumeSecondMoment_toReal_eq hb,chiReal_coe,pow_two,mul_assoc]
    refine (tsum_le_tsum fun u => tsum_le_tsum fun v =>
      mul_le_mul_right (ENNReal.ofReal_le_ofReal (Auxiliary271.offDeficit_le hb U 1 m le_rfl m.pos u v)) _).trans_eq ?_
    simp only [Auxiliary568.J, ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, Auxiliary702.hrow hL, one_mul,hv]
  unfold den
  rw [mul_pow,mul_assoc,div_mul_eq_div_div,div_right_comm]
  exact (div_le_div_of_nonneg_right ((div_le_one (by positivity)).mpr ht) (sq_nonneg _)).trans_eq
    (one_div _)

end
end Auxiliary537
end Z6
