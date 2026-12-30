module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Bridge.Critical
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FourierAttachmentFixedSetDerivativeAux
import Z6.Evolution.PhiBounds
import Z6.Foundations.FourierMarkNorm
import Z6.Model.Monotonicity
import Z6.Proofs.EarlierClusterAttachmentException
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Spatial.AttachmentSquareCurvatureAux

/-!
# Curvature of the Fourier Rayleigh rate

The sitewise intensity derivative and its convolution bound yield the derivatives of the Fourier
transform and the spatial second moment. The axis curvature then follows from the second moments
of the two Fourier series.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

private abbrev Site := Fin 6 → ℤ

private theorem domainMean_single {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (S : Set Site) (x z : Site) :
    Auxiliary78.Domain.domainMean L b (fun y => if y = z then 1 else 0) S x =
      (percolationMeasure L b {ω | z ∈ Auxiliary78.Domain.domainCluster S ω x}).toReal := by
  classical
  have hmeas := Auxiliary78.Domain.measurable_domainCluster S x (measurableSet_mem z)
  unfold Auxiliary78.Domain.domainMean
  change _ = (percolationMeasure L b).real {ω | z ∈ Auxiliary78.Domain.domainCluster S ω x}
  rw [← integral_indicator_one (show MeasurableSet {ω | z ∈ Auxiliary78.Domain.domainCluster S ω x}
    from hmeas)]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  have hfin : (Auxiliary78.Domain.domainCluster S ω x).Finite := by
    by_cases hx : x ∈ S
    · rw [Auxiliary78.Domain.domainCluster, ite_eq_left hx]
      exact (hω x).subset (cluster_mono (Auxiliary78.Domain.cut_le S ω) x)
    · simp [Auxiliary78.Domain.domainCluster, hx]
  simp [Auxiliary78.Domain.liftMark, finLift, hfin, Set.indicator_apply]

private theorem flux_single {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (z : Site) :
    Auxiliary78.Domain.flux L b (fun y => if y = z then 1 else 0) univ A =
      (attachMeasure L b A z).toReal := by
  classical
  rw [Auxiliary78.Domain.flux]
  rw [show (univ : Set Site) \ (A : Set Site) = (A : Set Site)ᶜ by ext x; simp]
  simp only [domainMean_single hb, Auxiliary78.Domain.domain_compl]
  change (∑ a ∈ A, ∑' y, interaction L (y - a) * (twoPointOff L b A y z).toReal) = _
  have hsum (a : Site) :
      Summable fun y => interaction L (y - a) * (twoPointOff L b A y z).toReal := by
    apply Summable.of_nonneg_of_le
      (fun y => mul_nonneg (Bridge.interaction_nonneg L _) ENNReal.toReal_nonneg) _
      (Auxiliary214.summable_J L a)
    intro y
    apply mul_le_of_le_one_right (Bridge.interaction_nonneg L _)
    exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa [twoPointOff] using
      (prob_le_one (μ := percolationMeasure L b) (s := {ω | z ∈ clusterOff A ω y})))
  rw [← Summable.tsum_finsetSum (fun a _ => hsum a)]
  simp_rw [← Finset.sum_mul]
  unfold attachMeasure
  have hfin (x : {x : Site // x ∉ A}) :
      ENNReal.ofReal (attachWeight L A x) * twoPointOff L b A x z ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _)
  rw [ENNReal.tsum_toReal_eq hfin]
  change _ = ∑' y : ↥((A : Set Site)ᶜ), _
  rw [tsum_subtype ((A : Set Site)ᶜ)
    (fun y => (ENNReal.ofReal (attachWeight L A y) * twoPointOff L b A y z).toReal)]
  refine tsum_congr fun y => ?_
  by_cases hy : y ∈ A
  · simp [hy, twoPointOff, clusterOff_of_mem hy]
  · simp [hy, ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _),
      attachWeight, twoPointOff]

private noncomputable def rootProb (L : ℕ) (b : ℝ≥0) (A : Finset Site) : ℝ≥0∞ :=
  percolationMeasure L b {ω | cluster ω 0 = (A : Set Site)}

private theorem twoPoint_derivative {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    HasDerivWithinAt (fun c : ℝ => (twoPoint L c.toNNReal z).toReal)
      (∑' A, rootProb L b A * attachMeasure L b A z).toReal (Ici 0) b := by
  classical
  have hd := Auxiliary78.Domain.domain_deriv hL hb univ
    (g := fun y => if y = z then 1 else 0) (fun y => by split_ifs <;> norm_num) 0
  have hlocal : (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) =ᶠ[𝓝[Ici 0] (b : ℝ)]
      (fun c : ℝ => Auxiliary78.Domain.domainMean L c.toNNReal (fun y => if y = z then 1 else 0) univ 0) := by
    have hsub : {c : ℝ | (c.toNNReal : ℝ≥0∞) < criticalIntensity L} ∈ 𝓝 (b : ℝ) := by
      exact (isOpen_lt (ENNReal.continuous_coe.comp continuous_real_toNNReal)
        continuous_const).mem_nhds (by simpa using hb)
    filter_upwards [mem_nhdsWithin_of_mem_nhds hsub] with c hc
    rw [domainMean_single hc]
    have he : Auxiliary78.Domain.cut (univ : Set Site) = id := by
      funext ω e
      simp [Auxiliary78.Domain.cut]
    simp [Auxiliary78.Domain.domainCluster, he, twoPoint]
  have he : Auxiliary78.Domain.cut (univ : Set Site) = id := by
    funext ω e
    simp [Auxiliary78.Domain.cut]
  have hbEq : (twoPoint L b z).toReal =
      Auxiliary78.Domain.domainMean L b (fun y => if y = z then 1 else 0) univ 0 := by
    rw [domainMean_single hb]
    simp [Auxiliary78.Domain.domainCluster, he, twoPoint]
  have hd' := hd.congr_of_eventuallyEq hlocal (by simpa using hbEq)
  convert hd' using 1
  symm
  simp only [Auxiliary78.Domain.growth, Auxiliary78.Domain.domainCluster, mem_univ, ite_true, he, id_eq]
  let F : Set Site → ℝ≥0∞ := finLift fun A => attachMeasure L b A z
  have hreal (K : Set Site) : (F K).toReal = finLift (fun A => (attachMeasure L b A z).toReal) K := by
    simp only [F, finLift]
    split_ifs <;> simp
  have hflux : Auxiliary78.Domain.flux L b (fun y => if y = z then 1 else 0) univ = fun A => (attachMeasure L b A z).toReal := funext (fun A => flux_single hb A z)
  rw [hflux]
  simp_rw [← hreal]
  rw [integral_toReal (aemeasurable_comp_cluster' hb F)
    (ae_of_all _ fun ω => by
      unfold F finLift
      split_ifs
      · exact (Auxiliary105.attachMeasure_ne_top hL hb _ _).lt_top
      · exact ENNReal.zero_lt_top),
    lintegral_comp_cluster_eq_tsum hb]
  simp [F, rootProb, finLift_coe]

private theorem attachMeasure_le {L : ℕ} {b : ℝ≥0} (A : Finset Site) (z : Site) :
    open Classical in
    attachMeasure L b A z ≤
      ∑' a : Site, (if a ∈ A then ∑' y : Site, ENNReal.ofReal (interaction L (y-a)) *
        twoPoint L b (z-y) else 0) := by
  classical
  have ht (x : Site) : twoPointOff L b A x z ≤ twoPoint L b (z-x) := by
    rw [← Auxiliary214.measure_mem_cluster]
    exact measure_mono fun ω h => Auxiliary214.clusterOff_subset A ω x h
  calc
    _ ≤ ∑' x : ↥((A : Set Site)ᶜ), ENNReal.ofReal (attachWeight L A x) * twoPoint L b (z-x) :=
      tsum_le_tsum fun x => mul_le_mul_right (ht x) _
    _ ≤ ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * twoPoint L b (z-x) :=
      tsum_comp_le_tsum_of_injective
        (f := (Subtype.val : ↥((A : Set Site)ᶜ) → Site)) Subtype.val_injective
        (fun x => ENNReal.ofReal (attachWeight L A x) * twoPoint L b (z-x))
    _ = _ := by
      simp only [attachWeight, ENNReal.ofReal_sum_of_nonneg
        (fun _ _ => Bridge.interaction_nonneg L _), Finset.sum_mul]
      let f (a : Site) := ∑' y : Site, ENNReal.ofReal (interaction L (y-a)) * twoPoint L b (z-y)
      rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      change (∑ a ∈ A, f a) = _
      rw [← Finset.tsum_subtype A f]
      change (∑' a : (A : Set Site), f a) = _
      rw [tsum_subtype (A : Set Site) f]
      exact tsum_congr fun a => by by_cases ha : a ∈ A <;> simp [ha, f]

private theorem rootProb_mem_sum {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (a : Site) :
    open Classical in
    (∑' A : Finset Site, if a ∈ A then rootProb L b A else 0) = twoPoint L b a := by
  classical
  rw [twoPoint_eq_lintegral, lintegral_comp_cluster_eq_tsum hb]
  exact tsum_congr fun A => by by_cases ha : a ∈ A <;> simp [rootProb, ha]

private theorem joining_upper {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    (∑' A, rootProb L b A * attachMeasure L b A z) ≤
      ∑' a : Site, ∑' d : Site, twoPoint L b a * ENNReal.ofReal (interaction L d) *
        twoPoint L b (z - a - d) := by
  classical
  refine (tsum_le_tsum fun A => mul_le_mul_right (attachMeasure_le A z) _).trans_eq ?_
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  apply tsum_congr
  intro a
  let f (y : Site) := ENNReal.ofReal (interaction L (y-a)) * twoPoint L b (z-y)
  have he (A : Finset Site) : rootProb L b A * (if a ∈ A then ∑' y, f y else 0) =
      (if a ∈ A then rootProb L b A else 0) * ∑' y, f y := by split_ifs <;> simp
  simp_rw [show (fun y : Site => ENNReal.ofReal (interaction L (y - a)) * twoPoint L b (z - y)) = f from rfl,
    he, ENNReal.tsum_mul_right, rootProb_mem_sum hb]
  rw [← ENNReal.tsum_mul_left, ← (Equiv.addLeft a).tsum_eq
    (fun y => twoPoint L b a * f y)]
  refine tsum_congr fun d => ?_
  simp only [Equiv.coe_addLeft, f, add_sub_cancel_left, mul_assoc]
  congr 2
  abel

private theorem radial_sq (z : Site) :
    ‖latticeEuclid z‖ ^ 2 = ∑ i, (z i : ℝ) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [latticeEuclid, Real.norm_eq_abs]

private theorem spatial_moment_series (L : ℕ) (b : ℝ≥0) :
    spatialSecondMoment L b =
      ∑' z : Site, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * twoPoint L b z := by
  classical
  rw [spatialSecondMoment]
  simp_rw [← radial_sq]
  have hreindex (ω : Bond → Bool) :
      (∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid (x : Site)‖ ^ 2)) =
        ∑' z : Site, {η : Bond → Bool | z ∈ cluster η 0}.indicator
          (fun _ => ENNReal.ofReal (‖latticeEuclid z‖ ^ 2)) ω := by
    rw [tsum_subtype (cluster ω 0) (fun z : Site => ENNReal.ofReal (‖latticeEuclid z‖ ^ 2))]
    rfl
  simp_rw [hreindex]
  rw [lintegral_tsum fun z => (measurable_const.indicator
    (measurableSet_mem_cluster z)).aemeasurable]
  simp_rw [lintegral_indicator_const (measurableSet_mem_cluster _), twoPoint]

private theorem spatial_moment_real (L : ℕ) (b : ℝ≥0) :
    (spatialSecondMoment L b).toReal =
      ∑' z : Site, ‖latticeEuclid z‖ ^ 2 * (twoPoint L b z).toReal := by
  rw [spatial_moment_series, ENNReal.tsum_toReal_eq
    (fun z => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (twoPoint_ne_top L b z))]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]

private noncomputable def momentWeight (z : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (1 + ‖latticeEuclid z‖ ^ 2)

private theorem momentWeight_add_le (x y : Site) :
    momentWeight (x + y) ≤ 2 * (momentWeight x * momentWeight y) := by
  have hxy : latticeEuclid (x+y) = latticeEuclid x + latticeEuclid y := by
    ext i
    simp [latticeEuclid]
  have h := pow_le_pow_left₀ (norm_nonneg _) (hxy ▸ norm_add_le
    (latticeEuclid x) (latticeEuclid y)) 2
  have hreal : 1 + ‖latticeEuclid (x+y)‖ ^ 2 ≤
      2 * ((1 + ‖latticeEuclid x‖ ^ 2) * (1 + ‖latticeEuclid y‖ ^ 2)) := by
    nlinarith [sq_nonneg (‖latticeEuclid x‖ - ‖latticeEuclid y‖),
      mul_nonneg (sq_nonneg ‖latticeEuclid x‖) (sq_nonneg ‖latticeEuclid y‖)]
  have h' := ENNReal.ofReal_le_ofReal hreal
  rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 1 + ‖latticeEuclid x‖ ^ 2),
    ENNReal.ofReal_ofNat] at h'
  exact h'

private theorem weighted_twoPoint_lt_top {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    (∑' z, momentWeight z * twoPoint L b z) < ⊤ := by
  simp_rw [momentWeight, ENNReal.ofReal_add zero_le_one (sq_nonneg _),
    ENNReal.ofReal_one, add_mul, one_mul]
  rw [tsum_add, tsum_twoPoint, ← spatial_moment_series]
  exact ENNReal.add_lt_top.2 ⟨susceptibility_lt_top hb, spatialSecondMoment_lt_top hb⟩

private noncomputable def joinedBound (L : ℕ) (b : ℝ≥0) (z : Site) : ℝ≥0∞ :=
  ∑' a : Site, ∑' d : Site, twoPoint L b a * ENNReal.ofReal (interaction L d) *
    twoPoint L b (z-a-d)

private theorem weighted_joinedBound_lt_top {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    (∑' z, momentWeight z * joinedBound L b z) < ⊤ := by
  let T := twoPoint L b
  let J (z : Site) := ENNReal.ofReal (interaction L z)
  let U := momentWeight
  have hJ : (∑' z, U z * J z) < ⊤ := by
    let S := Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))
    rw [tsum_eq_sum (s := S) (fun z hz => by
      simp [J, Bridge.interaction_eq_zero_of_notMem L z hz])]
    exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hU (a d v : Site) : U (a+d+v) ≤ 4 * (U a * U d * U v) := by
    calc
      _ ≤ 2 * (U (a+d) * U v) := momentWeight_add_le _ _
      _ ≤ 2 * ((2 * (U a * U d)) * U v) :=
        mul_le_mul' le_rfl (mul_le_mul' (momentWeight_add_le a d) le_rfl)
      _ = _ := by rw [show (4 : ℝ≥0∞) = 2 * 2 by norm_num]; ac_rfl
  calc
    _ = ∑' a : Site, ∑' d : Site, ∑' v : Site, U (a+d+v) * (T a * J d * T v) := by
      change (∑' z : Site, U z * ∑' a : Site, ∑' d : Site, T a * J d * T (z-a-d)) = _
      simp_rw [← ENNReal.tsum_mul_left]
      rw [tsum_comm]
      refine tsum_congr fun a => ?_
      rw [tsum_comm]
      refine tsum_congr fun d => ?_
      rw [← (Equiv.addLeft (a+d)).tsum_eq (fun z => U z * (T a * J d * T (z-a-d)))]
      simp only [Equiv.coe_addLeft, show ∀ v : Site, a+d+v-a-d = v by intro; abel]
    _ ≤ ∑' a : Site, ∑' d : Site, ∑' v : Site,
        (4 * (U a * T a)) * ((U d * J d) * (U v * T v)) := by
      refine tsum_le_tsum fun a => tsum_le_tsum fun d => tsum_le_tsum fun v => ?_
      exact (mul_le_mul' (hU a d v) (le_refl (T a * J d * T v))).trans_eq (by ac_rfl)
    _ = 4 * ((∑' z, U z * T z) * ((∑' z, U z * J z) * ∑' z, U z * T z)) := by
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_mul_left, mul_assoc]
    _ < ⊤ := ENNReal.mul_lt_top (by simp)
      (ENNReal.mul_lt_top (weighted_twoPoint_lt_top hb)
        (ENNReal.mul_lt_top hJ (weighted_twoPoint_lt_top hb)))

private theorem twoPoint_mono_intensity (L : ℕ) {b c : ℝ≥0} (h : b ≤ c) (z : Site) :
    twoPoint L b z ≤ twoPoint L c z := by
  classical
  rw [twoPoint_eq_lintegral, twoPoint_eq_lintegral]
  refine lintegral_cluster_mono L h (measurable_one.indicator (measurableSet_mem z)) ?_
  intro A B hAB
  by_cases hz : z ∈ A
  · simp [hz, hAB hz]
  · simp [Set.indicator_apply, hz]

private noncomputable def pointDeriv (L : ℕ) (b : ℝ) (z : Site) : ℝ :=
  derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b

private theorem pointDeriv_data {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0}
    (hb : b ≤ c) (hc : (c : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    HasDerivWithinAt (fun t : ℝ => (twoPoint L t.toNNReal z).toReal)
      (pointDeriv L b z) (Ici 0) b ∧
    0 ≤ pointDeriv L b z ∧ pointDeriv L b z ≤ (joinedBound L c z).toReal := by
  have h := twoPoint_derivative hL ((ENNReal.coe_le_coe.2 hb).trans_lt hc) z
  have hEq : pointDeriv L b z = (∑' A, rootProb L b A * attachMeasure L b A z).toReal :=
    h.derivWithin (uniqueDiffOn_Ici 0 _ b.coe_nonneg)
  rw [hEq]
  refine ⟨h, ENNReal.toReal_nonneg, ENNReal.toReal_mono ?_ ?_⟩
  · have hle : joinedBound L c z ≤ momentWeight z * joinedBound L c z := by
      have hw : 1 ≤ momentWeight z := by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (by linarith [sq_nonneg ‖latticeEuclid z‖])
      exact le_mul_of_one_le_left' hw
    exact ((hle.trans (le_tsum (fun v => momentWeight v * joinedBound L c v) z)).trans_lt
      (weighted_joinedBound_lt_top hc)).ne
  · refine (joining_upper ((ENNReal.coe_le_coe.2 hb).trans_lt hc) z).trans ?_
    refine tsum_le_tsum fun a => tsum_le_tsum fun d => ?_
    exact mul_le_mul' (mul_le_mul' (twoPoint_mono_intensity L hb a) le_rfl)
      (twoPoint_mono_intensity L hb (z-a-d))

private theorem weighted_twoPoint_derivative {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb₀ : 0 < (b : ℝ)) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {w : Site → ℝ} (hw : ∀ z, ‖w z‖ ≤ 1 + ‖latticeEuclid z‖ ^ 2) :
    HasDerivAt (fun t : ℝ => ∑' z, (twoPoint L t.toNNReal z).toReal * w z)
      (∑' z, pointDeriv L b z * w z) b ∧
    Summable (fun z => (1 + ‖latticeEuclid z‖ ^ 2) * pointDeriv L b z) := by
  obtain ⟨c, hbc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hbc' : (b : ℝ) < c := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hbc)
  let u (z : Site) := (momentWeight z * joinedBound L c z).toReal
  have hu : Summable u := ENNReal.summable_toReal (weighted_joinedBound_lt_top hc).ne
  have huEq (z : Site) : u z = (1 + ‖latticeEuclid z‖ ^ 2) * (joinedBound L c z).toReal := by
    dsimp only [u]
    rw [ENNReal.toReal_mul, momentWeight, ENNReal.toReal_ofReal (by positivity)]
  have hs : Summable fun z => (momentWeight z * twoPoint L b z).toReal :=
    ENNReal.summable_toReal (weighted_twoPoint_lt_top hb).ne
  have hI : (b : ℝ) ∈ Ioo (0 : ℝ) c := ⟨hb₀, hbc'⟩
  have hdata (z : Site) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) c) :
      HasDerivAt (fun x : ℝ => (twoPoint L x.toNNReal z).toReal)
        (pointDeriv L t z) t ∧
      0 ≤ pointDeriv L t z ∧ pointDeriv L t z ≤ (joinedBound L c z).toReal := by
    have h := pointDeriv_data hL (Real.toNNReal_le_iff_le_coe.mpr ht.2.le) hc z
    rw [Real.coe_toNNReal _ ht.1.le] at h
    exact ⟨h.1.hasDerivAt (Ici_mem_nhds ht.1), h.2⟩
  refine ⟨?_, hu.of_norm_bounded fun z => ?_⟩
  · refine hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
      (convex_Ioo 0 (c : ℝ)).isPreconnected
      (g := fun z t => (twoPoint L t.toNNReal z).toReal * w z)
      (g' := fun z t => pointDeriv L t z * w z)
      (fun z t ht => (hdata z t ht).1.mul_const _) ?_ hI ?_ hI
    · intro z t ht
      obtain ⟨h₀, h₁⟩ := (hdata z t ht).2
      rw [huEq, norm_mul, Real.norm_of_nonneg h₀, mul_comm]
      exact mul_le_mul (hw z) h₁ h₀ (by positivity)
    · apply hs.of_norm_bounded
      intro z
      rw [Real.toNNReal_coe, ENNReal.toReal_mul, momentWeight, ENNReal.toReal_ofReal (by positivity),
        norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hw z) ENNReal.toReal_nonneg
  · obtain ⟨h₀, h₁⟩ := (hdata z b hI).2
    rw [huEq, Real.norm_of_nonneg (mul_nonneg (by positivity) h₀)]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)

private theorem pointDeriv_eq_sigma {L : ℕ} {b : ℝ≥0} (hG : 0 < flowG L b)
    (hχ : 0 < chiReal L b) (z : Site) :
    pointDeriv L b z = (flowG L b * chiReal L b ^ 2) * sigmaLaw L b z := by
  rw [sigmaLaw, ← pointDeriv]
  field_simp

private theorem derivative_sum_eq_sigma {L : ℕ} {b : ℝ≥0} (hG : 0 < flowG L b)
    (hχ : 0 < chiReal L b) (w : Site → ℝ) :
    (∑' z, pointDeriv L b z * w z) =
      (flowG L b * chiReal L b ^ 2) * ∑' z, sigmaLaw L b z * w z := by
  simp_rw [pointDeriv_eq_sigma hG hχ, mul_assoc, tsum_mul_left]

private theorem chi_eq_series (L : ℕ) (t : ℝ) :
    chiReal L t = ∑' z, (twoPoint L t.toNNReal z).toReal := by
  rw [← ENNReal.tsum_toReal_eq (twoPoint_ne_top L t.toNNReal), tsum_twoPoint, chiReal]

private theorem moment_data {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb₀ : 0 < (b : ℝ)) (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    (∀ z, 0 ≤ sigmaLaw L b z) ∧
    Summable (fun z => (1 + ‖latticeEuclid z‖ ^ 2) * sigmaLaw L b z) ∧
    (∑' z, sigmaLaw L b z) = 1 ∧
    sigmaMoment L b 2 - xiSqReal L b = xiSqReal L b * (1 + uRate L b) := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hb'
  have hG := Auxiliary243.flowG_pos hL hb
  let d := flowG L b * chiReal L b ^ 2
  have hd : 0 < d := mul_pos hG (sq_pos_of_pos hχ)
  have hdχ : d = derivWithin (chiReal L) (Ici 0) b := by
    dsimp [d, flowG]
    field_simp
  have hσ (z : Site) : 0 ≤ sigmaLaw L b z :=
    div_nonneg (pointDeriv_data hL le_rfl hb z).2.1 hd.le
  obtain ⟨hc, hdom⟩ := weighted_twoPoint_derivative hL hb₀ hb
    (w := fun _ => 1) (fun z => by rw [norm_one]; nlinarith [sq_nonneg ‖latticeEuclid z‖])
  simp only [mul_one] at hc
  simp_rw [← chi_eq_series] at hc
  have hχd : HasDerivWithinAt (chiReal L) d (Ici 0) b := by
    rw [hdχ]
    exact hc.hasDerivWithinAt.differentiableWithinAt.hasDerivWithinAt
  have hmass : (∑' z, sigmaLaw L b z) = 1 := by
    have hd' : (∑' z, pointDeriv L b z) = d :=
      (hc.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ici 0 _ b.coe_nonneg)).symm.trans hdχ.symm
    have h := derivative_sum_eq_sigma hG hχ (fun _ => 1)
    simp only [mul_one] at h
    change (∑' z, pointDeriv L b z) = d * ∑' z, sigmaLaw L b z at h
    exact (mul_left_cancel₀ hd.ne') (by rw [← h, hd', mul_one])
  refine ⟨hσ, ?_, hmass, ?_⟩
  · simpa only [sigmaLaw, pointDeriv, mul_div_assoc, d] using hdom.div_const d
  have hm : HasDerivWithinAt (fun t : ℝ => (spatialSecondMoment L t.toNNReal).toReal)
      (d * sigmaMoment L b 2) (Ici 0) b := by
    have h := (weighted_twoPoint_derivative hL hb₀ hb
      (w := fun z => ‖latticeEuclid z‖ ^ 2)
      (fun z => by rw [Real.norm_of_nonneg (sq_nonneg _)]; linarith)).1.hasDerivWithinAt (s := Ici 0)
    have hmEq : (fun t : ℝ => ∑' z, (twoPoint L t.toNNReal z).toReal * ‖latticeEuclid z‖ ^ 2) =
        (fun t : ℝ => (spatialSecondMoment L t.toNNReal).toReal) := by
      funext t
      rw [spatial_moment_real]
      exact tsum_congr fun z => mul_comm _ _
    rw [hmEq] at h
    rw [derivative_sum_eq_sigma hG hχ] at h
    simpa only [d, sigmaMoment, mul_comm (sigmaLaw L b _) (‖latticeEuclid _‖ ^ 2)] using h
  have hS := flowS_pos hL hb₀ hb'
  have hSd := (hm.fun_div (hχd.fun_pow 2) (pow_ne_zero _ hχ.ne')).log (by
    simpa only [flowS, xiSqReal, div_div, pow_two] using hS.ne')
  have he : (fun t : ℝ => (spatialSecondMoment L t.toNNReal).toReal / chiReal L t ^ 2) =
      flowS L := by
    funext t
    simp only [flowS, xiSqReal, div_div, pow_two]
  have heLog : (fun t : ℝ => Real.log ((spatialSecondMoment L t.toNNReal).toReal /
      chiReal L t ^ 2)) = (fun t => Real.log (flowS L t)) :=
    funext fun t => congrArg Real.log (congrFun he t)
  rw [heLog] at hSd
  have hur := hSd.derivWithin (uniqueDiffOn_Ici 0 _ b.coe_nonneg)
  rw [uRate, timeDeriv_eq _ b.coe_nonneg hb', hur]
  dsimp only [d]
  simp only [xiSqReal, Real.toNNReal_coe, Nat.reduceSub, Nat.cast_ofNat, pow_one]
  field_simp [hG.ne', hχ.ne', (ENNReal.toReal_pos (spatialSecondMoment_pos hL
    (NNReal.coe_pos.mp hb₀)).ne' (spatialSecondMoment_lt_top hb).ne).ne']
  ring

private noncomputable def physicalAxis (e : Fin 6) (u : ℝ) : UnitAddTorus (Fin 6) :=
  fun d => ((Pi.single e (u / (2 * Real.pi)) : Fin 6 → ℝ) d : UnitAddCircle)

private theorem axis_phase (e : Fin 6) (u : ℝ) (z : Site) :
    (mFourier z (physicalAxis e u)).re = Real.cos (u * (z e : ℝ)) := by
  classical
  simp only [mFourier, ContinuousMap.coe_mk, physicalAxis]
  rw [Finset.prod_eq_single e]
  · simp only [Pi.single_eq_same, fourier_coe_apply, Complex.ofReal_one, div_one,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hphase : 2 * (Real.pi : ℂ) * Complex.I * (z e : ℂ) * ((u : ℂ) / (2 * Real.pi)) =
        (u : ℂ) * (z e : ℂ) * Complex.I := by
      field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]
    rw [hphase, Complex.exp_re]
    simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem real_fourier_series (q : Site → ℝ) (hq : ∀ z, 0 ≤ q z) (hs : Summable q)
    (θ : UnitAddTorus (Fin 6)) :
    (∑' z, (q z : ℂ) • mFourier z θ).re = ∑' z, q z * (mFourier z θ).re := by
  have hn : Summable (fun z => (q z : ℂ) • mFourier z θ) := by
    refine hs.of_norm_bounded fun z => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hq z)]
    exact mul_le_of_le_one_right (hq z) (Auxiliary23.norm_mFourier_apply_le θ z)
  rw [Complex.re_tsum hn]
  simp_rw [smul_eq_mul, Complex.re_ofReal_mul]

private theorem cosine_data (q a : Site → ℝ) (hq : ∀ z, 0 ≤ q z) (hs : Summable q)
    (hm : Summable (fun z => q z * a z ^ 2)) :
    let f := fun u : ℝ => ∑' z, q z * Real.cos (u * a z)
    ContDiff ℝ 2 f ∧ f 0 = ∑' z, q z ∧ deriv f 0 = 0 ∧
      iteratedDeriv 2 f 0 = -(∑' z, q z * a z ^ 2) := by
  let f (u : ℝ) := ∑' z, q z * Real.cos (u * a z)
  let g (u : ℝ) := ∑' z, -q z * a z * Real.sin (u * a z)
  let h (u : ℝ) := ∑' z, -(q z * a z ^ 2) * Real.cos (u * a z)
  have hb : Summable (fun z => q z * |a z|) := by
    refine (hs.add hm).of_nonneg_of_le (fun z => mul_nonneg (hq z) (abs_nonneg _)) ?_
    intro z
    have hi : |a z| ≤ 1 + a z ^ 2 := by
      nlinarith only [sq_nonneg (|a z| - 1), sq_abs (a z)]
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hi (hq z)
  have hd (u : ℝ) : HasDerivAt f (g u) u := by
    refine hasDerivAt_tsum (y₀ := (0 : ℝ)) hb
      (g := fun z u => q z * Real.cos (u * a z))
      (g' := fun z u => -q z * a z * Real.sin (u * a z)) ?_ ?_ ?_ u
    · intro z u
      convert ((Real.hasDerivAt_cos (u * a z)).comp u
        ((hasDerivAt_id u).mul_const (a z))).const_mul (q z) using 1
      all_goals simp [mul_assoc, mul_comm]
    · intro z u
      simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hq z)]
      exact mul_le_of_le_one_right (mul_nonneg (hq z) (abs_nonneg _)) (Real.abs_sin_le_one _)
    · simpa using hs
  have hterm (z : Site) (u : ℝ) :
      ‖-(q z * a z ^ 2) * Real.cos (u * a z)‖ ≤ q z * a z ^ 2 := by
    rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (hq z) (sq_nonneg _))]
    exact mul_le_of_le_one_right (mul_nonneg (hq z) (sq_nonneg _)) (Real.abs_cos_le_one _)
  have hdd (u : ℝ) : HasDerivAt g (h u) u := by
    refine hasDerivAt_tsum (y₀ := (0 : ℝ)) hm
      (g := fun z u => -q z * a z * Real.sin (u * a z))
      (g' := fun z u => -(q z * a z ^ 2) * Real.cos (u * a z)) ?_ hterm ?_ u
    · intro z u
      convert ((Real.hasDerivAt_sin (u * a z)).comp u
        ((hasDerivAt_id u).mul_const (a z))).const_mul (-q z * a z) using 1
      all_goals simp [mul_assoc, mul_comm, mul_left_comm, pow_two]
    · simp
  have he : deriv f = g := funext fun u => (hd u).deriv
  have he' : deriv g = h := funext fun u => (hdd u).deriv
  have hcont : Continuous h := continuous_tsum (fun z => by fun_prop) hm hterm
  have hc : ContDiff ℝ 2 f := by
    rw [show (2 : WithTop ℕ∞) = 1 + 1 by rfl, contDiff_succ_iff_deriv, he]
    exact ⟨fun u => (hd u).differentiableAt, by simp,
      contDiff_one_iff_deriv.2 ⟨fun u => (hdd u).differentiableAt, he'.symm ▸ hcont⟩⟩
  change ContDiff ℝ 2 f ∧ f 0 = _ ∧ deriv f 0 = 0 ∧ iteratedDeriv 2 f 0 = _
  refine ⟨hc, by simp [f], ?_, ?_⟩
  · rw [he]
    simp [g]
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, he, he']
  simp [h, tsum_neg]

private theorem axis_data (q : Site → ℝ) (hq : ∀ z, 0 ≤ q z)
    (hs : Summable (fun z => (1 + ‖latticeEuclid z‖ ^ 2) * q z)) :
    let F := fun e u => (∑' z, (q z : ℂ) • mFourier z (physicalAxis e u)).re
    (∀ e, ContDiff ℝ 2 (F e) ∧ F e 0 = ∑' z, q z ∧ deriv (F e) 0 = 0) ∧
      (∑ e : Fin 6, iteratedDeriv 2 (F e) 0) = -(∑' z, ‖latticeEuclid z‖ ^ 2 * q z) := by
  let F := fun e u => (∑' z, (q z : ℂ) • mFourier z (physicalAxis e u)).re
  have hqsum : Summable q := hs.of_nonneg_of_le hq fun z => by
    exact le_mul_of_one_le_left (hq z) (by nlinarith [sq_nonneg ‖latticeEuclid z‖])
  have hcoord (e : Fin 6) : Summable (fun z : Site => (z e : ℝ) ^ 2 * q z) := by
    refine hs.of_nonneg_of_le (fun z => mul_nonneg (sq_nonneg _) (hq z)) fun z => ?_
    refine mul_le_mul_of_nonneg_right ?_ (hq z)
    rw [radial_sq]
    linarith [Finset.single_le_sum (f := fun i => (z i : ℝ) ^ 2)
      (fun i _ => sq_nonneg (z i : ℝ)) (Finset.mem_univ e)]
  have hd (e : Fin 6) := cosine_data q (fun z => (z e : ℝ)) hq hqsum
    ((hcoord e).congr fun z => mul_comm _ _)
  have he (e : Fin 6) : F e = fun u => ∑' z, q z * Real.cos (u * (z e : ℝ)) := by
    funext u
    dsimp only [F]
    rw [real_fourier_series q hq hqsum]
    simp_rw [axis_phase]
  refine ⟨fun e => ?_, ?_⟩
  · change ContDiff ℝ 2 (F e) ∧ F e 0 = _ ∧ deriv (F e) 0 = 0
    rw [he]
    exact ⟨(hd e).1, (hd e).2.1, (hd e).2.2.1⟩
  · change (∑ e, iteratedDeriv 2 (F e) 0) = _
    have he' (e : Fin 6) : iteratedDeriv 2 (F e) 0 = -(∑' z : Site, (z e : ℝ) ^ 2 * q z) := by
      rw [he]
      simpa only [mul_comm] using (hd e).2.2.2
    simp_rw [he', Finset.sum_neg_distrib, radial_sq, Finset.sum_mul]
    rw [Summable.tsum_finsetSum (fun i _ => hcoord i)]

private theorem ratio_curvature {f g r : ℝ → ℝ} (hf : ContDiff ℝ 2 f)
    (hg : ContDiff ℝ 2 g) (h : ∀ u, f u = r u * g u) (hn : ∀ u, g u ≠ 0)
    (hf₀ : f 0 = 1) (hg₀ : g 0 = 1) (hg₁ : deriv g 0 = 0) :
    ContDiffAt ℝ 2 r 0 ∧ iteratedDeriv 2 r 0 = iteratedDeriv 2 f 0 - iteratedDeriv 2 g 0 := by
  have hr : r = fun u => f u / g u := funext fun u => by rw [h, mul_div_cancel_right₀ _ (hn u)]
  have hc : ContDiff ℝ 2 r := hr.symm ▸ hf.div hg hn
  have hr₀ : r 0 = 1 := by
    rw [hr]
    simp only [hf₀, hg₀, div_one]
  have hmul := iteratedDeriv_fun_mul (n := 2) (x := 0) hc.contDiffAt hg.contDiffAt
  rw [← funext h] at hmul
  norm_num [Finset.sum_range_succ, iteratedDeriv_one, hg₀, hg₁, hr₀] at hmul
  exact ⟨hc.contDiffAt, by linarith⟩

private theorem log_transform_derivative {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ₀ : 0 < (β : ℝ)) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (hφ : 0 < phi L β θ)
    (hσ : ∀ z, 0 ≤ sigmaLaw L β z) (hσsum : Summable (sigmaLaw L β))
    (hRayleigh : (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re =
      (markRayleigh L β θ).re * phi L β θ) :
    HasDerivWithinAt
      (fun b : ℝ => Real.log (chiReal L b * phi L b.toNNReal θ))
      (flowG L β * chiReal L β * (markRayleigh L β θ).re) (Ici 0) (β : ℝ) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβ'
  have hG := Auxiliary243.flowG_pos hL hβ
  have hw (z : Site) : ‖(mFourier z θ).re‖ ≤ 1 + ‖latticeEuclid z‖ ^ 2 :=
    (Auxiliary23.abs_re_mFourier_le θ z).trans (by linarith [sq_nonneg ‖latticeEuclid z‖])
  have hd := (weighted_twoPoint_derivative hL hβ₀ hβ hw).1
  rw [derivative_sum_eq_sigma hG hχ, ← real_fourier_series _ hσ hσsum θ, hRayleigh] at hd
  have he : (fun b : ℝ => chiReal L b * phi L b.toNNReal θ) =ᶠ[𝓝 (β : ℝ)]
      (fun b : ℝ => ∑' z, (twoPoint L b.toNNReal z).toReal * (mFourier z θ).re) := by
    filter_upwards [(ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually
      (gt_mem_nhds hβ')] with b hb
    have hχb := chiReal_pos hb
    rw [Auxiliary23.phi_eq_tsum hb θ, chiReal_coe, chiReal, ← mul_div_assoc]
    exact mul_div_cancel_left₀ _ (show (susceptibility L b.toNNReal).toReal ≠ 0 from hχb.ne')
  have hv := (hd.congr_of_eventuallyEq he).hasDerivWithinAt (s := Ici 0)
  have hlog := hv.log (by simpa only [Real.toNNReal_coe] using (mul_pos hχ hφ).ne')
  convert hlog using 1
  simp only [Real.toNNReal_coe]
  field_simp [hχ.ne', hφ.ne']

set_option linter.unusedVariables false in
/-- The Laplacian sums axis derivatives in physical frequency k, with torus coordinate k/(2π). The
real Rayleigh coefficient and the real positive two-point transform give the real logarithmic
derivative. -/
theorem cycle_rayleigh_rate_curvature_of_inputs
    (h_sigma_transform_eq_rayleigh : ∀ (L : ℕ) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      Summable (fun z => sigmaLaw L β z) ∧
      (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
        volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
      volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
        markRayleigh L β θ * (phi L β θ : ℂ))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let rk := fun θ => (markRayleigh L β θ).re
        let axis := fun (e : Fin 6) (u : ℝ) =>
          rk (fun d => ((Pi.single e (u / (2 * Real.pi)) : Fin 6 → ℝ) d : UnitAddCircle))
        (∀ θ : UnitAddTorus (Fin 6),
          HasDerivWithinAt
            (fun b : ℝ => Real.log (chiReal L b * phi L b.toNNReal θ))
            (flowG L β * chiReal L β * rk θ) (Ici 0) (β : ℝ)) ∧
        (∀ e : Fin 6, ContDiffAt ℝ 2 (axis e) 0) ∧
        -(∑ e : Fin 6, iteratedDeriv 2 (axis e) 0) =
          xiSqReal L β * (1 + uRate L β) := by
  refine ⟨1, ?_⟩
  intro L hL T _ β hβ hentry _
  have hβ₀ : 0 < (β : ℝ) := by
    by_contra! h
    have hb : β = 0 := le_antisymm (NNReal.coe_le_coe.mp h) bot_le
    rw [hb, NNReal.coe_zero, flowTime, Auxiliary297.chiReal_zero, Real.log_one] at hentry
    have hr := one_le_entryR hL
    have hs : 0 < entryR L ^ 2 := by positivity
    exact hs.not_ge hentry
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hβ)
  obtain ⟨hσ, hσw, hσmass, hmoment⟩ := moment_data hL hβ₀ hβ
  have hφ (θ : UnitAddTorus (Fin 6)) : 0 < phi L β θ := by
    have h := phi_bounds_of_inputs (fun _ _ hb φ => fourier_mark_norm hb φ) hL hβ θ
    exact h.2.2.1.trans_le h.2.2.2
  have hRayleigh (θ : UnitAddTorus (Fin 6)) :
      (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re =
        (markRayleigh L β θ).re * phi L β θ := by
    have h := h_sigma_transform_eq_rayleigh L β hβ θ
    rw [h.2.1, h.2.2, Complex.mul_re]
    simp
  let φ (e : Fin 6) (u : ℝ) := phi L β (physicalAxis e u)
  let ω (e : Fin 6) (u : ℝ) := (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (physicalAxis e u)).re
  let r (e : Fin 6) (u : ℝ) := (markRayleigh L β (physicalAxis e u)).re
  have hμw : Summable (fun z => (1 + ‖latticeEuclid z‖ ^ 2) * normalizedTwoPoint L β z) := by
    have h := (ENNReal.summable_toReal (weighted_twoPoint_lt_top hβ).ne).div_const (chiReal L β)
    have hw (z : Site) : (momentWeight z).toReal = 1 + ‖latticeEuclid z‖ ^ 2 :=
      ENNReal.toReal_ofReal (by positivity)
    simpa only [ENNReal.toReal_mul, hw, normalizedTwoPoint, mul_div_assoc] using h
  have hμ₂ : (∑' z, ‖latticeEuclid z‖ ^ 2 * normalizedTwoPoint L β z) = xiSqReal L β := by
    rw [xiSqReal, Real.toNNReal_coe, spatial_moment_real]
    simp_rw [normalizedTwoPoint, ← mul_div_assoc]
    rw [tsum_div_const]
  obtain ⟨hω, hω₂⟩ := axis_data (sigmaLaw L β) hσ hσw
  obtain ⟨hφdata, hφ₂⟩ := axis_data (normalizedTwoPoint L β) (normalizedTwoPoint_nonneg L β) hμw
  change (∀ e, ContDiff ℝ 2 (φ e) ∧ φ e 0 = _ ∧ deriv (φ e) 0 = 0) at hφdata
  change (∑ e, iteratedDeriv 2 (φ e) 0) = _ at hφ₂
  change (∀ e, ContDiff ℝ 2 (ω e) ∧ ω e 0 = _ ∧ deriv (ω e) 0 = 0) at hω
  change (∑ e, iteratedDeriv 2 (ω e) 0) = -sigmaMoment L β 2 at hω₂
  have haxis (e : Fin 6) := ratio_curvature (hω e).1 (hφdata e).1
    (r := r e) (fun u => hRayleigh (physicalAxis e u)) (fun u => (hφ (physicalAxis e u)).ne')
    ((hω e).2.1.trans hσmass) ((hφdata e).2.1.trans (tsum_normalizedTwoPoint hβ)) (hφdata e).2.2
  refine ⟨fun θ => log_transform_derivative hL hβ₀ hβ θ (hφ θ) hσ
    (h_sigma_transform_eq_rayleigh L β hβ θ).1 (hRayleigh θ), fun e => (haxis e).1, ?_⟩
  change -(∑ e, iteratedDeriv 2 (r e) 0) = _
  simp_rw [fun e => (haxis e).2]
  rw [Finset.sum_sub_distrib, hω₂, hφ₂, hμ₂]
  linarith only [hmoment]

end Z6
