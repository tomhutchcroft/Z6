module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Bridge.Critical
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FourierAttachmentFixedSetDerivativeAux
import Z6.Foundations.FlowVariables
import Z6.Model.Monotonicity
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Spatial.AttachmentSquareCurvatureAux

/-!
# Spatial moment flow

Conditional on the box truncation and the uniform integrability inputs (not needed by this route).
The box-to-lattice transfer needed here is the termwise `β`-derivative of the weighted series `∑
|z|^p τ_β(z)`. It follows from the sitewise derivative `∂_β τ(z)`, bounded by the BK convolution
`τ * J * τ` at a larger subcritical intensity, whose weighted sums are finite below `β_c`; the
weight is `(1 + |z|)^p`.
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

private theorem twoPoint_mono_intensity (L : ℕ) {b c : ℝ≥0} (h : b ≤ c) (z : Site) :
    twoPoint L b z ≤ twoPoint L c z := by
  classical
  rw [twoPoint_eq_lintegral, twoPoint_eq_lintegral]
  refine lintegral_cluster_mono L h (measurable_one.indicator (measurableSet_mem z)) ?_
  intro A B hAB
  by_cases hz : z ∈ A
  · simp [hz, hAB hz]
  · simp [Set.indicator_apply, hz]

/-! ### Weights and the finiteness of weighted sums -/

private theorem pmoment_series (L : ℕ) (b : ℝ≥0) (k : ℕ) :
    (∫⁻ ω, ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid (x : Site)‖ ^ k)
      ∂percolationMeasure L b) =
      ∑' z : Site, ENNReal.ofReal (‖latticeEuclid z‖ ^ k) * twoPoint L b z := by
  classical
  have hreindex (ω : Bond → Bool) :
      (∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid (x : Site)‖ ^ k)) =
        ∑' z : Site, {η : Bond → Bool | z ∈ cluster η 0}.indicator
          (fun _ => ENNReal.ofReal (‖latticeEuclid z‖ ^ k)) ω := by
    rw [tsum_subtype (cluster ω 0) (fun z : Site => ENNReal.ofReal (‖latticeEuclid z‖ ^ k))]
    rfl
  simp_rw [hreindex]
  rw [lintegral_tsum fun z => (measurable_const.indicator
    (measurableSet_mem_cluster z)).aemeasurable]
  simp_rw [lintegral_indicator_const (measurableSet_mem_cluster _), twoPoint]

private theorem spatialMoment_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) :
    ∫⁻ ω, ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
      ∂percolationMeasure L β < ⊤ := by
  refine Foundations.lintegral_lt_top_of_ball_bound hβ _
    (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 3) (n := k)) (6 + k) fun ω m hm => ?_
  have hpt (x : cluster ω 0) : ‖latticeEuclid x‖ ≤ 3 * (2 * m + 1 : ℝ) := by
    have hs : ‖latticeEuclid x‖ ^ 2 ≤ 6 * (m : ℝ) ^ 2 := by
      rw [EuclideanSpace.real_norm_sq_eq]
      calc ∑ i, (latticeEuclid x i) ^ 2 ≤ ∑ _i : Fin 6, (m : ℝ) ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            have hi := Foundations.abs_le_of_norm_lt (hm x x.2) i
            change (((x : Fin 6 → ℤ) i : ℝ) ^ 2) ≤ _
            have hi' : |((x : Fin 6 → ℤ) i : ℝ)| ≤ (m : ℝ) := by exact_mod_cast hi
            exact sq_le_sq' (abs_le.1 hi').1 (abs_le.1 hi').2
        _ = _ := by simp
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    exact hs.trans (by nlinarith [sq_nonneg (m : ℝ), Nat.cast_nonneg (α := ℝ) m])
  have henc := ENat.toENNReal_le.2 (Foundations.encard_le_of_forall_norm_lt hm)
  calc ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
      ≤ ∑' _x : cluster ω 0, ENNReal.ofReal ((3 * (2 * m + 1 : ℝ)) ^ k) :=
        tsum_le_tsum fun x =>
          ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hpt x) _)
    _ = ((cluster ω 0).encard : ℝ≥0∞) * _ := ENNReal.tsum_set_const _ _
    _ ≤ _ := mul_le_mul_left henc _
    _ = _ := by
      rw [ENat.toENNReal_coe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
      push_cast
      rw [mul_pow, pow_add]
      congr 1
      ring

private noncomputable def momentWeight (p : ℕ) (z : Site) : ℝ≥0∞ :=
  ENNReal.ofReal ((1 + ‖latticeEuclid z‖) ^ p)

private theorem norm_latticeEuclid_add_le (x y : Site) :
    ‖latticeEuclid (x + y)‖ ≤ ‖latticeEuclid x‖ + ‖latticeEuclid y‖ := by
  have hxy : latticeEuclid (x + y) = latticeEuclid x + latticeEuclid y := by
    ext i
    simp [latticeEuclid]
  rw [hxy]
  exact norm_add_le _ _

private theorem momentWeight_add_le (p : ℕ) (x y : Site) :
    momentWeight p (x + y) ≤ momentWeight p x * momentWeight p y := by
  unfold momentWeight
  rw [← ENNReal.ofReal_mul (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  rw [← mul_pow]
  refine pow_le_pow_left₀ (by positivity) ?_ p
  nlinarith [norm_latticeEuclid_add_le x y, norm_nonneg (latticeEuclid x),
    norm_nonneg (latticeEuclid y),
    mul_nonneg (norm_nonneg (latticeEuclid x)) (norm_nonneg (latticeEuclid y))]

private theorem one_le_momentWeight (p : ℕ) (z : Site) : 1 ≤ momentWeight p z := by
  unfold momentWeight
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal
    (one_le_pow₀ (by linarith [norm_nonneg (latticeEuclid z)]))

private theorem one_add_pow_le (p : ℕ) (r : ℝ) (hr : 0 ≤ r) :
    (1 + r) ^ p ≤ 2 ^ p * (1 + r ^ p) := by
  rcases le_total r 1 with h | h
  · calc (1 + r) ^ p ≤ 2 ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
      _ ≤ 2 ^ p * (1 + r ^ p) :=
        le_mul_of_one_le_right (by positivity) (by linarith [pow_nonneg hr p])
  · calc (1 + r) ^ p ≤ (2 * r) ^ p := pow_le_pow_left₀ (by linarith) (by linarith) p
      _ = 2 ^ p * r ^ p := mul_pow _ _ _
      _ ≤ 2 ^ p * (1 + r ^ p) :=
        mul_le_mul_of_nonneg_left (by linarith) (by positivity)

private theorem weighted_twoPoint_lt_top (p : ℕ) {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    (∑' z, momentWeight p z * twoPoint L b z) < ⊤ := by
  have h1 (z : Site) : momentWeight p z * twoPoint L b z ≤ ENNReal.ofReal (2 ^ p) *
      (twoPoint L b z + ENNReal.ofReal (‖latticeEuclid z‖ ^ p) * twoPoint L b z) := by
    have h : momentWeight p z ≤
        ENNReal.ofReal (2 ^ p) * (1 + ENNReal.ofReal (‖latticeEuclid z‖ ^ p)) := by
      unfold momentWeight
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (one_add_pow_le p _ (norm_nonneg _))
    calc momentWeight p z * twoPoint L b z
        ≤ (ENNReal.ofReal (2 ^ p) * (1 + ENNReal.ofReal (‖latticeEuclid z‖ ^ p))) *
            twoPoint L b z := by gcongr
      _ = _ := by ring
  calc (∑' z, momentWeight p z * twoPoint L b z)
      ≤ ∑' z, ENNReal.ofReal (2 ^ p) *
        (twoPoint L b z + ENNReal.ofReal (‖latticeEuclid z‖ ^ p) * twoPoint L b z) :=
        tsum_le_tsum h1
    _ = ENNReal.ofReal (2 ^ p) * (susceptibility L b +
        ∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ p) * twoPoint L b z) := by
      rw [ENNReal.tsum_mul_left, tsum_add, tsum_twoPoint]
    _ < ⊤ := by
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
        ⟨susceptibility_lt_top hb, ?_⟩)
      rw [← pmoment_series]
      exact spatialMoment_finite hb p

private theorem summable_moment (p : ℕ) {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    Summable fun z => ‖latticeEuclid z‖ ^ p * (twoPoint L b z).toReal := by
  refine Summable.of_nonneg_of_le (fun z => by positivity) (fun z => ?_)
    (ENNReal.summable_toReal (weighted_twoPoint_lt_top p hb).ne)
  rw [ENNReal.toReal_mul, momentWeight, ENNReal.toReal_ofReal (by positivity)]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith) p) ENNReal.toReal_nonneg

private noncomputable def joinedBound (L : ℕ) (b : ℝ≥0) (z : Site) : ℝ≥0∞ :=
  ∑' a : Site, ∑' d : Site, twoPoint L b a * ENNReal.ofReal (interaction L d) *
    twoPoint L b (z-a-d)

private theorem weighted_joinedBound_lt_top (p : ℕ) {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    (∑' z, momentWeight p z * joinedBound L b z) < ⊤ := by
  let T := twoPoint L b
  let J (z : Site) := ENNReal.ofReal (interaction L z)
  let U := momentWeight p
  have hJ : (∑' z, U z * J z) < ⊤ := by
    let S := Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))
    rw [tsum_eq_sum (s := S) (fun z hz => by
      simp [J, Bridge.interaction_eq_zero_of_notMem L z hz])]
    exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hU (a d v : Site) : U (a+d+v) ≤ U a * U d * U v :=
    (momentWeight_add_le p _ _).trans (mul_le_mul' (momentWeight_add_le p a d) le_rfl)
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
        (U a * T a) * ((U d * J d) * (U v * T v)) := by
      refine tsum_le_tsum fun a => tsum_le_tsum fun d =>
        tsum_le_tsum fun v => ?_
      exact (mul_le_mul' (hU a d v) (le_refl (T a * J d * T v))).trans_eq (by ac_rfl)
    _ = (∑' z, U z * T z) * ((∑' z, U z * J z) * ∑' z, U z * T z) := by
      simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
    _ < ⊤ := ENNReal.mul_lt_top (weighted_twoPoint_lt_top p hb)
      (ENNReal.mul_lt_top hJ (weighted_twoPoint_lt_top p hb))

private noncomputable def pointDeriv (L : ℕ) (b : ℝ) (z : Site) : ℝ :=
  derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b

private theorem pointDeriv_data (p : ℕ) {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0}
    (hb : b ≤ c) (hc : (c : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    HasDerivWithinAt (fun t : ℝ => (twoPoint L t.toNNReal z).toReal)
      (pointDeriv L b z) (Ici 0) b ∧
    0 ≤ pointDeriv L b z ∧ pointDeriv L b z ≤ (joinedBound L c z).toReal := by
  have h := twoPoint_derivative hL ((ENNReal.coe_le_coe.2 hb).trans_lt hc) z
  have hEq : pointDeriv L b z = (∑' A, rootProb L b A * attachMeasure L b A z).toReal :=
    h.derivWithin (uniqueDiffOn_Ici 0 _ b.coe_nonneg)
  rw [hEq]
  refine ⟨h, ENNReal.toReal_nonneg, ENNReal.toReal_mono ?_ ?_⟩
  · have hle : joinedBound L c z ≤ momentWeight p z * joinedBound L c z :=
      le_mul_of_one_le_left' (one_le_momentWeight p z)
    exact ((hle.trans (le_tsum (f := fun v => momentWeight p v * joinedBound L c v)
      z)).trans_lt (weighted_joinedBound_lt_top p hc)).ne
  · refine (joining_upper ((ENNReal.coe_le_coe.2 hb).trans_lt hc) z).trans ?_
    refine tsum_le_tsum fun a => tsum_le_tsum fun d => ?_
    exact mul_le_mul' (mul_le_mul' (twoPoint_mono_intensity L hb a) le_rfl)
      (twoPoint_mono_intensity L hb (z-a-d))

private theorem weighted_twoPoint_derivative (p : ℕ) {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb₀ : 0 < (b : ℝ)) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {w : Site → ℝ} (hw : ∀ z, ‖w z‖ ≤ (1 + ‖latticeEuclid z‖) ^ p) :
    HasDerivAt (fun t : ℝ => ∑' z, (twoPoint L t.toNNReal z).toReal * w z)
      (∑' z, pointDeriv L b z * w z) b ∧
    Summable (fun z => (1 + ‖latticeEuclid z‖) ^ p * pointDeriv L b z) := by
  obtain ⟨c, hbc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hbc' : (b : ℝ) < c := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hbc)
  let u (z : Site) := (momentWeight p z * joinedBound L c z).toReal
  have hu : Summable u :=
    ENNReal.summable_toReal (weighted_joinedBound_lt_top p hc).ne
  have huEq (z : Site) : u z = (1 + ‖latticeEuclid z‖) ^ p * (joinedBound L c z).toReal := by
    dsimp only [u]
    rw [ENNReal.toReal_mul, momentWeight, ENNReal.toReal_ofReal (by positivity)]
  have hs : Summable fun z => (momentWeight p z * twoPoint L b z).toReal :=
    ENNReal.summable_toReal (weighted_twoPoint_lt_top p hb).ne
  have hI : (b : ℝ) ∈ Ioo (0 : ℝ) c := ⟨hb₀, hbc'⟩
  have hdata (z : Site) (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) c) :
      HasDerivAt (fun x : ℝ => (twoPoint L x.toNNReal z).toReal)
        (pointDeriv L t z) t ∧
      0 ≤ pointDeriv L t z ∧ pointDeriv L t z ≤ (joinedBound L c z).toReal := by
    have h := pointDeriv_data p hL (Real.toNNReal_le_iff_le_coe.mpr ht.2.le) hc z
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

private theorem chi_eq_series (L : ℕ) (t : ℝ) :
    chiReal L t = ∑' z, (twoPoint L t.toNNReal z).toReal := by
  rw [← ENNReal.tsum_toReal_eq (twoPoint_ne_top L t.toNNReal), tsum_twoPoint, chiReal]

private theorem twoPointMoment_eq (L p : ℕ) {b : ℝ} (hb : 0 ≤ b) :
    twoPointMoment L b.toNNReal p =
      (∑' z, (twoPoint L b.toNNReal z).toReal * ‖latticeEuclid z‖ ^ p) / chiReal L b := by
  unfold twoPointMoment normalizedTwoPoint
  rw [Real.coe_toNNReal b hb, ← tsum_div_const]
  exact tsum_congr fun z => by ring

private theorem moment_hasDeriv (p : ℕ) {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < (β : ℝ)) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    HasDerivAt (fun t : ℝ => ∑' z, (twoPoint L t.toNNReal z).toReal * ‖latticeEuclid z‖ ^ p)
      (∑' z, pointDeriv L β z * ‖latticeEuclid z‖ ^ p) β ∧
    Summable (fun z => ‖latticeEuclid z‖ ^ p * pointDeriv L β z) := by
  obtain ⟨h1, h2⟩ := weighted_twoPoint_derivative p hL hβ0 hβ
    (w := fun z => ‖latticeEuclid z‖ ^ p) (fun z => by
      rw [Real.norm_of_nonneg (by positivity)]
      exact pow_le_pow_left₀ (norm_nonneg _) (by linarith) p)
  refine ⟨h1, Summable.of_nonneg_of_le (fun z => mul_nonneg (by positivity)
    (pointDeriv_data p hL le_rfl hβ z).2.1) (fun z => ?_) h2⟩
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (norm_nonneg _) (by linarith) p) (pointDeriv_data p hL le_rfl hβ z).2.1

/-- Conditional form of `spatial_moment_flow`: the two foundations inputs are premises (the termwise
derivative of the weighted series is proved here from the sitewise derivative and its BK bound, so
they are not used). -/
theorem spatial_moment_flow_of_inputs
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
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (_hL : 1 ≤ L) (β₂ : ℝ≥0)
        (_hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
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
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    Summable (fun z => ‖latticeEuclid z‖ ^ p * normalizedTwoPoint L β z) ∧
    Summable (fun z => ‖latticeEuclid z‖ ^ p * sigmaLaw L β z) ∧
    DifferentiableAt ℝ (fun b : ℝ => twoPointMoment L b.toNNReal p) β ∧
    timeDeriv L (fun b : ℝ => twoPointMoment L b.toNNReal p) β + twoPointMoment L β p =
      sigmaMoment L β p ∧
    twoPointMoment L β 2 = xiSqReal L β ∧
    sigmaMoment L β 2 = (2 + uRate L β) * xiSqReal L β ∧
    (spatialSecondMoment L β).toReal = chiReal L β * twoPointMoment L β 2 := by
  have _ := h_box_truncation
  have _ := h_subcritical_uniform_integrability
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hβr : (0 : ℝ) < β := NNReal.coe_pos.2 hβ0
  have hχ := chiReal_pos hβ'
  have hG := Auxiliary243.flowG_pos hL hβ
  obtain ⟨hD0, -⟩ := moment_hasDeriv 0 hL hβr hβ
  obtain ⟨hDp, hdomp⟩ := moment_hasDeriv p hL hβr hβ
  obtain ⟨hD2, -⟩ := moment_hasDeriv 2 hL hβr hβ
  have hχfun : (fun t : ℝ => ∑' z, (twoPoint L t.toNNReal z).toReal *
      ‖latticeEuclid z‖ ^ 0) = chiReal L := by
    funext t
    simp only [pow_zero, mul_one]
    exact (chi_eq_series L t).symm
  rw [hχfun] at hD0
  have hdχ : (∑' z, pointDeriv L β z * ‖latticeEuclid z‖ ^ 0) =
      flowG L β * chiReal L β ^ 2 := by
    rw [flowG_eq_deriv L hβr, hD0.deriv]
    field_simp
  rw [hdχ] at hD0
  -- the moment as a quotient
  have hMfun : (fun b : ℝ => twoPointMoment L b.toNNReal p) =ᶠ[𝓝 (β : ℝ)]
      fun b : ℝ => (∑' z, (twoPoint L b.toNNReal z).toReal * ‖latticeEuclid z‖ ^ p) /
        chiReal L b := by
    filter_upwards [Ioi_mem_nhds hβr] with b hb
    exact twoPointMoment_eq L p (le_of_lt hb)
  have hM := (hDp.div hD0 hχ.ne').congr_of_eventuallyEq hMfun
  have hSβ : ∀ q : ℕ, twoPointMoment L β q =
      (∑' z, (twoPoint L β z).toReal * ‖latticeEuclid z‖ ^ q) / chiReal L β := by
    intro q
    simpa only [Real.toNNReal_coe] using twoPointMoment_eq L q (β.coe_nonneg)
  have hσ : ∀ q : ℕ, sigmaMoment L β q =
      (∑' z, pointDeriv L β z * ‖latticeEuclid z‖ ^ q) /
        (flowG L β * chiReal L β ^ 2) := by
    intro q
    unfold sigmaMoment
    rw [← tsum_div_const]
    refine tsum_congr fun z => ?_
    unfold sigmaLaw pointDeriv
    ring
  have hs2 : (spatialSecondMoment L β).toReal =
      ∑' z, (twoPoint L β z).toReal * ‖latticeEuclid z‖ ^ 2 := by
    rw [spatial_moment_real]
    exact tsum_congr fun z => mul_comm _ _
  have hsd : Summable (fun z => ‖latticeEuclid z‖ ^ p * (twoPoint L β z).toReal) :=
    summable_moment p hβ
  have hxi : twoPointMoment L β 2 = xiSqReal L β := by
    rw [hSβ, ← hs2]
    simp only [xiSqReal, Real.toNNReal_coe]
  have hspos : 0 < (spatialSecondMoment L β).toReal :=
    ENNReal.toReal_pos (spatialSecondMoment_pos hL hβ0).ne' (spatialSecondMoment_lt_top hβ).ne
  refine ⟨?_, ?_, hM.differentiableAt, ?_, hxi, ?_, ?_⟩
  · refine (hsd.div_const (chiReal L β)).congr fun z => ?_
    simp only [normalizedTwoPoint, mul_div_assoc]
  · refine (hdomp.div_const (flowG L β * chiReal L β ^ 2)).congr fun z => ?_
    unfold sigmaLaw pointDeriv
    ring
  · rw [timeDeriv_eq _ β.coe_nonneg hβ', derivWithin_of_mem_nhds (Ici_mem_nhds hβr),
      hM.deriv, hSβ, hσ]
    have hg := hG.ne'
    have hc := hχ.ne'
    simp only [Real.toNNReal_coe]
    field_simp
    ring
  · have hm : HasDerivAt (fun t : ℝ => (spatialSecondMoment L t.toNNReal).toReal)
        (∑' z, pointDeriv L β z * ‖latticeEuclid z‖ ^ 2) β := by
      have hmEq : (fun t : ℝ => ∑' z, (twoPoint L t.toNNReal z).toReal *
          ‖latticeEuclid z‖ ^ 2) = fun t : ℝ => (spatialSecondMoment L t.toNNReal).toReal := by
        funext t
        rw [spatial_moment_real]
        exact tsum_congr fun z => mul_comm _ _
      rw [hmEq] at hD2
      exact hD2
    have hS := flowS_pos hL hβr hβ'
    have hSd := (hm.fun_div (hD0.fun_pow 2) (pow_ne_zero _ hχ.ne')).log (by
      simpa only [flowS, xiSqReal, div_div, pow_two] using hS.ne')
    have he : (fun t : ℝ => Real.log ((spatialSecondMoment L t.toNNReal).toReal /
        chiReal L t ^ 2)) = (fun t => Real.log (flowS L t)) := by
      funext t
      simp only [flowS, xiSqReal, div_div, pow_two]
    rw [he] at hSd
    rw [uRate, timeDeriv_eq _ β.coe_nonneg hβ', derivWithin_of_mem_nhds (Ici_mem_nhds hβr),
      hSd.deriv, hσ]
    simp only [xiSqReal, Real.toNNReal_coe]
    field_simp
    ring
  · rw [hxi, xiSqReal]
    simp only [Real.toNNReal_coe]
    field_simp

end Z6
