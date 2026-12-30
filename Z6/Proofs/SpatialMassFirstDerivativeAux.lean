module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.Brackets
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZeroAux
import Z6.Spatial.AttachmentSquareCurvatureAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Evolution.FourierAttachmentFixedSetDerivativeAux
import Z6.Foundations.FlowVariables
import Z6.Assembly.BoxTruncation
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.TwoPointDerivPivotalAux

/-! # Weighted free-box limit for the spatial mass -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary821

abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool

noncomputable def sqDist (x : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (‖latticeEuclid x‖ ^ 2)

noncomputable def rootProb (L : ℕ) (b : ℝ≥0) (A : Finset Site) : ℝ≥0∞ :=
  percolationMeasure L b {ω | cluster ω 0 = (A : Set Site)}

noncomputable def pointGain (L : ℕ) (b : ℝ≥0) (z : Site) : ℝ≥0∞ :=
  ∑' A, rootProb L b A * attachMeasure L b A z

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

private theorem twoPoint_derivative {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    HasDerivWithinAt (fun c : ℝ => (twoPoint L c.toNNReal z).toReal)
      (pointGain L b z).toReal (Ici 0) b := by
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
  simp [F, pointGain, rootProb, finLift_coe]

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

open Auxiliary817

private theorem derivativeBound_series (L : ℕ) (b : ℝ≥0) (x : Site) :
    derivativeBound L b x =
      ∑' a : Site, ∑' d : Site, twoPoint L b a * ENNReal.ofReal (interaction L d) *
        twoPoint L b (x - a - d) := by
  unfold derivativeBound
  refine tsum_congr fun a => ?_
  rw [← (Equiv.addLeft a).tsum_eq (connectionProduct L b x a)]
  exact tsum_congr fun d => by
    simp only [connectionProduct, Auxiliary2965.rate, Equiv.coe_addLeft, add_sub_cancel_left]
    rw [show x - (a + d) = x - a - d by abel]
    ac_rfl

private theorem joining_upper {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    pointGain L b z ≤ derivativeBound L b z := by
  classical
  rw [derivativeBound_series]
  unfold pointGain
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

private theorem weighted_twoPoint_lt_top {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    (∑' z, momentWeight 2 z * twoPoint L b z) < ⊤ := by
  have h1 (z : Site) : momentWeight 2 z * twoPoint L b z ≤ ENNReal.ofReal (2 ^ 2) *
      (twoPoint L b z + ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * twoPoint L b z) := by
    have h : momentWeight 2 z ≤
        ENNReal.ofReal (2 ^ 2) * (1 + ENNReal.ofReal (‖latticeEuclid z‖ ^ 2)) := by
      unfold momentWeight
      rw [← ENNReal.ofReal_one, ← ENNReal.ofReal_add zero_le_one (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (one_add_pow_le 2 _ (norm_nonneg _))
    calc momentWeight 2 z * twoPoint L b z
        ≤ (ENNReal.ofReal (2 ^ 2) * (1 + ENNReal.ofReal (‖latticeEuclid z‖ ^ 2))) *
            twoPoint L b z := by gcongr
      _ = _ := by ring
  calc (∑' z, momentWeight 2 z * twoPoint L b z)
      ≤ ∑' z, ENNReal.ofReal (2 ^ 2) *
        (twoPoint L b z + ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * twoPoint L b z) :=
        tsum_le_tsum h1
    _ = ENNReal.ofReal (2 ^ 2) * (susceptibility L b +
        ∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * twoPoint L b z) := by
      rw [ENNReal.tsum_mul_left, tsum_add, tsum_twoPoint]
    _ < ⊤ := by
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.add_lt_top.2
        ⟨susceptibility_lt_top hb, ?_⟩)
      rw [← Auxiliary853.spatialSecondMoment_eq_tsum]
      exact spatialSecondMoment_lt_top hb

private theorem weighted_derivativeBound_lt_top {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    (∑' z, momentWeight 2 z * derivativeBound L b z) < ⊤ := by
  simp_rw [derivativeBound_series]
  let T := twoPoint L b
  let J (z : Site) := ENNReal.ofReal (interaction L z)
  let U := momentWeight 2
  have hJ : (∑' z, U z * J z) < ⊤ := by
    let S := Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))
    rw [tsum_eq_sum (s := S) (fun z hz => by
      simp [J, Bridge.interaction_eq_zero_of_notMem L z hz])]
    exact ENNReal.sum_lt_top.2 fun _ _ => ENNReal.mul_lt_top
      ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
  have hU (a d v : Site) : U (a+d+v) ≤ U a * U d * U v :=
    (momentWeight_add_le 2 _ _).trans (mul_le_mul' (momentWeight_add_le 2 a d) le_rfl)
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
    _ < ⊤ := ENNReal.mul_lt_top (weighted_twoPoint_lt_top hb)
      (ENNReal.mul_lt_top hJ (weighted_twoPoint_lt_top hb))

private theorem hasDerivWithinAt_of_box_limit (f g : ℕ → ℝ → ℝ) (f₀ g₀ : ℝ → ℝ) {γ β : ℝ}
    (hβ : 0 ≤ β) (hβγ : β < γ)
    (hd : ∀ n b, 0 ≤ b → HasDerivWithinAt (f n) (g n b) (Set.Ici 0) b)
    (hf : ∀ b, 0 ≤ b → b ≤ γ → Tendsto (fun n => f n b) atTop (𝓝 (f₀ b)))
    (hg : ∀ ε > 0, ∃ N, ∀ n ≥ N, ∀ b, 0 ≤ b → b ≤ γ → |g n b - g₀ b| ≤ ε) :
    HasDerivWithinAt f₀ (g₀ β) (Set.Ici 0) β := by
  let F : ℕ → ℝ → ℝ := fun n b => f n (max b 0) + g n 0 * min b 0
  let G : ℕ → ℝ → ℝ := fun n b => g n (max b 0)
  let F₀ : ℝ → ℝ := fun b => f₀ (max b 0) + g₀ 0 * min b 0
  let G₀ : ℝ → ℝ := fun b => g₀ (max b 0)
  have hγ : 0 < γ := hβ.trans_lt hβγ
  have hneg (n : ℕ) : HasDerivWithinAt (F n) (g n 0) (Set.Iic 0) 0 := by
    have h1 : HasDerivAt (fun b : ℝ => f n 0 + g n 0 * b) (g n 0) 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).const_mul (g n 0)).const_add (f n 0)
    refine h1.hasDerivWithinAt.congr (fun y hy => ?_) ?_
    · have : max y 0 = 0 := max_eq_right hy
      have h2 : min y 0 = y := min_eq_left hy
      simp [F, this, h2]
    · simp [F]
  have hFd : ∀ n b, HasDerivAt (F n) (G n b) b := by
    intro n b
    rcases lt_trichotomy b 0 with hb | hb | hb
    · have h1 : HasDerivAt (fun b : ℝ => f n 0 + g n 0 * b) (g n 0) b := by
        simpa using ((hasDerivAt_id b).const_mul (g n 0)).const_add (f n 0)
      have h2 : G n b = g n 0 := by simp [G, max_eq_right hb.le]
      rw [h2]
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Iio_mem_nhds hb] with y hy
      have : max y 0 = 0 := max_eq_right (le_of_lt hy)
      have h3 : min y 0 = y := min_eq_left (le_of_lt hy)
      simp [F, this, h3]
    · subst hb
      have h1 : HasDerivWithinAt (F n) (g n 0) (Set.Ici 0) 0 := by
        refine ((hd n 0 le_rfl).congr (fun y hy => ?_) ?_)
        · have : max y 0 = y := max_eq_left hy
          have h3 : min y 0 = 0 := min_eq_right hy
          simp [F, this, h3]
        · simp [F]
      have h2 := h1.union (hneg n)
      rw [Set.Ici_union_Iic, hasDerivWithinAt_univ] at h2
      simpa [G] using h2
    · have h1 : HasDerivAt (f n) (g n b) b := (hd n b hb.le).hasDerivAt (Ici_mem_nhds hb)
      have h2 : G n b = g n b := by simp [G, max_eq_left hb.le]
      rw [h2]
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [Ioi_mem_nhds hb] with y hy
      have : max y 0 = y := max_eq_left (le_of_lt hy)
      have h3 : min y 0 = 0 := min_eq_right (le_of_lt hy)
      simp [F, this, h3]
  have hg0 : Tendsto (fun n => g n 0) atTop (𝓝 (g₀ 0)) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := hg (ε / 2) (by positivity)
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq]
    exact (hN n hn 0 le_rfl hγ.le).trans_lt (by linarith)
  have hunif : TendstoUniformlyOn G G₀ atTop (Set.Iio γ) := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨N, hN⟩ := hg (ε / 2) (by positivity)
    filter_upwards [eventually_ge_atTop N] with n hn b hb
    rw [Real.dist_eq, abs_sub_comm]
    exact (hN n hn (max b 0) (le_max_right _ _) (max_le (le_of_lt hb) hγ.le)).trans_lt
      (by linarith)
  have hfg : ∀ b ∈ Set.Iio γ, Tendsto (fun n => F n b) atTop (𝓝 (F₀ b)) := by
    intro b hb
    exact (hf (max b 0) (le_max_right _ _) (max_le hb.le hγ.le)).add (hg0.mul_const _)
  have h := hasDerivAt_of_tendstoUniformlyOn isOpen_Iio hunif
    (Eventually.of_forall fun n x _ => hFd n x) hfg (Set.mem_Iio.2 hβγ)
  refine h.hasDerivWithinAt.congr (fun y hy => ?_) ?_ |>.congr_deriv ?_
  · have : max y 0 = y := max_eq_left hy
    have h3 : min y 0 = 0 := min_eq_right hy
    simp [F₀, this, h3]
  · simp [F₀, max_eq_left hβ, min_eq_right hβ]
  · simp [G₀, max_eq_left hβ]

private theorem weighted_bound_lt_top {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    (∑' z, sqDist z * derivativeBound L b z) < ⊤ := by
  have h (z : Site) : sqDist z ≤ momentWeight 2 z :=
    ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (by linarith) 2)
  exact (tsum_le_tsum fun z => mul_le_mul' (h z) (le_refl (derivativeBound L b z))).trans_lt
    (weighted_derivativeBound_lt_top hb)

private theorem pivotal_series_le {L : ℕ} {b γ : ℝ≥0}
    (hL : 1 ≤ L) (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (hbγ : b ≤ γ)
    (x : Site) (E : Bond → Set Config)
    (hE : ∀ a d (had : ¬ (s(a, d)).IsDiag),
      E ⟨s(a, d), had⟩ ⊆ D x a d ∪ D x d a) :
    let S := ∑' e : Bond, bondRate L e * (percolationMeasure L b).real (E e)
    0 ≤ S ∧ S ≤ (derivativeBound L γ x + derivativeBound L γ x).toReal := by
  dsimp only
  have hnon (e : Bond) : 0 ≤ bondRate L e * (percolationMeasure L b).real (E e) :=
    mul_nonneg (bondRate_nonneg L e) ENNReal.toReal_nonneg
  have hm := summable_Mfun hL hγ x
  have hs := Summable.of_nonneg_of_le hnon (term_le L hbγ x E hE) hm
  have hfin : derivativeBound L γ x ≠ ⊤ := by
    apply ne_top_of_le_ne_top _ (le_tsum (derivativeBound L γ) x)
    rw [tsum_derivativeBound hL]
    exact ENNReal.mul_ne_top (susceptibility_lt_top hγ).ne (susceptibility_lt_top hγ).ne
  refine ⟨tsum_nonneg hnon, (hs.tsum_le_tsum (term_le L hbγ x E hE) hm).trans ?_⟩
  rw [← ENNReal.tsum_toReal_eq (Mfun_ne_top _ _ _)]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨hfin, hfin⟩) (tsum_Mfun_le L γ x)

private theorem point_box_limit {L : ℕ} {b : ℝ}
    (hb : (b.toNNReal : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    Tendsto (fun n => fT L x n b) atTop (𝓝 ((twoPoint L b.toNNReal x).toReal)) := by
  let μ := percolationMeasure L b.toNNReal
  let S (n : ℕ) : Set Config := {ω | x ∈ cluster (tr n ω) 0}
  have hmono : Monotone S :=
    fun n m hnm ω hw => cluster_mono (tr_mono_nat hnm ω) 0 hw
  have hS : (⋃ n, S n) =ᵐ[μ] {ω | x ∈ cluster ω 0} := by
    filter_upwards [Auxiliary853.ae_cluster_finset hb] with ω ⟨A, hA⟩
    have hbound : ∀ᶠ R : ℕ in atTop, ∀ y ∈ (A : Set Site), ∀ i, |y i| ≤ (R : ℤ) := by
      apply A.finite_toSet.eventually_all.2
      intro y _
      obtain ⟨R, hR⟩ := exists_nat_bound y
      filter_upwards [eventually_ge_atTop R] with n hn i
      exact (hR i).trans (by exact_mod_cast hn)
    obtain ⟨R, hR⟩ := hbound.exists
    have hloc : cluster (tr (R + L) ω) 0 = cluster ω 0 := by
      apply ((Z6.box_truncation L).1 (R + L) R 0 ω (fun i => by simp)).2
      intro y hy i
      simpa using hR y (hA ▸ hy) i
    simp only [Set.mem_iUnion]
    refine ⟨fun ⟨n, hn⟩ => cluster_mono (tr_le n ω) 0 hn, fun hx => ⟨R + L, ?_⟩⟩
    change x ∈ cluster (tr (R + L) ω) 0
    rwa [hloc]
  have h := tendsto_measure_iUnion_atTop (μ := μ) hmono
  rw [measure_congr hS] at h
  exact (ENNReal.tendsto_toReal (measure_ne_top μ _)).comp h

private theorem point_flux_uniform {L : ℕ} (hL : 1 ≤ L) {γ : ℝ≥0}
    (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    TendstoUniformlyOn (fun n => gT L x n) (gL L x) atTop (Icc 0 (γ : ℝ)) := by
  obtain ⟨⟨c, hc, C, hC⟩, -, -⟩ := subcritical_uniform_integrability hL hγ
  have htail (b : ℝ≥0) (hb : b ≤ γ) (n : ℕ) :
      percolationMeasure L b {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (max C 0 * Real.exp (-(c * n))) :=
    ((hC b hb).2.2 n).trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.exp_pos _).le))
  obtain ⟨N₀, hN₀⟩ := exists_nat_bound x
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  obtain ⟨N, hN⟩ := uniform_g hL hγ x hc (le_max_right C 0) htail N₀ hN₀ (ε / 2) (by positivity)
  filter_upwards [eventually_ge_atTop (N + N₀)] with n hn t ht
  have hn' : n - N₀ + N₀ = n := Nat.sub_add_cancel (by omega)
  have h := hN (n - N₀) (by omega) t ht.1 ht.2
  rw [hn', abs_sub_comm] at h
  exact h.trans_lt (half_lt_self hε)

private theorem point_flux_eq {L : ℕ} (hL : 1 ≤ L) {b γ : ℝ≥0}
    (hbγ : b < γ) (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    gL L x b = (pointGain L b x).toReal := by
  have hb := (ENNReal.coe_lt_coe.2 hbγ).trans hγ
  have h₁ := twoPoint_derivative hL hb x
  have h₂ := hasDerivWithinAt_of_box_limit (fun n => fT L x n) (fun n => gT L x n)
    (fun t => (twoPoint L t.toNNReal x).toReal) (gL L x) b.coe_nonneg
    (show (b : ℝ) < γ from hbγ) (fun n t ht => russo_trunc L x n ht)
    (fun t _ ht => point_box_limit ((ENNReal.coe_le_coe.2
      (Real.toNNReal_le_iff_le_coe.2 ht)).trans_lt hγ) x) ?_
  · have hu := uniqueDiffOn_Ici (0 : ℝ) (b : ℝ) b.coe_nonneg
    exact (h₂.derivWithin hu).symm.trans (h₁.derivWithin hu)
  · intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 (point_flux_uniform hL hγ x) ε hε)
    exact ⟨N, fun n hn t h₀ ht => by
      simpa [Real.dist_eq, abs_sub_comm] using (hN n hn t ⟨h₀, ht⟩).le⟩

private noncomputable def weight (x : Site) : ℝ := ‖latticeEuclid x‖ ^ 2

private theorem finite_spatial_deriv (L n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => ∑' x, weight x * fT L x n r)
      (∑' x, weight x * gT L x n t) (Ici 0) t := by
  let V := Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) (fun _ => (n : ℤ))
  have hmem (x : Site) (hx : ∀ i, |x i| ≤ (n : ℤ)) : x ∈ V :=
    Finset.mem_Icc.2 ⟨fun i => (abs_le.1 (hx i)).1, fun i => (abs_le.1 (hx i)).2⟩
  have hcluster (ω : Config) : cluster (tr n ω) 0 ⊆ V := by
    intro x hx
    apply hmem
    induction hx with
    | refl => simp
    | @tail a b _ hab _ =>
      obtain ⟨hne, hopen⟩ := hab
      classical
      have hin : InBox n ⟨s(a, b), Sym2.mk_isDiag_iff.not.mpr hne⟩ := by
        by_contra h
        simp [tr, h] at hopen
      exact hin b (by simp)
  have hf (r : ℝ) (x : Site) (hx : x ∉ V) : fT L x n r = 0 := by
    have he : {ω | x ∈ cluster (tr n ω) 0} = ∅ :=
      eq_empty_iff_forall_notMem.2 fun _ h => hx (hcluster _ h)
    simp [fT, he]
  have hg (x : Site) (hx : x ∉ V) : gT L x n t = 0 := by
    have he (e : Bond) : Pn n x e = ∅ :=
      eq_empty_iff_forall_notMem.2 fun ω h => hx (hcluster (Function.update ω e true) h.1.1)
    simp [gT, he]
  have hsum (r : ℝ) : (∑' x, weight x * fT L x n r) =
      ∑ x ∈ V, weight x * fT L x n r :=
    tsum_eq_sum fun x hx => by rw [hf r x hx, mul_zero]
  simp_rw [hsum]
  rw [tsum_eq_sum (s := V) (fun x hx => by rw [hg x hx, mul_zero])]
  exact HasDerivWithinAt.fun_sum fun x _ => (russo_trunc L x n ht).const_mul _

private theorem spatial_value_limit {L : ℕ} {t : ℝ}
    (ht : (t.toNNReal : ℝ≥0∞) < criticalIntensity L) :
    Tendsto (fun n => ∑' x, weight x * fT L x n t) atTop
      (𝓝 ((spatialSecondMoment L t.toNNReal).toReal)) := by
  have hfin : (∑' x, sqDist x * twoPoint L t.toNNReal x) ≠ ⊤ := by
    unfold sqDist
    rw [← Auxiliary853.spatialSecondMoment_eq_tsum]
    exact (spatialSecondMoment_lt_top ht).ne
  rw [Auxiliary853.spatialSecondMoment_eq_tsum, ENNReal.tsum_toReal_eq
    (fun x => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (twoPoint_ne_top _ _ _))]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
  refine tendsto_tsum_of_dominated_convergence
    (bound := fun x => weight x * (twoPoint L t.toNNReal x).toReal)
    (ENNReal.summable_toReal hfin |>.congr ?_)
    (fun x => (point_box_limit ht x).const_mul _) (Eventually.of_forall fun n x => ?_)
  · intro x
    have hw : 0 ≤ weight x := sq_nonneg _
    rw [ENNReal.toReal_mul, show sqDist x = ENNReal.ofReal (weight x) from rfl,
      ENNReal.toReal_ofReal hw]
  · have hw : 0 ≤ weight x := sq_nonneg _
    have hf : 0 ≤ fT L x n t := ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg (mul_nonneg hw hf)]
    apply mul_le_mul_of_nonneg_left _ hw
    exact ENNReal.toReal_mono (twoPoint_ne_top _ _ _)
      (measure_mono (fun ω h => cluster_mono (tr_le n ω) 0 h))

private theorem spatial_flux_uniform {L : ℕ} (hL : 1 ≤ L) {γ : ℝ≥0}
    (hγ : (γ : ℝ≥0∞) < criticalIntensity L) :
    TendstoUniformlyOn (fun n t => ∑' x, weight x * gT L x n t)
      (fun t => ∑' x, weight x * gL L x t) atTop (Icc 0 (γ : ℝ)) := by
  let S := Icc (0 : ℝ) (γ : ℝ)
  let F : Filter (ℕ × ℝ) := atTop ×ˢ 𝓟 S
  let B (x : Site) := (derivativeBound L γ x + derivativeBound L γ x).toReal
  have hsum : Summable fun x => weight x * B x := by
    have h := weighted_bound_lt_top hγ
    have h' : (∑' x, sqDist x * (derivativeBound L γ x + derivativeBound L γ x)) < ⊤ := by
      simp only [mul_add, tsum_add]
      exact ENNReal.add_lt_top.2 ⟨h, h⟩
    refine (ENNReal.summable_toReal h'.ne).congr fun x => ?_
    rw [ENNReal.toReal_mul, sqDist, ENNReal.toReal_ofReal (sq_nonneg _)]
    rfl
  have hb (n : ℕ) (t : ℝ) (ht : t ∈ S) (x : Site) :
      (0 ≤ gT L x n t ∧ gT L x n t ≤ B x) ∧
      (0 ≤ gL L x t ∧ gL L x t ≤ B x) := by
    have h := Real.toNNReal_le_iff_le_coe.2 ht.2
    exact ⟨pivotal_series_le hL hγ h x (Pn n x) (fun a d had => pn_sub_D n x a d had),
      pivotal_series_le hL hγ h x (Pv x) (fun a d had => pv_sub_D x a d had)⟩
  have hdiff (x : Site) :
      Tendsto (fun p : ℕ × ℝ => weight x * (gT L x p.1 p.2 - gL L x p.2))
        F (𝓝 0) := by
    apply (tendsto_zero_iff_norm_tendsto_zero.mpr ?_)
    apply Metric.tendsto_nhds.2
    intro ε hε
    have hε' : 0 < ε / (weight x + 1) := div_pos hε (by unfold weight; positivity)
    apply eventually_prod_iff.2
    refine ⟨_, Metric.tendstoUniformlyOn_iff.1 (point_flux_uniform hL hγ x) _ hε',
      (· ∈ S), Filter.eventually_principal.2 (fun _ => id), ?_⟩
    intro n hn t ht
    have hh := hn t ht
    rw [Real.dist_eq, abs_sub_comm] at hh
    have hw : 0 ≤ weight x := sq_nonneg _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _), norm_mul,
      Real.norm_of_nonneg hw, Real.norm_eq_abs]
    apply lt_of_le_of_lt (mul_le_mul_of_nonneg_left hh.le hw)
    rw [mul_comm, div_mul_eq_mul_div, div_lt_iff₀ (by positivity : 0 < weight x + 1)]
    linarith
  have hlim := tendsto_tsum_of_dominated_convergence hsum hdiff
    (show ∀ᶠ p : ℕ × ℝ in F, ∀ x, ‖weight x * (gT L x p.1 p.2 - gL L x p.2)‖ ≤
      weight x * B x from eventually_prod_iff.2
        ⟨fun _ => True, Eventually.of_forall (fun _ => trivial), (· ∈ S),
          Filter.eventually_principal.2 (fun _ => id), fun {n} _ {t} ht x => by
            obtain ⟨⟨h₁, h₂⟩, h₃, h₄⟩ := hb n t ht x
            change ‖weight x * (gT L x n t - gL L x t)‖ ≤ _
            rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ weight x from sq_nonneg _),
              Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith, by linarith⟩) (sq_nonneg _)⟩)
  simp only [tsum_zero] at hlim
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  obtain ⟨p, hp, q, hq, h⟩ := eventually_prod_iff.1 (Metric.tendsto_nhds.1 hlim ε hε)
  filter_upwards [hp] with n hn t ht
  have hh := h hn (Filter.eventually_principal.1 hq t ht)
  have hst : Summable fun x => weight x * gT L x n t :=
    hsum.of_nonneg_of_le (fun x => mul_nonneg (sq_nonneg _) (hb n t ht x).1.1)
      (fun x => mul_le_mul_of_nonneg_left (hb n t ht x).1.2 (sq_nonneg _))
  have hsl : Summable fun x => weight x * gL L x t :=
    hsum.of_nonneg_of_le (fun x => mul_nonneg (sq_nonneg _) (hb n t ht x).2.1)
      (fun x => mul_le_mul_of_nonneg_left (hb n t ht x).2.2 (sq_nonneg _))
  simpa only [Real.dist_eq, sub_zero, mul_sub, hst.tsum_sub hsl, abs_sub_comm] using hh

/-- Box-to-lattice transfer for the unnormalized spatial second moment, including the right
derivative at intensity zero. -/
theorem spatial_box_to_lattice {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    let G := ∑' z, sqDist z * pointGain L b z
    G < ⊤ ∧
      HasDerivWithinAt (fun t : ℝ => (spatialSecondMoment L t.toNNReal).toReal)
        G.toReal (Ici 0) b := by
  obtain ⟨γ, hbγ, hγ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hb
  have hbγ' := ENNReal.coe_lt_coe.1 hbγ
  have hfinite := weighted_bound_lt_top hb
  have hG : (∑' z, sqDist z * pointGain L b z) < ⊤ :=
    (tsum_le_tsum fun z => mul_le_mul_right (joining_upper hb z) _).trans_lt hfinite
  refine ⟨hG, ?_⟩
  have hd := hasDerivWithinAt_of_box_limit (fun n t => ∑' x, weight x * fT L x n t)
    (fun n t => ∑' x, weight x * gT L x n t)
    (fun t : ℝ => (spatialSecondMoment L t.toNNReal).toReal)
    (fun t => ∑' x, weight x * gL L x t) b.coe_nonneg
    (show (b : ℝ) < γ from hbγ') (fun n t ht => finite_spatial_deriv L n ht)
    (fun t _ ht => spatial_value_limit ((ENNReal.coe_le_coe.2
      (Real.toNNReal_le_iff_le_coe.2 ht)).trans_lt hγ)) ?_
  · apply hd.congr_deriv
    rw [ENNReal.tsum_toReal_eq fun x => ne_top_of_le_ne_top hG.ne (le_tsum _ x)]
    refine tsum_congr fun x => ?_
    rw [ENNReal.toReal_mul, sqDist, ENNReal.toReal_ofReal (sq_nonneg _),
      point_flux_eq hL hbγ' hγ]
    rfl
  · intro ε hε
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (Metric.tendstoUniformlyOn_iff.1 (spatial_flux_uniform hL hγ) ε hε)
    exact ⟨N, fun n hn t h₀ ht => by
      simpa [Real.dist_eq, abs_sub_comm] using (hN n hn t ⟨h₀, ht⟩).le⟩

end Z6.Auxiliary821
