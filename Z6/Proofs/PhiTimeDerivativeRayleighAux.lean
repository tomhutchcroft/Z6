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
import Z6.Bridge.Critical
import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Evolution.FourierAttachmentFixedSetDerivativeAux
import Z6.Evolution.PhiBounds
import Z6.Foundations.FourierMarkNorm
import Z6.Model.Monotonicity
import Z6.Proofs.EarlierClusterAttachmentException
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Spatial.AttachmentSquareCurvatureAux

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary825

abbrev Site := Fin 6 → ℤ

theorem domainMean_single {L : ℕ} {b : ℝ≥0}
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

theorem flux_single {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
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

noncomputable def rootProb (L : ℕ) (b : ℝ≥0) (A : Finset Site) : ℝ≥0∞ :=
  percolationMeasure L b {ω | cluster ω 0 = (A : Set Site)}

theorem twoPoint_derivative {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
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

theorem attachMeasure_le {L : ℕ} {b : ℝ≥0} (A : Finset Site) (z : Site) :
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

theorem rootProb_mem_sum {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (a : Site) :
    open Classical in
    (∑' A : Finset Site, if a ∈ A then rootProb L b A else 0) = twoPoint L b a := by
  classical
  rw [twoPoint_eq_lintegral, lintegral_comp_cluster_eq_tsum hb]
  exact tsum_congr fun A => by by_cases ha : a ∈ A <;> simp [rootProb, ha]

theorem joining_upper {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (z : Site) :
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

theorem twoPoint_mono_intensity (L : ℕ) {b c : ℝ≥0} (h : b ≤ c) (z : Site) :
    twoPoint L b z ≤ twoPoint L c z := by
  classical
  rw [twoPoint_eq_lintegral, twoPoint_eq_lintegral]
  refine lintegral_cluster_mono L h (measurable_one.indicator (measurableSet_mem z)) ?_
  intro A B hAB
  by_cases hz : z ∈ A
  · simp [hz, hAB hz]
  · simp [Set.indicator_apply, hz]

noncomputable def joinedBound (L : ℕ) (b : ℝ≥0) (z : Site) : ℝ≥0∞ :=
  ∑' a : Site, ∑' d : Site, twoPoint L b a * ENNReal.ofReal (interaction L d) *
    twoPoint L b (z-a-d)

theorem tsum_joinedBound_lt_top {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : (∑' z, joinedBound L b z) < ⊤ := by
  have hJ : (∑' d : Site, ENNReal.ofReal (interaction L d)) < ⊤ := by
    have hs : Summable (fun d : Site => interaction L (d - 0)) := Auxiliary214.summable_J L 0
    simp only [sub_zero] at hs
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun d => Bridge.interaction_nonneg L d) hs]
    exact ENNReal.ofReal_lt_top
  have hT := susceptibility_lt_top hb
  unfold joinedBound
  rw [tsum_comm]
  have h1 : ∀ a : Site, (∑' z : Site, ∑' d : Site, twoPoint L b a * ENNReal.ofReal (interaction L d) *
      twoPoint L b (z - a - d)) = ∑' d : Site, twoPoint L b a * ENNReal.ofReal (interaction L d) *
        susceptibility L b := by
    intro a
    rw [tsum_comm]
    refine tsum_congr fun d => ?_
    rw [ENNReal.tsum_mul_left, ← tsum_twoPoint]
    congr 1
    rw [← (Equiv.addRight (a + d)).tsum_eq (fun z => twoPoint L b (z - a - d))]
    refine tsum_congr fun z => ?_
    simp only [Equiv.coe_addRight]
    congr 1
    abel
  simp_rw [h1]
  have h2 : ∀ a : Site, (∑' d : Site, twoPoint L b a * ENNReal.ofReal (interaction L d) *
      susceptibility L b) = twoPoint L b a * (∑' d : Site, ENNReal.ofReal (interaction L d)) *
        susceptibility L b := by
    intro a
    rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
  simp_rw [h2]
  rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_right, tsum_twoPoint]
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top hT hJ) hT

@[expose] noncomputable def pointDeriv (L : ℕ) (b : ℝ) (z : Site) : ℝ :=
  derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b

theorem pointDeriv_eq (L : ℕ) (b : ℝ) (z : Site) :
    pointDeriv L b z =
      derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b := rfl

theorem pointDeriv_data {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0}
    (hb : b ≤ c) (hc : (c : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    HasDerivWithinAt (fun t : ℝ => (twoPoint L t.toNNReal z).toReal)
      (pointDeriv L b z) (Ici 0) b ∧
    0 ≤ pointDeriv L b z ∧ pointDeriv L b z ≤ (joinedBound L c z).toReal := by
  have h := twoPoint_derivative hL ((ENNReal.coe_le_coe.2 hb).trans_lt hc) z
  have hEq : pointDeriv L b z = (∑' A, rootProb L b A * attachMeasure L b A z).toReal :=
    h.derivWithin (uniqueDiffOn_Ici 0 _ b.coe_nonneg)
  rw [hEq]
  refine ⟨h, ENNReal.toReal_nonneg, ENNReal.toReal_mono ?_ ?_⟩
  · exact ((le_tsum (f := joinedBound L c) z).trans_lt (tsum_joinedBound_lt_top hc)).ne
  · refine (joining_upper ((ENNReal.coe_le_coe.2 hb).trans_lt hc) z).trans ?_
    refine tsum_le_tsum fun a => tsum_le_tsum fun d => ?_
    exact mul_le_mul' (mul_le_mul' (twoPoint_mono_intensity L hb a) le_rfl)
      (twoPoint_mono_intensity L hb (z-a-d))

/-- The one-sided derivative of a bounded marked two-point sum, termwise, also at `β = 0`. -/
theorem hasDerivWithinAt_marked {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {g : Site → ℝ} (hg : ∀ z, ‖g z‖ ≤ 1) :
    HasDerivWithinAt (fun t : ℝ => ∑' z, (twoPoint L t.toNNReal z).toReal * g z)
      (∑' z, pointDeriv L β z * g z) (Ici 0) (β : ℝ) := by
  obtain ⟨c, hbc, hc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  have hbc' : (β : ℝ) < c := NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hbc)
  let u (z : Site) := (joinedBound L c z).toReal
  have hu : Summable u := ENNReal.summable_toReal (tsum_joinedBound_lt_top hc).ne
  let f (z : Site) (t : ℝ) : ℝ := (twoPoint L t.toNNReal z).toReal
  let ft (z : Site) (t : ℝ) : ℝ := f z t + min t 0 * pointDeriv L 0 z
  let d (z : Site) (t : ℝ) : ℝ := pointDeriv L (t.toNNReal : ℝ) z
  have hI : (β : ℝ) ∈ Ioo (-1 : ℝ) c := ⟨by linarith [β.coe_nonneg], hbc'⟩
  have hdata (z : Site) (b : ℝ≥0) (hb : b ≤ c) := pointDeriv_data hL hb hc z
  have hderiv (z : Site) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) c) : HasDerivAt (ft z) (d z t) t := by
    rcases lt_trichotomy t 0 with h | h | h
    · have h0 : HasDerivAt (fun s : ℝ => (twoPoint L 0 z).toReal + s * pointDeriv L 0 z)
          (pointDeriv L 0 z) t := by
        simpa using ((hasDerivAt_id t).mul_const (pointDeriv L 0 z)).const_add ((twoPoint L 0 z).toReal)
      refine (h0.congr_deriv ?_).congr_of_eventuallyEq ?_
      · simp only [d, Real.toNNReal_of_nonpos h.le, NNReal.coe_zero]
      · filter_upwards [Iio_mem_nhds h] with s hs
        simp [ft, f, Real.toNNReal_of_nonpos (le_of_lt hs), min_eq_left (le_of_lt hs)]
    · subst h
      have hr : HasDerivWithinAt (ft z) (d z 0) (Ici 0) 0 := by
        have := (hdata z 0 (by simp)).1
        simp only [NNReal.coe_zero] at this
        refine (this.congr_deriv (by simp [d])).congr (fun s hs => ?_) (by simp [ft, f])
        simp [ft, f, min_eq_right (show (0:ℝ) ≤ s from hs)]
      have hl : HasDerivWithinAt (ft z) (d z 0) (Iic 0) 0 := by
        have h0 : HasDerivWithinAt (fun s : ℝ => (twoPoint L 0 z).toReal + s * pointDeriv L 0 z)
            (pointDeriv L 0 z) (Iic 0) 0 := by
          simpa using (((hasDerivWithinAt_id (0:ℝ) (Iic 0)).mul_const (pointDeriv L 0 z)).const_add
            ((twoPoint L 0 z).toReal))
        refine (h0.congr_deriv (by simp [d])).congr (fun s hs => ?_) (by simp [ft, f])
        simp [ft, f, Real.toNNReal_of_nonpos (show s ≤ 0 from hs), min_eq_left (show s ≤ 0 from hs)]
      have := hl.union hr
      rw [Iic_union_Ici] at this
      exact hasDerivWithinAt_univ.mp this
    · have hb := (hdata z t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2.le)).1
      rw [Real.coe_toNNReal _ h.le] at hb
      have hb' := hb.hasDerivAt (Ici_mem_nhds h)
      refine hb'.congr_of_eventuallyEq ?_ |>.congr_deriv (by simp only [d]; rw [Real.coe_toNNReal _ h.le])
      filter_upwards [Ioi_mem_nhds h] with s hs
      simp [ft, f, min_eq_right (le_of_lt (show (0:ℝ) < s from hs))]
  have hbound (z : Site) (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) c) : ‖d z t * g z‖ ≤ u z := by
    obtain ⟨_, h₀, h₁⟩ := hdata z t.toNNReal (Real.toNNReal_le_iff_le_coe.mpr ht.2.le)
    rw [norm_mul, Real.norm_of_nonneg h₀]
    exact (mul_le_of_le_one_right h₀ (hg z)).trans h₁
  have hs0 : Summable (fun z => ft z β * g z) := by
    refine (summable_twoPoint_toReal hβ).of_norm_bounded fun z => ?_
    have : ft z β = (twoPoint L β z).toReal := by simp [ft, f]
    rw [this, norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (hg z)
  have hsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo (convex_Ioo (-1 : ℝ) c).isPreconnected
    (g := fun z t => ft z t * g z) (g' := fun z t => d z t * g z)
    (fun z t ht => (hderiv z t ht).mul_const _) hbound hI hs0 hI
  refine (hsum.hasDerivWithinAt (s := Ici 0)).congr_deriv (by simp [d]) |>.congr (fun t ht => ?_) ?_
  · refine tsum_congr fun z => ?_
    simp [ft, f, min_eq_right (show (0:ℝ) ≤ t from ht)]
  · refine tsum_congr fun z => ?_
    simp [ft, f]

end Auxiliary825

end Z6
