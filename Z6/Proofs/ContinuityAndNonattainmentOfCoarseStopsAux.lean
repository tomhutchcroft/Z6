/-
Parts of this file are adapted, with changes, from:
* lean/Z6/Bootstrap/SquareContinuityExterior.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/Bootstrap/SquareContinuityHilbert.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/Bootstrap/SquareContinuityMaximum.lean (perclib_research)
  Author: Tom Hutchcroft.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.PhiBounds
import Z6.Bridge.Law
import Z6.Combinatorics.TreeWitnesses
import Z6.Foundations.TreeGraphBounds
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Evolution.FiniteVolumeTreeBound
import all Z6.Proofs.ClusterShapeScoreDifference
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.EarlierClusterAttachmentException
import Z6.Proofs.FourierVarianceThresholds
import all Z6.Proofs.MarkedRowCrudeSquareBound
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Continuity and entry bounds for the coarse stopping quantities -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem coarseStopsEntryTime {L : ℕ} (hL : 1 ≤ L) :
    0 < entryS0 L := by
  rw [entryS0]
  have h := one_le_entryR hL
  positivity

namespace Auxiliary386

noncomputable section

open Auxiliary77 (Site Shape)
open scoped Pointwise

def PosSub (L : ℕ) : Set ℝ≥0 := {b | 0 < b ∧ (b : ℝ≥0∞) < criticalIntensity L}

theorem isOpen_posSub (L : ℕ) : IsOpen (PosSub L) :=
  isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_coe continuous_const)

theorem exists_upper {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∃ B : ℝ≥0, b < B ∧ (B : ℝ≥0∞) < criticalIntensity L := by
  obtain ⟨B, hB, hBc⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  exact ⟨B, ENNReal.coe_lt_coe.mp hB, hBc⟩

theorem chi_at {L : ℕ} {b : ℝ≥0} (hb : b ∈ PosSub L) :
    ContinuousAt (fun x : ℝ≥0 => chiReal L x) b :=
  ((Auxiliary269.analyticOnNhd_chiReal L (b : ℝ) ⟨hb.1, by simpa using hb.2⟩).continuousAt).comp
    NNReal.continuous_coe.continuousAt

theorem G_at {L : ℕ} {b : ℝ≥0} (hb : b ∈ PosSub L) :
    ContinuousAt (fun x : ℝ≥0 => flowG L x) b := by
  have h := Auxiliary269.analyticOnNhd_chiReal L (b : ℝ) ⟨hb.1, by simpa using hb.2⟩
  have hd : ContinuousAt (fun x : ℝ≥0 => deriv (chiReal L) x) b :=
    h.deriv.continuousAt.comp NNReal.continuous_coe.continuousAt
  refine (hd.div ((chi_at hb).pow 2) (pow_ne_zero _ (chiReal_pos (by simpa using hb.2)).ne')).congr_of_eventuallyEq ?_
  filter_upwards [lt_mem_nhds hb.1] with x hx
  exact flowG_eq_deriv L hx

section Connections

open PercLib.Percolation.Bond

private noncomputable abbrev lawAt (L : ℕ) (b : ℝ≥0) :=
  law (intensityProfile (Bridge.boxKernel L) b)

private theorem tau_formula (L : ℕ) (b : ℝ≥0) (u v : Site) :
    tau (intensityProfile (Bridge.boxKernel L) b) u v = twoPoint L b (v - u) := by
  have hm : MeasurableSet {η : Bond → Bool | v ∈ Z6.cluster η u} :=
    Bridge.measurable_cluster u (measurableSet_mem v)
  rw [← Auxiliary13.percolationMeasure_mem_cluster L b u v, tau, Bridge.percolationMeasure_eq_map,
    Measure.map_apply Bridge.measurable_toBondConfig hm]
  congr 1
  ext ω
  simp [conn, Bridge.cluster_toBondConfig, PercLib.Percolation.Bond.cluster]

private theorem tau_mono' (L : ℕ) {b B : ℝ≥0} (h : b ≤ B) (x : Site) :
    twoPoint L b x ≤ twoPoint L B x := by
  simpa only [tau_formula, sub_zero] using
    (tau_mono (fun e => intensityProfile_mono (Bridge.boxKernel L) h e) (0 : Site) x)

private theorem restrict_connection (S F : Set Site)
    {u v : Site} {ω : PercLib.Percolation.Bond.Config Site} (hc : PercLib.Percolation.Bond.cluster ω u ⊆ F)
    (h : ω ∈ localConn S u v) : ω ∈ localConn (S ∩ F) u v := by
  classical
  obtain ⟨hu, hv, ⟨p⟩⟩ := h
  let w := p.map (SimpleGraph.Embedding.induce S).toHom
  have hw : ∀ y ∈ w.support, y ∈ S ∩ F := by
    intro y hy
    have hyS : y ∈ S := by
      change y ∈ (p.map (SimpleGraph.Embedding.induce S).toHom).support at hy
      rw [SimpleGraph.Walk.support_map] at hy
      obtain ⟨z, _, rfl⟩ := List.mem_map.mp hy
      exact z.property
    exact ⟨hyS, hc (show (PercLib.Percolation.Bond.openGraph ω).Reachable u y from ⟨w.takeUntil y hy⟩)⟩
  exact ⟨hw u w.start_mem_support, hw v w.end_mem_support, ⟨w.induce _ hw⟩⟩

private theorem outer_connection_continuous (L : ℕ) {B : ℝ≥0}
    (hB : susceptibility L B ≠ ⊤) (S : Set Site) (u v : Site) :
    ContinuousOn (fun b : ℝ≥0 => (lawAt L b).real (localConn S u v)) (Iic B) := by
  classical
  let trunc (F : Finset Site) := F.filter (· ∈ S)
  let f (F : Finset Site) (b : ℝ≥0) := (lawAt L b).real (localConn (trunc F) u v)
  let g (b : ℝ≥0) := (lawAt L b).real (localConn S u v)
  let τ := tau (intensityProfile (Bridge.boxKernel L) B) u
  have hfτ : ∑' y, τ y ≠ ⊤ := by
    change (∑' y, tau _ u y) ≠ ⊤
    simp_rw [tau_formula]
    rw [show (∑' y, twoPoint L B (y - u)) = ∑' y, twoPoint L B y from
      (Equiv.subRight u).tsum_eq (twoPoint L B), tsum_twoPoint]
    exact hB
  let T (F : Finset Site) := ∑' y : {z // z ∉ F}, τ y.val
  have hT (F : Finset Site) : T F ≠ ⊤ :=
    ne_top_of_le_ne_top hfτ (tsum_comp_le_tsum_of_injective Subtype.val_injective τ)
  have hlim : Tendsto (fun F => (T F).toReal) atTop (𝓝 0) := by
    simpa only [ENNReal.toReal_zero, Function.comp_def] using
      (ENNReal.continuousAt_toReal (x := 0) ENNReal.zero_ne_top).tendsto.comp
        (ENNReal.tendsto_tsum_compl_atTop_zero hfτ)
  have htr (F : Finset Site) : (trunc F : Set Site) = S ∩ (F : Set Site) := by
    ext z
    simp [trunc, and_comm]
  have hu : TendstoUniformlyOn f g atTop (Iic B) := by
    apply Metric.tendstoUniformlyOn_iff.mpr
    intro ε hε
    filter_upwards [hlim.eventually (gt_mem_nhds hε)] with F hF
    intro b hb
    let U := localConn (trunc F) u v
    let V := localConn S u v
    let E := ⋃ z : {z // z ∉ F}, conn u z.val
    let μ := lawAt L b
    have hUV : U ⊆ V := by
      apply localConn_mono_set
      rw [htr]
      exact inter_subset_left
    have hVE : V ⊆ U ∪ E := by
      intro ω h
      by_cases hc : PercLib.Percolation.Bond.cluster ω u ⊆ (F : Set Site)
      · left
        change ω ∈ localConn (trunc F) u v
        rw [htr]
        exact restrict_connection S F hc h
      · obtain ⟨y, hy, hyF⟩ := Set.not_subset.mp hc
        exact Or.inr (mem_iUnion.mpr ⟨⟨y, hyF⟩, hy⟩)
    have hE : μ E ≤ T F := (measure_iUnion_le _).trans (tsum_le_tsum fun y =>
      law_intensityProfile_mono (isUpperSet_conn u y.val) (measurableSet_conn u y.val)
        (Bridge.boxKernel L) hb)
    have hm : μ.real U ≤ μ.real V := measureReal_mono hUV
    have hle := (measureReal_mono (μ := μ) hVE).trans (measureReal_union_le _ _)
    have hEr := ENNReal.toReal_mono (hT F) hE
    change μ.real E ≤ (T F).toReal at hEr
    rw [Real.dist_eq]
    change |μ.real V - μ.real U| < ε
    rw [abs_of_nonneg (sub_nonneg.mpr hm)]
    linarith
  apply hu.continuousOn
  apply Filter.Eventually.frequently
  apply Eventually.of_forall
  intro F b _
  let E := localConn (trunc F) u v
  have hh : ContinuousWithinAt (fun y : ℝ≥0 => lawAt L y E) (Iic B) b :=
    (continuous_law_localConn_intensity (Bridge.boxKernel L) (trunc F) u v).continuousWithinAt
  exact (ENNReal.continuousAt_toReal (measure_ne_top (lawAt L b) E)).tendsto.comp hh

private theorem twoPoint_at {L : ℕ}
    (hχ : ∀ B : ℝ≥0, (B : ℝ≥0∞) < criticalIntensity L → susceptibility L B ≠ ⊤)
    {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    ContinuousAt (fun z => (twoPoint L z x).toReal) b := by
  obtain ⟨B, hbB, hB⟩ := exists_upper hb
  have h := (outer_connection_continuous L (hχ B hB) univ 0 x).continuousAt (Iic_mem_nhds hbB)
  simp only [localConn_univ, measureReal_def] at h
  change ContinuousAt (fun b => (tau (intensityProfile (Bridge.boxKernel L) b) 0 x).toReal) b at h
  simpa only [tau_formula, sub_zero] using h

private theorem closeAt_localConn (U : Finset Site) (ω : PercLib.Percolation.Bond.Config Site) (u v : Site) :
    v ∈ clusterOff U (Bridge.toBondConfig ω) u ↔ ω ∈ localConn (↑U : Set Site)ᶜ u v := by
  classical
  let R := (↑U : Set Site)ᶜ
  have hadj (a b : Site) :
      TreeWitnesses.adj (closeAt U (Bridge.toBondConfig ω)) a b ↔
        a ∈ R ∧ b ∈ R ∧ (PercLib.Percolation.Bond.openGraph ω).Adj a b := by
    simp only [TreeWitnesses.adj, closeAt, openGraph_adj_iff, Set.mem_compl_iff, Finset.mem_coe, R]
    constructor
    · rintro ⟨hne, he⟩
      split at he
      · contradiction
      · rename_i h
        exact ⟨fun ha => h ⟨a, ha, Sym2.mem_mk_left _ _⟩,
          fun hb => h ⟨b, hb, Sym2.mem_mk_right _ _⟩,
          (Bridge.toBondConfig_apply _ _).1 he, hne⟩
    · rintro ⟨ha, hb, he, hne⟩
      refine ⟨hne, ?_⟩
      have hm : ¬ ∃ c ∈ U, c ∈ s(a, b) := by
        rintro ⟨c, hc, hca⟩
        rcases Sym2.mem_iff.mp hca with rfl | rfl
        · exact ha hc
        · exact hb hc
      simp only [hm, ite_false]
      exact (Bridge.toBondConfig_apply _ _).2 he
  by_cases hu : u ∈ U
  · rw [Auxiliary257.clusterOff_eq_empty_of_mem hu, localConn_of_notMem (show u ∉ R from fun h => h hu)]
    simp
  rw [Auxiliary257.clusterOff_of_notMem hu, TreeWitnesses.mem_cluster_iff]
  constructor
  · intro h
    have H : ∃ hv : v ∈ R,
        ((PercLib.Percolation.Bond.openGraph ω).induce R).Reachable ⟨u, hu⟩ ⟨v, hv⟩ := by
      induction h with
      | refl => exact ⟨hu, SimpleGraph.Reachable.rfl⟩
      | tail _ he ih =>
        obtain ⟨hb, hh⟩ := ih
        obtain ⟨_, hc, hbc⟩ := (hadj _ _).1 he
        exact ⟨hc, hh.trans (SimpleGraph.Adj.reachable hbc)⟩
    obtain ⟨hv, h⟩ := H
    exact ⟨hu, hv, h⟩
  · rintro ⟨hu', hv, h⟩
    rw [SimpleGraph.reachable_iff_reflTransGen] at h
    have lift (a c : R) (hh : Relation.ReflTransGen
        ((PercLib.Percolation.Bond.openGraph ω).induce R).Adj a c) :
        Relation.ReflTransGen (TreeWitnesses.adj (closeAt U (Bridge.toBondConfig ω))) a.1 c.1 := by
      induction hh with
      | refl => exact Relation.ReflTransGen.refl
      | @tail v w _ he ih =>
        exact ih.tail ((hadj _ _).2 ⟨v.property, w.property, he⟩)
    exact lift _ _ h

private theorem off_at {L : ℕ}
    (hχ : ∀ B : ℝ≥0, (B : ℝ≥0∞) < criticalIntensity L → susceptibility L B ≠ ⊤)
    {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) (u v : Site) : ContinuousAt (fun z => (twoPointOff L z U u v).toReal) b := by
  obtain ⟨B, hbB, hB⟩ := exists_upper hb
  have he (x : ℝ≥0) : twoPointOff L x U u v = lawAt L x (localConn (↑U : Set Site)ᶜ u v) := by
    rw [twoPointOff, Bridge.percolationMeasure_eq_map, Measure.map_apply
      Bridge.measurable_toBondConfig (Auxiliary257.measurableSet_mem_clusterOff U u v)]
    congr 1
    ext ω
    exact closeAt_localConn U ω u v
  simpa only [he, measureReal_def] using
    (outer_connection_continuous L (hχ B hB) (↑U : Set Site)ᶜ u v).continuousAt (Iic_mem_nhds hbB)

private theorem atom_at (L : ℕ) (A : Finset Site) {b : ℝ≥0} (hb : 0 < b) :
    ContinuousAt (fun x => (percolationMeasure L x {ω | Z6.cluster ω 0 = (A : Set Site)}).toReal) b := by
  have hd := (differentiable_cluster_shape_probability L (β := (b : ℝ)) hb ∅ A 0
    (Finset.notMem_empty _)).continuousAt.comp (NNReal.continuous_coe.continuousAt (x := b))
  have he (ω : Bond → Bool) : clusterOff ∅ ω 0 = Z6.cluster ω 0 := by
    rw [Auxiliary257.clusterOff_of_notMem (Finset.notMem_empty _)]
    rfl
  change ContinuousAt (fun x : ℝ≥0 =>
    (percolationMeasure L (x : ℝ).toNNReal {ω | clusterOff ∅ ω 0 = (A : Set Site)}).toReal) b at hd
  simpa only [Real.toNNReal_coe, he] using hd

end Connections

private theorem continuousAt_sum {X ι E : Type*} [TopologicalSpace X]
    [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E] {f : ι → X → E} {x : X}
    (F : Finset ι) (hf : ∀ i ∈ F, ContinuousAt (f i) x) :
    ContinuousAt (fun y => ∑ i ∈ F, f i y) x :=
  tendsto_finsetSum F fun i hi => hf i hi

private theorem spatial_series (L : ℕ) (b : ℝ≥0) :
    spatialSecondMoment L b =
      ∑' x : Site, ENNReal.ofReal (∑ i, (x i : ℝ) ^ 2) * twoPoint L b x := by
  change (∫⁻ ω, ∑' x : cluster ω 0, ENNReal.ofReal (∑ i, ((x : Site) i : ℝ) ^ 2)
      ∂percolationMeasure L b) = _
  simp_rw [show ∀ ω : Bond → Bool,
      (∑' x : cluster ω 0, ENNReal.ofReal (∑ i, ((x : Site) i : ℝ) ^ 2)) =
        ∑' x : Site, {η : Bond → Bool | x ∈ cluster η 0}.indicator
          (fun _ => ENNReal.ofReal (∑ i, (x i : ℝ) ^ 2)) ω by
    intro ω
    rw [tsum_subtype (cluster ω 0) (fun x => ENNReal.ofReal (∑ i, (x i : ℝ) ^ 2))]
    exact tsum_congr fun x => rfl]
  rw [lintegral_tsum fun x =>
    (measurable_const.indicator (measurableSet_mem_cluster x)).aemeasurable]
  exact tsum_congr fun x => lintegral_indicator_const (measurableSet_mem_cluster x) _

private theorem spatial_sum_real {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    HasSum (fun x : Site => (∑ i, (x i : ℝ) ^ 2) * (twoPoint L b x).toReal)
      (spatialSecondMoment L b).toReal := by
  have hf : (∑' x : Site, ENNReal.ofReal (∑ i, (x i : ℝ) ^ 2) * twoPoint L b x) ≠ ⊤ := by
    rw [← spatial_series]
    exact (spatialSecondMoment_lt_top hb).ne
  rw [spatial_series, ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top
    ENNReal.ofReal_ne_top (twoPoint_ne_top L b x))]
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    using (ENNReal.summable_toReal hf).hasSum

private theorem corr_at {L : ℕ}
    (hχ : ∀ B : ℝ≥0, (B : ℝ≥0∞) < criticalIntensity L → susceptibility L B ≠ ⊤)
    {b : ℝ≥0} (hb : b ∈ PosSub L) : ContinuousAt (corrLength L) b := by
  obtain ⟨B, hbB, hB⟩ := exists_upper hb.2
  have hin : ContinuousAt (fun x => ∑' z : Site, (∑ i, (z i : ℝ) ^ 2) *
      (twoPoint L x z).toReal) b := by
    apply (continuousOn_tsum (s := Iic B)
      (fun z x hx => ((twoPoint_at hχ (by exact lt_of_le_of_lt (ENNReal.coe_le_coe.mpr hx) hB) z).const_mul
        (∑ i, (z i : ℝ) ^ 2)).continuousWithinAt) (spatial_sum_real hB).summable ?_).continuousAt
      (Iic_mem_nhds hbB)
    intro z x hx
    rw [Real.norm_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (twoPoint_ne_top L B z) (tau_mono' L hx z))
      (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  have hm : ContinuousAt (fun x => (spatialSecondMoment L x).toReal) b := by
    refine hin.congr_of_eventuallyEq ?_
    filter_upwards [Iic_mem_nhds hbB] with x hx
    exact (spatial_sum_real ((ENNReal.coe_le_coe.mpr hx).trans_lt hB)).tsum_eq.symm
  have hd := hm.div (chi_at hb) (chiReal_pos (by simpa using hb.2)).ne'
  unfold corrLength xiSqReal
  simp only [Real.toNNReal_coe]
  exact Real.continuous_sqrt.continuousAt.comp hd

private theorem phi_at {L : ℕ}
    (hχ : ∀ B : ℝ≥0, (B : ℝ≥0∞) < criticalIntensity L → susceptibility L B ≠ ⊤)
    {b : ℝ≥0} (hb : b ∈ PosSub L) (k : UnitAddTorus (Fin 6)) :
    ContinuousAt (fun p : ℝ≥0 × UnitAddTorus (Fin 6) => phi L p.1 p.2) (b,k) := by
  obtain ⟨B, hbB, hB⟩ := exists_upper hb.2
  have hs : ContinuousAt (fun p : ℝ≥0 × UnitAddTorus (Fin 6) =>
      ∑' z : Site, ((twoPoint L p.1 z).toReal : ℂ) * mFourier z p.2) (b,k) := by
    apply (continuousOn_tsum (s := Iic B ×ˢ univ) ?_ (summable_twoPoint_toReal hB) ?_).continuousAt
      (prod_mem_nhds (Iic_mem_nhds hbB) univ_mem)
    · intro z p hp
      exact ((Complex.continuous_ofReal.continuousAt.comp
        ((twoPoint_at hχ ((ENNReal.coe_le_coe.mpr hp.1).trans_lt hB) z).comp
          continuous_fst.continuousAt)).mul
        ((mFourier z).continuous.continuousAt.comp continuous_snd.continuousAt)).continuousWithinAt
    · intro z p hp
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
        Auxiliary257.norm_mFourier_eq_one, mul_one]
      exact ENNReal.toReal_mono (twoPoint_ne_top L B z) (tau_mono' L hp.1 z)
  have hc := Complex.continuous_ofReal.continuousAt.comp ((chi_at hb).comp (continuous_fst.continuousAt (x := (b,k))))
  have hd : ((chiReal L b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (chiReal_pos (by simpa using hb.2)).ne'
  apply Complex.continuous_re.continuousAt.comp
  convert hs.div hc hd using 1
  ext p
  simp only [phiHat, normalizedTwoPoint, Complex.ofReal_div, smul_eq_mul, div_mul_eq_mul_div,
    Pi.div_apply, Function.comp_apply, tsum_div_const]

private theorem contact_at {L : ℕ}
    (hχ : ∀ B : ℝ≥0, (B : ℝ≥0∞) < criticalIntensity L → susceptibility L B ≠ ⊤)
    {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) (A C : Shape) :
    ContinuousAt (fun x => Auxiliary77.contact L x A C) b := by
  have he (x : ℝ≥0) (u : Site) :
      (∑' v, attachWeight L A.1 u * (twoPointOff L x (A.1 ∪ C.1) u v).toReal * attachWeight L C.1 v) =
        ∑ v ∈ Auxiliary77.attachCandidates L C.1, attachWeight L A.1 u *
          (twoPointOff L x (A.1 ∪ C.1) u v).toReal * attachWeight L C.1 v :=
    tsum_eq_sum (fun v hv => by rw [Auxiliary77.attachWeight_zero_of_notMem L C.1 v hv, mul_zero])
  simp only [Auxiliary77.contact, he]
  simp_rw [show ∀ x : ℝ≥0, (∑' u, ∑ v ∈ Auxiliary77.attachCandidates L C.1,
      attachWeight L A.1 u * (twoPointOff L x (A.1 ∪ C.1) u v).toReal * attachWeight L C.1 v) =
      ∑ u ∈ Auxiliary77.attachCandidates L A.1, ∑ v ∈ Auxiliary77.attachCandidates L C.1,
        attachWeight L A.1 u * (twoPointOff L x (A.1 ∪ C.1) u v).toReal * attachWeight L C.1 v by
    intro x
    apply tsum_eq_sum
    intro u hu
    simp [Auxiliary77.attachWeight_zero_of_notMem L A.1 u hu]]
  exact continuousAt_sum _ fun x _ => continuousAt_sum _ fun y _ =>
    ((off_at hχ hb (A.1 ∪ C.1) x y).const_mul _).mul_const _

private theorem kernel_at {L : ℕ} (hL : 1 ≤ L)
    (hχ : ∀ B : ℝ≥0, (B : ℝ≥0∞) < criticalIntensity L → susceptibility L B ≠ ⊤)
    {b : ℝ≥0} (hb : b ∈ PosSub L) (k : UnitAddTorus (Fin 6)) (A C : Shape) :
    ContinuousAt (fun p : ℝ≥0 × UnitAddTorus (Fin 6) => Auxiliary77.kernel L p.1 p.2 A C) (b,k) := by
  obtain ⟨B, hbB, hB⟩ := exists_upper hb.2
  have hs : ContinuousAt (fun p : ℝ≥0 × UnitAddTorus (Fin 6) =>
      ∑' z : Site, mFourier z p.2 * (Auxiliary77.contact L p.1 A (Auxiliary77.shift C z) : ℂ)) (b,k) := by
    apply (continuousOn_tsum (s := Iic B ×ˢ univ) ?_ (Auxiliary77.majorant_summable hB A C) ?_).continuousAt
      (prod_mem_nhds (Iic_mem_nhds hbB) univ_mem)
    · intro z p hp
      exact (((mFourier z).continuous.continuousAt.comp continuous_snd.continuousAt).mul
        (Complex.continuous_ofReal.continuousAt.comp
          ((contact_at hχ ((ENNReal.coe_le_coe.mpr hp.1).trans_lt hB) A (Auxiliary77.shift C z)).comp
            continuous_fst.continuousAt))).continuousWithinAt
    · intro z p hp
      rw [norm_mul, Auxiliary257.norm_mFourier_eq_one, one_mul, Complex.norm_real,
        Real.norm_of_nonneg (Auxiliary77.contact_nonneg ..)]
      refine (Auxiliary77.contact_shift_le ..).trans ?_
      unfold Auxiliary77.majorant
      exact Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ =>
        mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left (ENNReal.toReal_mono (twoPoint_ne_top L B _) (tau_mono' L hp.1 _))
            (Auxiliary257.attachWeight_nonneg ..)) (Auxiliary257.attachWeight_nonneg ..)
  have hd := Complex.continuous_ofReal.continuousAt.comp
    (((((G_at hb).pow 2).mul (chi_at hb)).mul_const (A.1.card : ℝ)).mul_const (C.1.card : ℝ)
      |>.comp (continuous_fst.continuousAt (x := (b,k))))
  exact (hd.inv₀ (Complex.ofReal_ne_zero.mpr (by
    exact (mul_pos (mul_pos (mul_pos (sq_pos_of_pos (Auxiliary243.flowG_pos hL hb.2))
      (chiReal_pos (by simpa using hb.2))) (Nat.cast_pos.mpr A.2.card_pos))
      (Nat.cast_pos.mpr C.2.card_pos)).ne' ))).mul hs

private noncomputable abbrev w (L : ℕ) (b : ℝ≥0) := Auxiliary77.weight L b Auxiliary120.anchor

private theorem w_nonneg (L : ℕ) (b : ℝ≥0) (A : Shape) : 0 ≤ w L b A :=
  ENNReal.toReal_nonneg

private theorem wt_finite (L : ℕ) (b : ℝ≥0) (C : Finset Site) : Auxiliary214.wt L b C ≠ ⊤ := by
  unfold Auxiliary214.wt
  exact ENNReal.div_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (by simp))
    (ne_of_gt (zero_lt_one.trans_le (one_le_susceptibility L b)))

private theorem wt_at {L : ℕ} {b : ℝ≥0} (hb : b ∈ PosSub L) (C : Finset Site) :
    ContinuousAt (fun x => (Auxiliary214.wt L x C).toReal) b := by
  have hχ : chiReal L b ≠ 0 := (chiReal_pos (by simpa using hb.2)).ne'
  simp only [Auxiliary214.wt, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, ← chiReal_coe]
  exact ((atom_at L C hb.1).mul_const (C.card : ℝ)).div (chi_at hb) hχ

private theorem w_at {L : ℕ} {b : ℝ≥0} (hb : b ∈ PosSub L) (A : Shape) :
    ContinuousAt (fun x => w L x A) b := by
  classical
  let F : Finset (Finset Site) := A.1.image fun u => (Auxiliary77.shift A (-u)).1
  let keep (C : Finset Site) : Prop := ∃ h : C.Nonempty, Auxiliary77.rep Auxiliary120.anchor ⟨C, h⟩ = A
  have hrepr (x : ℝ≥0) (hx : x ∈ PosSub L) :
      w L x A = ∑ C ∈ F, if keep C then (Auxiliary214.wt L x C).toReal else 0 := by
    simp only [w, Auxiliary77.weight, Auxiliary77.rawWeight, Auxiliary214.volumeBiased_eq_tsum hx.2, finLift_coe]
    have heq (C : Finset Site) :
        (if h : C.Nonempty then if Auxiliary77.rep Auxiliary120.anchor ⟨C, h⟩ = A then (1 : ℝ≥0∞) else 0 else 0) =
          if keep C then 1 else 0 := by
      by_cases hC : C.Nonempty <;> simp [keep, hC]
    simp_rw [heq]
    rw [tsum_eq_sum (s := F)]
    · rw [ENNReal.toReal_sum]
      · exact Finset.sum_congr rfl fun C _ => by split_ifs <;> simp
      · intro C _
        split_ifs <;> simp [wt_finite L x C]
    · intro C hC
      by_cases hk : keep C
      · obtain ⟨hn, hr⟩ := hk
        have h0 : (0 : Site) ∉ C := by
          intro h0
          apply hC
          let D : Shape := ⟨C, hn⟩
          have hD : Auxiliary77.shift A (Auxiliary120.anchor D) = D := by
            rw [← hr, Auxiliary77.rep, Auxiliary77.shift_shift, neg_add_cancel, Auxiliary77.shift_zero]
          have hm : -(Auxiliary120.anchor D) ∈ A.1 := by
            apply (Auxiliary77.mem_shift A.1 (-(Auxiliary120.anchor D)) (Auxiliary120.anchor D)).mp
            change -Auxiliary120.anchor D + Auxiliary120.anchor D ∈ (Auxiliary77.shift A (Auxiliary120.anchor D)).1
            simpa only [neg_add_cancel, hD] using h0
          exact Finset.mem_image.mpr ⟨_, hm, by simpa only [neg_neg] using congrArg Subtype.val hD⟩
        have he : {ω : Bond → Bool | cluster ω 0 = (C : Set Site)} = ∅ := by
          ext ω
          refine iff_false_intro fun h => h0 ?_
          change cluster ω 0 = (C : Set Site) at h
          have hm := mem_cluster_self ω 0
          rwa [h] at hm
        simp [Auxiliary214.wt, he]
      · simp [hk]
  refine (continuousAt_sum (f := fun C x => if keep C then (Auxiliary214.wt L x C).toReal else 0)
    F (fun C _ => ?_)).congr_of_eventuallyEq ?_
  · split_ifs
    · exact wt_at hb C
    · exact continuousAt_const
  · filter_upwards [(isOpen_posSub L).mem_nhds hb] with x hx
    exact hrepr x hx

section CountingSpace

open scoped lp

private abbrev LpTwo (I E : Type*) [NormedAddCommGroup E] := lp (fun _ : I => E) 2
private abbrev H (I : Type*) := LpTwo I ℂ

private theorem lp_two_sum {I E : Type*} [NormedAddCommGroup E] (v : LpTwo I E) :
    HasSum (fun i => ‖v i‖ ^ 2) (‖v‖ ^ 2) := by
  have h := (lp.memℓp v).summable (show 0 < (2 : ℝ≥0∞).toReal by norm_num)
  have he := lp.norm_rpow_eq_tsum (by norm_num : 0 < (2 : ℝ≥0∞).toReal) v
  norm_num at h he
  exact he.symm ▸ h.hasSum

private theorem lp_two_mk {I E : Type*} [NormedAddCommGroup E] (f : I → E)
    (hf : Summable (fun i => ‖f i‖ ^ 2)) : Memℓp f 2 := by
  apply memℓp_gen
  simpa only [ENNReal.toReal_ofNat, Real.rpow_two] using hf

private theorem continuous_lp_two {X I E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    {x : X} (f : X → LpTwo I E) (p : X → I → ℝ)
    (hs : ∀ y, HasSum (p y) 1) (hp : ∀ i, ContinuousAt (fun y => p y i) x)
    (hf : ∀ i, ContinuousAt (fun y => f y i) x)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ᶠ y in 𝓝 x, ∀ i, ‖f y i‖ ^ 2 ≤ C * p y i) :
    ContinuousAt f x := by
  classical
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let η := ε ^ 2 / (8 * C)
  have hη : 0 < η := by positivity
  obtain ⟨F, hF⟩ := ((tendsto_tsum_compl_atTop_zero (p x)).eventually (gt_mem_nhds hη)).exists
  have ht (y : X) :
      (∑' i : ↑((F : Set I)ᶜ), p y i) = 1 - ∑ i ∈ F, p y i := by
    linarith only [(hs y).summable.sum_add_tsum_compl (s := F), (hs y).tsum_eq]
  have hn : ∀ᶠ y in 𝓝 x, (∑' i : ↑((F : Set I)ᶜ), p y i) < η := by
    have hF' : 1 - ∑ i ∈ F, p x i < η := (ht x) ▸ hF
    simp_rw [ht]
    exact (continuousAt_const.sub (continuousAt_sum F fun i _ => hp i)).eventually
      (gt_mem_nhds hF')
  have hfin : ContinuousAt (fun y => ∑ i ∈ F, ‖f y i - f x i‖ ^ 2) x :=
    continuousAt_sum F fun i _ => (((hf i).sub_const _).norm).pow 2
  have hn' : ∀ᶠ y in 𝓝 x, (∑ i ∈ F, ‖f y i - f x i‖ ^ 2) < ε ^ 2 / 2 :=
    hfin.eventually (gt_mem_nhds (by simpa using div_pos (sq_pos_of_pos hε) (by norm_num : (0 : ℝ) < 2)))
  have hx := hbound.self_of_nhds
  filter_upwards [hn, hn', hbound] with y hy hfiny hby
  have ht' (i : I) : ‖f y i - f x i‖ ^ 2 ≤ (2 * C) * (p y i + p x i) := by
    have hnorm := norm_sub_le (f y i) (f x i)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    nlinarith only [hsq, hby i, hx i, sq_nonneg (‖f y i‖ - ‖f x i‖)]
  have hsum := lp_two_sum (f y - f x)
  have he : ‖f y - f x‖ ^ 2 = ∑' i, ‖f y i - f x i‖ ^ 2 := hsum.tsum_eq.symm
  have hs' : Summable (fun i => ‖f y i - f x i‖ ^ 2) := hsum.summable
  have hcom := (hs'.subtype _).tsum_le_tsum (fun i : ↑((F : Set I)ᶜ) => ht' i)
    ((((hs y).summable.subtype _).add ((hs x).summable.subtype _)).mul_left (2 * C))
  have hpY : Summable (fun i : ↑((F : Set I)ᶜ) => p y i) := (hs y).summable.subtype _
  have hpX : Summable (fun i : ↑((F : Set I)ᶜ) => p x i) := (hs x).summable.subtype _
  rw [tsum_mul_left, hpY.tsum_add hpX] at hcom
  have hcom' : (∑' i : ↑((F : Set I)ᶜ), ‖f y i - f x i‖ ^ 2) < ε ^ 2 / 2 := by
    refine hcom.trans_lt ((mul_lt_mul_of_pos_left (add_lt_add hy hF) (by positivity : 0 < 2 * C)).trans_eq ?_)
    dsimp [η]
    field_simp
    ring
  rw [← hs'.sum_add_tsum_compl (s := F)] at he
  rw [dist_eq_norm]
  apply lt_of_pow_lt_pow_left₀ 2 hε.le
  rw [he]
  linarith only [hfiny, hcom']

private abbrev Rows (I : Type*) := LpTwo I (H I →L[ℂ] ℂ)

private def evalRows {I : Type*} (x : H I) : Rows I →L[ℂ] H I :=
  lp.mapCLM 2 (fun _ => ContinuousLinearMap.apply ℂ ℂ x) (norm_nonneg x)
    (fun _ => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
      (fun l => (l.le_opNorm x).trans_eq (mul_comm _ _)))

private theorem evalRows_bound {I : Type*} (x : H I) (R : Rows I) :
    ‖evalRows x R‖ ≤ ‖R‖ * ‖x‖ := by
  have h := lp.norm_mapCLM_le 2 (fun _ : I => ContinuousLinearMap.apply ℂ ℂ x)
    (norm_nonneg x) (fun _ => ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg x)
      (fun l => (l.le_opNorm x).trans_eq (mul_comm _ _)))
  exact ((evalRows x).le_of_opNorm_le h R).trans_eq (mul_comm _ _)

private def operatorOfRows {I : Type*} (R : Rows I) : H I →L[ℂ] H I :=
  LinearMap.mkContinuous
    { toFun := fun x => evalRows x R
      map_add' := fun x y => by ext i; exact (R i).map_add x y
      map_smul' := fun a x => by ext i; exact (R i).map_smul a x }
    ‖R‖ (fun x => evalRows_bound x R)

private def operatorFromRows (I : Type*) : Rows I →L[ℂ] H I →L[ℂ] H I :=
  LinearMap.mkContinuous
    { toFun := operatorOfRows
      map_add' := fun R S => by ext x i; exact congrArg (· i) ((evalRows x).map_add R S)
      map_smul' := fun a R => by ext x i; exact congrArg (· i) ((evalRows x).map_smul a R) }
    1 (fun R => by
      rw [one_mul]
      exact (operatorOfRows R).opNorm_le_bound (norm_nonneg R) fun x => evalRows_bound x R)

private theorem operatorFromRows_apply {I : Type*} (R : Rows I) (x : H I) (i : I) :
    operatorFromRows I R x i = R i x := by
  change evalRows x R i = _
  unfold evalRows
  exact ContinuousLinearMap.apply_apply x (R i)

private abbrev Point (L : ℕ) := PosSub L × UnitAddTorus (Fin 6)

private abbrev sqrtWeight (L : ℕ) (b : ℝ≥0) (A : Shape) : ℂ := ↑(Real.sqrt (w L b A))

private theorem sqrtWeight_sq (L : ℕ) (b : ℝ≥0) (A : Shape) :
    ‖sqrtWeight L b A‖ ^ 2 = w L b A := by
  rw [Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (w_nonneg ..)]

private theorem weight_le_one {L : ℕ} {b : ℝ≥0} (hb : b ∈ PosSub L) (A : Shape) :
    w L b A ≤ 1 :=
  (Summable.le_tsum (Auxiliary77.weight_hasSum hb.2 Auxiliary120.anchor).summable A
    (fun C _ => w_nonneg L b C)).trans_eq (Auxiliary77.weight_hasSum hb.2 Auxiliary120.anchor).tsum_eq

private abbrev kernelCap (L : ℕ) (b : ℝ≥0) := (flowG L b ^ 2)⁻¹

private theorem kernel_cap {L : ℕ} (hL : 1 ≤ L) (p : Point L) (A C : Shape) :
    ‖Auxiliary77.kernel L p.1.val p.2 A C‖ ≤ kernelCap L p.1 := by
  have hχ := chiReal_pos (L := L) (β := (p.1.val : ℝ)) (by simpa using p.1.property.2)
  refine (Auxiliary77.kernel_bound hL p.1.property.2 p.2 A C).trans_eq ?_
  rw [abs_of_nonneg (by positivity), mul_inv_rev]
  field_simp

private theorem w_on_point_at {L : ℕ} (p : Point L) (A : Shape) :
    ContinuousAt (fun q : Point L => w L q.1 A) p :=
  ContinuousAt.comp' (f := fun q : Point L => (q.1 : ℝ≥0)) (g := fun x => w L x A)
    (w_at p.1.property A) (continuous_subtype_val.comp continuous_fst).continuousAt

private theorem sqrtWeight_at {L : ℕ} (p : Point L) (A : Shape) :
    ContinuousAt (fun q : Point L => sqrtWeight L q.1 A) p :=
  Complex.continuous_ofReal.continuousAt.comp (Real.continuous_sqrt.continuousAt.comp (w_on_point_at p A))

private def coord {L : ℕ} (p : Point L) (A C : Shape) : ℂ :=
  conj (sqrtWeight L p.1 A * Auxiliary77.kernel L p.1 p.2 A C * sqrtWeight L p.1 C)

private theorem coord_bound {L : ℕ} (hL : 1 ≤ L) (p : Point L) (A C : Shape) :
    ‖coord p A C‖ ^ 2 ≤ (kernelCap L p.1 ^ 2 * w L p.1 A) * w L p.1 C := by
  simp only [coord, Complex.norm_conj, norm_mul, mul_pow, sqrtWeight_sq]
  rw [mul_comm (kernelCap _ _ ^ 2) (w L p.1 A)]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (kernel_cap hL p A C) 2)
      (w_nonneg ..))
    (w_nonneg ..)

private def rowVec {L : ℕ} (hL : 1 ≤ L) (p : Point L) (A : Shape) : H Shape :=
  ⟨coord p A, lp_two_mk _
    ((((Auxiliary77.weight_hasSum p.1.property.2 Auxiliary120.anchor).summable.mul_left
      (kernelCap L p.1 ^ 2 * w L p.1 A))).of_nonneg_of_le
        (fun _ => sq_nonneg _) (coord_bound hL p A))⟩

private theorem row_bound {L : ℕ} (hL : 1 ≤ L) (p : Point L) (A : Shape) :
    ‖rowVec hL p A‖ ^ 2 ≤ kernelCap L p.1 ^ 2 * w L p.1 A := by
  have hs := ((Auxiliary77.weight_hasSum p.1.property.2 Auxiliary120.anchor).mul_left
    (kernelCap L p.1 ^ 2 * w L p.1 A))
  rw [mul_one] at hs
  have hr : HasSum (fun C => ‖coord p A C‖ ^ 2) (‖rowVec hL p A‖ ^ 2) :=
    lp_two_sum (rowVec hL p A)
  exact hasSum_le (coord_bound hL p A) hr hs

private def blockRows {L : ℕ} (hL : 1 ≤ L) (p : Point L) : Rows Shape :=
  ⟨fun A => innerSL ℂ (rowVec hL p A), lp_two_mk _
    (((Auxiliary77.weight_hasSum p.1.property.2 Auxiliary120.anchor).summable.mul_left (kernelCap L p.1 ^ 2)).of_nonneg_of_le
      (fun _ => sq_nonneg _) (fun A => by rw [innerSL_apply_norm]; exact row_bound hL p A))⟩

private def blockOp {L : ℕ} (hL : 1 ≤ L) (p : Point L) : H Shape →L[ℂ] H Shape :=
  operatorFromRows Shape (blockRows hL p)

private theorem block_apply {L : ℕ} (hL : 1 ≤ L) (p : Point L) (x : H Shape) (A : Shape) :
    blockOp hL p x A = ∑' C, sqrtWeight L p.1 A * Auxiliary77.kernel L p.1 p.2 A C *
      sqrtWeight L p.1 C * x C := by
  rw [blockOp, operatorFromRows_apply]
  change innerSL ℂ (rowVec hL p A) x = _
  rw [innerSL_apply_apply, lp.inner_eq_tsum]
  simp only [RCLike.inner_apply, Complex.conj_conj, rowVec, coord]
  exact tsum_congr fun _ => mul_comm _ _

private theorem block_continuous {L : ℕ} (hL : 1 ≤ L)
    (hχ : ∀ B : ℝ≥0, (B : ℝ≥0∞) < criticalIntensity L → susceptibility L B ≠ ⊤) :
    Continuous (blockOp hL) := by
  apply (operatorFromRows Shape).continuous.comp
  apply continuous_iff_continuousAt.mpr
  intro p
  have hc₀ : ContinuousAt (fun x : ℝ≥0 => kernelCap L x ^ 2) p.1.val :=
    (((G_at p.1.property).pow 2).inv₀
      (pow_ne_zero _ (Auxiliary243.flowG_pos hL p.1.property.2).ne')).pow 2
  have hc : ContinuousAt (fun q : Point L => kernelCap L q.1 ^ 2) p :=
    ContinuousAt.comp' (f := fun q : Point L => (q.1 : ℝ≥0))
      (g := fun x => kernelCap L x ^ 2) hc₀ (continuous_subtype_val.comp continuous_fst).continuousAt
  let D := kernelCap L p.1 ^ 2 + 1
  have hD : 0 < D := by dsimp [D]; positivity
  have he : ∀ᶠ q : Point L in 𝓝 p, kernelCap L q.1 ^ 2 ≤ D :=
    (hc.eventually (gt_mem_nhds (by dsimp [D]; linarith))).mono fun _ h => h.le
  refine continuous_lp_two (blockRows hL) (fun q A => w L q.1 A)
    (fun q => Auxiliary77.weight_hasSum q.1.property.2 Auxiliary120.anchor) (w_on_point_at p) ?_ hD ?_
  · intro A
    apply (innerSL ℂ).continuous.continuousAt.comp
    refine continuous_lp_two (fun q => rowVec hL q A) (fun q C => w L q.1 C)
      (fun q => Auxiliary77.weight_hasSum q.1.property.2 Auxiliary120.anchor) (w_on_point_at p) ?_ hD ?_
    · intro C
      have hk := (kernel_at hL hχ p.1.property p.2 A C).comp (x := p)
        ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd).continuousAt
      exact Complex.continuous_conj.continuousAt.comp
        (((sqrtWeight_at p A).mul hk).mul (sqrtWeight_at p C))
    · filter_upwards [he] with q hq C
      exact (coord_bound hL q A C).trans (mul_le_mul_of_nonneg_right
        ((mul_le_of_le_one_right (sq_nonneg _) (weight_le_one q.1.property A)).trans hq)
        (w_nonneg ..))
  · filter_upwards [he] with q hq A
    change ‖innerSL ℂ (rowVec hL q A)‖ ^ 2 ≤ _
    rw [innerSL_apply_norm]
    exact (row_bound hL q A).trans (mul_le_mul_of_nonneg_right hq (w_nonneg ..))

end CountingSpace

private theorem ratio_continuous {L : ℕ} (hL : 1 ≤ L)
    (hχ : ∀ B : ℝ≥0, (B : ℝ≥0∞) < criticalIntensity L → susceptibility L B ≠ ⊤) :
    ContinuousOn (fun b : ℝ≥0 => flowV L b ^ 2 *
      (∑' (x : Site) (y : Site) (z : Site),
        twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)).toReal /
        chiReal L b / flowLambda L b) (PosSub L) := by
  have hi : ContinuousOn (fun b : ℝ≥0 => ∫ k : UnitAddTorus (Fin 6), phi L b k ^ 4) (PosSub L) :=
    continuousOn_integral_of_compact_support (k := univ) (f := fun b k => phi L b k ^ 4)
      isCompact_univ (fun p hp => ((phi_at hχ hp.1 p.2).pow 4).continuousWithinAt)
      (fun _ _ _ h => (h (mem_univ _)).elim)
  have hξ : ContinuousOn (corrLength L) (PosSub L) := fun _ h => (corr_at hχ h).continuousWithinAt
  refine (((hξ.pow 6).mul hi).div_const continuumC4).congr ?_
  intro b hb
  have hl := (flowLambda_pos hL hb.1 (by simpa using hb.2)).ne'
  dsimp only [Pi.mul_apply, Pi.pow_apply]
  rw [square_diagram_normalization hL hb.1 hb.2, nuMeasure, integral_smul_measure,
    ENNReal.toReal_ofReal (pow_nonneg (corrLength_nonneg L b) _), smul_eq_mul]
  apply (div_eq_iff hl).2
  simp only [div_eq_mul_inv]
  ac_rfl

private theorem continuous_maximum {X K : Type*} [TopologicalSpace X] [TopologicalSpace K]
    [CompactSpace K] {D : Set (X × K)} (hD : IsClosed D)
    {f : X × K → ℝ≥0∞} (hf : Continuous f)
    (hN : ∀ x, ∃ k, (x,k) ∈ D)
    (hlo : ∀ x k a, (x,k) ∈ D → a < f (x,k) →
      ∀ᶠ y in 𝓝 x, ∃ j, (y,j) ∈ D ∧ a < f (y,j)) :
    Continuous fun x => ⨆ k, ⨆ (_ : (x,k) ∈ D), f (x,k) := by
  let M (x : X) := ⨆ k, ⨆ (_ : (x,k) ∈ D), f (x,k)
  have hm (x : X) : ∃ k, (x,k) ∈ D ∧ M x = f (x,k) := by
    let e := fun k : K => (x,k)
    have he : Continuous e := continuous_const.prodMk continuous_id
    obtain ⟨k, hk, hmax⟩ := (hD.preimage he).isCompact.exists_isMaxOn (hN x)
      (hf.comp he).continuousOn
    exact ⟨k, hk, le_antisymm (iSup_le fun j => iSup_le fun hj => hmax hj)
      (le_iSup_of_le k (le_iSup_of_le hk le_rfl))⟩
  apply continuous_iff_continuousAt.mpr
  intro x
  change Tendsto M (𝓝 x) (𝓝 (M x))
  obtain ⟨k, hk, hMv⟩ := hm x
  refine tendsto_order.mpr ⟨?_, ?_⟩
  · intro a ha
    filter_upwards [hlo x k a hk (hMv ▸ ha)] with y hy
    obtain ⟨j, hj, haj⟩ := hy
    exact haj.trans_le (le_iSup_of_le j (le_iSup_of_le hj le_rfl))
  · intro a ha
    let B := D ∩ {q : X × K | a ≤ f q}
    have hB : IsClosed (Prod.fst '' B) :=
      isClosedMap_fst_of_compactSpace _ (hD.inter (isClosed_le continuous_const hf))
    have hx : x ∉ Prod.fst '' B := by
      rintro ⟨⟨r,j⟩, hj, rfl⟩
      exact (not_le.mpr ha) (hj.2.trans (le_iSup_of_le j (le_iSup_of_le hj.1 le_rfl)))
    filter_upwards [hB.compl_mem_nhds hx] with y hy
    obtain ⟨j, hj, hM⟩ := hm y
    exact lt_of_not_ge fun hab => hy ⟨(y,j), ⟨hj, show a ≤ f (y,j) from hM ▸ hab⟩, rfl⟩

private theorem time_positive {L : ℕ} {b : ℝ≥0} (hL : 1 ≤ L)
    (h : entryS0 L / 2 ≤ flowTime L b) : 0 < b := by
  by_contra! hn
  have hb : b = 0 := le_antisymm hn bot_le
  have hs := coarseStopsEntryTime hL
  rw [hb, NNReal.coe_zero, flowTime, Auxiliary297.chiReal_zero, Real.log_one] at h
  linarith

end

end Auxiliary386

end Z6
