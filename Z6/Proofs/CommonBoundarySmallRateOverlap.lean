module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.Brackets
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Defs.Sec5

/-!
# Small-rate overlap on the common boundary

The intersection rate is summed over its vertices. Independence off the middle cluster factors the
two rooted exterior moments, and conditioning on the middle cluster identifies the unrestricted
square-rate sum with the loss moment.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool
private abbrev BoundaryTriple := Finset Site × Set Site × Set Site

private noncomputable def rootMass (L : ℕ) (β : ℝ≥0) (C : Finset Site) : ℝ≥0∞ :=
  percolationMeasure L β {ω | cluster ω 0 = (C : Set Site)} / C.card

private noncomputable def exteriorMass (L : ℕ) (β : ℝ≥0) (C : Finset Site)
    (A : Set Site) : ℝ≥0∞ :=
  percolationMeasure L β {ω | A ∈ clustersOff C ω}

private noncomputable def volumeRate (L : ℕ) (C : Finset Site) (A : Set Site) : ℝ≥0∞ :=
  (A.encard : ℝ≥0∞) * mergeRate L C A

private noncomputable def exteriorSquare (L : ℕ) (C : Finset Site) (ω : Config) : ℝ≥0∞ :=
  ∑' A : clustersOff C ω, ((A : Set Site).encard : ℝ≥0∞) * mergeRate L C A ^ 2

private noncomputable def offAverage (L : ℕ) (β : ℝ≥0) (C : Finset Site)
    (v : Site) (F : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
  ∫⁻ ω, F (clusterOff C ω v) ∂percolationMeasure L β

private theorem clusterAverage_as_sum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Finset Site → ℝ≥0∞) :
    clusterAverage L β (finLift F) = ∑' C, rootMass L β C * F C := by
  unfold clusterAverage
  rw [lintegral_comp_cluster_eq_tsum hβ (fun A => finLift F A / (A.encard : ℝ≥0∞))]
  refine tsum_congr fun C => ?_
  simp only [rootMass, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, div_eq_mul_inv]
  ac_rfl

private theorem exteriorSquare_as_sum (L : ℕ) (C : Finset Site) (ω : Config) :
    exteriorSquare L C ω =
      ∑' v : {v : Site // v ∉ C},
        ENNReal.ofReal (attachWeight L C v) * volumeRate L C (clusterOff C ω v) := by
  calc
    _ = ∑' A : clustersOff C ω, mergeRate L C A * volumeRate L C A := by
      refine tsum_congr fun A => ?_
      unfold volumeRate
      rw [pow_two]
      ac_rfl
    _ = ∑' A : clustersOff C ω, ∑' v : (A : Set Site),
        ENNReal.ofReal (attachWeight L C v) * volumeRate L C A := by
      refine tsum_congr fun A => ?_
      rw [Auxiliary49.mergeRate_finite_left, ENNReal.tsum_mul_right]
    _ = _ := by
      rw [Auxiliary49.tsum_clustersOff_vertices C ω
        (fun A v => ENNReal.ofReal (attachWeight L C v) * volumeRate L C A)]
      exact tsum_congr fun v => by rw [clusterOff_of_notMem v.property]

private theorem measurable_volumeRate (L : ℕ) (C : Finset Site) :
    Measurable (volumeRate L C) :=
  Bridge.measurable_coe_encard.mul (Auxiliary2966.mergeRate_measurable L C)

private theorem measurable_exteriorSquare (L : ℕ) (C : Finset Site) :
    Measurable (exteriorSquare L C) := by
  change Measurable (fun ω => exteriorSquare L C ω)
  simp_rw [exteriorSquare_as_sum]
  exact Measurable.tsum fun v =>
    ((measurable_volumeRate L C).comp (Auxiliary47.measurable_clusterOff' C v)).const_mul _

private theorem exteriorSquare_average (L : ℕ) (β : ℝ≥0) (C : Finset Site) :
    (∫⁻ ω, exteriorSquare L C ω ∂percolationMeasure L β) =
      ∑' v : {v : Site // v ∉ C}, ENNReal.ofReal (attachWeight L C v) *
        offAverage L β C v (volumeRate L C) := by
  simp_rw [exteriorSquare_as_sum]
  rw [lintegral_tsum]
  · exact tsum_congr fun v =>
      lintegral_const_mul _ ((measurable_volumeRate L C).comp
        (Auxiliary47.measurable_clusterOff' C v))
  · intro v
    exact (((measurable_volumeRate L C).comp
      (Auxiliary47.measurable_clusterOff' C v)).const_mul _).aemeasurable

private theorem exteriorSquare_conditioned (L : ℕ) (β : ℝ≥0) (C : Finset Site) :
    (∫⁻ ω in {ω | cluster ω 0 = (C : Set Site)},
      exteriorSquare L C ω ∂percolationMeasure L β) =
      percolationMeasure L β {ω | cluster ω 0 = (C : Set Site)} *
        ∫⁻ ω, exteriorSquare L C ω ∂percolationMeasure L β := by
  have hclose : ∀ ω, exteriorSquare L C (closeAt C ω) = exteriorSquare L C ω := by
    intro ω
    unfold exteriorSquare
    rw [Auxiliary49.clustersOff_closeAt]
  have h := Auxiliary49.lintegral_closeAt_mul_cluster_indicator L β C 0
    (fun _ hE => cluster_conditioning_indep L β C 0 hE) (exteriorSquare L C)
    (measurable_exteriorSquare L C)
  simp_rw [hclose, mul_comm _ (percolationMeasure L β _)] at h
  rw [← lintegral_indicator (measurableSet_cluster_eq 0 C), ← h]
  exact lintegral_congr fun ω => by
    by_cases hω : ω ∈ {ω | cluster ω 0 = (C : Set Site)} <;> simp [Set.indicator, hω]

private theorem lossP_as_sum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    lossP L β = ∑' C : Finset Site,
      percolationMeasure L β {ω | cluster ω 0 = (C : Set Site)} *
        ∫⁻ ω, exteriorSquare L C ω ∂percolationMeasure L β := by
  let F (ω : Config) (A : Set Site) : ℝ≥0∞ :=
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
      (B.1.encard : ℝ≥0∞) * mergeRate L A B.1 * mergeRate L A B.1
  have hrow : lossP L β = ∫⁻ ω, F ω (cluster ω 0) ∂percolationMeasure L β := by
    rw [Auxiliary45.lintegral_pair_row_eq_rootBracket hβ (mergeRate L)]
    unfold lossP
    congr 1
    funext ω A
    refine tsum_congr fun B => ?_
    simp only [pow_two, mul_assoc]
  rw [hrow, lintegral_congr_ae (ae_eq_tsum_indicator_cluster hβ F)]
  have hind (C : Finset Site) :
      {ω | cluster ω 0 = (C : Set Site)}.indicator (fun ω => F ω (C : Set Site)) =
        {ω | cluster ω 0 = (C : Set Site)}.indicator (exteriorSquare L C) := by
    funext ω
    by_cases hω : cluster ω 0 = (C : Set Site)
    · have hm : ω ∈ {ω | cluster ω 0 = (C : Set Site)} := hω
      rw [Set.indicator_of_mem hm, Set.indicator_of_mem hm]
      unfold exteriorSquare
      rw [Auxiliary49.clustersOff_eq_of_root_cluster_eq ω C hω]
      exact tsum_congr fun B => by rw [pow_two, mul_assoc]
    · have hm : ω ∉ {ω | cluster ω 0 = (C : Set Site)} := hω
      rw [Set.indicator_of_notMem hm, Set.indicator_of_notMem hm]
  simp_rw [hind]
  rw [lintegral_tsum fun C => ((measurable_exteriorSquare L C).indicator
    (measurableSet_cluster_eq 0 C)).aemeasurable]
  refine tsum_congr fun C => ?_
  rw [lintegral_indicator (measurableSet_cluster_eq 0 C), exteriorSquare_conditioned]

private theorem rooted_sum_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {R : ℝ} :
    (∑' C : Finset Site, rootMass L β C *
      if R < (C.card : ℝ) then ∫⁻ ω, exteriorSquare L C ω ∂percolationMeasure L β else 0) ≤
      (ENNReal.ofReal R)⁻¹ * lossP L β := by
  rw [lossP_as_sum hβ, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun C => ?_
  split_ifs with hC
  · have hcard : ENNReal.ofReal R ≤ (C.card : ℝ≥0∞) := by
      exact (ENNReal.ofReal_le_ofReal hC.le).trans (by simp)
    unfold rootMass
    rw [div_eq_mul_inv, mul_assoc, mul_left_comm (ENNReal.ofReal R)⁻¹]
    exact mul_le_mul_right (mul_le_mul_left (ENNReal.inv_le_inv.mpr hcard) _) _
  · simp

private theorem small_offAverage_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {G x ℓ : ℝ}
    (hG : 0 < G) (hx : x = chiReal L β) (hℓ : 0 ≤ ℓ) (C : Finset Site) (v : Site) :
    offAverage L β C v (fun A =>
      if mergeRate L C A / ENNReal.ofReal (G * x) ≤ ENNReal.ofReal ℓ then
        volumeRate L C A else 0) ≤ ENNReal.ofReal (ℓ * G * x ^ 2) := by
  have hxpos : 0 < x := hx ▸ chiReal_pos (by simpa using hβ)
  have hGx : 0 < G * x := mul_pos hG hxpos
  have hχ : ENNReal.ofReal x = susceptibility L β := by
    rw [hx, chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hm : offMoment L β C 1 v ≤ susceptibility L β := by
    by_cases hv : v ∈ C
    · simp [offMoment, clusterOff_of_mem hv]
    · exact Auxiliary45.offMoment_one_le_susceptibility L β C v hv
  calc
    _ ≤ ∫⁻ ω, (ENNReal.ofReal ℓ * ENNReal.ofReal (G * x)) *
          ((clusterOff C ω v).encard : ℝ≥0∞) ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      dsimp only
      split_ifs with h
      · unfold volumeRate
        rw [mul_comm]
        exact mul_le_mul_left ((ENNReal.div_le_iff (by simp [hGx]) (by simp)).mp h) _
      · exact zero_le
    _ = (ENNReal.ofReal ℓ * ENNReal.ofReal (G * x)) * offMoment L β C 1 v := by
      simp only [offMoment, pow_one]
      exact lintegral_const_mul _ (Bridge.measurable_coe_encard.comp
        (Auxiliary47.measurable_clusterOff' C v))
    _ ≤ (ENNReal.ofReal ℓ * ENNReal.ofReal (G * x)) * ENNReal.ofReal x := by
      rw [hχ]
      exact mul_le_mul_right hm _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hℓ, ← ENNReal.ofReal_mul (mul_nonneg hℓ hGx.le)]
      congr 1
      ring

private theorem offAverage_as_sum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (C : Finset Site) (v : Site)
    (F : Set Site → ℝ≥0∞) (hF : F ∅ = 0) :
    (∑' A : Set Site, if v ∈ A then exteriorMass L β C A * F A else 0) =
      offAverage L β C v F := by
  let μ := percolationMeasure L β
  let K := clusterOff C
  have haef : ∀ᵐ ω ∂μ, (K ω v).Finite :=
    (Auxiliary45.ae_all_clusters_finite hβ).mono fun ω hω =>
      (hω v).subset (Auxiliary47.clusterOff_subset_cluster C ω v)
  have hcountable : {A : Set Site | A.Finite}.Countable := by
    let e := Auxiliary45.finsetFiniteEquiv
    have : Countable {A : Set Site // A.Finite} := e.surjective.countable
    exact Set.countable_coe_iff.mp inferInstance
  have hm := Auxiliary47.measurable_clusterOff' C v
  have hmeas (A : Set Site) : MeasurableSet {ω | K ω v = A} :=
    hm (measurableSet_singleton A)
  have hterm (A : Set Site) :
      (if v ∈ A then exteriorMass L β C A * F A else 0) =
        μ {ω | K ω v = A} * F A := by
    by_cases hv : v ∈ C
    · have hnone : {ω | A ∈ clustersOff C ω} = ∅ ∨ v ∉ A := by
        by_cases h : v ∈ A
        · left
          apply Set.eq_empty_iff_forall_notMem.mpr
          rintro ω ⟨u, hu, rfl⟩
          exact Auxiliary257.notMem_of_mem_cluster_closeAt hu h hv
        · exact Or.inr h
      have hzero : μ {ω | K ω v = A} * F A = 0 := by
        by_cases he : A = ∅
        · simp [he, hF]
        · simp [K, clusterOff_of_mem hv, Ne.symm he]
      rw [hzero]
      rcases hnone with hnone | hnone
      · simp [exteriorMass, hnone]
      · simp [hnone]
    · have hevent : {ω | K ω v = A} = {ω | v ∈ A ∧ A ∈ clustersOff C ω} := by
        ext ω
        simp only [K, Set.mem_ofPred_eq, clusterOff_of_notMem hv]
        constructor
        · rintro rfl
          exact ⟨mem_cluster_self _ _, v, hv, rfl⟩
        · rintro ⟨h, u, hu, rfl⟩
          exact cluster_eq_of_mem h
      rw [hevent]
      by_cases h : v ∈ A <;> simp [exteriorMass, μ, h]
  have hsupport : Function.support (fun A : Set Site => μ {ω | K ω v = A} * F A) ⊆
      {A : Set Site | A.Finite} := by
    intro A hA
    by_contra hfin
    have hzero : μ {ω | K ω v = A} = 0 := by
      refine measure_mono_null (t := {ω | (K ω v).Finite}ᶜ) ?_ (ae_iff.mp haef)
      intro ω hω hf
      exact hfin ((show K ω v = A from hω) ▸ hf)
    exact hA (by simp [hzero])
  simp_rw [hterm]
  rw [← tsum_subtype_eq_of_support_subset hsupport]
  have : Countable {A : Set Site | A.Finite} := hcountable.to_subtype
  unfold offAverage
  have heq : (fun ω => F (K ω v)) =ᵐ[μ] fun ω =>
      ∑' A : {A : Set Site | A.Finite}, {η | K η v = A.1}.indicator (fun _ => F A.1) ω := by
    filter_upwards [haef] with ω hω
    rw [tsum_eq_single (⟨K ω v, hω⟩ : {A : Set Site | A.Finite})]
    · simp
    · intro A hA
      apply Set.indicator_of_notMem
      intro he
      exact hA (Subtype.ext (show K ω v = A.1 from he).symm)
  rw [lintegral_congr_ae heq, lintegral_tsum (f := fun (A : {A : Set Site | A.Finite}) ω =>
    {η | K η v = A.1}.indicator (fun _ => F A.1) ω)
      fun A => (measurable_const.indicator (hmeas A.1)).aemeasurable]
  exact tsum_congr fun A => by rw [lintegral_indicator_const (hmeas A.1), mul_comm]

private theorem mergeRate_inter_as_sum (L : ℕ) (C : Finset Site) (A B : Set Site) :
    mergeRate L C (A ∩ B) =
      ∑' v : Site, ENNReal.ofReal (attachWeight L C v) *
        A.indicator (fun _ => (1 : ℝ≥0∞)) v * B.indicator (fun _ => (1 : ℝ≥0∞)) v := by
  rw [Auxiliary49.mergeRate_finite_left, tsum_subtype (A ∩ B)
    (fun v => ENNReal.ofReal (attachWeight L C v))]
  refine tsum_congr fun v => ?_
  by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;> simp [Set.indicator, ha, hb]

private theorem overlap_as_rooted_sum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (C : Finset Site) (F H : Set Site → ℝ≥0∞)
    (hF : F ∅ = 0) (hH : H ∅ = 0) :
    (∑' A : Set Site, ∑' B : Set Site,
      (exteriorMass L β C A * F A) * (exteriorMass L β C B * H B) * mergeRate L C (A ∩ B)) =
      ∑' v : {v : Site // v ∉ C}, ENNReal.ofReal (attachWeight L C v) *
        offAverage L β C v F * offAverage L β C v H := by
  let a (v : Site) (A : Set Site) : ℝ≥0∞ :=
    if v ∈ A then exteriorMass L β C A * F A else 0
  let b (v : Site) (B : Set Site) : ℝ≥0∞ :=
    if v ∈ B then exteriorMass L β C B * H B else 0
  let w (v : Site) := ENNReal.ofReal (attachWeight L C v)
  have hsplit (A B : Set Site) :
      (exteriorMass L β C A * F A) * (exteriorMass L β C B * H B) * mergeRate L C (A ∩ B) =
        ∑' v, w v * a v A * b v B := by
    rw [mergeRate_inter_as_sum, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun v => ?_
    by_cases ha : v ∈ A <;> by_cases hb : v ∈ B <;>
      simp [a, b, w, Set.indicator, ha, hb, mul_comm, mul_left_comm, mul_assoc]
  simp_rw [hsplit]
  calc
    _ = ∑' A : Set Site, ∑' v : Site, ∑' B : Set Site, w v * a v A * b v B :=
      tsum_congr fun A => tsum_comm
    _ = ∑' v : Site, ∑' A : Set Site, ∑' B : Set Site, w v * a v A * b v B :=
      tsum_comm
    _ = ∑' v : Site, w v * offAverage L β C v F * offAverage L β C v H := by
      refine tsum_congr fun v => ?_
      rw [← offAverage_as_sum hβ C v F hF, ← offAverage_as_sum hβ C v H hH]
      change (∑' A, ∑' B, w v * a v A * b v B) = w v * (∑' A, a v A) * (∑' B, b v B)
      calc
        _ = ∑' A, (w v * a v A) * ∑' B, b v B :=
          tsum_congr fun A => ENNReal.tsum_mul_left
        _ = _ := by rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left]
    _ = _ := by
      change _ = ∑' v : ↑({v : Site | v ∉ C}),
        w v * offAverage L β C v F * offAverage L β C v H
      rw [tsum_subtype {v : Site | v ∉ C}
        (fun v => w v * offAverage L β C v F * offAverage L β C v H)]
      refine tsum_congr fun v => ?_
      by_cases hv : v ∈ C
      · have hz : offAverage L β C v F = 0 := by
          simp [offAverage, clusterOff_of_mem hv, hF]
        simp [Set.indicator, hv, hz]
      · simp [Set.indicator, hv, w]

private theorem overlapFactor_le_rate (L : ℕ) (β : ℝ≥0) (q : BoundaryTriple) :
    overlapFactor L β q ≤ (β : ℝ≥0∞) * mergeRate L q.1 (q.2.1 ∩ q.2.2) := by
  unfold overlapFactor
  let W := mergeRate L q.1 (q.2.1 ∩ q.2.2)
  have hW : W ≠ ⊤ := (Auxiliary57.mergeRate_lt_top L q.1 _).ne
  calc
    _ ≤ ENNReal.ofReal ((β : ℝ) * W.toReal) :=
      ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-((β : ℝ) * W.toReal))])
    _ = _ := by rw [ENNReal.ofReal_mul β.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_toReal hW]

private theorem boundaryMeasure_as_sum (L : ℕ) (β : ℝ≥0) (J : BoundaryTriple → ℝ≥0∞) :
    (∫⁻ q, J q ∂boundaryMeasure L β) =
      ∑' q : BoundaryTriple, (rootMass L β q.1 *
        (exteriorMass L β q.1 q.2.1 * volumeRate L q.1 q.2.1) *
        (exteriorMass L β q.1 q.2.2 * volumeRate L q.1 q.2.2) /
        ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)) * J q := by
  rw [boundaryMeasure, lintegral_sum_measure]
  refine tsum_congr fun q => ?_
  rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  rfl

private theorem boundary_first_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {R : ℝ} {E : Set (Finset Site)}
    (hE : ∀ C ∈ E, R < (C.card : ℝ))
    (S : Finset Site → Set Site → Prop) [DecidableRel S] (m : ℝ≥0∞)
    (hS : MeasurableSet {q : BoundaryTriple | q.1 ∈ E ∧ S q.1 q.2.1})
    (hm : ∀ C v, offAverage L β C v (fun A => if S C A then volumeRate L C A else 0) ≤ m) :
    (∫⁻ q in {q : BoundaryTriple | q.1 ∈ E ∧ S q.1 q.2.1},
      overlapFactor L β q ∂boundaryMeasure L β) ≤
      ((β : ℝ≥0∞) * m / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)) *
        (∑' C : Finset Site, rootMass L β C *
          if R < (C.card : ℝ) then ∫⁻ ω, exteriorSquare L C ω ∂percolationMeasure L β else 0) := by
  let d := ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
  let F (C : Finset Site) (A : Set Site) := if S C A then volumeRate L C A else 0
  let a (C : Finset Site) (A : Set Site) := exteriorMass L β C A * F C A
  let b (C : Finset Site) (B : Set Site) := exteriorMass L β C B * volumeRate L C B
  let s : Set BoundaryTriple := {q | q.1 ∈ E ∧ S q.1 q.2.1}
  rw [← lintegral_indicator hS, boundaryMeasure_as_sum, tsum_prod']
  change (∑' C : Finset Site, ∑' p : Set Site × Set Site,
    (rootMass L β C * (exteriorMass L β C p.1 * volumeRate L C p.1) * b C p.2 / d) *
      s.indicator (overlapFactor L β) (C, p)) ≤ _
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun C => ?_
  rw [tsum_prod']
  by_cases hC : R < (C.card : ℝ)
  · simp only [ite_eq_left hC]
    calc
      _ ≤ ((β : ℝ≥0∞) * rootMass L β C / d) *
          ∑' A : Set Site, ∑' B : Set Site, a C A * b C B * mergeRate L C (A ∩ B) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun A => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun B => ?_
        by_cases hs : (C, A, B) ∈ s
        · have ha : S C A := hs.2
          rw [Set.indicator_of_mem hs]
          calc
            _ ≤ (rootMass L β C * (exteriorMass L β C A * volumeRate L C A) * b C B / d) *
                ((β : ℝ≥0∞) * mergeRate L C (A ∩ B)) :=
              mul_le_mul_right (overlapFactor_le_rate L β _) _
            _ = _ := by
              simp only [a, F, ite_eq_left ha, div_eq_mul_inv]
              ac_rfl
        · rw [Set.indicator_of_notMem hs, mul_zero]
          exact zero_le
      _ ≤ _ := by
        have hF : F C ∅ = 0 := by simp [F, volumeRate]
        have hV : volumeRate L C ∅ = 0 := by simp [volumeRate]
        have hr := overlap_as_rooted_sum hβ C (F C) (volumeRate L C) hF hV
        change (∑' A, ∑' B, a C A * b C B * mergeRate L C (A ∩ B)) = _ at hr
        rw [hr, exteriorSquare_average]
        have hsum :
            (∑' v : {v : Site // v ∉ C}, ENNReal.ofReal (attachWeight L C v) *
              offAverage L β C v (F C) * offAverage L β C v (volumeRate L C)) ≤
              m * ∑' v : {v : Site // v ∉ C}, ENNReal.ofReal (attachWeight L C v) *
                offAverage L β C v (volumeRate L C) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_le_tsum fun v => ?_
          calc
            _ ≤ ENNReal.ofReal (attachWeight L C v) * m *
                offAverage L β C v (volumeRate L C) := by
              gcongr
              exact hm C v
            _ = _ := by ac_rfl
        refine (mul_le_mul_right hsum _).trans_eq ?_
        simp only [d, div_eq_mul_inv]
        ac_rfl
  · have hnot : C ∉ E := fun h => hC (hE C h)
    simp [s, Set.indicator, hnot, hC]

private theorem boundary_swap {L : ℕ} {β : ℝ≥0} (E : Set (Finset Site))
    (S : Finset Site → Set Site → Prop)
    (hleft : MeasurableSet {q : BoundaryTriple | q.1 ∈ E ∧ S q.1 q.2.1})
    (hright : MeasurableSet {q : BoundaryTriple | q.1 ∈ E ∧ S q.1 q.2.2}) :
    (∫⁻ q in {q : BoundaryTriple | q.1 ∈ E ∧ S q.1 q.2.2},
      overlapFactor L β q ∂boundaryMeasure L β) =
    ∫⁻ q in {q : BoundaryTriple | q.1 ∈ E ∧ S q.1 q.2.1},
      overlapFactor L β q ∂boundaryMeasure L β := by
  rw [← lintegral_indicator hleft, ← lintegral_indicator hright,
    Auxiliary257.lintegral_boundaryMeasure, Auxiliary257.lintegral_boundaryMeasure]
  let swap : BoundaryTriple ≃ BoundaryTriple :=
    ⟨fun q => (q.1, q.2.2, q.2.1), fun q => (q.1, q.2.2, q.2.1), fun _ => rfl, fun _ => rfl⟩
  rw [← swap.tsum_eq]
  refine tsum_congr fun q => ?_
  change Auxiliary257.cM L β (q.1, q.2.2, q.2.1) *
    ({p : BoundaryTriple | p.1 ∈ E ∧ S p.1 p.2.2}.indicator (overlapFactor L β)
      (q.1, q.2.2, q.2.1)) = _
  rw [Auxiliary257.cM_swap]
  by_cases h : q.1 ∈ E ∧ S q.1 q.2.1 <;>
    simp [Set.indicator, h, Auxiliary257.overlapFactor_swap]

set_option linter.unusedVariables false in
/-- The exterior rooted sum and both orientations of the contribution are included. -/
theorem common_boundary_small_rate_overlap_of_inputs
    (h_stopped_scale_window :
      ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let μ := boundaryMeasure L β
        let p₂ := lossP L β / ENNReal.ofReal (G ^ 2 * x ^ 3)
        let Y (C : Finset (Fin 6 → ℤ)) (A : Set (Fin 6 → ℤ)) :=
          mergeRate L C A / ENNReal.ofReal (G * x)
        let P (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
          ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
            (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)))
        ∀ (R ℓ : ℝ), 0 < R → 0 ≤ ℓ →
        ∀ E : Set (Finset (Fin 6 → ℤ)), (∀ C ∈ E, R < (C.card : ℝ)) →
        let g (C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :=
          ∫⁻ ω, ((clusterOff C ω v).encard : ℝ≥0∞) * mergeRate L C (clusterOff C ω v)
            ∂percolationMeasure L β
        let gSmall (C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ) :=
          ∫⁻ ω, if Y C (clusterOff C ω v) ≤ ENNReal.ofReal ℓ then
            ((clusterOff C ω v).encard : ℝ≥0∞) * mergeRate L C (clusterOff C ω v) else 0
            ∂percolationMeasure L β
        let gSum := clusterAverage L β (finLift fun C =>
          if R < (C.card : ℝ) then
            ∑' v : {v : Fin 6 → ℤ // v ∉ C}, ENNReal.ofReal (attachWeight L C v) * g C v else 0)
        let bound := ENNReal.ofReal ((β : ℝ) * ℓ * G * x ^ 2 / R) * p₂
        (∀ (C : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ), gSmall C v ≤ ENNReal.ofReal (ℓ * G * x ^ 2)) ∧
        gSum = clusterAverage L β (finLift fun C =>
          if R < (C.card : ℝ) then
            ∫⁻ ω, ∑' A : clustersOff C ω,
              ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L C A ^ 2
              ∂percolationMeasure L β else 0) ∧
        gSum ≤ ENNReal.ofReal (G ^ 2 * x ^ 3 / R) * p₂ ∧
        (∫⁻ q in {q | q.1 ∈ E ∧ Y q.1 q.2.1 ≤ ENNReal.ofReal ℓ}, P q ∂μ) ≤ bound ∧
        (∫⁻ q in {q | q.1 ∈ E ∧ Y q.1 q.2.2 ≤ ENNReal.ofReal ℓ}, P q ∂μ) ≤ bound := by
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, L₀, hwindow⟩ :=
    h_stopped_scale_window 0 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  refine ⟨max 1 L₀, ?_⟩
  intro L hL T hhist β hβ hs hT G x μ p₂ Y P R ℓ hR hℓ E hE g gSmall gSum bound
  have hL₁ : 1 ≤ L := (le_max_left 1 L₀).trans hL
  have hs' : entryS0 L / 2 ≤ flowTime L β := by linarith [Auxiliary269.one_le_entryS0 hL₁]
  have hw := (hwindow L ((le_max_right 1 L₀).trans hL) T hhist).2.2 β hβ hs' hT
  have hb : 0 < (β : ℝ) := by linarith [hw.1]
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG : 0 < G :=
    (mul_pos hc (Real.rpow_pos_of_pos (flowLambda_pos hL₁ hb hsub) _)).trans_le hw.2.2.2.1
  have hx : 0 < x := chiReal_pos hsub
  let S (C : Finset Site) (A : Set Site) := Y C A ≤ ENNReal.ofReal ℓ
  let m := ENNReal.ofReal (ℓ * G * x ^ 2)
  let d := ENNReal.ofReal (G ^ 2 * x ^ 3)
  have hd : d ≠ 0 := (ENNReal.ofReal_pos.mpr (mul_pos (pow_pos hG _) (pow_pos hx _))).ne'
  have hm : ∀ C v, offAverage L β C v (fun A =>
      if S C A then volumeRate L C A else 0) ≤ m :=
    small_offAverage_le hβ hG rfl hℓ
  let Q (C : Finset Site) :=
    if R < (C.card : ℝ) then ∫⁻ ω, exteriorSquare L C ω ∂percolationMeasure L β else 0
  have hg : gSum = clusterAverage L β (finLift Q) := by
    dsimp only [gSum]
    congr 1
    refine congrArg finLift (funext fun C => ?_)
    dsimp only [Q]
    split_ifs
    · exact (exteriorSquare_average L β C).symm
    · rfl
  have hroot : (∑' C, rootMass L β C * Q C) ≤ (ENNReal.ofReal R)⁻¹ * lossP L β :=
    rooted_sum_le hβ
  have hsum : gSum ≤ ENNReal.ofReal (G ^ 2 * x ^ 3 / R) * p₂ := by
    rw [hg, clusterAverage_as_sum hβ]
    refine hroot.trans_eq ?_
    dsimp only [p₂]
    rw [ENNReal.ofReal_div_of_pos hR]
    change _ = (d / ENNReal.ofReal R) * (lossP L β / d)
    rw [div_eq_mul_inv, div_eq_mul_inv]
    calc
      _ = (d * d⁻¹) * ((ENNReal.ofReal R)⁻¹ * lossP L β) := by
        rw [ENNReal.mul_inv_cancel hd ENNReal.ofReal_ne_top, one_mul]
      _ = _ := by ac_rfl
  have hmY : Measurable (fun p : Finset Site × Set Site => Y p.1 p.2) :=
    measurable_from_prod_countable_right fun C => (Auxiliary2966.mergeRate_measurable L C).div_const _
  have hmE : MeasurableSet E := (Set.to_countable E).measurableSet
  have hleft : MeasurableSet {q : BoundaryTriple | q.1 ∈ E ∧ S q.1 q.2.1} :=
    (hmE.preimage measurable_fst).inter
      (measurableSet_le (hmY.comp (measurable_fst.prodMk measurable_snd.fst)) measurable_const)
  have hright : MeasurableSet {q : BoundaryTriple | q.1 ∈ E ∧ S q.1 q.2.2} :=
    (hmE.preimage measurable_fst).inter
      (measurableSet_le (hmY.comp (measurable_fst.prodMk measurable_snd.snd)) measurable_const)
  have hnorm : ((β : ℝ≥0∞) * m / d) * ((ENNReal.ofReal R)⁻¹ * lossP L β) = bound := by
    dsimp only [bound, p₂]
    rw [ENNReal.ofReal_div_of_pos hR]
    have hscalar : ENNReal.ofReal ((β : ℝ) * ℓ * G * x ^ 2) = (β : ℝ≥0∞) * m := by
      rw [show (β : ℝ) * ℓ * G * x ^ 2 = (β : ℝ) * (ℓ * G * x ^ 2) by ring,
        ENNReal.ofReal_mul hb.le, ENNReal.ofReal_coe_nnreal]
    rw [hscalar]
    change _ = ((β : ℝ≥0∞) * m / ENNReal.ofReal R) * (lossP L β / d)
    simp only [div_eq_mul_inv]
    calc
      _ = ((β : ℝ≥0∞) * m) * ((ENNReal.ofReal R)⁻¹ * (lossP L β * d⁻¹)) := by
        rw [mul_assoc, mul_left_comm d⁻¹, mul_comm d⁻¹]
      _ = _ := by rw [← mul_assoc]
  have hfirst : (∫⁻ q in {q : BoundaryTriple | q.1 ∈ E ∧ S q.1 q.2.1}, P q ∂μ) ≤ bound := by
    let hdec : DecidableRel S := fun C A =>
      inferInstanceAs (Decidable (Y C A ≤ ENNReal.ofReal ℓ))
    refine (@boundary_first_le L β hβ R E hE S hdec m hleft hm).trans ?_
    exact (mul_le_mul_right hroot _).trans_eq hnorm
  refine ⟨hm, hg, hsum, hfirst, ?_⟩
  change (∫⁻ q in {q : BoundaryTriple | q.1 ∈ E ∧ S q.1 q.2.2},
    overlapFactor L β q ∂boundaryMeasure L β) ≤ bound
  rw [boundary_swap E S hleft hright]
  exact hfirst

end Z6
