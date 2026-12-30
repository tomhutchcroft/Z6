module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Foundations.RootedLaw
import Z6.Common.SeededScore
public import Z6.Common.SeededScoreAux
public import Z6.Evolution.AttachmentNormalizationAux
import Z6.Common.SeededGeneratorOffset
import Z6.Assembly.MomentGenerator
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Assembly.FlowGFlowVBounds
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.ShellSeedGrowthLowerBoundAux
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux

/-!
# Volume moments for truncating the marked shape tests

The terminal generator on a wired seed uses the exterior attachment moments.
-/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1038

open Auxiliary2965 (Site Config size measurable_size)
open Auxiliary924 (Sample law seed)

/-- A wired seed does not change any bond outside a larger deleted set. -/
private theorem closeAt_seed (A B : Finset Site) (hAB : A ⊆ B) (q : Sample) :
    closeAt B (seed A q) = closeAt B q.1 := by
  funext e
  by_cases hB : ∃ x ∈ B, x ∈ e.1
  · simp [closeAt, hB]
  · have hA : ¬ ∃ x ∈ A, x ∈ e.1 := by
      rintro ⟨x, hx, he⟩
      exact hB ⟨x, hAB hx, he⟩
    simp [closeAt, hB, seed, seedConfig, hA]

/-- On the event that the later cluster is a finite set containing the seed, the
exterior is ordinary percolation with that set deleted. -/
private theorem restricted_seed_exterior (L : ℕ) (s t : ℝ≥0)
    (A B : Finset Site) (hAB : A ⊆ B) (x : Site) (hx : x ∈ B) :
    let μ := (law L s t).map (seed A)
    let event : Set Config := {ω | cluster ω x = (B : Set Site)}
    (μ.restrict event).map (closeAt B) =
      μ event • (percolationMeasure L t).map (closeAt B) := by
  intro μ event
  let p := Auxiliary924.profile L A s t
  have hμ : μ = (PercLib.Percolation.Bond.law p).map Bridge.toBondConfig :=
    Auxiliary924.seed_map L A s t
  have hE : MeasurableSet event := measurableSet_cluster_eq x B
  have hseed : Measurable (seed A) := Auxiliary59.measurable_seedConfig A
  ext K hK
  rw [Measure.map_apply (measurable_closeAt B) hK,
    Measure.restrict_apply (hK.preimage (measurable_closeAt B)), inter_comm,
    smul_apply, smul_eq_mul, Measure.map_apply (measurable_closeAt B) hK]
  have hclose : μ (closeAt B ⁻¹' K) = percolationMeasure L t (closeAt B ⁻¹' K) := by
    dsimp only [μ]
    rw [Measure.map_apply hseed (hK.preimage (measurable_closeAt B))]
    have he : seed A ⁻¹' (closeAt B ⁻¹' K) = Prod.fst ⁻¹' (closeAt B ⁻¹' K) := by
      ext q
      simp only [mem_preimage, closeAt_seed A B hAB q]
    rw [he, ← Measure.map_apply measurable_fst (hK.preimage (measurable_closeAt B)),
      measurePreserving_fst.map_eq]
  rw [← hclose, hμ, Measure.map_apply Bridge.measurable_toBondConfig
    (hE.inter (hK.preimage (measurable_closeAt B))),
    Measure.map_apply Bridge.measurable_toBondConfig hE,
    Measure.map_apply Bridge.measurable_toBondConfig (hK.preimage (measurable_closeAt B)),
    preimage_inter]
  have hpre : Bridge.toBondConfig ⁻¹' event =
      {ω : PercLib.Percolation.Bond.Config Site | PercLib.Percolation.Bond.cluster ω x = B} := by
    ext ω
    simp only [event, mem_preimage, mem_ofPred_eq, Bridge.cluster_toBondConfig]
  rw [hpre]
  apply PercLib.Percolation.Bond.law_cluster_eq_inter _ x B hx
    ((hK.preimage (measurable_closeAt B)).preimage Bridge.measurable_toBondConfig)
  intro ω ω' ho
  have hout : ω ∩ Auxiliary59.outerEdges B = ω' ∩ Auxiliary59.outerEdges B := by
    ext e
    induction e using Sym2.ind with
    | _ u v =>
      by_cases he : s(u, v) ∈ Auxiliary59.outerEdges B
      · obtain ⟨hu, hv⟩ := Sym2.forall_mem_pair.mp he
        simpa only [mem_inter_iff, he, and_true] using ho _ hu _ hv
      · simp [he]
  simp only [mem_preimage, Auxiliary59.closeAt_toBondConfig, hout]

private theorem clustersOff_eq (ω : Config) (B : Finset Site) (x : Site)
    (hx : cluster ω x = (B : Set Site)) :
    clustersOff B ω = {C : Set Site | C ∈ clusters ω ∧ C ≠ (B : Set Site)} := by
  have hcut (u : Site) (hu : u ∉ B) :
      cluster (closeAt B ω) u = cluster ω u := by
    apply Auxiliary530.cluster_closeAt_eq_of_disjoint
    intro v hv hvB
    have hvx : v ∈ cluster ω x := hx.symm ▸ hvB
    have he := (cluster_eq_of_mem hv).symm.trans (cluster_eq_of_mem hvx)
    apply hu
    change u ∈ (B : Set Site)
    rw [← hx, ← he]
    exact mem_cluster_self _ _
  ext C
  constructor
  · rintro ⟨u, hu, rfl⟩
    rw [hcut u hu]
    refine ⟨⟨u, rfl⟩, fun h => hu ?_⟩
    change u ∈ (B : Set Site)
    exact h ▸ mem_cluster_self ω u
  · rintro ⟨⟨u, rfl⟩, hne⟩
    have hu : u ∉ B := fun h => hne ((cluster_eq_of_mem (hx.symm ▸ h)).trans hx)
    exact ⟨u, hu, (hcut u hu).symm⟩

private theorem seeded_exterior_expectation (L : ℕ) (s t : ℝ≥0)
    (A : Finset Site) (x : Site) (hx : x ∈ A)
    (F : Finset Site → Config → ℝ≥0∞) (hF : ∀ B, Measurable (F B)) :
    let μ := (law L s t).map (seed A)
    let left := fun ω => finLift (fun B => F B (closeAt B ω)) (cluster ω x)
    let right := fun ω => finLift (fun B => ∫⁻ ξ, F B (closeAt B ξ) ∂percolationMeasure L t)
      (cluster ω x)
    Measurable left ∧ Measurable right ∧ (∫⁻ ω, left ω ∂μ) = ∫⁻ ω, right ω ∂μ := by
  classical
  intro μ left right
  let E : Finset Site → Set Config := fun B => {ω | cluster ω x = (B : Set Site)}
  have hE (B : Finset Site) : MeasurableSet (E B) := measurableSet_cluster_eq x B
  have split_lift (w : Finset Site → Config → ℝ≥0∞) :
      (fun ω => finLift (fun B => w B ω) (cluster ω x)) =
        fun ω => ∑' B : Finset Site, (E B).indicator (w B) ω := by
    funext ω
    by_cases hfin : (cluster ω x).Finite
    · rw [← hfin.coe_toFinset, finLift_coe]
      rw [tsum_eq_single hfin.toFinset]
      · simp [E, hfin.coe_toFinset]
      · intro B hB
        exact Set.indicator_of_notMem (fun h : cluster ω x = (B : Set Site) => hB (Finset.coe_inj.mp
          (show (B : Set Site) = ↑hfin.toFinset from h.symm.trans hfin.coe_toFinset.symm))) _
    · simp only [finLift, dite_eq_right hfin]
      rw [tsum_congr (g := fun _ => (0 : ℝ≥0∞))]
      · simp
      · intro B
        exact Set.indicator_of_notMem (fun h : cluster ω x = (B : Set Site) =>
          hfin (h.symm ▸ B.finite_toSet)) _
  have hleft (B : Finset Site) : Measurable (fun ω => F B (closeAt B ω)) :=
    (hF B).comp (measurable_closeAt B)
  refine ⟨?_, ?_, ?_⟩
  · rw [show left = _ from split_lift _]
    exact Measurable.tsum fun B => (hleft B).indicator (hE B)
  · exact (Auxiliary52.meas_finLift _).comp (Bridge.measurable_cluster x)
  · dsimp only [left, right]
    rw [split_lift, split_lift, lintegral_tsum (fun B => ((hleft B).indicator (hE B)).aemeasurable),
      lintegral_tsum (fun B => (measurable_const.indicator (hE B)).aemeasurable)]
    refine tsum_congr fun B => ?_
    rw [lintegral_indicator (hE B), lintegral_indicator (hE B)]
    by_cases hAB : A ⊆ B
    · have hrow := restricted_seed_exterior L s t A B hAB x (hAB hx)
      rw [← lintegral_map (hF B) (measurable_closeAt B)]
      change (∫⁻ ω, F B ω ∂Measure.map (closeAt B) (μ.restrict (E B))) = _
      rw [hrow, lintegral_smul_measure, smul_eq_mul, lintegral_map (hF B) (measurable_closeAt B),
        lintegral_const, Measure.restrict_apply_univ, mul_comm]
    · have hn : μ (E B) = 0 := by
        dsimp only [μ]
        rw [Measure.map_apply (Auxiliary59.measurable_seedConfig A) (hE B)]
        have hem : seed A ⁻¹' E B = ∅ := by
          apply Set.eq_empty_iff_forall_notMem.mpr
          intro q hq
          exact hAB fun y hy => Finset.mem_coe.mp ((show cluster (seed A q) x = (B : Set Site) from hq) ▸
            Auxiliary57.seed_subset_cluster A q.1 q.2 hx hy)
        rw [hem, measure_empty]
      simp [Measure.restrict_eq_zero.mpr hn]

private noncomputable def exteriorPower (L m : ℕ) (B : Finset Site) (ω : Config) : ℝ≥0∞ :=
  ∑' C : clustersOff B ω, ((C : Set Site).encard : ℝ≥0∞) ^ m * mergeRate L B C

private theorem measurable_exteriorPower (L m : ℕ) (B : Finset Site) (hm : m = 1 ∨ m = 2) :
    Measurable (exteriorPower L m B) := by
  rcases hm with rfl | rfl
  · change Measurable (fun ω => ∑' C : clustersOff B ω, (size C.val) ^ 1 * mergeRate L B C)
    simpa only [pow_one] using Auxiliary57.measurable_exterior_first_rate L B
  · exact Auxiliary49.measurable_pair_sum_off L B

private theorem lintegral_exteriorPower (L m : ℕ) (t : ℝ≥0) (B : Finset Site)
    (hm : m = 1 ∨ m = 2) :
    (∫⁻ ω, exteriorPower L m B (closeAt B ω) ∂percolationMeasure L t) = attachMoment L t B m := by
  have hclosed (ω : Config) : exteriorPower L m B (closeAt B ω) = exteriorPower L m B ω :=
    congrArg (fun S : Set (Set Site) => ∑' C : S, ((C : Set Site).encard : ℝ≥0∞) ^ m *
      mergeRate L B C) (Auxiliary49.clustersOff_closeAt B ω)
  simp_rw [hclosed, exteriorPower]
  rcases hm with rfl | rfl
  · simpa only [pow_one] using Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment L t B
  · exact Auxiliary49.lintegral_pair_sum_off_eq_attachMoment L t B

private theorem seeded_finite (L : ℕ) (s t : ℝ≥0)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (x : Site) (hx : x ∈ A) :
    ∀ᵐ q ∂law L s t, ∀ y : Site, (cluster (seed A q) y).Finite := by
  have hfin := Auxiliary1007.lintegral_later_pow_lt_top L ht s A 1 (Or.inl rfl)
  simp only [pow_one, Auxiliary57.later_eq_cluster A _ _ hx] at hfin
  have hz := ae_lt_top ((measurable_size x).comp (Auxiliary59.measurable_seedConfig A)) hfin.ne
  filter_upwards [hz, (Measure.quasiMeasurePreserving_fst (ν := percolationMeasure L (t - s))).ae
    (Auxiliary45.ae_all_clusters_finite ht)] with q hq hq₁ y
  by_cases hxy : cluster (seed A q) y = cluster (seed A q) x
  · rw [hxy]
    exact Set.encard_ne_top_iff.mp (ENat.toENNReal_lt_top.mp hq).ne
  · have hdis (v : Site) (hv : v ∈ cluster (seed A q) y) : v ∉ A := by
      intro hvA
      exact hxy ((cluster_eq_of_mem hv).symm.trans
        (cluster_eq_of_mem (Auxiliary57.seed_subset_cluster A q.1 q.2 hx hvA)))
    rw [← Auxiliary530.cluster_closeAt_eq_of_disjoint hdis, closeAt_seed A A (fun _ h => h) q]
    exact (hq₁ y).subset (fun z hz => isUpperSet_connection y z (Auxiliary1007.closeAt_le A q.1) hz)

private theorem seeded_power_flux (L : ℕ) (hL : 1 ≤ L) (s t : ℝ≥0)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (x : Site) (hx : x ∈ A)
    (p : ℕ) (hp : p = 1 ∨ p = 2) :
    let K := fun q => cluster (seed A q) x
    let F := fun B : Set Site => (size B).toReal ^ p
    let flux := fun q => ∑' C : {C : Set Site // C ∈ clusters (seed A q) ∧ C ≠ K q},
      (mergeRate L (K q) C).toReal * (F (K q ∪ C) - F (K q))
    let rhs := fun q => finLift (fun B => if p = 1 then (attachMoment L t B 1).toReal
      else (2 : ℝ) * B.card * (attachMoment L t B 1).toReal + (attachMoment L t B 2).toReal) (K q)
    Integrable rhs (law L s t) ∧ (∫ q, flux q ∂law L s t) = ∫ q, rhs q ∂law L s t := by
  intro K F flux rhs
  let W := fun B ω => if p = 1 then exteriorPower L 1 B ω
    else (2 : ℝ≥0∞) * B.card * exteriorPower L 1 B ω + exteriorPower L 2 B ω
  have hW (B : Finset Site) : Measurable (W B) := by
    dsimp only [W]
    split_ifs
    · exact measurable_exteriorPower L 1 B (Or.inl rfl)
    · exact (measurable_const.mul (measurable_exteriorPower L 1 B (Or.inl rfl))).add
        (measurable_exteriorPower L 2 B (Or.inr rfl))
  let U := fun B => if p = 1 then attachMoment L t B 1
      else (2 : ℝ≥0∞) * B.card * attachMoment L t B 1 + attachMoment L t B 2
  have hU (B : Finset Site) :
      (∫⁻ ω, W B (closeAt B ω) ∂percolationMeasure L t) = U B := by
    dsimp only [U, W]
    split_ifs
    · exact lintegral_exteriorPower L 1 t B (Or.inl rfl)
    · have hm1 : Measurable (fun ω => exteriorPower L 1 B (closeAt B ω)) :=
        (measurable_exteriorPower L 1 B (Or.inl rfl)).comp (measurable_closeAt B)
      have hm2 : Measurable (fun ω => (2 : ℝ≥0∞) * B.card * exteriorPower L 1 B (closeAt B ω)) :=
        measurable_const.mul hm1
      rw [lintegral_add_left hm2, lintegral_const_mul _ hm1,
        lintegral_exteriorPower L 1 t B (Or.inl rfl), lintegral_exteriorPower L 2 t B (Or.inr rfl)]
  have hmem (B : Finset Site) (j : ℕ) : attachMoment L t B j < ⊤ :=
    (Auxiliary49.attachMoment_le hL t B j).trans_lt (ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top ht j))
  let w := fun q => finLift (fun B => W B (closeAt B (seed A q))) (K q)
  let u := fun q => finLift U (K q)
  have hseed : Measurable (seed A) := Auxiliary59.measurable_seedConfig A
  obtain ⟨hw, hu, he⟩ := seeded_exterior_expectation L s t A x hx W hW
  simp_rw [hU] at hu he
  have hw' : Measurable w := hw.comp hseed
  have hu' : Measurable u := hu.comp hseed
  rw [lintegral_map hw hseed, lintegral_map hu hseed] at he
  have hu_fin : (∫⁻ q, u q ∂law L s t) < ⊤ := by
    have hdom : ∀ q, u q ≤ 2 * volumeMoment L t 1 * size (K q) ^ 2 +
        (volumeMoment L t 1 + volumeMoment L t 2) * size (K q) := by
      intro q
      by_cases hfin : (K q).Finite
      · let B := hfin.toFinset
        have hB : (B : Set Site) = K q := hfin.coe_toFinset
        have hcard : (B.card : ℝ≥0∞) = size (K q) := by
          rw [← hB]
          simp [size, Set.encard_coe_eq_coe_finsetCard]
        dsimp only [u]
        rw [← hB, finLift_coe]
        dsimp only [U]
        split_ifs
        · refine (Auxiliary49.attachMoment_le hL t B 1).trans ?_
          rw [hcard]
          rw [mul_comm (size (K q)) (volumeMoment L t 1)]
          simp only [hB]
          exact (mul_le_mul_left (le_self_add : volumeMoment L t 1 ≤
            volumeMoment L t 1 + volumeMoment L t 2) _).trans le_add_self
        · refine (add_le_add (mul_le_mul_right (Auxiliary49.attachMoment_le hL t B 1) _)
            (Auxiliary49.attachMoment_le hL t B 2)).trans ?_
          rw [hcard]
          calc
            _ = 2 * volumeMoment L t 1 * size (K q) ^ 2 + volumeMoment L t 2 * size (K q) := by ring
            _ ≤ _ := by
              simp only [hB]
              exact add_le_add_right (mul_le_mul_left
                (le_add_self : volumeMoment L t 2 ≤ volumeMoment L t 1 + volumeMoment L t 2) _) _
      · simp [u, finLift, hfin]
    apply (lintegral_mono hdom).trans_lt
    have hm : Measurable (fun q => size (K q)) := (measurable_size x).comp hseed
    have hm₂ : Measurable (fun q => 2 * volumeMoment L t 1 * size (K q) ^ 2) :=
      measurable_const.mul (hm.pow_const 2)
    rw [lintegral_add_left hm₂, lintegral_const_mul _ (hm.pow_const 2), lintegral_const_mul _ hm]
    have later (j : ℕ) (hj : j = 1 ∨ j = 2) :
        (∫⁻ q, size (K q) ^ j ∂law L s t) < ⊤ := by
      simpa only [K, Auxiliary57.later_eq_cluster A _ _ hx] using
        Auxiliary1007.lintegral_later_pow_lt_top L ht s A j hj
    exact ENNReal.add_lt_top.mpr
      ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) (volumeMoment_lt_top ht 1)) (later 2 (Or.inr rfl)),
        ENNReal.mul_lt_top (ENNReal.add_lt_top.mpr ⟨volumeMoment_lt_top ht 1, volumeMoment_lt_top ht 2⟩)
          (by simpa only [pow_one] using later 1 (Or.inl rfl))⟩
  have hrhs : rhs = fun q => (u q).toReal := by
    funext q
    dsimp only [rhs, u]
    by_cases hfin : (K q).Finite
    · let B := hfin.toFinset
      have hB : (B : Set Site) = K q := hfin.coe_toFinset
      rw [← hB, finLift_coe, finLift_coe]
      dsimp only [U]
      split_ifs
      · rfl
      · rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by finiteness) (hmem B 1).ne) (hmem B 2).ne,
          ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast]
    · simp [finLift, hfin, ENNReal.toReal_zero]
  rw [hrhs]
  refine ⟨integrable_toReal_of_lintegral_ne_top hu'.aemeasurable hu_fin.ne, ?_⟩
  have hflux : flux =ᵐ[law L s t] fun q => (w q).toReal := by
    filter_upwards [seeded_finite L s t ht A x hx] with q hq
    let B := (hq x).toFinset
    have hB : (B : Set Site) = K q := (hq x).coe_toFinset
    dsimp only [flux, w]
    rw [← hB, finLift_coe]
    have hcut := clustersOff_eq (seed A q) B x hB.symm
    let I := {C : Set Site // C ∈ clusters (seed A q) ∧ C ≠ (B : Set Site)}
    have hout (m : ℕ) : exteriorPower L m B (closeAt B (seed A q)) =
        ∑' C : I, (size C.val) ^ m * mergeRate L B C := by
      exact congrArg (fun S : Set (Set Site) => ∑' C : S, (size C.val) ^ m * mergeRate L B C)
        ((Auxiliary49.clustersOff_closeAt B (seed A q)).trans hcut)
    simp only [W, hout]
    have hC (C : {C : Set Site // C ∈ clusters (seed A q) ∧ C ≠ (B : Set Site)}) : C.val.Finite := by
      obtain ⟨y, hy⟩ := C.property.1
      rw [← hy]
      exact hq y
    have hsize (C : {C : Set Site // C ∈ clusters (seed A q) ∧ C ≠ (B : Set Site)}) :
        (size ((B : Set Site) ∪ C)).toReal =
          (B.card : ℝ) + (size C.val).toReal := by
      have hdis : Disjoint (B : Set Site) C.val := by
        obtain ⟨y, hy⟩ := C.property.1
        refine Set.disjoint_left.mpr fun v hv hv' => C.property.2 ?_
        have hvx : v ∈ cluster (seed A q) x := by
          change v ∈ K q
          rwa [← hB]
        have hvy : v ∈ cluster (seed A q) y := hy.symm ▸ hv'
        exact hy.symm.trans ((cluster_eq_of_mem hvy).symm.trans
          ((cluster_eq_of_mem hvx).trans hB.symm))
      rw [show size ((B : Set Site) ∪ C) = (B.card : ℝ≥0∞) + size C.val by
        simp [size, Set.encard_union_eq hdis, ENat.toENNReal_add, Set.encard_coe_eq_coe_finsetCard],
        ENNReal.toReal_add (by simp)
          (ENat.toENNReal_lt_top.mpr (lt_top_iff_ne_top.mpr (Set.encard_ne_top_iff.mpr (hC C)))).ne,
        ENNReal.toReal_natCast]
    have hsize_fin (C : I) : size C.val ≠ ⊤ :=
      (ENat.toENNReal_lt_top.mpr (lt_top_iff_ne_top.mpr (Set.encard_ne_top_iff.mpr (hC C)))).ne
    have hsum (k : ℕ) (C : I) : size C.val ^ k * mergeRate L B C.val ≠ ⊤ :=
      ENNReal.mul_ne_top (ENNReal.pow_ne_top (hsize_fin C)) (Auxiliary57.mergeRate_lt_top L B C.val).ne
    have hBsize : (size (B : Set Site)).toReal = (B.card : ℝ) := by
      simp [size, Set.encard_coe_eq_coe_finsetCard]
    rcases hp with rfl | rfl
    · simp only [ite_true]
      rw [ENNReal.tsum_toReal_eq (hsum 1)]
      refine tsum_congr fun C => ?_
      rw [ENNReal.toReal_mul, pow_one]
      simp only [F, pow_one, hsize C, hBsize]
      ring
    · simp only [show (2 : ℕ) ≠ 1 by decide, ite_false]
      rw [← ENNReal.tsum_mul_left, ← tsum_add, ENNReal.tsum_toReal_eq (fun C =>
        ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top (by finiteness) (hsum 1 C), hsum 2 C⟩)]
      refine tsum_congr fun C => ?_
      rw [ENNReal.toReal_add (ENNReal.mul_ne_top (by finiteness) (hsum 1 C)) (hsum 2 C)]
      simp only [F, hsize C, hBsize, ENNReal.toReal_mul, ENNReal.toReal_ofNat,
        ENNReal.toReal_natCast, ENNReal.toReal_pow, pow_one]
      ring
  rw [integral_congr_ae hflux, integral_toReal hw'.aemeasurable (ae_lt_top hw' (he.trans_lt hu_fin).ne),
    integral_toReal hu'.aemeasurable (ae_lt_top hu' hu_fin.ne), he]

private theorem raw_power_integrable {L : ℕ} {s t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) {x : Site} (hx : x ∈ A)
    (p : ℕ) (hp : p = 1 ∨ p = 2) :
    Integrable (fun q => (size (cluster (seed A q) x)).toReal ^ p) (law L s t) := by
  have hmeas : Measurable (fun q => size (cluster (seed A q) x) ^ p) :=
    ((measurable_size x).comp (Auxiliary59.measurable_seedConfig A)).pow_const _
  have hi := Auxiliary1007.lintegral_later_pow_lt_top L ht s A p hp
  simp only [Auxiliary57.later_eq_cluster A _ _ hx] at hi
  exact (integrable_toReal_of_lintegral_ne_top hmeas.aemeasurable hi.ne).congr
    (ae_of_all _ fun q => ENNReal.toReal_pow _ _)

private theorem raw_power_derivative {L : ℕ} (hL : 1 ≤ L) {s t b : ℝ≥0}
    (hst : s ≤ t) (htb : t ≤ b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) {x : Site} (hx : x ∈ A) (p : ℕ) (hp : p = 1 ∨ p = 2) :
    let rhs := fun q => finLift (fun B => if p = 1 then (attachMoment L t B 1).toReal
      else (2 : ℝ) * B.card * (attachMoment L t B 1).toReal +
        (attachMoment L t B 2).toReal) (cluster (seed A q) x)
    HasDerivWithinAt (fun b : ℝ => ∫ q, (size (cluster (seed A q) x)).toReal ^ p
      ∂law L s b.toNNReal) (∫ q, rhs q ∂law L s t) (Ici (s : ℝ)) t := by
  intro rhs
  have hp₁ : 1 ≤ p := by omega
  obtain ⟨C, hscore⟩ := Common.SeededGenerator.seededScore_hasDerivWithinAt_of_inputs.{0}
    (fun V _ _ J o forced _ f β => Common.SeededGenerator.merger_generator_deriv_offset
      (Λ := V) J o forced f β) hL p hp₁ A ⟨x, hx⟩ s (hst.trans htb) hb
  have hF (B : Set Site) : ‖(size B).toReal ^ p‖ ≤ (size B).toReal ^ p :=
    (Real.norm_of_nonneg (by positivity)).le
  have h := (hscore _ hF).1 t hst htb
  have hNN : (t : ℝ).toNNReal = t := NNReal.coe_injective (Real.coe_toNNReal _ t.coe_nonneg)
  simp only [hNN, Auxiliary57.later_eq_cluster A _ _ hx] at h
  have ht := (ENNReal.coe_le_coe.mpr htb).trans_lt hb
  have hf := (seeded_power_flux L hL s t ht A x hx p hp).2
  dsimp only at hf h
  refine h.congr_deriv ?_
  rw [← hf]
  apply integral_congr_ae
  filter_upwards [] with q
  exact congrArg (fun K : Set Site =>
    ∑' C : {C : Set Site // C ∈ clusters (seed A q) ∧ C ≠ K},
      (mergeRate L (cluster (seed A q) x) C.val).toReal *
        ((size (cluster (seed A q) x ∪ C.val)).toReal ^ p -
          (size (cluster (seed A q) x)).toReal ^ p))
    (Auxiliary57.later_eq_cluster A q.1 q.2 hx)

theorem scale_derivative {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) :
    let jac := flowG L β * chiReal L β
    HasDerivWithinAt (fun b => chiReal L b * zetaReal L b ^ n)
      ((chiReal L β * zetaReal L β ^ n) * ((1 + n * (vRate L β + 2)) * jac))
      (Ici 0) β := by
  intro jac
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hg := (flowG_flowV_bounds hL hβ).1
  have hχ := chiReal_pos hb
  have hJ : jac ≠ 0 := (mul_pos hg hχ).ne'
  have hC : HasDerivWithinAt (chiReal L) (chiReal L β * jac) (Ici 0) β := by
    convert Auxiliary2967.chi_deriv_of_pos hg hχ using 1
    dsimp only [jac]
    ring
  have hv := (moment_generator hL hβ).2.2.2.2.1
  have hlog : HasDerivWithinAt (fun b => Real.log (flowV L b)) (vRate L β * jac) (Ici 0) β := by
    convert hv.hasDerivWithinAt using 1
    rw [vRate, timeDeriv_eq _ β.coe_nonneg hb]
    exact div_mul_cancel₀ _ hJ
  have hV : HasDerivWithinAt (flowV L) (flowV L β * (vRate L β * jac)) (Ici 0) β := by
    have hd := hlog.exp
    rw [Real.exp_log (flowV_pos hb)] at hd
    apply hd.congr_of_eventuallyEq_of_mem _ β.coe_nonneg
    have hnear := (ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually (gt_mem_nhds hb)
    filter_upwards [nhdsWithin_le_nhds hnear] with b h
    exact (Real.exp_log (flowV_pos h)).symm
  have hZ : HasDerivWithinAt (zetaReal L) (zetaReal L β * ((vRate L β + 2) * jac)) (Ici 0) β := by
    have hd := hV.mul (hC.fun_pow 2)
    have he : (fun b => flowV L b * chiReal L b ^ 2) =ᶠ[𝓝[Ici 0] (β : ℝ)] zetaReal L := by
      filter_upwards [nhdsWithin_le_nhds (eventually_chiReal_pos hb)] with b h
      exact div_mul_cancel₀ _ (pow_ne_zero _ h.ne')
    apply (hd.congr_of_eventuallyEq_of_mem he.symm β.coe_nonneg).congr_deriv
    simp only [flowV, Nat.cast_ofNat, Nat.reduceSub, pow_one]
    field_simp
  have hpow : HasDerivWithinAt (fun b => zetaReal L b ^ n)
      (zetaReal L β ^ n * (n * ((vRate L β + 2) * jac))) (Ici 0) β := by
    convert hZ.fun_pow n using 1
    cases n with
    | zero => simp
    | succ n => simp only [Nat.succ_sub_one, pow_succ]; ring
  convert hC.mul hpow using 1
  ring

noncomputable abbrev seedU (L : ℕ) (s t : ℝ≥0) (j : ℕ) (A : Finset Site) : ℝ≥0∞ :=
  susceptibility L s / (susceptibility L t * (A.card : ℝ≥0∞) *
    ENNReal.ofReal (zetaReal L t) ^ j) *
      ∫⁻ q, size (Auxiliary52.later A q) ^ (j + 1) ∂law L s t

theorem seedU_zero (L : ℕ) (s t : ℝ≥0) (A : Finset Site) (hA : A.Nonempty) :
    seedU L s t 0 A = seedSpatialMoment L s t 0 A := by
  rw [← Auxiliary52.posOp_one L s t hA]
  simp [seedU, Auxiliary52.posOp, Auxiliary52.mass]

private theorem seedU_toReal {L : ℕ} {s t : ℝ≥0} (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) {x : Site} (hx : x ∈ A) (j : ℕ) (hj : j = 0 ∨ j = 1) :
    (seedU L s t j A).toReal = chiReal L s / (chiReal L t * zetaReal L t ^ j * A.card) *
      ∫ q, (size (cluster (seed A q) x)).toReal ^ (j + 1) ∂law L s t := by
  have hp : j + 1 = 1 ∨ j + 1 = 2 := by omega
  simp only [seedU, Auxiliary52.later, Auxiliary57.later_eq_cluster A _ _ hx]
  rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (by
      exact zero_le_one.trans (Auxiliary2967.zeta_one_at ht)), ← chiReal_coe, ← chiReal_coe, mul_right_comm]
  have hmeas : Measurable (fun q => size (cluster (seed A q) x) ^ (j + 1)) :=
    ((measurable_size x).comp (Auxiliary59.measurable_seedConfig A)).pow_const _
  have hi := Auxiliary1007.lintegral_later_pow_lt_top L ht s A (j + 1) hp
  simp only [Auxiliary57.later_eq_cluster A _ _ hx] at hi
  rw [← integral_toReal hmeas.aemeasurable (ae_lt_top hmeas hi.ne)]
  simp_rw [ENNReal.toReal_pow]

private theorem normalized_seed_power_derivative {L : ℕ} (hL : 1 ≤ L)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) {x : Site} (hx : x ∈ A) (j : ℕ) (hj : j = 0 ∨ j = 1) :
    let rhs := fun q => finLift (fun B => if j = 0 then (attachMoment L t B 1).toReal
      else (2 : ℝ) * B.card * (attachMoment L t B 1).toReal +
        (attachMoment L t B 2).toReal) (cluster (seed A q) x)
    HasDerivWithinAt (fun b : ℝ => (seedU L s b.toNNReal j A).toReal)
      (chiReal L s / (chiReal L t * zetaReal L t ^ j * A.card) * (∫ q, rhs q ∂law L s t) -
        (flowG L t * chiReal L t) * (1 + j * (vRate L t + 2)) * (seedU L s t j A).toReal)
      (Ici (s : ℝ)) t := by
  intro rhs
  obtain ⟨r, htr, hr⟩ := exists_between ht
  lift r to ℝ≥0 using hr.ne_top
  have htr' := ENNReal.coe_lt_coe.mp htr
  have hj' : j + 1 = 1 ∨ j + 1 = 2 := by omega
  have hraw := raw_power_derivative hL hst htr'.le hr A hx (j + 1) hj'
  simp only [Nat.add_eq_right] at hraw
  let a (b : ℝ) := chiReal L b * zetaReal L b ^ j * A.card
  let g := (flowG L t * chiReal L t) * (1 + j * (vRate L t + 2))
  have ha : 0 < a t := mul_pos (mul_pos (Auxiliary2967.chi_pos_at ht)
    (pow_pos (zero_lt_one.trans_le (Auxiliary2967.zeta_one_at ht)) _))
    (by exact_mod_cast Finset.card_pos.mpr ⟨x, hx⟩)
  have hcoef : HasDerivWithinAt (fun b => chiReal L s / a b)
      (-(chiReal L s / a t) * g) (Ici (s : ℝ)) t := by
    have hd := (scale_derivative hL ht j).mul_const (A.card : ℝ)
    refine (((hasDerivWithinAt_const (s := Ici (0 : ℝ)) (t : ℝ) (chiReal L s)).div hd ha.ne').mono
      (show Ici (s : ℝ) ⊆ Ici (0 : ℝ) from fun _ hb => s.coe_nonneg.trans hb)).congr_deriv ?_
    change (0 * a t - chiReal L s *
      ((chiReal L t * zetaReal L t ^ j) * ((1 + j * (vRate L t + 2)) *
        (flowG L t * chiReal L t)) * A.card)) / (a t) ^ 2 = -(chiReal L s / a t) * g
    rw [show (chiReal L t * zetaReal L t ^ j) * ((1 + j * (vRate L t + 2)) *
        (flowG L t * chiReal L t)) * A.card = a t * g by dsimp [a, g]; ring]
    field_simp [ha.ne']
    ring
  have heq (c : ℝ≥0) (hc : (c : ℝ≥0∞) < criticalIntensity L) :
      (seedU L s c j A).toReal = chiReal L s / a c * ∫ q,
        (size (cluster (seed A q) x)).toReal ^ (j + 1) ∂law L s c :=
    seedU_toReal hc A hx j hj
  refine ((hcoef.mul hraw).congr_of_eventuallyEq_of_mem ?_
    (show (t : ℝ) ∈ Ici (s : ℝ) by exact_mod_cast hst)).congr_deriv ?_
  · filter_upwards [nhdsWithin_le_nhds (gt_mem_nhds (show (t : ℝ) < r by exact_mod_cast htr')),
      self_mem_nhdsWithin] with b hbr hbs
    have hb₀ : 0 ≤ b := s.coe_nonneg.trans hbs
    have hbr' : b.toNNReal ≤ r := by exact_mod_cast (Real.coe_toNNReal b hb₀).trans_le hbr.le
    change (seedU L s b.toNNReal j A).toReal = chiReal L s / a b *
      ∫ q, (size (cluster (seed A q) x)).toReal ^ (j + 1) ∂law L s b.toNNReal
    simpa only [Real.coe_toNNReal _ hb₀] using heq b.toNNReal ((ENNReal.coe_le_coe.mpr hbr').trans_lt hr)
  · have hNN : (t : ℝ).toNNReal = t := NNReal.coe_injective (Real.coe_toNNReal _ t.coe_nonneg)
    simp only [hNN, heq t ht]
    dsimp only [a, g, rhs]
    ring

noncomputable abbrev seedP (L : ℕ) (s t : ℝ≥0) (A : Finset Site) (F : Set Site → ℝ) : ℝ :=
  (chiReal L s / (chiReal L t * A.card)) *
    ∫ q, (size (Auxiliary52.later A q)).toReal * F (Auxiliary52.later A q) ∂law L s t

noncomputable abbrev seedErr (L : ℕ) (t : ℝ≥0) (j : ℕ) : Set Site → ℝ :=
  finLift (fun B => if j = 0 then attachRate L t 1 B - 1 else
    attachRate L t 2 B - 1 + 2 * normalizedVolume L t (B : Set Site) * (attachRate L t 1 B - 1))

private theorem seed_error_integral {L : ℕ} (hL : 1 ≤ L)
    (s t : ℝ≥0) (ht : (t : ℝ≥0∞) < criticalIntensity L) (A : Finset Site)
    {x : Site} (hx : x ∈ A) (j : ℕ) (hj : j = 0 ∨ j = 1) :
    let err := seedErr L t j
    let p := seedP L s t A err
    let jac := flowG L t * chiReal L t
    let r1 := fun q : Sample => (size (cluster (seed A q) x)).toReal
    let rhs := fun q => finLift (fun B => if j = 0 then (attachMoment L t B 1).toReal
      else (2 : ℝ) * B.card * (attachMoment L t B 1).toReal +
        (attachMoment L t B 2).toReal) (cluster (seed A q) x)
    Integrable (fun q => r1 q * err (cluster (seed A q) x)) (law L s t) ∧
    p = chiReal L s / (chiReal L t * A.card) *
      ((∫ q, rhs q ∂law L s t) / (jac * zetaReal L t ^ j) - (∫ q, r1 q ∂law L s t) -
        (if j = 0 then 0 else (2 / zetaReal L t) * ∫ q, r1 q ^ 2 ∂law L s t)) := by
  intro err p jac r1 rhs
  have hp : j + 1 = 1 ∨ j + 1 = 2 := by omega
  have hχ := Auxiliary2967.chi_pos_at ht
  have hζ := zero_lt_one.trans_le (Auxiliary2967.zeta_one_at ht)
  have hG := (flowG_flowV_bounds hL ht).1
  have hrhs : Integrable rhs (law L s t) := by
    simpa only [rhs, Nat.add_eq_right] using (seeded_power_flux L hL s t ht A x hx (j + 1) hp).1
  have hr1 : Integrable r1 (law L s t) := by
    simpa only [r1, pow_one] using raw_power_integrable ht A hx 1 (Or.inl rfl)
  have hr2 : Integrable (fun q => r1 q ^ 2) (law L s t) :=
    raw_power_integrable ht A hx 2 (Or.inr rfl)
  have hpoint : (fun q => r1 q * err (cluster (seed A q) x)) =ᵐ[law L s t]
      fun q => rhs q / (jac * zetaReal L t ^ j) - r1 q -
        (if j = 0 then 0 else (2 / zetaReal L t) * r1 q ^ 2) := by
    filter_upwards [seeded_finite L s t ht A x hx] with q hq
    let B := (hq x).toFinset
    have hB : (B : Set Site) = cluster (seed A q) x := (hq x).coe_toFinset
    have hBne : B.Nonempty := ⟨x, by change x ∈ (B : Set Site); rw [hB]; exact mem_cluster_self _ _⟩
    have hbc : (0 : ℝ) < B.card := by exact_mod_cast hBne.card_pos
    dsimp only [err, r1, rhs, seedErr, jac]
    rw [← hB, finLift_coe, finLift_coe]
    simp only [size, normalizedVolume, attachRate, volumeMoment_one, volumeMoment_two,
      volumeSecondMoment_toReal_eq ht, ← chiReal_coe, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast]
    rcases hj with rfl | rfl
    · norm_num; field_simp
    · norm_num; field_simp; ring
  have hi : Integrable (fun q => r1 q * err (cluster (seed A q) x)) (law L s t) :=
    (((hrhs.div_const _).sub hr1).sub (by
      split_ifs
      · exact integrable_zero _ _ _
      · exact hr2.const_mul _)).congr hpoint.symm
  have hp_eq : p = chiReal L s / (chiReal L t * A.card) *
      ((∫ q, rhs q ∂law L s t) / (jac * zetaReal L t ^ j) - (∫ q, r1 q ∂law L s t) -
        (if j = 0 then 0 else (2 / zetaReal L t) * ∫ q, r1 q ^ 2 ∂law L s t)) := by
    dsimp only [p, seedP]
    simp_rw [Auxiliary52.later, Auxiliary57.later_eq_cluster A _ _ hx]
    rw [integral_congr_ae hpoint]
    let S := fun q => rhs q / (jac * zetaReal L t ^ j) - r1 q
    let U := fun q => if j = 0 then 0 else (2 / zetaReal L t) * r1 q ^ 2
    have hs : Integrable S (law L s t) := (hrhs.div_const _).sub hr1
    have hu : Integrable U (law L s t) := by
      by_cases h : j = 0
      · simp [U, h]
      · simpa only [U, h, ite_false] using hr2.const_mul (2 / zetaReal L t)
    change _ * (∫ q, S q - U q ∂law L s t) = _
    rw [integral_sub hs hu]
    have hs' : (∫ q, S q ∂law L s t) = (∫ q, rhs q ∂law L s t) /
        (jac * zetaReal L t ^ j) - (∫ q, r1 q ∂law L s t) :=
      (integral_sub (hrhs.div_const _) hr1).trans (congrArg (· - _) (integral_div _ _))
    rw [hs']
    by_cases h : j = 0 <;> simp only [U, h, ite_true, ite_false, integral_zero, integral_const_mul]
  exact ⟨hi, hp_eq⟩

theorem seed_volume_derivative {L : ℕ} (hL : 1 ≤ L)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (hA : A.Nonempty) (j : ℕ) (hj : j = 0 ∨ j = 1) :
    let err := seedErr L t j
    let p := seedP L s t A err
    let jac := flowG L t * chiReal L t
    seedU L s t j A < ⊤ ∧
    Integrable (fun q => (size (Auxiliary52.later A q)).toReal * err (Auxiliary52.later A q)) (law L s t) ∧
    HasDerivWithinAt (fun b : ℝ => (seedU L s b.toNNReal j A).toReal)
      (jac * (if j = 0 then p else (seedSpatialMoment L s t 0 A).toReal +
        p - (1 + vRate L t) * (seedU L s t j A).toReal)) (Ici (s : ℝ)) t := by
  intro err p jac
  obtain ⟨x, hx⟩ := hA
  have hA : A.Nonempty := ⟨x, hx⟩
  have hp : j + 1 = 1 ∨ j + 1 = 2 := by omega
  have hχ := Auxiliary2967.chi_pos_at ht
  have hζ := zero_lt_one.trans_le (Auxiliary2967.zeta_one_at ht)
  have hG := (flowG_flowV_bounds hL ht).1
  have hJ : 0 < jac := mul_pos hG hχ
  let r1 := fun q : Sample => (size (cluster (seed A q) x)).toReal
  let rhs := fun q => finLift (fun B => if j = 0 then (attachMoment L t B 1).toReal
      else (2 : ℝ) * B.card * (attachMoment L t B 1).toReal +
        (attachMoment L t B 2).toReal) (cluster (seed A q) x)
  let Aj := chiReal L s / (chiReal L t * zetaReal L t ^ j * A.card)
  have hraw := normalized_seed_power_derivative hL hst ht A hx j hj
  have ⟨hi, hp_eq⟩ := seed_error_integral hL s t ht A hx j hj
  have hpeak := Auxiliary1007.lintegral_later_pow_lt_top L ht s A (j + 1) hp
  have hχzero : susceptibility L t ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L t)).ne'
  have hzeta : ENNReal.ofReal (zetaReal L t) ≠ 0 := (ENNReal.ofReal_pos.mpr hζ).ne'
  have hcardE : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
  have hfirst : susceptibility L s / (susceptibility L t * (A.card : ℝ≥0∞) *
      ENNReal.ofReal (zetaReal L t) ^ j) < ⊤ :=
    ENNReal.div_lt_top (susceptibility_lt_top ((ENNReal.coe_le_coe.mpr hst).trans_lt ht)).ne
      (mul_ne_zero (mul_ne_zero hχzero hcardE) (pow_ne_zero _ hzeta))
  refine ⟨ENNReal.mul_lt_top hfirst hpeak, ?_, ?_⟩
  · simpa only [Auxiliary52.later, Auxiliary57.later_eq_cluster A _ _ hx, r1] using hi
  have hcard : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  refine hraw.congr_deriv ?_
  change Aj * (∫ q, rhs q ∂law L s t) -
      jac * (1 + (j : ℝ) * (vRate L t + 2)) * (seedU L s t j A).toReal =
    jac * (if j = 0 then p else (seedSpatialMoment L s t 0 A).toReal +
      p - (1 + vRate L t) * (seedU L s t j A).toReal)
  rw [show p = _ from hp_eq, ← seedU_zero L s t A hA, seedU_toReal (s := s) ht A hx j hj]
  rcases hj with rfl | rfl
  · simp only [rhs, jac, Aj, pow_zero, pow_one, Nat.cast_zero, zero_add, ite_true, sub_zero, mul_one]
    field_simp [hχ.ne', hG.ne', hcard.ne']
    ring
  · rw [seedU_toReal (s := s) ht A hx 0 (Or.inl rfl)]
    simp only [rhs, jac, Aj, pow_one, Nat.one_add, Nat.cast_one, one_mul, ite_false,
      show (1 : ℕ) ≠ 0 by decide]
    field_simp [hχ.ne', hG.ne', hcard.ne', hζ.ne']
    ring

/-- Integrability of a bounded right derivative on a compact interval. -/
theorem right_derivative_integrable {a b : ℝ} (hab : a ≤ b) (F J : ℝ → ℝ)
    (hd : ∀ x ∈ Ioo a b, HasDerivWithinAt F (J x) (Ioi x) x)
    (C : ℝ) (hC : ∀ x ∈ Ioo a b, ‖J x‖ ≤ C) :
    IntervalIntegrable J volume a b := by
  rw [intervalIntegrable_iff_integrableOn_Ioo_of_le hab]
  have he : J =ᵐ[volume.restrict (Ioo a b)] fun x => derivWithin F (Ioi x) x := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with x hx
    exact (hd x hx).derivWithin (uniqueDiffWithinAt_Ioi x) |>.symm
  have hm : AEStronglyMeasurable J (volume.restrict (Ioo a b)) :=
    (measurable_derivWithin_Ioi F).aestronglyMeasurable.congr he.symm
  exact (integrable_const C).mono' hm ((ae_restrict_mem measurableSet_Ioo).mono hC)

/-- The normalized first seeded volume has the attachment-rate derivative and its integrated form. -/
theorem terminal_derivative (L : ℕ) (hL : 1 ≤ L) (s t : ℝ≥0) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) :
    let seedLaw := law L
    let later := Auxiliary52.later
    let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
    let P := fun b c f A => seedP L b c A f
    let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 1 A - 1)
    ∀ A : Finset Site, A.Nonempty →
      Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal * err t (later A q)) (seedLaw s t) ∧
      HasDerivWithinAt (fun b : ℝ => D s b.toNNReal A)
        (flowG L t * chiReal L t * P s t (err t) A) (Ici (s : ℝ)) t ∧
      let J := fun b : ℝ => flowG L b * chiReal L b * P s b.toNNReal (err b.toNNReal) A
      IntervalIntegrable J volume (s : ℝ) (t : ℝ) ∧
      D s t A - 1 = ∫ b in (s : ℝ)..(t : ℝ), J b := by
  intro seedLaw later D P err A hA
  obtain ⟨x, hx⟩ := hA
  have hA : A.Nonempty := ⟨x, hx⟩
  let f := fun b : ℝ => D s b.toNNReal A
  let J := fun b : ℝ => flowG L b * chiReal L b * P s b.toNNReal (err b.toNNReal) A
  have hco (b : ℝ) (hb : b ∈ Icc (s : ℝ) t) : (b.toNNReal : ℝ) = b :=
    Real.coe_toNNReal _ (s.coe_nonneg.trans hb.1)
  have hsub (b : ℝ) (hb : b ∈ Icc (s : ℝ) t) : (b.toNNReal : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (by exact_mod_cast (hco b hb).trans_le hb.2)).trans_lt ht
  have hder (b : ℝ) (hb : b ∈ Icc (s : ℝ) t) : HasDerivWithinAt f (J b) (Ici (s : ℝ)) b := by
    have h := (seed_volume_derivative hL (by exact_mod_cast hb.1.trans (hco b hb).ge) (hsub b hb)
      A hA 0 (Or.inl rfl)).2.2
    simp only [seedErr, ite_true, seedU_zero L s _ A hA] at h
    simpa only [f, J, D, P, later, err, seedLaw, seedP, Auxiliary52.later, Auxiliary52.mass, hco b hb] using h
  have hright (b : ℝ) (hb : b ∈ Ioo (s : ℝ) t) : HasDerivWithinAt f (J b) (Ioi b) b :=
    (hder b (Ioo_subset_Icc_self hb)).mono (fun y hy => hb.1.le.trans hy.le)
  have hc : ContinuousOn f (Icc (s : ℝ) t) := fun b hb =>
    (hder b hb).continuousWithinAt.mono Icc_subset_Ici_self
  obtain ⟨C, hC⟩ := (isCompact_Icc.bddAbove_image hc.norm)
  have hJbound (b : ℝ) (hb : b ∈ Ioo (s : ℝ) t) : ‖J b‖ ≤ 2 * chiReal L t * max C 0 := by
    have hb' := Ioo_subset_Icc_self hb
    let c := b.toNNReal
    have hsc : s ≤ c := by exact_mod_cast hb'.1.trans (hco b hb').ge
    have hct : c ≤ t := by exact_mod_cast (hco b hb').trans_le hb'.2
    have hχ := Auxiliary2967.chi_pos_at (hsub b hb')
    have hχs := Auxiliary2967.chi_pos_at ((ENNReal.coe_le_coe.mpr hsc).trans_lt (hsub b hb'))
    have hG := flowG_flowV_bounds hL (hsub b hb')
    have hDb : ‖f b‖ ≤ max C 0 := (hC (mem_image_of_mem _ hb')).trans (le_max_left _ _)
    have he : |P s c (err c) A| ≤ ((flowG L c)⁻¹ + 1) * f b := by
      have hp (B : Set Site) : |err c B| ≤ (flowG L c)⁻¹ + 1 := by
        dsimp only [err]
        unfold finLift
        split_ifs with hfin
        · have hb := Auxiliary49.finLift_attachRate_one_bounds hL (hsub b hb') hG.1 B
          unfold finLift at hb
          rw [dite_eq_left hfin] at hb
          exact abs_le.mpr ⟨by linarith [inv_nonneg.mpr hG.1.le], by linarith⟩
        · exact (abs_zero : |(0 : ℝ)| = 0).le.trans
            (add_nonneg (inv_nonneg.mpr hG.1.le) zero_le_one)
      have hl (q : Sample) : later A q = cluster (seed A q) x :=
        Auxiliary57.later_eq_cluster A q.1 q.2 hx
      have hmass : f b = chiReal L s / (chiReal L c * A.card) *
          ∫ q, ((later A q).encard : ℝ≥0∞).toReal ∂seedLaw s c := by
        simp_rw [hl]
        dsimp only [f, D, seedLaw, c]
        simpa only [size, seedU_zero L s b.toNNReal A hA, pow_zero, mul_one,
          Nat.zero_add, pow_one, seed, law] using
          seedU_toReal (s := s) (hsub b hb') A hx 0 (Or.inl rfl)
      have hmi : Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal) (seedLaw s c) := by
        simp_rw [hl]
        dsimp only [seedLaw, c]
        simpa only [pow_one, seed, law, size] using
          raw_power_integrable (s := s) (hsub b hb') A hx 1 (Or.inl rfl)
      have hbint := norm_integral_le_of_norm_le
        (f := fun q => ((later A q).encard : ℝ≥0∞).toReal * err c (later A q))
        (hmi.mul_const ((flowG L c)⁻¹ + 1)) (ae_of_all (seedLaw s c) fun q => by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg ENNReal.toReal_nonneg]
          exact mul_le_mul_of_nonneg_left (hp _) ENNReal.toReal_nonneg)
      dsimp only [P, seedP]
      rw [abs_mul, abs_of_nonneg (by positivity), hmass]
      rw [Real.norm_eq_abs, integral_mul_const] at hbint
      exact (mul_le_mul_of_nonneg_left hbint (by positivity)).trans_eq (by ring)
    have hχle := Auxiliary2967.chi_mono_at hct ht
    have hGpos : 0 < flowG L c := hG.1
    have hn : 0 ≤ f b := ENNReal.toReal_nonneg
    rw [Real.norm_of_nonneg hn] at hDb
    change ‖flowG L b * chiReal L b * P s c (err c) A‖ ≤ _
    have hj : flowG L b * chiReal L b = flowG L c * chiReal L c := by rw [hco b hb']
    rw [hj, Real.norm_eq_abs, abs_mul, abs_of_nonneg (mul_nonneg hGpos.le hχ.le)]
    calc
      _ ≤ (flowG L c * chiReal L c) * (((flowG L c)⁻¹ + 1) * f b) := by gcongr
      _ = (1 + flowG L c) * chiReal L c * f b := by field_simp
      _ ≤ _ := by
        rw [mul_assoc, mul_assoc]
        exact mul_le_mul (by linarith [hG.2.1]) (mul_le_mul hχle hDb hn (Auxiliary2967.chi_pos_at ht).le)
          (mul_nonneg hχ.le hn) (by norm_num)
  have hJ := right_derivative_integrable (by exact_mod_cast hst) f J hright _ hJbound
  have hdiag : D s s A = 1 := by
    have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
    dsimp only [D]
    rw [Auxiliary57.seedSpatialMoment_zero_eq_exterior L s s A hA]
    simp only [tsub_self, NNReal.coe_zero, zero_mul, neg_zero, Real.exp_zero, sub_self,
      ENNReal.ofReal_zero, mul_zero, tsum_zero, lintegral_zero, add_zero]
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast,
      ← chiReal_coe]
    field_simp [ne_of_gt (Auxiliary2967.chi_pos_at hs), (show (A.card : ℝ) ≠ 0 by exact_mod_cast hA.card_pos.ne')]
  have hNN (b : ℝ≥0) : (b : ℝ).toNNReal = b :=
    NNReal.coe_injective (Real.coe_toNNReal _ b.coe_nonneg)
  have hAt := seed_volume_derivative hL hst ht A hA 0 (Or.inl rfl)
  refine ⟨hAt.2.1, ?_, hJ, ?_⟩
  · simpa only [f, J, hNN] using hder (t : ℝ) ⟨by exact_mod_cast hst, le_rfl⟩
  · rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (by exact_mod_cast hst) hc hright hJ]
    simp only [f, hNN, hdiag]

end Auxiliary1038
end Z6
end
