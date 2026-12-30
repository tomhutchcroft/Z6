module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Common.SeededScoreAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.Rerooting
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux
import Z6.Proofs.ShellSeedGrowthLowerBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Seeded merger flux for squared volume -/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary1188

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

/-- Positive exterior expression for the squared volume increment. -/
private noncomputable def exteriorSq (L : ℕ) (B : Finset Site) (ω : Config) : ℝ≥0∞ :=
  2 * B.card * (∑' C : clustersOff B ω, size C.val * mergeRate L B C) +
    ∑' C : clustersOff B ω, size C.val ^ 2 * mergeRate L B C

private theorem measurable_exteriorSq (L : ℕ) (B : Finset Site) :
    Measurable (exteriorSq L B) :=
  (measurable_const.mul (Auxiliary57.measurable_exterior_first_rate L B)).add
    (Auxiliary49.measurable_pair_sum_off L B)

private noncomputable def gainSq (L : ℕ) (t : ℝ≥0) (B : Finset Site) : ℝ≥0∞ :=
  2 * B.card * attachMoment L t B 1 + attachMoment L t B 2

private theorem lintegral_exteriorSq (L : ℕ) (t : ℝ≥0) (B : Finset Site) :
    (∫⁻ ω, exteriorSq L B (closeAt B ω) ∂percolationMeasure L t) =
      gainSq L t B := by
  have he (ω : Config) : exteriorSq L B (closeAt B ω) = exteriorSq L B ω :=
    congrArg (fun S : Set (Set Site) =>
      2 * (B.card : ℝ≥0∞) * (∑' C : S, size C.val * mergeRate L B C) +
        ∑' C : S, size C.val ^ 2 * mergeRate L B C) (Auxiliary49.clustersOff_closeAt B ω)
  simp_rw [he, exteriorSq, size, gainSq]
  have hm := Auxiliary57.measurable_exterior_first_rate L B
  rw [lintegral_add_right _ (Auxiliary49.measurable_pair_sum_off L B), lintegral_const_mul _ hm,
    Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment, Auxiliary49.lintegral_pair_sum_off_eq_attachMoment]

private theorem flux_pointwise (L : ℕ) (ω : Config) (x : Site) (B : Finset Site)
    (hx : cluster ω x = (B : Set Site)) (hf : ∀ y, (cluster ω y).Finite) :
    (∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ (B : Set Site)},
      (mergeRate L B C).toReal * ((size ((B : Set Site) ∪ C)).toReal ^ 2 -
        (size (B : Set Site)).toReal ^ 2)) = (exteriorSq L B (closeAt B ω)).toReal := by
  let I := {C : Set Site // C ∈ clusters ω ∧ C ≠ (B : Set Site)}
  have hcut := clustersOff_eq ω B x hx
  have hsize (C : I) : size C.val ≠ ⊤ := by
    obtain ⟨y, hy⟩ := C.property.1
    rw [← hy]
    exact (ENat.toENNReal_lt_top.mpr (lt_top_iff_ne_top.mpr
      (Set.encard_ne_top_iff.mpr (hf y)))).ne
  have hfirst (C : I) : 2 * (B.card : ℝ≥0∞) * (size C.val * mergeRate L B C) ≠ ⊤ :=
    ENNReal.mul_ne_top (by finiteness)
      (ENNReal.mul_ne_top (hsize C) (Auxiliary57.mergeRate_lt_top L B C.val).ne)
  have hsecond (C : I) : size C.val ^ 2 * mergeRate L B C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.pow_ne_top (hsize C)) (Auxiliary57.mergeRate_lt_top L B C.val).ne
  rw [exteriorSq, Auxiliary49.clustersOff_closeAt, hcut, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine Eq.trans ?_ (ENNReal.tsum_toReal_eq (fun C =>
    ENNReal.add_ne_top.mpr ⟨hfirst C, hsecond C⟩)).symm
  refine tsum_congr fun C => ?_
  have ho : C.val ∈ clustersOff B ω := by rw [hcut]; exact C.property
  have hd := (Auxiliary57.clustersOff_disjoint_seed B ω ho).symm
  have hcard : size (B : Set Site) = B.card := by simp [size, Set.encard_coe_eq_coe_finsetCard]
  have hu : size ((B : Set Site) ∪ C) = (B.card : ℝ≥0∞) + size C.val := by
    simp [size, Set.encard_union_eq hd, ENat.toENNReal_add, Set.encard_coe_eq_coe_finsetCard]
  rw [hu, hcard, ENNReal.toReal_add (by simp) (hsize C), ENNReal.toReal_add (hfirst C) (hsecond C)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_natCast, ENNReal.toReal_pow]
  ring

private theorem gainSq_integral_lt_top {L : ℕ} (hL : 1 ≤ L) (s : ℝ≥0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (x : Site) (hx : x ∈ A) :
    (∫⁻ q, finLift (gainSq L t) (cluster (seed A q) x) ∂law L s t) < ⊤ := by
  let K := fun q => cluster (seed A q) x
  have hdom (q : Sample) : finLift (gainSq L t) (K q) ≤
      2 * volumeMoment L t 1 * size (K q) ^ 2 + volumeMoment L t 2 * size (K q) := by
    by_cases hf : (K q).Finite
    · rw [← hf.coe_toFinset, finLift_coe, gainSq]
      refine (add_le_add (mul_le_mul_right (Auxiliary49.attachMoment_le hL t hf.toFinset 1) _)
        (Auxiliary49.attachMoment_le hL t hf.toFinset 2)).trans_eq ?_
      simp only [size, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      ring
    · simp [finLift, hf]
  apply (lintegral_mono hdom).trans_lt
  have hm : Measurable (fun q => size (K q)) :=
    (measurable_size x).comp (Auxiliary59.measurable_seedConfig A)
  have hm₂ : Measurable (fun q => 2 * volumeMoment L t 1 * size (K q) ^ 2) :=
    measurable_const.mul (hm.pow_const 2)
  rw [lintegral_add_left hm₂, lintegral_const_mul _ (hm.pow_const 2), lintegral_const_mul _ hm]
  have later (j : ℕ) (hj : j = 1 ∨ j = 2) :
      (∫⁻ q, size (K q) ^ j ∂law L s t) < ⊤ := by
    simpa only [K, Auxiliary57.later_eq_cluster A _ _ hx] using
      Auxiliary1007.lintegral_later_pow_lt_top L ht s A j hj
  exact ENNReal.add_lt_top.mpr
    ⟨ENNReal.mul_lt_top (ENNReal.mul_lt_top (by norm_num) (volumeMoment_lt_top ht 1))
      (later 2 (Or.inr rfl)), ENNReal.mul_lt_top (volumeMoment_lt_top ht 2)
        (by simpa only [pow_one] using later 1 (Or.inl rfl))⟩

/-- Raw squared-volume flux under the seeded law. -/
private theorem raw_flux {L : ℕ} (hL : 1 ≤ L) (s : ℝ≥0) {t : ℝ≥0}
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (x : Site) (hx : x ∈ A) :
    let K := fun q => cluster (seed A q) x
    let flux := fun q => ∑' C : {C : Set Site // C ∈ clusters (seed A q) ∧ C ≠ K q},
      (mergeRate L (K q) C).toReal * ((size (K q ∪ C)).toReal ^ 2 - (size (K q)).toReal ^ 2)
    let u := fun q => finLift (gainSq L t) (K q)
    Integrable (fun q => (u q).toReal) (law L s t) ∧
      (∫ q, flux q ∂law L s t) = ∫ q, (u q).toReal ∂law L s t := by
  intro K flux u
  let w := fun q => finLift (fun B => exteriorSq L B (closeAt B (seed A q))) (K q)
  have hseed : Measurable (seed A) := Auxiliary59.measurable_seedConfig A
  obtain ⟨hw, hu, he⟩ := seeded_exterior_expectation L s t A x hx
    (exteriorSq L) (measurable_exteriorSq L)
  simp_rw [lintegral_exteriorSq] at hu he
  have hw' : Measurable w := hw.comp hseed
  have hu' : Measurable u := hu.comp hseed
  rw [lintegral_map hw hseed, lintegral_map hu hseed] at he
  have hu_fin := gainSq_integral_lt_top hL s ht A x hx
  refine ⟨integrable_toReal_of_lintegral_ne_top hu'.aemeasurable hu_fin.ne, ?_⟩
  have hflux : flux =ᵐ[law L s t] fun q => (w q).toReal := by
    filter_upwards [seeded_finite L s t ht A x hx] with q hq
    have hB : ((hq x).toFinset : Set Site) = K q := (hq x).coe_toFinset
    dsimp only [flux, w]
    rw [← hB, finLift_coe]
    exact flux_pointwise L (seed A q) x _ hB.symm hq
  rw [integral_congr_ae hflux, integral_toReal hw'.aemeasurable (ae_lt_top hw' (he.trans_lt hu_fin).ne),
    integral_toReal hu'.aemeasurable (ae_lt_top hu' hu_fin.ne), he]

/-- The two attachment moments give the normalized expression with a common factor Gχ. -/
private theorem normalize_gain {L : ℕ} (hL : 1 ≤ L) {c : ℝ≥0}
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (K : Set Site) (hK : K.Nonempty) :
    (finLift (gainSq L c) K).toReal = flowG L c * chiReal L c *
      ((size K).toReal * (2 * (size K).toReal * finLift (attachRate L c 1) K +
        zetaReal L c * finLift (attachRate L c 2) K)) := by
  by_cases hf : K.Finite
  · let B := hf.toFinset
    have hB : (B : Set Site) = K := hf.coe_toFinset
    have hb : B.Nonempty := Finset.coe_nonempty.mp (hB.symm ▸ hK)
    have hcard : (0 : ℝ) < B.card := by exact_mod_cast hb.card_pos
    have hG := Auxiliary243.flowG_pos hL hc
    have hχ : 0 < chiReal L c := chiReal_pos (by simpa using hc)
    have hζ : 0 < zetaReal L c := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hc))
    have hmem (j : ℕ) : attachMoment L c B j < ⊤ :=
      (Auxiliary49.attachMoment_le hL c B j).trans_lt
        (ENNReal.mul_lt_top (by simp) (volumeMoment_lt_top hc j))
    rw [← hB, finLift_coe, finLift_coe, finLift_coe, gainSq,
      ENNReal.toReal_add (ENNReal.mul_ne_top (by finiteness) (hmem 1).ne) (hmem 2).ne]
    simp only [size, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_mul,
      ENNReal.toReal_ofNat, ENNReal.toReal_natCast, attachRate, volumeMoment_one, volumeMoment_two,
      volumeSecondMoment_toReal_eq hc, ← chiReal_coe]
    field_simp
  · simp [finLift, hf]

end Auxiliary1188

namespace StoppedSingleFutureVolumeMarkEvolution

/-- The seeded generator on the squared volume, expressed through both attachment rates. -/
theorem seed_flux_sq_eq {L : ℕ} (hL : 1 ≤ L) {βs c : ℝ≥0} (hsc : βs ≤ c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) :
    let Site := Fin 6 → ℤ
    let seedLaw := fun (b c : ℝ≥0) =>
      (percolationMeasure L c).prod (percolationMeasure L (c - b))
    let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
    let F := fun B : Set Site => ((B.encard : ℝ≥0∞)).toReal
    let g := fun K : Set Site => F K *
      (2 * F K * finLift (attachRate L c 1) K + zetaReal L c * finLift (attachRate L c 2) K)
    Integrable (fun q => g (later A q)) (seedLaw βs c) ∧
    (∫ q, ∑' B : {B : Set Site // B ∈ clusters (seedConfig A q.1 q.2) ∧ B ≠ later A q},
        (mergeRate L (later A q) B).toReal * (F (later A q ∪ B) ^ 2 - F (later A q) ^ 2)
      ∂seedLaw βs c) =
      flowG L c * chiReal L c * ∫ q, g (later A q) ∂seedLaw βs c := by
  -- The exterior argument works for every residual intensity, including zero.
  have _ := hsc
  intro Site seedLaw later F g
  obtain ⟨x, hx⟩ := hA
  have hl : later A = fun q => cluster (Auxiliary924.seed A q) x :=
    funext fun q => Auxiliary57.later_eq_cluster A q.1 q.2 hx
  have hJ : flowG L c * chiReal L c ≠ 0 :=
    (mul_pos (Auxiliary243.flowG_pos hL hc) (chiReal_pos (by simpa using hc))).ne'
  have hgain : (fun q => (finLift (Auxiliary1188.gainSq L c) (cluster (Auxiliary924.seed A q) x)).toReal) =
      fun q => flowG L c * chiReal L c * g (later A q) := by
    rw [hl]
    exact funext fun q => Auxiliary1188.normalize_gain hL hc _ ⟨x, mem_cluster_self (Auxiliary924.seed A q) x⟩
  obtain ⟨hi, he⟩ := Auxiliary1188.raw_flux hL βs hc A x hx
  dsimp only at hi he
  rw [hgain] at hi he
  constructor
  · simpa only [inv_mul_cancel_left₀ hJ] using hi.const_mul (flowG L c * chiReal L c)⁻¹
  · rw [integral_const_mul] at he
    rw [hl] at he ⊢
    exact he

end StoppedSingleFutureVolumeMarkEvolution

end Z6
