module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Common.SeededScoreAux
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # The conditional volume flux at the terminal intensity -/

public section

open MeasureTheory Set
open scoped ENNReal NNReal BigOperators

namespace Z6
namespace Auxiliary1186

open Auxiliary2965 (Site Config size)
open Auxiliary924 (Sample law seed)

private def fiber (A : Finset Site) (a : Site) (K : Finset Site) : Set Sample :=
  {q | cluster (seed A q) a = (K : Set Site)}

private theorem measurableSet_fiber (A : Finset Site) (a : Site) (K : Finset Site) :
    MeasurableSet (fiber A a K) :=
  ((Bridge.measurable_cluster a).comp (Auxiliary59.measurable_seedConfig A))
    (measurableSet_singleton _)

private theorem exterior_seed {A K : Finset Site} (hAK : A ⊆ K) (q : Sample) :
    closeAt K (seed A q) = closeAt K q.1 := by
  apply Auxiliary59.closeAt_eq_of_agree_exterior
  intro e he
  have ht : ¬ ∃ v ∈ A, v ∈ e.1 := by
    rintro ⟨v, hvA, hve⟩
    exact he v hve (hAK hvA)
  simp [seed, seedConfig, ht]

private theorem profile_cluster_indep (p : Sym2 Site → unitInterval) (K : Finset Site)
    (a : Site) (ha : a ∈ K) {E : Set Config} (hE : MeasurableSet E) :
    let ν := (PercLib.Percolation.Bond.law p).map Bridge.toBondConfig
    let H := {ω : Config | cluster ω a = (K : Set Site)}
    ν (H ∩ closeAt K ⁻¹' E) = ν H * ν (closeAt K ⁻¹' E) := by
  intro ν H
  let B := Bridge.toBondConfig ⁻¹' (closeAt K ⁻¹' E)
  have hB : MeasurableSet B :=
    (hE.preimage (measurable_closeAt K)).preimage Bridge.measurable_toBondConfig
  have hdet (ω ω' : PercLib.Percolation.Bond.Config Site)
      (h : ∀ u ∉ K, ∀ v ∉ K, (s(u, v) ∈ ω ↔ s(u, v) ∈ ω')) :
      ω ∈ B ↔ ω' ∈ B := by
    change closeAt K (Bridge.toBondConfig ω) ∈ E ↔
      closeAt K (Bridge.toBondConfig ω') ∈ E
    have heq : closeAt K (Bridge.toBondConfig ω) = closeAt K (Bridge.toBondConfig ω') := by
      apply Auxiliary59.closeAt_eq_of_agree_exterior
      rintro ⟨e, he⟩ ho
      induction e using Sym2.ind with
      | _ u v =>
        apply Bool.eq_iff_iff.mpr
        simpa only [Bridge.toBondConfig_apply] using
          h u (ho u (Sym2.mem_mk_left ..)) v (ho v (Sym2.mem_mk_right ..))
    rw [heq]
  have hH : MeasurableSet H := (Bridge.measurable_cluster a) (measurableSet_singleton _)
  have hpre : Bridge.toBondConfig ⁻¹' H =
      {ω : PercLib.Percolation.Bond.Config Site | PercLib.Percolation.Bond.cluster ω a = K} := by
    ext ω
    simp only [H, Set.mem_preimage, Set.mem_ofPred_eq, Bridge.cluster_toBondConfig]
  have hE' := hE.preimage (measurable_closeAt K)
  dsimp only [ν]
  rw [Measure.map_apply Bridge.measurable_toBondConfig (hH.inter hE'),
    Measure.map_apply Bridge.measurable_toBondConfig hH,
    Measure.map_apply Bridge.measurable_toBondConfig hE', Set.preimage_inter, hpre]
  exact PercLib.Percolation.Bond.law_cluster_eq_inter p a K ha hB hdet

private theorem seeded_exterior_map (L : ℕ) (b c : ℝ≥0) (A K : Finset Site)
    (a : Site) (ha : a ∈ A) :
    ((law L b c).restrict (fiber A a K)).map (closeAt K ∘ Prod.fst) =
      law L b c (fiber A a K) • (percolationMeasure L c).map (closeAt K) := by
  by_cases hAK : A ⊆ K
  · let μ := law L b c
    let f : Sample → Config := closeAt K ∘ seed A
    have hf : Measurable f := (measurable_closeAt K).comp (Auxiliary59.measurable_seedConfig A)
    have hfp : f = closeAt K ∘ Prod.fst := funext (exterior_seed hAK)
    have hindep (E : Set Config) (hE : MeasurableSet E) :
        μ (fiber A a K ∩ f ⁻¹' E) = μ (fiber A a K) * μ (f ⁻¹' E) := by
      let H : Set Config := {ω | cluster ω a = (K : Set Site)}
      have hmH : MeasurableSet H := (Bridge.measurable_cluster a) (measurableSet_singleton _)
      have hs := Auxiliary59.measurable_seedConfig A
      have hE' := hE.preimage (measurable_closeAt K)
      change μ ((seed A) ⁻¹' H ∩ (seed A) ⁻¹' (closeAt K ⁻¹' E)) =
        μ ((seed A) ⁻¹' H) * μ ((seed A) ⁻¹' (closeAt K ⁻¹' E))
      rw [← Set.preimage_inter, ← Measure.map_apply hs (hmH.inter hE'),
        ← Measure.map_apply hs hmH, ← Measure.map_apply hs hE']
      rw [Auxiliary924.seed_map]
      exact profile_cluster_indep (Auxiliary924.profile L A b c) K a (hAK ha) hE
    have h := Auxiliary59.map_restrict_of_indep μ (fiber A a K) f hf hindep
    have hmap : μ.map (closeAt K ∘ Prod.fst) = (percolationMeasure L c).map (closeAt K) := by
      rw [← Measure.map_map (measurable_closeAt K) measurable_fst]
      rw [show μ.map Prod.fst = percolationMeasure L c from measurePreserving_fst.map_eq]
    simpa only [hfp, hmap] using h
  · have hEmpty : fiber A a K = ∅ := by
      ext q
      simp only [fiber, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      intro h
      apply hAK
      intro x hx
      have hsub := Auxiliary59.seed_subset_cluster A q.1 q.2 ha
      rw [show seedConfig A q.1 q.2 = seed A q from rfl, h] at hsub
      exact hsub hx
    simp [hEmpty]

private theorem lintegral_seed_size_lt_top {L : ℕ} (hL : 1 ≤ L) {b c : ℝ≥0}
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) {a : Site} (ha : a ∈ A) :
    (∫⁻ q, size (cluster (seed A q) a) ∂law L b c) < ⊤ := by
  have h := Auxiliary57.lintegral_later_mark_eq_exterior L b c A (fun _ => 1)
  simp only [ENNReal.tsum_set_one, Auxiliary57.later_eq_cluster A _ _ ha,
    Finset.sum_const, nsmul_eq_mul, mul_one] at h
  change (∫⁻ q, size (cluster (seed A q) a) ∂law L b c) = _ at h
  rw [h]
  refine ENNReal.add_lt_top.mpr ⟨ENNReal.natCast_lt_top _, ?_⟩
  simpa only [mul_comm] using Auxiliary57.exterior_total_lt_top (b := b) hL hc A

private theorem closeAt_preserves_cluster (U : Finset Site) (ω : Config) (y : Site)
    (hU : ∀ v ∈ cluster ω y, v ∉ U) : cluster (closeAt U ω) y = cluster ω y := by
  apply Set.Subset.antisymm (cluster_mono (Auxiliary13.closeAt_le U ω) y)
  intro z hz
  change Relation.ReflTransGen _ y z at hz ⊢
  induction hz with
  | refl => exact Relation.ReflTransGen.refl
  | @tail a b hpath hedge ih =>
    obtain ⟨hab, hopen⟩ := hedge
    have ha := hU a hpath
    have hb := hU b (Relation.ReflTransGen.tail hpath ⟨hab, hopen⟩)
    exact Relation.ReflTransGen.tail ih ⟨hab, by
      rwa [Auxiliary57.closeAt_exterior U ω ha hb hab]⟩

private theorem other_clusters_eq_clustersOff (ω : Config) (a : Site) (K : Finset Site)
    (hK : cluster ω a = (K : Set Site)) :
    {B : Set Site | B ∈ clusters ω ∧ B ≠ (K : Set Site)} = clustersOff K ω := by
  have hdisj {x : Site} (hx : x ∉ K) : ∀ v ∈ cluster ω x, v ∉ K := by
    intro v hv hvK
    have hv' : v ∈ cluster ω a := hK.symm ▸ (Finset.mem_coe.mpr hvK)
    have heq : cluster ω x = cluster ω a :=
      (cluster_eq_of_mem hv).symm.trans (cluster_eq_of_mem hv')
    apply hx
    have hself := mem_cluster_self ω x
    rwa [heq, hK] at hself
  ext B
  constructor
  · rintro ⟨⟨x, rfl⟩, hne⟩
    have hx : x ∉ K := by
      intro hx
      exact hne ((cluster_eq_of_mem (hK.symm ▸ Finset.mem_coe.mpr hx)).trans hK)
    exact ⟨x, hx, (closeAt_preserves_cluster K ω x (hdisj hx)).symm⟩
  · rintro ⟨x, hx, rfl⟩
    rw [closeAt_preserves_cluster K ω x (hdisj hx)]
    refine ⟨⟨x, rfl⟩, fun h => hx ?_⟩
    have hself := mem_cluster_self ω x
    rwa [h] at hself

private noncomputable def flux (L : ℕ) (A : Finset Site) (a : Site) (q : Sample) : ℝ≥0∞ :=
  ∑' K : Finset Site, (fiber A a K).indicator (fun q =>
    ∑' B : clustersOff K q.1, size B.1 * mergeRate L (K : Set Site) B) q

private noncomputable def moment (L : ℕ) (c : ℝ≥0) (A : Finset Site) (a : Site)
    (q : Sample) : ℝ≥0∞ :=
  ∑' K : Finset Site, (fiber A a K).indicator (fun _ => attachMoment L c K 1) q

private theorem measurable_flux (L : ℕ) (A : Finset Site) (a : Site) :
    Measurable (flux L A a) :=
  Measurable.tsum fun K =>
    ((Auxiliary57.measurable_exterior_first_rate L K).comp measurable_fst).indicator (measurableSet_fiber A a K)

private theorem measurable_moment (L : ℕ) (c : ℝ≥0) (A : Finset Site) (a : Site) :
    Measurable (moment L c A a) :=
  Measurable.tsum fun K => measurable_const.indicator (measurableSet_fiber A a K)

private theorem tsum_fiber_eq {A : Finset Site} {a : Site} {K : Finset Site} {q : Sample}
    (hK : cluster (seed A q) a = (K : Set Site)) (f : Finset Site → Sample → ℝ≥0∞) :
    (∑' V : Finset Site, (fiber A a V).indicator (f V) q) = f K q := by
  classical
  rw [tsum_eq_single K, Set.indicator_of_mem (show q ∈ fiber A a K from hK)]
  intro V hVK
  apply Set.indicator_of_notMem
  intro hV
  exact hVK (Finset.coe_injective ((show cluster (seed A q) a = (V : Set Site) from hV).symm.trans hK))

private theorem lintegral_flux_eq (L : ℕ) (b c : ℝ≥0) (A : Finset Site) {a : Site}
    (ha : a ∈ A) :
    (∫⁻ q, flux L A a q ∂law L b c) = ∫⁻ q, moment L c A a q ∂law L b c := by
  let μ := law L b c
  let R (K : Finset Site) (ω : Config) : ℝ≥0∞ :=
    ∑' B : clustersOff K ω, size B.1 * mergeRate L (K : Set Site) B
  have hR (K : Finset Site) : Measurable (R K) := Auxiliary57.measurable_exterior_first_rate L K
  have hflux (K : Finset Site) :
      Measurable (fun q : Sample => (fiber A a K).indicator (fun q => R K q.1) q) :=
    ((hR K).comp measurable_fst).indicator (measurableSet_fiber A a K)
  change (∫⁻ q, ∑' K : Finset Site, (fiber A a K).indicator (fun q => R K q.1) q ∂μ) =
    ∫⁻ q, ∑' K : Finset Site, (fiber A a K).indicator (fun _ => attachMoment L c K 1) q ∂μ
  rw [lintegral_tsum (fun K => (hflux K).aemeasurable),
    lintegral_tsum (fun K => (measurable_const.indicator
      (measurableSet_fiber A a K)).aemeasurable)]
  apply tsum_congr
  intro K
  rw [lintegral_indicator (measurableSet_fiber A a K),
    lintegral_indicator_const (measurableSet_fiber A a K)]
  let S := fiber A a K
  have hClose (ω : Config) : R K (closeAt K ω) = R K ω := by
    dsimp only [R]
    rw [Auxiliary49.clustersOff_closeAt K ω]
  have hf := (measurable_closeAt K).comp (measurable_fst : Measurable (Prod.fst : Sample → Config))
  calc
    (∫⁻ q in S, R K q.1 ∂μ) =
        ∫⁻ q in S, R K ((closeAt K ∘ Prod.fst) q) ∂μ := by
      exact lintegral_congr fun q => (hClose q.1).symm
    _ = ∫⁻ ω, R K ω ∂(μ.restrict S).map (closeAt K ∘ Prod.fst) :=
      (lintegral_map (hR K) hf).symm
    _ = μ S * attachMoment L c K 1 := by
      rw [seeded_exterior_map L b c A K a ha, lintegral_smul_measure,
        lintegral_map (hR K) (measurable_closeAt K)]
      simp only [hClose, smul_eq_mul]
      exact congrArg (μ S * ·) (Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment L c K)
    _ = attachMoment L c K 1 * μ S := mul_comm ..

private theorem flux_toReal_on_fiber {L : ℕ} {A K : Finset Site} {a : Site} {q : Sample}
    (ha : a ∈ A) (hK : cluster (seed A q) a = (K : Set Site))
    (hfinite : ∀ x, (cluster q.1 x).Finite) :
    (flux L A a q).toReal =
      ∑' B : {B : Set Site // B ∈ clusters (seed A q) ∧ B ≠ cluster (seed A q) a},
        (mergeRate L (cluster (seed A q) a) B).toReal *
          ((size (cluster (seed A q) a ∪ B)).toReal - (size (cluster (seed A q) a)).toReal) := by
  have hAK : A ⊆ K := by
    intro x hx
    have hsub : (A : Set Site) ⊆ cluster (seed A q) a := Auxiliary59.seed_subset_cluster A q.1 q.2 ha
    rw [hK] at hsub
    exact hsub hx
  have hout : clustersOff K (seed A q) = clustersOff K q.1 := by
    rw [← Auxiliary49.clustersOff_closeAt K (seed A q), exterior_seed hAK, Auxiliary49.clustersOff_closeAt]
  let e : {B : Set Site // B ∈ clusters (seed A q) ∧ B ≠ cluster (seed A q) a} ≃
      clustersOff K q.1 :=
    Equiv.subtypeEquivRight (fun B => by
      rw [hK, ← hout, ← other_clusters_eq_clustersOff (seed A q) a K hK]
      rfl)
  have hsize (B : clustersOff K q.1) : size B.1 ≠ ⊤ := by
    obtain ⟨x, _, hBx⟩ := B.2
    have hBfin := (hfinite x).subset (cluster_mono (Auxiliary13.closeAt_le K q.1) x)
    rw [hBx]
    intro htop
    exact (Set.encard_ne_top_iff.mpr hBfin)
      (by simpa only [size, ENat.toENNReal_eq_top] using htop)
  have hKsize : size (K : Set Site) ≠ ⊤ := by
    simp [size]
  calc
    (flux L A a q).toReal =
        (∑' B : clustersOff K q.1, size B.1 * mergeRate L (K : Set Site) B).toReal := by
      rw [flux, tsum_fiber_eq hK]
    _ = ∑' B : clustersOff K q.1, (size B.1 * mergeRate L (K : Set Site) B).toReal :=
      ENNReal.tsum_toReal_eq (fun B =>
        ENNReal.mul_ne_top (hsize B) (Auxiliary57.mergeRate_lt_top L K B).ne)
    _ = ∑' B : {B : Set Site // B ∈ clusters (seed A q) ∧ B ≠ cluster (seed A q) a},
          (size B.1 * mergeRate L (K : Set Site) B).toReal := (e.tsum_eq _).symm
    _ = _ := by
      apply tsum_congr
      intro B
      have hdisj : Disjoint (K : Set Site) B.1 :=
        (Auxiliary57.clustersOff_disjoint_seed K q.1 (e B).2).symm
      have hunion : size ((K : Set Site) ∪ B.1) = size (K : Set Site) + size B.1 := by
        simp only [size, Set.encard_union_eq hdisj, ENat.toENNReal_add]
      rw [congrArg (fun T : Set Site => (mergeRate L T B.1).toReal *
        ((size (T ∪ B.1)).toReal - (size T).toReal)) hK]
      have hBsize : size B.1 ≠ ⊤ := hsize (e B)
      rw [hunion, ENNReal.toReal_add hKsize hBsize, add_sub_cancel_left,
        ENNReal.toReal_mul, mul_comm]

private theorem normalized_moment_on_fiber {L : ℕ} (hL : 1 ≤ L) {c : ℝ≥0}
    (hc : (c : ℝ≥0∞) < criticalIntensity L)
    {A K : Finset Site} {a : Site} {q : Sample}
    (hK : cluster (seed A q) a = (K : Set Site)) :
    (moment L c A a q).toReal = (flowG L c * chiReal L c) *
      ((size (cluster (seed A q) a)).toReal *
        finLift (attachRate L c 1) (cluster (seed A q) a)) := by
  have ha : a ∈ K := by
    have h := mem_cluster_self (seed A q) a
    rwa [hK] at h
  have hcard : (0 : ℝ) < K.card := by
    exact_mod_cast Finset.card_pos.mpr (show K.Nonempty from ⟨a, ha⟩)
  have hG := Auxiliary243.flowG_pos hL hc
  have hχ : 0 < chiReal L c := chiReal_pos (by simpa using hc)
  rw [moment, tsum_fiber_eq hK, hK, finLift_coe, attachRate, volumeMoment_one, ← chiReal_coe]
  simp only [size, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  field_simp

end Auxiliary1186

namespace FutureVolumeTerminalDerivative

open Auxiliary2965 (Site Config size)
open Auxiliary924 (Sample law seed)
open Auxiliary1186

/-- Under the seeded terminal law, the conditional volume flux is the first attachment moment, written
in the normalization of the terminal derivative. -/
theorem seed_flux_eq {L : ℕ} (hL : 1 ≤ L) {βs c : ℝ≥0} (hsc : βs ≤ c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (A : Finset (Fin 6 → ℤ)) (hA : A.Nonempty) :
    let Site := Fin 6 → ℤ
    let seedLaw := fun (b c : ℝ≥0) =>
      (percolationMeasure L c).prod (percolationMeasure L (c - b))
    let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
      ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
    let F := fun B : Set Site => ((B.encard : ℝ≥0∞)).toReal
    Integrable (fun q => F (later A q) * finLift (attachRate L c 1) (later A q)) (seedLaw βs c) ∧
    (∫ q, ∑' B : {B : Set Site // B ∈ clusters (seedConfig A q.1 q.2) ∧ B ≠ later A q},
        (mergeRate L (later A q) B).toReal * (F (later A q ∪ B) - F (later A q))
      ∂seedLaw βs c) =
      flowG L c * chiReal L c *
        ∫ q, F (later A q) * finLift (attachRate L c 1) (later A q) ∂seedLaw βs c := by
  -- Conditioning also applies to the truncated residual intensity.
  have _ := hsc
  obtain ⟨a, ha⟩ := hA
  dsimp only
  let μ := law L βs c
  let later (q : Sample) := ⋃ x ∈ A, cluster (seed A q) x
  let C (q : Sample) := cluster (seed A q) a
  let D := flowG L c * chiReal L c
  let f (M : Sample → Set Site) (q : Sample) :=
    (size (M q)).toReal * finLift (attachRate L c 1) (M q)
  let g (M : Sample → Set Site) (q : Sample) :=
    ∑' B : {B : Set Site // B ∈ clusters (seed A q) ∧ B ≠ M q},
      (mergeRate L (M q) B).toReal * ((size (M q ∪ B)).toReal - (size (M q)).toReal)
  change Integrable (f later) μ ∧ (∫ q, g later q ∂μ) = D * ∫ q, f later q ∂μ
  rw [show later = C from funext fun q => Auxiliary57.later_eq_cluster A q.1 q.2 ha]
  have hSize := lintegral_seed_size_lt_top (b := βs) hL hc A ha
  have hMeasSize : Measurable (fun q => size (C q)) :=
    (Auxiliary2965.measurable_size a).comp (Auxiliary59.measurable_seedConfig A)
  have hFiber : ∀ᵐ q ∂μ, ∃ K : Finset Site, C q = (K : Set Site) := by
    filter_upwards [ae_lt_top hMeasSize hSize.ne] with q hq
    have hfin : (C q).Finite := by
      rw [← Set.encard_ne_top_iff]
      intro htop
      simp [size, htop] at hq
    exact ⟨hfin.toFinset, hfin.coe_toFinset.symm⟩
  have hMoment : (∫⁻ q, moment L c A a q ∂μ) < ⊤ := by
    calc
      _ ≤ ∫⁻ q, susceptibility L c * size (C q) ∂μ := by
        apply lintegral_mono_ae
        filter_upwards [hFiber] with q ⟨K, hK⟩
        rw [moment, tsum_fiber_eq hK, hK]
        simpa only [size, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, mul_comm] using
          Auxiliary49.attachMoment_one_le hL c K
      _ < ⊤ := by
        rw [lintegral_const_mul _ hMeasSize]
        exact ENNReal.mul_lt_top (susceptibility_lt_top hc) hSize
  have hFlux : (∫⁻ q, flux L A a q ∂μ) < ⊤ := by
    rw [lintegral_flux_eq L βs c A ha]
    exact hMoment
  have hExterior := (Measure.quasiMeasurePreserving_fst
    (ν := percolationMeasure L (c - βs))).ae (Auxiliary2965.ae_finite_clusters hc)
  have hg : g C =ᵐ[μ] fun q => (flux L A a q).toReal := by
    filter_upwards [hFiber, hExterior] with q ⟨K, hK⟩ hext
    exact (flux_toReal_on_fiber ha hK hext).symm
  have hf : (fun q => (moment L c A a q).toReal) =ᵐ[μ] fun q => D * f C q := by
    filter_upwards [hFiber] with q ⟨K, hK⟩
    exact normalized_moment_on_fiber hL hc hK
  have hD : D ≠ 0 := mul_ne_zero (Auxiliary243.flowG_pos hL hc).ne'
    (chiReal_pos (by simpa using hc)).ne'
  have hi := integrable_toReal_of_lintegral_ne_top
    (measurable_moment L c A a).aemeasurable hMoment.ne
  refine ⟨(hi.const_mul D⁻¹).congr ?_, ?_⟩
  · filter_upwards [hf] with q hq
    change D⁻¹ * (moment L c A a q).toReal = f C q
    rw [hq, ← mul_assoc, inv_mul_cancel₀ hD, one_mul]
  calc
    (∫ q, g C q ∂μ) = ∫ q, (flux L A a q).toReal ∂μ := integral_congr_ae hg
    _ = (∫⁻ q, flux L A a q ∂μ).toReal :=
      integral_toReal (measurable_flux L A a).aemeasurable (ae_lt_top (measurable_flux L A a) hFlux.ne)
    _ = (∫⁻ q, moment L c A a q ∂μ).toReal := by rw [lintegral_flux_eq L βs c A ha]
    _ = ∫ q, (moment L c A a q).toReal ∂μ :=
      (integral_toReal (measurable_moment L c A a).aemeasurable
        (ae_lt_top (measurable_moment L c A a) hMoment.ne)).symm
    _ = D * ∫ q, f C q ∂μ := by
      rw [← integral_const_mul]
      exact integral_congr_ae hf

end FutureVolumeTerminalDerivative
end Z6

end
