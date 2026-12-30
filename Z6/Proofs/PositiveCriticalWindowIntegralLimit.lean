module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import all Z6.Proofs.GaussianSquareScaledIseTreeMomentTransforms
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-!
# Removing the volume bias in a positive critical window

We adjoin the moving parameters to the biased law, test away from a null mass boundary, then
disintegrate the proposed limit over the Gaussian-square mass.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

namespace Z6
namespace Auxiliary793

abbrev E := EuclideanSpace ℝ (Fin 6)
abbrev M := FiniteMeasure E
abbrev U := ProbabilityMeasure E

/-- Portmanteau for a bounded test with a null discontinuity set. -/
private lemma test_limit {X : Type} [MeasurableSpace X] [TopologicalSpace X]
    [OpensMeasurableSpace X] [HasOuterApproxClosed X]
    {Q : ProbabilityMeasure X} {q : ℕ → ProbabilityMeasure X}
    (hq : Tendsto q atTop (𝓝 Q)) {f : X → ℝ} (hm : Measurable f)
    (hc : ∀ᵐ x ∂(Q : Measure X), ContinuousAt f x)
    {C : ℝ} (hC : 0 ≤ C) (hb : ∀ x, |f x| ≤ C) :
    Tendsto (fun n => ∫ x, f x ∂(q n : Measure X)) atTop (𝓝 (∫ x, f x ∂(Q : Measure X))) := by
  have ht : Tendsto (fun n => (q n).map f) atTop (𝓝 (Q.map f)) := by
    apply tendsto_of_forall_isOpen_le_liminf_nat'
    intro G hG
    simp only [ProbabilityMeasure.toMeasure_map, Measure.map_apply hm hG.measurableSet]
    refine le_trans ?_ ((ProbabilityMeasure.le_liminf_measure_open_of_tendsto hq
      (isOpen_interior (s := f ⁻¹' G))).trans ?_)
    · apply measure_mono_ae
      filter_upwards [hc] with x hx
      exact fun h => mem_interior_iff_mem_nhds.mpr (hx (hG.mem_nhds h))
    · exact liminf_le_liminf (Eventually.of_forall fun _ => measure_mono interior_subset)
  let g := BoundedContinuousFunction.ofNormedAddCommGroup (fun x : ℝ => max (-C) (min x C))
    (by fun_prop) C (fun x => by
      rw [Real.norm_eq_abs, abs_le]
      exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩)
  have hg (μ : ProbabilityMeasure X) :
      (∫ y, g y ∂(μ.map f : Measure ℝ)) = ∫ x, f x ∂(μ : Measure X) := by
    rw [ProbabilityMeasure.toMeasure_map, integral_map hm.aemeasurable
      g.continuous.aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with x
    change max (-C) (min (f x) C) = f x
    rw [min_eq_left (abs_le.mp (hb x)).2, max_eq_right (abs_le.mp (hb x)).1]
  simpa only [hg] using ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp ht g

private lemma mass_dilate (a : ℝ) (m : M) :
    (m.map (fun x => a • x)).mass = m.mass := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_map,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ]

private lemma continuous_dilate :
    Continuous fun p : ℝ × M => p.2.map (fun x => p.1 • x) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases h : p.2 = 0
  · have hz : (p.2.map (fun x => p.1 • x)) = 0 := by
      rw [← FiniteMeasure.mass_zero_iff, mass_dilate, h, FiniteMeasure.zero_mass]
    rw [ContinuousAt, hz]
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    simp only [mass_dilate]
    have hm : Tendsto (fun i : ℝ × M => i.2.mass) (𝓝 p) (𝓝 p.2.mass) :=
      (FiniteMeasure.continuous_mass.comp continuous_snd).tendsto p
    rw [h, FiniteMeasure.zero_mass] at hm
    exact hm
  have he (v : ℝ × M) : v.2.map (fun x => v.1 • x) =
      v.2.mass • (v.2.normalize.map (fun x => v.1 • x)).toFiniteMeasure := by
    conv => lhs; arg 1; rw [v.2.self_eq_mass_smul_normalize]
    rw [FiniteMeasure.map_smul _ (by fun_prop)]
    rfl
  simp_rw [he]
  have hn := FiniteMeasure.tendsto_normalize_of_tendsto (continuous_snd.tendsto p) h
  have ht := (ProbabilityMeasure.continuous_map_of_continuous_uncurry
    (f := fun (a : ℝ) (x : E) => a • x) (by unfold Function.uncurry; fun_prop)).tendsto
    (p.1, p.2.normalize) |>.comp ((continuous_fst.tendsto p).prodMk_nhds hn)
  exact ((FiniteMeasure.continuous_mass.comp continuous_snd).tendsto p).smul
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).mp ht)

private lemma continuous_mass : Continuous fun m : M => (m.mass : ℝ) :=
  NNReal.continuous_coe.comp FiniteMeasure.continuous_mass

/-- The three coordinates are the mass cutoff, volume multiplier and dilation. -/
abbrev T := ℝ × ℝ × ℝ

noncomputable def test (F : M →ᵇ ℝ) (t : T) (m : M) :=
  (m.mass : ℝ)⁻¹ * F (t.2.1.toNNReal • m.map (fun x => t.2.2 • x))

noncomputable def cut (F : M →ᵇ ℝ) (t : T) (m : M) :=
  if t.1 ≤ (m.mass : ℝ) then test F t m else 0

private lemma cut_measurable (F : M →ᵇ ℝ) (t : T) : Measurable (cut F t) := by
  have hd : Continuous fun m : M => m.map (fun x => t.2.2 • x) :=
    continuous_dilate.comp (continuous_const.prodMk continuous_id)
  exact Measurable.ite (measurableSet_le measurable_const continuous_mass.measurable)
    (continuous_mass.measurable.inv.mul (F.continuous.comp
      ((continuous_const (y := t.2.1.toNNReal)).smul hd)).measurable) measurable_const

private lemma cut_bound (F : M →ᵇ ℝ) {t : T} (ht : 0 < t.1) (m : M) :
    |cut F t m| ≤ t.1⁻¹ * ‖F‖ := by
  unfold cut test
  split_ifs with h
  · rw [abs_mul, abs_inv, abs_of_nonneg m.mass.coe_nonneg]
    exact mul_le_mul (inv_anti₀ ht h) (F.norm_coe_le_norm _)
        (abs_nonneg _) (by positivity)
  · rw [abs_zero]
    positivity

private lemma cut_limit {q : ℕ → ProbabilityMeasure M} {Q : ProbabilityMeasure M}
    (hq : Tendsto q atTop (𝓝 Q)) {t : T} {v : ℕ → T} (ht : 0 < t.1)
    (hv : Tendsto v atTop (𝓝 t)) (hnull : ∀ᵐ m ∂(Q : Measure M), t.1 ≠ (m.mass : ℝ))
    (F : M →ᵇ ℝ) :
    Tendsto (fun n => ∫ m in {m : M | (v n).1 ≤ (m.mass : ℝ)},
        test F (v n) m ∂(q n : Measure M)) atTop
      (𝓝 (∫ m, cut F t m ∂(Q : Measure M))) := by
  let d := t.1 / 2
  have hd : 0 < d := half_pos ht
  let g := fun p : T × M => (max d (p.2.mass : ℝ))⁻¹ *
    F (p.1.2.1.toNNReal • p.2.map (fun x => p.1.2.2 • x))
  let S := {p : T × M | p.1.1 ≤ (p.2.mass : ℝ)}
  have hmass : Continuous fun p : T × M => (p.2.mass : ℝ) := continuous_mass.comp continuous_snd
  have hpar : Continuous fun p : T × M => p.1.1 := by fun_prop
  have hg : Continuous g := by
    have hmap : Continuous fun p : T × M => p.2.map (fun x => p.1.2.2 • x) :=
      continuous_dilate.comp ((continuous_fst.snd.snd).prodMk continuous_snd)
    exact ((continuous_const.max hmass).inv₀ fun p => (hd.trans_le (le_max_left _ _)).ne').mul
      (F.continuous.comp ((Real.lipschitzWith_toNNReal.continuous.comp continuous_fst.snd.fst).smul hmap))
  have hS : MeasurableSet S := measurableSet_le hpar.measurable hmass.measurable
  have ha (u : T) (μ : ProbabilityMeasure M) :
      ((diracProba u).prod μ : Measure (T × M)) = (μ : Measure M).map (Prod.mk u) :=
    Measure.dirac_prod u
  have hc : ∀ᵐ p ∂((diracProba t).prod Q : Measure (T × M)), ContinuousAt (S.indicator g) p := by
    have hn : ∀ᵐ p ∂((diracProba t).prod Q : Measure (T × M)), p.1.1 ≠ (p.2.mass : ℝ) := by
      rw [ha]
      apply (ae_map_iff measurable_prodMk_left.aemeasurable
        (p := fun p : T × M => p.1.1 ≠ (p.2.mass : ℝ))
        (measurableSet_eq_fun hpar.measurable hmass.measurable).compl).mpr
      exact hnull
    filter_upwards [hn] with p hp
    rcases lt_or_gt_of_ne hp with h | h
    · apply hg.continuousAt.congr_of_eventuallyEq
      filter_upwards [hpar.continuousAt.eventually_lt hmass.continuousAt h] with y hy
      exact Set.indicator_of_mem (show y ∈ S from hy.le) g
    · apply (continuousAt_const (y := (0 : ℝ))).congr_of_eventuallyEq
      filter_upwards [hmass.continuousAt.eventually_lt hpar.continuousAt h] with y hy
      exact Set.indicator_of_notMem (show y ∉ S from not_le.mpr hy) g
  have hb (p : T × M) : |S.indicator g p| ≤ d⁻¹ * ‖F‖ := by
    by_cases h : p ∈ S
    · rw [Set.indicator_of_mem h]
      unfold g
      rw [abs_mul, abs_inv, abs_of_pos (hd.trans_le (le_max_left _ _))]
      exact mul_le_mul (inv_anti₀ hd (le_max_left _ _)) (F.norm_coe_le_norm _)
        (abs_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem h, abs_zero]
      positivity
  have hl := (ProbabilityMeasure.continuous_prod.tendsto (diracProba t, Q)).comp
    (((continuous_diracProba.tendsto t).comp hv).prodMk_nhds hq)
  have H := test_limit hl (hg.measurable.indicator hS) hc (by positivity) hb
  have he (u : T) (hu : d ≤ u.1) (μ : ProbabilityMeasure M) :
      (∫ p, S.indicator g p ∂((diracProba u).prod μ : Measure (T × M))) =
        ∫ m, cut F u m ∂(μ : Measure M) := by
    rw [ha, integral_map measurable_prodMk_left.aemeasurable
      (hg.measurable.indicator hS).aestronglyMeasurable]
    apply integral_congr_ae
    filter_upwards with m
    simp only [Set.indicator, S, Set.mem_ofPred_eq, g, cut, test]
    split_ifs with h
    · rw [max_eq_right (hu.trans h)]
    · rfl
  rw [he t (half_le_self ht.le)] at H
  apply H.congr'
  filter_upwards [hv.fst_nhds.eventually (lt_mem_nhds (half_lt_self ht))] with n hn
  change (∫ p, S.indicator g p ∂((diracProba (v n)).prod (q n) : Measure (T × M))) = _
  rw [he _ hn.le, ← integral_indicator
    (measurableSet_le measurable_const continuous_mass.measurable)]
  rfl

noncomputable abbrev massLaw := (gaussianReal 0 1).map (fun g => g ^ 2)

private lemma massLaw_eq :
    massLaw = (volume.restrict (Set.Ioi (0 : ℝ))).withDensity Auxiliary791.massDens := by
  ext s hs
  rw [withDensity_apply _ hs, ← lintegral_indicator_one hs, Auxiliary791.lintegral_massLaw (s.indicator 1)
    ((show Measurable (1 : ℝ → ℝ≥0∞) from measurable_const).indicator hs), ← lintegral_indicator hs]
  congr 1
  ext x
  by_cases hx : x ∈ s <;> simp [hx]

private lemma limit_law (P : Measure U) [IsProbabilityMeasure P] :
    ((gaussianReal 0 1).prod P).map (fun p : ℝ × U =>
      (p.1 ^ 2).toNNReal • p.2.toFiniteMeasure.map (fun x => (p.1 ^ 2) ^ (1 / 4 : ℝ) • x)) =
    (massLaw.prod P).map Auxiliary791.mixMap := by
  have h := Measure.map_prod_map (gaussianReal 0 1) P
    (show Measurable fun g : ℝ => g ^ 2 by fun_prop) measurable_id
  rw [Measure.map_id] at h
  rw [massLaw, h, Measure.map_map Auxiliary791.measurable_mixMap (by fun_prop)]
  rfl

private lemma mass_mix (m : ℝ) (ν : U) (hm : 0 ≤ m) :
    ((Auxiliary791.mixMap (m, ν)).mass : ℝ) = m := by
  have hs (c : ℝ≥0) (μ : M) : (c • μ).mass = c * μ.mass := by
    change (c • μ : M) Set.univ = c * μ Set.univ
    rw [smul_apply]
    rfl
  unfold Auxiliary791.mixMap
  rw [hs, mass_dilate, ProbabilityMeasure.mass_toFiniteMeasure, mul_one,
    Real.coe_toNNReal _ hm]

private lemma mass_null (P : Measure U) (a : ℝ) :
    ∀ᵐ m ∂(massLaw.prod P).map Auxiliary791.mixMap, a ≠ (m.mass : ℝ) := by
  apply (ae_map_iff Auxiliary791.measurable_mixMap.aemeasurable
    (p := fun m : M => a ≠ (m.mass : ℝ))
    (measurableSet_eq_fun measurable_const continuous_mass.measurable).compl).mpr
  have ha : ∀ᵐ x ∂massLaw, 0 < x ∧ a ≠ x := by
    rw [massLaw_eq]
    apply (withDensity_absolutelyContinuous _ _).ae_le
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (μ := (volume : Measure ℝ)) (show ∀ᵐ x : ℝ, x ≠ a by simp [ae_iff])] with x hx hne
    exact ⟨hx, Ne.symm hne⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae ha] with p hp
  rw [mass_mix _ _ hp.1.le]
  exact hp.2

private lemma rescale_mix {w u : ℝ} (hw : 0 < w) (hu : 0 < u) (ν : U) :
    (w⁻¹).toNNReal • (Auxiliary791.mixMap (w * u, ν)).map (fun x => w ^ (-(1 / 4) : ℝ) • x) =
      Auxiliary791.mixMap (u, ν) := by
  unfold Auxiliary791.mixMap
  dsimp only
  rw [FiniteMeasure.map_smul _ (by fun_prop), smul_smul, ← Real.toNNReal_mul (by positivity),
    inv_mul_cancel_left₀ hw.ne']
  congr 1
  apply Subtype.ext
  change ((ν : Measure E).map (fun x => (w * u) ^ (1 / 4 : ℝ) • x)).map
    (fun x => w ^ (-(1 / 4) : ℝ) • x) = (ν : Measure E).map (fun x => u ^ (1 / 4 : ℝ) • x)
  rw [Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  ext x
  simp only [Function.comp_apply, smul_smul, Real.rpow_neg hw.le,
    Real.mul_rpow hw.le hu.le, inv_mul_cancel_left₀ (Real.rpow_pos_of_pos hw _).ne']

/-- Substitute m = wu on the part of the mass law above the cutoff. -/
private lemma substitute_mass {H : ℝ → ℝ} (hH : Integrable H massLaw)
    {w s : ℝ} (hw : 0 < w) (hs : 0 < s)
    (hzero : ∀ m, 0 < m → m < w * s → H m = 0) :
    let J := fun u => Real.sqrt w * (w * ((Auxiliary791.massDens (w * u)).toReal * H (w * u)))
    IntegrableOn J (Set.Ioi s) ∧
      Real.sqrt w * (∫ m, H m ∂massLaw) = ∫ u in Set.Ioi s, J u := by
  intro J
  let G := fun m => (Auxiliary791.massDens m).toReal • H m
  have hm : Measurable Auxiliary791.massDens := by unfold Auxiliary791.massDens; fun_prop
  have ht : ∀ᵐ m ∂volume.restrict (Set.Ioi (0 : ℝ)), Auxiliary791.massDens m < ∞ :=
    Eventually.of_forall fun _ => ENNReal.ofReal_lt_top
  rw [massLaw_eq, integrable_withDensity_iff_integrable_smul' hm ht] at hH
  have hpos := mul_pos hw hs
  have hsub : Set.Ioi (w * s) ⊆ Set.Ioi (0 : ℝ) := Set.Ioi_subset_Ioi hpos.le
  have hi : IntegrableOn G (Set.Ioi (w * s)) :=
    (show IntegrableOn G (Set.Ioi 0) volume from hH).mono_set hsub
  have he : (∫ m, H m ∂massLaw) = ∫ m in Set.Ioi (w * s), G m := by
    rw [massLaw_eq, integral_withDensity_eq_integral_toReal_smul hm ht]
    have hr : (volume.restrict (Set.Ioi 0)).restrict (Set.Ioi (w * s)) =
        volume.restrict (Set.Ioi (w * s)) := by
      rw [Measure.restrict_restrict measurableSet_Ioi, Set.inter_eq_self_of_subset_left hsub]
    rw [← hr, ← integral_indicator (measurableSet_Ioi (a := w * s))]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi,
      ae_restrict_of_ae (show ∀ᵐ x : ℝ, x ≠ w * s by simp [ae_iff])] with m hm' hne
    change G m = _
    rcases lt_or_gt_of_ne hne with h | h
    · rw [Set.indicator_of_notMem (show m ∉ Set.Ioi (w * s) from not_lt.mpr h.le)]
      simp [G, hzero m hm' h]
    · exact (Set.indicator_of_mem h G).symm
  have hd : ∀ x ∈ Set.Ioi s, HasDerivWithinAt (fun x => w * x) ((fun _ => w) x)
      (Set.Ioi s) x := fun x _ => by
    simpa using ((hasDerivAt_id' x).const_mul w).hasDerivWithinAt (s := Set.Ioi s)
  have hinj : Set.InjOn (fun x => w * x) (Set.Ioi s) :=
    fun _ _ _ _ h => mul_left_cancel₀ hw.ne' h
  rw [← Set.image_mul_left_Ioi hw, integrableOn_image_iff_integrableOn_abs_deriv_smul
    measurableSet_Ioi hd hinj, abs_of_pos hw] at hi
  constructor
  · exact Integrable.const_mul hi (Real.sqrt w)
  · rw [he, ← Set.image_mul_left_Ioi hw, integral_image_eq_integral_abs_deriv_smul
      measurableSet_Ioi hd hinj, abs_of_pos hw, ← integral_const_mul]
    rfl

private lemma density_factor {w u : ℝ} (hw : 0 < w) (hu : 0 < u) (A : ℝ) :
    Real.sqrt w * (w * ((Auxiliary791.massDens (w * u)).toReal * ((w * u)⁻¹ * A))) =
      Real.exp (-(w * u / 2)) / (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ)) * A := by
  have hp : u ^ (3 / 2 : ℝ) = Real.sqrt u * u := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_add_one hu.ne']
    norm_num
  rw [Auxiliary791.massDens, ENNReal.toReal_ofReal (by positivity), hp,
    Real.sqrt_mul (by positivity), Real.sqrt_mul hw.le, neg_div]
  field_simp

private lemma evaluate_limit (P : Measure U) [IsProbabilityMeasure P]
    {w s : ℝ} (hw : 0 < w) (hs : 0 < s) (F : M →ᵇ ℝ) :
    let t : T := (w * s, w⁻¹, w ^ (-(1 / 4) : ℝ))
    let D := fun u : ℝ =>
      Real.exp (-(w * u / 2)) / (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ)) *
        ∫ ν, F (Auxiliary791.mixMap (u, ν)) ∂P
    IntegrableOn D (Set.Ioi s) ∧
      Real.sqrt w * (∫ m, cut F t m ∂(massLaw.prod P).map Auxiliary791.mixMap) =
        ∫ u in Set.Ioi s, D u := by
  intro t D
  let f := fun p : ℝ × U => cut F t (Auxiliary791.mixMap p)
  let H := fun m => ∫ ν, f (m, ν) ∂P
  have ht : 0 < t.1 := mul_pos hw hs
  have hi : Integrable f (massLaw.prod P) := by
    apply (integrable_const (t.1⁻¹ * ‖F‖)).mono'
      ((cut_measurable F t).comp Auxiliary791.measurable_mixMap).aestronglyMeasurable
    filter_upwards with p
    rw [Real.norm_eq_abs]
    exact cut_bound F ht _
  have hz (m : ℝ) (hm : 0 < m) (hm' : m < w * s) : H m = 0 := by
    simp [H, f, cut, mass_mix m _ hm.le, t, not_le.mpr hm']
  obtain ⟨hint, he⟩ := substitute_mass (H := H) hi.integral_prod_left hw hs hz
  have hval (u : ℝ) (hu : u ∈ Set.Ioi s) :
      Real.sqrt w * (w * ((Auxiliary791.massDens (w * u)).toReal * H (w * u))) = D u := by
    have hu' : 0 < u := hs.trans hu
    have hmu : w * s ≤ w * u := mul_le_mul_of_nonneg_left (le_of_lt hu) hw.le
    have hf (ν : U) : f (w * u, ν) = (w * u)⁻¹ * F (Auxiliary791.mixMap (u, ν)) := by
      unfold f cut test
      rw [mass_mix _ _ (mul_pos hw hu').le, ite_eq_left hmu]
      simp only [t, rescale_mix hw hu']
    simp only [H, hf, integral_const_mul]
    exact density_factor hw hu' _
  refine ⟨hint.congr_fun hval measurableSet_Ioi, ?_⟩
  rw [integral_map Auxiliary791.measurable_mixMap.aemeasurable
    (cut_measurable F t).aestronglyMeasurable, integral_prod f hi]
  exact he.trans (setIntegral_congr_fun measurableSet_Ioi hval)

end Auxiliary793

open Auxiliary793

set_option linter.unusedVariables false in
theorem positive_critical_window_integral_limit_of_inputs
    (h_positive_window_susceptibility_volume_and_length_scalings :
      ∀ (L : ℕ) (βc : ℝ≥0) (hβc : criticalIntensity L = βc) (hβc_pos : 0 < βc)
      (cG cV cS : ℝ) (hcG : 0 < cG) (hcV : 0 < cV) (hcS : 0 < cS)
      (hχ : (fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β))))
      (hζ : (fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2)))
      (hξ : (fun β : ℝ≥0 =>
          Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)) ~[𝓝[<] βc]
        (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
          |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ)))
      (b : ℕ → ℝ≥0) (w : ℝ) (hw : 0 < w) (hb : ∀ n, b n ≤ βc)
      (hwin : Tendsto (fun n : ℕ => (n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV)
        atTop (𝓝 w)),
      let r := fun x : ℝ =>
        (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * (Real.log x / 2) ^ (5 / 42 : ℝ)
      let η := fun x : ℝ => (Real.log x / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * x)
      Tendsto b atTop (𝓝[<] βc) ∧
      Tendsto (fun n => flowTime L (b n)) atTop atTop ∧
      Tendsto (fun n : ℕ => zetaReal L (b n) / n) atTop (𝓝 w⁻¹) ∧
      Tendsto (fun n : ℕ => corrLength L (b n) / r n) atTop (𝓝 (w ^ (-(1 / 4) : ℝ))) ∧
      Tendsto (fun n : ℕ => chiReal L (b n) / (zetaReal L (b n) * η n))
        atTop (𝓝 (Real.sqrt w)))
    (h_critical_window_test_eq_volume_unbiased_integral :
      ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (hξ : 0 < corrLength L β) (n : ℕ) (hn : 2 ≤ n)
      (cV cS : ℝ) (hcV : 0 < cV) (hcS : 0 < cS) (s : ℝ) (hs : 0 < s)
      (F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ),
      let E := EuclideanSpace ℝ (Fin 6)
      let r := (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) *
        (Real.log n / 2) ^ (5 / 42 : ℝ)
      let η := (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * n)
      let emp := fun (S : Set (Fin 6 → ℤ)) (hS : S.Finite) =>
        ((n : ℝ)⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
          show FiniteMeasure E from
            ⟨Measure.dirac (r⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
            FiniteMeasure E)
      let test := fun m : FiniteMeasure E =>
        ((m.mass : ℝ)⁻¹) * F ((zetaReal L β / n).toNNReal •
          m.map (fun x => (corrLength L β / r) • x))
      let event := {m : FiniteMeasure E | s * n / zetaReal L β ≤ (m.mass : ℝ)}
      IntegrableOn test event (biasedClusterLaw L β hξ) ∧
      η⁻¹ * (∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ (cluster ω 0).ncard},
        (if h : (cluster ω 0).Finite then F (emp (cluster ω 0) h) else 0)
          ∂percolationMeasure L β) =
        chiReal L β / (zetaReal L β * η) *
          ∫ m in event, test m ∂biasedClusterLaw L β hξ)
    (h_volume_biased_cluster_law_tends_to_scaled_ise :
      ∃ L₀ : ℕ, ∀ L ≥ L₀,
        ∀ (P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)))), IsISELaw P →
          let E := EuclideanSpace ℝ (Fin 6)
          let B := {β : ℝ≥0 // (β : ℝ≥0∞) < criticalIntensity L ∧ 0 < corrLength L β}
          let law : B → ProbabilityMeasure (FiniteMeasure E) := fun b =>
            ⟨biasedClusterLaw L b.1 b.2.2, isProbabilityMeasure_biasedClusterLaw b.2.1 b.2.2⟩
          let limit := ((gaussianReal 0 1).prod P).map (fun p : ℝ × ProbabilityMeasure E =>
            (p.1 ^ 2).toNNReal • p.2.toFiniteMeasure.map (fun x => (p.1 ^ 2) ^ (1 / 4 : ℝ) • x))
          ∃ Q : ProbabilityMeasure (FiniteMeasure E), (Q : Measure (FiniteMeasure E)) = limit ∧
            Tendsto law (comap (fun b : B => flowTime L b.1) atTop) (𝓝 Q)) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
      ∀ cG cV cS : ℝ, 0 < cG → 0 < cV → 0 < cS →
      ((fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β)))) →
      ((fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2))) →
      ((fun β : ℝ≥0 =>
          Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)) ~[𝓝[<] βc]
        (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
          |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ))) →
      ∀ P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6))), IsISELaw P →
      ∀ (b : ℕ → ℝ≥0) (w : ℝ), 0 < w → (∀ n, b n ≤ βc) →
      Tendsto (fun n : ℕ => (n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV) atTop (𝓝 w) →
      ∀ s > (0 : ℝ), ∀ F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ,
        let r : ℝ → ℝ := fun x =>
          (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * (Real.log x / 2) ^ (5 / 42 : ℝ)
        let η : ℝ → ℝ := fun x => (Real.log x / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * x)
        let emp : ℝ → ℝ → (S : Set (Fin 6 → ℤ)) → S.Finite →
            FiniteMeasure (EuclideanSpace ℝ (Fin 6)) := fun c a S hS =>
          (c⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
            show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
              ⟨Measure.dirac (a⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
              FiniteMeasure (EuclideanSpace ℝ (Fin 6)))
        let densityTest := fun u : ℝ =>
          Real.exp (-(w * u / 2)) / (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ)) *
            ∫ m, F (u.toNNReal • (m.toFiniteMeasure.map fun x => u ^ (1 / 4 : ℝ) • x)) ∂P
        IntegrableOn densityTest (Set.Ioi s) ∧
        Tendsto (fun n : ℕ => (η n)⁻¹ *
          ∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ (cluster ω 0).ncard},
            (if h : (cluster ω 0).Finite then F (emp n (r n) (cluster ω 0) h) else 0)
            ∂percolationMeasure L (b n)) atTop (𝓝 (∫ u in Set.Ioi s, densityTest u)) := by
  obtain ⟨L₀, hlimit⟩ := h_volume_biased_cluster_law_tends_to_scaled_ise
  refine ⟨L₀, ?_⟩
  intro L hL βc hβc hβpos cG cV cS hcG hcV hcS hχ hζ hξ P hP b w hw hb hwin s hs F
    r η emp densityTest
  have : IsProbabilityMeasure P := hP.1
  obtain ⟨hb', htime, hz, hr, hc⟩ :=
    h_positive_window_susceptibility_volume_and_length_scalings L βc hβc hβpos
      cG cV cS hcG hcV hcS hχ hζ hξ b w hw hb hwin
  -- Extend the eventual subcritical sequence arbitrarily at the initial indices.
  let good := fun β : ℝ≥0 => (β : ℝ≥0∞) < criticalIntensity L ∧ 0 < corrLength L β
  have hev : ∀ᶠ n in atTop, good (b n) := by
    filter_upwards [hb'.eventually self_mem_nhdsWithin, eventually_ge_atTop 2,
      hr.eventually (lt_mem_nhds (Real.rpow_pos_of_pos hw _))] with n hn hn2 hnξ
    constructor
    · rw [hβc, ENNReal.coe_lt_coe]
      exact hn
    · have hn1 : (1 : ℝ) < n := by exact_mod_cast (show 1 < n from hn2)
      have hlog := Real.log_pos hn1
      have hrn : 0 < r n := by unfold r; positivity
      exact (div_pos_iff_of_pos_right hrn).mp hnξ
  obtain ⟨k, hk⟩ := hev.exists
  let B := {β : ℝ≥0 // good β}
  let u : ℕ → B := fun n => if h : good (b n) then ⟨b n, h⟩ else ⟨b k, hk⟩
  have hu : Tendsto u atTop (comap (fun β : B => flowTime L β.1) atTop) := by
    apply tendsto_comap_iff.mpr
    apply htime.congr'
    filter_upwards [hev] with n hn
    simp [u, hn]
  obtain ⟨Q, hQ, hweak⟩ := hlimit L hL P hP
  have hQ' : (Q : Measure M) = (massLaw.prod P).map Auxiliary791.mixMap :=
    hQ.trans (limit_law P)
  let v : ℕ → T := fun n =>
    (s * n / zetaReal L (b n), zetaReal L (b n) / n, corrLength L (b n) / r n)
  let t : T := (w * s, w⁻¹, w ^ (-(1 / 4) : ℝ))
  have hv : Tendsto v atTop (𝓝 t) := by
    have hcut : Tendsto (fun n : ℕ => s * n / zetaReal L (b n)) atTop (𝓝 (w * s)) := by
      have hdiv : Tendsto (fun n : ℕ => s / (zetaReal L (b n) / n)) atTop (𝓝 (s / w⁻¹)) :=
        tendsto_const_nhds.div hz (inv_ne_zero hw.ne')
      simpa only [div_div_eq_mul_div, div_inv_eq_mul, mul_comm s w] using hdiv
    exact hcut.prodMk_nhds (hz.prodMk_nhds hr)
  have hn : ∀ᵐ m ∂(Q : Measure M), t.1 ≠ (m.mass : ℝ) := by
    rw [hQ']
    exact mass_null P _
  have htest := cut_limit (hweak.comp hu) (show 0 < t.1 from mul_pos hw hs) hv hn F
  obtain ⟨hi, he⟩ := evaluate_limit P hw hs F
  refine ⟨hi, ?_⟩
  have ht := hc.mul htest
  rw [hQ', he] at ht
  apply ht.congr'
  filter_upwards [hev, eventually_ge_atTop 2] with n hg hn2
  change chiReal L (b n) / (zetaReal L (b n) * η n) *
    (∫ m in {m : M | (v n).1 ≤ (m.mass : ℝ)}, test F (v n) m
      ∂biasedClusterLaw L (u n).1 (u n).2.2) = _
  rw [show u n = ⟨b n, hg⟩ by simp [u, hg]]
  exact (h_critical_window_test_eq_volume_unbiased_integral L (b n) hg.1 hg.2 n hn2
    cV cS hcV hcS s hs F).2.symm

end Z6
end
