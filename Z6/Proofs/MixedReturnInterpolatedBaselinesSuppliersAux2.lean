module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
import all Z6.Evolution.FutureVolumeErrorNorms
import Z6.Bridge.Moments
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.IncomingTwoPointPositiveMixture
import Z6.Proofs.CriticalDistanceIntegralInLogTime

/-!
# Measurability and path identification for the mixed return baselines

The intensity path of the incoming mixture agrees with the path of the target, and the clipped
excess of the source over the good majorant is measurable along the path.
ana:mixed-return#baseline
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2478

/-- The deleted two-point function is measurable in the intensity. -/
theorem meas_twoPoint (L : ℕ) (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    Measurable fun b : ℝ≥0 => (twoPointOff L b U x y).toReal := by
  have hE := Auxiliary257.measurableSet_mem_clusterOff U x y
  have hm : Measurable fun b : ℝ≥0 => ∫⁻ ω, {ω' | y ∈ clusterOff U ω' x}.indicator
      (fun _ => (1 : ℝ≥0∞)) ω ∂percolationMeasure L b :=
    Auxiliary54.meas_expect L (fun _ => {ω' | y ∈ clusterOff U ω' x}.indicator (fun _ => (1 : ℝ≥0∞)))
      ((measurable_const.indicator hE).comp measurable_snd)
  simp_rw [lintegral_indicator_const hE, one_mul] at hm
  exact hm.ennreal_toReal

/-- The marked kernel is measurable in the intensity. -/
theorem meas_marked (L : ℕ) (z : Fin 6 → ℤ) : Measurable fun b : ℝ≥0 => markedKernel L b z := by
  have hm : Measurable fun b : ℝ≥0 => volumeMarkedTwoPoint L b z := by
    simp only [volumeMarkedTwoPoint, ← lintegral_indicator (measurableSet_mem_cluster z)]
    apply Auxiliary54.meas_expect L (fun _ => _)
    exact (measurable_encard_cluster.indicator (measurableSet_mem_cluster z)).comp measurable_snd
  have hn : Measurable fun b : ℝ≥0 => volumeMoment L b 2 :=
    Auxiliary54.meas_expect L (fun _ ω => ((cluster ω 0).encard : ℝ≥0∞) ^ 2)
      ((measurable_encard_cluster.pow_const 2).comp measurable_snd)
  exact hm.ennreal_toReal.div hn.ennreal_toReal

/-- The one-sided derivative on `[0, ∞)` of a function of the intensity is measurable. -/
theorem meas_derivWithin (f : ℝ → ℝ) : Measurable fun b => derivWithin f (Ici 0) b := by
  classical
  have heq : (fun b => derivWithin f (Ici 0) b) =
      fun b => if b = 0 then derivWithin f (Ici 0) 0 else
        if 0 < b then deriv f b else 0 := by
    funext b
    split_ifs with h hp
    · subst b
      rfl
    · exact derivWithin_of_mem_nhds (Ici_mem_nhds hp)
    · exact derivWithin_zero_of_notMem_closure (by simpa using lt_of_le_of_ne (le_of_not_gt hp) h)
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite measurableSet_Ioi (measurable_deriv _) measurable_const)

/-- The deleted source density is measurable in the real intensity. -/
theorem meas_sigma (L : ℕ) (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    Measurable fun b : ℝ => sigmaOff L b U x y := by
  unfold sigmaOff
  have hf : Measurable fun b : ℝ => (twoPointOff L b.toNNReal U x y).toReal :=
    (meas_twoPoint L U x y).comp measurable_real_toNNReal
  exact (meas_derivWithin _).div ((Auxiliary54.meas_G L).mul ((Auxiliary54.meas_chi L).pow_const 2))

/-- The scale `λ` is measurable in the real intensity. -/
theorem meas_lambda (L : ℕ) : Measurable (flowLambda L) := by
  have hm : Measurable (spatialSecondMoment L) := by
    unfold spatialSecondMoment
    simp_rw [Bridge.tsum_cluster_eq_indicator]
    exact Auxiliary54.meas_expect L (fun _ => _)
      ((Bridge.measurable_tsum_indicator_sqLength.comp (Bridge.measurable_cluster 0)).comp
        measurable_snd)
  have hχ := Auxiliary54.meas_chi L
  have hS : Measurable (flowS L) :=
    ((hm.ennreal_toReal.comp measurable_real_toNNReal).div hχ).div hχ
  have hz : Measurable (zetaReal L) := by
    have hv : Measurable (volumeSecondMoment L) :=
      Auxiliary54.meas_expect L (fun _ => _)
        (((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).pow_const 2).comp
          measurable_snd)
    exact (hv.ennreal_toReal.comp measurable_real_toNNReal).div hχ
  have hV : Measurable (flowV L) := hz.div (hχ.pow_const 2)
  exact measurable_const.mul ((hV.pow_const 2).div (hS.pow_const 3))

/-- The intensity path of the target agrees with the path of the incoming mixture. -/
theorem path_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {I : Set ℝ} {B atχ : ℝ → ℝ≥0}
    (hB : ∀ y ∈ I, B y ≤ β ∧ chiReal L (B y) = y)
    (hat : ∀ y ∈ I, atχ y ≤ β ∧ chiReal L (atχ y) = y) : ∀ y ∈ I, B y = atχ y := by
  intro y hy
  have hs1 : (B y : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hB y hy).1).trans_lt hβ
  have hs2 : (atχ y : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hat y hy).1).trans_lt hβ
  exact NNReal.coe_injective ((Auxiliary745.chi_strictMonoOn hL).1.injOn (Auxiliary745.coe_mem hL hs1)
    (Auxiliary745.coe_mem hL hs2) ((hB y hy).2.trans (hat y hy).2.symm))

/-- The clipped source is measurable along a measurable path. -/
theorem aemeas_source (L : ℕ) (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) {μ : Measure ℝ}
    {atχ : ℝ → ℝ≥0} (hat : AEMeasurable atχ μ) :
    AEMeasurable (fun s => sigmaOff L (atχ s) U x y -
      (if (twoPointOff L (atχ s) U x y).toReal = 0 then 0 else
        min ((Real.log (1 / flowLambda L (atχ s)) ^ 2)⁻¹)
          (s * sigmaOff L (atχ s) U x y / (twoPointOff L (atχ s) U x y).toReal)) *
        (twoPointOff L (atχ s) U x y).toReal / s) μ := by
  have hc : AEMeasurable (fun s => ((atχ s : ℝ≥0) : ℝ)) μ :=
    NNReal.continuous_coe.measurable.comp_aemeasurable hat
  have h1 : AEMeasurable (fun s => sigmaOff L (atχ s) U x y) μ :=
    (meas_sigma L U x y).comp_aemeasurable hc
  have h2 : AEMeasurable (fun s => (twoPointOff L (atχ s) U x y).toReal) μ :=
    (meas_twoPoint L U x y).comp_aemeasurable hat
  have h3 : AEMeasurable (fun s => flowLambda L (atχ s)) μ :=
    (meas_lambda L).comp_aemeasurable hc
  have hg : Measurable (fun p : ℝ × ℝ × ℝ × ℝ => p.2.1 -
      (if p.1 = 0 then 0 else min ((Real.log (1 / p.2.2.1) ^ 2)⁻¹)
        (p.2.2.2 * p.2.1 / p.1)) * p.1 / p.2.2.2) := by
    refine measurable_snd.fst.sub (Measurable.div (Measurable.mul ?_ measurable_fst)
      measurable_snd.snd.snd)
    refine Measurable.ite (measurableSet_eq_fun measurable_fst measurable_const) measurable_const ?_
    refine Measurable.min ?_ ?_
    · exact (((measurable_const.div measurable_snd.snd.fst).log).pow_const 2).inv
    · exact (measurable_snd.snd.snd.mul measurable_snd.fst).div measurable_fst
  exact hg.comp_aemeasurable (h2.prodMk (h1.prodMk (h3.prodMk aemeasurable_id)))

/-- The measurable error of the target from the error of the incoming mixture: the clipped
excess of the source over the good majorant. -/
theorem err_exists {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {x₀ χ cS C P : ℝ} (atχ B : ℝ → ℝ≥0)
    (hat : ∀ s ∈ Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s)
    (hB : ∀ s ∈ Icc x₀ χ, B s ≤ β ∧ chiReal L (B s) = s) (hBc : ContinuousOn B (Icc x₀ χ))
    (source : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ)
    (hsource : ∀ s A x y, source s A x y = sigmaOff L (atχ s) A x y -
      (if (twoPointOff L (atχ s) A x y).toReal = 0 then 0 else
        min ((Real.log (1 / flowLambda L (atχ s)) ^ 2)⁻¹)
          (s * sigmaOff L (atχ s) A x y / (twoPointOff L (atχ s) A x y).toReal)) *
        (twoPointOff L (atχ s) A x y).toReal / s)
    (errM : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ)
    (hn : ∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Icc x₀ χ →
      (∀ v, 0 ≤ errM U u y v) ∧ scaledNorm L (B y) 2 (errM U u y) ≤
        ENNReal.ofReal (C * flowLambda L (B y) ^ P))
    (hs : ∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Icc x₀ χ →
      sigmaOff L (B y) U u v -
        (if (twoPointOff L (B y) U u v).toReal = 0 then 0 else
          min ((Real.log (1 / flowLambda L (B y)) ^ 2)⁻¹)
            (y * sigmaOff L (B y) U u v / (twoPointOff L (B y) U u v).toReal)) *
          (twoPointOff L (B y) U u v).toReal / y ≤
        cS * Real.log (1 / flowLambda L (B y)) ^ 4 * markedKernel L (B y) (v - u) +
          errM U u y v) :
    ∃ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
      (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Icc x₀ χ))) ∧
      (∀ s ∈ Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
        source s A x y ≤ cS * Real.log (1 / flowLambda L (atχ s)) ^ 4 *
          markedKernel L (atχ s) (y - x) + err s A x y) ∧
      (∀ s ∈ Icc x₀ χ, ∀ A x, scaledNorm L (atχ s) 2 (err s A x) ≤
        ENNReal.ofReal (C * flowLambda L (atχ s) ^ P)) := by
  have hBA := path_eq hL hβ hB hat
  have hatm : AEMeasurable atχ (volume.restrict (Icc x₀ χ)) :=
    (hBc.aemeasurable measurableSet_Icc).congr
      ((ae_restrict_iff' measurableSet_Icc).2 (Filter.Eventually.of_forall hBA))
  refine ⟨fun s A x y => max (source s A x y - cS * Real.log (1 / flowLambda L (atχ s)) ^ 4 *
    markedKernel L (atχ s) (y - x)) 0, ?_, ?_, ?_⟩
  · intro A x y
    have h1 : AEMeasurable (fun s => source s A x y) (volume.restrict (Icc x₀ χ)) := by
      simp_rw [hsource]
      exact aemeas_source L A x y hatm
    have hc : AEMeasurable (fun s => ((atχ s : ℝ≥0) : ℝ)) (volume.restrict (Icc x₀ χ)) :=
      NNReal.continuous_coe.measurable.comp_aemeasurable hatm
    have h3 : AEMeasurable (fun s => flowLambda L (atχ s)) (volume.restrict (Icc x₀ χ)) :=
      (meas_lambda L).comp_aemeasurable hc
    have h4 : AEMeasurable (fun s => markedKernel L (atχ s) (y - x))
        (volume.restrict (Icc x₀ χ)) :=
      (meas_marked L (y - x)).comp_aemeasurable hatm
    refine (h1.sub ((aemeasurable_const.mul
      ((h3.const_div 1).log.pow_const 4)).mul h4)).max aemeasurable_const
  · intro s hs' A x y
    refine ⟨le_max_right _ _, ?_⟩
    have := le_max_left (source s A x y - cS * Real.log (1 / flowLambda L (atχ s)) ^ 4 *
      markedKernel L (atχ s) (y - x)) 0
    linarith
  · intro s hs' A x
    have hpt : ∀ z, max (source s A x z - cS * Real.log (1 / flowLambda L (atχ s)) ^ 4 *
        markedKernel L (atχ s) (z - x)) 0 ≤ errM A x s z := by
      intro z
      refine max_le ?_ ((hn A x s hs').1 z)
      have h := hs A x z s hs'
      rw [hBA s hs'] at h
      rw [hsource]
      linarith
    have h1 : scaledNorm L (atχ s) 2 (fun z => max (source s A x z -
        cS * Real.log (1 / flowLambda L (atχ s)) ^ 4 * markedKernel L (atχ s) (z - x)) 0) ≤
        scaledNorm L (atχ s) 2 (errM A x s) :=
      Auxiliary350.scaled_mono (fun z => le_max_right _ _) hpt
    have h2 := (hn A x s hs').2
    rw [hBA s hs'] at h2
    exact h1.trans h2

/-- The scale `λ` is nonnegative. -/
theorem lambda_nonneg (L : ℕ) (β : ℝ) : 0 ≤ flowLambda L β := by
  unfold flowLambda continuumC4 flowV flowS xiSqReal zetaReal chiReal
  positivity

end Auxiliary2478

end Z6
