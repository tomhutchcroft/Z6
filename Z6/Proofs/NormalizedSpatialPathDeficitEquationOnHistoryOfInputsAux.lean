module

public import Mathlib
import all Z6.Proofs.NormalizedSpatialPathDeficitEquation
import all Z6.Proofs.CycleRayleighRateCurvature
import Z6.Assembly.SigmaTransformEqRayleigh
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-! Auxiliary calibration and curvature for the normalized spatial path equation. -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

private theorem normalized_spatial_exists_time {L : ℕ} (hL : 1 ≤ L) {a : ℝ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (ha : 0 < a)
    (haβ : a ≤ flowTime L β) :
    ∃ βa : ℝ≥0, βa ≤ β ∧ flowTime L βa = a := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨x, hx, hxTime⟩ := intermediate_value_Icc β.coe_nonneg
    (Auxiliary774.flowTime_contOn hL (a := 0) le_rfl hβ')
    (show a ∈ Icc (flowTime L 0) (flowTime L β) by
      rw [Auxiliary774.flowTime_zero]
      exact ⟨ha.le, haβ⟩)
  let βa := x.toNNReal
  have hax : (βa : ℝ) = x := Real.coe_toNNReal _ hx.1
  refine ⟨βa, ?_, ?_⟩
  · change (βa : ℝ) ≤ (β : ℝ)
    rw [hax]
    exact hx.2
  · rw [hax]
    exact hxTime

private theorem normalized_spatial_curvature {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβ₀ : 0 < (β : ℝ)) :
    let rk := fun θ => (markRayleigh L β θ).re
    let axis := fun (e : Fin 6) (u : ℝ) =>
      rk (fun d => ((Pi.single e (u / (2 * Real.pi)) : Fin 6 → ℝ) d : UnitAddCircle))
    (∀ e : Fin 6, ContDiffAt ℝ 2 (axis e) 0) ∧
      -(∑ e : Fin 6, iteratedDeriv 2 (axis e) 0) =
        xiSqReal L β * (1 + uRate L β) := by
  intro rk axis
  obtain ⟨hσ, hσw, hσmass, hmoment⟩ := moment_data hL hβ₀ hβ
  have hφ (θ : UnitAddTorus (Fin 6)) : 0 < phi L β θ := by
    have h := phi_bounds_of_inputs (fun _ _ hb φ => fourier_mark_norm hb φ) hL hβ θ
    exact h.2.2.1.trans_le h.2.2.2
  have hRayleigh (θ : UnitAddTorus (Fin 6)) :
      (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re =
        (markRayleigh L β θ).re * phi L β θ := by
    have h := sigma_transform_eq_rayleigh hβ θ
    rw [h.2.1, h.2.2, Complex.mul_re]
    simp
  let φ (e : Fin 6) (u : ℝ) := phi L β (physicalAxis e u)
  let ω (e : Fin 6) (u : ℝ) := (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (physicalAxis e u)).re
  let r (e : Fin 6) (u : ℝ) := (markRayleigh L β (physicalAxis e u)).re
  have hμw : Summable (fun z => (1 + ‖latticeEuclid z‖ ^ 2) * normalizedTwoPoint L β z) := by
    have h := (ENNReal.summable_toReal (weighted_twoPoint_lt_top hβ).ne).div_const (chiReal L β)
    have hw (z : Site) : (momentWeight z).toReal = 1 + ‖latticeEuclid z‖ ^ 2 :=
      ENNReal.toReal_ofReal (by positivity)
    simpa only [ENNReal.toReal_mul, hw, normalizedTwoPoint, mul_div_assoc] using h
  have hμ₂ : (∑' z, ‖latticeEuclid z‖ ^ 2 * normalizedTwoPoint L β z) = xiSqReal L β := by
    rw [xiSqReal, Real.toNNReal_coe, spatial_moment_real]
    simp_rw [normalizedTwoPoint, ← mul_div_assoc]
    rw [tsum_div_const]
  obtain ⟨hω, hω₂⟩ := axis_data (sigmaLaw L β) hσ hσw
  obtain ⟨hφdata, hφ₂⟩ := axis_data (normalizedTwoPoint L β) (normalizedTwoPoint_nonneg L β) hμw
  change (∀ e, ContDiff ℝ 2 (φ e) ∧ φ e 0 = _ ∧ deriv (φ e) 0 = 0) at hφdata
  change (∑ e, iteratedDeriv 2 (φ e) 0) = _ at hφ₂
  change (∀ e, ContDiff ℝ 2 (ω e) ∧ ω e 0 = _ ∧ deriv (ω e) 0 = 0) at hω
  change (∑ e, iteratedDeriv 2 (ω e) 0) = -sigmaMoment L β 2 at hω₂
  have haxis (e : Fin 6) := ratio_curvature (hω e).1 (hφdata e).1
    (r := r e) (fun u => hRayleigh (physicalAxis e u)) (fun u => (hφ (physicalAxis e u)).ne')
    ((hω e).2.1.trans hσmass) ((hφdata e).2.1.trans (tsum_normalizedTwoPoint hβ)) (hφdata e).2.2
  refine ⟨fun e => (haxis e).1, ?_⟩
  change -(∑ e, iteratedDeriv 2 (r e) 0) = _
  simp_rw [fun e => (haxis e).2]
  rw [Finset.sum_sub_distrib, hω₂, hφ₂, hμ₂]
  linarith only [hmoment]

end Z6
