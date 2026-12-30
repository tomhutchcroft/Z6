module

public import Z6.Bridge.Law
public import Z6.Statements.Susceptibility
public import Z6.Statements.VolumeSecondMoment
public import Z6.Statements.SpatialSecondMoment
public import PercLib.Percolation.Bond.SpatialMoments.Defs
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-! # Bridge: susceptibility and second moments -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6.Bridge

open PercLib.Percolation.Bond

/-- The squared Euclidean length weight on `ℤ⁶`, `z ↦ ∑ᵢ zᵢ²` in `ℝ≥0∞`. -/
@[expose] noncomputable def sqLength (z : Fin 6 → ℤ) : ℝ≥0∞ :=
  ENNReal.ofReal (∑ i, ((z i : ℤ) : ℝ) ^ 2)

theorem measurable_coe_encard :
    Measurable fun K : Set (Fin 6 → ℤ) => (K.encard : ℝ≥0∞) :=
  (measurable_from_top (f := fun n : ℕ∞ => (n : ℝ≥0∞))).comp measurable_encard

/-- **χ.** `Z6.susceptibility L β` is PercLib's susceptibility at the origin. -/
theorem susceptibility_eq_chi (L : ℕ) (β : ℝ≥0) :
    susceptibility L β = chi (intensityProfile (boxKernel L) β) 0 :=
  lintegral_cluster_eq L β 0 measurable_coe_encard

/-- **Second volume moment.** -/
theorem volumeSecondMoment_eq (L : ℕ) (β : ℝ≥0) :
    volumeSecondMoment L β =
      ∫⁻ ω, ((PercLib.Percolation.Bond.cluster ω 0).encard : ℝ≥0∞) ^ 2
        ∂law (intensityProfile (boxKernel L) β) :=
  lintegral_cluster_eq L β 0 (measurable_coe_encard.pow_const 2)

theorem tsum_cluster_eq_indicator (K : Set (Fin 6 → ℤ)) :
    ∑' x : K, ENNReal.ofReal (∑ i, (((x : Fin 6 → ℤ) i : ℤ) : ℝ) ^ 2) =
      ∑' x, K.indicator sqLength x :=
  tsum_subtype K sqLength

theorem measurable_tsum_indicator_sqLength :
    Measurable fun K : Set (Fin 6 → ℤ) => ∑' x, K.indicator sqLength x := by
  classical
  refine Measurable.tsum fun x => ?_
  simp only [Set.indicator_apply]
  exact Measurable.ite (measurableSet_mem x) measurable_const measurable_const

/-- **Spatial second moment.** `Z6.spatialSecondMoment L β` is PercLib's spatial moment at the
origin with the squared Euclidean length weight. -/
theorem spatialSecondMoment_eq_spatialMoment (L : ℕ) (β : ℝ≥0) :
    spatialSecondMoment L β =
      spatialMoment (intensityProfile (boxKernel L) β) 0 sqLength := by
  unfold spatialSecondMoment
  simp_rw [tsum_cluster_eq_indicator]
  rw [lintegral_cluster_eq L β 0 measurable_tsum_indicator_sqLength, spatialMoment_def]
  simp only [sub_zero]

end Z6.Bridge

end
