module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Bridge.Moments
import Z6.Evolution.DeficitPositivityAux
import all Z6.Evolution.FutureVolumeErrorNorms
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import Z6.Proofs.ClockGeneratorSeedMergerTermsAux
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-!
# The corrected scalar coordinate

Write the error using the time derivative and the two clock discrepancies to obtain measurability
independently of the witnesses in the forcing estimate.
-/

public section

open Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate RealInnerProductSpace

namespace Z6
namespace Auxiliary733

private theorem meas_lintegral (L : ℕ) {f : (Bond → Bool) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun β => ∫⁻ ω, f ω ∂percolationMeasure L β :=
  Auxiliary54.meas_expect L (fun _ => f) (hf.comp measurable_snd)

private theorem meas_zeta (L : ℕ) : Measurable (zetaReal L) := by
  have hm : Measurable (volumeSecondMoment L) :=
    meas_lintegral L ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).pow_const 2)
  exact (hm.ennreal_toReal.comp measurable_real_toNNReal).div (Auxiliary54.meas_chi L)

private theorem meas_lambda (L : ℕ) : Measurable (flowLambda L) := by
  have hm : Measurable (spatialSecondMoment L) := by
    unfold spatialSecondMoment
    simp_rw [Bridge.tsum_cluster_eq_indicator]
    exact meas_lintegral L
      (Bridge.measurable_tsum_indicator_sqLength.comp (Bridge.measurable_cluster 0))
  have hχ := Auxiliary54.meas_chi L
  have hS : Measurable (flowS L) :=
    ((hm.ennreal_toReal.comp measurable_real_toNNReal).div hχ).div hχ
  have hV : Measurable (flowV L) := (meas_zeta L).div (hχ.pow_const 2)
  exact measurable_const.mul ((hV.pow_const 2).div (hS.pow_const 3))

end Auxiliary733

end Z6

end
