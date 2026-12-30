module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.EntryStanding
import all Z6.Proofs.StoppedSpatialClockTransportEquationsAux
import all Z6.Proofs.StoppedSpatialClockMassEquationAux
import all Z6.Proofs.NormalizedSpatialPathDeficitEquation
import all Z6.Proofs.NormalizedScalarPathDeficitEquations
import all Z6.Common.FlowRatesContinuous
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.ClockConstantBLastUnitImprovementAux

/-! # Transport of the stopped spatial clock -/

public section
open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology ContDiff RealInnerProductSpace
namespace Z6

namespace Auxiliary782

open Auxiliary783 Laplacian Set
variable {L : ℕ} {β : ℝ≥0}

private theorem ratio_deriv (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) (hg : 0 < flowG L β * chiReal L β) (z : ℝ) :
    HasDerivAt (fun b : ℝ => 1 - z / clockScale L b.toNNReal)
      (z / clockScale L β * (flowG L β * chiReal L β * (1 + gRate L β) +
        switchingFactor L β + entryJ L)) (β : ℝ) := by
  have hc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hw : (β : ℝ) ∈ Auxiliary929.subcriticalWindow L := ⟨hx,hc⟩
  have hχ := chiReal_pos hc
  let G := fun b => flowG L b * chiReal L b
  have hG : Auxiliary564.RateAt β (flowG L) (G β * gRate L β) :=
    Auxiliary564.from_log hx hc hg (Auxiliary929.analytic_flowG L _ hw).differentiableAt (Auxiliary929.flowG_pos_real hL hw)
  have hX : Auxiliary564.RateAt β (chiReal L) (G β) := by
    unfold Auxiliary564.RateAt G
    rw [flowG_eq_deriv L hx]
    convert (Auxiliary755.differentiableAt_chiReal hx hc).hasDerivAt using 1
    field_simp
  have hd : HasDerivAt G ((G β * gRate L β + G β) * G β) (β : ℝ) := Auxiliary564.RateAt.mul hG hX
  have hJ := entryJ_pos hL
  have hp : 0 < Real.exp ((β : ℝ) * entryJ L) - 1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hx hJ))
  have he := (((hasDerivAt_id' (β : ℝ)).mul_const (entryJ L)).exp.sub_const 1)
  have ha := (hasDerivAt_const (β : ℝ) (entryJ L)).div he hp.ne'
  have hs := (((ha.div hd hg.ne').const_mul z).const_sub 1)
  refine HasDerivAt.congr_of_eventuallyEq (f := fun b : ℝ =>
    1 - z * ((entryJ L / (Real.exp (b * entryJ L) - 1)) / G b)) ?_ ?_
  · convert hs using 1
    change z / (G β / (entryJ L / (Real.exp ((β:ℝ) * entryJ L) - 1))) * _ = _
    unfold switchingFactor
    change 0 < G β at hg
    simp only [Pi.div_apply]
    change z / (G β / _) * (G β * _ + _ + _) = _
    generalize Real.exp ((β:ℝ) * entryJ L) = e at hp ⊢
    field_simp [hp.ne']
    ring
  filter_upwards [lt_mem_nhds hx] with b h
  simp only [clockScale,switchingFactor,Real.coe_toNNReal _ h.le,G,div_eq_mul_inv, mul_inv_rev, inv_inv]

-- The switching term cancels the matching contribution to the derivative
-- of the test parameter, leaving the rate g and the entry factor j / G.
private theorem test_range {z n : ℝ} (hz : z ∈ Ioc (0:ℝ) (1/2)) (hn : 1 ≤ n) :
    1-z/n ∈ Ioo (0:ℝ) 1 := by
  have hp := zero_lt_one.trans_le hn
  exact ⟨sub_pos.mpr ((div_lt_one hp).mpr (by linarith [hz.2])),sub_lt_self _ (div_pos hz.1 hp)⟩

-- Normalize by the spatial unit. The witness m equals minus z times
-- the z derivative and is bounded by the mass at zero.
-- The rate terms are linear in the coupling, so the exponent can be
-- capped at two before the factor of one half from curvature.
private theorem inv_scale {D : ℝ} (hL : 1 ≤ L) (hn : 1 ≤ clockScale L β)
    (hi : (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ D)
    (hg : 0 < flowG L β * chiReal L β) :
    |entryJ L / (flowG L β * chiReal L β)| ≤ D := by
  rw [abs_of_pos (div_pos (entryJ_pos hL) hg), entryJ, div_eq_mul_inv, ← mul_inv, ← mul_assoc]
  exact (le_add_of_nonneg_left (inv_nonneg.mpr (zero_le_one.trans hn))).trans hi

end Auxiliary782

open Auxiliary782 Auxiliary783

end Z6
