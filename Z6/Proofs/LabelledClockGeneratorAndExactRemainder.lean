module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.ClockGeneratorInternalBondBoundAux5

/-!
# Labelled clock generator and exact remainder

The target is the one-point case of the integrated lattice identity: apply the lattice identity
with both endpoints equal to the intensity, then identify the remainder and the logarithmic
derivative.
-/

open Filter MeasureTheory UnitAddTorus
open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal
open scoped NNReal ENNReal Topology RealInnerProductSpace

public section

namespace Z6

namespace Auxiliary855

theorem torusFreqNorm_le (k : EuclideanSpace ℝ (Fin 6)) :
    torusFreqNorm (F19.rescaledTorusFrequency 1 k) ≤ ‖k‖ := by
  have hπ : 0 < 2 * Real.pi := by positivity
  have hi : ∀ i, ‖F19.rescaledTorusFrequency 1 k i‖ ≤ |k i| / (2 * Real.pi) := by
    intro i
    have h := QuotientAddGroup.norm_mk_le_norm (S := AddSubgroup.zmultiples (1 : ℝ))
      (m := k i / (2 * Real.pi * 1))
    simpa [F19.rescaledTorusFrequency, abs_div, abs_of_pos hπ, Real.norm_eq_abs] using h
  unfold torusFreqNorm
  calc 2 * Real.pi * Real.sqrt (∑ i, ‖F19.rescaledTorusFrequency 1 k i‖ ^ 2)
      ≤ 2 * Real.pi * Real.sqrt (∑ i, (|k i| / (2 * Real.pi)) ^ 2) := by
        gcongr with i
        exact hi i
    _ = ‖k‖ := by
        rw [EuclideanSpace.norm_eq]
        have h1 : ∑ i, (|k i| / (2 * Real.pi)) ^ 2 = (∑ i, ‖k i‖ ^ 2) / (2 * Real.pi) ^ 2 := by
          simp [div_pow, Finset.sum_div, sq_abs]
        rw [h1, Real.sqrt_div (Finset.sum_nonneg fun i _ => by positivity),
          Real.sqrt_sq hπ.le]
        field_simp

theorem phase_eq (k : EuclideanSpace ℝ (Fin 6)) (z : Fin 6 → ℤ) :
    mFourier z (F19.rescaledTorusFrequency 1 k) =
      Complex.exp (Complex.I * (inner ℝ k (latticeEuclid z) : ℝ)) := by
  simp only [mFourier, F19.rescaledTorusFrequency, ContinuousMap.coe_mk,
    fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  rw [real_inner_comm, PiLp.inner_apply, Complex.ofReal_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, latticeEuclid]
  push_cast
  have hπ : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  field_simp

end Auxiliary855

end Z6
