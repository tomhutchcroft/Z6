module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.EntryStanding
public import Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import all Z6.Proofs.WideBallOperatorTail
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Shifted frequency tails for the phased trace

Conditional on the five input statements.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2974
namespace ShiftedRunFrequencyTails
open Auxiliary1208 (Freq Site Shape prob volume_sum)

variable {L : ℕ} {β : ℝ≥0}

noncomputable section

private theorem psi_comparison {C : ℝ} (hC : 2 ≤ C)
    (p k : EuclideanSpace ℝ (Fin 6)) (hk : ‖k‖ ≤ 1) :
    profilePsi p / C ≤ profilePsi (p + k) ∧ profilePsi (p + k) ≤ C * profilePsi p := by
  have hc : 0 < C := by linarith
  have h (x y : EuclideanSpace ℝ (Fin 6)) (hxy : ‖y‖ ≤ ‖x‖ + 1) :
      profilePsi x ≤ C * profilePsi y := by
    unfold profilePsi
    rw [← mul_div_assoc, mul_one, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    refine le_trans (b := 2 * (1 + ‖x‖ ^ 2 / 12)) ?_
      (mul_le_mul_of_nonneg_right hC (by positivity))
    nlinarith [sq_nonneg (‖x‖ - 1), pow_le_pow_left₀ (norm_nonneg y) hxy 2]
  constructor
  · rw [div_le_iff₀ hc, mul_comm]
    exact h p _ (by linarith [norm_add_le p k])
  · exact h _ p (by simpa using (norm_sub_le (p + k) k).trans (add_le_add le_rfl hk))

open Auxiliary265 (nsq nsq_const_mul nsq_add_le)

end
end ShiftedRunFrequencyTails
end Auxiliary2974

end Z6
