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

Conditional on the four input statements.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2988
namespace ShiftedRunFrequencyTails
open Auxiliary1208 (Freq Site Shape prob volume_sum)

variable {L : ℕ} {β : ℝ≥0}

noncomputable section

@[expose] def term (L : ℕ) (β : ℝ≥0) (θ : Freq) (A C : Shape) (z : Site) : ℂ :=
  mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) /
    ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)

@[expose] def energy (L : ℕ) (β : ℝ≥0) (θ : Freq) : ℝ≥0∞ :=
  ∑' A : Shape, ∑' C : Shape, prob L β A * prob L β C * ‖∑' z, term L β θ A C z‖ₑ ^ 2

private theorem freq_add (θ θ' : Freq) :
    torusFreqNorm (θ + θ') ≤ torusFreqNorm θ + torusFreqNorm θ' := by
  unfold torusFreqNorm
  rw [← mul_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  let a : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 (fun i => ‖θ i‖)
  let b : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 (fun i => ‖θ' i‖)
  have h := norm_add_le a b
  simp only [EuclideanSpace.norm_eq, a, b, PiLp.add_apply, Real.norm_eq_abs, abs_norm, sq_abs] at h
  refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)) h
  exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2

private theorem freq_shift {ξ : ℝ} (hξ : 0 < ξ) (p k : Freq)
    (hk : torusFreqNorm k * ξ ≤ 1) :
    torusFreqNorm (p + k) * ξ ≤ torusFreqNorm p * ξ + 1 ∧
    torusFreqNorm p * ξ ≤ torusFreqNorm (p + k) * ξ + 1 := by
  have h (u v : Freq) (hv : torusFreqNorm v * ξ ≤ 1) :
      torusFreqNorm (u + v) * ξ ≤ torusFreqNorm u * ξ + 1 := by
    refine (mul_le_mul_of_nonneg_right (freq_add u v) hξ.le).trans ?_
    rw [add_mul]
    exact add_le_add le_rfl hv
  have hneg : torusFreqNorm (-k) = torusFreqNorm k := by simp [torusFreqNorm]
  exact ⟨h p k hk, by simpa using h (p + k) (-k) (by rwa [hneg])⟩

private theorem radii {d : ℝ} (hd : 0 < d) (h1 : d ≤ 1)
    (h : d ≤ (1 / 2 : ℝ) ^ (1000000 : ℝ)) :
    2 ≤ d ^ (-0.000001 : ℝ) ∧ 2 ≤ d ^ (-1 / 128 : ℝ) := by
  have hi : 2 ≤ d ^ (-0.000001 : ℝ) := by
    have hh := Real.rpow_le_rpow_of_nonpos hd h (by norm_num : (-0.000001 : ℝ) ≤ 0)
    rw [← Real.rpow_mul (by norm_num), show (1000000 : ℝ) * -0.000001 = -1 by norm_num,
      Real.rpow_neg_one] at hh
    simpa using hh
  exact ⟨hi, hi.trans (Real.rpow_le_rpow_of_exponent_ge hd h1 (by norm_num))⟩

private theorem annular_decay {d x : ℝ} (hd : 0 < d) (h1 : d ≤ 1)
    (hx : d ^ (-1 / 128 : ℝ) / 2 ≤ x) :
    (1 / (1 + x ^ 2 / 12)) ^ 2 ≤ 2304 * d ^ (1 / 288 : ℝ) := by
  have hl : 0 < d ^ (-1 / 128 : ℝ) / 2 := by positivity
  have hh : 1 / (1 + x ^ 2 / 12) ≤ 48 / (d ^ (-1 / 128 : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [pow_le_pow_left₀ hl.le hx 2]
  refine (pow_le_pow_left₀ (by positivity) hh 2).trans ?_
  rw [div_pow, ← pow_mul, ← Real.rpow_mul_natCast hd.le, div_eq_mul_inv, ← Real.rpow_neg hd.le,
    show (48 : ℝ) ^ 2 = 2304 by norm_num]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd h1 (by norm_num))
    (by norm_num)

open Auxiliary265 (nsq nsq_const_mul nsq_add_le)

@[expose] def op (L : ℕ) (β : ℝ≥0) (θ : Freq) :=
  ⨆ (v : clusterHilbert L β θ) (_ : Auxiliary1208.sq L β v.val ≤ 1),
    (Auxiliary1208.sq L β (markedBlock L β (fun _ _ _ _ => 1) v.val)) ^ (1 / 2 : ℝ)

end
end ShiftedRunFrequencyTails
end Auxiliary2988

end Z6
