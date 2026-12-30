module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Filtered exterior volume and displacement

clk:exterior-cap
-/

public section

open MeasureTheory
open MeasureTheory Filter
open MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Pointwise
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary698

open scoped NNReal ENNReal Topology ContDiff

/-- The stopped comparison with the entry coupling makes the inverse clock at most one. -/
theorem scales {L : ℕ} {δ M c₀ T A : ℝ} {K K' : ℕ → ℝ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hA : 0 < A) (hlarge : ⌈c₀⁻¹ * (A + 1)⌉₊ ≤ L)
    (he : EntryHistory L δ M c₀ K K' T) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L ≤ flowTime L β) (ht : flowTime L β ≤ T)
    (hl : 0 < flowLambda L β) (hn : 0 < clockScale L β)
    (hr : 0 < (rangeCount L : ℝ) * flowG L β * chiReal L β)
    (hi : (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
      A * flowLambda L β ^ (1 : ℝ)) :
    flowLambda L β ≤ 1 ∧ 1 ≤ clockScale L β := by
  have hR : (L : ℝ) ≤ rangeCount L := by
    exact_mod_cast (show L ≤ rangeCount L by have := two_mul_le_rangeCount L; omega)
  have hR0 : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hbound : c₀⁻¹ * (A + 1) ≤ (rangeCount L : ℝ) :=
    (Nat.le_ceil _).trans ((Nat.cast_le.mpr hlarge).trans hR)
  have hsmall : (A + 1) * flowLambda L β ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left (Auxiliary269.lambda_le_of_stopped hL he hβ hs ht).2
      (by positivity : 0 ≤ A + 1)).trans ?_
    rw [entryJ, ← mul_assoc, ← div_eq_mul_inv, div_le_one hR0, mul_comm]
    exact hbound
  rw [Real.rpow_one] at hi
  constructor
  · nlinarith only [hsmall, mul_pos hA hl]
  · apply (inv_le_one₀ hn).mp
    linarith only [hi, hsmall, hl, inv_pos.mpr hr]

end Auxiliary698

end Z6
