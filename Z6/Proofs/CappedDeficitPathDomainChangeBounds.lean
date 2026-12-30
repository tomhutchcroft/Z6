module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.CappedDeficitPathDomainChangeBoundsAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Capped deficit path domain changes

The additive identity controls the scalar sum by its two positive terms. Domain order before
taking the norm gives the same inequality for phases. This proves the displayed estimates with
constant one, without needing the separate estimate on the sum of the pair tests.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6
namespace Auxiliary1299

private theorem normalize (n : ℕ) [NeZero n] (α : ℝ) {G χ l z : ℝ}
    (hg : 0 < G) (hx : 0 < χ) (hl : 0 < l) (hz : 0 < z) {u v : ℝ≥0∞}
    (h : u ≤ ENNReal.ofReal ((G * χ * l ^ (-α)) ^ (n - 1)) *
      (ENNReal.ofReal (G * χ) ^ 2 * ENNReal.ofReal z) * v) :
    u / ENNReal.ofReal (G ^ (n + 2) * χ ^ (n + 3) * z) ≤
      ENNReal.ofReal (l ^ (-((n - 1 : ℕ) : ℝ) * α)) * (v / ENNReal.ofReal (G * χ ^ 2)) := by
  have he : ((G * χ * l ^ (-α)) ^ (n - 1) * ((G * χ) ^ 2 * z)) /
      (G ^ (n + 2) * χ ^ (n + 3) * z) = l ^ (-((n - 1 : ℕ) : ℝ) * α) / (G * χ ^ 2) := by
    rw [show -((n - 1 : ℕ) : ℝ) * α = -α * ((n - 1 : ℕ) : ℝ) by ring,
      Real.rpow_mul hl.le, Real.rpow_natCast,
      div_eq_div_iff (by positivity) (by positivity)]
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    rw [Nat.succ_sub_one, mul_pow, mul_pow, Nat.succ_eq_add_one]
    ring
  refine (ENNReal.div_le_div_right h _).trans_eq ?_
  rw [← ENNReal.ofReal_pow (mul_pos hg hx).le,
    ← ENNReal.ofReal_mul (sq_nonneg _), ← ENNReal.ofReal_mul (by positivity),
    mul_comm _ v, mul_div_assoc, ← ENNReal.ofReal_div_of_pos (by positivity), he,
    ENNReal.ofReal_div_of_pos (by positivity)]
  simp only [div_eq_mul_inv]
  ac_rfl

private theorem first (a b w g x : ℝ≥0∞) (hg : g ≠ 0) (hgt : g ≠ ⊤) :
    w * b * (g * a * x) + w * b * (g * a * x) ≤
      g ^ 2 * a * (b * (2 * (w / g) * x + a / b * x ^ 2)) := by
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right (le_add_right le_rfl) _) _)
  apply le_of_eq
  calc
    _ = (w / g * g) * b * (g * a * x) + (w / g * g) * b * (g * a * x) := by
      rw [ENNReal.div_mul_cancel hg hgt]
    _ = _ := by ring

private theorem second (a b w g z x y : ℝ≥0∞) (hg : g ≠ 0) (hgt : g ≠ ⊤)
    (hz : z ≠ 0) (hzt : z ≠ ⊤) :
    w * b * (g * z * a * y) + w * b ^ 2 * (g * a * x) ≤
      g ^ 2 * z * a * (b * (w / g * y + w / g * (b / z) * x + a / b * x * y)) := by
  refine le_trans ?_ (mul_le_mul_right (mul_le_mul_right (le_add_right le_rfl) _) _)
  apply le_of_eq
  calc
    _ = (w / g * g) * b * (g * z * a * y) +
        (w / g * g) * b * (b / z * z) * (g * a * x) := by
      rw [ENNReal.div_mul_cancel hg hgt, ENNReal.div_mul_cancel hz hzt, sq, mul_assoc w b b]
    _ = _ := by ring

private theorem marked (a b w g z x : ℝ≥0∞) (hg : g ≠ 0) (hgt : g ≠ ⊤)
    (hz : z ≠ 0) (hzt : z ≠ ⊤) :
    a * (w * b * (g * a * x) + w * b * (g * a * x)) ≤
      g ^ 2 * z * a * (b * (a / z * (2 * (w / g) * x + a / b * x ^ 2))) := by
  refine (mul_le_mul_right (first a b w g x hg hgt) a).trans_eq ?_
  calc
    _ = (a / z * z) * (g ^ 2 * a * (b * (2 * (w / g) * x + a / b * x ^ 2))) := by
      rw [ENNReal.div_mul_cancel hz hzt]
    _ = _ := by ac_rfl

end Auxiliary1299

open Auxiliary1299

-- Each pair bound here is proved separately, before taking the sum.
end Z6
