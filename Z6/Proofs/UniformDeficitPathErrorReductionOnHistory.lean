module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Proofs.UniformDeficitPathErrorReductionOnHistoryAux3
import Z6.Proofs.UniformDeficitPathErrorReductionAltAux2
import all Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux

/-!
# Uniform path errors on a history

The history directly supplies the moment and pair hypotheses. Apply the positive estimates
pointwise, take a maximum over ranks (including rank one for the clocks), then use the rank and
clock projections from the stopped proof. The exponent is fixed independently of the history
constants.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary2991.UniformDeficitPathErrorReductionOnHistory
open Auxiliary1100

private theorem clockBound {d : Params} {J L : ℕ} {β : ℝ≥0} {j C : ℝ}
    (h : Data d J L β j) (hC : 0 < C)
    (hm : major L β (0 : Fin 1) 0 (C * flowLambda L β ^ gainPower))
    (Q : ℕ) (hQ : gainPower / 2 + 2 ≤ gainPower / 2 * Q) :
    clockRhoH L β / (gx L β * cycleUnitU L β 2) +
      clockRhoM L β / (gx L β * cycleUnitU L β 2 * zetaReal L β) ≤
      (13 * C + 4 * (momentRatio L β Q / d.c₀ ^ 2)) * flowLambda L β ^ (gainPower / 2) := by
  have hz : 0 ≤ momentRatio L β Q := by
    unfold momentRatio
    have := h.hz
    have := h.hx
    positivity
  have hl := h.hl
  have hc : 0 < gainPower := by norm_num [gainPower, Auxiliary2977.PathErrorMajorantsAfterTruncationChoice.ca]
  have ht := Real.rpow_pos_of_pos hl (-(gainPower/2))
  have hx := clock_projection h.hL h.hb hl hm
  rw [mul_div_assoc] at hx
  have hu := hx.trans (add_le_add_right (mul_le_mul_right (cap_pair h.hL h.hb hl hm ht Q) 4) _)
  have hgp := h.hg
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  refine le_trans hu (le_trans ?_ (ENNReal.ofReal_le_ofReal
    (cap_arith hl h.small hc hC d.hc h.growth hz hQ)))
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 5), ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 4),
    ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) ht.le)]
  simp only [ENNReal.ofReal_ofNat, le_refl]

private theorem uniform (d : Params) (rankMax : ℕ) :
    ∃ J : ℕ, 1 ≤ J ∧ ∃ C > (0 : ℝ), ∀ {L : ℕ} {β : ℝ≥0} {j : ℝ},
      Data d J L β j →
      let bound := C * j ^ (gainPower / 2)
      clockRhoH L β / (gx L β * cycleUnitU L β 2) +
        clockRhoM L β / (gx L β * cycleUnitU L β 2 * zetaReal L β) ≤ bound ∧
      ∀ (n : ℕ) [NeZero n], n ≤ rankMax → atRank L β n bound := by
  classical
  have hc : 0 < gainPower := by norm_num [gainPower, Auxiliary2977.PathErrorMajorantsAfterTruncationChoice.ca]
  obtain ⟨Q,hQ⟩ := exists_nat_ge ((gainPower/2 + 2) / (gainPower/2))
  have hQ' := (div_le_iff₀' (by positivity : 0 < gainPower/2)).mp hQ
  choose N D hD hN using fun x : Fin (rankMax+1) => rankMajor d (x.val+1)
  obtain ⟨C,hC,hDC⟩ := Auxiliary1100.max_pos D hD
  let J := max (Q + 2) (Finset.univ.sup N)
  let Z := |d.Cmom (Q + 2)|
  let F := 13 * C + 4 * (Z / d.c₀ ^ 2)
  have hz : 0 ≤ Z := abs_nonneg _
  have hF : 0 < F := by unfold F; positivity
  have hCp := d.hC
  refine ⟨J, (by omega : 1 ≤ Q + 2).trans (le_max_left _ _),
    F * d.C₀ ^ (gainPower / 2), by positivity, ?_⟩
  intro L β j h bound
  have key (x : Fin (rankMax + 1)) (k : Space) (hk : ‖k‖ * corrLength L β ≤ 1)
      (i : Fin (x.val + 1)) : major L β i k (C * flowLambda L β ^ gainPower) := by
    have hu : N x ≤ J := (Finset.le_sup (f := N) (Finset.mem_univ x)).trans (le_max_right _ _)
    exact major_mono (hN x hu h k hk i)
      (mul_le_mul_of_nonneg_right (hDC x) (Real.rpow_nonneg h.hl.le _))
  have hb : F * flowLambda L β ^ (gainPower / 2) ≤ bound := by
    refine (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow h.hl.le h.high (half_pos hc).le) hF.le).trans_eq ?_
    rw [Real.mul_rpow hCp.le h.hj.le, ← mul_assoc]
  constructor
  · have hZ : momentRatio L β Q ≤ Z :=
      (h.vol (Q + 2) (by omega) (le_max_left _ _)).2.1.trans (le_abs_self _)
    refine (clockBound h hC (key 0 0 (by simp) 0) Q hQ').trans (le_trans ?_ hb)
    exact mul_le_mul_of_nonneg_right (add_le_add_right (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right hZ (sq_nonneg _)) (by norm_num : (0:ℝ) ≤ 4)) _)
      (Real.rpow_nonneg h.hl.le _)
  · intro n hn hr
    have hCF : C ≤ F := by
      unfold F
      linarith only [hC, show 0 ≤ Z / d.c₀ ^ 2 by positivity]
    have hu : C * flowLambda L β ^ gainPower ≤ bound := (mul_le_mul hCF
      (Real.rpow_le_rpow_of_exponent_ge h.hl h.small (half_le_self hc.le))
      (Real.rpow_nonneg h.hl.le _) hF.le).trans hb
    cases n with
    | zero => exact (NeZero.ne 0 rfl).elim
    | succ m =>
      exact rank_bound h.hL h.hb h.hl ((mul_nonneg hC.le (Real.rpow_nonneg h.hl.le _)).trans hu)
        (fun k hk i => major_mono (key ⟨m, by omega⟩ k hk i) hu)

end Auxiliary2991.UniformDeficitPathErrorReductionOnHistory

end Z6
