module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.FlowVariables
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux

/-!
# Elementary facts for the cutoff sandwich

Nonnegativity of the shared boundary and of the exposure unit, monotonicity of the exposure sum,
and connectivity of cycles and paths.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary164

/-- The shared boundary is nonnegative. -/
theorem shared_boundary_nonneg (L : ℕ) (g : ContactGraph) (A : (Fin g.n → Finset (Fin 6 → ℤ))) :
    0 ≤ sharedBoundary L g A := by
  let even := g.parityClass false
  have hfin (i : Fin g.n) := (Auxiliary57.mergeRate_lt_top L (A i) (g.oddUnion A)).ne
  have hle : mergeRate L (g.evenUnion A) (g.oddUnion A) ≤
      ∑ i ∈ even, mergeRate L (A i) (g.oddUnion A) := by
    let w := fun x : (Fin 6 → ℤ) => ∑' y : (↑(g.oddUnion A) : Set (Fin 6 → ℤ)),
      ENNReal.ofReal (interaction L ((y : (Fin 6 → ℤ)) - x))
    change (∑' x : (↑(g.evenUnion A) : Set (Fin 6 → ℤ)), w x) ≤
      ∑ i ∈ even, ∑' x : (↑(A i) : Set (Fin 6 → ℤ)), w x
    have he : (↑(g.evenUnion A) : Set (Fin 6 → ℤ)) = ⋃ i ∈ even, (↑(A i) : Set (Fin 6 → ℤ)) := by
      ext x
      simp [ContactGraph.evenUnion, even, ContactGraph.parityClass]
    rw [he]
    exact tsum_biUnion_le w even _
  have hf : (∑ i ∈ even, mergeRate L (A i) (g.oddUnion A)) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun i _ => hfin i
  unfold sharedBoundary
  exact sub_nonneg.mpr (ENNReal.toReal_mono hf hle)

/-- The tilt is at most one. -/
theorem tilt_le_one (L : ℕ) (β : ℝ≥0) (g : ContactGraph)
    (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    Real.exp (-(β : ℝ) * sharedBoundary L g A) ≤ 1 :=
  Real.exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr β.coe_nonneg) (shared_boundary_nonneg L g A))

/-- The exposure unit is nonnegative below the critical intensity. -/
theorem exposureUnit_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (a : Fin g.n → ℕ) : 0 ≤ exposureUnit L β g a := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hG : 0 ≤ flowG L β := flowG_nonneg (by simpa using hβ)
  have hlam : 0 ≤ flowLambda L β := by
    unfold flowLambda continuumC4 flowV flowS xiSqReal zetaReal
    have h1 : 0 ≤ (volumeSecondMoment L (β : ℝ).toNNReal).toReal := ENNReal.toReal_nonneg
    have h2 : 0 ≤ (spatialSecondMoment L (β : ℝ).toNNReal).toReal := ENNReal.toReal_nonneg
    have := Real.pi_pos
    positivity
  have hζ : 0 ≤ zetaReal L β := by
    unfold zetaReal
    exact div_nonneg ENNReal.toReal_nonneg hχ.le
  unfold exposureUnit cycleUnitU cycleUnitT
  have := zpow_nonneg hζ (((∑ i, a i : ℕ) : ℤ) - 2)
  split_ifs <;> positivity

/-- The exposure sum is monotone in the test. -/
theorem exposure_mono (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (r : Fin g.n)
    (law η) (d : Fin g.n → ℕ) (F G : LabelledTest g d)
    (h : ∀ e A l v, F e A l v ≤ G e A l v) :
    exposureSum L β g r law η d F ≤ exposureSum L β g r law η d G := by
  apply lintegral_mono
  intro ω
  apply tsum_le_tsum
  intro A
  dsimp only
  split_ifs
  · apply ENNReal.div_le_div_right
    apply tsum_le_tsum
    intro l
    apply tsum_le_tsum
    intro v
    exact mul_le_mul_right (h _ _ _ _) _
  · exact le_rfl

end Auxiliary164
end Z6
