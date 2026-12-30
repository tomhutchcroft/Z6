module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

@[expose] public noncomputable section

namespace Z6

/-- The massive profile
`F(z) = (27 / π³) ∫_0^∞ s⁻³ e^{-3/s - z² s} ds`,
the limit of the rescaled two-point function at distance `z` correlation lengths. The integral
converges for every real `z`, and `F(0) = 3 / π³`. The function is even, positive and continuous, is
nonincreasing on `[0, ∞)`, and tends to zero at infinity. See `Z6.TwoPoint.Corollaries` for the
proofs. -/
def massiveProfile (z : ℝ) : ℝ :=
  27 / Real.pi ^ 3 * ∫ s in Set.Ioi (0 : ℝ), s ^ (-3 : ℤ) * Real.exp (-3 / s - z ^ 2 * s)

end Z6

end
