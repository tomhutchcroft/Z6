module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Evolution.PhiBounds
public import Z6.Foundations.FourierMarkNorm

/-! # Assembly of the bounds on the normalized Fourier transform -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Bounds on `φ_k`.** Below `β_c`, for every frequency, `0 ≤ φ_k ≤ 1` and `φ_k ≥ e^(-β)/χ > 0`. -/
theorem phi_bounds {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    0 ≤ phi L β θ ∧ phi L β θ ≤ 1 ∧ 0 < Real.exp (-(β : ℝ)) / chiReal L β ∧
      Real.exp (-(β : ℝ)) / chiReal L β ≤ phi L β θ :=
  phi_bounds_of_inputs (fun _L _β hβ' θ' => fourier_mark_norm hβ' θ') hL hβ θ

end Z6

end
