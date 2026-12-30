module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.ChiBijection
import Z6.Assembly.MomentGenerator
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.DyadicAttachmentRowMassOfInputsAux
import Z6.Proofs.DyadicAttachmentRowMassOfInputsAux2

/-!
# The dyadic attachment row mass

Dominate each block of the positive deleted source by twice the deleted two-point function at
the block end, so that the row is at most twice the constant-test exploration rate. For blocks
at most half the susceptibility, the earlier-intensity exploration estimate with constant test
`g = 1` and `M_g = C ζ` (volume moments, restoration and rerooting) gives the bound. For later
blocks, monotonicity in the intensity reduces the rate to the first attachment moment, whose
volume-biased mean is controlled by `Ê D₁ = 1`, the variance bound `η₁ ≤ λ` and the volume
moments.
-/

public section

open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2098

theorem early_arith {d G z ζ x c Ce Cρ Cm Λ P Q R : ℝ} (hc : 0 < c) (hd : 0 ≤ d)
    (hdG : d ≤ G / c) (hG : 0 < G) (hz : 0 < z) (hζ : 0 < ζ) (hx : 0 < x)
    (hCρ : 0 ≤ Cρ) (hCm : 0 < Cm) (hP : 1 ≤ P) (hxQ : x * Q ≤ z)
    (hR : R ≤ Q * d) :
    2 * (Ce * G * z * (Cm * ζ) * P + Cρ * Λ ^ 2 * x * (Cm * ζ) * R) ≤
      2 * (Ce * Cm + Cρ * Λ ^ 2 * Cm / c) * P * G * z * ζ := by
  have herr : x * R ≤ z * (G / c) := by
    calc x * R ≤ x * (Q * d) := mul_le_mul_of_nonneg_left hR hx.le
      _ = (x * Q) * d := by ring
      _ ≤ z * (G / c) := mul_le_mul hxQ hdG hd hz.le
  have hT2 : Cρ * Λ ^ 2 * x * (Cm * ζ) * R ≤ (Cρ * Λ ^ 2 * Cm / c) * (P * G * z * ζ) := by
    calc Cρ * Λ ^ 2 * x * (Cm * ζ) * R = (Cρ * Λ ^ 2 * Cm * ζ) * (x * R) := by ring
      _ ≤ (Cρ * Λ ^ 2 * Cm * ζ) * (z * (G / c)) :=
          mul_le_mul_of_nonneg_left herr (by positivity)
      _ = (Cρ * Λ ^ 2 * Cm / c) * (1 * G * z * ζ) := by ring
      _ ≤ (Cρ * Λ ^ 2 * Cm / c) * (P * G * z * ζ) := by gcongr
  have hT1 : Ce * G * z * (Cm * ζ) * P = (Ce * Cm) * (P * G * z * ζ) := by ring
  calc 2 * (Ce * G * z * (Cm * ζ) * P + Cρ * Λ ^ 2 * x * (Cm * ζ) * R)
      ≤ 2 * ((Ce * Cm) * (P * G * z * ζ) + (Cρ * Λ ^ 2 * Cm / c) * (P * G * z * ζ)) := by
        rw [hT1]; gcongr
    _ = _ := by ring

theorem late_arith {d G z ζ x Cv P : ℝ} (hG : 0 < G) (hz : 0 < z) (hζ : 0 < ζ)
    (hCv : 0 < Cv) (hd : 0 ≤ d) (hd1 : d ≤ 1) (hP : 1 ≤ P) (hxz : x < 2 * z) :
    2 * (G * x * ζ * (Cv + Cv + d)) ≤ 4 * (2 * Cv + 1) * P * G * z * ζ := by
  calc 2 * (G * x * ζ * (Cv + Cv + d)) ≤ 2 * (G * (2 * z) * ζ * (Cv + Cv + 1)) := by
        gcongr
    _ = 4 * (2 * Cv + 1) * (1 * G * z * ζ) := by ring
    _ ≤ 4 * (2 * Cv + 1) * (P * G * z * ζ) := by gcongr
    _ = _ := by ring

end Auxiliary2098

end Z6
