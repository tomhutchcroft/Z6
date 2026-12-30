module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Defs.EntryStanding
import Z6.Assembly.PhiBounds
import Z6.External.YoungConvolution
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Proofs.TwoPointDerivPivotalAux

/-!
# Crude normalized exploration rate

Restore the deleted cluster at the terminal intensity. Use Young's inequality with the normalized
two-point function before applying the unrefined tree norm.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary2981

private abbrev Site := Fin 6 → ℤ

-- Choose the output exponent for Young so that the tree sees an exponent above three. At moment
-- order one the full two-point function gives a pointwise majorant.
set_option linter.unusedVariables false in
theorem aux27_explorationRateNorm_add (L : ℕ) (βy β : ℝ≥0) (g₁ g₂ : (Fin 6 → ℤ) → ℝ≥0∞)
    (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    explorationRateNorm L βy β (fun x => g₁ x + g₂ x) C w =
      explorationRateNorm L βy β g₁ C w + explorationRateNorm L βy β g₂ C w := by
  unfold explorationRateNorm explorationRate
  by_cases hC : C.Finite
  · lift C to Finset Site using hC
    simp only [finLift_coe, mul_add, tsum_add]
  · simp [finLift, hC]

/- The stopped range has 0 < λ ≤ 1.
If N(g) ≤ λ^P' and P' ≥ P + D₀, the bound gives C λ^(P' - D₀) ≤ C λ^P.
If N(g_lo) ≤ λ^B N(g) and B ≥ D₀ + η with η > 0, the bound for g_lo
gives C λ^(B - D₀) N(g) ≤ C λ^(-η) N(g).
-/

end Auxiliary2981
end Z6
