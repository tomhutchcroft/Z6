module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Common.RootScore
public import Z6.Common.VarianceBudgetLsc
public import Z6.Proofs.BoxToLatticeChildrenSealParametric
public import Z6.Proofs.BoxToLatticeChildrenSealRootScore

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Common.ParametricScore

/-- Lower semicontinuity of the provisional variance budget on the subcritical intensities. The
proof uses: `φ_t(θ) > 0` below criticality, so `markRayleigh` divides by a positive quantity (the
singleton `A = 0` term gives `Ê|X|² ≥ P_t(K₀ = singleton 0)/χ > 0`); continuity, finiteness and
positivity of `χ` and finiteness of the moments `m₂, m₃` below criticality; continuity and
positivity of `flowG = χ'/χ²` on the window; and uniform integrability so that the Bochner means
`volumeBiasedReal` are not zero by convention. The Mathlib lemmas are `lowerSemicontinuous_tsum` and
`lowerSemicontinuousOn_iSup`. -/
theorem variance_budget_lowerSemicontinuousOn {L : ℕ} (hL : 1 ≤ L) :
    LowerSemicontinuousOn
      (fun b : ℝ => eta1 L b.toNNReal + eta2 L b.toNNReal +
        ⨆ θ : UnitAddTorus (Fin 6), markVariance L b.toNNReal θ)
      {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  exact variance_budget_lowerSemicontinuousOn_of_inputs
    (fun L hL p hp b hb U x hx F C hF hcont =>
      rootScore_param_continuousOn hL p hp hb U x hx F C hF hcont)
    (fun L hL k hk b hb => attachMoment_hasDerivWithinAt hL k hk hb)
    (fun L hL p hp F K hF U x hx β hβ =>
      Z6.Common.RootScore.rootScoreOffComplex_hasDerivWithinAt hL p hp K hF U x hx hβ)
    (fun L hL p hp F K hF β hβ =>
      Z6.Common.RootScore.rootScore_hasDerivWithinAt hL p hp K hF hβ) hL

end Z6.Common.ParametricScore
