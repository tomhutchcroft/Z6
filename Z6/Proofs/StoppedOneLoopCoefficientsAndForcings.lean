module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding

/-!
# Stopped one-loop coefficients and forcings

The common rank and large-range threshold combine the loss estimates and scalar forcing estimates
on the stopped interval.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace Auxiliary572

/-- Restrict the H5 entry estimates to a smaller upper rank. -/
theorem entryFixedRank_antitone {Cboundary : ℝ} {R R' : ℕ} {ν γ c : ℝ} {order : ℕ} {C : ℝ}
    {L : ℕ} (hR : R' ≤ R) (h : EntryFixedRank Cboundary R ν γ c order C L) :
    EntryFixedRank Cboundary R' ν γ c order C L := by
  rcases h with ⟨hν, hc, hγ, horder, hhistory⟩
  refine ⟨hν, hc, hγ, horder, ?_⟩
  intro β hβ hs ht
  obtain ⟨htop, hcycle, hloss⟩ := hhistory β hβ hs ht
  refine ⟨?_, ?_, ?_⟩
  · intro k _ hk hrank
    exact htop k hk (hrank.trans hR)
  · refine ⟨hcycle.1, ?_⟩
    intro r _ hr hrank
    exact hcycle.2 r hr (hrank.trans hR)
  · intro n _ hrank
    exact hloss n (hrank.trans hR)

end Auxiliary572

end Z6
