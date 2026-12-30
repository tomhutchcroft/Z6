module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Statements.IsISELaw
public import Z6.Proofs.IndividualOpenPathLawsOnHistoryOfInputsAux
public import Z6.Proofs.IndividualOpenPathLawsOnHistoryLossAux

/-! # The deletion loss of the individual open paths on a history window -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2788

set_option linter.unusedVariables false in
/-- The deletion loss on the history window, as the window family -/
theorem loss_fam
    (h_odd_first_path_shared_boundary_bound_on_history : Auxiliary2788.BoundaryPrem)
    (h_labelled_parity_exchange : Auxiliary2788.ParityPrem)
    (h_odd_first_distinct_graph_comparison : Auxiliary2788.OddFirstPrem)
    (h_conditional_alternating_exposure_chain : Auxiliary2788.ChainPrem)
    (n : ℕ) (hn : 2 ≤ n) (heven : Even n) {K₀ c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair Csmall : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hcoef : Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Auxiliary2762.CoefQ n))
    (hup : Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Auxiliary2762.UpQ n))
    (halt : Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Auxiliary2788.AltQ n))
    (hsmall : Auxiliary2721.Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Auxiliary2762.SmallQ 3 n (Auxiliary2762.gam n))) :
    Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (Auxiliary2762.LossQ n) := by
  intro M
  have hall : ∀ i, Auxiliary2721.Fam' K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (parts n i) := by
    rintro (_ | ⟨_ | _, _ | _⟩)
    exacts [bd_fam h_odd_first_path_shared_boundary_bound_on_history n hn hK₀ hc₀ hC₀, hcoef, hup,
      halt, Auxiliary2721.fam_to_fam' hsmall]
  obtain ⟨J, hJ, K₁, hK₁, j₀, hj₀, hj₀1, Cf, hCf, H⟩ := Auxiliary2721.fam_uniform (parts n) hall M
  have hC1 : 0 < 1 / (C₀ + 1) := by positivity
  refine ⟨J, hJ, K₁, hK₁, Cf (some (true, false)) + (Cf (some (false, false)) +
      n * Cf (some (false, true)) + Cf (some (true, true))) + Cf none / Real.sqrt c₀, by
      have := hCf none; have := hCf (some (false, false)); have := hCf (some (false, true))
      have := hCf (some (true, false)); have := hCf (some (true, true))
      positivity,
    min j₀ (1 / (C₀ + 1)), ⟨lt_min hj₀ hC1, (min_le_left _ _).trans_lt hj₀1⟩, ?_⟩
  intro L a b j β hL hjj ctx
  obtain ⟨hj, hj1, hl, hl1, -, hβ⟩ :=
    Auxiliary2747.good_of_ctx hc₀ hC₀ (hjj.trans_le (min_le_right _ _)) ctx
  have h := H L a b j β hL (hjj.trans_le (min_le_left _ _)) ctx
  have hGc : c₀ ≤ flowG L β := by
    obtain ⟨-, -, -, blk, -, -, hS, -⟩ := ctx
    exact (blk β hS).2.2.1
  exact loss_point h_labelled_parity_exchange h_odd_first_distinct_graph_comparison
    h_conditional_alternating_exposure_chain n hn hL (hCf _) (hCf _) (hCf _) (hCf _) (hCf _) hc₀
    hj hj1 hl hl1 hGc hβ (h (some (false, false))) (h (some (false, true)))
    (h (some (true, false))) (h (some (true, true))) (h none)

end Auxiliary2788
end Z6
