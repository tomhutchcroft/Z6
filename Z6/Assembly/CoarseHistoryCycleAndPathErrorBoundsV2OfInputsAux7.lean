module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.RootedLaw
public import Z6.Assembly.CoarseHistoryCycleAndPathErrorBoundsV2OfInputsAux2
public import Z6.Assembly.CoarseHistoryCycleAndPathErrorBoundsV2OfInputsAux6
import Z6.Proofs.AlternatingMarkedTraceProfilesOnHistoryV2
import Z6.Assembly.UniformDeficitPathErrorReductionOnHistoryV2
import Z6.Assembly.PhasedPathRemainderSpatialBoundsOnHistoryV2
import Z6.Assembly.ClosingCycleWithShapeWeightBoundOnHistoryV2

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2725

theorem main_assembly (h_catalogue : H_catalogue) (h_scalar : H_scalar) (h_spatial : H_spatial)
    (K₀ c₀ C₀ A₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (hA₀ : 0 < A₀) (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ)
    (Cpiv : ℕ → ℝ) : Target K₀ c₀ C₀ A₀ Cmom Cpair Csmall Cpiv :=
  assembly @Z6.alternating_marked_trace_profiles_on_history_v2 h_catalogue h_scalar h_spatial
    @Z6.uniform_deficit_path_error_reduction_on_history_v2
    @Z6.phased_path_remainder_spatial_bounds_on_history_v2
    @Z6.closing_cycle_with_shape_weight_bound_on_history_v2
    K₀ c₀ C₀ A₀ hK₀ hc₀ hC₀ hA₀ Cmom Cpair Csmall Cpiv

end Auxiliary2725
end Z6
