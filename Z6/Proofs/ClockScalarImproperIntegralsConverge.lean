module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder

/-! # Clock scalar improper integrals converge -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

set_option linter.unusedVariables false in
/-- Both clock_h_positive_and_negative_parts_integrable and
clock_d_block_and_arbitrary_endpoint_convergence are applied at the supplied order. -/
theorem clock_scalar_improper_integrals_converge_of_inputs
    (h_clock_h_positive_and_negative_parts_integrable :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
        (rankFloor momentOrder profileOrder : ℕ) (Klook : ℝ) (hKlook : 0 ≤ Klook),
        1 ≤ profileOrder →
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
          let I₀ : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L ∧ entryS0 L ≤ flowTime L b}
          let density : ℝ → ℝ := fun b => flowLambda L b * (flowG L b * chiReal L b)
          IntegrableOn (fun b => density b * max (clockDiscrepancyH L b.toNNReal) 0) I₀ ∧
          IntegrableOn (fun b => density b * max (-clockDiscrepancyH L b.toNNReal) 0) I₀ ∧
          IntegrableOn (fun b => density b * |clockDiscrepancyH L b.toNNReal|) I₀)
    (h_clock_d_block_and_arbitrary_endpoint_convergence :
      ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
        (rankFloor momentOrder profileOrder : ℕ) (Klook : ℝ) (hKlook : 0 ≤ Klook),
        1 ≤ profileOrder →
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
          let I₀ : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L ∧ entryS0 L ≤ flowTime L b}
          let density : ℝ → ℝ := fun b => flowLambda L b * (flowG L b * chiReal L b)
          (∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
            flowTime L β₀ = entryS0 L →
            IntervalIntegrable (fun b => density b * clockDiscrepancyD L b.toNNReal)
              volume (β₀ : ℝ) (βt : ℝ)) ∧
          (∃ b : ℕ → ℝ≥0, StrictMono b ∧ (∀ j, (b j : ℝ≥0∞) < criticalIntensity L) ∧
            flowTime L (b 0) = entryS0 L ∧ 0 < flowLambda L (b 0) ∧
            (∀ j, flowLambda L (b j) = (2 : ℝ) ^ (- (j : ℝ)) * flowLambda L (b 0)) ∧
            Tendsto (fun j => flowTime L (b j)) atTop atTop ∧
            (∀ j, IntervalIntegrable (fun x => density x * clockDiscrepancyD L x.toNNReal)
              volume (b j : ℝ) (b (j + 1) : ℝ)) ∧
            Summable (fun j => |clockIntegralD L (flowTime L (b j)) (flowTime L (b (j + 1)))|) ∧
            (∀ j, BddAbove ((fun t => |clockIntegralD L (flowTime L (b j)) t|) ''
              Set.Icc (flowTime L (b j)) (flowTime L (b (j + 1))))) ∧
            Tendsto (fun j => sSup ((fun t => |clockIntegralD L (flowTime L (b j)) t|) ''
              Set.Icc (flowTime L (b j)) (flowTime L (b (j + 1))))) atTop (𝓝 0)) ∧
          ∃ Jd : ℝ, Tendsto (clockIntegralD L (entryS0 L)) atTop (𝓝 Jd))
    (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (rankFloor momentOrder profileOrder : ℕ) (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    1 ≤ profileOrder →
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      let I₀ : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L ∧ entryS0 L ≤ flowTime L b}
      let density : ℝ → ℝ := fun b => flowLambda L b * (flowG L b * chiReal L b)
      IntegrableOn (fun b => density b * |clockDiscrepancyH L b.toNNReal|) I₀ ∧
      (∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        IntervalIntegrable (fun b => density b * clockDiscrepancyD L b.toNNReal)
          volume (β₀ : ℝ) (βt : ℝ)) ∧
      ∃ Jd : ℝ, Tendsto (clockIntegralD L (entryS0 L)) atTop (𝓝 Jd) := by
  intro hprofileOrder
  obtain ⟨Lh, hLh, hH⟩ := h_clock_h_positive_and_negative_parts_integrable δ Bbar hδ hδ₁ hBbar
    rankFloor momentOrder profileOrder Klook hKlook hprofileOrder
  obtain ⟨Ld, _, hD⟩ := h_clock_d_block_and_arbitrary_endpoint_convergence δ Bbar hδ hδ₁ hBbar
    rankFloor momentOrder profileOrder Klook hKlook hprofileOrder
  refine ⟨max Lh Ld, hLh.trans (le_max_left _ _), fun L hL => ?_⟩
  have h := hH L ((le_max_left _ _).trans hL)
  have d := hD L ((le_max_right _ _).trans hL)
  exact ⟨h.2.2, d.1, d.2.2⟩

end Z6
