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
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
public import Z6.External.Russo

/-!
# Strict improvement of the stopped constant bound on B

The bulk and last-unit inputs each supply a threshold, and the minimum of the two is used.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

/-- The uniform improvement uses clock_constant_B_bulk_improvement and
clock_constant_B_last_unit_improvement. -/
theorem clock_stopped_constant_B_improvement_of_inputs_v2
    (h_clock_constant_B_bulk_improvement :
      ∀ (δ c₀ Ce Cboundary Cb CopAbs ε ς W P wide : ℝ)
        (rankMax : ℕ) (K K' : ℕ → ℝ)
        (q : ℕ) (_hq : IsClockCutOrder q) (_hrank : clockMaxRank q ≤ rankMax)
        (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (Bbar : ℝ) (_hBbar : 0 < Bbar),
        ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
        ∀ (γ ce Cfixed : ℝ), 0 < γ → 0 < ce → 0 < Cfixed →
        ∀ (h r N : ℕ)
        (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
        1 ≤ profileOrder →

        ∀ a : ℝ, 2 / 3 < a → a < 1 → ∃ m₀ : ℕ, 1 ≤ m₀ ∧
        ∀ mBase ≥ m₀, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
          let M_B := 4 * Bbar
          EntryHistoryFull δ (max 2 M_B) c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
            rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
            CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
            flowB L β₀ ≤ Bbar) →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T - 1 →
            flowB L β ≤ (3 / 2) * Bbar)
    (h_clock_constant_B_last_unit_improvement :
      ∀ (δ c₀ Ce Cboundary Cb CopAbs ε ς W P wide : ℝ)
        (rankMax : ℕ) (K K' : ℕ → ℝ)
        (q : ℕ) (_hq : IsClockCutOrder q) (_hrank : clockMaxRank q ≤ rankMax)
        (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
        (Bbar : ℝ) (_hBbar : 0 < Bbar),
        ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
        ∀ (γ ce Cfixed : ℝ), 0 < γ → 0 < ce → 0 < Cfixed →
        ∀ (h r N : ℕ)
        (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
        1 ≤ profileOrder →

        ∃ C > (0 : ℝ), ∀ a : ℝ, 2 / 3 < a → a < 1 → ∃ m₀ : ℕ, 1 ≤ m₀ ∧
        ∀ mBase ≥ m₀, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
          let M_B := 4 * Bbar
          EntryHistoryFull δ (max 2 M_B) c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
            rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
            CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
          ClockStoppedBounds L δ M_B (entryS0 L) T →
          ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
          flowB L β₀ ≤ Bbar →
          let lamStar := flowLambda L β₀
          0 < lamStar ∧ Real.exp (C * lamStar) ≤ 4 / 3 ∧
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            max (entryS0 L) (T - 1) ≤ flowTime L β → flowTime L β ≤ T →
            let logB : ℝ → ℝ := fun b => Real.log (flowB L b)
            0 < flowB L β ∧ DifferentiableWithinAt ℝ logB (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
            0 < derivWithin (flowTime L) (Set.Ici 0) β ∧
            timeDeriv L logB β = vRate L β / 2 - gRate L β ∧
            |timeDeriv L logB β| ≤ C * lamStar ∧ flowB L β ≤ M_B / 2)
    (δ c₀ Ce Cboundary Cb CopAbs ε ς W P wide : ℝ)
    (rankMax : ℕ) (K K' : ℕ → ℝ)
    (q : ℕ) (hq : IsClockCutOrder q) (hrank : clockMaxRank q ≤ rankMax)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Bbar : ℝ) (hBbar : 0 < Bbar) :
    ∃ τe₀ > (0 : ℝ), ∀ τ : ℝ, 0 < τ → τ ≤ τe₀ →
    ∀ (γ ce Cfixed : ℝ), 0 < γ → 0 < ce → 0 < Cfixed →
    ∀ (h r N : ℕ)
    (Klook : ℝ) (profileOrder : ℕ) (Cσ Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
    (CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ),
    1 ≤ profileOrder →

    ∀ a : ℝ, 2 / 3 < a → a < 1 → ∃ m₀ : ℕ, 1 ≤ m₀ ∧
    ∀ mBase ≥ m₀, ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      let M_B := 4 * Bbar
      EntryHistoryFull δ (max 2 M_B) c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
        rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
        flowB L β₀ ≤ Bbar) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        flowB L β ≤ M_B / 2 := by
  obtain ⟨τb, hτb, bulk⟩ := h_clock_constant_B_bulk_improvement
    δ c₀ Ce Cboundary Cb CopAbs ε ς W P wide rankMax K K' q hq hrank hδ hc₀ hc₀₁ Bbar hBbar
  obtain ⟨τl, hτl, last⟩ := h_clock_constant_B_last_unit_improvement
    δ c₀ Ce Cboundary Cb CopAbs ε ς W P wide rankMax K K' q hq hrank hδ hc₀ hc₀₁ Bbar hBbar
  refine ⟨min τb τl, lt_min hτb hτl, ?_⟩
  intro τ hτ hτm γ ce Cfixed hγ hce hCf h r N Klook profileOrder Cσ Cop Cprofile Cmark Cform
    CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs hOrder a ha ha'
  obtain ⟨mBulk, hmBulk, bulk⟩ := bulk τ hτ (hτm.trans (min_le_left _ _)) γ ce Cfixed hγ hce hCf
    h r N Klook profileOrder Cσ Cop Cprofile Cmark Cform CI Cweak radius₁ a₁ radius₂ a₂ cut
    Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs hOrder a ha ha'
  obtain ⟨C, _, lastUnit⟩ := last τ hτ (hτm.trans (min_le_right _ _)) γ ce Cfixed hγ hce hCf
    h r N Klook profileOrder Cσ Cop Cprofile Cmark Cform CI Cweak radius₁ a₁ radius₂ a₂ cut
    Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs hOrder
  obtain ⟨mLast, _, lastBound⟩ := lastUnit a ha ha'
  refine ⟨max mBulk mLast, hmBulk.trans (le_max_left _ _), ?_⟩
  intro mBase hm
  obtain ⟨LBulk, hLBulk, bulkL⟩ := bulk mBase (max_le_iff.mp hm).1
  obtain ⟨LLast, _, lastL⟩ := lastBound mBase (max_le_iff.mp hm).2
  refine ⟨max LBulk LLast, hLBulk.trans (le_max_left _ _), ?_⟩
  intro L hL T M_B history stopped entry β hβ ht hT
  obtain ⟨hLB, hLL⟩ := max_le_iff.mp hL
  rcases le_total (flowTime L β) (T - 1) with hbulk | hlast
  · refine (bulkL L hLB T history stopped entry β hβ ht hbulk).trans ?_
    change (3 / 2 : ℝ) * Bbar ≤ 4 * Bbar / 2
    linarith only [hBbar]
  · obtain ⟨β₀, hβ₀, ht₀⟩ := Auxiliary415.exists_start (hLBulk.trans hLB)
      (show 0 ≤ entryS0 L from sq_nonneg (entryR L))
    have window := (lastL L hLL T history stopped β₀ hβ₀ ht₀ (entry β₀ hβ₀ ht₀)).2.2
    obtain ⟨_, _, _, _, _, _, hB⟩ := window β hβ (max_le ht hlast) hT
    exact hB

end Z6
