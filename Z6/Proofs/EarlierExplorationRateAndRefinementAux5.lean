module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Window facts for the earlier exploration rate assembly -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1930

theorem facts_window (W δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hW : 0 < W) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) :
    ∃ c > (0 : ℝ), ∃ Lf : ℕ, ∀ L : ℕ, Lf ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        0 < flowLambda L β ∧ flowLambda L β ≤ 1 ∧ flowLambda L β ≤ c₀⁻¹ * entryJ L ∧
          0 < corrLength L β ∧ c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          c ^ 2 / 4 * (flowLambda L β ^ (0.287 : ℝ)) ^ 2 ≤ flowV L β := by
  obtain ⟨c, hc, _, -, _, -, _, -, Lw, hwin⟩ :=
    stopped_scale_window W 1 hW.le one_pos δ M c₀ K K' hc₀ hc₀1
  obtain ⟨L₁, hL₁⟩ := Auxiliary269.exists_entryJ_small hc₀ one_pos
  refine ⟨c, hc, max (max Lw L₁) 1, ?_⟩
  intro L hL T hEH β hβ hs hT
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  have hLw : Lw ≤ L := (le_max_left _ _).trans ((le_max_left _ _).trans hL)
  have hLL₁ : L₁ ≤ L := (le_max_right _ _).trans ((le_max_left _ _).trans hL)
  have hs0 := Auxiliary269.one_le_entryS0 hL1
  have hs' : entryS0 L / 2 ≤ flowTime L β := by linarith
  obtain ⟨hhalf, hlam⟩ := Auxiliary269.lambda_le_of_stopped hL1 hEH hβ hs hT
  obtain ⟨_, hd, hξ, -⟩ := Auxiliary269.stopped_facts hL1 hβ hhalf
  obtain ⟨-, -, -, hcG, hV, -⟩ := (hwin L hLw T hEH).2.2 β hβ hs' hT
  refine ⟨hd, hlam.trans (hL₁ L hLL₁ hL1), hlam, hξ, hcG, ?_⟩
  have hβG : (1 / 2) * (c * flowLambda L β ^ (0.287 : ℝ)) ≤ (β : ℝ) * flowG L β :=
    mul_le_mul hhalf hcG (by positivity) β.coe_nonneg
  have hpos : 0 ≤ (1 / 2) * (c * flowLambda L β ^ (0.287 : ℝ)) := by positivity
  calc c ^ 2 / 4 * (flowLambda L β ^ (0.287 : ℝ)) ^ 2
      = ((1 / 2) * (c * flowLambda L β ^ (0.287 : ℝ))) ^ 2 := by ring
    _ ≤ ((β : ℝ) * flowG L β) ^ 2 := pow_le_pow_left₀ hpos hβG 2
    _ = (β : ℝ) ^ 2 * flowG L β ^ 2 := by ring
    _ ≤ flowV L β := hV

theorem exists_n (m ρ X : ℝ) (hm : 0 < m) (hρ : 0 < ρ) :
    ∃ n : ℕ, m ≤ (n : ℝ) ∧ X ≤ ((n : ℝ) - 1) * ρ / (2 * m) := by
  obtain ⟨n, hn⟩ := exists_nat_ge (m + 1 + 2 * m * |X| / ρ)
  refine ⟨n, ?_, ?_⟩
  · have : 0 ≤ 2 * m * |X| / ρ := by positivity
    linarith
  · have h1 : 2 * m * |X| / ρ ≤ (n : ℝ) - 1 - m := by linarith
    rw [div_le_iff₀ hρ] at h1
    rw [le_div_iff₀ (by positivity)]
    have := le_abs_self X
    nlinarith [abs_nonneg X]

end Auxiliary1930
end Z6
