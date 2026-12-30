module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
import Z6.Proofs.IncomingTwoPointPositiveMixture
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Logarithmic window on the incoming chart -/

public section

open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2110

/-- The logarithmic window `h_logs` of `rows_of_parts`. -/
theorem logs_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        ∀ γ : ℝ≥0, γ ≤ β → entryS0 L / 2 ≤ flowTime L γ →
          flowLambda L β ^ (48 : ℝ) * chiReal L β ≤ chiReal L γ →
          0 < flowLambda L γ ∧ flowLambda L γ ≤ 1 ∧
            Real.log (1 / flowLambda L γ) ≤ 2 * Real.log (1 / flowLambda L β) := by
  intro δ M c₀ K K' hc₀ hc₀1
  obtain ⟨_, _, _, _, Cw, _, _, _, N, hwin⟩ :=
    stopped_scale_window 48 1 (by norm_num) one_pos δ M c₀ K K' hc₀ hc₀1
  obtain ⟨N₀, hsmall⟩ := Auxiliary350.small Cw hc₀
  refine ⟨N + N₀ + 1, ?_⟩
  intro L hL T hhist β hβ hentry hT γ hγβ hγs hγχ
  have hL1 : 1 ≤ L := by omega
  obtain ⟨-, -, hm, hw, -⟩ := (hwin L (by omega) T hhist).2.1 β hβ hentry hT
  obtain ⟨hhalf, hdj⟩ := Auxiliary269.lambda_le_of_stopped hL1 hhist hβ hentry hT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hx : 0 < chiReal L β := chiReal_pos hβ'
  have hd : 0 < flowLambda L β := flowLambda_pos hL1 (by linarith only [hhalf]) hβ'
  obtain ⟨hd4, hdc, heps⟩ := hsmall L (by omega) hL1 (flowLambda L β) hd hdj
  have hγc : (γ : ENNReal) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hγβ).trans_lt hβ
  obtain ⟨h1, h2, -, h4, -⟩ := Auxiliary350.window hhist hc₀ (β := β) hx rfl hd hd4 hdc hdj heps
    (by norm_num : (0 : ℝ) < 48)
    (fun γ hγ h => (hm γ hγ h).2.2.2)
    (fun γ hγ h => ⟨(hw γ hγ h).1, (hw γ hγ h).2.2.1⟩)
    hγc hγβ hγs hγχ
  exact ⟨h1, by linarith, h4⟩

end Auxiliary2110

end Z6
