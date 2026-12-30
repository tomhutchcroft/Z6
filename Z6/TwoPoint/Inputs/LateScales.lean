module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Clock
import Z6.TwoPoint.Inputs.Amplitudes
import Z6.TwoPoint.Inputs.Clock
import Z6.TwoPoint.Inputs.Ledger
import Z6.TwoPoint.Inputs.Scales

/-!
# The clock lemma
-/

public section
open MeasureTheory Filter Asymptotics Set
open scoped NNReal ENNReal Topology

namespace Z6.TwoPoint.Inputs

/-- Source: `tp:clock`. -/
theorem lateScales_proof :
    ∀ᶠ L : ℕ in atTop,
      (∀ t : ℝ, 0 ≤ t → Subcritical L (intAt L t) ∧ flowTime L (intAt L t) = t) ∧
      (∀ t : ℝ, 0 < t → ContDiffAt ℝ 1 (len L) t) ∧
      Tendsto (fun t : ℝ => t * flowLambda L (intAt L t)) atTop (𝓝 (2/21)) ∧
      (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
        let β := intAt L t
        let v := Real.sqrt (zetaReal L β)
        c * v ≤ nCut L β ∧ nCut L β ≤ C * v ∧
        contactMult L β = continuumC4 / flowLambda L β) ∧
      (∀ᶠ t : ℝ in atTop, 0 < len L t ∧
        ∃ u ∈ Icc (1/3 : ℝ) (2/3), HasDerivAt (fun s => Real.log (len L s)) u t) ∧
      (∀ᶠ r : ℝ in atTop, ∃! t : ℝ, 0 < t ∧ len L t = r) ∧
      Tendsto (fun r : ℝ => hitTime L r / (2 * Real.log r)) atTop (𝓝 1) ∧
      ∀ (βc : ℝ≥0) (cS : ℝ), criticalIntensity L = βc → SAmplitude L βc cS →
        Tendsto (fun r : ℝ => runS L r * (2 * Real.log r) ^ (1/21 : ℝ)) atTop (𝓝 cS) := by
  obtain ⟨L₁, -, CS, CQ, CF, CC, CE, CW, Cmom, κ, -, -, hled⟩ := ledger
  filter_upwards [amplitudes, eventually_ge_atTop L₁] with L ⟨hL, βc, hc, hp, cG, cV, cS, hcG, hcV,
    hcS, hrel, hG, hV, hS⟩ hL₁
  have hlam := lambda_limit hcS hrel hV hS
  have hslope : ∀ᶠ t : ℝ in atTop,
      ∃ u ∈ Icc (1/3 : ℝ) (2/3), HasDerivAt (fun s => Real.log (len L s)) u t := by
    filter_upwards [lambda_bounds hlam, eventually_ge_atTop (entryS0 L), eventually_ge_atTop 24]
      with t h1 h2 h3
    have ht : (0 : ℝ) < t := by linarith
    obtain ⟨hs, he⟩ := intAt_spec hL ht.le
    have h := (hled L hL₁ _ hs (by rw [he]; exact h2)).1
    refine slope hL ht h.1 h.2.1 (h1.2.trans ?_)
    exact one_div_le_one_div_of_le (by norm_num) h3
  obtain ⟨hu, hlate⟩ := unique_time hL hslope
  refine ⟨fun t ht => intAt_spec hL ht, fun t ht => contDiffAt_len hL ht, hlam, ?_, ?_, hu,
    (hitTime_limits hL hcS hS hu hlate).1, fun β c hβ hamp => ?_⟩
  · obtain ⟨c, C, h0, h1, h⟩ := cut_bounds hL hc hp hcG hcV hG hV
    refine ⟨c, C, h0, h1, ?_⟩
    filter_upwards [h, eventually_gt_atTop 0] with t h2 ht
    exact ⟨h2.1, h2.2, contactMult_eq hL (intAt_pos hL ht) (intAt_spec hL ht.le).1⟩
  · filter_upwards [hslope, eventually_gt_atTop 0] with t h ht using ⟨len_pos hL ht, h⟩
  · exact (hitTime_limits hL hamp.1
      (equiv_comp (f := fun β : ℝ≥0 => flowS L β) hL hβ hamp.2) hu hlate).2

end Z6.TwoPoint.Inputs
end
