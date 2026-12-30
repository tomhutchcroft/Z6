module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Inputs
public import Z6.TwoPoint.Tilt.RowBound
public import Z6.TwoPoint.Tilt.Scales
public import Z6.TwoPoint.Library
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# The tilted row at late times
-/

public section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Tilt

/-- Source: `tp:row`. -/
theorem tilted_row :
    ∀ᶠ L : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop,
      ∀ (i : Fin 6) (A v : ℝ), A ∈ Ioc (0 : ℝ) 1 →
      v ∈ Icc (0 : ℝ) (A * Real.exp (-100) / 4) →
      Summable (tilted L (intAt L s) i (A / len L s)) →
      (∑' x, tilted L (intAt L s) i (A / len L s) x) ≤ 2 →
      volumeBiased L (intAt L s) (fun K => ENNReal.ofReal (expMean i (v / len L s) K *
        |Drow L (intAt L s) i (-(v / len L s)) K -
          (1 - v ^ 2 / 12)⁻¹ * expMean i (-(v / len L s)) K|)) ≤
        ENNReal.ofReal (C * s ^ (-(40/100) : ℝ)) := by
  filter_upwards [late_data, profiles] with L ⟨hL, ⟨CG, hCG, hG⟩, hlen, _⟩ ⟨Cp, hCp, hprof⟩
  let C : ℝ := 2 * Cp + 32 * Real.exp L * CG + 4
  have hC : 0 < C := by positivity
  refine ⟨6 * C, by positivity, ?_⟩
  filter_upwards [hG, hlen, hprof, eventually_ge_atTop (Real.exp 50)] with s hGs hξ hp hs
  intro i A v hA hv hsum h2
  have hs1 : 1 ≤ s := (Real.one_le_exp (by norm_num)).trans hs
  have hs0 : 0 ≤ s := zero_le_one.trans hs1
  have hβ := (intAt_spec hL hs0).1
  have hGpos := flowG_pos hL hβ
  have hpow : 1 ≤ s ^ (2 / 7 : ℝ) := Real.one_le_rpow hs1 (by norm_num)
  refine row_bound hL hβ hGpos hξ hA hsum h2 hs hC ?_ (fun θ hθ => ?_) hv
  · rw [div_eq_mul_inv]
    have h1 : 32 * Real.exp L * (flowG L (intAt L s))⁻¹ ≤
        32 * Real.exp L * (CG * s ^ (2 / 7 : ℝ)) := by gcongr
    have h3 : 0 ≤ 2 * Cp * s ^ (2 / 7 : ℝ) := by positivity
    simp only [C]
    nlinarith
  · have h1 := (hp.2.2 θ (hθ.trans (Real.one_le_rpow hs1 (by norm_num)))).2.2 hθ
    refine le_trans h1 ?_
    have h3 : 0 < s ^ (-(45 / 100) : ℝ) := Real.rpow_pos_of_pos (by linarith) _
    have h4 : Cp ≤ C / 2 := by
      have : 0 < Real.exp L * CG := by positivity
      simp only [C]; linarith
    exact mul_le_mul_of_nonneg_right h4 h3.le

end Z6.TwoPoint.Tilt
end
