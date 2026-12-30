module

public import Mathlib
public import Z6.Statements.CriticalIntensity
public import Z6.Statements.Susceptibility
public import Z6.Statements.VolumeSecondMoment
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Chart inclusion at the history scale `d = j`

The coefficient ball `j ^ (-10⁻⁶)` lies inside the Fourier chart `π ξ` whenever `c₀ j ≤ λ ≤ C₀ j`
and `j` is small.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2803

set_option linter.unusedVariables false in
/-- The chart inclusion at `d = j`: for `j` below a threshold depending only on `c₀, C₀`,
`c₀ j ≤ λ ≤ C₀ j` gives `j ^ (-10⁻⁶) < π ξ`. The hypotheses `hc₀` and `c₀ j ≤ λ` are
not needed for this conclusion. -/
theorem chart_hist {c₀ C₀ : ℝ} (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ j₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ (L : ℕ) (β : ℝ≥0) (j : ℝ), 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → (1 / 2 : ℝ) ≤ β → 0 < j → j < j₁ →
      c₀ * j ≤ flowLambda L β → flowLambda L β ≤ C₀ * j →
      j ^ (-0.000001 : ℝ) < Real.pi * corrLength L β := by
  have hC1 : 1 < (C₀ + 1) ^ 2 := by nlinarith
  refine ⟨1 / (C₀ + 1) ^ 2, ⟨by positivity, by rw [div_lt_one (by positivity)]; exact hC1⟩,
    fun L β j hL hβ hb hj hj₁ hlo hhi => ?_⟩
  obtain ⟨hχ', hd, hξ, hid⟩ := Auxiliary269.stopped_facts hL hβ hb
  -- the key inequality `1 < (π ξ) ^ 6 λ` (body of `inner_ball_in_chart`)
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := one_le_chiReal hβ'
  have hcs := Auxiliary214.cs_two (percolationMeasure L β) (f := fun ω => ((cluster ω 0).encard : ℝ≥0∞))
    (g := fun _ => 1) measurable_encard_cluster.aemeasurable aemeasurable_const
  simp only [mul_one, one_pow, lintegral_const, measure_univ] at hcs
  change susceptibility L β ^ 2 ≤ volumeSecondMoment L β at hcs
  have hχζ : chiReal L β ≤ zetaReal L β := by
    rw [zetaReal, le_div_iff₀ hχ', ← sq, chiReal_coe]
    have htop : volumeSecondMoment L β ≠ ⊤ := by simpa using (volumeSecondMoment_lt_top hβ').ne
    have h := ENNReal.toReal_mono htop hcs
    simpa only [ENNReal.toReal_pow, Real.toNNReal_coe] using h
  have hζ : 1 ≤ zetaReal L β := hχ.trans hχζ
  have h₁ : 1 < Real.pi ^ 6 * continuumC4 := by
    rw [continuumC4, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
    have hpi3 : 1 < Real.pi ^ 3 :=
      one_lt_pow₀ (lt_trans (by norm_num) Real.pi_gt_three) (by decide)
    nlinarith only [hpi3, sq_nonneg (Real.pi ^ 3 - 1)]
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have h₂ : 1 < (Real.pi * corrLength L β) ^ 6 * flowLambda L β := by
    rw [hid, mul_pow]
    have he : Real.pi ^ 6 * corrLength L β ^ 6 *
        (continuumC4 * (zetaReal L β ^ 2 / (chiReal L β * corrLength L β ^ 6))) =
        (Real.pi ^ 6 * continuumC4) * (zetaReal L β ^ 2 / chiReal L β) := by
      field_simp
    rw [he]
    apply h₁.trans_le
    apply le_mul_of_one_le_right (by positivity)
    rw [one_le_div hχ']
    nlinarith [mul_nonneg (show 0 ≤ zetaReal L β by linarith) (sub_nonneg.mpr hζ)]
  -- the margin from `λ ≤ C₀ j` and `j < 1 / (C₀ + 1) ^ 2`
  have hj1 : j ≤ 1 := by
    have : 1 / (C₀ + 1) ^ 2 < 1 := by rw [div_lt_one (by positivity)]; exact hC1
    linarith
  have hsq : Real.sqrt j < 1 / (C₀ + 1) := by
    rw [show 1 / (C₀ + 1) = Real.sqrt (1 / (C₀ + 1) ^ 2) by
      rw [Real.sqrt_div' _ (by positivity), Real.sqrt_one, Real.sqrt_sq (by positivity)]]
    exact Real.sqrt_lt_sqrt hj.le hj₁
  have hCs : C₀ * Real.sqrt j ≤ 1 := by
    have h := mul_lt_mul_of_pos_left hsq hC₀
    have : C₀ * (1 / (C₀ + 1)) ≤ 1 := by
      rw [mul_one_div, div_le_one (by positivity)]; linarith
    linarith
  have hsplit : j ^ (-(1 / 2) : ℝ) * j = Real.sqrt j := by
    calc j ^ (-(1 / 2) : ℝ) * j = j ^ (-(1 / 2) : ℝ) * j ^ (1 : ℝ) := by rw [Real.rpow_one]
      _ = j ^ (-(1 / 2) + 1 : ℝ) := (Real.rpow_add hj _ _).symm
      _ = Real.sqrt j := by rw [Real.sqrt_eq_rpow]; norm_num
  apply lt_of_not_ge fun hbad => ?_
  have h6 := pow_le_pow_left₀ (mul_nonneg Real.pi_pos.le hξ.le) hbad 6
  rw [← Real.rpow_natCast (j ^ (-0.000001 : ℝ)), ← Real.rpow_mul hj.le] at h6
  have h3 : j ^ ((-0.000001 : ℝ) * (6 : ℕ)) ≤ j ^ (-(1 / 2) : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num)
  have hpos : 0 ≤ j ^ (-(1 / 2) : ℝ) := Real.rpow_nonneg hj.le _
  have h7 : (Real.pi * corrLength L β) ^ 6 * flowLambda L β ≤
      j ^ (-(1 / 2) : ℝ) * (C₀ * j) :=
    mul_le_mul (h6.trans h3) hhi hd.le hpos
  have h8 : j ^ (-(1 / 2) : ℝ) * (C₀ * j) = C₀ * Real.sqrt j := by
    rw [← hsplit]; ring
  linarith

end Auxiliary2803

end Z6

end
