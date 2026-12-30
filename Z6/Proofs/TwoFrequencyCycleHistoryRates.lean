module

public import Mathlib
public import Z6.Proofs.OddFirstPathSharedBoundaryBoundOnHistoryOfInputsAux

/-! # Profile rates and the scale input on the history block -/

public section

open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2806

set_option linter.unusedVariables false in
/-- The block's profile clause and scale clause give the rate fields and the scale input. -/
theorem rates_hist {c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ Dr > (0 : ℝ), ∃ j₁ ∈ Set.Ioo (0 : ℝ) 1, ∀ (M : ℝ) (J : ℕ) (L : ℕ) (β : ℝ≥0) (j : ℝ), 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → 0 < j → j < j₁ →
      Auxiliary2721.BlkAt c₀ C₀ Cmom Cpair Cpiv M J L j β →
      F22.operatorProfileError L β 0 ≤ 1 ∧
      (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ j ^ (-0.000001 : ℝ) →
        |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β)^2 / 12| +
          |F22.scalarAttachmentRatio L β θ - 1| ≤ Dr * j ^ (0.000002 : ℝ)) ∧
      c₀ * j ^ (0.287 : ℝ) ≤ flowG L β := by
  set a : ℝ := (1 + C₀)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a < 1 := inv_lt_one_of_one_lt₀ (by linarith)
  refine ⟨C₀, hC₀, a ^ (50000 : ℕ), ⟨pow_pos ha0 _, pow_lt_one₀ ha0.le ha1 (by norm_num)⟩, ?_⟩
  intro M J L β j hL hb hj hj₁ hblk
  obtain ⟨-, -, hG, -, -, -, -, -, -, -, -, -, -, -, -, -, hprof, -⟩ := hblk
  have hj1 : j < 1 := hj₁.trans (pow_lt_one₀ ha0.le ha1 (by norm_num))
  -- smallness of the profile bound
  have hsmall : C₀ * j ^ (2 / 100000 : ℝ) ≤ 1 := by
    have h1 : j ^ (2 / 100000 : ℝ) ≤ (a ^ (50000 : ℕ)) ^ (2 / 100000 : ℝ) :=
      Real.rpow_le_rpow hj.le hj₁.le (by norm_num)
    have h2 : (a ^ (50000 : ℕ)) ^ (2 / 100000 : ℝ) = a := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul ha0.le]
      norm_num
    rw [h2] at h1
    calc C₀ * j ^ (2 / 100000 : ℝ) ≤ C₀ * a := by gcongr
      _ ≤ 1 := by
        rw [ha, ← div_eq_mul_inv, div_le_one (by linarith)]
        linarith
  have hΩ : (0 : ℝ) ≤ j ^ (-(1 / 1000000 : ℝ)) := Real.rpow_nonneg hj.le _
  refine ⟨?_, ?_, ?_⟩
  · have h0 : torusFreqNorm (0 : UnitAddTorus (Fin 6)) * corrLength L β ≤
        2 * j ^ (-(1 / 1000000 : ℝ)) := by
      have : torusFreqNorm (0 : UnitAddTorus (Fin 6)) = 0 := by
        unfold torusFreqNorm
        simp
      rw [this, zero_mul]
      positivity
    obtain ⟨-, -, herr, hbd, -⟩ := hprof 0 h0
    have hle : (F22.operatorProfileError L β 0).toReal ≤ 1 := by
      refine le_trans ?_ (hbd.trans hsmall)
      have := abs_nonneg ((phi L β 0)⁻¹ - 1 -
        (torusFreqNorm (0 : UnitAddTorus (Fin 6)) * corrLength L β) ^ 2 / 12)
      have := abs_nonneg (F22.scalarAttachmentRatio L β 0 - 1)
      have := abs_nonneg ((markedKernelHat L β 0).re / phi L β 0 ^ 2 - 1)
      have := abs_nonneg ((volumeBiased L β (fun A =>
        ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark 0 A‖ ^ 2))).toReal /
          phi L β 0 ^ 2 - 1 - 2 * F22.psiAtFrequency L β 0)
      linarith
    rw [← ENNReal.ofReal_toReal herr.ne, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hle
  · intro θ hθ
    have h0 : torusFreqNorm θ * corrLength L β ≤ 2 * j ^ (-(1 / 1000000 : ℝ)) := by
      have he : (-0.000001 : ℝ) = -(1 / 1000000 : ℝ) := by norm_num
      rw [he] at hθ
      linarith
    obtain ⟨-, -, -, hbd, -⟩ := hprof θ h0
    have hexp : j ^ (2 / 100000 : ℝ) ≤ j ^ (0.000002 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hj hj1.le (by norm_num)
    have := abs_nonneg ((markedKernelHat L β θ).re / phi L β θ ^ 2 - 1)
    have := abs_nonneg ((volumeBiased L β (fun A =>
      ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))).toReal /
        phi L β θ ^ 2 - 1 - 2 * F22.psiAtFrequency L β θ)
    have := (F22.operatorProfileError L β θ).toReal_nonneg
    have : C₀ * j ^ (2 / 100000 : ℝ) ≤ C₀ * j ^ (0.000002 : ℝ) := by gcongr
    linarith
  · have : j ^ (0.287 : ℝ) ≤ 1 := Real.rpow_le_one hj.le hj1.le (by norm_num)
    nlinarith

end Auxiliary2806
end Z6
