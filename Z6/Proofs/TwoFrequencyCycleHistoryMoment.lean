module

public import Mathlib
public import Z6.Proofs.OddFirstPathSharedBoundaryBoundOnHistoryOfInputsAux
import all Z6.Proofs.PolynomialAttachmentOnInitialHistory
import Z6.Proofs.MarkedRowCrudeSquareBound

/-! # Second normalized volume moment on the history block -/

public section

open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2805

set_option linter.unusedVariables false in
/-- The block's third volume moment bounds the volume-biased second normalized moment. -/
theorem moment_hist {c₀ C₀ : ℝ} {Cmom : ℕ → ℝ} {Cpair : ℝ → ℝ} {Cpiv : ℕ → ℝ}
    (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ V > (0 : ℝ), ∀ (M : ℝ) (J : ℕ), 3 ≤ J → ∀ (L : ℕ) (β : ℝ≥0) (j : ℝ), 1 ≤ L →
      (β : ℝ≥0∞) < criticalIntensity L → 0 < j →
      Auxiliary2721.BlkAt c₀ C₀ Cmom Cpair Cpiv M J L j β →
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)^2) ≤ ENNReal.ofReal V := by
  refine ⟨1 + |Cmom 3|, by positivity, ?_⟩
  intro M J hJ L β j hL hb hj hblk
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hmom, -⟩ := hblk
  obtain ⟨-, h3, -⟩ := hmom 3 (by norm_num) hJ
  have hχ := Auxiliary214.chiReal_pos' hb
  have hζ := Auxiliary214.zetaReal_pos' hb
  have hV : Cmom 3 ≤ 1 + |Cmom 3| := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  apply Auxiliary140.normalize_moment hb 2 (1 + |Cmom 3|) (by positivity)
  rw [← ENNReal.ofReal_toReal (volumeMoment_lt_top hb 3).ne]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc]
  apply (div_le_iff₀ (mul_pos hχ (pow_pos hζ _))).mp
  simpa using h3.trans hV

end Auxiliary2805
end Z6
