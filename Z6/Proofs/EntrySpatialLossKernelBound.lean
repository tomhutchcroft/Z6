module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
import Z6.Evolution.DeficitPositivityAux
import Z6.Proofs.EntrySpatialLossKernelBoundAux
import Z6.Proofs.EntrySpatialLossKernelBoundAux2

/-!
# Spatial loss kernel bound

Combine the bounds for the pair displacement loss and the exterior deficit.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

/-- The square and the multiplication by τ act pointwise inside the outer convolution. -/
theorem entry_spatial_loss_kernel_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let J := fun z => ENNReal.ofReal (interaction L z)
    let τ := twoPoint L β
    let τ2 := τ ⋆ᵣ₊ τ
    let τ3 := τ ⋆ᵣ₊ τ2
    let K2 := J ⋆ᵣ₊ τ2
    let upper := τ2 ⋆ᵣ₊ (fun z => K2 z ^ 2 + 2 * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z)
    ∀ z, upper z < ⊤ ∧ lossPDisp L β z < ⊤ ∧
      0 ≤ lossRDisp L β z ∧ lossRDisp L β z ≤ (upper z).toReal := by
  intro J τ τ2 τ3 K2 upper z
  have hup : upper z < ⊤ := Auxiliary1101.upper_lt_top hβ z
  set Aup : ℝ≥0∞ := (τ2 ⋆ᵣ₊ (fun e => K2 e ^ 2)) z with hAup
  set Bup : ℝ≥0∞ := (τ2 ⋆ᵣ₊ (fun y => τ y * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) y)) z with hBup
  have hsplit : upper z = Aup + 2 * Bup := by
    simp only [upper, hAup, hBup, Auxiliary1101.conv_eq]
    rw [← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_congr fun y => ?_
    ring
  have hA : Aup ≠ ⊤ := by
    rw [hsplit] at hup
    exact (lt_of_le_of_lt le_self_add hup).ne
  have hB : Bup ≠ ⊤ := by
    rw [hsplit] at hup
    have h2 : Bup ≤ 2 * Bup := le_mul_of_one_le_left zero_le (by norm_num)
    exact (lt_of_le_of_lt h2 (lt_of_le_of_lt le_add_self hup)).ne
  have hP : lossPDisp L β z ≤ Aup := Auxiliary1101.lossPDisp_le hβ z
  have hX : ∑' b, Auxiliary1101.Hq L β z 0 b * twoPoint L β b = Bup := Auxiliary1101.X_eq L β z
  have hQ : lossQDisp L β z ≤ Bup.toReal := by
    have := Auxiliary1101.lossQDisp_le hβ z (by rw [hX]; exact hB)
    rwa [hX] at this
  have hQ0 : 0 ≤ lossQDisp L β z := Auxiliary47.lossQDisp_nonneg L β z
  have hPtop : lossPDisp L β z < ⊤ := lt_of_le_of_lt hP hA.lt_top
  have hPr : (lossPDisp L β z).toReal ≤ Aup.toReal := ENNReal.toReal_mono hA hP
  refine ⟨hup, hPtop, ?_, ?_⟩
  · unfold lossRDisp
    exact add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by norm_num) hQ0)
  · unfold lossRDisp
    rw [hsplit, ENNReal.toReal_add hA (ENNReal.mul_ne_top (by simp) hB),
      ENNReal.toReal_mul]
    simp only [ENNReal.toReal_ofNat]
    linarith

end Z6
