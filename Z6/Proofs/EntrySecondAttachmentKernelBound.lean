module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.EntryPositiveScaleDecomposition
import Z6.Proofs.EntryMarkedTwoPointTreeBounds
import Z6.Foundations.TreeGraph
import Z6.Foundations.Rerooting
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.ClockGeneratorInternalBondBoundAux2

/-!
# The kernel bound of the second-attachment damping estimate

Route. Pointwise `k₂ ⋆ τ₂ ≤ 2 m₂ K₃ + 2 χ² K₄` by the tree bound `h ≤ χ τ₂`, so the sum is at most
`8 m₂² ∑ K₂ K₃² + 8 χ⁴ ∑ K₂ K₄²`. The first sum is a clause of `entry:dyadic`. For the second, `∑
K₂ K₄² ≤ (sup K₄) ∑ K₂ K₄` and `∑ K₂ K₄ = ∑ K₃²` (the symmetry of `τ`), and `∑ K₃² ≤ j ∑ K₃ + j⁻²
∑ K₃⁴ ≤ C j χ³` by the clause on the fourth power of `K₃`. Finally `m₂ ≥ (99/100) χ³` on the
window.
-/

public section

open MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace EntrySecondAttachmentSplit

private theorem ssac_add_sq_le (a b : ℝ≥0∞) : (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have h := add_sq_le (a := a) (b := b)
  rw [mul_add] at h
  exact_mod_cast h

private theorem ssac_sq_le (x A : ℝ≥0∞) (hA0 : A ≠ 0) (hAt : A ≠ ⊤) :
    x ^ 2 ≤ A * x + x ^ 4 / A ^ 2 := by
  rcases le_or_gt x A with h | h
  · calc x ^ 2 = x * x := sq x
      _ ≤ A * x := by gcongr
      _ ≤ A * x + x ^ 4 / A ^ 2 := le_self_add
  · have hA2 : A ^ 2 ≠ 0 := pow_ne_zero 2 hA0
    have hA2t : A ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hAt
    have hx : x ^ 2 ≤ x ^ 4 / A ^ 2 := by
      rw [ENNReal.le_div_iff_mul_le (Or.inl hA2) (Or.inl hA2t)]
      calc x ^ 2 * A ^ 2 ≤ x ^ 2 * x ^ 2 := by gcongr
        _ = x ^ 4 := by ring
    exact hx.trans le_add_self

/-- `∑ K₂ K₄ = ∑ K₃²` for a symmetric `τ`. -/
private theorem ssac_pair_eq (J τ : (Fin 6 → ℤ) → ℝ≥0∞) (hτ : ∀ z, τ (-z) = τ z) :
    ∑' z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) z * (J ⋆ᵣ₊ ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z =
      ∑' z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z ^ 2 := by
  have hK3 : J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) = (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) ⋆ᵣ₊ τ := by
    simp only [Auxiliary523.conv_assoc]
  have hK4 : J ⋆ᵣ₊ ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) = ((J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) ⋆ᵣ₊ τ) ⋆ᵣ₊ τ := by
    simp only [Auxiliary523.conv_assoc]
  rw [hK4, hK3]
  set K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
  set K3 := K2 ⋆ᵣ₊ τ with hK3def
  have hinner : ∀ y, ∑' z, K2 z * τ (z - y) = K3 y := by
    intro y
    rw [hK3def, Auxiliary523.conv_eq]
    refine tsum_congr fun z => ?_
    rw [← hτ (z - y), neg_sub]
  calc ∑' z, K2 z * (K3 ⋆ᵣ₊ τ) z = ∑' z, ∑' y, K2 z * (K3 y * τ (z - y)) := by
        refine tsum_congr fun z => ?_
        rw [Auxiliary523.conv_eq, ENNReal.tsum_mul_left]
    _ = ∑' y, ∑' z, K3 y * (K2 z * τ (z - y)) := by
        rw [tsum_comm]
        refine tsum_congr fun y => tsum_congr fun z => ?_
        ring
    _ = ∑' y, K3 y ^ 2 := by
        refine tsum_congr fun y => ?_
        rw [ENNReal.tsum_mul_left, hinner, sq]

/-- Pointwise `k₂ ⋆ τ₂ ≤ 2 m₂ K₃ + 2 χ² K₄` from `h ≤ χ τ₂`. -/
private theorem ssac_f_le (J τ h : (Fin 6 → ℤ) → ℝ≥0∞) (M S : ℝ≥0∞)
    (hh : ∀ z, h z ≤ S * (τ ⋆ᵣ₊ τ) z) (z : Fin 6 → ℤ) :
    ((fun y => 2 * (M * (J ⋆ᵣ₊ τ) y + S * (J ⋆ᵣ₊ h) y)) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) z ≤
      2 * M * (J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z +
        2 * S ^ 2 * (J ⋆ᵣ₊ ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z := by
  have hB : ∀ y, (J ⋆ᵣ₊ h) y ≤ S * (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) y := by
    intro y
    calc (J ⋆ᵣ₊ h) y ≤ (J ⋆ᵣ₊ fun w => S * (τ ⋆ᵣ₊ τ) w) y :=
          Auxiliary523.conv_mono (fun _ => le_rfl) hh y
      _ = S * (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) y := by
        rw [Auxiliary523.conv_eq, Auxiliary523.conv_eq, ← ENNReal.tsum_mul_left]
        refine tsum_congr fun w => ?_
        ring
  have e1 : J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) = (J ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ) := (Auxiliary523.conv_assoc _ _ _).symm
  have e2 : J ⋆ᵣ₊ ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) = (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ) :=
    (Auxiliary523.conv_assoc _ _ _).symm
  rw [e1, e2, Auxiliary523.conv_eq _ _ z, Auxiliary523.conv_eq _ _ z, Auxiliary523.conv_eq _ _ z,
    ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun y => ?_
  calc 2 * (M * (J ⋆ᵣ₊ τ) y + S * (J ⋆ᵣ₊ h) y) * (τ ⋆ᵣ₊ τ) (z - y)
      ≤ 2 * (M * (J ⋆ᵣ₊ τ) y + S * (S * (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) y)) * (τ ⋆ᵣ₊ τ) (z - y) := by
        gcongr; exact hB y
    _ = _ := by ring

/-- The real inequality closing the estimate. -/
private theorem ssac_real (m x j Cn C₀ : ℝ) (hx : 0 ≤ x) (hj : 0 < j) (hC₀ : 0 < C₀)
    (hm : 99 / 100 * x ^ 3 ≤ m) :
    2 * (8 * m ^ 2 * (Cn * j ^ 2 * x ^ 2) +
        8 * x ^ 4 * (C₀ * j * x * (j * x ^ 3 + Cn ^ 4 * (j * x) ^ 3 / j ^ 2))) ≤
      16 * (Cn + 2 * C₀ * (1 + Cn ^ 4)) * j ^ 2 * x ^ 2 * m ^ 2 := by
  have hdiv : Cn ^ 4 * (j * x) ^ 3 / j ^ 2 = Cn ^ 4 * (j * x ^ 3) := by
    field_simp
  rw [hdiv]
  have hx3 : 0 ≤ 99 / 100 * x ^ 3 := by positivity
  have hmm := mul_le_mul hm hm hx3 (hx3.trans hm)
  have hx6 : x ^ 6 ≤ 2 * m ^ 2 := by nlinarith
  have hc : 0 ≤ 16 * C₀ * (1 + Cn ^ 4) * j ^ 2 * x ^ 2 := by positivity
  calc 2 * (8 * m ^ 2 * (Cn * j ^ 2 * x ^ 2) +
        8 * x ^ 4 * (C₀ * j * x * (j * x ^ 3 + Cn ^ 4 * (j * x ^ 3))))
      = 16 * Cn * j ^ 2 * x ^ 2 * m ^ 2 + 16 * C₀ * (1 + Cn ^ 4) * j ^ 2 * x ^ 2 * x ^ 6 := by
        ring
    _ ≤ 16 * Cn * j ^ 2 * x ^ 2 * m ^ 2 + 16 * C₀ * (1 + Cn ^ 4) * j ^ 2 * x ^ 2 * (2 * m ^ 2) := by
        gcongr
    _ = _ := by ring

/-- Collapse of the `ofReal` bound. -/
private theorem ssac_collapse (m x j P Q R U : ℝ) (hm : 0 ≤ m) (hx : 0 ≤ x) (hj : 0 < j)
    (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hR : 0 ≤ R) (hU : 0 ≤ U) :
    2 * (8 * ENNReal.ofReal m ^ 2 * ENNReal.ofReal P + 8 * ENNReal.ofReal x ^ 4 *
        (ENNReal.ofReal Q * (ENNReal.ofReal j * ENNReal.ofReal R +
          ENNReal.ofReal U / ENNReal.ofReal j ^ 2))) =
      ENNReal.ofReal (2 * (8 * m ^ 2 * P + 8 * x ^ 4 * (Q * (j * R + U / j ^ 2)))) := by
  rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul hj.le, ENNReal.ofReal_div_of_pos (by positivity),
    ENNReal.ofReal_pow hm, ENNReal.ofReal_pow hx, ENNReal.ofReal_pow hj.le]
  norm_num

/-- The core estimate, with the inputs as hypotheses on abstract kernels. -/
private theorem ssac_core (J τ h : (Fin 6 → ℤ) → ℝ≥0∞) (M S : ℝ≥0∞) (m x j Cn C₀ : ℝ)
    (hτ : ∀ z, τ (-z) = τ z) (hh : ∀ z, h z ≤ S * (τ ⋆ᵣ₊ τ) z)
    (hJ : ∑' z, J z ≤ 1) (hτS : ∑' z, τ z = S)
    (hS : S = ENNReal.ofReal x) (hM : M = ENNReal.ofReal m)
    (hx : 0 ≤ x) (hj : 0 < j) (hCn : 0 < Cn) (hC₀ : 0 < C₀) (hm : 99 / 100 * x ^ 3 ≤ m)
    (hK4 : (⨆ z, (J ⋆ᵣ₊ ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z) ≤ ENNReal.ofReal (C₀ * j * x))
    (hK34 : (∑' z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z ^ 4) ^ (1 / 4 : ℝ) ≤
      ENNReal.ofReal (Cn * (j * x) ^ (3 / 4 : ℝ)))
    (hK2K3 : (∑' z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) z * (J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z ^ 2) ≤
      ENNReal.ofReal (Cn * j ^ 2 * x ^ 2)) :
    2 * (∑' z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) z *
        ((fun y => 2 * (M * (J ⋆ᵣ₊ τ) y + S * (J ⋆ᵣ₊ h) y)) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) z ^ 2) ≤
      ENNReal.ofReal (16 * (Cn + 2 * C₀ * (1 + Cn ^ 4)) * j ^ 2 * x ^ 2 * m ^ 2) := by
  have hf := ssac_f_le J τ h M S hh
  have hpair := ssac_pair_eq J τ hτ
  have hA0 : ENNReal.ofReal j ≠ 0 := (ENNReal.ofReal_pos.mpr hj).ne'
  have hAt : ENNReal.ofReal j ≠ ⊤ := ENNReal.ofReal_ne_top
  have hm0 : 0 ≤ m := le_trans (by positivity) hm
  set K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ) with hK2def
  set K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) with hK3def
  set K4 := J ⋆ᵣ₊ ((τ ⋆ᵣ₊ τ) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)) with hK4def
  set f := (fun y => 2 * (M * (J ⋆ᵣ₊ τ) y + S * (J ⋆ᵣ₊ h) y)) ⋆ᵣ₊ (τ ⋆ᵣ₊ τ) with hfdef
  have hR : ∑' z, K3 z ≤ ENNReal.ofReal (x ^ 3) := by
    rw [hK3def, Auxiliary523.tsum_conv, Auxiliary523.tsum_conv, Auxiliary523.tsum_conv, hτS, ENNReal.ofReal_pow hx, ← hS]
    calc (∑' z, J z) * (S * (S * S)) ≤ 1 * (S * (S * S)) := by gcongr
      _ = S ^ 3 := by ring
  have hU : ∑' z, K3 z ^ 4 ≤ ENNReal.ofReal (Cn ^ 4 * (j * x) ^ 3) := by
    have h4 : ((∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) = ∑' z, K3 z ^ 4 := by
      rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have hr : (Cn * (j * x) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) = Cn ^ 4 * (j * x) ^ 3 := by
      rw [mul_pow, ← Real.rpow_natCast ((j * x) ^ (3 / 4 : ℝ)), ← Real.rpow_mul (by positivity)]
      norm_num
    rw [← h4, ← hr, ENNReal.ofReal_pow (by positivity)]
    exact pow_le_pow_left₀ (by positivity) hK34 4
  have hQ : ∑' z, K2 z * K4 z ^ 2 ≤ ENNReal.ofReal (C₀ * j * x) * ∑' z, K3 z ^ 2 := by
    rw [← hpair, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    calc K2 z * K4 z ^ 2 = K4 z * (K2 z * K4 z) := by ring
      _ ≤ (⨆ w, K4 w) * (K2 z * K4 z) := by gcongr; exact le_iSup K4 z
      _ ≤ _ := by gcongr
  have hT : ∑' z, K3 z ^ 2 ≤ ENNReal.ofReal j * ENNReal.ofReal (x ^ 3) +
      ENNReal.ofReal (Cn ^ 4 * (j * x) ^ 3) / ENNReal.ofReal j ^ 2 := by
    calc ∑' z, K3 z ^ 2 ≤ ∑' z, (ENNReal.ofReal j * K3 z + K3 z ^ 4 / ENNReal.ofReal j ^ 2) :=
          tsum_le_tsum fun z => ssac_sq_le _ _ hA0 hAt
      _ = ENNReal.ofReal j * ∑' z, K3 z + (∑' z, K3 z ^ 4) / ENNReal.ofReal j ^ 2 := by
          rw [tsum_add, ENNReal.tsum_mul_left]
          simp only [div_eq_mul_inv]
          rw [ENNReal.tsum_mul_right]
      _ ≤ _ := by gcongr
  have hsum : ∑' z, K2 z * f z ^ 2 ≤
      8 * M ^ 2 * ∑' z, K2 z * K3 z ^ 2 + 8 * S ^ 4 * ∑' z, K2 z * K4 z ^ 2 := by
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun z => ?_
    calc K2 z * f z ^ 2 ≤ K2 z * (2 * M * K3 z + 2 * S ^ 2 * K4 z) ^ 2 := by
          gcongr; exact hf z
      _ ≤ K2 z * (2 * (2 * M * K3 z) ^ 2 + 2 * (2 * S ^ 2 * K4 z) ^ 2) := by
          gcongr; exact ssac_add_sq_le _ _
      _ = 8 * M ^ 2 * (K2 z * K3 z ^ 2) + 8 * S ^ 4 * (K2 z * K4 z ^ 2) := by ring
  calc 2 * ∑' z, K2 z * f z ^ 2
      ≤ 2 * (8 * M ^ 2 * ∑' z, K2 z * K3 z ^ 2 + 8 * S ^ 4 * ∑' z, K2 z * K4 z ^ 2) := by
        gcongr
    _ ≤ 2 * (8 * ENNReal.ofReal m ^ 2 * ENNReal.ofReal (Cn * j ^ 2 * x ^ 2) +
          8 * ENNReal.ofReal x ^ 4 * (ENNReal.ofReal (C₀ * j * x) *
            (ENNReal.ofReal j * ENNReal.ofReal (x ^ 3) +
              ENNReal.ofReal (Cn ^ 4 * (j * x) ^ 3) / ENNReal.ofReal j ^ 2))) := by
        rw [← hM, ← hS]
        gcongr
        exact hQ.trans (by gcongr)
    _ = ENNReal.ofReal (2 * (8 * m ^ 2 * (Cn * j ^ 2 * x ^ 2) + 8 * x ^ 4 *
          (C₀ * j * x * (j * x ^ 3 + Cn ^ 4 * (j * x) ^ 3 / j ^ 2)))) :=
        ssac_collapse m x j _ _ _ _ hm0 hx hj (by positivity) (by positivity) (by positivity)
          (by positivity)
    _ ≤ _ := ENNReal.ofReal_le_ofReal (ssac_real m x j Cn C₀ hx hj hC₀ hm)

theorem kernel_bound :
    ∀ (c₀ C₀ : ℝ), 0 < c₀ → 0 < C₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K3 := fun β =>
          let τ := twoPoint L β
          J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
        let K4 := fun β =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        te ≤ T →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
          c₀ ≤ flowG L β ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
          (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
          |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
          (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          let χ := susceptibility L β
          let m₂ := volumeMoment L β 2
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          let K2 := J ⋆ᵣ₊ τ2
          let k₂ := fun z => 2 * (m₂ * (J ⋆ᵣ₊ τ) z + χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) z)
          2 * (∑' z, K2 z * (k₂ ⋆ᵣ₊ τ2) z ^ 2) ≤
            ENNReal.ofReal (C * entryJ L ^ 2 * chiReal L β ^ 2 * m₂.toReal ^ 2) := by
  intro c₀ C₀ hc₀ hC₀
  obtain ⟨Cn, hCn, hdec⟩ := entry_positive_scale_decomposition c₀ C₀ hc₀ hC₀
  obtain ⟨Cd, -, hdec'⟩ := hdec 0 0 1 1 1 le_rfl (by norm_num) le_rfl (by norm_num) le_rfl
    (by norm_num)
  refine ⟨16 * (Cn + 2 * C₀ * (1 + Cn ^ 4)), by positivity, 1, ?_⟩
  intro L hL T βe te J K3 K4 _hTe hist win β hβ hlo hhi χ m₂ τ τ2 K2 k₂
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have h1x : 1 ≤ chiReal L β := one_le_chiReal hβ'
  have hx0 : 0 < chiReal L β := chiReal_pos hβ'
  have hxT : chiReal L β ≤ Real.exp T := (Real.log_le_iff_le_exp hx0).mp hhi
  have hj0 : 0 < entryJ L := entryJ_pos hL
  obtain ⟨-, -, -, hK4sup⟩ := hist β hβ h1x hxT
  obtain ⟨-, hV, -, -⟩ := win β hβ hlo hhi
  have hD := hdec' L hL β hβ (fun γ hγ h1 h2 => hist γ hγ h1 (h2.trans hxT))
  obtain ⟨-, -, hK⟩ := hD
  obtain ⟨-, -, hK34, -, hK2K3⟩ := hK
  have hSx : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal, Real.toNNReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hm : 99 / 100 * chiReal L β ^ 3 ≤ (volumeMoment L β 2).toReal := by
    have h1 : (volumeMoment L β 2).toReal = chiReal L β * zetaReal L β := by
      rw [volumeMoment_two]
      exact volumeSecondMoment_toReal_eq hβ
    have h2 : zetaReal L β = flowV L β * chiReal L β ^ 2 := by
      rw [flowV]
      field_simp
    rw [h1, h2, show chiReal L β * (flowV L β * chiReal L β ^ 2) = flowV L β * chiReal L β ^ 3 by
      ring]
    exact mul_le_mul_of_nonneg_right hV (by positivity)
  exact ssac_core J (twoPoint L β) (volumeMarkedTwoPoint L β) (volumeMoment L β 2)
    (susceptibility L β) (volumeMoment L β 2).toReal (chiReal L β) (entryJ L) Cn C₀
    (twoPoint_neg L β) (fun z => (entry_marked_two_point_tree_bounds hβ z).1)
    (Auxiliary631.tsum_ofReal_interaction_le_one L) (tsum_twoPoint L β) hSx
    (ENNReal.ofReal_toReal (volumeMoment_lt_top hβ 2).ne).symm hx0.le hj0 hCn hC₀ hm
    hK4sup hK34 hK2K3

end EntrySecondAttachmentSplit
end Z6
