/-
Parts of this file are adapted, with changes, from:
* TauCeti/Analysis/Fourier/Kronecker.lean
  Copyright (c) 2026 The Tau Ceti contributors. Apache License 2.0.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Normalized square diagram

The proof expands `φ⁴` as a Fourier series, integrates term by term (orthogonality of the
characters), and converts `ν = ξ⁶ dθ`, `λ = C₄ V² / S³`, `S = ξ² / χ`.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

universe u

namespace Z6

namespace Auxiliary22

/-- Orthogonality of the characters on the torus. -/
theorem integral_mFourier (n : Fin 6 → ℤ) :
    ∫ x : UnitAddTorus (Fin 6), mFourier n x = if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp orthonormal_mFourier) 0 n
  simp only [ContinuousMap.inner_toLp, mFourier_zero, ContinuousMap.one_apply, map_one,
    mul_one, eq_comm (a := (0 : Fin 6 → ℤ))] at h
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, ← h]
  rfl

/-- Pointwise bound for the characters. -/
private theorem norm_mFourier_le (n : Fin 6 → ℤ) (θ : UnitAddTorus (Fin 6)) :
    ‖mFourier n θ‖ ≤ 1 := by
  have := (mFourier n).norm_coe_le_norm θ
  rwa [mFourier_norm] at this

/-- Product of two absolutely convergent Fourier series. -/
theorem mul_series (f g : (Fin 6 → ℤ) → ℂ) (hf : Summable fun x => ‖f x‖)
    (hg : Summable fun x => ‖g x‖) (θ : UnitAddTorus (Fin 6)) :
    (∑' x, f x * mFourier x θ) * (∑' y, g y * mFourier y θ) =
      ∑' u, (∑' x, f x * g (u - x)) * mFourier u θ := by
  set e : ((Fin 6 → ℤ) × (Fin 6 → ℤ)) ≃ ((Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
    (Equiv.refl _).prodShear (fun x => Equiv.addLeft x) with he
  have hF : Summable fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) => ‖f p.1‖ * ‖g p.2‖ := by
    simpa only [norm_mul] using hf.mul_norm hg
  have hf' : Summable fun x => ‖f x * mFourier x θ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun x => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_le x θ)) hf
  have hg' : Summable fun x => ‖g x * mFourier x θ‖ :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
      (fun x => by
        rw [norm_mul]
        exact mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_le x θ)) hg
  rw [tsum_mul_tsum_of_summable_norm hf' hg']
  set G : (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℂ := fun p => f p.1 * g (p.2 - p.1) * mFourier p.2 θ
    with hG
  have hGe : ∀ p, G (e p) = (f p.1 * mFourier p.1 θ) * (g p.2 * mFourier p.2 θ) := by
    intro p
    simp only [hG, he, Equiv.prodShear_apply, Equiv.refl_apply, Equiv.coe_addLeft,
      add_sub_cancel_left, mFourier_add]
    ring
  have hGs : Summable G := by
    rw [← e.summable_iff]
    refine Summable.of_norm ?_
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => ?_) hF
    show ‖(G ∘ e) p‖ ≤ _
    simp only [Function.comp, hGe, norm_mul]
    calc ‖f p.1‖ * ‖mFourier p.1 θ‖ * (‖g p.2‖ * ‖mFourier p.2 θ‖)
        ≤ ‖f p.1‖ * 1 * (‖g p.2‖ * 1) := by
          gcongr <;> exact norm_mFourier_le _ _
      _ = _ := by ring
  have h1 : ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ),
      (f p.1 * mFourier p.1 θ) * (g p.2 * mFourier p.2 θ) = ∑' p, G p := by
    rw [← e.tsum_eq G]
    exact tsum_congr fun p => (hGe p).symm
  rw [h1]
  rw [hGs.tsum_prod' (fun x => hGs.prod_factor x)]
  rw [← Summable.tsum_comm' (f := fun x u => G (x, u)) hGs (fun x => hGs.prod_factor x)
    (fun u => hGs.prod_symm.prod_factor u)]
  refine tsum_congr fun u => ?_
  rw [← tsum_mul_right]

/-- The convolution coefficients are absolutely summable. -/
theorem summable_conv (f g : (Fin 6 → ℤ) → ℂ) (hf : Summable fun x => ‖f x‖)
    (hg : Summable fun x => ‖g x‖) :
    Summable fun u => ‖∑' x, f x * g (u - x)‖ := by
  set e : ((Fin 6 → ℤ) × (Fin 6 → ℤ)) ≃ ((Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
    (Equiv.refl _).prodShear (fun x => Equiv.addLeft x) with he
  have hF : Summable fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) => ‖f p.1‖ * ‖g p.2‖ := by
    simpa only [norm_mul] using hf.mul_norm hg
  set G0 : (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ := fun p => ‖f p.1 * g (p.2 - p.1)‖ with hG0
  have hG0s : Summable G0 := by
    rw [← e.summable_iff]
    refine hF.congr fun p => ?_
    simp only [Function.comp, hG0, he, Equiv.prodShear_apply, Equiv.refl_apply,
      Equiv.coe_addLeft, add_sub_cancel_left, norm_mul]
  have h2 : Summable fun u => ∑' x, G0 (x, u) := hG0s.prod_symm.prod
  refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun u => ?_) h2
  calc ‖∑' x, f x * g (u - x)‖ ≤ ∑' x, ‖f x * g (u - x)‖ := norm_tsum_le_tsum_norm
        (hG0s.prod_symm.prod_factor u)
    _ = _ := rfl

/-- Orthogonality for products of two absolutely convergent Fourier series. -/
theorem integral_series_mul (f g : (Fin 6 → ℤ) → ℂ) (hf : Summable fun x => ‖f x‖)
    (hg : Summable fun x => ‖g x‖) :
    ∫ θ : UnitAddTorus (Fin 6), (∑' x, f x * mFourier x θ) * (∑' y, g y * mFourier y θ) =
      ∑' x, f x * g (-x) := by
  simp_rw [mul_series f g hf hg]
  set c : (Fin 6 → ℤ) → ℂ := fun u => ∑' x, f x * g (u - x) with hc
  have hcs := summable_conv f g hf hg
  have hint : ∀ u, Integrable (fun θ : UnitAddTorus (Fin 6) => c u * mFourier u θ) := by
    intro u
    exact (continuous_const.mul (mFourier u).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hnorm : ∀ u, ∫ θ : UnitAddTorus (Fin 6), ‖c u * mFourier u θ‖ ≤ ‖c u‖ := by
    intro u
    calc ∫ θ : UnitAddTorus (Fin 6), ‖c u * mFourier u θ‖ ≤ ∫ _θ : UnitAddTorus (Fin 6), ‖c u‖ :=
          integral_mono (hint u).norm (integrable_const _) fun θ => by
            rw [norm_mul]
            exact mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_le u θ)
      _ = ‖c u‖ := by simp
  have hsum : Summable fun u => ∫ θ : UnitAddTorus (Fin 6), ‖c u * mFourier u θ‖ :=
    Summable.of_nonneg_of_le (fun u => integral_nonneg fun _ => norm_nonneg _) hnorm hcs
  rw [← integral_tsum_of_summable_integral_norm hint hsum]
  have h3 : ∀ u, ∫ θ : UnitAddTorus (Fin 6), c u * mFourier u θ =
      if u = 0 then c 0 else 0 := by
    intro u
    rw [integral_const_mul, integral_mFourier]
    split_ifs with h
    · subst h; simp
    · simp
  simp_rw [h3]
  rw [tsum_ite_eq]
  simp [hc]

/-- The convolution of the normalized two-point function with itself. -/
noncomputable def conv2 (L : ℕ) (β : ℝ≥0) (u : Fin 6 → ℤ) : ℝ :=
  ∑' x, normalizedTwoPoint L β x * normalizedTwoPoint L β (u - x)

/-- `∫ φ⁴ dθ = ∑_u (μ*μ)(u) (μ*μ)(-u)`. -/
theorem integral_phi_pow_four {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∫ θ, phi L β θ ^ 4 = ∑' u, conv2 L β u * conv2 L β (-u) := by
  set A : (Fin 6 → ℤ) → ℂ := fun x => (normalizedTwoPoint L β x : ℂ) with hA
  have hAs : Summable fun x => ‖A x‖ := by
    simpa [hA] using (summable_normalizedTwoPoint hβ).abs
  have hphi : ∀ θ, (phi L β θ : ℂ) = ∑' x, A x * mFourier x θ := by
    intro θ
    rw [← phiHat_eq_ofReal_phi, phiHat]
    simp [hA, smul_eq_mul]
  have hc : ∀ u, ∑' x, A x * A (u - x) = (conv2 L β u : ℂ) := by
    intro u
    rw [conv2, Complex.ofReal_tsum]
    simp [hA]
  have h1 : ∀ θ, ((phi L β θ ^ 4 : ℝ) : ℂ) =
      (∑' u, conv2 L β u * mFourier u θ) * (∑' u, conv2 L β u * mFourier u θ) := by
    intro θ
    have := mul_series A A hAs hAs θ
    simp_rw [hc] at this
    push_cast
    rw [← this, ← hphi]
    ring
  have hcs : Summable fun u => ‖(conv2 L β u : ℂ)‖ := by
    simpa only [hc] using summable_conv A A hAs hAs
  have h2 := integral_series_mul (fun u => (conv2 L β u : ℂ)) (fun u => (conv2 L β u : ℂ)) hcs hcs
  apply Complex.ofReal_injective
  have h3 : ∫ θ : UnitAddTorus (Fin 6), ((phi L β θ ^ 4 : ℝ) : ℂ) =
      ((∫ θ, phi L β θ ^ 4 : ℝ) : ℂ) := integral_ofReal
  rw [← h3]
  simp_rw [h1]
  rw [h2, Complex.ofReal_tsum]
  push_cast
  rfl

/-- The `ℝ≥0∞`-valued self-convolution of the two-point function. -/
noncomputable def convT (L : ℕ) (β : ℝ≥0) (u : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' x, twoPoint L β x * twoPoint L β (u - x)

theorem convT_ne_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (u : Fin 6 → ℤ) : convT L β u ≠ ⊤ := by
  refine ne_top_of_le_ne_top (susceptibility_lt_top hβ).ne ?_
  rw [← tsum_twoPoint, convT]
  refine tsum_le_tsum fun x => ?_
  exact mul_le_of_le_one_right zero_le (twoPoint_le_one L β _)

theorem enn_quad (L : ℕ) (β : ℝ≥0) :
    (∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
          twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) *
            twoPoint L β (-z)) = ∑' y, convT L β y * convT L β (-y) := by
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  have h1 : ∀ x z : Fin 6 → ℤ, twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) *
      twoPoint L β (-z) = (twoPoint L β x * twoPoint L β (y - x)) *
        (twoPoint L β (z - y) * twoPoint L β (-z)) := fun x z => by ring
  simp_rw [h1, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  congr 1
  rw [convT, ← (Equiv.neg (Fin 6 → ℤ)).tsum_eq]
  refine tsum_congr fun w => ?_
  simp only [Equiv.neg_apply, neg_neg]
  have : -w - y = -y - w := by abel
  rw [this, mul_comm]

theorem toReal_convT (L : ℕ) (β : ℝ≥0) (u : Fin 6 → ℤ) :
    (convT L β u).toReal = ∑' x, (twoPoint L β x).toReal * (twoPoint L β (u - x)).toReal := by
  rw [convT, ENNReal.tsum_toReal_eq]
  · simp_rw [ENNReal.toReal_mul]
  · intro x
    exact ENNReal.mul_ne_top (twoPoint_ne_top _ _ _) (twoPoint_ne_top _ _ _)

/-- The real value of the triple sum. -/
theorem toReal_quad {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
          twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) *
            twoPoint L β (-z)).toReal =
      ∑' u, (∑' x, (twoPoint L β x).toReal * (twoPoint L β (u - x)).toReal) *
        (∑' x, (twoPoint L β x).toReal * (twoPoint L β (-u - x)).toReal) := by
  rw [enn_quad, ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun u => ?_
    rw [ENNReal.toReal_mul, toReal_convT, toReal_convT]
  · intro u
    exact ENNReal.mul_ne_top (convT_ne_top hβ _) (convT_ne_top hβ _)

end Auxiliary22

/-- **Normalized square diagram.** With `□ = τ^(*4)(0)` and `dν = ξ⁶ dk/(2π)⁶`: `Δ = V² □ / χ = (λ/C₄)
∫ φ_k⁴ dν(k)`. Stated for `0 < β < β_c` and `L ≥ 1`, where `S > 0` so that `λ = C₄V²/S³` is the
source quantity (at `β = 0` the Lean value of `λ` is `0`). -/
theorem square_diagram_normalization {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    flowV L β ^ 2 *
        (∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
          twoPoint L β x * twoPoint L β (y - x) * twoPoint L β (z - y) *
            twoPoint L β (-z)).toReal / chiReal L β =
      flowLambda L β / continuumC4 * ∫ θ, phi L β θ ^ 4 ∂nuMeasure L β := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hS : 0 < flowS L β := flowS_pos hL (by exact_mod_cast hβ0) hβ'
  have hC : continuumC4 ≠ 0 := by
    unfold continuumC4
    positivity
  rw [Auxiliary22.toReal_quad hβ]
  set Q := ∑' u, (∑' x, (twoPoint L β x).toReal * (twoPoint L β (u - x)).toReal) *
        (∑' x, (twoPoint L β x).toReal * (twoPoint L β (-u - x)).toReal) with hQ
  have hconv : ∀ u, Auxiliary22.conv2 L β u =
      (∑' x, (twoPoint L β x).toReal * (twoPoint L β (u - x)).toReal) / chiReal L β ^ 2 := by
    intro u
    rw [Auxiliary22.conv2, ← tsum_div_const]
    refine tsum_congr fun x => ?_
    simp only [normalizedTwoPoint]
    field_simp
  have hint : ∫ θ, phi L β θ ^ 4 = Q / chiReal L β ^ 4 := by
    rw [Auxiliary22.integral_phi_pow_four hβ, ← tsum_div_const]
    refine tsum_congr fun u => ?_
    rw [hconv, hconv]
    field_simp
  have hxi : corrLength L β ^ 6 = (flowS L β * chiReal L β) ^ 3 := by
    have : xiSqReal L β = flowS L β * chiReal L β := by
      unfold flowS; field_simp
    rw [show corrLength L β ^ 6 = (corrLength L β ^ 2) ^ 3 by ring, corrLength_sq, this]
  rw [nuMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), hint, hxi]
  unfold flowLambda
  rw [smul_eq_mul]
  field_simp

end Z6
