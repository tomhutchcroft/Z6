module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Foundations.FlowVariables
public import Z6.Proofs.FourierVarianceThresholds
public import Z6.Proofs.FourierEnvelopesExponentTwoAux5

/-!
# Fourier envelopes at exponent two: Rayleigh quotient at one point

The one-point step of the contraction threshold: the energy bound of the boundary form, the block
bound from the operator approximation, and Cauchy-Schwarz give `|r_k|² ≤ ψ² + error`.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2977
namespace FourierEnvelopesExponentTwo

variable {L : ℕ} {β : ℝ≥0}

theorem aux25_inner_block_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (hφ : 0 < phi L β θ) {ψ2 τ : ℝ} (hτ : 0 ≤ τ)
    (herr : (w19nsq L β (fun K => markedBlock L β (fun _ _ _ _ => 1) (normalizedMark L β θ) K -
        (ψ2 : ℂ) * markProjection L β θ (normalizedMark L β θ) K)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal τ) :
    (clusterInner L β (fourierMark θ)
      (markedBlock L β (fun _ _ _ _ => 1) (fourierMark θ))).re ≤ phi L β θ * (ψ2 + τ) := by
  rw [Auxiliary265.markProjection_normalizedMark hβ θ hφ] at herr
  set u := normalizedMark L β θ with hu
  set B := markedBlock L β (fun _ _ _ _ => 1) with hB
  set Rv : Set (Fin 6 → ℤ) → ℂ := fun K => B u K - (ψ2 : ℂ) * u K with hRv
  have hs : 0 < Real.sqrt (phi L β θ) := Real.sqrt_pos.2 hφ
  have hXu : fourierMark θ = fun K => (((Real.sqrt (phi L β θ)) : ℝ) : ℂ) * u K := by
    funext K
    rw [hu, Auxiliary265.normalizedMark_eq, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hs.ne']
    simp
  have hu1 : w19nsq L β u ≠ ⊤ := by
    rw [hu, aux25_nsq_normalizedMark hβ θ hφ]; exact ENNReal.one_ne_top
  have hRvfin : w19nsq L β Rv ≠ ⊤ := by
    intro h
    rw [h, ENNReal.top_rpow_of_pos (by norm_num)] at herr
    exact absurd (top_le_iff.1 herr) ENNReal.ofReal_ne_top
  have hRvτ : ‖clusterInner L β u Rv‖ ≤ τ := by
    refine (aux25_norm_inner_le hβ hu1 hRvfin).trans ?_
    have h1 : (w19nsq L β u).toReal = 1 := by
      rw [hu, aux25_nsq_normalizedMark hβ θ hφ]; simp
    rw [h1, Real.one_rpow, one_mul, ENNReal.toReal_rpow]
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top herr
    rwa [ENNReal.toReal_ofReal hτ] at this
  have hψu : w19nsq L β (fun K => (ψ2 : ℂ) * u K) ≠ ⊤ := by
    rw [aux25_nsq_const_mul hβ]
    exact ENNReal.mul_ne_top (ENNReal.pow_ne_top ENNReal.coe_ne_top) hu1
  have hBu : B u = fun K => (ψ2 : ℂ) * u K + Rv K := by
    funext K; simp [hRv]
  have hip : clusterInner L β u (B u) = (ψ2 : ℂ) + clusterInner L β u Rv := by
    rw [hBu, aux25_inner_add_right hβ hu1 hψu hRvfin, Auxiliary265.inner_const_mul_right,
      show clusterInner L β u u = 1 from Auxiliary265.inner_normalizedMark_self hβ θ hφ, mul_one]
  have hmain : clusterInner L β (fourierMark θ) (B (fourierMark θ)) =
      ((phi L β θ : ℝ) : ℂ) * clusterInner L β u (B u) := by
    rw [hXu, show B (fun K => (((Real.sqrt (phi L β θ)) : ℝ) : ℂ) * u K) =
      fun K => (((Real.sqrt (phi L β θ)) : ℝ) : ℂ) * B u K from Auxiliary265.markedBlock_const_mul _ _ _,
      Auxiliary265.inner_const_mul_left, Auxiliary265.inner_const_mul_right, Complex.conj_ofReal,
      ← mul_assoc, ← Complex.ofReal_mul, Real.mul_self_sqrt hφ.le]
  rw [hmain, Complex.re_ofReal_mul, hip]
  have hre : ((ψ2 : ℂ) + clusterInner L β u Rv).re ≤ ψ2 + τ := by
    rw [Complex.add_re, Complex.ofReal_re]
    have := (Complex.re_le_norm (clusterInner L β u Rv))
    linarith
  exact mul_le_mul_of_nonneg_left hre hφ.le

/-- The one-point Rayleigh bound: `|r|² ≤ ψ² + error + C₁ d^(3/100)` above `d²`. -/
theorem aux25_rayleigh_point (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {C₁ d a : ℝ} (hC₁ : 0 ≤ C₁) (hd : 0 < d)
    (hdφ : d ^ 2 ≤ phi L β θ)
    (hen : w19nsq L β (contactOperator L β (fourierMark θ)) ≠ ⊤)
    (hE : (w19nsq L β (contactOperator L β (fourierMark θ))).toReal ≤
      (clusterInner L β (fourierMark θ)
        (markedBlock L β (fun _ _ _ _ => 1) (fourierMark θ))).re +
        C₁ * d ^ (1 / 20 : ℝ) * phi L β θ ^ (99 / 100 : ℝ))
    (hB : (clusterInner L β (fourierMark θ)
        (markedBlock L β (fun _ _ _ _ => 1) (fourierMark θ))).re ≤ phi L β θ * a) :
    ‖markRayleigh L β θ‖ ^ 2 ≤ a + C₁ * d ^ (3 / 100 : ℝ) := by
  have hφ : 0 < phi L β θ := lt_of_lt_of_le (by positivity) hdφ
  have hrs := aux25_rayleigh_sq_mul_le hβ θ hen
  have hab := Auxiliary265.rpow_absorb_above hd hdφ
  have hR : C₁ * d ^ (1 / 20 : ℝ) * phi L β θ ^ (99 / 100 : ℝ) ≤
      C₁ * d ^ (3 / 100 : ℝ) * phi L β θ := by
    calc C₁ * d ^ (1 / 20 : ℝ) * phi L β θ ^ (99 / 100 : ℝ)
        = C₁ * (d ^ (1 / 20 : ℝ) * phi L β θ ^ (99 / 100 : ℝ)) := by ring
      _ ≤ C₁ * (d ^ (3 / 100 : ℝ) * phi L β θ) := by gcongr
      _ = _ := by ring
  have h1 : ‖markRayleigh L β θ‖ ^ 2 * phi L β θ ≤ (a + C₁ * d ^ (3 / 100 : ℝ)) * phi L β θ := by
    nlinarith
  exact le_of_mul_le_mul_right h1 hφ

theorem aux25_psi_sq_le {w Rc : ℝ} (hRc : 0 < Rc) (hw : Rc ≤ w) :
    profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) w)) ^ 2 ≤ 144 / Rc ^ 4 := by
  have hn : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) w) : EuclideanSpace ℝ (Fin 6))‖ = |w| := by
    simp
  unfold profilePsi
  rw [hn, sq_abs]
  have hw2 : Rc ^ 2 ≤ w ^ 2 := pow_le_pow_left₀ hRc.le hw 2
  have hR2 : 0 < Rc ^ 2 := by positivity
  have h1 : 1 / (1 + w ^ 2 / 12) ≤ 12 / Rc ^ 2 := by
    rw [div_le_div_iff₀ (by positivity) hR2]
    nlinarith
  have h0 : 0 ≤ 1 / (1 + w ^ 2 / 12) := by positivity
  calc (1 / (1 + w ^ 2 / 12)) ^ 2 ≤ (12 / Rc ^ 2) ^ 2 := pow_le_pow_left₀ h0 h1 2
    _ = 144 / Rc ^ 4 := by field_simp; norm_num

theorem aux25_contract_stopped (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {C₁ e d τ Rc : ℝ} (hC₁ : 0 ≤ C₁) (he0 : 0 ≤ e) (hd : 0 < d)
    (hdφ : d ^ 2 ≤ phi L β θ) (hRc : 0 < Rc)
    (hw : Rc ≤ torusFreqNorm θ * corrLength L β)
    (hen : w19nsq L β (contactOperator L β (fourierMark θ)) ≠ ⊤)
    (hE : (w19nsq L β (contactOperator L β (fourierMark θ))).toReal ≤
      (clusterInner L β (fourierMark θ)
        (markedBlock L β (fun _ _ _ _ => 1) (fourierMark θ))).re +
        C₁ * d ^ (1 / 20 : ℝ) * phi L β θ ^ (99 / 100 : ℝ))
    (herr : (w19nsq L β (fun K => markedBlock L β (fun _ _ _ _ => 1) (normalizedMark L β θ) K -
        ((profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6)
          (torusFreqNorm θ * corrLength L β))) ^ 2 : ℝ) : ℂ) *
          markProjection L β θ (normalizedMark L β θ) K)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal e)
    (hτ : 0 ≤ τ) (hs1 : 144 / Rc ^ 4 ≤ τ ^ 2 / 3) (hs2 : e ≤ τ ^ 2 / 3)
    (hs3 : C₁ * d ^ (3 / 100 : ℝ) ≤ τ ^ 2 / 3) : ‖markRayleigh L β θ‖ ≤ τ := by
  have hφ : 0 < phi L β θ := lt_of_lt_of_le (by positivity) hdφ
  have hψ := aux25_psi_sq_le hRc hw
  have hψ0 : 0 ≤ profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6)
      (torusFreqNorm θ * corrLength L β))) ^ 2 := sq_nonneg _
  set ψ2 := profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6)
      (torusFreqNorm θ * corrLength L β))) ^ 2 with hψ2
  have hB := aux25_inner_block_le hβ θ hφ he0 herr
  have hr := aux25_rayleigh_point hβ θ hC₁ hd hdφ hen hE hB
  have : ‖markRayleigh L β θ‖ ^ 2 ≤ τ ^ 2 := by linarith
  exact le_of_sq_le_sq this hτ

end FourierEnvelopesExponentTwo
end Auxiliary2977
end Z6

end
