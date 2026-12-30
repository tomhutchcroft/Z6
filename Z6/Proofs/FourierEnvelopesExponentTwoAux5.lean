module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Proofs.FourierVarianceThresholds
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.Foundations.Brackets
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Fourier envelopes at exponent two: the squared norm of a cluster function

This file defines the squared norm of a cluster function and proves nine lemmas about it
(Cauchy-Schwarz for the cluster inner product, the norm of the Fourier mark, the Rayleigh
inequality).
-/

@[expose] public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2977
namespace FourierEnvelopesExponentTwo

open Auxiliary265

/-- The squared norm `Ê |f|²` of a cluster function, with an exposed body. -/
noncomputable def w19nsq (L : ℕ) (β : ℝ≥0) (f : Set (Fin 6 → ℤ) → ℂ) : ℝ≥0∞ :=
  volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2)

section Nsq

variable {L : ℕ} {β : ℝ≥0}

theorem aux25_lintegral_enorm_inner_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : Set (Fin 6 → ℤ) → ℂ) :
    ∫⁻ ω, ‖((((cluster ω 0).encard : ℝ≥0∞).toReal : ℝ) : ℂ) *
        (conj (f (cluster ω 0)) * g (cluster ω 0))‖ₑ ∂percolationMeasure L β ≤
      (w19nsq L β f) ^ (1 / 2 : ℝ) * (w19nsq L β g) ^ (1 / 2 : ℝ) * susceptibility L β := by
  refine le_trans (lintegral_mono fun ω => enorm_weight_mul_le _ _ _) ?_
  exact lintegral_cs hβ (fun K => ‖f K‖ₑ) (fun K => ‖g K‖ₑ)

theorem aux25_integrable_inner (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {f g : Set (Fin 6 → ℤ) → ℂ} (hf : w19nsq L β f ≠ ⊤) (hg : w19nsq L β g ≠ ⊤) :
    Integrable (fun ω => ((((cluster ω 0).encard : ℝ≥0∞).toReal : ℝ) : ℂ) *
        (conj (f (cluster ω 0)) * g (cluster ω 0))) (percolationMeasure L β) := by
  refine ⟨aestronglyMeasurable_comp_cluster hβ
    (fun K => ((((K.encard : ℝ≥0∞).toReal : ℝ) : ℂ) * (conj (f K) * g K))), ?_⟩
  refine lt_of_le_of_lt (aux25_lintegral_enorm_inner_le hβ f g) ?_
  exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf)
    (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hg)) (susceptibility_lt_top hβ)

theorem aux25_norm_inner_le (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {f g : Set (Fin 6 → ℤ) → ℂ} (hf : w19nsq L β f ≠ ⊤) (hg : w19nsq L β g ≠ ⊤) :
    ‖clusterInner L β f g‖ ≤
      ((w19nsq L β f).toReal) ^ (1 / 2 : ℝ) * ((w19nsq L β g).toReal) ^ (1 / 2 : ℝ) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hint := aux25_integrable_inner hβ hf hg
  have h1 : ‖clusterInner L β f g‖ = ‖∫ ω, ((((cluster ω 0).encard : ℝ≥0∞).toReal : ℝ) : ℂ) *
        (conj (f (cluster ω 0)) * g (cluster ω 0)) ∂percolationMeasure L β‖ / chiReal L β := by
    rw [clusterInner, volumeBiasedComplex, norm_div, Complex.norm_real, Real.norm_of_nonneg hχ.le]
  rw [h1, div_le_iff₀ hχ]
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [integral_norm_eq_lintegral_eNorm hint.aestronglyMeasurable]
  have h2 := ENNReal.toReal_mono
    (ENNReal.mul_ne_top (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hf)
      (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hg)) (susceptibility_lt_top hβ).ne)
    (aux25_lintegral_enorm_inner_le hβ f g)
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ← ENNReal.toReal_rpow, ← ENNReal.toReal_rpow,
    ← chiReal_coe] at h2
  exact h2

theorem aux25_inner_add_right (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {f g h : Set (Fin 6 → ℤ) → ℂ} (hf : w19nsq L β f ≠ ⊤) (hg : w19nsq L β g ≠ ⊤)
    (hh : w19nsq L β h ≠ ⊤) :
    clusterInner L β f (fun K => g K + h K) = clusterInner L β f g + clusterInner L β f h := by
  simp only [clusterInner, volumeBiasedComplex]
  rw [← add_div, ← integral_add (aux25_integrable_inner hβ hf hg) (aux25_integrable_inner hβ hf hh)]
  congr 2
  funext ω
  ring

theorem aux25_nsq_const_mul (hβ : (β : ℝ≥0∞) < criticalIntensity L) (c : ℂ)
    (f : Set (Fin 6 → ℤ) → ℂ) :
    w19nsq L β (fun K => c * f K) = (‖c‖₊ : ℝ≥0∞) ^ 2 * w19nsq L β f := by
  unfold w19nsq
  rw [← volumeBiased_const_mul hβ]
  congr 1
  funext K
  rw [nnNorm_mul, ENNReal.coe_mul, mul_pow]

theorem aux25_nsq_fourierMark_le_one (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) : w19nsq L β (fourierMark θ) ≤ 1 := by
  rw [← volumeBiased_one hβ]
  refine volumeBiased_mono' fun K => ?_
  have h : ‖fourierMark θ K‖₊ ≤ 1 := by
    rw [← NNReal.coe_le_coe]; simpa using norm_fourierMark_le θ K
  calc (‖fourierMark θ K‖₊ : ℝ≥0∞) ^ 2 ≤ 1 ^ 2 := by gcongr; exact_mod_cast h
    _ = 1 := one_pow 2

theorem aux25_nsq_fourierMark (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    w19nsq L β (fourierMark θ) = ENNReal.ofReal (phi L β θ) ∧ 0 ≤ phi L β θ := by
  have hfin : w19nsq L β (fourierMark θ) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (aux25_nsq_fourierMark_le_one hβ θ)
  have h := Auxiliary49.volumeBiasedReal_eq_toReal hβ
    (fun A => ‖fourierMark θ A‖ ^ 2) (fun K => by positivity)
  have h2 : (fun K => ENNReal.ofReal (‖fourierMark θ K‖ ^ 2)) =
      fun K => (‖fourierMark θ K‖₊ : ℝ≥0∞) ^ 2 := by
    funext K
    rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    rfl
  have h3 : phi L β θ = (w19nsq L β (fourierMark θ)).toReal := by
    rw [← show volumeBiasedReal L β (fun A => ‖fourierMark θ A‖ ^ 2) = phi L β θ from
      fourier_mark_norm hβ θ]
    refine h.trans ?_
    rw [h2]
    rfl
  refine ⟨?_, by rw [h3]; exact ENNReal.toReal_nonneg⟩
  rw [h3, ENNReal.ofReal_toReal hfin]

theorem aux25_nsq_normalizedMark (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (hφ : 0 < phi L β θ) :
    w19nsq L β (normalizedMark L β θ) = 1 := by
  rw [normalizedMark_eq, aux25_nsq_const_mul hβ, (aux25_nsq_fourierMark hβ θ).1]
  have hs : 0 < Real.sqrt (phi L β θ) := Real.sqrt_pos.2 hφ
  have h1 : (‖(((Real.sqrt (phi L β θ))⁻¹ : ℝ) : ℂ)‖₊ : ℝ≥0∞) ^ 2 =
      ENNReal.ofReal ((phi L β θ)⁻¹) := by
    rw [show (‖(((Real.sqrt (phi L β θ))⁻¹ : ℝ) : ℂ)‖₊ : ℝ≥0∞) =
      ENNReal.ofReal ‖(((Real.sqrt (phi L β θ))⁻¹ : ℝ) : ℂ)‖ from (ofReal_norm _).symm,
      ← ENNReal.ofReal_pow (norm_nonneg _), Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.2 hs.le), inv_pow, Real.sq_sqrt hφ.le]
  rw [h1, ← ENNReal.ofReal_mul (inv_nonneg.2 hφ.le), inv_mul_cancel₀ hφ.ne']
  simp

theorem aux25_rayleigh_sq_mul_le (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (hT : w19nsq L β (contactOperator L β (fourierMark θ)) ≠ ⊤) :
    ‖markRayleigh L β θ‖ ^ 2 * phi L β θ ≤ (w19nsq L β (contactOperator L β (fourierMark θ))).toReal := by
  obtain ⟨hn, hφ0⟩ := aux25_nsq_fourierMark hβ θ
  rcases hφ0.eq_or_lt with h0 | hφ
  · rw [← h0]; simp only [mul_zero]; exact ENNReal.toReal_nonneg
  have hX : w19nsq L β (fourierMark θ) ≠ ⊤ := by rw [hn]; exact ENNReal.ofReal_ne_top
  have hcs := aux25_norm_inner_le hβ hX hT
  have hr : markRayleigh L β θ =
      clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)) / (phi L β θ : ℂ) := rfl
  have h1 : ‖markRayleigh L β θ‖ * phi L β θ ≤
      (phi L β θ) ^ (1 / 2 : ℝ) * ((w19nsq L β (contactOperator L β (fourierMark θ))).toReal) ^ (1 / 2 : ℝ) := by
    rw [hr, norm_div, Complex.norm_real, Real.norm_of_nonneg hφ.le, div_mul_cancel₀ _ hφ.ne']
    rwa [hn, ENNReal.toReal_ofReal hφ0] at hcs
  set E := (w19nsq L β (contactOperator L β (fourierMark θ))).toReal with hE
  have hE0 : 0 ≤ E := ENNReal.toReal_nonneg
  rw [← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at h1
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [mul_pow, mul_pow, Real.sq_sqrt hφ0, Real.sq_sqrt hE0] at h2
  have h4 : (‖markRayleigh L β θ‖ ^ 2 * phi L β θ) * phi L β θ ≤ E * phi L β θ := by
    nlinarith [h2]
  exact le_of_mul_le_mul_right h4 hφ

end Nsq

end FourierEnvelopesExponentTwo
end Auxiliary2977
end Z6

end
