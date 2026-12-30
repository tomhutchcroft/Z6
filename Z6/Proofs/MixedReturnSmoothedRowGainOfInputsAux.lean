module

public import Mathlib
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
import Z6.External.YoungConvolution
import Z6.Proofs.MixedReturnHighFrequencyNormsSuppliersAux
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux2
import TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp

/-! Real-variable estimates for the envelope on the lookback (the floored clauses absorbed below a
small scale), the polynomial test-class bound with a general mass, the smoothing of a test by a
probability kernel (Young's inequality and the transform of a convolution), the reciprocal
coupling read as a bound on the coupling, and the closing power count. -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary2633

/-- The floored envelope clauses imply the polynomial envelope with twice the constant when the
frequency is below `A σ^(-9/40)` and `σ` is small against `A`. -/
theorem env_real {C σ A w ς φ q : ℝ} (hC : 0 ≤ C) (hσ0 : 0 < σ) (hA : 1 ≤ A)
    (hσ : σ ^ (1 / 40 : ℝ) * (16 * A ^ 4) ≤ 1) (hς0 : 0 < ς) (hς : ς ≤ 1 / 20) (hw0 : 0 ≤ w)
    (hw : w ≤ A * σ ^ (-(9 / 40) : ℝ))
    (hφ : φ ≤ C * ((1 + min w (σ ^ (-(1 / 4) : ℝ))) ^ (-2 + ς) + σ ^ 2))
    (hq : q ≤ C * ((1 + w) ^ (-4 + ς) + σ ^ (1 - ς))) :
    φ ≤ 2 * C * (1 + w) ^ (-2 + ς) ∧ q ≤ 2 * C * (1 + w) ^ (-4 + 2 * ς) := by
  set s := σ ^ (1 / 40 : ℝ) with hs
  have hs0 : 0 < s := Real.rpow_pos_of_pos hσ0 _
  have hA4 : 1 ≤ A ^ 4 := one_le_pow₀ hA
  have hAA : A ≤ A ^ 4 := by
    calc A = A * 1 := (mul_one A).symm
      _ ≤ A * A ^ 3 := mul_le_mul_of_nonneg_left (one_le_pow₀ hA) (by linarith)
      _ = A ^ 4 := by ring
  set t := s⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 hs0
  have h16 : 16 * A ^ 4 ≤ t := by
    rw [ht, le_inv_comm₀ (by positivity) hs0]
    rw [le_inv_comm₀ hs0 (by positivity)]
    rw [← one_div, le_div_iff₀ (by positivity)]
    linarith
  have ht1 : 1 ≤ t := by nlinarith
  have hAt : A ≤ t := by nlinarith
  have hpow : ∀ r : ℝ, σ ^ (-(r / 40)) = t ^ r := by
    intro r
    rw [ht, hs, ← Real.rpow_neg_one, ← Real.rpow_mul hσ0.le, ← Real.rpow_mul hσ0.le]
    ring_nf
  have e9 : σ ^ (-(9 / 40) : ℝ) = t ^ (9 : ℕ) := by
    rw [← Real.rpow_natCast, ← hpow]; norm_num
  have e10 : σ ^ (-(1 / 4) : ℝ) = t ^ (10 : ℕ) := by
    rw [← Real.rpow_natCast, ← hpow]; norm_num
  have e80 : σ ^ (2 : ℕ) = (t ^ (80 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast t, ← hpow, Real.rpow_neg hσ0.le, inv_inv, ← Real.rpow_natCast]
    norm_num
  have e38 : σ ^ (19 / 20 : ℝ) = (t ^ (38 : ℕ))⁻¹ := by
    rw [← Real.rpow_natCast t, ← hpow, Real.rpow_neg hσ0.le, inv_inv]
    norm_num
  have hσ1 : σ ≤ 1 := by
    have : s ≤ 1 := by
      have := mul_le_mul_of_nonneg_left (show (1 : ℝ) ≤ 16 * A ^ 4 by nlinarith) hs0.le
      linarith
    have h40 : σ = s ^ (40 : ℕ) := by
      rw [hs, ← Real.rpow_natCast, ← Real.rpow_mul hσ0.le]; norm_num
    rw [h40]; exact pow_le_one₀ hs0.le this
  set W := 1 + w with hW
  have hW1 : 1 ≤ W := by linarith
  have ht9 : 1 ≤ t ^ 9 := one_le_pow₀ ht1
  have hwt : w ≤ A * t ^ 9 := by rw [← e9]; exact hw
  have hWle : W ≤ 2 * A * t ^ 9 := by nlinarith
  have hW4 : W ^ 4 ≤ t ^ 38 := by
    calc W ^ 4 ≤ (2 * A * t ^ 9) ^ 4 := pow_le_pow_left₀ (by linarith) hWle 4
      _ = 16 * A ^ 4 * t ^ 36 := by ring
      _ ≤ t * t ^ 36 := mul_le_mul_of_nonneg_right h16 (by positivity)
      _ = t ^ 37 := by ring
      _ ≤ t ^ 38 := pow_le_pow_right₀ ht1 (by norm_num)
  have hW2 : W ^ 2 ≤ t ^ 80 := by
    calc W ^ 2 ≤ W ^ 4 := pow_le_pow_right₀ hW1 (by norm_num)
      _ ≤ t ^ 38 := hW4
      _ ≤ t ^ 80 := pow_le_pow_right₀ ht1 (by norm_num)
  have hmin : min w (σ ^ (-(1 / 4) : ℝ)) = w := by
    apply min_eq_left
    rw [e10]
    calc w ≤ A * t ^ 9 := hwt
      _ ≤ t * t ^ 9 := mul_le_mul_of_nonneg_right hAt (by positivity)
      _ = t ^ 10 := by ring
  have hWpos : 0 < W := by linarith
  have hneg2 : (W ^ 2)⁻¹ ≤ W ^ (-2 + ς) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hWpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hW1 (by push_cast; linarith)
  have hneg4 : (W ^ 4)⁻¹ ≤ W ^ (-4 + 2 * ς) := by
    rw [← Real.rpow_natCast, ← Real.rpow_neg hWpos.le]
    exact Real.rpow_le_rpow_of_exponent_le hW1 (by push_cast; linarith)
  constructor
  · have h2 : σ ^ 2 ≤ W ^ (-2 + ς) := by
      refine le_trans ?_ hneg2
      rw [e80]
      exact inv_anti₀ (by positivity) hW2
    rw [hmin] at hφ
    calc φ ≤ C * (W ^ (-2 + ς) + W ^ (-2 + ς)) :=
          hφ.trans (mul_le_mul_of_nonneg_left (by linarith) hC)
      _ = 2 * C * W ^ (-2 + ς) := by ring
  · have h1 : W ^ (-4 + ς) ≤ W ^ (-4 + 2 * ς) :=
      Real.rpow_le_rpow_of_exponent_le hW1 (by linarith)
    have h2 : σ ^ (1 - ς) ≤ W ^ (-4 + 2 * ς) := by
      calc σ ^ (1 - ς) ≤ σ ^ (19 / 20 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_ge hσ0 hσ1 (by linarith)
        _ = (t ^ 38)⁻¹ := e38
        _ ≤ (W ^ 4)⁻¹ := inv_anti₀ (by positivity) hW4
        _ ≤ _ := hneg4
    calc q ≤ C * (W ^ (-4 + 2 * ς) + W ^ (-4 + 2 * ς)) :=
          hq.trans (mul_le_mul_of_nonneg_left (by linarith) hC)
      _ = 2 * C * W ^ (-4 + 2 * ς) := by ring

/-- The polynomial test-class bound (mass, unscaled `ℓ²`, pairing) for a nonnegative test of
mass at most `A`, against a weight at most one. -/
theorem test_bound {μ g : (Fin 6 → ℤ) → ℝ} {A : ℝ} (hA : 0 < A) (hμ : ∀ x, μ x ≤ 1)
    (hg : ∀ x, 0 ≤ g x) (hmass : (∑' x, ENNReal.ofReal (g x)) ≤ ENNReal.ofReal A) :
    ((∑' x, ENNReal.ofReal (g x)) + eLpNorm g 2 Measure.count +
      (∑' x, ENNReal.ofReal (μ x * g x))) ≤ ENNReal.ofReal (3 * A) := by
  have h1 : ∀ x, g x ≤ A := fun x =>
    (ENNReal.ofReal_le_ofReal_iff hA.le).1 ((le_tsum _ x).trans hmass)
  have hmeas : AEStronglyMeasurable g Measure.count :=
    (measurable_of_countable g).aestronglyMeasurable
  have hL1 : eLpNorm g 1 Measure.count ≤ ENNReal.ofReal A := by
    rw [eLpNorm_one_eq_lintegral_eNorm hmeas, lintegral_count]
    refine le_trans (le_of_eq ?_) hmass
    exact tsum_congr fun x => by rw [← ofReal_norm, Real.norm_of_nonneg (hg x)]
  have hL2 : eLpNorm g 2 Measure.count ≤ ENNReal.ofReal A :=
    eLpNorm_le_of_exponent_le hmeas (by norm_num) (by norm_num) hA hL1
      (ae_of_all _ fun x => by rw [Real.norm_of_nonneg (hg x)]; exact h1 x)
  have hPair : (∑' x, ENNReal.ofReal (μ x * g x)) ≤ ENNReal.ofReal A :=
    (tsum_le_tsum fun x =>
      ENNReal.ofReal_le_ofReal (mul_le_of_le_one_left (hg x) (hμ x))).trans hmass
  calc _ ≤ ENNReal.ofReal A + ENNReal.ofReal A + ENNReal.ofReal A :=
        add_le_add (add_le_add hmass hL2) hPair
    _ = ENNReal.ofReal (3 * A) := by
      rw [← ENNReal.ofReal_add hA.le hA.le, ← ENNReal.ofReal_add (by linarith) hA.le]
      ring_nf

/-- The `ℓ¹` norm of a probability kernel. -/
theorem eLpNorm_one_prob {S : (Fin 6 → ℤ) → ℝ} (hS0 : ∀ x, 0 ≤ S x) (hS : Summable S)
    (hS1 : ∑' x, S x = 1) : eLpNorm S 1 Measure.count = 1 := by
  rw [eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable S).aestronglyMeasurable,
    lintegral_count]
  have : (∑' x, ‖S x‖ₑ) = ∑' x, ENNReal.ofReal (S x) :=
    tsum_congr fun x => by rw [← ofReal_norm, Real.norm_of_nonneg (hS0 x)]
  rw [this, ← ENNReal.ofReal_tsum_of_nonneg hS0 hS, hS1, ENNReal.ofReal_one]

/-- Smoothing by a probability kernel does not increase an `ℓᵖ` norm (Young). -/
theorem young_prob {S f : (Fin 6 → ℤ) → ℝ} (hS0 : ∀ x, 0 ≤ S x) (hS : Summable S)
    (hS1 : ∑' x, S x = 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    eLpNorm (fun x => ∑' z, S z * f (x - z)) p Measure.count ≤ eLpNorm f p Measure.count := by
  have h := eLpNorm_convolution_le (p := 1) (q := p) (r := p) le_rfl hp hp
    (by rw [inv_one]) S f
  rwa [eLpNorm_one_prob hS0 hS hS1, one_mul] at h

/-- The same for the scaled norm. -/
theorem scaledNorm_smooth_le (L : ℕ) (β : ℝ≥0) {S f : (Fin 6 → ℤ) → ℝ} (hS0 : ∀ x, 0 ≤ S x)
    (hS : Summable S) (hS1 : ∑' x, S x = 1) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    scaledNorm L β p (fun x => ∑' z, S z * f (x - z)) ≤ scaledNorm L β p f := by
  unfold scaledNorm
  gcongr
  exact young_prob hS0 hS hS1 hp

/-- A nonnegative family with finite sum of values in `ℝ≥0∞` is summable. -/
theorem summable_of_tsum_ofReal {f : (Fin 6 → ℤ) → ℝ} (hf0 : ∀ x, 0 ≤ f x)
    (hf : (∑' x, ENNReal.ofReal (f x)) ≠ ⊤) : Summable f :=
  (ENNReal.summable_toReal hf).congr fun x => ENNReal.toReal_ofReal (hf0 x)

/-- The transform of the smoothed test vanishes where the transform of the kernel vanishes. -/
theorem hat_smooth_eq_zero {S f : (Fin 6 → ℤ) → ℝ} (hS0 : ∀ x, 0 ≤ S x) (hS : Summable S)
    (hf0 : ∀ x, 0 ≤ f x) (hf : Summable f) (θ : UnitAddTorus (Fin 6))
    (h0 : ∑' x, (S x : ℂ) • mFourier x θ = 0) :
    ∑' x, ((∑' z, S z * f (x - z) : ℝ) : ℂ) • mFourier x θ = 0 := by
  have hSa : Summable fun x => |S x| := hS.congr fun x => (abs_of_nonneg (hS0 x)).symm
  have hfa : Summable fun x => |f x| := hf.congr fun x => (abs_of_nonneg (hf0 x)).symm
  have key := Auxiliary2479.hat_conv S f hSa hfa θ
  have e : ∀ x, ((S ⋆ᵣ₊ f) x : ℝ) = ∑' z, S z * f (x - z) := fun x => Auxiliary501.conv_eq S f x
  simp_rw [e] at key
  rw [key, h0, zero_mul]

/-- The reciprocal coupling bound read as a bound on the coupling. -/
theorem lam_le {l₀ l δ Δ : ℝ} (hl₀ : 0 < l₀) (hΔ : 0 ≤ Δ) (hδ : δ ≤ 1)
    (h : l₀⁻¹ + (21 / 2 - δ) * Δ ≤ l⁻¹) : 0 < l ∧ l ≤ l₀ := by
  have h1 : l₀⁻¹ ≤ l⁻¹ := by nlinarith
  have h2 : 0 < l⁻¹ := (inv_pos.2 hl₀).trans_le h1
  have hl : 0 < l := inv_pos.1 h2
  exact ⟨hl, (inv_le_inv₀ hl₀ hl).1 h1⟩

/-- A coupling comparable to the scale bounds the radius `d^(-9/40)`. -/
theorem radius_le {d σ c : ℝ} (hσ : 0 < σ) (hc : 0 < c) (hc1 : c ≤ 1) (hd : c / 2 * σ ≤ d) :
    d ^ (-(9 / 40) : ℝ) ≤ 2 / c * σ ^ (-(9 / 40) : ℝ) := by
  have hc2 : 0 < c / 2 := by positivity
  calc d ^ (-(9 / 40) : ℝ) ≤ (c / 2 * σ) ^ (-(9 / 40) : ℝ) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hd (by norm_num)
    _ = (c / 2) ^ (-(9 / 40) : ℝ) * σ ^ (-(9 / 40) : ℝ) := Real.mul_rpow hc2.le hσ.le
    _ ≤ (c / 2) ^ (-1 : ℝ) * σ ^ (-(9 / 40) : ℝ) := by
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_ge hc2 (by linarith) (by norm_num))
          (Real.rpow_nonneg hσ.le _)
    _ = 2 / c * σ ^ (-(9 / 40) : ℝ) := by
        rw [Real.rpow_neg_one, inv_div]

/-- The closing power count: the refined row bound and the remainder `λ^50` fit under the
target `C λ^(-ε) G u λ^(1/20)`. -/
theorem close_real {C58 Ccb M c d G u ε Y Z : ℝ} (hC58 : 0 ≤ C58) (hCcb : 0 ≤ Ccb) (hc : 0 < c)
    (hd0 : 0 < d) (hd1 : d ≤ 1) (hε : 0 ≤ ε) (hG : c * d ≤ G) (hu : d ^ (48 : ℝ) ≤ u)
    (hY : Y ≤ Ccb * d ^ (-(ε / 2))) (hZ0 : 0 ≤ Z) (hZ : Z ≤ M * d ^ (1 / 20 : ℝ)) :
    C58 * d ^ (-(ε / 2)) * G * u * Y * Z + C58 * d ^ (50 : ℝ) ≤
      (C58 * Ccb * M + C58 / c) * d ^ (-ε) * G * u * d ^ (1 / 20 : ℝ) := by
  have hG0 : 0 ≤ G := le_trans (by positivity) hG
  have hu0 : 0 ≤ u := le_trans (by positivity) hu
  have hh : d ^ (-(ε / 2)) * d ^ (-(ε / 2)) = d ^ (-ε) := by
    rw [← Real.rpow_add hd0]; ring_nf
  have hX0 : 0 ≤ C58 * d ^ (-(ε / 2)) * G * u := by positivity
  have t1 : C58 * d ^ (-(ε / 2)) * G * u * Y * Z ≤
      C58 * Ccb * M * d ^ (-ε) * G * u * d ^ (1 / 20 : ℝ) := by
    calc C58 * d ^ (-(ε / 2)) * G * u * Y * Z ≤
          C58 * d ^ (-(ε / 2)) * G * u * (Ccb * d ^ (-(ε / 2))) * (M * d ^ (1 / 20 : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hY hX0) hZ hZ0 (by positivity)
      _ = C58 * Ccb * M * (d ^ (-(ε / 2)) * d ^ (-(ε / 2))) * G * u * d ^ (1 / 20 : ℝ) := by ring
      _ = _ := by rw [hh]
  have hone : 1 ≤ d ^ (-ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd0 hd1 (by linarith)
  have h20 : d ≤ d ^ (1 / 20 : ℝ) := by
    have := Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (show (1 / 20 : ℝ) ≤ 1 by norm_num)
    rwa [Real.rpow_one] at this
  have h50 : d ^ (50 : ℝ) = d * d ^ (48 : ℝ) * d := by
    have e1 : (50 : ℝ) = ((50 : ℕ) : ℝ) := by norm_num
    have e2 : (48 : ℝ) = ((48 : ℕ) : ℝ) := by norm_num
    rw [e1, e2, Real.rpow_natCast, Real.rpow_natCast]
    ring
  have t2 : C58 * d ^ (50 : ℝ) ≤ C58 / c * d ^ (-ε) * G * u * d ^ (1 / 20 : ℝ) := by
    have key : c * d ^ (50 : ℝ) ≤ d ^ (-ε) * G * u * d ^ (1 / 20 : ℝ) := by
      rw [h50]
      calc c * (d * d ^ (48 : ℝ) * d) = 1 * (c * d) * d ^ (48 : ℝ) * d := by ring
        _ ≤ d ^ (-ε) * G * u * d ^ (1 / 20 : ℝ) := by
          gcongr
    calc C58 * d ^ (50 : ℝ) = C58 / c * (c * d ^ (50 : ℝ)) := by field_simp
      _ ≤ C58 / c * (d ^ (-ε) * G * u * d ^ (1 / 20 : ℝ)) :=
          mul_le_mul_of_nonneg_left key (by positivity)
      _ = _ := by ring
  calc _ ≤ C58 * Ccb * M * d ^ (-ε) * G * u * d ^ (1 / 20 : ℝ) +
        C58 / c * d ^ (-ε) * G * u * d ^ (1 / 20 : ℝ) := add_le_add t1 t2
    _ = _ := by ring

/-- The exponent of the `(q₀/2)` arm norm for `q₀ = 3 + r`, `r ≤ ε`. -/
theorem exp_bound {r ε q₀ : ℝ} (hr0 : 0 < r) (hrε : r ≤ ε) (hq : q₀ = 3 + r) :
    3 / (q₀ / 2) - 2 ≤ 0 ∧ -(ε / 2) ≤ 8 / 25 * (3 / (q₀ / 2) - 2) := by
  subst hq
  have hq0 : 0 < 3 + r := by linarith
  constructor
  · rw [div_div_eq_mul_div, sub_nonpos, div_le_iff₀ hq0]; linarith
  · have h6 : 2 - 2 * r / 3 ≤ 3 / ((3 + r) / 2) := by
      rw [div_div_eq_mul_div, le_div_iff₀ hq0]; nlinarith
    nlinarith

end Auxiliary2633
end Z6
