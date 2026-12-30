module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Bridge.Critical
import Z6.Bridge.Law
import Z6.Proofs.MarkedRowCrudeSquareBoundAux

/-! # Parseval bounds for the pivotal difference -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary501

/-- Additive convolution as an unrestricted sum. -/
theorem conv_eq {R : Type*} [NonUnitalNonAssocSemiring R] [TopologicalSpace R]
    (f g : (Fin 6 → ℤ) → R) (z : Fin 6 → ℤ) : (f ⋆ᵣ₊ g) z = ∑' y, f y * g (z - y) := by
  rw [DiscreteConvolution.addRingConvolution_apply]
  let e : (Fin 6 → ℤ) ≃ DiscreteConvolution.addFiber z :=
    { toFun := fun y => ⟨(y, z - y), by simp [DiscreteConvolution.mem_addFiber]⟩
      invFun := fun ab => ab.1.1
      left_inv := fun y => rfl
      right_inv := fun ab => by
        obtain ⟨⟨a, b⟩, h⟩ := ab
        have h' : a + b = z := DiscreteConvolution.mem_addFiber.mp h
        apply Subtype.ext
        simp only
        rw [← h']
        simp }
  rw [← e.tsum_eq]
  rfl

theorem tsum_conv_ennreal (f g : (Fin 6 → ℤ) → ℝ≥0∞) :
    ∑' z, (f ⋆ᵣ₊ g) z = (∑' y, f y) * ∑' y, g y := by
  simp_rw [conv_eq]
  rw [tsum_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left, ← (Equiv.subRight y).tsum_eq g]
  rfl

theorem conv_nonneg {f g : (Fin 6 → ℤ) → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (x : Fin 6 → ℤ) : 0 ≤ (f ⋆ᵣ₊ g) x := by
  rw [conv_eq]
  exact tsum_nonneg fun y => mul_nonneg (hf0 _) (hg0 _)

theorem ofReal_conv {f g : (Fin 6 → ℤ) → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : Summable f) (hg : Summable g) (x : Fin 6 → ℤ) :
    ENNReal.ofReal ((f ⋆ᵣ₊ g) x) =
      ((fun y => ENNReal.ofReal (f y)) ⋆ᵣ₊ fun y => ENNReal.ofReal (g y)) x := by
  rw [conv_eq, conv_eq]
  rw [ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hf0 _) (hg0 _))]
  · exact tsum_congr fun y => ENNReal.ofReal_mul (hf0 _)
  · refine Summable.of_nonneg_of_le (fun y => mul_nonneg (hf0 _) (hg0 _)) (fun y => ?_)
      (hf.mul_right (∑' z, g z))
    exact mul_le_mul_of_nonneg_left (hg.le_tsum (x - y) fun z _ => hg0 z) (hf0 y)

theorem conv_summable {f g : (Fin 6 → ℤ) → ℝ} (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hf : Summable f) (hg : Summable g) : Summable (f ⋆ᵣ₊ g) := by
  have hfin : ∑' x, ((fun y => ENNReal.ofReal (f y)) ⋆ᵣ₊ fun y => ENNReal.ofReal (g y)) x ≠ ⊤ := by
    rw [tsum_conv_ennreal, ← ENNReal.ofReal_tsum_of_nonneg hf0 hf,
      ← ENNReal.ofReal_tsum_of_nonneg hg0 hg]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  have := ENNReal.summable_toReal hfin
  refine this.congr fun x => ?_
  rw [← ofReal_conv hf0 hg0 hf hg x, ENNReal.toReal_ofReal (conv_nonneg hf0 hg0 x)]

/-- For a symmetric `f`, `(f ∗ g)(x) = ∑ g z f (z - x)`. -/
theorem conv_symm {f g : (Fin 6 → ℤ) → ℝ} (hf : ∀ x, f (-x) = f x) (x : Fin 6 → ℤ) :
    (f ⋆ᵣ₊ g) x = ∑' z, g z * f (z - x) := by
  rw [conv_eq, ← (Equiv.subLeft x).tsum_eq]
  refine tsum_congr fun z => ?_
  simp only [Equiv.subLeft_apply, sub_sub_cancel]
  rw [mul_comm, ← hf (x - z), neg_sub]

/-- The transform of a convolution with a symmetric nonnegative summable family. -/
theorem conv_hat {f g : (Fin 6 → ℤ) → ℝ}
    (hf : Summable f) (hg : Summable g) (hsym : ∀ x, f (-x) = f x) (θ : UnitAddTorus (Fin 6)) :
    ∑' x, ((f ⋆ᵣ₊ g) x : ℂ) • mFourier x θ =
      (∑' x, (g x : ℂ) • mFourier x θ) * ∑' x, (f x : ℂ) • mFourier x θ := by
  have hfn : Summable fun x => ‖(f x : ℂ)‖ := by simpa only [Complex.norm_real] using hf.norm
  have hgn : Summable fun x => ‖(g x : ℂ)‖ := by simpa only [Complex.norm_real] using hg.norm
  have key := (Auxiliary214.conv_transform (fun x => (g x : ℂ)) (fun x => (f x : ℂ)) hgn hfn θ).2
  have e1 : ∀ y, (((f ⋆ᵣ₊ g) y : ℝ) : ℂ) =
      ∑' z, (g z : ℂ) * (f (z - y) : ℂ) := by
    intro y
    rw [conv_symm hsym, Complex.ofReal_tsum]
    simp only [Complex.ofReal_mul]
  have e2 : ∑' v, (f v : ℂ) * mFourier (-v) θ = ∑' x, (f x : ℂ) * mFourier x θ := by
    rw [← (Equiv.neg (Fin 6 → ℤ)).tsum_eq (fun v => (f v : ℂ) * mFourier (-v) θ)]
    refine tsum_congr fun v => ?_
    simp only [Equiv.neg_apply, neg_neg, hsym]
  simp_rw [e1, smul_eq_mul]
  rw [key, e2]

/-! ### The transform of the two-point function -/

theorem f_eq_tsum (L : ℕ) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    (chiReal L b : ℂ) * phiHat L b θ =
      ∑' x, ((twoPoint L b x).toReal : ℂ) • mFourier x θ := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : (chiReal L b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (chiReal_pos hb').ne'
  rw [phiHat, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  simp only [smul_eq_mul, normalizedTwoPoint]
  push_cast
  field_simp

theorem enorm_ofReal_sq' (r : ℝ) : ‖((r : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    sq_abs]

/-- Parseval for a summable real family. -/
theorem parseval_real {c : (Fin 6 → ℤ) → ℝ} (hc : Summable c) :
    ∑' x, ENNReal.ofReal (c x ^ 2) =
      ∫⁻ θ : UnitAddTorus (Fin 6), ‖∑' x, (c x : ℂ) • mFourier x θ‖ₑ ^ 2 := by
  have hn : Summable fun x => ‖(c x : ℂ)‖ := by
    simpa only [Complex.norm_real] using hc.norm
  have h1 := Auxiliary214.hy_forward (fun x => (c x : ℂ)) hn
  have h2 := Auxiliary214.hy_dual (fun x => (c x : ℂ)) hn
  simp only [enorm_ofReal_sq'] at h1 h2
  exact le_antisymm h2 h1

/-- Facts on the two-point function as a real family. -/
theorem tau_facts (L : ℕ) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    (∀ x, 0 ≤ (twoPoint L b x).toReal) ∧ Summable (fun x => (twoPoint L b x).toReal) ∧
      ∀ x, (twoPoint L b (-x)).toReal = (twoPoint L b x).toReal :=
  ⟨fun _ => ENNReal.toReal_nonneg, summable_twoPoint_toReal hb,
    fun x => by rw [twoPoint_neg]⟩

/-- The square bound transferred to Haar measure for the square of the transform. -/
theorem lintegral_hat_sq_le (L : ℕ) {b : ℝ≥0} (hξ : 0 < corrLength L b) {Q : ℝ}
    (hint : Integrable (fun k => phi L b k ^ 4) (nuMeasure L b))
    (hQ : ∫ k, phi L b k ^ 4 ∂nuMeasure L b ≤ Q) :
    ∫⁻ θ : UnitAddTorus (Fin 6), ‖((chiReal L b : ℂ) * phiHat L b θ) ^ 2‖ₑ ^ 2 ≤
      ENNReal.ofReal (chiReal L b ^ 4 * Q / corrLength L b ^ 6) := by
  have e1 : ∀ θ : UnitAddTorus (Fin 6), ‖((chiReal L b : ℂ) * phiHat L b θ) ^ 2‖ₑ ^ 2 =
      ENNReal.ofReal (chiReal L b ^ 4 * phi L b θ ^ 4) := by
    intro θ
    rw [phiHat_eq_ofReal_phi, ← Complex.ofReal_mul, ← Complex.ofReal_pow, enorm_ofReal_sq']
    congr 1
    ring
  simp_rw [e1]
  have hX : 0 < ENNReal.ofReal (corrLength L b ^ 6) := ENNReal.ofReal_pos.2 (by positivity)
  have hint' : Integrable (fun k => chiReal L b ^ 4 * phi L b k ^ 4) (nuMeasure L b) :=
    hint.const_mul _
  have h1 : ∫⁻ θ, ENNReal.ofReal (chiReal L b ^ 4 * phi L b θ ^ 4) ∂nuMeasure L b =
      ENNReal.ofReal (chiReal L b ^ 4 * ∫ k, phi L b k ^ 4 ∂nuMeasure L b) := by
    rw [← integral_const_mul]
    exact (ofReal_integral_eq_lintegral_ofReal hint'
      (Filter.Eventually.of_forall fun θ => by positivity)).symm
  have h2 : ∫⁻ θ, ENNReal.ofReal (chiReal L b ^ 4 * phi L b θ ^ 4) ∂nuMeasure L b =
      ENNReal.ofReal (corrLength L b ^ 6) *
        ∫⁻ θ : UnitAddTorus (Fin 6), ENNReal.ofReal (chiReal L b ^ 4 * phi L b θ ^ 4) := by
    rw [nuMeasure, lintegral_smul_measure, smul_eq_mul]
  have hχ4 : 0 ≤ chiReal L b ^ 4 := by positivity
  have h3 : ENNReal.ofReal (corrLength L b ^ 6) *
        ∫⁻ θ : UnitAddTorus (Fin 6), ENNReal.ofReal (chiReal L b ^ 4 * phi L b θ ^ 4) ≤
      ENNReal.ofReal (chiReal L b ^ 4 * Q) := by
    rw [← h2, h1]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hQ hχ4)
  rw [ENNReal.ofReal_div_of_pos (by positivity)]
  rw [ENNReal.le_div_iff_mul_le (Or.inl hX.ne') (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h3

/-- The finite truncations of `J ∗ τ ∗ τ` have `ℓ²` norm controlled by the square bound. -/
theorem B_sum_sq_le (L : ℕ) (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L b) {Q : ℝ}
    (hint : Integrable (fun k => phi L b k ^ 4) (nuMeasure L b))
    (hQ : ∫ k, phi L b k ^ 4 ∂nuMeasure L b ≤ Q) (s : Finset (Fin 6 → ℤ)) :
    ∑ z ∈ s, ((interaction L ⋆ᵣ₊ ((fun w => (twoPoint L b w).toReal) ⋆ᵣ₊
        fun w => (twoPoint L b w).toReal)) z) ^ 2 ≤
      chiReal L b ^ 4 * Q / corrLength L b ^ 6 := by
  obtain ⟨hτ0, hτs, hτneg⟩ := tau_facts L hb
  have hτ2s := conv_summable hτ0 hτ0 hτs hτs
  have hτ20 := conv_nonneg hτ0 hτ0
  have hJ0 := Bridge.interaction_nonneg L
  have hJs := Bridge.summable_interaction L
  have hBs := conv_summable hJ0 hτ20 hJs hτ2s
  have hQ0 : 0 ≤ Q := le_trans (integral_nonneg fun k => by positivity) hQ
  have hR : 0 ≤ chiReal L b ^ 4 * Q / corrLength L b ^ 6 := by positivity
  have hτhat : ∀ θ : UnitAddTorus (Fin 6),
      ∑' x, (((fun w => (twoPoint L b w).toReal) ⋆ᵣ₊ fun w => (twoPoint L b w).toReal) x : ℂ) •
        mFourier x θ = ((chiReal L b : ℂ) * phiHat L b θ) ^ 2 := by
    intro θ
    rw [conv_hat hτs hτs hτneg, ← f_eq_tsum L hb θ, sq]
  have hBhat : ∀ θ : UnitAddTorus (Fin 6),
      ∑' x, (((interaction L ⋆ᵣ₊ ((fun w => (twoPoint L b w).toReal) ⋆ᵣ₊
        fun w => (twoPoint L b w).toReal)) x : ℝ) : ℂ) • mFourier x θ =
      ((chiReal L b : ℂ) * phiHat L b θ) ^ 2 *
        ∑' x, (interaction L x : ℂ) • mFourier x θ := by
    intro θ
    rw [conv_hat hJs hτ2s (Bridge.interaction_neg L), hτhat]
  have hJhat : ∀ θ : UnitAddTorus (Fin 6),
      ‖∑' x, (interaction L x : ℂ) • mFourier x θ‖ₑ ≤ 1 := by
    intro θ
    simp only [smul_eq_mul]
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_one.2 (Auxiliary214.norm_Jhat_le hL θ)
  have hbig : ∑' z, ENNReal.ofReal
      (((interaction L ⋆ᵣ₊ ((fun w => (twoPoint L b w).toReal) ⋆ᵣ₊
        fun w => (twoPoint L b w).toReal)) z) ^ 2) ≤
      ENNReal.ofReal (chiReal L b ^ 4 * Q / corrLength L b ^ 6) := by
    rw [parseval_real hBs]
    refine le_trans (lintegral_mono fun θ => ?_) (lintegral_hat_sq_le L hξ hint hQ)
    rw [hBhat θ, eNorm_mul, mul_pow]
    calc ‖((chiReal L b : ℂ) * phiHat L b θ) ^ 2‖ₑ ^ 2 *
          ‖∑' x, (interaction L x : ℂ) • mFourier x θ‖ₑ ^ 2
        ≤ ‖((chiReal L b : ℂ) * phiHat L b θ) ^ 2‖ₑ ^ 2 * 1 := by
          gcongr
          exact pow_le_one' (hJhat θ) 2
      _ = _ := mul_one _
  have hfin : ENNReal.ofReal (∑ z ∈ s, ((interaction L ⋆ᵣ₊ ((fun w => (twoPoint L b w).toReal) ⋆ᵣ₊
        fun w => (twoPoint L b w).toReal)) z) ^ 2) ≤
      ENNReal.ofReal (chiReal L b ^ 4 * Q / corrLength L b ^ 6) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun z _ => sq_nonneg _]
    exact le_trans (sum_le_tsum s) hbig
  exact (ENNReal.ofReal_le_ofReal_iff hR).1 hfin

end Auxiliary501
end Z6
