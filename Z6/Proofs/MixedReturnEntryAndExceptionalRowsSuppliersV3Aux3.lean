module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
import Z6.Proofs.EvenKernelFourVertexTest
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux

/-!
# Norm conversions for the entry and exceptional rows

The scaled norms of the inputs written as series, the normalized two-point kernel and its norms,
the tree-norm bound for a test as a bound by its square norm, and the arm bounds.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2525

theorem susc_eq_ofReal {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    susceptibility L β = ENNReal.ofReal (chiReal L β) := by
  rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]

theorem chiReal_pos' {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < chiReal L β :=
  chiReal_pos (by simpa using hβ)

/-- The root of an `L^p` integral is at most the `L^p` seminorm (the seminorm is `∞` off the
measurable functions). -/
theorem lintegral_root_le_eLpNorm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (f : α → ℝ≥0∞) {p : ℝ≥0∞} (hp0 : p ≠ 0) (hpt : p ≠ ⊤) :
    (∫⁻ x, f x ^ p.toReal ∂μ) ^ (1 / p.toReal) ≤ eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf]
    simp
  · simp [eLpNorm, hf]

/-- The scaled `ℓ²` norm of a nonnegative function as a series. -/
theorem scaledNorm_two_eq {L : ℕ} {b : ℝ≥0} (f : (Fin 6 → ℤ) → ℝ) (hf : ∀ y, 0 ≤ f y) :
    scaledNorm L b 2 f = ENNReal.ofReal (corrLength L b ^ (3 : ℝ)) *
      (∑' y, ENNReal.ofReal (f y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  rw [scaledNorm, eLpNorm_count_eq_tsum (by norm_num) (by norm_num)]
  norm_num
  congr 2
  exact tsum_congr fun y => by rw [Real.eNorm_eq_ofReal (hf y)]

/-- The scaled `ℓ^(3/2)` norm of a nonnegative function as a series. -/
theorem scaledNorm_threeHalves_eq {L : ℕ} {b : ℝ≥0} (f : (Fin 6 → ℤ) → ℝ)
    (hf : ∀ y, 0 ≤ f y) :
    scaledNorm L b (ENNReal.ofReal (3 / 2)) f = ENNReal.ofReal (corrLength L b ^ (2 : ℝ)) *
      (∑' y, ENNReal.ofReal (f y) ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) := by
  rw [scaledNorm, eLpNorm_count_eq_tsum (by norm_num) (by simp)]
  rw [ENNReal.toReal_ofReal (by norm_num)]
  norm_num
  congr 2
  exact tsum_congr fun y => by rw [Real.eNorm_eq_ofReal (hf y)]

/-- The normalized two-point kernel in `ℝ≥0∞`. -/
theorem ofReal_normalizedTwoPoint {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (y : Fin 6 → ℤ) :
    ENNReal.ofReal (normalizedTwoPoint L β y) =
      twoPoint L β y / ENNReal.ofReal (chiReal L β) := by
  rw [normalizedTwoPoint, ENNReal.ofReal_div_of_pos (chiReal_pos' hβ),
    ENNReal.ofReal_toReal (twoPoint_ne_top L β y)]

/-- The mass of a two-point kernel divided by a susceptibility. -/
theorem tsum_twoPoint_div {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {χ : ℝ} (hχ : 0 < χ) :
    ∑' y, twoPoint L b y / ENNReal.ofReal χ = ENNReal.ofReal (chiReal L b / χ) := by
  simp_rw [div_eq_mul_inv]
  rw [ENNReal.tsum_mul_right, tsum_twoPoint, susc_eq_ofReal hb, ENNReal.ofReal_mul
    (chiReal_pos' hb).le, ENNReal.ofReal_inv_of_pos hχ]

/-- From a bound on a cube to a bound on the root. -/
theorem le_of_pow_three_le {x : ℝ≥0∞} {y : ℝ} (hy : 0 ≤ y) (h : x ^ 3 ≤ ENNReal.ofReal y) :
    x ≤ ENNReal.ofReal (y ^ (1 / 3 : ℝ)) := by
  have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 3)
  rwa [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, show ((3 : ℕ) : ℝ) * (1 / 3) = 1 by norm_num,
    ENNReal.rpow_one, ENNReal.ofReal_rpow_of_nonneg hy (by norm_num)] at h2

/-- Dividing a bound by a positive factor. -/
theorem le_ofReal_div_of_mul_le {x : ℝ≥0∞} {a c : ℝ} (ha : 0 < a)
    (h : ENNReal.ofReal a * x ≤ ENNReal.ofReal c) : x ≤ ENNReal.ofReal (c / a) := by
  rw [ENNReal.ofReal_div_of_pos ha, ENNReal.le_div_iff_mul_le (Or.inl (by simpa using ha))
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact h

/-- The `L⁴` norm of the transform from its fourth moment. -/
theorem eLpNorm_phi_four_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {X : ℝ} (hi : Integrable (fun θ => phi L β θ ^ (4 : ℝ)) (nuMeasure L β))
    (hle : ∫ θ, phi L β θ ^ (4 : ℝ) ∂nuMeasure L β ≤ X) :
    eLpNorm (phi L β) (ENNReal.ofReal 4) (nuMeasure L β) ≤ ENNReal.ofReal (X ^ (1 / 4 : ℝ)) := by
  have hm := (Auxiliary215.continuous_phi hβ).aestronglyMeasurable (μ := nuMeasure L β)
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) (by simp) hm,
    ENNReal.toReal_ofReal (by norm_num)]
  have hpow : ∀ θ, phi L β θ ^ (4 : ℝ) = |phi L β θ| ^ (4 : ℝ) := by
    intro θ
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
    exact (Even.pow_abs ⟨2, rfl⟩ _).symm
  have heq : ∫⁻ θ, ‖phi L β θ‖ₑ ^ (4 : ℝ) ∂nuMeasure L β =
      ENNReal.ofReal (∫ θ, phi L β θ ^ (4 : ℝ) ∂nuMeasure L β) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi (Filter.Eventually.of_forall fun θ => by
      show (0 : ℝ) ≤ phi L β θ ^ (4 : ℝ)
      rw [hpow]; positivity)]
    refine lintegral_congr fun θ => ?_
    rw [Real.eNorm_eq_ofReal_abs, hpow, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _)
      (by norm_num)]
  rw [heq, ENNReal.ofReal_rpow_of_nonneg (integral_nonneg fun θ => by rw [hpow]; positivity)
    (by norm_num)]
  exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow (integral_nonneg fun θ => by
    rw [hpow]; positivity) hle (by norm_num))

/-- The tree-norm bound of a finite test as a bound by its square norm, after the row
normalization `ξ⁶/χ²`. -/
theorem tree_to_square {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) {m : ℕ} (hm : 1 ≤ m) {C Φ : ℝ} (hC : 0 ≤ C) (hΦ : 0 ≤ Φ)
    (hphi : eLpNorm (phi L β) (ENNReal.ofReal 4) (nuMeasure L β) ≤ ENNReal.ofReal Φ)
    (G : (Fin 6 → ℤ) → ℝ≥0∞)
    (hT : eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum G p.1 p.2)
        (ENNReal.ofReal (m : ℝ)) (rootedLaw L β) ≤
      ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6) *
        (eLpNorm (phi L β) (ENNReal.ofReal 4) (nuMeasure L β)) ^ 2 *
          scaledNorm L β (ENNReal.ofReal (4 / 2)) (fun x => (G x).toReal)) :
    ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 *
        (∫⁻ p, testedSum G p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
      ENNReal.ofReal (C * Φ ^ 2 * corrLength L β ^ (3 : ℝ)) *
        (∑' z, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
  have hχ := chiReal_pos' hβ
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  have hroot := lintegral_root_le_eLpNorm (μ := rootedLaw L β)
    (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum G p.1 p.2)
    (p := ENNReal.ofReal (m : ℝ)) (by simp; omega) ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hm0.le] at hroot
  have hnat : ∀ x : ℝ≥0∞, x ^ m = x ^ (m : ℝ) := fun x => (ENNReal.rpow_natCast x m).symm
  simp_rw [hnat]
  have hsc : scaledNorm L β (ENNReal.ofReal (4 / 2)) (fun x => (G x).toReal) ≤
      ENNReal.ofReal (corrLength L β ^ (3 : ℝ)) * (∑' z, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    rw [show ENNReal.ofReal (4 / 2) = 2 by norm_num,
      scaledNorm_two_eq _ fun x => ENNReal.toReal_nonneg]
    refine mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (tsum_le_tsum fun z =>
      ENNReal.rpow_le_rpow ENNReal.ofReal_toReal_le (by norm_num)) (by norm_num))
  have hsq : (eLpNorm (phi L β) (ENNReal.ofReal 4) (nuMeasure L β)) ^ 2 ≤
      ENNReal.ofReal (Φ ^ 2) := by
    rw [ENNReal.ofReal_pow hΦ]
    exact pow_le_pow_left' hphi 2
  have hκ : ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 *
      ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6) = ENNReal.ofReal C := by
    rw [susc_eq_ofReal hβ, ← ENNReal.ofReal_pow hχ.le, ← ENNReal.ofReal_div_of_pos
      (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  calc ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 *
        (∫⁻ p, testedSum G p.1 p.2 ^ (m : ℝ) ∂rootedLaw L β) ^ (1 / (m : ℝ))
      ≤ ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 *
        (ENNReal.ofReal (C * chiReal L β ^ 2 / corrLength L β ^ 6) * ENNReal.ofReal (Φ ^ 2) *
          (ENNReal.ofReal (corrLength L β ^ (3 : ℝ)) * (∑' z, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ))) := by
        refine mul_le_mul' le_rfl (hroot.trans (hT.trans ?_))
        gcongr
    _ = ENNReal.ofReal (C * Φ ^ 2 * corrLength L β ^ (3 : ℝ)) *
        (∑' z, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, hκ, ENNReal.ofReal_mul (by positivity),
          ENNReal.ofReal_mul (by positivity)]

/-- The deleted two-point function divided by `χ` is at most the normalized kernel. -/
theorem twoPointOff_div_le {L : ℕ} (b : ℝ≥0) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ)
    {χ : ℝ} (hχ : 0 < χ) :
    ENNReal.ofReal ((twoPointOff L b A x y).toReal / χ) ≤
      twoPoint L b (y - x) / ENNReal.ofReal χ := by
  rw [ENNReal.ofReal_div_of_pos hχ]
  refine ENNReal.div_le_div_right ?_ _
  exact ENNReal.ofReal_toReal_le.trans (Auxiliary227.twoPointOff_le_twoPoint L b A x y)

/-- The arm integrands: proportional splitting of a nonnegative source below its majorant. -/
theorem arm_integrand_le {f src g e χ : ℝ} (hf0 : 0 ≤ f) (hf2 : f ≤ 2) (hs0 : 0 ≤ src)
    (hse : src ≤ g + e) (hg : 0 ≤ g) (he : 0 ≤ e) (hχ : 0 < χ) :
    f * src * g / ((g + e) * χ) ≤ f * src / χ ∧ f * src * e / ((g + e) * χ) ≤ f * src / χ ∧
      f * src * e / ((g + e) * χ) ≤ 2 * e / χ := by
  rcases (add_nonneg hg he).eq_or_lt with h0 | hpos
  · rw [← h0, zero_mul, div_zero, div_zero]
    exact ⟨by positivity, by positivity, by positivity⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [div_le_div_iff₀ (by positivity) hχ]
    have : f * src * g ≤ f * src * (g + e) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) hχ]
    have : f * src * e ≤ f * src * (g + e) := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    nlinarith
  · rw [div_le_div_iff₀ (by positivity) hχ]
    have h1 : f * src ≤ 2 * (g + e) := by nlinarith
    have : f * src * e ≤ 2 * (g + e) * e := mul_le_mul_of_nonneg_right h1 he
    nlinarith

/-- An integrated arm with integrand below `h/χ` is at most `T/χ` when `∫ h ≤ T`. -/
theorem arm_lintegral_le {x₀ χ T : ℝ} (hχ : 0 < χ) (hx : x₀ ≤ χ) (h F : ℝ → ℝ)
    (hint : IntervalIntegrable h MeasureTheory.volume x₀ χ)
    (hh : ∀ s ∈ Set.Icc x₀ χ, 0 ≤ h s) (hF : ∀ s ∈ Set.Icc x₀ χ, F s ≤ h s / χ)
    (hT : ∫ s in x₀..χ, h s ≤ T) :
    ∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (F s) ≤ ENNReal.ofReal (T / χ) := by
  have hi : IntegrableOn (fun s => h s / χ) (Set.Icc x₀ χ) := by
    rw [integrableOn_Icc_iff_integrableOn_Ioc]
    exact ((intervalIntegrable_iff_integrableOn_Ioc_of_le hx).mp hint).div_const χ
  calc ∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (F s)
      ≤ ∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (h s / χ) :=
        setLIntegral_mono' measurableSet_Icc fun s hs => ENNReal.ofReal_le_ofReal (hF s hs)
    _ = ENNReal.ofReal (∫ s in Set.Icc x₀ χ, h s / χ) := by
        rw [ofReal_integral_eq_lintegral_ofReal hi
          (ae_restrict_of_forall_mem measurableSet_Icc fun s hs => div_nonneg (hh s hs) hχ.le)]
    _ ≤ ENNReal.ofReal (T / χ) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx,
          intervalIntegral.integral_div]
        exact div_le_div_of_nonneg_right hT hχ.le

/-- The `ℓ²` bound of a family of integrated errors (Cauchy-Schwarz in the time variable). -/
theorem errE_bound {x₀ χ Bs : ℝ} (hχ : 0 < χ) (hx₀ : 0 ≤ x₀) (hx : x₀ ≤ χ) (hBs : 0 ≤ Bs)
    (err : ℝ → (Fin 6 → ℤ) → ℝ)
    (hmeas : ∀ y, AEMeasurable (fun s => err s y) (volume.restrict (Set.Icc x₀ χ)))
    (hL2 : ∀ s ∈ Set.Icc x₀ χ,
      (∑' y, ENNReal.ofReal (err s y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal Bs) :
    (∑' y, (∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (2 * err s y / χ)) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (2 * Bs) := by
  have hc : ∀ s y, ENNReal.ofReal (2 * err s y / χ) =
      ENNReal.ofReal (2 / χ) * ENNReal.ofReal (err s y) := by
    intro s y
    rw [← ENNReal.ofReal_mul (by positivity)]
    ring_nf
  have hM : ∀ᵐ s ∂(volume.restrict (Set.Icc x₀ χ)),
      ∑' y, ENNReal.ofReal (2 * err s y / χ) ^ (2 : ℝ) ≤
        (ENNReal.ofReal (2 / χ) * ENNReal.ofReal Bs) ^ (2 : ℝ) := by
    refine ae_restrict_of_forall_mem measurableSet_Icc fun s hs => ?_
    simp_rw [hc, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
    rw [ENNReal.tsum_mul_left]
    refine mul_le_mul' le_rfl ?_
    have := ENNReal.rpow_le_rpow (hL2 s hs) (by norm_num : (0 : ℝ) ≤ 2)
    rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one] at this
  have h := tsum_lintegral_sq_le (fun y s => ENNReal.ofReal (2 * err s y / χ))
    (fun y => ((hmeas y).const_mul 2).div_const χ |>.ennreal_ofReal) _ hM
  rw [Measure.restrict_apply_univ, Real.volume_Icc] at h
  have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine h2.trans (le_of_eq_of_le ?_ (ENNReal.ofReal_le_ofReal (show (χ - x₀) * (2 / χ * Bs) ≤
    2 * Bs from ?_)))
  · rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one,
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by linarith)]
  · have : (χ - x₀) * (2 / χ * Bs) = (χ - x₀) / χ * (2 * Bs) := by ring
    rw [this]
    exact mul_le_of_le_one_left (by positivity) ((div_le_one hχ).mpr (by linarith))

/-- The unscaled `ℓ²` norm from a scaled bound. -/
theorem l2_of_scaled {L : ℕ} {b : ℝ≥0} (hξ : 0 < corrLength L b) (f : (Fin 6 → ℤ) → ℝ)
    (hf : ∀ y, 0 ≤ f y) {X : ℝ} (h : scaledNorm L b 2 f ≤ ENNReal.ofReal X) :
    (∑' y, ENNReal.ofReal (f y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal (X / corrLength L b ^ (3 : ℝ)) := by
  rw [scaledNorm_two_eq f hf] at h
  exact le_ofReal_div_of_mul_le (by positivity) h

/-- The cross-scale comparison of the error bound. -/
theorem cross_scale_real {ls d xs xb w Cerr P : ℝ} (hls : 0 < ls) (hl : ls ≤ 2 * d)
    (hxs : 0 < xs) (hxb : 0 < xb) (hw : 0 < w) (hd : 0 < d) (hC : 0 ≤ Cerr) (hP : 0 ≤ P)
    (hx : xb ^ 2 * w / 2 ≤ xs ^ 2) :
    Cerr * ls ^ P / xs ^ (3 : ℝ) ≤ Cerr * (2 * d) ^ P / (xb ^ 2 * w / 2) ^ (3 / 2 : ℝ) := by
  have h1 : ls ^ P ≤ (2 * d) ^ P := Real.rpow_le_rpow hls.le hl hP
  have h2 : (xb ^ 2 * w / 2) ^ (3 / 2 : ℝ) ≤ xs ^ (3 : ℝ) := by
    have : xs ^ (3 : ℝ) = (xs ^ 2) ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hxs.le]
      norm_num
    rw [this]
    exact Real.rpow_le_rpow (by positivity) hx (by norm_num)
  have h3 : 0 < (xb ^ 2 * w / 2) ^ (3 / 2 : ℝ) := by positivity
  calc Cerr * ls ^ P / xs ^ (3 : ℝ) ≤ Cerr * (2 * d) ^ P / xs ^ (3 : ℝ) := by
        gcongr
    _ ≤ _ := by gcongr

end Auxiliary2525
end Z6
