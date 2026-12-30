module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec5
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.MixedReturnHighFrequencyNormsSuppliersAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux2
import Z6.Proofs.ClockGeneratorInternalBondBoundAux2
import Z6.Proofs.TwoPointFourierEnergyFeedbackAux
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Foundations.FourierMarkNorm
import Z6.Bridge.Law
import Z6.Bridge.Critical

/-!
# The high-frequency norms of the mixed return at a fixed scale

At one intensity pair, with the scale comparison, the frequency envelope below a cut and the
energy tail above it as hypotheses, the six displayed bounds follow by Parseval and interpolation.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary2479

/-- The six bounds of the high part at one intensity pair. -/
theorem fixed {L : ℕ} (hL : 1 ≤ L) {β bv : ℝ≥0} (hβc : (β : ℝ≥0∞) < criticalIntensity L)
    (hbv : bv ≤ β) {ε e Cₛ A D Ktl C Rc : ℝ}
    (he : 0 < e) (heε : e ≤ ε) (he1 : e ≤ 1 / 100)
    (hd0 : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    (hv : flowLambda L β ^ (8 / 25 : ℝ) ≤ chiReal L bv / chiReal L β)
    (hξ : 0 < corrLength L β)
    (hξr : Real.sqrt (chiReal L bv / chiReal L β) * corrLength L β / 2 ≤ corrLength L bv)
    (hD0 : 0 ≤ D) (hKtl : 0 ≤ Ktl)
    (hD : ∫⁻ θ, ENNReal.ofReal ((1 + torusFreqNorm θ * corrLength L bv) ^ (-6 - 2 * e))
        ∂nuMeasure L bv ≤ ENNReal.ofReal D)
    (henv : ∀ θ, torusFreqNorm θ * corrLength L bv ≤ Rc →
      (markedKernelHat L bv θ).re ≤ A * (1 + torusFreqNorm θ * corrLength L bv) ^ (-4 + e))
    (htail : ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | Rc < torusFreqNorm θ * corrLength L bv},
        ENNReal.ofReal ((markedKernelHat L bv θ).re ^ 2) ∂nuMeasure L bv ≤
          ENNReal.ofReal (Ktl * flowLambda L β ^ (13 / 100 - e)))
    (hCₛ : 0 < Cₛ) (hC3 : 64 * Cₛ ^ 2 ≤ C) (hC4 : 4 * A ^ 2 * D + Ktl ≤ C)
    (hC5 : max 1 (64 * Cₛ ^ 2 * (4 * A ^ 2 * D + Ktl)) ≤ C)
    (S : (Fin 6 → ℤ) → ℝ) (hS0 : ∀ x, 0 ≤ S x) (hSs : Summable S)
    (hSd : ∀ θ, ‖1 - ∑' x, (S x : ℂ) • mFourier x θ‖ ≤
      Cₛ * min 1 ((torusFreqNorm θ * corrLength L β / flowLambda L β ^ (-(9 / 40) : ℝ)) ^ 2)) :
    let d := flowLambda L β
    let ξ := corrLength L β
    let χ := chiReal L β
    let R₂ := d ^ (-(9 / 40) : ℝ)
    let v := chiReal L bv / χ
    let pv (x : Fin 6 → ℤ) := v * ∑' z, interaction L z * markedKernel L bv (x - z)
    let low (x : Fin 6 → ℤ) := ∑' z, S z * pv (x - z)
    let high (x : Fin 6 → ℤ) := max (pv x - low x) 0
    let Tᵥ := R₂ * corrLength L bv / ξ
    let I := ∫⁻ θ : UnitAddTorus (Fin 6),
      ENNReal.ofReal (min 1 ((torusFreqNorm θ * corrLength L bv / Tᵥ) ^ 4) *
        (markedKernelHat L bv θ).re ^ 2) ∂nuMeasure L bv
    1 / 2 * d ^ (-(13 / 200) : ℝ) ≤ Tᵥ ∧
    scaledNorm L β 1 high ≤ ENNReal.ofReal v ∧
    scaledNorm L β 2 high ^ 2 ≤ ENNReal.ofReal (C / v) * I ∧
    I ≤ ENNReal.ofReal (C * d ^ (13 / 100 - ε)) ∧
    scaledNorm L β (3 / 2) high ≤ ENNReal.ofReal (C * d ^ (13 / 300 - ε)) ∧
    ∀ q₀ : ℝ, 3 < q₀ → q₀ ≤ 3 + e →
      scaledNorm L β (ENNReal.ofReal (q₀ / 2)) high ≤ ENNReal.ofReal (C * d ^ (13 / 300 - ε)) := by
  intro d ξ χ R₂ v pv low high Tᵥ I
  have hbc : (bv : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hbv) hβc
  have hv0 : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hd0 _) hv
  have hsq : d ^ (4 / 25 : ℝ) ≤ Real.sqrt v := by
    rw [Real.sqrt_eq_rpow, show (4 / 25 : ℝ) = 8 / 25 * (1 / 2) by norm_num,
      Real.rpow_mul hd0.le]
    exact Real.rpow_le_rpow (by positivity) hv (by norm_num)
  have hξb : 0 < corrLength L bv := lt_of_lt_of_le (by positivity) hξr
  have hR₂ : 0 < R₂ := Real.rpow_pos_of_pos hd0 _
  have hT : 1 / 2 * d ^ (-(13 / 200) : ℝ) ≤ Tᵥ := by
    have h1 : R₂ * Real.sqrt v / 2 ≤ Tᵥ := by
      show R₂ * Real.sqrt v / 2 ≤ R₂ * corrLength L bv / ξ
      rw [le_div_iff₀ hξ]
      have := mul_le_mul_of_nonneg_left hξr hR₂.le
      linarith
    calc 1 / 2 * d ^ (-(13 / 200) : ℝ) = R₂ * d ^ (4 / 25 : ℝ) / 2 := by
          show _ = d ^ (-(9 / 40) : ℝ) * d ^ (4 / 25 : ℝ) / 2
          rw [← Real.rpow_add hd0]
          norm_num
          ring
      _ ≤ R₂ * Real.sqrt v / 2 := by gcongr
      _ ≤ Tᵥ := h1
  have hT0 : 0 < Tᵥ := lt_of_lt_of_le (by positivity) hT
  -- the kernels
  have hJ0 : ∀ x, 0 ≤ interaction L x := Bridge.interaction_nonneg L
  have hJs : Summable (interaction L) := Bridge.summable_interaction L
  have hq0 : ∀ x, 0 ≤ markedKernel L bv x := fun x =>
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  obtain ⟨hqs, hq1⟩ := Auxiliary75.marked_mass hbc
  have hpvP : ∀ x, pv x = v * (interaction L ⋆ᵣ₊ markedKernel L bv) x := fun x => by
    rw [Auxiliary501.conv_eq]
  have hP0 := Auxiliary501.conv_nonneg hJ0 hq0
  have hPs := Auxiliary501.conv_summable hJ0 hq0 hJs hqs
  have hpv0 : ∀ x, 0 ≤ pv x := fun x => by
    rw [hpvP]
    exact mul_nonneg hv0.le (hP0 x)
  have hpvs : Summable pv := (hPs.mul_left v).congr fun x => (hpvP x).symm
  have hlowc : ∀ x, low x = (S ⋆ᵣ₊ pv) x := fun x => (Auxiliary501.conv_eq S pv x).symm
  have hlow0 : ∀ x, 0 ≤ low x := fun x => by
    rw [hlowc]
    exact Auxiliary501.conv_nonneg hS0 hpv0 x
  have hlows : Summable low :=
    (Auxiliary501.conv_summable hS0 hpv0 hSs hpvs).congr fun x => (hlowc x).symm
  have hhigh0 : ∀ x, 0 ≤ high x := fun x => le_max_right _ _
  have hhighpv : ∀ x, high x ≤ pv x := fun x => max_le (by linarith [hlow0 x]) (hpv0 x)
  -- the first norm
  have h2 : scaledNorm L β 1 high ≤ ENNReal.ofReal v := by
    rw [scaledNorm_one_eq]
    calc ∑' x, ‖high x‖ₑ ≤ ∑' x, ENNReal.ofReal (pv x) := tsum_le_tsum fun x => by
          rw [Real.eNorm_eq_ofReal (hhigh0 x)]
          exact ENNReal.ofReal_le_ofReal (hhighpv x)
      _ = ∑' x, ENNReal.ofReal v * ENNReal.ofReal ((interaction L ⋆ᵣ₊ markedKernel L bv) x) :=
          tsum_congr fun x => by rw [hpvP x, ENNReal.ofReal_mul hv0.le]
      _ = ENNReal.ofReal v * ∑' x, ENNReal.ofReal ((interaction L ⋆ᵣ₊ markedKernel L bv) x) :=
          ENNReal.tsum_mul_left
      _ = ENNReal.ofReal v * ((∑' y, ENNReal.ofReal (interaction L y)) *
            ∑' y, ENNReal.ofReal (markedKernel L bv y)) := by
          congr 1
          simp_rw [Auxiliary501.ofReal_conv hJ0 hq0 hJs hqs]
          exact Auxiliary501.tsum_conv_ennreal _ _
      _ ≤ ENNReal.ofReal v * (1 * 1) := by
          gcongr
          · exact Auxiliary631.tsum_ofReal_interaction_le_one L
          · rw [← ENNReal.ofReal_tsum_of_nonneg hq0 hqs, hq1, ENNReal.ofReal_one]
      _ = ENNReal.ofReal v := by simp
  -- the transform of the high part
  have hcabs : Summable fun x => |pv x - low x| :=
    Summable.of_nonneg_of_le (fun _ => abs_nonneg _)
      (fun x => abs_le.2 ⟨by linarith [hpv0 x, hlow0 x], by linarith [hpv0 x, hlow0 x]⟩)
      (hpvs.add hlows)
  have hJhat : ∀ θ, ‖∑' x, (interaction L x : ℂ) • mFourier x θ‖ ≤ 1 := by
    intro θ
    have hn (x : Fin 6 → ℤ) : ‖(interaction L x : ℂ) • mFourier x θ‖ ≤ interaction L x := by
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hJ0 x)]
      exact mul_le_of_le_one_right (hJ0 x) (Auxiliary23.norm_mFourier_apply_le θ x)
    have hsn : Summable fun x => ‖(interaction L x : ℂ) • mFourier x θ‖ :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hn hJs
    calc _ ≤ ∑' x, ‖(interaction L x : ℂ) • mFourier x θ‖ := norm_tsum_le_tsum_norm hsn
      _ ≤ ∑' x, interaction L x := hsn.tsum_le_tsum hn hJs
      _ ≤ 1 := Auxiliary336.tsum_interaction_le_one' L
  have hsm (f : (Fin 6 → ℤ) → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hfs : Summable f)
      (θ : UnitAddTorus (Fin 6)) : Summable fun x => ((f x : ℝ) : ℂ) • mFourier x θ := by
    refine Summable.of_norm_bounded hfs (fun x => ?_)
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hf0 x)]
    exact mul_le_of_le_one_right (hf0 x) (Auxiliary23.norm_mFourier_apply_le θ x)
  have hFθ : ∀ θ, ∑' x, ((pv x - low x : ℝ) : ℂ) • mFourier x θ =
      (v : ℂ) * ((∑' x, (interaction L x : ℂ) • mFourier x θ) * markedKernelHat L bv θ) *
        (1 - ∑' x, (S x : ℂ) • mFourier x θ) := by
    intro θ
    have e1 : ∑' x, ((pv x - low x : ℝ) : ℂ) • mFourier x θ =
        ∑' x, ((pv x : ℝ) : ℂ) • mFourier x θ - ∑' x, ((low x : ℝ) : ℂ) • mFourier x θ := by
      rw [← (hsm pv hpv0 hpvs θ).tsum_sub (hsm low hlow0 hlows θ)]
      refine tsum_congr fun x => ?_
      push_cast
      rw [sub_smul]
    have e2 : ∑' x, ((pv x : ℝ) : ℂ) • mFourier x θ =
        (v : ℂ) * ((∑' x, (interaction L x : ℂ) • mFourier x θ) * markedKernelHat L bv θ) := by
      have := hat_conv (interaction L) (markedKernel L bv) hJs.abs hqs.abs θ
      rw [markedKernelHat, ← this, ← tsum_mul_left]
      refine tsum_congr fun x => ?_
      rw [hpvP x, smul_eq_mul, smul_eq_mul]
      push_cast
      ring
    have e3 : ∑' x, ((low x : ℝ) : ℂ) • mFourier x θ =
        (∑' x, (S x : ℂ) • mFourier x θ) * ∑' x, ((pv x : ℝ) : ℂ) • mFourier x θ := by
      rw [← hat_conv S pv hSs.abs hpvs.abs θ]
      exact tsum_congr fun x => by rw [hlowc x]
    rw [e1, e3, e2]
    ring
  have hFn : ∀ θ, ‖∑' x, ((pv x - low x : ℝ) : ℂ) • mFourier x θ‖ ≤
      v * Cₛ * min 1 ((torusFreqNorm θ * ξ / R₂) ^ 2) * (markedKernelHat L bv θ).re := by
    intro θ
    have hq := q_real hL hbc θ
    have hqn : ‖markedKernelHat L bv θ‖ = (markedKernelHat L bv θ).re := by
      conv_lhs => rw [hq.1]
      rw [Complex.norm_real, Real.norm_of_nonneg hq.2]
    rw [hFθ, norm_mul, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hv0.le, hqn]
    calc v * (‖∑' x, (interaction L x : ℂ) • mFourier x θ‖ * (markedKernelHat L bv θ).re) *
          ‖1 - ∑' x, (S x : ℂ) • mFourier x θ‖
        ≤ v * (1 * (markedKernelHat L bv θ).re) *
            (Cₛ * min 1 ((torusFreqNorm θ * ξ / R₂) ^ 2)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hJhat θ) hq.2)
            hv0.le) (hSd θ) (norm_nonneg _) (mul_nonneg hv0.le (mul_nonneg zero_le_one hq.2))
      _ = _ := by ring
  -- Parseval
  have hcn : Summable fun x => ‖((pv x - low x : ℝ) : ℂ)‖ := by
    simpa only [Complex.norm_real, Real.norm_eq_abs] using hcabs
  have hFm : AEStronglyMeasurable (fun θ => ∑' x, ((pv x - low x : ℝ) : ℂ) • mFourier x θ)
      (nuMeasure L β) :=
    (Auxiliary214.continuous_hat (fun x => ((pv x - low x : ℝ) : ℂ)) hcn).aestronglyMeasurable
  set W : UnitAddTorus (Fin 6) → ℝ := fun θ =>
    min 1 ((torusFreqNorm θ * corrLength L bv / Tᵥ) ^ 4) * (markedKernelHat L bv θ).re ^ 2
    with hW
  have hW0 : ∀ θ, 0 ≤ W θ := fun θ =>
    mul_nonneg (le_min zero_le_one (by positivity)) (sq_nonneg _)
  have hpt : ∀ θ, ‖∑' x, ((pv x - low x : ℝ) : ℂ) • mFourier x θ‖ₑ ^ (2 : ℝ) ≤
      ENNReal.ofReal (v ^ 2 * Cₛ ^ 2) * ENNReal.ofReal (W θ) := by
    intro θ
    rw [← ENNReal.ofReal_mul (by positivity), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    have hy0 : 0 ≤ torusFreqNorm θ * ξ / R₂ := by
      have : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
      positivity
    have hy : torusFreqNorm θ * corrLength L bv / Tᵥ = torusFreqNorm θ * ξ / R₂ := by
      show torusFreqNorm θ * corrLength L bv / (R₂ * corrLength L bv / ξ) = _
      field_simp
    have hmin : min 1 ((torusFreqNorm θ * ξ / R₂) ^ 2) ^ 2 =
        min 1 ((torusFreqNorm θ * ξ / R₂) ^ 4) := by
      rcases le_total 1 ((torusFreqNorm θ * ξ / R₂) ^ 2) with h | h
      · rw [min_eq_left h, min_eq_left (by nlinarith)]
        norm_num
      · rw [min_eq_right h, min_eq_right (by nlinarith)]
        ring
    rw [Real.rpow_two]
    calc ‖∑' x, ((pv x - low x : ℝ) : ℂ) • mFourier x θ‖ ^ 2
        ≤ (v * Cₛ * min 1 ((torusFreqNorm θ * ξ / R₂) ^ 2) * (markedKernelHat L bv θ).re) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hFn θ) 2
      _ = v ^ 2 * Cₛ ^ 2 * W θ := by
          rw [hW]
          simp only
          rw [hy, ← hmin]
          ring
  have hreal : corrLength L β ^ 6 * (v ^ 2 * Cₛ ^ 2) ≤ 64 * Cₛ ^ 2 / v * corrLength L bv ^ 6 := by
    have h6 : (Real.sqrt v * ξ / 2) ^ 6 ≤ corrLength L bv ^ 6 :=
      pow_le_pow_left₀ (by positivity) hξr 6
    have hs2 : Real.sqrt v ^ 2 = v := Real.sq_sqrt hv0.le
    have he6 : (Real.sqrt v * ξ / 2) ^ 6 = v ^ 3 * ξ ^ 6 / 64 := by
      rw [div_pow, mul_pow, show Real.sqrt v ^ 6 = (Real.sqrt v ^ 2) ^ 3 by ring, hs2]
      norm_num
    rw [he6] at h6
    rw [div_mul_eq_mul_div, le_div_iff₀ hv0]
    have := mul_le_mul_of_nonneg_left h6 (by positivity : (0 : ℝ) ≤ 64 * Cₛ ^ 2)
    have hξe : corrLength L β = ξ := rfl
    rw [hξe]
    nlinarith
  have h3 : scaledNorm L β 2 high ^ 2 ≤ ENNReal.ofReal (64 * Cₛ ^ 2 / v) * I := by
    have hle1 : scaledNorm L β 2 high ≤ scaledNorm L β 2 (fun x => pv x - low x) := by
      unfold scaledNorm
      refine mul_le_mul_of_nonneg_left (eLpNorm_mono
        Measurable.of_discrete.aestronglyMeasurable (fun x => ?_)) zero_le
      show ‖high x‖ ≤ ‖pv x - low x‖
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hhigh0 x)]
      exact max_le (le_abs_self _) (abs_nonneg _)
    have hle2 := scaledNorm_two_le_hat L β (fun x => pv x - low x) hcabs
    calc scaledNorm L β 2 high ^ 2
        ≤ eLpNorm (fun θ => ∑' x, ((pv x - low x : ℝ) : ℂ) • mFourier x θ) 2
            (nuMeasure L β) ^ 2 := by
          gcongr
          exact hle1.trans hle2
      _ = ∫⁻ θ, ‖∑' x, ((pv x - low x : ℝ) : ℂ) • mFourier x θ‖ₑ ^ (2 : ℝ)
            ∂nuMeasure L β := sq_eLpNorm_two hFm
      _ ≤ ∫⁻ θ, ENNReal.ofReal (v ^ 2 * Cₛ ^ 2) * ENNReal.ofReal (W θ) ∂nuMeasure L β :=
          lintegral_mono hpt
      _ = ENNReal.ofReal (corrLength L β ^ 6) *
            (ENNReal.ofReal (v ^ 2 * Cₛ ^ 2) * ∫⁻ θ, ENNReal.ofReal (W θ)) := by
          rw [nuMeasure, lintegral_smul_measure, smul_eq_mul,
            lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
      _ ≤ ENNReal.ofReal (64 * Cₛ ^ 2 / v) *
            (ENNReal.ofReal (corrLength L bv ^ 6) * ∫⁻ θ, ENNReal.ofReal (W θ)) := by
          rw [← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
            ← ENNReal.ofReal_mul (by positivity)]
          gcongr
      _ = ENNReal.ofReal (64 * Cₛ ^ 2 / v) * I := by
          congr 1
          show _ = ∫⁻ θ, ENNReal.ofReal (W θ) ∂nuMeasure L bv
          rw [nuMeasure, lintegral_smul_measure, smul_eq_mul]
  -- the weighted energy
  have hcore := core (b := bv) hT0 he.le (by linarith) hD (fun θ => (q_real hL hbc θ).2)
    henv htail
  have hTp := T_pow hd0 hd1 he.le (by linarith) hT
  have h4' : I ≤ ENNReal.ofReal ((4 * A ^ 2 * D + Ktl) * d ^ (13 / 100 - e)) := by
    refine hcore.trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have : A ^ 2 * Tᵥ ^ (-(2 - 4 * e)) * D ≤ A ^ 2 * (4 * d ^ (13 / 100 - e)) * D := by gcongr
    calc A ^ 2 * Tᵥ ^ (-(2 - 4 * e)) * D + Ktl * flowLambda L β ^ (13 / 100 - e)
        ≤ A ^ 2 * (4 * d ^ (13 / 100 - e)) * D + Ktl * d ^ (13 / 100 - e) := by linarith
      _ = _ := by ring
  have hC0 : 0 ≤ C := le_trans (by positivity) hC3
  have hdα : d ^ (13 / 100 - e) ≤ d ^ (13 / 100 - ε) :=
    Real.rpow_le_rpow_of_exponent_ge hd0 hd1 (by linarith)
  have h4 : I ≤ ENNReal.ofReal (C * d ^ (13 / 100 - ε)) :=
    h4'.trans (ENNReal.ofReal_le_ofReal (mul_le_mul hC4 hdα (by positivity) hC0))
  -- interpolation
  have h2' : scaledNorm L β 2 high ^ 2 ≤
      ENNReal.ofReal (64 * Cₛ ^ 2 * (4 * A ^ 2 * D + Ktl) * d ^ (13 / 100 - e) / v) := by
    refine h3.trans ?_
    calc ENNReal.ofReal (64 * Cₛ ^ 2 / v) * I
        ≤ ENNReal.ofReal (64 * Cₛ ^ 2 / v) *
            ENNReal.ofReal ((4 * A ^ 2 * D + Ktl) * d ^ (13 / 100 - e)) := by gcongr
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  have hint : ∀ p : ℝ, 3 / 2 ≤ p → p ≤ 3 / 2 + e / 2 →
      scaledNorm L β (ENNReal.ofReal p) high ≤ ENNReal.ofReal (C * d ^ (13 / 300 - ε)) := by
    intro p hp hp'
    refine (scaledNorm_interp L β high hv0.le (by positivity) (by linarith) (by linarith)
      h2 h2').trans ?_
    apply ENNReal.ofReal_le_ofReal
    refine (interp_real hd0 hd1 hv (B := 64 * Cₛ ^ 2 * (4 * A ^ 2 * D + Ktl)) (by positivity)
      he heε he1 hp hp').trans ?_
    exact mul_le_mul_of_nonneg_right hC5 (by positivity)
  refine ⟨hT, h2, ?_, h4, ?_, ?_⟩
  · refine h3.trans ?_
    gcongr
  · have h32 : (3 / 2 : ℝ≥0∞) = ENNReal.ofReal (3 / 2) := by
      rw [ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    rw [h32]
    exact hint (3 / 2) le_rfl (by linarith)
  · intro q₀ hq₀ hq₀'
    exact hint (q₀ / 2) (by linarith) (by linarith)

end Auxiliary2479
end Z6
