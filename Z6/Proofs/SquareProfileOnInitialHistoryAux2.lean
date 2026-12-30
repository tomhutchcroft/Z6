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
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Proofs.StoppedFourierSusceptibilityDifference
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux2
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux3

/-! # Pivotal difference of Fourier connection functions on a window -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2980

open Auxiliary501

theorem sum_sq_le_window {L : ℕ} (hL : 1 ≤ L) (Q A Gm : ℝ) (hGm : 0 < Gm) (hA0 : 0 ≤ A)
    {β βy : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hyβ : βy ≤ β)
    (hy0 : 0 < (βy : ℝ))
    (hGmin : ∀ b ∈ Icc (βy : ℝ) β, Gm ≤ flowG L b)
    (hamax : ∀ b ∈ Icc (βy : ℝ) β, chiReal L b ^ 3 / xiSqReal L b ^ 3 ≤
      A * (chiReal L β ^ 3 / xiSqReal L β ^ 3))
    (hin : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → 0 < flowG L b ∧
      DifferentiableWithinAt ℝ (chiReal L) (Ici 0) b ∧
      ∀ z, DifferentiableWithinAt ℝ (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b ∧
        derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b ≤
          (interaction L ⋆ᵣ₊ ((fun w => (twoPoint L (b : ℝ).toNNReal w).toReal) ⋆ᵣ₊
            fun w => (twoPoint L (b : ℝ).toNNReal w).toReal)) z)
    (hQ : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → βy ≤ b → b ≤ β →
      Integrable (fun k => phi L b k ^ 4) (nuMeasure L b) ∧
        ∫ k, phi L b k ^ 4 ∂nuMeasure L b ≤ Q)
    (s : Finset (Fin 6 → ℤ)) :
    ∑ z ∈ s, ((twoPoint L β z).toReal - (twoPoint L βy z).toReal) ^ 2 ≤
      (2 * Real.sqrt Q * Real.sqrt (A * (chiReal L β ^ 3 / xiSqReal L β ^ 3)) /
        (Gm * Real.sqrt (chiReal L βy))) ^ 2 := by
  classical
  have hx1c : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hbc : ∀ b ∈ Icc (βy : ℝ) β, ENNReal.ofReal b < criticalIntensity L :=
    fun b hb => (ENNReal.ofReal_le_ofReal hb.2).trans_lt hx1c
  have hb0 : ∀ b ∈ Icc (βy : ℝ) β, 0 < b := fun b hb => hy0.trans_le hb.1
  have nn : ∀ b ∈ Icc (βy : ℝ) β, ∃ B : ℝ≥0, (B : ℝ) = b ∧ βy ≤ B ∧ B ≤ β := by
    intro b hb
    refine ⟨b.toNNReal, Real.coe_toNNReal _ (hb0 b hb).le, ?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hb0 b hb).le]; exact hb.1
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal _ (hb0 b hb).le]; exact hb.2
  have hGpos : ∀ b ∈ Icc (βy : ℝ) β, 0 < flowG L b := fun b hb => hGm.trans_le (hGmin b hb)
  have hxβ : (βy : ℝ) ≤ β := NNReal.coe_le_coe.2 hyβ
  have hβmem : (β : ℝ) ∈ Icc (βy : ℝ) β := ⟨hxβ, le_rfl⟩
  have hymem : (βy : ℝ) ∈ Icc (βy : ℝ) β := ⟨le_rfl, hxβ⟩
  -- the coefficient `a = χ³/ξ⁶ = S⁻³`
  have ha_eq : ∀ b ∈ Icc (βy : ℝ) β, chiReal L b ^ 3 / xiSqReal L b ^ 3 = (flowS L b)⁻¹ ^ 3 := by
    intro b hb
    rw [flowS, inv_div, div_pow]
  have ha1nn' : 0 ≤ chiReal L β ^ 3 / xiSqReal L β ^ 3 := by
    rw [ha_eq _ hβmem]
    exact pow_nonneg (inv_nonneg.2 (flowS_pos hL (hb0 _ hβmem) (hbc _ hβmem)).le) 3
  have ha1nn : 0 ≤ A * (chiReal L β ^ 3 / xiSqReal L β ^ 3) := mul_nonneg hA0 ha1nn'
  have hQ0 : 0 ≤ Q := by
    obtain ⟨-, h2⟩ := hQ β hβ hyβ le_rfl
    exact le_trans (integral_nonneg fun k => by positivity) h2
  have hg0 : ∀ z, 0 ≤ (twoPoint L β z).toReal - (twoPoint L βy z).toReal := fun z =>
    sub_nonneg.2 (ENNReal.toReal_mono (twoPoint_ne_top L β z)
      (Auxiliary519.twoPoint_mono_intensity L hyβ z))
  set g : (Fin 6 → ℤ) → ℝ := fun z => (twoPoint L β z).toReal - (twoPoint L βy z).toReal
    with hg_def
  have hN2nn : 0 ≤ ∑ z ∈ s, g z ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  set N := Real.sqrt (∑ z ∈ s, g z ^ 2) with hN
  have hN0 : 0 ≤ N := Real.sqrt_nonneg _
  have hNsq : N ^ 2 = ∑ z ∈ s, g z ^ 2 := Real.sq_sqrt hN2nn
  set a1 := A * (chiReal L β ^ 3 / xiSqReal L β ^ 3) with ha1
  set Kc := N * Real.sqrt Q * Real.sqrt a1 / Gm with hKc
  have hKc0 : 0 ≤ Kc := by positivity
  let Φ : ℝ → ℝ := fun c => ∑ z ∈ s, g z * (twoPoint L c.toNNReal z).toReal
  let Θ : ℝ → ℝ := fun c => -2 * Kc * (Real.sqrt (chiReal L c))⁻¹
  have key : ∀ b ∈ Icc (βy : ℝ) β, DifferentiableAt ℝ Φ b ∧ DifferentiableAt ℝ Θ b ∧
      deriv Φ b ≤ deriv Θ b := by
    intro b hb
    have hbb := hb
    obtain ⟨B, rfl, hB1, hB2⟩ := nn b hb
    have hbc' := hbc _ hb
    have hBc : (B : ℝ≥0∞) < criticalIntensity L := by
      rwa [ENNReal.ofReal_coe_nnreal] at hbc'
    obtain ⟨hG, hχd, hz⟩ := hin B hBc
    have hb0' : 0 < (B : ℝ) := hb0 _ hb
    have hnhds : Ici (0 : ℝ) ∈ 𝓝 (B : ℝ) := Ici_mem_nhds hb0'
    have hτ : ∀ z, HasDerivAt (fun c : ℝ => (twoPoint L c.toNNReal z).toReal)
        (derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) (B : ℝ)) B := by
      intro z
      have := ((hz z).1.differentiableAt hnhds).hasDerivAt
      rwa [← derivWithin_of_mem_nhds hnhds] at this
    have hΦd : HasDerivAt Φ (∑ z ∈ s, g z * derivWithin
        (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) (B : ℝ)) B :=
      HasDerivAt.fun_sum fun z _ => (hτ z).const_mul (g z)
    have hΘd : HasDerivAt Θ (-2 * Kc * (-(flowG L B * Real.sqrt (chiReal L B)) / 2)) B :=
      (hasDerivAt_inv_sqrt_chi hb0' hbc' hχd).const_mul (-2 * Kc)
    refine ⟨hΦd.differentiableAt, hΘd.differentiableAt, ?_⟩
    rw [hΦd.deriv, hΘd.deriv]
    have hint := hQ B hBc hB1 hB2
    have hχ := chiReal_pos hbc'
    have hSB := flowS_pos hL hb0' hbc'
    have hxi : 0 < xiSqReal L B := by
      have := mul_pos hSB hχ
      rwa [flowS, div_mul_cancel₀ _ hχ.ne'] at this
    have hξ : 0 < corrLength L B := Real.sqrt_pos.2 hxi
    have hξ6 : corrLength L B ^ 6 = xiSqReal L B ^ 3 := by
      rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, corrLength_sq]
    have hz' := fun z => (hz z).2
    simp only [Real.toNNReal_coe] at hz'
    have step1 : ∑ z ∈ s, g z * derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal)
        (Ici 0) (B : ℝ) ≤ ∑ z ∈ s, g z * ((interaction L ⋆ᵣ₊ ((fun w => (twoPoint L B w).toReal) ⋆ᵣ₊
          fun w => (twoPoint L B w).toReal)) z) :=
      Finset.sum_le_sum fun z _ => mul_le_mul_of_nonneg_left (hz' z) (hg0 z)
    have step2 := Real.sum_mul_le_sqrt_mul_sqrt s g
      (fun z => (interaction L ⋆ᵣ₊ ((fun w => (twoPoint L B w).toReal) ⋆ᵣ₊
          fun w => (twoPoint L B w).toReal)) z)
    have step3 := B_sum_sq_le L hL hBc hξ hint.1 hint.2 s
    have haB : chiReal L B ^ 4 * Q / corrLength L B ^ 6 ≤
        Q * a1 * chiReal L B := by
      have h1 := hamax _ hbb
      rw [hξ6]
      calc chiReal L B ^ 4 * Q / xiSqReal L B ^ 3
          = Q * (chiReal L B ^ 3 / xiSqReal L B ^ 3) * chiReal L B := by ring
        _ ≤ Q * a1 * chiReal L B := by gcongr
    have step4 : Real.sqrt (∑ z ∈ s, ((interaction L ⋆ᵣ₊ ((fun w => (twoPoint L B w).toReal) ⋆ᵣ₊
          fun w => (twoPoint L B w).toReal)) z) ^ 2) ≤
        Real.sqrt Q * Real.sqrt a1 * Real.sqrt (chiReal L B) := by
      rw [← Real.sqrt_mul hQ0, ← Real.sqrt_mul (mul_nonneg hQ0 ha1nn)]
      exact Real.sqrt_le_sqrt (step3.trans haB)
    have hGB : Gm ≤ flowG L B := hGmin _ hbb
    have hsq := (Real.sqrt_pos.2 hχ)
    have step5 : N * (Real.sqrt Q * Real.sqrt a1 * Real.sqrt (chiReal L B)) ≤
        -2 * Kc * (-(flowG L B * Real.sqrt (chiReal L B)) / 2) := by
      have e : -2 * Kc * (-(flowG L B * Real.sqrt (chiReal L B)) / 2) =
          (N * (Real.sqrt Q * Real.sqrt a1 * Real.sqrt (chiReal L B))) *
            (flowG L B / Gm) := by
        rw [hKc]
        field_simp
      rw [e]
      refine le_mul_of_one_le_right (by positivity) ?_
      rw [le_div_iff₀ hGm]
      linarith
    calc _ ≤ _ := step1
      _ ≤ _ := step2
      _ ≤ N * (Real.sqrt Q * Real.sqrt a1 * Real.sqrt (chiReal L B)) := by
        rw [← hN]
        exact mul_le_mul_of_nonneg_left step4 hN0
      _ ≤ _ := step5
  have hode := ode_compare hxβ (fun b hb => (key b hb).1) (fun b hb => (key b hb).2.1)
    fun b hb => (key b hb).2.2
  have hΦβ : Φ β - Φ βy = ∑ z ∈ s, g z ^ 2 := by
    simp only [Φ, Real.toNNReal_coe, ← Finset.sum_sub_distrib, hg_def]
    refine Finset.sum_congr rfl fun z _ => ?_
    ring
  have hχy := chiReal_pos (show ENNReal.ofReal (βy : ℝ) < criticalIntensity L from
    (ENNReal.ofReal_le_ofReal hxβ).trans_lt hx1c)
  have hΘ : Θ β - Θ βy ≤ 2 * Kc * (Real.sqrt (chiReal L βy))⁻¹ := by
    simp only [Θ]
    have : 0 ≤ 2 * Kc * (Real.sqrt (chiReal L β))⁻¹ := by positivity
    linarith
  set Bd := 2 * Real.sqrt Q * Real.sqrt a1 / (Gm * Real.sqrt (chiReal L βy)) with hBd
  have hBd0 : 0 ≤ Bd := by positivity
  have hmain : N ^ 2 ≤ N * Bd := by
    have : 2 * Kc * (Real.sqrt (chiReal L βy))⁻¹ = N * Bd := by
      rw [hKc, hBd]
      field_simp
    rw [hNsq, ← hΦβ, ← this]
    exact hode.trans hΘ
  have hNB : N ≤ Bd := by
    rcases hN0.eq_or_lt with h | h
    · rw [← h]; exact hBd0
    · nlinarith
  calc ∑ z ∈ s, g z ^ 2 = N ^ 2 := hNsq.symm
    _ ≤ Bd ^ 2 := pow_le_pow_left₀ hN0 hNB 2

/-- The L2 norm of the difference of the transforms at two intensities of the window. -/
theorem diff_eLpNorm_window {L : ℕ} (hL : 1 ≤ L) (Q A Gm : ℝ) (hGm : 0 < Gm) (hA0 : 0 ≤ A)
    {β βy : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hyβ : βy ≤ β)
    (hy0 : 0 < (βy : ℝ))
    (hGmin : ∀ b ∈ Icc (βy : ℝ) β, Gm ≤ flowG L b)
    (hamax : ∀ b ∈ Icc (βy : ℝ) β, chiReal L b ^ 3 / xiSqReal L b ^ 3 ≤
      A * (chiReal L β ^ 3 / xiSqReal L β ^ 3))
    (hin : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → 0 < flowG L b ∧
      DifferentiableWithinAt ℝ (chiReal L) (Ici 0) b ∧
      ∀ z, DifferentiableWithinAt ℝ (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b ∧
        derivWithin (fun c : ℝ => (twoPoint L c.toNNReal z).toReal) (Ici 0) b ≤
          (interaction L ⋆ᵣ₊ ((fun w => (twoPoint L (b : ℝ).toNNReal w).toReal) ⋆ᵣ₊
            fun w => (twoPoint L (b : ℝ).toNNReal w).toReal)) z)
    (hQ : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → βy ≤ b → b ≤ β →
      Integrable (fun k => phi L b k ^ 4) (nuMeasure L b) ∧
        ∫ k, phi L b k ^ 4 ∂nuMeasure L b ≤ Q) :
    eLpNorm (fun k => (chiReal L β : ℂ) * phiHat L β k -
        (chiReal L βy : ℂ) * phiHat L βy k) 2 volume ≤
      ENNReal.ofReal (2 * Real.sqrt Q * Real.sqrt (A * (chiReal L β ^ 3 / xiSqReal L β ^ 3)) /
        (Gm * Real.sqrt (chiReal L βy))) := by
  classical
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hxβ : (βy : ℝ) ≤ β := NNReal.coe_le_coe.2 hyβ
  have hβyc' : ENNReal.ofReal (βy : ℝ) < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hxβ).trans_lt hβ'
  have hβyc : (βy : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (by exact_mod_cast hyβ) hβ
  obtain ⟨-, hτsβ, -⟩ := tau_facts L hβ
  obtain ⟨-, hτsy, -⟩ := tau_facts L hβyc
  set D : (Fin 6 → ℤ) → ℝ := fun x => (twoPoint L β x).toReal - (twoPoint L βy x).toReal
    with hD
  have hDs : Summable D := hτsβ.sub hτsy
  have hF : ∀ θ : UnitAddTorus (Fin 6), (chiReal L β : ℂ) * phiHat L β θ -
      (chiReal L βy : ℂ) * phiHat L βy θ = ∑' x, (D x : ℂ) • mFourier x θ := by
    intro θ
    rw [f_eq_tsum L hβ, f_eq_tsum L hβyc, ← Summable.tsum_sub
      (summable_hat hτsβ θ) (summable_hat hτsy θ)]
    refine tsum_congr fun x => ?_
    simp only [hD, Complex.ofReal_sub, sub_smul]
  have hcont : Continuous fun θ : UnitAddTorus (Fin 6) => ∑' x, (D x : ℂ) • mFourier x θ :=
    Auxiliary214.continuous_hat (fun x => (D x : ℂ)) (by simpa only [Complex.norm_real] using hDs.norm)
  have hF' : (fun k => (chiReal L β : ℂ) * phiHat L β k -
        (chiReal L βy : ℂ) * phiHat L βy k) =
      fun θ : UnitAddTorus (Fin 6) => ∑' x, (D x : ℂ) • mFourier x θ := funext hF
  rw [hF', eLpNorm_eq_lintegral_rpow_eNorm_toReal two_ne_zero ENNReal.ofNat_ne_top
    hcont.aestronglyMeasurable]
  simp only [ENNReal.toReal_ofNat, ENNReal.rpow_two]
  rw [← parseval_real hDs]
  have hχy := chiReal_pos hβyc'
  set Bd := 2 * Real.sqrt Q * Real.sqrt (A * (chiReal L β ^ 3 / xiSqReal L β ^ 3)) /
    (Gm * Real.sqrt (chiReal L βy)) with hBd
  have hBd0 : 0 ≤ Bd := by
    have : 0 ≤ Q := by
      have := (hQ β hβ hyβ le_rfl).2
      exact le_trans (integral_nonneg fun k => by positivity) this
    positivity
  have hsum : ∑' x, ENNReal.ofReal (D x ^ 2) ≤ ENNReal.ofReal (Bd ^ 2) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    rw [← ENNReal.ofReal_sum_of_nonneg fun z _ => sq_nonneg _]
    exact ENNReal.ofReal_le_ofReal
      (sum_sq_le_window hL Q A Gm hGm hA0 hβ hyβ hy0 hGmin hamax hin hQ s)
  calc (∑' x, ENNReal.ofReal (D x ^ 2)) ^ (1 / 2 : ℝ)
      ≤ (ENNReal.ofReal (Bd ^ 2)) ^ (1 / 2 : ℝ) := ENNReal.rpow_le_rpow hsum (by norm_num)
    _ = ENNReal.ofReal Bd := by
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), ← Real.sqrt_eq_rpow,
        Real.sqrt_sq hBd0]

end Auxiliary2980
end Z6
