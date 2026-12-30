module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
import Z6.Proofs.MixedReturnHighFrequencyNormsSuppliersAux
import Z6.Proofs.MixedReturnHighFrequencyNormsSuppliersAux2
import Z6.Proofs.ClockStoppedMMassBoundAux
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Foundations.FlowVariables

/-!
# High-frequency norms in the mixed-return bound

The history times of the lower intensity are split at the entry time. Below it the lower intensity
lies in the early window, where the early rows of the early analytic estimates give the transform
envelope and the tail, with the early intensity comparable to the entry rate.
-/

public section

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6

namespace Auxiliary2479

/-- A small multiple of `d log(1/d)`. -/
private theorem dlog_small {d Cw : ℝ} (hd0 : 0 < d) (hCw : 0 < Cw)
    (hd : d ≤ 1 / (16 * Cw ^ 2)) : Cw * d * Real.log (1 / d) ≤ 1 / 2 := by
  have h1 := Real.log_le_rpow_div (x := 1 / d) (by positivity) (by norm_num : (0 : ℝ) < 1 / 2)
  have hs : (1 / d) ^ (1 / 2 : ℝ) = 1 / Real.sqrt d := by
    rw [Real.sqrt_eq_rpow, Real.div_rpow zero_le_one hd0.le, Real.one_rpow]
  rw [hs] at h1
  have hsd : 0 < Real.sqrt d := Real.sqrt_pos.2 hd0
  have hsq : Real.sqrt d ≤ 1 / (4 * Cw) := by
    have h16 : 1 / (16 * Cw ^ 2) = (1 / (4 * Cw)) ^ 2 := by
      field_simp
      ring
    rw [h16] at hd
    calc Real.sqrt d ≤ Real.sqrt ((1 / (4 * Cw)) ^ 2) := Real.sqrt_le_sqrt hd
      _ = 1 / (4 * Cw) := Real.sqrt_sq (by positivity)
  calc Cw * d * Real.log (1 / d) ≤ Cw * d * (1 / Real.sqrt d / (1 / 2)) :=
        mul_le_mul_of_nonneg_left h1 (by positivity)
    _ = 2 * Cw * Real.sqrt d := by
        rw [show Cw * d * (1 / Real.sqrt d / (1 / 2)) = 2 * Cw * (d / Real.sqrt d) by ring,
          Real.div_sqrt]
    _ ≤ 2 * Cw * (1 / (4 * Cw)) := by gcongr
    _ = 1 / 2 := by
        field_simp
        ring

/-- The logarithmic window below the entry time. -/
private theorem log_window {X Δ R y : ℝ} (hX : 1 ≤ X) (hΔ : 0 ≤ Δ) (hy : 0 < y)
    (hyX : y ≤ X + 11 * Δ) (hR : Real.log X ≤ 2 * R) (hR3 : 3 ≤ R) :
    8 / 25 * Real.log y ≤ Δ + R ^ 2 / 2 := by
  have hX0 : 0 < X := by linarith
  have h1 : y ≤ X * (1 + 11 * Δ) := by nlinarith
  have h2 : Real.log y ≤ Real.log X + Real.log (1 + 11 * Δ) := by
    rw [← Real.log_mul hX0.ne' (by positivity)]
    exact Real.log_le_log hy h1
  have h3 : Real.log (1 + 11 * Δ) ≤ 3 + Δ := by
    rw [Real.log_le_iff_le_exp (by positivity), Real.exp_add]
    have he3 : (11 : ℝ) ≤ Real.exp 3 := by
      have h : (2.7 : ℝ) ≤ Real.exp 1 := by linarith [Real.exp_one_gt_d9]
      have : Real.exp 3 = Real.exp 1 ^ 3 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [this]
      have := pow_le_pow_left₀ (by norm_num) h 3
      linarith [show (2.7 : ℝ) ^ 3 = 19.683 by norm_num]
    have hΔe := Real.add_one_le_exp Δ
    calc 1 + 11 * Δ ≤ 11 * (Δ + 1) := by linarith
      _ ≤ Real.exp 3 * Real.exp Δ :=
        mul_le_mul he3 hΔe (by linarith) (Real.exp_pos _).le
  nlinarith

/-- The susceptibility is monotone below the critical intensity. -/
private theorem chi_le {L : ℕ} {a b : ℝ≥0} (hab : a ≤ b)
    (hb : ENNReal.ofReal (b : ℝ) < criticalIntensity L) : chiReal L a ≤ chiReal L b := by
  have hpos := chiReal_pos hb
  unfold chiReal at hpos ⊢
  rw [Real.toNNReal_coe] at hpos ⊢
  rw [Real.toNNReal_coe]
  exact ENNReal.toReal_mono (ENNReal.toReal_pos_iff.1 hpos).2.ne (susceptibility_mono L hab)

/-- The bounds at one size and one history, from the transferred stopped inputs, the
window facts and the early rows at that size. -/
theorem step {L : ℕ} (hL1 : 1 ≤ L) {T δ M c₀ : ℝ} {K K' : ℕ → ℝ}
    (hH : EntryHistory L δ M c₀ K K' T) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    {ε e Cₛ Cenv Ctl Cer Cw D C radius a cut : ℝ}
    (he : 0 < e) (heε : e ≤ ε) (he1 : e ≤ 1 / 100) (hCₛ : 0 < Cₛ) (hCenv : 0 < Cenv)
    (hCtl : 0 < Ctl) (hCer : 0 < Cer) (hCw : 0 < Cw) (hDpos : 0 < D)
    (hDp : ∀ (L : ℕ) (β : ℝ≥0), 0 < corrLength L β →
      ∫⁻ θ, ENNReal.ofReal ((1 + torusFreqNorm θ * corrLength L β) ^ (-6 - 2 * e))
        ∂nuMeasure L β ≤ ENNReal.ofReal D)
    (hC3 : 64 * Cₛ ^ 2 ≤ C)
    (hC4 : 4 * (17 * max Cenv Cer) ^ 2 * D + (2 * Ctl + Cer * (2 / c₀)) ≤ C)
    (hC5 : max 1 (64 * Cₛ ^ 2 * (4 * (17 * max Cenv Cer) ^ 2 * D + (2 * Ctl + Cer * (2 / c₀))))
      ≤ C)
    (henvS : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      (markedKernelHat L β θ).re ≤ Cenv * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + e) +
        flowLambda L β ^ (min (3 / 5 : ℝ) 1 - e)))
    (htailS : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T →
      ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | flowLambda L β ^ (-1 / 8 : ℝ) <
          torusFreqNorm θ * corrLength L β},
        ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β ≤
        ENNReal.ofReal (Ctl * flowLambda L β ^ (14 / 100 : ℝ)))
    (hblk1 : ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L → flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (flowLambda L β₀)⁻¹ + (21 / 2 - δ) * (flowTime L βt - entryS0 L) ≤
            (flowLambda L βt)⁻¹ ∧
          (flowLambda L βt)⁻¹ ≤
            (flowLambda L β₀)⁻¹ + (21 / 2 + δ) * (flowTime L βt - entryS0 L))
    (hblk4 : ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ 8 / 25 * Real.log (1 / flowLambda L βt) →
        flowLambda L βs ≤ 2 * flowLambda L βt ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-(flowTime L βt - flowTime L βs))) - 1| ≤
          Cw * flowLambda L βt * Real.log (1 / flowLambda L βt))
    (hlast : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T → 1 / 2 ≤ (β : ℝ))
    (hrowsL : EntryEarlyRows 1 e 1 1 1 1 1 1 0 radius a cut Cer Cer Cer Cer Cer Cer Cer Cer L)
    (hjsmall : entryJ L < c₀ * min (1 / 2) (1 / (16 * Cw ^ 2)))
    (hR3 : 3 ≤ entryR L) (hRc : -Real.log c₀ ≤ entryR L) :
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T →
      let d := flowLambda L β
      let ξ := corrLength L β
      let χ := chiReal L β
      let R₂ := d ^ (-(9/40) : ℝ)
      ∀ bv : ℝ≥0, bv ≤ β →
        let v := chiReal L bv / χ
        d ^ (8/25 : ℝ) ≤ v →
        let pv (x : Fin 6 → ℤ) := v * ∑' z, interaction L z * markedKernel L bv (x - z)
        ∀ S : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ S x) → Summable S → ∑' x, S x = 1 →
          (∀ θ, R₂ < torusFreqNorm θ * ξ → ∑' x, (S x : ℂ) • mFourier x θ = 0) →
          (∀ θ, ‖1 - ∑' x, (S x : ℂ) • mFourier x θ‖ ≤
            Cₛ * min 1 ((torusFreqNorm θ * ξ / R₂) ^ 2)) →
          let low (x : Fin 6 → ℤ) := ∑' z, S z * pv (x - z)
          let high (x : Fin 6 → ℤ) := max (pv x - low x) 0
          let Tᵥ := R₂ * corrLength L bv / ξ
          let I := ∫⁻ θ : UnitAddTorus (Fin 6),
            ENNReal.ofReal (min 1 ((torusFreqNorm θ * corrLength L bv / Tᵥ) ^ 4) *
              (markedKernelHat L bv θ).re ^ 2) ∂nuMeasure L bv
          1 / 2 * d ^ (-(13/200) : ℝ) ≤ Tᵥ ∧
          scaledNorm L β 1 high ≤ ENNReal.ofReal v ∧
          scaledNorm L β 2 high ^ 2 ≤ ENNReal.ofReal (C / v) * I ∧
          I ≤ ENNReal.ofReal (C * d ^ (13/100 - ε)) ∧
          scaledNorm L β (3/2) high ≤ ENNReal.ofReal (C * d ^ (13/300 - ε)) ∧
          ∀ q₀ : ℝ, 3 < q₀ → q₀ ≤ 3 + e →
            scaledNorm L β (ENNReal.ofReal (q₀/2)) high ≤ ENNReal.ofReal (C * d ^ (13/300 - ε)) := by
  intro β hβc hs0 hT d ξ χ R₂ bv hbv v hv pv S hS0 hSs hS1 hSsupp hSd
  set dmax : ℝ := min (1 / 2) (1 / (16 * Cw ^ 2)) with hdmax
  have hdmax0 : 0 < dmax := lt_min (by norm_num) (by positivity)
  set A : ℝ := 17 * max Cenv Cer with hA_def
  set Ktl : ℝ := 2 * Ctl + Cer * (2 / c₀) with hKtl_def
  have hKtl : 0 ≤ Ktl := by positivity
  have hj := entryJ_pos hL1
  have hs00 : 0 ≤ entryS0 L := by
    unfold entryS0
    positivity
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hbc : (bv : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hbv) hβc
  have hbv' : ENNReal.ofReal (bv : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hβpos : 0 < (β : ℝ) := by linarith [hlast β hβc (by linarith) hT]
  have hd0 : 0 < flowLambda L β := flowLambda_pos hL1 hβpos hβ'
  -- the entry intensity
  obtain ⟨β₀, hβ₀c, hβ₀t⟩ := Auxiliary415.exists_start hL1 hs00
  have hE₀ := hH.2 β₀ hβ₀c (by linarith) hβ₀t.le
  have hδpos : 0 < δ := hH.1.1
  obtain ⟨hb1l, hb1u⟩ := hblk1 β₀ hβ₀c hβ₀t β hβc hs0 hT
  have hΔ : 0 ≤ flowTime L β - entryS0 L := by linarith
  have hlam0 : 0 < flowLambda L β₀ := lt_of_lt_of_le (by positivity) hE₀.2.1
  have hdlam0 : flowLambda L β ≤ flowLambda L β₀ := by
    have : (flowLambda L β₀)⁻¹ ≤ (flowLambda L β)⁻¹ := by
      have := mul_nonneg (by linarith : (0 : ℝ) ≤ 21 / 2 - δ) hΔ
      linarith
    exact (inv_le_inv₀ hlam0 hd0).1 this
  have hdj : flowLambda L β ≤ c₀⁻¹ * entryJ L := hdlam0.trans hE₀.2.2.1
  have hddmax : flowLambda L β ≤ dmax := by
    refine hdj.trans ?_
    rw [inv_mul_le_iff₀ hc₀]
    exact hjsmall.le
  have hd1 : flowLambda L β ≤ 1 := hddmax.trans ((min_le_left _ _).trans (by norm_num))
  have hdhalf : flowLambda L β ≤ 1 / 2 := hddmax.trans (min_le_left _ _)
  -- the ratio of susceptibilities
  have hχβ := chiReal_pos hβ'
  have hχb := chiReal_pos hbv'
  have hv0 : 0 < v := lt_of_lt_of_le (Real.rpow_pos_of_pos hd0 _) hv
  have hlogv : Real.log v = flowTime L bv - flowTime L β := Real.log_div hχb.ne' hχβ.ne'
  have hgap : flowTime L β - flowTime L bv ≤ 8 / 25 * Real.log (1 / flowLambda L β) := by
    have := Real.log_le_log (Real.rpow_pos_of_pos hd0 _) hv
    rw [Real.log_rpow hd0] at this
    rw [one_div, Real.log_inv]
    linarith
  obtain ⟨hlamb, hxi⟩ := hblk4 β hβc hs0 hT bv hbv hgap
  have hεw : Cw * flowLambda L β * Real.log (1 / flowLambda L β) ≤ 1 / 2 :=
    Auxiliary2479.dlog_small hd0 hCw (hddmax.trans (min_le_right _ _))
  have hexp : Real.exp (-(flowTime L β - flowTime L bv)) = v := by
    rw [neg_sub, ← hlogv, Real.exp_log hv0]
  rw [hexp] at hxi
  have hxiβ : 0 < xiSqReal L β := (div_pos_iff_of_pos_right hχβ).mp (flowS_pos hL1 hβpos hβ')
  have hxib : xiSqReal L β * v / 2 ≤ xiSqReal L bv := by
    have h := (abs_le.1 (hxi.trans hεw)).1
    have hden : 0 < xiSqReal L β * v := by positivity
    have h2 : 1 / 2 ≤ xiSqReal L bv / (xiSqReal L β * v) := by linarith
    rw [le_div_iff₀ hden] at h2
    linarith
  have hξ : 0 < corrLength L β := Real.sqrt_pos.2 hxiβ
  have hξr : Real.sqrt (chiReal L bv / chiReal L β) * corrLength L β / 2 ≤ corrLength L bv := by
    show Real.sqrt v * Real.sqrt (xiSqReal L β) / 2 ≤ Real.sqrt (xiSqReal L bv)
    have heq : Real.sqrt v * Real.sqrt (xiSqReal L β) / 2 =
        Real.sqrt (v * xiSqReal L β * (1 / 2) ^ 2) := by
      rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num),
        Real.sqrt_mul hv0.le]
      ring
    rw [heq]
    have hvx := mul_pos hv0 hxiβ
    exact Real.sqrt_le_sqrt (by linarith)
  have hξb : 0 < corrLength L bv :=
    lt_of_lt_of_le (div_pos (mul_pos (Real.sqrt_pos.2 hv0) hξ) two_pos) hξr
  have hD := hDp L bv hξb
  have hdα : ∀ x : ℝ, 0 ≤ x → x ≤ 14 / 100 →
      flowLambda L β ^ (14 / 100 : ℝ) ≤ flowLambda L β ^ x := fun x _ hx =>
    Real.rpow_le_rpow_of_exponent_ge hd0 hd1 hx
  by_cases hcase : entryS0 L ≤ flowTime L bv
  · -- above the entry time: the stopped inputs
    have hbvT : flowTime L bv ≤ T :=
      (Real.log_le_log hχb (Auxiliary2479.chi_le hbv hβ')).trans hT
    have hbpos : 0 < (bv : ℝ) := by linarith [hlast bv hbc (by linarith) hbvT]
    have hlamb0 : 0 < flowLambda L bv := flowLambda_pos hL1 hbpos hbv'
    have hlamb1 : flowLambda L bv ≤ 1 := by linarith
    have hE := henvS bv hbc hcase hbvT
    have hTl := htailS bv hbc hcase hbvT
    refine Auxiliary2479.fixed (Rc := flowLambda L bv ^ (-1 / 8 : ℝ)) (A := A) (Ktl := Ktl) hL1 hβc
      hbv he heε he1 hd0 hd1 hv hξ hξr hDpos.le hKtl hD ?_ ?_ hCₛ hC3 hC4 hC5 S hS0 hSs hSd
    · intro θ hθ
      have hu : 0 ≤ torusFreqNorm θ * corrLength L bv :=
        mul_nonneg (by unfold torusFreqNorm; positivity) hξb.le
      have h1 := hE θ
      have hfl := Auxiliary2479.floor_le hlamb0 hlamb1 (a := min (3 / 5 : ℝ) 1 - e)
        (by rw [min_eq_left (by norm_num)]; linarith) he.le hu hθ
      have hp : 0 ≤ (1 + torusFreqNorm θ * corrLength L bv) ^ (-4 + e) := by positivity
      calc (markedKernelHat L bv θ).re
          ≤ Cenv * ((1 + torusFreqNorm θ * corrLength L bv) ^ (-4 + e) +
              16 * (1 + torusFreqNorm θ * corrLength L bv) ^ (-4 + e)) :=
            h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hfl) hCenv.le)
        _ = 17 * Cenv * (1 + torusFreqNorm θ * corrLength L bv) ^ (-4 + e) := by ring
        _ ≤ A * (1 + torusFreqNorm θ * corrLength L bv) ^ (-4 + e) := by
            refine mul_le_mul_of_nonneg_right ?_ hp
            rw [hA_def]
            linarith [le_max_left Cenv Cer]
    · refine le_trans hTl (ENNReal.ofReal_le_ofReal ?_)
      have h2 : flowLambda L bv ^ (14 / 100 : ℝ) ≤ 2 * flowLambda L β ^ (14 / 100 : ℝ) := by
        calc flowLambda L bv ^ (14 / 100 : ℝ) ≤ (2 * flowLambda L β) ^ (14 / 100 : ℝ) :=
              Real.rpow_le_rpow hlamb0.le hlamb (by norm_num)
          _ = 2 ^ (14 / 100 : ℝ) * flowLambda L β ^ (14 / 100 : ℝ) :=
              Real.mul_rpow (by norm_num) hd0.le
          _ ≤ 2 * flowLambda L β ^ (14 / 100 : ℝ) := by
              gcongr
              calc (2 : ℝ) ^ (14 / 100 : ℝ) ≤ 2 ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
                _ = 2 := Real.rpow_one 2
      have h3 := hdα (13 / 100 - e) (by linarith) (by linarith)
      have h4 : 0 ≤ Cer * (2 / c₀) * flowLambda L β ^ (13 / 100 - e) := by positivity
      calc Ctl * flowLambda L bv ^ (14 / 100 : ℝ)
          ≤ Ctl * (2 * flowLambda L β ^ (13 / 100 - e)) := by gcongr; linarith
        _ ≤ Ktl * flowLambda L β ^ (13 / 100 - e) := by rw [hKtl_def]; linarith
  · -- below the entry time: the early window
    have hcase' : flowTime L bv < entryS0 L := lt_of_not_ge hcase
    have hc₀j : c₀ * entryJ L ≤ 1 := by
      have : entryJ L ≤ 1 := by
        have := hjsmall.le.trans (mul_le_of_le_one_left hdmax0.le hc₀₁)
        linarith [show dmax ≤ 1 from (min_le_left _ _).trans (by norm_num)]
      calc c₀ * entryJ L ≤ 1 * 1 := mul_le_mul hc₀₁ this hj.le zero_le_one
        _ = 1 := one_mul 1
    have hX1 : 1 ≤ (c₀ * entryJ L)⁻¹ := one_le_inv_iff₀.2 ⟨by positivity, hc₀j⟩
    have hlam0inv : (flowLambda L β₀)⁻¹ ≤ (c₀ * entryJ L)⁻¹ :=
      (inv_le_inv₀ hlam0 (by positivity)).2 hE₀.2.1
    have hdinv : (flowLambda L β)⁻¹ ≤ (c₀ * entryJ L)⁻¹ + 11 * (flowTime L β - entryS0 L) := by
      have := mul_le_mul_of_nonneg_right (show 21 / 2 + δ ≤ 11 by linarith) hΔ
      linarith
    have hlogX : Real.log ((c₀ * entryJ L)⁻¹) ≤ 2 * entryR L := by
      have hjle : Real.log (entryJ L) ≤ 0 := by
        apply Real.log_nonpos hj.le
        have := hjsmall.le.trans (mul_le_of_le_one_left hdmax0.le hc₀₁)
        linarith [show dmax ≤ 1 from (min_le_left _ _).trans (by norm_num)]
      have hRe : entryR L = 1 - Real.log (entryJ L) := by
        rw [entryR, Real.log_inv]
        ring
      rw [Real.log_inv, Real.log_mul hc₀.ne' hj.ne']
      linarith
    have hw := Auxiliary2479.log_window hX1 hΔ (inv_pos.2 hd0) hdinv hlogX hR3
    have hbv_lo : entryS0 L / 2 ≤ flowTime L bv := by
      have h1 : Real.log (1 / flowLambda L β) = Real.log (flowLambda L β)⁻¹ := by rw [one_div]
      have h2 : entryS0 L = entryR L ^ 2 := rfl
      rw [h1] at hgap
      rw [h2] at hΔ ⊢
      linarith
    have hEb := hH.2 bv hbc hbv_lo hcase'.le
    have hjlam : entryJ L ≤ 2 / c₀ * flowLambda L β := by
      have h1 := hEb.2.1
      rw [div_mul_eq_mul_div, le_div_iff₀ hc₀]
      linarith
    obtain ⟨-, -, hTe, -, -, -, hEnv, -⟩ :=
      hrowsL bv hbc (by linarith) hcase'.le
    have hj1 : entryJ L ≤ 1 := by
      have := hjsmall.le.trans (mul_le_of_le_one_left hdmax0.le hc₀₁)
      linarith [show dmax ≤ 1 from (min_le_left _ _).trans (by norm_num)]
    refine Auxiliary2479.fixed (Rc := entryJ L ^ (-(1 / 8) : ℝ)) (A := A) (Ktl := Ktl) hL1 hβc
      hbv he heε he1 hd0 hd1 hv hξ hξr hDpos.le hKtl hD ?_ ?_ hCₛ hC3 hC4 hC5 S hS0 hSs hSd
    · intro θ hθ
      have hu : 0 ≤ torusFreqNorm θ * corrLength L bv :=
        mul_nonneg (by unfold torusFreqNorm; positivity) hξb.le
      have h1 := (hEnv θ).2.1
      have hθ' : torusFreqNorm θ * corrLength L bv ≤ entryJ L ^ (-1 / 8 : ℝ) := by
        rwa [show (-1 / 8 : ℝ) = -(1 / 8) by norm_num]
      have hfl := Auxiliary2479.floor_le hj hj1 (a := 1 - e) (by linarith) he.le hu hθ'
      have hp : 0 ≤ (1 + torusFreqNorm θ * corrLength L bv) ^ (-4 + e) := by positivity
      calc (markedKernelHat L bv θ).re
          ≤ Cer * ((1 + torusFreqNorm θ * corrLength L bv) ^ (-4 + e) +
              16 * (1 + torusFreqNorm θ * corrLength L bv) ^ (-4 + e)) :=
            h1.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hfl) hCer.le)
        _ = 17 * Cer * (1 + torusFreqNorm θ * corrLength L bv) ^ (-4 + e) := by ring
        _ ≤ A * (1 + torusFreqNorm θ * corrLength L bv) ^ (-4 + e) := by
            refine mul_le_mul_of_nonneg_right ?_ hp
            rw [hA_def]
            linarith [le_max_right Cenv Cer]
    · refine le_trans hTe (ENNReal.ofReal_le_ofReal ?_)
      have hc2 : 1 ≤ 2 / c₀ := by rw [le_div_iff₀ hc₀]; linarith
      have h2 : entryJ L ^ (14 / 100 : ℝ) ≤ 2 / c₀ * flowLambda L β ^ (14 / 100 : ℝ) := by
        calc entryJ L ^ (14 / 100 : ℝ) ≤ (2 / c₀ * flowLambda L β) ^ (14 / 100 : ℝ) :=
              Real.rpow_le_rpow hj.le hjlam (by norm_num)
          _ = (2 / c₀) ^ (14 / 100 : ℝ) * flowLambda L β ^ (14 / 100 : ℝ) :=
              Real.mul_rpow (by positivity) hd0.le
          _ ≤ 2 / c₀ * flowLambda L β ^ (14 / 100 : ℝ) := by
              gcongr
              calc (2 / c₀) ^ (14 / 100 : ℝ) ≤ (2 / c₀) ^ (1 : ℝ) :=
                    Real.rpow_le_rpow_of_exponent_le hc2 (by norm_num)
                _ = 2 / c₀ := Real.rpow_one _
      have h3 := hdα (13 / 100 - e) (by linarith) (by linarith)
      have h4 : 0 ≤ Ctl * flowLambda L β ^ (13 / 100 - e) := by positivity
      calc Cer * entryJ L ^ (14 / 100 : ℝ)
          ≤ Cer * (2 / c₀ * flowLambda L β ^ (13 / 100 - e)) := by
            gcongr
            exact h2.trans (mul_le_mul_of_nonneg_left h3 (by positivity))
        _ ≤ Ktl * flowLambda L β ^ (13 / 100 - e) := by rw [hKtl_def]; linarith

end Auxiliary2479

set_option linter.unusedVariables false in
theorem mixed_return_high_frequency_norms_of_inputs_v2
    (h_smoothing_kernel :
    ∃ C : ℝ, 0 < C ∧ ∀ ξ R₂ : ℝ, 0 < ξ → 0 < R₂ →
      ∃ K : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ K x) ∧ Summable K ∧ ∑' x, K x = 1 ∧
        (∀ θ, R₂ < torusFreqNorm θ * ξ → ∑' x, (K x : ℂ) • mFourier x θ = 0) ∧
        ∀ θ, ‖1 - ∑' x, (K x : ℂ) • mFourier x θ‖ ≤
          C * min 1 ((torusFreqNorm θ * ξ / R₂) ^ 2))
    (h_marked_and_two_point_fourier_envelopes : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    (∀ ε > (0 : ℝ), ∃ τ₀ > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (κ R a : ℝ),
    0 < κ → 0 < R → 0 < a → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    (∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6), ∀ s : ℝ≥0, s ≤ β →
      entryS0 L / 2 ≤ flowTime L s →
      flowTime L β - 2 * Real.log
        (max 1 (min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ)) / R)) ≤ flowTime L s →
      R ≤ torusFreqNorm θ * corrLength L s → a * flowLambda L s ^ κ ≤ phi L s θ →
          ‖markRayleigh L s θ‖ ≤ τ) →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      ((markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min κ 1 - ε))) ∧
      phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
          (-2 + ε) + flowLambda L β ^ κ)) ∧
    (∀ ε > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      ((markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min (3 / 5 : ℝ) 1 - ε))) ∧
      phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
          (-2 + ε) + flowLambda L β ^ (3 / 5 : ℝ))))
    (h_marked_energy_high_frequency_tail : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let tail := fun R : ℝ => ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β},
      ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β
    tail (2 * flowLambda L β ^ (-3 / 20 : ℝ)) ≤ ENNReal.ofReal (C * flowLambda L β ^ (14 / 100 : ℝ)) ∧
    tail (flowLambda L β ^ (-1 / 8 : ℝ)) ≤ ENNReal.ofReal (C * flowLambda L β ^ (14 / 100 : ℝ)))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_entry_coarse_early_regime :
    ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    (∀ L : ℕ, L₀ ≤ L →
      EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d := fun θ => 1 - (Jhat θ).re
        0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
        |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
        eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
        (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
        (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
    (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
    (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        volumeMoment L β k < ⊤ ∧
        (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
    (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
        twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)))
    (h_entry_early_analytic_estimates :
    ∃ Cabs > (0 : ℝ),
    ∀ (ε ς τ W P wide Klook C₀ : ℝ) (h r N order rankMax : ℕ),
      0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide → 0 ≤ Klook →
      0 ≤ C₀ → 1 ≤ h → 1 ≤ r →
    ∃ Cb C radius a cut A : ℝ,
      0 < Cb ∧ 0 < C ∧ 0 < radius ∧ 0 < a ∧ 0 < cut ∧ 0 < A ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      Cb * entryR L ≤ entryS0 L / 32 - max W Klook * Real.log (1 / entryJ L) ∧
      EntryEarlyRows ε ς τ W P wide h r N radius a cut C C C C C C C C L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤
        ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)) ∧
      let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let ζ := zetaReal L β
      let j₀ := entryJ L
      let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
        rootBracket L β (fun ω A =>
          ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
            (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
          ENNReal.ofReal (G * χ ^ 2)
      let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
      let ell (m : ℕ) (A D : Finset Site) :=
        ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A m x - offMoment L β (A ∪ D) m x)
      let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' =>
        ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A
      (∀ i l : ℕ, i + l ≤ 4 → ∀ m : ℕ, m = 1 ∨ m = 2 →
        ∀ f : Set Site → ℝ≥0∞,
          (∀ (x : Site) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal j₀ →
          E (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))) ∧
      let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
      let D (m : ℕ) := finLift (attachRate L β m)
      let Dstar := fun A => 1 + D 1 A + D 2 A
      let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
        (∫⁻ ω, ∑' D : clustersOff A ω, ((D : Set Site).encard : ℝ≥0∞) *
            mergeRate L A D * f D ∂percolationMeasure L β) /
          ENNReal.ofReal (G * χ * A.card)
      let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞)
      let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l
      let κ : ℝ := (1 / 250 : ℝ) / 8
      let ca := κ / 4
      E (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (Cabs * j₀ ^ (1 + 1 / 250 : ℝ)) ∧
      (∀ q : ℕ, 2 ≤ q → q ≤ order → E (fun A D => Y A D ^ q) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + 1 / 500 : ℝ))) ∧
      (E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
          E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
      (volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
      (E (fun A C => Y A C * (ENNReal.ofReal |D 1 A - 1| + loss 1 A C)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + κ / 2))) ∧
      (E (fun A C => Y A C * (ENNReal.ofReal |D 2 A - 1 - vRate L β / 3| + loss 2 A C)) ≤
        ENNReal.ofReal (C * j₀ ^ (1 + 3 * κ / 8))) ∧
      (∀ f : Finset Site → ℝ≥0∞,
        (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
        (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C₀ / G)) →
        volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j₀ →
        ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
          (E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
          (E (fun A C => mark i j A C * finLift f C * loss m A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + (1 / 200 : ℝ)))) ∧
          (E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
          (E (fun A C => mark i j A C * loss m C A * loss m' A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
          (E (fun A C => mark i j A C * ratio A C * loss m A C * loss m' A C) ≤
            ENNReal.ofReal (C * j₀ ^ (1 + ca)))) ∧
      (∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) →
        E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + ca)) ∧
        E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤
          ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
      (flowTime L β = entryS0 L / 32 →
        let bound := entryJ L ^ (-A)
        (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ rankMax →
          (∀ i : Fin q, cycleSum L β q (markVector [0, i]) < ⊤ ∧
            |normalizedCycleSum L β q (markVector [0, i])| + |spatialCycleCoeff L β q i| ≤ bound) ∧
          ∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card →
            cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
            |normalizedCycleSum L β q (markVector (List.ofFn m))| ≤ bound) ∧
        (∀ (n : ℕ) [NeZero n], n ≤ rankMax → ∀ i : Fin n,
          |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| +
            |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤ bound)))
    (h_entry_strict_variance_bounded_moments_and_quantitative_profiles :
    ∃ Cb c Ce Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Ce ∧ 0 < Cabs ∧
    ∀ (Klook : ℝ) (momentOrder profileOrder : ℕ), 0 ≤ Klook →
    ∃ Cprofile Cmark : ℝ, 0 < Cprofile ∧ 0 < Cmark ∧
    ∃ Cform Cmom : ℕ → ℝ,
    ∀ ε > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      Cb * entryR L ≤ entryS0 L / 32 ∧
      EntryStrictVariance Ce L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
      EntryOperatorProfiles Cb Cabs Klook Cprofile L ∧
      EntryCycleProfiles Klook profileOrder Cprofile Cmark Cform L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 4 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let lam := flowLambda L β
      let j := entryJ L
      let χ := chiReal L β
      let ζ := zetaReal L β
      let ξ := corrLength L β
      0 < lam ∧ 0 < χ ∧ 0 < ζ ∧ 0 < ξ ∧ 0 < entryQJ L ∧
      c * j ≤ lam ∧ lam ≤ Cabs * j ∧
      eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (ε * lam) ∧
      |flowB L β - 1| ≤ ε ∧ |lam / (continuumC4 / entryQJ L ^ 3) - 1| ≤ ε ∧
      (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
        volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
      (entryS0 L / 2 ≤ flowTime L β → entryS0 L / 4 ≤ flowTime L β - Klook * Real.log (1 / j)))
    (ε Cₛ : ℝ) (hε : 0 < ε) (hCₛ : 0 < Cₛ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C c η : ℝ, 0 < C ∧ 0 < c ∧ 0 < η ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let ξ := corrLength L β
        let χ := chiReal L β
        let R₂ := d ^ (-(9/40) : ℝ)
        ∀ bv : ℝ≥0, bv ≤ β →
          let v := chiReal L bv / χ
          d ^ (8/25 : ℝ) ≤ v →
          let pv (x : Fin 6 → ℤ) := v * ∑' z, interaction L z * markedKernel L bv (x - z)
          ∀ S : (Fin 6 → ℤ) → ℝ, (∀ x, 0 ≤ S x) → Summable S → ∑' x, S x = 1 →
            (∀ θ, R₂ < torusFreqNorm θ * ξ → ∑' x, (S x : ℂ) • mFourier x θ = 0) →
            (∀ θ, ‖1 - ∑' x, (S x : ℂ) • mFourier x θ‖ ≤
              Cₛ * min 1 ((torusFreqNorm θ * ξ / R₂) ^ 2)) →
            let low (x : Fin 6 → ℤ) := ∑' z, S z * pv (x - z)
            let high (x : Fin 6 → ℤ) := max (pv x - low x) 0
            let Tᵥ := R₂ * corrLength L bv / ξ
            let I := ∫⁻ θ : UnitAddTorus (Fin 6),
              ENNReal.ofReal (min 1 ((torusFreqNorm θ * corrLength L bv / Tᵥ) ^ 4) *
                (markedKernelHat L bv θ).re ^ 2) ∂nuMeasure L bv
            c * d ^ (-(13/200) : ℝ) ≤ Tᵥ ∧
            scaledNorm L β 1 high ≤ ENNReal.ofReal v ∧
            scaledNorm L β 2 high ^ 2 ≤ ENNReal.ofReal (C / v) * I ∧
            I ≤ ENNReal.ofReal (C * d ^ (13/100 - ε)) ∧
            scaledNorm L β (3/2) high ≤ ENNReal.ofReal (C * d ^ (13/300 - ε)) ∧
            ∀ q₀ : ℝ, 3 < q₀ → q₀ ≤ 3 + η →
              scaledNorm L β (ENNReal.ofReal (q₀/2)) high ≤ ENNReal.ofReal (C * d ^ (13/300 - ε)) := by
  have _ := h_smoothing_kernel
  have hcoarse : ∃ B D c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryEarlyG B L ∧ EntryBoundedEnergy B D L ∧ EntryWeakThreeHalves B D L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → B * entryR L ≤ flowTime L β →
        flowTime L β ≤ entryS0 L → c * entryJ L ≤ flowLambda L β := by
    obtain ⟨Cb, C, c, _, _, hc, L₀, _, hco, -⟩ := h_entry_coarse_early_regime
    refine ⟨Cb, C, c, hc, L₀, fun L hL => ?_⟩
    obtain ⟨hg, hi, hw, hbase⟩ := hco L hL
    exact ⟨hg, hi, hw, fun β hb ht hs => (hbase β hb ht hs).2.2.2.2.2.2.2.1⟩
  have hrows : ∀ τ > (0 : ℝ), ∃ R a cut D : ℝ, 0 < R ∧ 0 < a ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, EntryEarlyRows 1 1 τ 1 1 1 1 1 0 R a cut D D D D D D D D L := by
    intro τ hτ
    obtain ⟨Cabs, _, hA⟩ := h_entry_early_analytic_estimates
    obtain ⟨Cb, C, radius, a, cut, A, _, _, hrad, ha, _, _, L₀, _, hL⟩ :=
      hA 1 1 τ 1 1 1 0 0 1 1 0 0 0 one_pos one_pos hτ one_pos one_pos one_pos le_rfl le_rfl
        le_rfl le_rfl
    exact ⟨radius, a, cut, C, hrad, ha, L₀, fun L hL' => (hL L hL').2.1⟩
  have hprofiles : ∃ B Abs P Q : ℝ, ∃ F : ℕ → ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryOperatorProfiles B Abs 0 P L ∧ EntryCycleProfiles 0 0 P Q F L := by
    obtain ⟨Cb, c, Ce', Cabs, _, _, _, _, hS⟩ :=
      h_entry_strict_variance_bounded_moments_and_quantitative_profiles
    obtain ⟨Cprof, Cmark, _, _, Cform, Cmom, hε⟩ := hS 0 0 0 le_rfl
    obtain ⟨L₀, _, hL⟩ := hε 1 one_pos
    exact ⟨Cb, Cabs, Cprof, Cmark, Cform, L₀,
      fun L hL' => ⟨(hL L hL').2.2.2.2.1, (hL L hL').2.2.2.2.2.1⟩⟩
  have hsup := Auxiliary1401.supply hcoarse hrows hprofiles
  -- the loss parameter
  set e : ℝ := min ε (1 / 100) with he_def
  have he : 0 < e := lt_min hε (by norm_num)
  have heε : e ≤ ε := min_le_left _ _
  have he1 : e ≤ 1 / 100 := min_le_right _ _
  -- the stopped inputs, transferred to histories
  obtain ⟨Cenv, hCenv, Lenv, henvS⟩ := Auxiliary1401.transfer hsup
    (fun Cb CopAbs rl rd rw rp rwd =>
      (h_marked_and_two_point_fourier_envelopes Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁
        rl rd rw rp rwd).2 e he)
  obtain ⟨Ctl, hCtl, Ltl, htailS⟩ := Auxiliary1401.transfer hsup
    (fun Cb CopAbs rl rd rw rp rwd =>
      h_marked_energy_high_frequency_tail Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀₁ rl rd rw rp rwd)
  obtain ⟨cw, hcw, Ct, hCt, Cw, hCw, Ca, hCa, Lw, hW⟩ :=
    h_stopped_scale_window (8 / 25) 1 (by norm_num) one_pos δ M c₀ K K' hc₀ hc₀₁
  -- the early rows with envelope loss e
  obtain ⟨Cabs, _, hA⟩ := h_entry_early_analytic_estimates
  obtain ⟨_, Cer, _, _, _, _, _, hCer, _, _, _, _, Ler, _, hLer⟩ :=
    hA 1 e 1 1 1 1 0 0 1 1 0 0 0 one_pos he one_pos one_pos one_pos one_pos le_rfl le_rfl
      le_rfl le_rfl
  obtain ⟨D, hDpos, hDp⟩ := Auxiliary2479.profile_lintegral he
  -- constants
  set A : ℝ := 17 * max Cenv Cer with hA_def
  set Ktl : ℝ := 2 * Ctl + Cer * (2 / c₀) with hKtl_def
  have hA0 : 0 ≤ A := by
    have := le_max_left Cenv Cer
    rw [hA_def]
    linarith
  have hKtl : 0 ≤ Ktl := by positivity
  set K4 : ℝ := 4 * A ^ 2 * D + Ktl with hK4_def
  have hK4 : 0 ≤ K4 := by positivity
  set C : ℝ := 1 + 64 * Cₛ ^ 2 + K4 + 64 * Cₛ ^ 2 * K4 with hC_def
  have hC3 : 64 * Cₛ ^ 2 ≤ C := by
    have : 0 ≤ 64 * Cₛ ^ 2 * K4 := by positivity
    linarith
  have hC4 : K4 ≤ C := by
    have : 0 ≤ 64 * Cₛ ^ 2 := by positivity
    have : 0 ≤ 64 * Cₛ ^ 2 * K4 := by positivity
    linarith
  have hC5 : max 1 (64 * Cₛ ^ 2 * K4) ≤ C := by
    have : 0 ≤ 64 * Cₛ ^ 2 := by positivity
    have : 0 ≤ 64 * Cₛ ^ 2 * K4 := by positivity
    exact max_le (by linarith) (by linarith)
  have hC0 : 0 < C := by
    have : 0 ≤ 64 * Cₛ ^ 2 := by positivity
    have : 0 ≤ 64 * Cₛ ^ 2 * K4 := by positivity
    linarith
  -- thresholds in L
  set dmax : ℝ := min (1 / 2) (1 / (16 * Cw ^ 2)) with hdmax
  have hdmax0 : 0 < dmax := lt_min (by norm_num) (by positivity)
  obtain ⟨LJ, hLJ⟩ := eventually_atTop.mp
    (Auxiliary603.tendsto_entryJ.eventually (gt_mem_nhds (show 0 < c₀ * dmax by positivity)))
  obtain ⟨LR, hLR⟩ := eventually_atTop.mp
    (Auxiliary603.tendsto_entryR.eventually_ge_atTop (max 3 (-Real.log c₀)))
  refine ⟨C, 1 / 2, e, hC0, by norm_num, he, Lenv + Ltl + Lw + Ler + LJ + LR + 1, ?_⟩
  intro L hL T hH
  have hWL := hW L (by omega) T hH
  exact Auxiliary2479.step (by omega) hH hδ hc₀ hc₀₁ he heε he1 hCₛ hCenv hCtl hCer hCw hDpos hDp
    hC3 hC4 hC5 (fun β h1 h2 h3 θ => (henvS L (by omega) T hH β h1 h2 h3 θ).1)
    (fun β h1 h2 h3 => by
      obtain ⟨-, h⟩ := htailS L (by omega) T hH β h1 h2 h3
      exact h)
    (fun β₀ h1 h2 βt h3 h4 h5 => by
      obtain ⟨⟨a1, a2⟩, -⟩ := hWL.1 β₀ h1 h2 βt h3 h4 h5
      exact ⟨a1, a2⟩)
    (fun βt h1 h2 h3 βs hs hg => by
      obtain ⟨a1, -, a3, -⟩ := (hWL.2.1 βt h1 h2 h3).2.2.2.1 βs hs hg
      exact ⟨a1, a3⟩)
    (fun β h1 h2 h3 => (hWL.2.2 β h1 h2 h3).1)
    ((hLer L (by omega)).2.1) (hLJ L (by omega))
    (le_trans (le_max_left _ _) (hLR L (by omega)))
    (le_trans (le_max_right _ _) (hLR L (by omega)))

end Z6
