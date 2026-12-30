module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.Rerooting
import Z6.Proofs.SeparatedTripleDampedTransportAux

/-!
# Separated triples, damped transport: the pointwise step

The pieces of the generator inequality at one intensity, combined into the damped pointwise bound
on the right derivative of `χ³ H / (G³ χ⁴)`.
-/

public section

open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary427

/-- The pointwise damped step: the free-box derivative bound, the volume term, the three source
parts and the excess, with the damping, bound the right derivative of the normalized count. -/
theorem pointwise_step {H' P N χ gR sw mV mS n : ℝ}
    {V S S₁ S₂ S₃ HH exc volErr src U ns : ℝ≥0∞}
    (hn : 0 < n) (hP : 0 < P) (hN : 0 < N) (hχ : 0 < χ) (hmV : 0 ≤ mV) (hmS : 0 ≤ mS)
    (hsw : sw = P / n) (hHH : HH < ⊤) (hVfin : V < ⊤) (hSfin : S < ⊤)
    (hderiv : H' ≤ 2 * V.toReal + S.toReal)
    (hvol : V ≤ ENNReal.ofReal (sw * mV) * HH + ENNReal.ofReal (sw * N) * volErr)
    (hS : S ≤ S₁ + S₂ + S₃)
    (hS₁ : S₁ ≤ ENNReal.ofReal (6 * sw * mS) * (HH + exc))
    (hS₂ : S₂ ≤ ENNReal.ofReal (6 * sw * N) * src)
    (hS₃ : S₃ ≤ ENNReal.ofReal (P * N) * U)
    (hexc : exc ≤ ENNReal.ofReal N * ns)
    (hdamp : (2 * mV + 6 * mS) / n ≤ 3 * gR + 1) :
    ENNReal.ofReal ((H' - HH.toReal * P * (3 * gR + 1)) * χ ^ 3 / N) ≤
      ENNReal.ofReal P * (ENNReal.ofReal (χ ^ 3) *
        (ENNReal.ofReal (6 * mS / n) * ns + U +
          (2 * volErr + 6 * src) / ENNReal.ofReal n)) := by
  have hgen := generator_bound hn hP hmV hmS hsw hvol hS hS₁ hS₂ hS₃ hexc
  have hc : 0 ≤ (2 * mV + 6 * mS) / n := by positivity
  have hH' : ENNReal.ofReal H' ≤ ENNReal.ofReal P *
      (ENNReal.ofReal ((2 * mV + 6 * mS) / n * HH.toReal) +
        ENNReal.ofReal N * (ENNReal.ofReal (6 * mS / n) * ns + U +
          (2 * volErr + 6 * src) / ENNReal.ofReal n)) := by
    rw [ENNReal.ofReal_mul hc, ENNReal.ofReal_toReal hHH.ne]
    refine le_trans ?_ hgen
    calc ENNReal.ofReal H' ≤ ENNReal.ofReal (2 * V.toReal + S.toReal) :=
          ENNReal.ofReal_le_ofReal hderiv
      _ = 2 * V + S := by
        rw [ENNReal.ofReal_add (by positivity) ENNReal.toReal_nonneg,
          ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_toReal hVfin.ne,
          ENNReal.ofReal_toReal hSfin.ne, ENNReal.ofReal_ofNat]
  exact damped_pointwise hP hN hχ ENNReal.toReal_nonneg hc rfl hH' hdamp

/-- The pointwise step, with the coefficients and the free-box count given up to equality. -/
theorem pointwise_step' {H' H'₀ P N χ gR sw mV mS n cv₁ cv₂ c₁ c₂ : ℝ}
    {V S S₁ S₂ S₃ HH HHv exc volErr src U ns : ℝ≥0∞}
    (hn : 0 < n) (hP : 0 < P) (hN : 0 < N) (hχ : 0 < χ) (hmV : 0 ≤ mV) (hmS : 0 ≤ mS)
    (hsw : sw = P / n) (hHH : HH < ⊤) (hVfin : V < ⊤) (hSfin : S < ⊤)
    (hH'eq : H'₀ = H')
    (hderiv : H'₀ ≤ 2 * V.toReal + S.toReal)
    (hvol : V ≤ ENNReal.ofReal cv₁ * HHv + ENNReal.ofReal cv₂ * volErr)
    (hHHv : HHv = HH) (hcv₁ : cv₁ = sw * mV) (hcv₂ : cv₂ = sw * N)
    (hS : S ≤ S₁ + S₂ + S₃)
    (hS₁ : S₁ ≤ ENNReal.ofReal c₁ * (HH + exc)) (hc₁ : c₁ = 6 * sw * mS)
    (hS₂ : S₂ ≤ ENNReal.ofReal c₂ * src) (hc₂ : c₂ = 6 * sw * N)
    (hS₃ : S₃ ≤ ENNReal.ofReal (P * N) * U)
    (hexc : exc ≤ ENNReal.ofReal N * ns)
    (hdamp : (2 * mV + 6 * mS) / n ≤ 3 * gR + 1) :
    ENNReal.ofReal ((H' - HH.toReal * P * (3 * gR + 1)) * χ ^ 3 / N) ≤
      ENNReal.ofReal P * (ENNReal.ofReal (χ ^ 3) *
        (ENNReal.ofReal (6 * mS / n) * ns + U +
          (2 * volErr + 6 * src) / ENNReal.ofReal n)) := by
  subst hH'eq hHHv hcv₁ hcv₂ hc₁ hc₂
  exact pointwise_step hn hP hN hχ hmV hmS hsw hHH hVfin hSfin hderiv hvol hS hS₁ hS₂ hS₃ hexc
    hdamp

/-- The large-piece coefficient in the form of `U`. -/
theorem large_eq {A PN cU m2r : ℝ} {m₂ IJ pYZ : ℝ≥0∞} (hm : m₂ = ENNReal.ofReal m2r)
    (hm2r : 0 ≤ m2r) (hPN : 0 ≤ PN) (hA0 : 0 ≤ A) (hA : A * m2r ^ 2 = PN * cU) :
    ENNReal.ofReal A * m₂ ^ 2 * IJ * pYZ = ENNReal.ofReal PN * (ENNReal.ofReal cU * pYZ * IJ) := by
  rw [hm, ← ENNReal.ofReal_pow hm2r, ← ENNReal.ofReal_mul hA0, hA, ENNReal.ofReal_mul hPN]
  ring

theorem lt_top_of_div_lt_top {a N : ℝ≥0∞} (hN : N ≠ ⊤) (h : a / N < ⊤) (hN0 : N ≠ 0) :
    a < ⊤ := by
  have h1 : a / N * N = a := ENNReal.div_mul_cancel hN0 hN
  rw [← h1]
  exact ENNReal.mul_lt_top h hN.lt_top

/-- `m₂ = χ ζ`. -/
theorem volumeMoment_two_eq_ofReal {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    volumeMoment L b 2 = ENNReal.ofReal (chiReal L b * zetaReal L b) := by
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  rw [zetaReal, mul_div_cancel₀ _ hχ.ne', Real.toNNReal_coe, volumeMoment_two,
    ENNReal.ofReal_toReal (volumeSecondMoment_lt_top hb).ne]

/-- `ξ² > 0` at a positive subcritical intensity. -/
theorem xiSqReal_pos {L : ℕ} (hL : 1 ≤ L) {b : ℝ} (hb0 : 0 < b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : 0 < xiSqReal L b := by
  have h := mul_pos (flowS_pos hL hb0 hb) (chiReal_pos hb)
  rwa [flowS, div_mul_cancel₀ _ (chiReal_pos hb).ne'] at h

end Auxiliary427

end Z6
