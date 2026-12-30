module

public import Mathlib

/-!
# Separated triples, damped transport: the one-variable core

A one-sided derivative bound, integrated against a nonnegative extended-real majorant that need
not be measurable, and transported to the time variable by a monotone change of variables.
-/

public section

open MeasureTheory Set
open scoped ENNReal

namespace Z6

namespace Auxiliary427

/-- A real `max x 0` has the same `ENNReal.ofReal` as `x`. -/
theorem ofReal_max_zero (x : ℝ) : ENNReal.ofReal (max x 0) = ENNReal.ofReal x := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, ENNReal.ofReal_zero, ENNReal.ofReal_of_nonpos h]
  · rw [max_eq_left h]

/-- Fundamental theorem of calculus, one-sided and with a possibly nonmeasurable majorant: the
increment of `k` is bounded by the lower integral of any pointwise majorant of its right
derivative, after a monotone change of variables `s = φ t`. -/
theorem ofReal_le_lintegral_of_rightDeriv {a b : ℝ} (hab : a ≤ b) {k k' φ φ' : ℝ → ℝ}
    {g : ℝ → ℝ≥0∞}
    (hk : ContinuousOn k (Icc a b))
    (hk' : ∀ t ∈ Ico a b, HasDerivWithinAt k (k' t) (Ici t) t)
    (hka : k a ≤ 0)
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hφ' : ∀ t ∈ Icc a b, 0 ≤ φ' t)
    (hinj : InjOn φ (Icc a b)) (himg : φ '' Icc a b = Icc (φ a) (φ b))
    (hle : ∀ t ∈ Ico a b, ENNReal.ofReal (k' t) ≤ ENNReal.ofReal (φ' t) * g (φ t))
    (hfin : ∫⁻ s in Icc (φ a) (φ b), g s < ⊤) :
    ENNReal.ofReal (k b) ≤ ∫⁻ s in Icc (φ a) (φ b), g s := by
  set D : ℝ → ℝ := fun t => derivWithin k (Ici t) t with hDdef
  have hDm : Measurable D := measurable_derivWithin_Ici k
  have hD : ∀ t ∈ Ico a b, D t = k' t := fun t ht =>
    (hk' t ht).derivWithin (uniqueDiffWithinAt_Ici t)
  set P : ℝ → ℝ := fun t => max (D t) 0 with hPdef
  have hPm : Measurable P := hDm.max measurable_const
  have hlint : ∫⁻ t in Icc a b, ENNReal.ofReal (P t) ≤ ∫⁻ s in Icc (φ a) (φ b), g s := by
    calc ∫⁻ t in Icc a b, ENNReal.ofReal (P t)
        = ∫⁻ t in Ico a b, ENNReal.ofReal (P t) := setLIntegral_congr Ico_ae_eq_Icc.symm
      _ ≤ ∫⁻ t in Ico a b, ENNReal.ofReal (φ' t) * g (φ t) := by
        refine setLIntegral_mono' measurableSet_Ico fun t ht => ?_
        rw [hPdef]
        simp only
        rw [ofReal_max_zero, hD t ht]
        exact hle t ht
      _ ≤ ∫⁻ t in Icc a b, ENNReal.ofReal (φ' t) * g (φ t) :=
        lintegral_mono_set Ico_subset_Icc_self
      _ = ∫⁻ t in Icc a b, ENNReal.ofReal (|φ' t|) * g (φ t) := by
        refine setLIntegral_congr_fun measurableSet_Icc fun t ht => ?_
        rw [abs_of_nonneg (hφ' t ht)]
      _ = ∫⁻ s in φ '' Icc a b, g s :=
        (lintegral_image_eq_lintegral_abs_deriv_mul measurableSet_Icc hφ hinj g).symm
      _ = ∫⁻ s in Icc (φ a) (φ b), g s := by rw [himg]
  have hPnn : ∀ t, 0 ≤ P t := fun t => le_max_right _ _
  have hint : IntegrableOn P (Icc a b) := by
    refine ⟨hPm.aestronglyMeasurable, ?_⟩
    rw [hasFiniteIntegral_iff_ofReal (Filter.Eventually.of_forall hPnn)]
    exact lt_of_le_of_lt hlint hfin
  have hftc : k b - k a ≤ ∫ t in a..b, P t := by
    refine intervalIntegral.sub_le_integral_of_hasDeriv_right_of_le hab hk (g' := D) ?_ hint ?_
    · intro t ht
      have ht' : t ∈ Ico a b := ⟨ht.1.le, ht.2⟩
      rw [hD t ht']
      exact (hk' t ht').Ioi_of_Ici
    · intro t _
      exact le_max_left _ _
  have heq : ∫ t in a..b, P t = (∫⁻ t in Icc a b, ENNReal.ofReal (P t)).toReal := by
    rw [intervalIntegral.integral_of_le hab, ← integral_Icc_eq_integral_Ioc,
      integral_eq_lintegral_of_nonneg_ae (Filter.Eventually.of_forall hPnn)
        hPm.aestronglyMeasurable]
  have hkb : k b ≤ (∫⁻ s in Icc (φ a) (φ b), g s).toReal := by
    have h1 := (ENNReal.toReal_le_toReal (lt_of_le_of_lt hlint hfin).ne hfin.ne).2 hlint
    linarith
  calc ENNReal.ofReal (k b) ≤ ENNReal.ofReal (∫⁻ s in Icc (φ a) (φ b), g s).toReal :=
        ENNReal.ofReal_le_ofReal hkb
    _ = _ := ENNReal.ofReal_toReal hfin.ne

/-- The damped form: if `k = exp (3 φ) · H` with `H` the transported quantity, and the right
derivative of `k` is at most `φ' · exp (3 φ) · R ∘ φ`, then `H` at the right end is at most the
damped integral `∫ exp (-3 (φ b - s)) R s ds`. -/
theorem le_damped_lintegral {a b : ℝ} (hab : a ≤ b) {k k' φ φ' : ℝ → ℝ}
    {R : ℝ → ℝ≥0∞} {Hb : ℝ≥0∞}
    (hk : ContinuousOn k (Icc a b))
    (hk' : ∀ t ∈ Ico a b, HasDerivWithinAt k (k' t) (Ici t) t)
    (hka : k a ≤ 0)
    (hφ : ∀ t ∈ Icc a b, HasDerivWithinAt φ (φ' t) (Icc a b) t)
    (hφ' : ∀ t ∈ Icc a b, 0 ≤ φ' t)
    (hinj : InjOn φ (Icc a b)) (himg : φ '' Icc a b = Icc (φ a) (φ b))
    (hle : ∀ t ∈ Ico a b, ENNReal.ofReal (k' t) ≤
      ENNReal.ofReal (φ' t) * (ENNReal.ofReal (Real.exp (3 * φ t)) * R (φ t)))
    (hkb : ENNReal.ofReal (Real.exp (3 * φ b)) * Hb ≤ ENNReal.ofReal (k b))
    (hfin : ∫⁻ s in Icc (φ a) (φ b), ENNReal.ofReal (Real.exp (-3 * (φ b - s))) * R s < ⊤) :
    Hb ≤ ∫⁻ s in Icc (φ a) (φ b), ENNReal.ofReal (Real.exp (-3 * (φ b - s))) * R s := by
  set c : ℝ≥0∞ := ENNReal.ofReal (Real.exp (3 * φ b)) with hc
  have hc0 : c ≠ 0 := by
    rw [hc]
    exact (ENNReal.ofReal_pos.2 (Real.exp_pos _)).ne'
  have hctop : c ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpt : ∀ s, ENNReal.ofReal (Real.exp (3 * s)) * R s =
      c * (ENNReal.ofReal (Real.exp (-3 * (φ b - s))) * R s) := by
    intro s
    rw [hc, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    congr 3
    ring
  have hgeq : ∫⁻ s in Icc (φ a) (φ b), ENNReal.ofReal (Real.exp (3 * s)) * R s =
      c * ∫⁻ s in Icc (φ a) (φ b), ENNReal.ofReal (Real.exp (-3 * (φ b - s))) * R s := by
    simp_rw [hpt]
    exact lintegral_const_mul' _ _ hctop
  have hgfin : ∫⁻ s in Icc (φ a) (φ b), ENNReal.ofReal (Real.exp (3 * s)) * R s < ⊤ := by
    rw [hgeq]
    exact ENNReal.mul_lt_top hctop.lt_top hfin
  have hmain := ofReal_le_lintegral_of_rightDeriv hab hk hk' hka hφ hφ' hinj himg
    (g := fun s => ENNReal.ofReal (Real.exp (3 * s)) * R s) hle hgfin
  have h2 : c * Hb ≤ c * ∫⁻ s in Icc (φ a) (φ b),
      ENNReal.ofReal (Real.exp (-3 * (φ b - s))) * R s := by
    rw [← hgeq]
    exact hkb.trans hmain
  exact (ENNReal.mul_le_mul_iff_right hc0 hctop).1 h2

/-- The coefficient of the large-piece bound, after division by the normalization `G⁴ χ⁵`, is the
coefficient of `U` (with `λ = C₄ V² / S³`, `V = ζ / χ²`, `S = ξ² / χ`, `m₂ = χ ζ`). -/
theorem large_piece_coeff {G χ ζ ξsq sw mS RS M₀ C4 : ℝ} (hG : 0 < G) (hχ : 0 < χ)
    (hζ : 0 < ζ) (hξ : 0 < ξsq) (hsw : 0 < sw) (hmS : 0 < mS) (hRS : 0 < RS) (hC4 : 0 < C4) :
    24 * M₀ / (sw * mS * RS ^ 2 * Real.sqrt ξsq ^ 6) * (G ^ 2 * χ ^ 3 * ζ) * (χ * ζ) ^ 2 =
      G * χ * (G ^ 3 * χ ^ 4) *
        (24 * (G * χ / sw) * M₀ / (C4 * mS * ζ) * (ζ / RS) ^ 2 *
          (C4 * ((ζ / χ ^ 2) ^ 2 / (ξsq / χ) ^ 3)) / G ^ 3) := by
  have h6 : Real.sqrt ξsq ^ 6 = ξsq ^ 3 := by
    rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hξ.le]
  rw [h6]
  field_simp

/-- The normalized generator inequality: the five pieces of the derivative of the unnormalized
count `H` (volume term, near-bridge, short-stretch and large-piece sources) combine into
`P · (c · H + N · R)` with `c = (2 m_V + 6 m_S)/n`, switch `a = P/n` and
`R = 6 m_S/n · ns + U + (2 vol_err + 6 src)/n`. -/
theorem generator_bound {vol S S₁ S₂ S₃ HH exc volErr src U ns : ℝ≥0∞}
    {sw mV mS n P N : ℝ} (hn : 0 < n) (hP : 0 < P) (hmV : 0 ≤ mV) (hmS : 0 ≤ mS)
    (hsw : sw = P / n)
    (hvol : vol ≤ ENNReal.ofReal (sw * mV) * HH + ENNReal.ofReal (sw * N) * volErr)
    (hS : S ≤ S₁ + S₂ + S₃)
    (hS₁ : S₁ ≤ ENNReal.ofReal (6 * sw * mS) * (HH + exc))
    (hS₂ : S₂ ≤ ENNReal.ofReal (6 * sw * N) * src)
    (hS₃ : S₃ ≤ ENNReal.ofReal (P * N) * U)
    (hexc : exc ≤ ENNReal.ofReal N * ns) :
    2 * vol + S ≤ ENNReal.ofReal P * (ENNReal.ofReal ((2 * mV + 6 * mS) / n) * HH +
      ENNReal.ofReal N * (ENNReal.ofReal (6 * mS / n) * ns + U +
        (2 * volErr + 6 * src) / ENNReal.ofReal n)) := by
  set a := ENNReal.ofReal P
  set ν := ENNReal.ofReal n
  set N' := ENNReal.ofReal N
  set mV' := ENNReal.ofReal mV
  set mS' := ENNReal.ofReal mS
  have hswn : 0 ≤ sw := by rw [hsw]; positivity
  have e1 : ENNReal.ofReal (sw * mV) = a * ν⁻¹ * mV' := by
    rw [ENNReal.ofReal_mul hswn, hsw, ENNReal.ofReal_div_of_pos hn, div_eq_mul_inv]
  have e2 : ENNReal.ofReal (sw * N) = a * ν⁻¹ * N' := by
    rw [ENNReal.ofReal_mul hswn, hsw, ENNReal.ofReal_div_of_pos hn, div_eq_mul_inv]
  have e3 : ENNReal.ofReal (6 * sw * mS) = 6 * (a * ν⁻¹ * mS') := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, hsw, ENNReal.ofReal_div_of_pos hn, div_eq_mul_inv]
    ring
  have e4 : ENNReal.ofReal (6 * sw * N) = 6 * (a * ν⁻¹ * N') := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat, hsw, ENNReal.ofReal_div_of_pos hn, div_eq_mul_inv]
    ring
  have e5 : ENNReal.ofReal (P * N) = a * N' := ENNReal.ofReal_mul hP.le
  have e6 : ENNReal.ofReal ((2 * mV + 6 * mS) / n) = (2 * mV' + 6 * mS') * ν⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos hn, div_eq_mul_inv,
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat]
  have e7 : ENNReal.ofReal (6 * mS / n) = 6 * mS' * ν⁻¹ := by
    rw [ENNReal.ofReal_div_of_pos hn, div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_ofNat]
  rw [e1, e2] at hvol
  rw [e3] at hS₁
  rw [e4] at hS₂
  rw [e5] at hS₃
  rw [e6, e7, div_eq_mul_inv]
  calc 2 * vol + S ≤ 2 * (a * ν⁻¹ * mV' * HH + a * ν⁻¹ * N' * volErr) +
        (6 * (a * ν⁻¹ * mS') * (HH + N' * ns) + 6 * (a * ν⁻¹ * N') * src + a * N' * U) := by
        gcongr
        calc S ≤ S₁ + S₂ + S₃ := hS
          _ ≤ _ := by
            gcongr
            calc S₁ ≤ 6 * (a * ν⁻¹ * mS') * (HH + exc) := hS₁
              _ ≤ _ := by gcongr
    _ = a * ((2 * mV' + 6 * mS') * ν⁻¹ * HH +
          N' * (6 * mS' * ν⁻¹ * ns + U + (2 * volErr + 6 * src) * ν⁻¹)) := by ring

/-- The damped pointwise step: with `k = χ³ H / N`, `N = G³ χ⁴`, the right derivative
`k' = (H' - H P (3 g + 1)) χ³ / N` is at most `P χ³ R` once the generator bound holds and the
damping `3 g + 1` dominates `c`. -/
theorem damped_pointwise {P N χ H H' c gR k' : ℝ} {R : ℝ≥0∞} (hP : 0 < P) (hN : 0 < N)
    (hχ : 0 < χ) (hH : 0 ≤ H) (hc : 0 ≤ c)
    (hk' : k' = (H' - H * P * (3 * gR + 1)) * χ ^ 3 / N)
    (hH' : ENNReal.ofReal H' ≤ ENNReal.ofReal P * (ENNReal.ofReal (c * H) + ENNReal.ofReal N * R))
    (hdamp : c ≤ 3 * gR + 1) :
    ENNReal.ofReal k' ≤ ENNReal.ofReal P * (ENNReal.ofReal (χ ^ 3) * R) := by
  rcases eq_or_ne R ⊤ with hR | hR
  · rw [hR, ENNReal.mul_top (ENNReal.ofReal_pos.2 (by positivity)).ne',
      ENNReal.mul_top (ENNReal.ofReal_pos.2 hP).ne']
    exact le_top
  · set r := R.toReal
    have hr : R = ENNReal.ofReal r := (ENNReal.ofReal_toReal hR).symm
    have hr0 : 0 ≤ r := ENNReal.toReal_nonneg
    rw [hr, ← ENNReal.ofReal_mul hN.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul hP.le] at hH'
    have hH'' : H' ≤ P * (c * H + N * r) :=
      (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 hH'
    rw [hr, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul hP.le]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [hk', div_le_iff₀ hN]
    have hχ3 : 0 < χ ^ 3 := by positivity
    have h1 : H' - H * P * (3 * gR + 1) ≤ P * N * r := by nlinarith [mul_nonneg hH hP.le]
    nlinarith

end Auxiliary427

end Z6
