module

public import Z6.TwoPoint.Tilt.Row

/-!
# The tilted row estimate at one intensity
-/

public section
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal Classical ComplexConjugate

namespace Z6.TwoPoint.Tilt

variable {L : ℕ} {β : ℝ≥0} {i : Fin 6} {ξ : ℝ}

/-- The summand for one shape: `X(-z) [(1 + z²/12) D(z) - X(z)]`. -/
@[expose] noncomputable def gs (L : ℕ) (β : ℝ≥0) (i : Fin 6) (ξ : ℝ) (z : ℂ) (A : Finset Pt) : ℂ :=
  Xz i ξ (-z) A * ((1 + z ^ 2 / 12) *
    (∑' y : Pt, (r₁ L β A y : ℂ) * Complex.exp (Complex.I * ((y i / ξ : ℝ) : ℂ) * z)) - Xz i ξ z A)

/-- The combined series, shape by shape. -/
private theorem gs_hasSum {b : ℝ} {φ : Finset Pt → ℂ}
    (h₁ : Summable (fun p => ‖cf L β φ (r₁ L β) p‖ * Real.exp (b * |tf i ξ p|)))
    (h₂ : Summable (fun p => ‖cf L β φ r₂ p‖ * Real.exp (b * |tf i ξ p|)))
    {z : ℂ} (hz : ‖z‖ ≤ b) :
    HasSum (fun A : Finset Pt => φ A * ((qw L β A : ℂ) * gs L β i ξ z A))
      ((1 + z ^ 2 / 12) *
        (∑' p, cf L β φ (r₁ L β) p * Complex.exp (Complex.I * tf i ξ p * z)) -
        ∑' p, cf L β φ r₂ p * Complex.exp (Complex.I * tf i ξ p * z)) := by
  have h := ((cf_hasSum h₁ hz).mul_left (1 + z ^ 2 / 12)).sub (cf_hasSum h₂ hz)
  convert h using 1
  ext A
  rw [r₂_sum, gs]
  ring

/-- Real frequencies: the profile bound controls the combined series. -/
private theorem gs_real (hL : 1 ≤ L) (hβ : Subcritical L β) (hG : 0 < flowG L β) (hξ : 1 ≤ ξ)
    (hm0 : (∑' x, twoPoint L β x * wt i ξ 0 x) ≤ ENNReal.ofReal (4 * chiReal L β))
    {b : ℝ} (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hm : (∑' x, twoPoint L β x * wt i ξ b x) ≤ ENNReal.ofReal (4 * chiReal L β)) {δ : ℝ}
    (hprof : ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * ξ ≤ 1 →
      volumeBiasedReal L β (fun A => ‖contactOperator L β (fourierMark θ) A -
        ((1 / (1 + (torusFreqNorm θ * ξ) ^ 2 / 12) : ℝ) : ℂ) * fourierMark θ A‖) ≤ δ)
    {x : ℝ} (hx : |x| ≤ b) {φ : Finset Pt → ℂ} (hφ : ∀ A, ‖φ A‖ ≤ 1) {S : ℂ}
    (hS : HasSum (fun A : Finset Pt => φ A * ((qw L β A : ℂ) * gs L β i ξ x A)) S) :
    ‖S‖ ≤ 2 * δ := by
  have hξ0 : 0 < ξ := zero_lt_one.trans_le hξ
  have hx1 : |x| ≤ 1 := hx.trans hb1
  have hx2 : x ^ 2 ≤ 1 := by rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) hx1
  set θ := axis i (x / (2 * Real.pi * ξ)) with hθ
  have hπ := Real.pi_gt_three
  have hτ : |x / (2 * Real.pi * ξ)| = |x| / (2 * Real.pi * ξ) := by
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi * ξ)]
  have hfreq : torusFreqNorm θ * ξ = |x| := by
    rw [hθ, axis_norm i, hτ]
    · field_simp
    · rw [hτ, div_le_iff₀ (by positivity)]
      nlinarith
  have hz : ‖(x : ℂ)‖ ≤ b := by rwa [Complex.norm_real, Real.norm_eq_abs]
  have hp := hprof θ (by rw [hfreq]; exact hx1)
  rw [hfreq, sq_abs] at hp
  set ψ : ℝ := 1 / (1 + x ^ 2 / 12) with hψ
  have hψ0 : 0 < 1 + x ^ 2 / 12 := by positivity
  have hψ1 : ψ ≤ 1 := by rw [hψ, div_le_one hψ0]; nlinarith [sq_nonneg x]
  let N : Shape → ℝ := fun A => ‖contactOperator L β (fourierMark θ) A - (ψ : ℂ) * fourierMark θ A‖
  have hcontact (A : Finset Pt) : contactOperator L β (fourierMark θ) A =
      ∑' y : Pt, (r₁ L β A y : ℂ) * Complex.exp (Complex.I * ((y i / ξ : ℝ) : ℂ) * x) :=
    contact_exp hL hβ hb hb1 hξ hm hz _
      (fun B => by rw [hθ, fourier_eq hξ0, Xz_mul]) A
  have hr (A : Finset Pt) :
      ‖∑' y : Pt, (r₁ L β A y : ℂ) * Complex.exp (Complex.I * ((y i / ξ : ℝ) : ℂ) * x)‖ ≤
        4 * Real.exp L / flowG L β := by
    have hK : 0 ≤ 4 * Real.exp L / flowG L β := by positivity
    rcases A.eq_empty_or_nonempty with rfl | ⟨u, hu⟩
    · simpa [r₁] using hK
    have h1 := row₁ (i := i) hL hβ hG le_rfl zero_le_one hξ hm0 A u hu
    have hc : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast (Finset.card_pos.2 ⟨u, hu⟩).ne'
    simp only [wt, zero_mul, Real.exp_zero, ENNReal.ofReal_one, mul_one, Finset.sum_const,
      nsmul_eq_mul] at h1
    rw [ENNReal.inv_mul_cancel hc (ENNReal.natCast_ne_top _), mul_one] at h1
    obtain ⟨h2, h3⟩ := real_of_ennreal (r₁_nonneg hG hβ A) hK h1
    refine (tsum_of_norm_bounded h2.hasSum fun y => le_of_eq ?_).trans h3
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (r₁_nonneg hG hβ A y), mul_assoc,
      ← Complex.ofReal_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  have hNM (A : Finset Pt) : N A ≤ 4 * Real.exp L / flowG L β + 1 := by
    simp only [N]
    refine (norm_sub_le _ _).trans (add_le_add (by rw [hcontact]; exact hr A) ?_)
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), hθ, fourier_eq hξ0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hψ1).trans (norm_Xz_le x A)
  obtain ⟨hs, hle⟩ := vbReal_sum hβ N (fun A => norm_nonneg _) hNM
  have hterm (A : Finset Pt) : ‖φ A * ((qw L β A : ℂ) * gs L β i ξ x A)‖ ≤
      2 * (qw L β A * N A) := by
    have h1 : gs L β i ξ x A = Xz i ξ ((-x : ℝ) : ℂ) A * (((1 + x ^ 2 / 12 : ℝ) : ℂ) *
        (contactOperator L β (fourierMark θ) A - (ψ : ℂ) * fourierMark θ A)) := by
      have h2 : ((1 + x ^ 2 / 12 : ℝ) : ℂ) * (ψ : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, hψ, mul_one_div_cancel hψ0.ne', Complex.ofReal_one]
      rw [gs, hcontact, hθ, fourier_eq hξ0, Complex.ofReal_neg]
      push_cast at h2 ⊢
      linear_combination (Xz i ξ (-(x : ℂ)) A * Xz i ξ x A) * h2
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (qw_nonneg hβ A), h1, norm_mul,
      norm_mul, Complex.norm_real, Real.norm_of_nonneg hψ0.le]
    have hq := qw_nonneg hβ A
    have hN : 0 ≤ N A := norm_nonneg _
    calc _ ≤ 1 * (qw L β A * (1 * (2 * N A))) := by
          gcongr
          · exact hφ A
          · exact norm_Xz_le (-x) A
          · linarith
      _ = _ := by ring
  rw [← hS.tsum_eq]
  calc _ ≤ ∑' A : Finset Pt, 2 * (qw L β A * N A) :=
        tsum_of_norm_bounded (hs.mul_left 2).hasSum hterm
    _ ≤ _ := by rw [tsum_mul_left]; gcongr; exact hle.trans hp

/-- Imaginary frequencies are tilts. -/
private theorem gs_tilt (hL : 1 ≤ L) (hβ : Subcritical L β) (hξ : 1 ≤ ξ) {b : ℝ} (hb : 0 ≤ b)
    (hb1 : b ≤ 1)
    (hm : (∑' x, twoPoint L β x * wt i ξ b x) ≤ ENNReal.ofReal (4 * chiReal L β))
    {v : ℝ} (hv0 : 0 ≤ v) (hv : v ≤ b) (A : Finset Pt) :
    gs L β i ξ (Complex.I * v) A = ((expMean i (v / ξ) A *
      ((1 - v ^ 2 / 12) * Drow L β i (-(v / ξ)) A - expMean i (-(v / ξ)) A) : ℝ) : ℂ) := by
  have hz : ‖Complex.I * (v : ℂ)‖ ≤ b := by
    rwa [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hv0]
  have h1 := contact_exp (i := i) hL hβ hb hb1 hξ hm hz
    (fun B => ((expMean i (-(v / ξ)) B : ℝ) : ℂ)) (fun B => by rw [expMean_eq, Xz_mul]) A
  have hreal : contactOperator L β (fun B => ((expMean i (-(v / ξ)) B : ℝ) : ℂ)) A =
      ((Drow L β i (-(v / ξ)) A : ℝ) : ℂ) := by
    have h2 (y : Pt) : (r₁ L β A y : ℂ) *
        Complex.exp (Complex.I * ((y i / ξ : ℝ) : ℂ) * (Complex.I * v)) =
        ((r₁ L β A y * Real.exp (-(y i / ξ * v)) : ℝ) : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_exp]
      congr 2
      push_cast
      linear_combination ((y i : ℂ) / ξ * v) * Complex.I_mul_I
    rw [Drow, h1]
    simp_rw [h2]
    rw [← Complex.ofReal_tsum, Complex.ofReal_re]
  have h3 : ((expMean i (v / ξ) A : ℝ) : ℂ) = Xz i ξ (-(Complex.I * v)) A := by
    have := expMean_eq (i := i) (ξ := ξ) (-v) A
    rw [neg_div, neg_neg] at this
    rw [this]
    push_cast
    rw [mul_neg]
  rw [gs, ← h1, hreal, ← h3, ← expMean_eq]
  push_cast
  have h4 : (Complex.I * (v : ℂ)) ^ 2 = -(v : ℂ) ^ 2 := by rw [mul_pow, Complex.I_sq]; ring
  rw [h4]
  ring

/-- Source: `tp:row`, at one intensity. -/
theorem row_bound (hL : 1 ≤ L) (hβ : Subcritical L β) (hG : 0 < flowG L β) (hξ : 1 ≤ ξ)
    {A₀ : ℝ} (hA : A₀ ∈ Ioc (0 : ℝ) 1) (hsum : Summable (tilted L β i (A₀ / ξ)))
    (h2 : (∑' x, tilted L β i (A₀ / ξ) x) ≤ 2) {s C : ℝ} (hs : Real.exp 50 ≤ s) (hC : 0 < C)
    (hM : 2 * (4 * (4 * Real.exp L / flowG L β)) + 4 * 1 ≤ C * s ^ (2 / 7 : ℝ))
    (hprof : ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * ξ ≤ 1 →
      volumeBiasedReal L β (fun A => ‖contactOperator L β (fourierMark θ) A -
        ((1 / (1 + (torusFreqNorm θ * ξ) ^ 2 / 12) : ℝ) : ℂ) * fourierMark θ A‖) ≤
          C / 2 * s ^ (-(45 / 100) : ℝ))
    {v : ℝ} (hv : v ∈ Icc (0 : ℝ) (A₀ * Real.exp (-100) / 4)) :
    volumeBiased L β (fun K => ENNReal.ofReal (expMean i (v / ξ) K *
      |Drow L β i (-(v / ξ)) K - (1 - v ^ 2 / 12)⁻¹ * expMean i (-(v / ξ)) K|)) ≤
        ENNReal.ofReal (6 * C * s ^ (-(40 / 100) : ℝ)) := by
  have hξ0 : 0 < ξ := zero_lt_one.trans_le hξ
  have hs0 : 0 < s := (Real.exp_pos _).trans_le hs
  set b := A₀ / 4 with hbdef
  have hb : 0 < b := by have := hA.1; positivity
  have hb1 : b ≤ 1 := by have := hA.2; linarith
  have hbA : b ≤ A₀ := by have := hA.1; linarith
  have hm := abs_mass (b := b) hβ hbA hsum h2
  have hm0 := abs_mass (b := 0) hβ hA.1.le hsum h2
  have he1 : Real.exp (-100) ≤ 1 := Real.exp_le_one_iff.2 (by norm_num)
  have hvb' : v ≤ b * Real.exp (-100) := by rw [hbdef]; linarith [hv.2]
  have hvb : v ≤ b := hvb'.trans (mul_le_of_le_one_right hb.le he1)
  have hv1 : v ^ 2 ≤ 1 := pow_le_one₀ hv.1 (hvb.trans hb1)
  let z : ℂ := Complex.I * v
  have hz : ‖z‖ ≤ b * Real.exp (-100) := by
    rwa [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_of_nonneg hv.1]
  have hzb : ‖z‖ ≤ b := hz.trans (mul_le_of_le_one_right hb.le he1)
  -- the unimodular test
  let φ : Finset Pt → ℂ := fun A => conj (gs L β i ξ z A) / ‖gs L β i ξ z A‖
  have hφ (A : Finset Pt) : ‖φ A‖ ≤ 1 := by
    simp only [φ]
    rw [norm_div, RCLike.norm_conj, Complex.norm_real, norm_norm]
    exact div_self_le_one _
  have hφg (A : Finset Pt) : φ A * gs L β i ξ z A = (‖gs L β i ξ z A‖ : ℂ) := by
    simp only [φ]
    by_cases h0 : gs L β i ξ z A = 0
    · simp [h0]
    · have h1 : (‖gs L β i ξ z A‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 h0
      rw [div_mul_eq_mul_div, div_eq_iff h1, Complex.conj_mul']
      ring
  obtain ⟨hs₁, hb₁⟩ := cf_bound (i := i) (ξ := ξ) (b := b) (r := r₁ L β) hβ hφ (r₁_nonneg hG hβ)
    (by positivity) (row₁ hL hβ hG hb.le hb1 hξ hm) hm
  obtain ⟨hs₂, hb₂⟩ := cf_bound (i := i) (ξ := ξ) (b := b) (r := r₂) hβ hφ r₂_nonneg
    zero_le_one row₂ hm
  have hdisk := exp_disk_bound hs hb hb1 hC _ _ _ _ hs₁ hs₂ hb₁ hb₂ hM (fun x hx => by
    have hxb : |x| ≤ b := hx.trans (mul_le_of_le_one_right hb.le he1)
    have := gs_real hL hβ hG hξ hm0 hb.le hb1 hm hprof hxb hφ
      (gs_hasSum hs₁ hs₂ (by rwa [Complex.norm_real, Real.norm_eq_abs]))
    linarith) hz
  have hH := gs_hasSum hs₁ hs₂ hzb
  set S := (1 + z ^ 2 / 12) *
        (∑' p, cf L β φ (r₁ L β) p * Complex.exp (Complex.I * tf i ξ p * z)) -
        ∑' p, cf L β φ r₂ p * Complex.exp (Complex.I * tf i ξ p * z)
  have hterm (A : Finset Pt) : φ A * ((qw L β A : ℂ) * gs L β i ξ z A) =
      ((qw L β A * ‖gs L β i ξ z A‖ : ℝ) : ℂ) := by
    rw [mul_left_comm, hφg]; push_cast; rfl
  simp_rw [hterm] at hH
  have hreH := Complex.hasSum_re hH
  simp only [Complex.ofReal_re] at hreH
  have htot : (∑' A : Finset Pt, qw L β A * ‖gs L β i ξ z A‖) ≤
      3 * C * s ^ (-(40 / 100) : ℝ) := by
    rw [hreH.tsum_eq]
    exact (Complex.re_le_norm _).trans hdisk
  have hXnn (A : Finset Pt) : 0 ≤ expMean i (v / ξ) A :=
    div_nonneg (tsum_nonneg fun _ => (Real.exp_pos _).le) ENNReal.toReal_nonneg
  have herr (A : Finset Pt) : expMean i (v / ξ) A *
      |Drow L β i (-(v / ξ)) A - (1 - v ^ 2 / 12)⁻¹ * expMean i (-(v / ξ)) A| ≤
        2 * ‖gs L β i ξ z A‖ := by
    have hc : 0 < 1 - v ^ 2 / 12 := by linarith
    rw [gs_tilt hL hβ hξ hb.le hb1 hm hv.1 hvb A, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (hXnn A)]
    have h1 : (1 - v ^ 2 / 12) * Drow L β i (-(v / ξ)) A - expMean i (-(v / ξ)) A =
        (1 - v ^ 2 / 12) *
          (Drow L β i (-(v / ξ)) A - (1 - v ^ 2 / 12)⁻¹ * expMean i (-(v / ξ)) A) := by
      rw [mul_sub, ← mul_assoc, mul_inv_cancel₀ hc.ne', one_mul]
    rw [h1, abs_mul, abs_of_pos hc]
    have h3 : 0 ≤ expMean i (v / ξ) A *
      |Drow L β i (-(v / ξ)) A - (1 - v ^ 2 / 12)⁻¹ * expMean i (-(v / ξ)) A| :=
      mul_nonneg (hXnn A) (abs_nonneg _)
    nlinarith
  rw [vb_sum hβ]
  calc _ ≤ ∑' A : Finset Pt, ENNReal.ofReal (2 * (qw L β A * ‖gs L β i ξ z A‖)) := by
        refine tsum_le_tsum fun A => ?_
        rw [← ENNReal.ofReal_mul (qw_nonneg hβ A)]
        refine ENNReal.ofReal_le_ofReal ?_
        have := mul_le_mul_of_nonneg_left (herr A) (qw_nonneg hβ A)
        linarith
    _ = ENNReal.ofReal (2 * ∑' A : Finset Pt, qw L β A * ‖gs L β i ξ z A‖) := by
        rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
          (fun A => mul_nonneg zero_le_two (mul_nonneg (qw_nonneg hβ A) (norm_nonneg _)))
          (hreH.summable.mul_left 2)]
    _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)

end Z6.TwoPoint.Tilt
end
