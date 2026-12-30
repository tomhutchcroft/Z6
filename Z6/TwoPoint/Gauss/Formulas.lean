module

public import Z6.TwoPoint.Gauss.Basic

/-!
# The profile as a mixture of heat multipliers
Source: `tp:gauss`, `eq:tp-g4`.
-/

public section
open MeasureTheory Filter Set
open scoped Topology RealInnerProductSpace

namespace Z6.TwoPoint.Gauss

theorem integral_pow_exp (m : ℕ) {c : ℝ} (hc : 0 < c) :
    ∫ s in Ioi (0 : ℝ), s ^ m * Real.exp (-(c * s)) = m.factorial / c ^ (m + 1) := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (m : ℝ) + 1) (r := c) (by positivity) hc
  rw [Real.Gamma_nat_eq_factorial] at h
  have e : (m : ℝ) + 1 = ((m + 1 : ℕ) : ℝ) := by push_cast; ring
  simp only [add_sub_cancel_right, Real.rpow_natCast] at h
  rw [h, e, Real.rpow_natCast, one_div, inv_pow]
  ring

theorem integrableOn_pow_exp (m : ℕ) {c : ℝ} (hc : 0 < c) :
    IntegrableOn (fun s : ℝ => s ^ m * Real.exp (-(c * s))) (Ioi 0) := by
  by_contra h
  have h1 := integral_pow_exp m hc
  rw [integral_undef h] at h1
  have : 0 < (m.factorial : ℝ) / c ^ (m + 1) := by positivity
  linarith

/-- The joint integrand in heat time and frequency. -/
noncomputable def mix (m : ℕ) (e : ℝ) (y : Vec) (s : ℝ) (u : Vec) : ℂ :=
  wavePhase y u * ((s ^ m * Real.exp (-s) * Real.exp (-((s + e) / 12) * ‖u‖ ^ 2) : ℝ) : ℂ)

theorem continuous_mix (m : ℕ) (e : ℝ) (y : Vec) :
    Continuous (Function.uncurry (mix m e y)) := by
  have := (continuous_wavePhase y).comp (continuous_snd (X := ℝ))
  unfold Function.uncurry mix
  exact this.mul (by fun_prop)

theorem norm_mix (m : ℕ) (e : ℝ) (y : Vec) {s : ℝ} (hs : 0 < s) (u : Vec) :
    ‖mix m e y s u‖ = s ^ m * Real.exp (-s) * Real.exp (-((s + e) / 12) * ‖u‖ ^ 2) := by
  rw [mix, norm_mul, norm_wavePhase, one_mul, Complex.norm_real,
    Real.norm_of_nonneg (by positivity)]

theorem integral_mix (m : ℕ) {e : ℝ} (he : 0 ≤ e) (y : Vec) {s : ℝ} (hs : 0 < s) :
    ∫ u, mix m e y s u =
      (((2 * Real.pi) ^ 6 * (s ^ m * Real.exp (-s) * heat (s + e) ‖y‖) : ℝ) : ℂ) := by
  have h := inv_heat (s := s + e) (by positivity) y
  have e1 : ∀ u, mix m e y s u = ((s ^ m * Real.exp (-s) : ℝ) : ℂ) *
      (wavePhase y u * ((Real.exp (-((s + e) / 12) * ‖u‖ ^ 2) : ℝ) : ℂ)) := fun u => by
    rw [mix]; push_cast; ring
  simp_rw [e1]
  rw [integral_const_mul, h]
  push_cast
  ring

theorem integrable_mix (m : ℕ) {e : ℝ} (he : 0 ≤ e) (y : Vec)
    (hi : IntegrableOn (fun s : ℝ => s ^ m * Real.exp (-s) * (Real.pi / ((s + e) / 12)) ^ 3)
      (Ioi 0)) :
    Integrable (Function.uncurry (mix m e y)) ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  rw [integrable_prod_iff (continuous_mix m e y).aestronglyMeasurable]
  have hmem := ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0 : ℝ)))
  constructor
  · filter_upwards [hmem] with s hs
    have hs' : 0 < s := hs
    refine (integrable_norm_iff ?_).mp ?_
    · exact ((continuous_mix m e y).comp (Continuous.prodMk_right s)).aestronglyMeasurable
    · simp only [Function.uncurry]
      simp_rw [norm_mix m e y hs']
      exact (integrable_exp_sq (by positivity)).const_mul _
  · refine hi.congr ?_
    filter_upwards [hmem] with s hs
    have hs' : 0 < s := hs
    simp only [Function.uncurry]
    simp_rw [norm_mix m e y hs']
    rw [integral_const_mul, integral_exp_sq (by positivity)]

/-- Source: `tp:gauss`. Tonelli for the profile. -/
theorem swap_mix (m : ℕ) {e : ℝ} (he : 0 ≤ e) (y : Vec)
    (hi : IntegrableOn (fun s : ℝ => s ^ m * Real.exp (-s) * (Real.pi / ((s + e) / 12)) ^ 3)
      (Ioi 0)) :
    ∫ u : Vec, wavePhase y u * ((Real.exp (-(e / 12) * ‖u‖ ^ 2) *
        (m.factorial * profilePsi u ^ (m + 1)) : ℝ) : ℂ) =
      (((2 * Real.pi) ^ 6 *
        ∫ s in Ioi (0 : ℝ), s ^ m * Real.exp (-s) * heat (s + e) ‖y‖ : ℝ) : ℂ) := by
  have h := integral_integral_swap (integrable_mix m he y hi)
  have hl : ∫ s in Ioi (0 : ℝ), ∫ u, mix m e y s u =
      (((2 * Real.pi) ^ 6 *
        ∫ s in Ioi (0 : ℝ), s ^ m * Real.exp (-s) * heat (s + e) ‖y‖ : ℝ) : ℂ) := by
    rw [← integral_const_mul, ← integral_complex_ofReal]
    exact setIntegral_congr_fun measurableSet_Ioi fun s hs => integral_mix m he y hs
  rw [← hl, h]
  refine integral_congr_ae (ae_of_all _ fun u => ?_)
  have hc : 0 < 1 + ‖u‖ ^ 2 / 12 := by positivity
  have e1 : ∀ s : ℝ, mix m e y s u = wavePhase y u *
      ((Real.exp (-(e / 12) * ‖u‖ ^ 2) *
        (s ^ m * Real.exp (-((1 + ‖u‖ ^ 2 / 12) * s))) : ℝ) : ℂ) := by
    intro s
    rw [mix]
    congr 2
    rw [mul_assoc, ← Real.exp_add, mul_left_comm, ← Real.exp_add]
    congr 2
    ring
  simp only [e1]
  rw [integral_const_mul, integral_complex_ofReal, integral_const_mul, integral_pow_exp m hc,
    profilePsi, one_div_pow, mul_one_div]

theorem invG_two {d : ℝ} (hd : 0 < d) (y : Vec) : invG d 2 y = (smoothKernelH d ‖y‖ : ℂ) := by
  have he : 0 < 6 * d ^ 2 := by positivity
  have h := swap_mix 1 he.le y (by
    refine Integrable.mono' (((integrableOn_pow_exp 1 one_pos).mul_const
      ((Real.pi / (6 * d ^ 2 / 12)) ^ 3))) ?_ ?_
    · refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine ContinuousOn.mul (by fun_prop) ((continuousOn_const.div (by fun_prop) ?_).pow 3)
      intro s hs
      have : 0 < s := hs
      positivity
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
      have hs' : 0 < s := hs
      rw [Real.norm_of_nonneg (by positivity), one_mul]
      have hp := Real.pi_pos
      gcongr
      linarith)
  have e : ∀ u : Vec, wavePhase y u * ((Real.exp (-(d^2) * ‖u‖^2 / 2) * profilePsi u ^ 2 : ℝ) : ℂ) =
      wavePhase y u * ((Real.exp (-(6 * d ^ 2 / 12) * ‖u‖ ^ 2) *
        ((1 : ℕ).factorial * profilePsi u ^ (1 + 1)) : ℝ) : ℂ) := fun u => by
    have : -(d^2) * ‖u‖^2 / 2 = -(6 * d ^ 2 / 12) * ‖u‖ ^ 2 := by ring
    rw [this]; simp
  rw [invG]
  simp_rw [e]
  rw [h, smoothKernelH]
  have hp : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast (by positivity : (2 * Real.pi : ℝ) ≠ 0)
  rw [Complex.ofReal_mul, Complex.ofReal_pow, mul_div_cancel_left₀ _ (pow_ne_zero 6 hp)]
  simp

/-- Source: `eq:tp-g4`, first part. -/
theorem integral_psi_four :
    (∫ u : Vec, profilePsi u ^ 4) / (2 * Real.pi)^6 = continuumC4 := by
  have hp := Real.pi_pos
  have h := swap_mix 3 le_rfl (0 : Vec) (by
    refine ((integrableOn_pow_exp 0 one_pos).mul_const ((12 * Real.pi) ^ 3)).congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
    have hs' : 0 < s := hs
    rw [one_mul]
    field_simp
    ring)
  have e : ∀ u : Vec, wavePhase 0 u * ((Real.exp (-((0 : ℝ) / 12) * ‖u‖ ^ 2) *
      ((3 : ℕ).factorial * profilePsi u ^ (3 + 1)) : ℝ) : ℂ) =
      ((6 * profilePsi u ^ 4 : ℝ) : ℂ) := fun u => by
    simp [wavePhase, Nat.factorial]
  simp_rw [e] at h
  rw [integral_complex_ofReal, Complex.ofReal_inj, integral_const_mul] at h
  have h2 : ∫ s in Ioi (0 : ℝ), s ^ 3 * Real.exp (-s) * heat (s + 0) ‖(0 : Vec)‖ =
      27 / Real.pi ^ 3 := by
    have h3 := integral_pow_exp 0 one_pos
    simp only [pow_zero, one_mul, Nat.factorial, Nat.cast_one, zero_add, pow_one, div_one] at h3
    calc _ = ∫ s in Ioi (0 : ℝ), (27 / Real.pi ^ 3) * Real.exp (-s) := by
          refine setIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
          have hs' : 0 < s := hs
          simp only [heat, norm_zero, add_zero]
          have : -3 * (0 : ℝ) ^ 2 / s = 0 := by simp
          rw [this, Real.exp_zero]
          field_simp
          ring
      _ = _ := by rw [integral_const_mul, h3, mul_one]
  rw [h2] at h
  rw [continuumC4, div_eq_iff (by positivity)]
  have h4 : ∫ u : Vec, profilePsi u ^ 4 = (2 * Real.pi) ^ 6 * (27 / Real.pi ^ 3) / 6 := by
    linarith
  rw [h4]
  field_simp
  ring

/-- The scale invariant error integrand. -/
noncomputable def errPhi (r : ℝ) : ℝ := (1 - Real.exp (-(r ^ 2) / 2)) ^ 2 * (1 / r ^ 2) ^ 4

theorem errPhi_nonneg (r : ℝ) : 0 ≤ errPhi r := by unfold errPhi; positivity

theorem measurable_errPhi : Measurable errPhi := by unfold errPhi; fun_prop

theorem integrable_errPhi : Integrable fun u : Vec => errPhi ‖u‖ := by
  rw [integrable_fun_norm_addHaar, finrank_vec]
  have hm : AEStronglyMeasurable (fun y : ℝ => y ^ (6 - 1) • errPhi y) volume :=
    ((measurable_id.pow_const 5).mul measurable_errPhi).aestronglyMeasurable
  have hu : Ioi (0 : ℝ) = Ioc 0 1 ∪ Ioi 1 := (Ioc_union_Ioi_eq_Ioi zero_le_one).symm
  have hb : ∀ r : ℝ, 0 ≤ 1 - Real.exp (-(r ^ 2) / 2) ∧ 1 - Real.exp (-(r ^ 2) / 2) ≤ 1 ∧
      1 - Real.exp (-(r ^ 2) / 2) ≤ r ^ 2 := fun r => by
    have h1 := Real.add_one_le_exp (-(r ^ 2) / 2)
    have h2 := Real.exp_pos (-(r ^ 2) / 2)
    have h3 : Real.exp (-(r ^ 2) / 2) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg r])
    refine ⟨by linarith, by linarith, by nlinarith [sq_nonneg r]⟩
  rw [hu]
  refine IntegrableOn.union ?_ ?_
  · refine Measure.integrableOn_of_bounded (M := 1) (by simp) hm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    obtain ⟨h0, h1, h2⟩ := hb r
    have hr0 := hr.1
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (by positivity) (errPhi_nonneg r)), errPhi]
    calc r ^ (6 - 1) * ((1 - Real.exp (-(r ^ 2) / 2)) ^ 2 * (1 / r ^ 2) ^ 4)
        ≤ r ^ (6 - 1) * ((r ^ 2) ^ 2 * (1 / r ^ 2) ^ 4) := by gcongr
      _ = r := by field_simp
      _ ≤ 1 := hr.2
  · refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (a := -3) (by norm_num) one_pos)
      hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with r hr
    obtain ⟨h0, h1, h2⟩ := hb r
    have hr0 : (0 : ℝ) < r := zero_lt_one.trans hr
    rw [smul_eq_mul, Real.norm_of_nonneg (mul_nonneg (by positivity) (errPhi_nonneg r)), errPhi]
    have e : r ^ (-3 : ℝ) = 1 / r ^ 3 := by
      rw [Real.rpow_neg hr0.le, one_div]; norm_cast
    rw [e]
    calc r ^ (6 - 1) * ((1 - Real.exp (-(r ^ 2) / 2)) ^ 2 * (1 / r ^ 2) ^ 4)
        ≤ r ^ (6 - 1) * (1 ^ 2 * (1 / r ^ 2) ^ 4) := by gcongr
      _ = 1 / r ^ 3 := by field_simp

/-- Source: `eq:tp-g4`, second part. -/
theorem error_psi_four :
    ∃ C : ℝ, 0 < C ∧ ∀ d ∈ Ioc (0 : ℝ) 1,
      (∫ u : Vec, (1 - Real.exp (-(d^2) * ‖u‖^2 / 2))^2 * profilePsi u ^ 4) /
        (2 * Real.pi)^6 ≤ C * d^2 := by
  set I : ℝ := ∫ u : Vec, errPhi ‖u‖
  have hI : 0 ≤ I := integral_nonneg fun u => errPhi_nonneg _
  refine ⟨12 ^ 4 * I / (2 * Real.pi) ^ 6 + 1, by positivity, fun d hd => ?_⟩
  have hd0 := hd.1
  have hs : ∫ u : Vec, errPhi ‖d • u‖ = I / d ^ 6 := by
    rw [Measure.integral_comp_smul volume (fun u : Vec => errPhi ‖u‖) d, finrank_vec,
      abs_of_pos (by positivity), smul_eq_mul]
    ring
  have hle : (∫ u : Vec, (1 - Real.exp (-(d^2) * ‖u‖^2 / 2))^2 * profilePsi u ^ 4) ≤
      ∫ u : Vec, 12 ^ 4 * d ^ 8 * errPhi ‖d • u‖ := by
    refine integral_mono_of_nonneg (ae_of_all _ fun u => ?_)
      ((integrable_errPhi.comp_smul hd0.ne').const_mul _) ?_
    · simp only [Pi.zero_apply, profilePsi]; positivity
    · have h0 : ∀ᵐ u : Vec, u ≠ 0 := by simp [ae_iff]
      filter_upwards [h0] with u hu
      have hu' : 0 < ‖u‖ := norm_pos_iff.mpr hu
      have e : ‖d • u‖ ^ 2 = d ^ 2 * ‖u‖ ^ 2 := by
        rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]
      rw [errPhi, e, profilePsi]
      have h1 : 1 / (1 + ‖u‖ ^ 2 / 12) ≤ 12 * (1 / ‖u‖ ^ 2) := by
        rw [div_le_iff₀ (by positivity)]
        field_simp
        nlinarith
      calc (1 - Real.exp (-(d^2) * ‖u‖^2 / 2))^2 * (1 / (1 + ‖u‖ ^ 2 / 12)) ^ 4
          ≤ (1 - Real.exp (-(d^2) * ‖u‖^2 / 2))^2 * (12 * (1 / ‖u‖ ^ 2)) ^ 4 := by gcongr
        _ = _ := by
          rw [neg_mul]
          field_simp
  rw [integral_const_mul, hs] at hle
  have h2 : 12 ^ 4 * d ^ 8 * (I / d ^ 6) = 12 ^ 4 * I * d ^ 2 := by field_simp
  rw [h2] at hle
  calc _ ≤ 12 ^ 4 * I * d ^ 2 / (2 * Real.pi) ^ 6 := by gcongr
    _ = 12 ^ 4 * I / (2 * Real.pi) ^ 6 * d ^ 2 := by ring
    _ ≤ _ := by nlinarith [sq_nonneg d]

end Z6.TwoPoint.Gauss
