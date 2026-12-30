module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Contact.Compare
public import Z6.TwoPoint.Inputs
import Z6.TwoPoint.Inputs.Clock
import Z6.TwoPoint.Inputs.Scales
import Z6.TwoPoint.Inputs.Amplitudes
import Z6.TwoPoint.Inputs.LateScales

/-!
# Late times
Scale facts and comparisons of powers of `t`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Contact

/-- Late times: subcritical, positive scales, exponential growth of the length. -/
theorem late_basic : ∀ᶠ L : ℕ in atTop, 1 ≤ L ∧ ∀ᶠ t : ℝ in atTop, 1 ≤ t ∧
    Subcritical L (intAt L t) ∧ flowTime L (intAt L t) = t ∧ 0 < intAt L t ∧
    0 < flowG L (intAt L t) ∧ Real.exp (t/4) ≤ corrLength L (intAt L t) := by
  filter_upwards [lateScales, eventually_ge_atTop 1] with L h hL
  obtain ⟨h1, -, -, -, h5, -⟩ := h
  refine ⟨hL, ?_⟩
  obtain ⟨t₀, ht₀⟩ := eventually_atTop.1 (h5.and (eventually_ge_atTop (1:ℝ)))
  have hg := Inputs.growth (L := L) (t₀ := t₀) fun t ht => (ht₀ t ht).1.2
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop t₀,
    eventually_ge_atTop (12 * (t₀ / 3 - Real.log (len L t₀)))] with t ht1 ht2 ht3
  have ht0 : 0 < t := by linarith
  have hp := intAt_pos hL ht0
  refine ⟨ht1, (h1 t ht0.le).1, (h1 t ht0.le).2, hp,
    (Inputs.flowTime_deriv hL hp (h1 t ht0.le).1).1, ?_⟩
  have h2 := hg t₀ t le_rfl ht2
  have h3 := (ht₀ t ht2).1.1
  change _ ≤ len L t
  rw [← Real.le_log_iff_exp_le h3]
  linarith

/-- Stretched exponentials beat powers. -/
theorem exp_neg_rpow_le_rpow {p a : ℝ} (hp : 0 < p) (ha : 0 < a) (q : ℝ) :
    ∀ᶠ t : ℝ in atTop, Real.exp (-a * t ^ p) ≤ t ^ (-q) := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop ha (-(q/p))).comp_tendsto (tendsto_rpow_atTop hp)
  filter_upwards [h.bound one_pos, eventually_gt_atTop 0] with t h1 ht
  simp only [Function.comp_apply, one_mul] at h1
  rw [Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_of_nonneg (by positivity),
    ← Real.rpow_mul ht.le] at h1
  refine h1.trans (le_of_eq ?_)
  congr 1; field_simp

/-- The amplitude `G` has a polynomial lower bound. -/
theorem late_G : ∀ᶠ L : ℕ in atTop, ∀ᶠ t : ℝ in atTop,
    (flowG L (intAt L t))⁻¹ ≤ t := by
  filter_upwards [Inputs.amplitudes] with L h
  obtain ⟨-, βc, -, -, cG, cV, cS, hG, -, -, -, h1, -⟩ := h
  have h2 : Tendsto (fun t : ℝ => t ^ (5/7 : ℝ)) atTop atTop := tendsto_rpow_atTop (by norm_num)
  filter_upwards [h1.eventually_const_le (half_lt_self hG), h2.eventually_ge_atTop (2/cG),
    eventually_gt_atTop 0] with t h3 h4 ht
  have h5 : 0 < t ^ (2/7 : ℝ) := by positivity
  have h6 : t ^ (5/7 : ℝ) * t ^ (2/7 : ℝ) = t := by
    rw [← Real.rpow_add ht]; norm_num
  have h7 : 1 ≤ t * flowG L (intAt L t) := by
    have a1 : 1 = 2/cG * (cG/2) := by field_simp
    rw [a1]
    calc 2/cG * (cG/2) ≤ t ^ (5/7 : ℝ) * (flowG L (intAt L t) * t ^ (2/7 : ℝ)) :=
          mul_le_mul h4 h3 (by positivity) (by positivity)
      _ = t ^ (5/7 : ℝ) * t ^ (2/7 : ℝ) * flowG L (intAt L t) := by ring
      _ = _ := by rw [h6]
  have h8 : 0 < flowG L (intAt L t) := by
    by_contra hn
    nlinarith [mul_nonneg ht.le (neg_nonneg.2 (not_lt.1 hn))]
  rw [inv_le_iff_one_le_mul₀ h8]; linarith

/-- The normalised cycle sum of order two. -/
theorem late_cycle : ∃ κ : ℝ, 0 < κ ∧ ∃ CC : ℝ, 0 < CC ∧ ∀ᶠ L : ℕ in atTop, ∀ᶠ t : ℝ in atTop,
    normalizedCycleSum L (intAt L t) 2 (markVector [0,1]) - 1 ≤ CC * t ^ (-κ) := by
  obtain ⟨L₀, hL₀, CS, CQ, CF, CC, CE, CW, Cmom, κ, hκ, hCS, h⟩ := Inputs.ledger
  refine ⟨κ, hκ, |CC| + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop L₀, late_basic, lateScales] with L hL hb hs
  filter_upwards [hb.2, Inputs.lambda_bounds hs.2.2.1, eventually_ge_atTop (entryS0 L)]
    with t h1 h2 h3
  obtain ⟨ht, hsub, hft, -⟩ := h1
  have h4 := h L hL (intAt L t) hsub (by rw [hft]; exact h3)
  have h5 : |normalizedCycleSum L (intAt L t) 2 (markVector [0,1]) - 1| ≤
      CC * flowLambda L (intAt L t) ^ κ := h4.2.2.2.2.1
  have ht0 : 0 < t := by linarith
  have h6 : 0 ≤ flowLambda L (intAt L t) := le_trans (by positivity) h2.1
  have h7 : flowLambda L (intAt L t) ^ κ ≤ t ^ (-κ) := by
    refine (Real.rpow_le_rpow h6 h2.2 hκ.le).trans (le_of_eq ?_)
    rw [one_div, Real.inv_rpow ht0.le, Real.rpow_neg ht0.le]
  refine (le_abs_self _).trans (h5.trans ?_)
  exact mul_le_mul ((le_abs_self _).trans (by linarith)) h7 (by positivity) (by positivity)

/-- Frequency input at the late times, on the ball of radius `t^(1/2000000)`. -/
theorem late_freq : ∀ᶠ L : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
    ‖form L (intAt L t) 0‖ ≤ 2 ∧
    ∀ w : Vec, ‖w‖ ≤ t ^ (1/2000000 : ℝ) →
      ‖form L (intAt L t) (tor (corrLength L (intAt L t)) w) - (profilePsi w : ℂ)^4‖ ≤
        C * t ^ (-(1/700) : ℝ) ∧
      ‖markedKernelHat L (intAt L t) (tor (corrLength L (intAt L t)) w) - (profilePsi w : ℂ)^2‖ ≤
        C * t ^ (-(1/40) : ℝ) ∧
      |phi L (intAt L t) (tor (corrLength L (intAt L t)) w) - profilePsi w| ≤
        C * t ^ (-(1/40) : ℝ) := by
  filter_upwards [profiles, late_basic] with L h hb
  obtain ⟨C, hC, h⟩ := h
  refine ⟨C, hC, ?_⟩
  have hsm : ∀ᶠ t : ℝ in atTop, C * t ^ (-(1/700) : ℝ) ≤ 1 := by
    have := (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/700)).const_mul C
    rw [mul_zero] at this
    exact this.eventually_le_const one_pos
  filter_upwards [h, hb.2, hsm] with t h1 h2 h3
  obtain ⟨ht, hsub, hft, -, -, hexp⟩ := h2
  have h4 := h1.2.2
  simp only [len] at h4
  have hξ : 0 < corrLength L (intAt L t) := (Real.exp_pos _).trans_le hexp
  have key : ∀ w : Vec, ‖w‖ ≤ t ^ (1/2000000 : ℝ) →
      torusFreqNorm (tor (corrLength L (intAt L t)) w) * corrLength L (intAt L t) = ‖w‖ := by
    intro w hw
    refine torusFreqNorm_tor hξ w (hw.trans ?_)
    have a1 : t ^ (1/2000000 : ℝ) ≤ t := by
      conv_rhs => rw [← Real.rpow_one t]
      exact Real.rpow_le_rpow_of_exponent_le ht (by norm_num)
    have a2 := Real.add_one_le_exp (t/4)
    have a3 := Real.pi_gt_three
    -- `π exp(t/4) ≥ t` from `exp x ≥ e x`
    have a4 : t/4 * 2 ≤ Real.exp (t/4) := by
      have b1 := Real.add_one_le_exp (t/4 - 1)
      have b2 : Real.exp (t/4) = Real.exp (t/4 - 1) * Real.exp 1 := by
        rw [← Real.exp_add]; ring_nf
      have b3 := Real.exp_one_gt_d9
      rw [b2]
      nlinarith [Real.exp_pos (t/4 - 1)]
    nlinarith
  have hprof : ∀ w : Vec, ‖w‖ ≤ t ^ (1/2000000 : ℝ) →
      profileAt L (intAt L t) (tor (corrLength L (intAt L t)) w) = profilePsi w := by
    intro w hw
    rw [profileAt, key w hw, profilePsi]
  have hball : ∀ w : Vec, ‖w‖ ≤ t ^ (1/2000000 : ℝ) → _ := fun w hw =>
    h4 (tor (corrLength L (intAt L t)) w) (by rw [key w hw]; exact hw)
  have hmain : ∀ w : Vec, ‖w‖ ≤ t ^ (1/2000000 : ℝ) →
      ‖form L (intAt L t) (tor (corrLength L (intAt L t)) w) - (profilePsi w : ℂ)^4‖ ≤
        C * t ^ (-(1/700) : ℝ) ∧
      ‖markedKernelHat L (intAt L t) (tor (corrLength L (intAt L t)) w) - (profilePsi w : ℂ)^2‖ ≤
        C * t ^ (-(1/40) : ℝ) ∧
      |phi L (intAt L t) (tor (corrLength L (intAt L t)) w) - profilePsi w| ≤
        C * t ^ (-(1/40) : ℝ) := by
    intro w hw
    have := hball w hw
    rw [hprof w hw] at this
    obtain ⟨a1, a2, -⟩ := this
    exact ⟨a2, le_trans (le_add_of_nonneg_left (abs_nonneg _)) a1,
      le_trans (le_add_of_nonneg_right (norm_nonneg _)) a1⟩
  refine ⟨?_, hmain⟩
  have h0 := (hmain 0 (by rw [norm_zero]; positivity)).1
  have e0 : tor (corrLength L (intAt L t)) 0 = 0 := by
    funext i; simp [tor]
  have e1 : profilePsi 0 = 1 := by simp [profilePsi]
  rw [e0, e1] at h0
  have := norm_le_norm_add_norm_sub' (form L (intAt L t) 0) (((1:ℝ) : ℂ)^4)
  have h1' : ‖(((1:ℝ) : ℂ)^4)‖ = 1 := by simp
  linarith

end Z6.TwoPoint.Contact
end
