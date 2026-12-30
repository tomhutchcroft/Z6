module

public import Mathlib
public import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap

/-! # Damped integration for the calibrated scalar slopes -/

public section

open Set
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary603

/-- A damped linear equation `e' = T (r - (1 + α) e)` with a small coefficient `α` and a small
forcing `r` along a path of positive speed `T` forgets the initial value exponentially in the
elapsed time `t b - t a`. -/
theorem barrier {a b : ℝ} (hab : a ≤ b) {t e T r α : ℝ → ℝ} {ρ : ℝ}
    (ht : ∀ x ∈ Icc a b, HasDerivAt t (T x) x) (hT : ∀ x ∈ Icc a b, 0 ≤ T x)
    (he : ∀ x ∈ Icc a b, HasDerivAt e (T x * (r x - (1 + α x) * e x)) x)
    (hr : ∀ x ∈ Icc a b, |r x| ≤ ρ) (hα : ∀ x ∈ Icc a b, |α x| ≤ 1 / 2) :
    e b ^ 2 ≤ 4 * ρ ^ 2 + e a ^ 2 * Real.exp (-(t b - t a) / 2) := by
  set Ψ : ℝ → ℝ := fun x => (e x * e x - 4 * ρ ^ 2) * Real.exp ((t x - t a) / 2) with hΨ
  have hd : ∀ x ∈ Icc a b, HasDerivAt Ψ
      (((T x * (r x - (1 + α x) * e x)) * e x + e x * (T x * (r x - (1 + α x) * e x))) *
          Real.exp ((t x - t a) / 2) +
        (e x * e x - 4 * ρ ^ 2) * (Real.exp ((t x - t a) / 2) * (T x / 2))) x := by
    intro x hx
    have h1 := ((he x hx).mul (he x hx)).sub_const (4 * ρ ^ 2)
    have h2 := (((ht x hx).sub_const (t a)).div_const 2).exp
    exact h1.mul h2
  have hanti : AntitoneOn Ψ (Icc a b) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc a b) ?_ ?_ ?_
    · intro x hx
      exact (hd x hx).continuousAt.continuousWithinAt
    · intro x hx
      exact (hd x (interior_subset hx)).differentiableAt.differentiableWithinAt
    · intro x hx
      have hx' := interior_subset hx
      rw [(hd x hx').deriv]
      have hrx := hr x hx'
      have hαx := hα x hx'
      rw [abs_le] at hrx hαx
      have hr2 : r x ^ 2 ≤ ρ ^ 2 := sq_le_sq' hrx.1 hrx.2
      have hZ : 2 * e x * (r x - (1 + α x) * e x) + (e x * e x - 4 * ρ ^ 2) / 2 ≤ 0 := by
        nlinarith [sq_nonneg (e x - 2 * r x), mul_nonneg (by linarith [hαx.1] :
          0 ≤ 2 * (1 + α x) - 1) (sq_nonneg (e x))]
      have heq : ((T x * (r x - (1 + α x) * e x)) * e x + e x * (T x * (r x - (1 + α x) * e x))) *
          Real.exp ((t x - t a) / 2) +
        (e x * e x - 4 * ρ ^ 2) * (Real.exp ((t x - t a) / 2) * (T x / 2)) =
          Real.exp ((t x - t a) / 2) * T x *
            (2 * e x * (r x - (1 + α x) * e x) + (e x * e x - 4 * ρ ^ 2) / 2) := by ring
      rw [heq]
      exact mul_nonpos_of_nonneg_of_nonpos
        (mul_nonneg (Real.exp_pos _).le (hT x hx')) hZ
  have hab' := hanti ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩ hab
  simp only [hΨ, sub_self, zero_div, Real.exp_zero, mul_one] at hab'
  have hX := Real.exp_pos ((t b - t a) / 2)
  have hinv : Real.exp (-(t b - t a) / 2) = (Real.exp ((t b - t a) / 2))⁻¹ := by
    rw [← Real.exp_neg]; congr 1; ring
  rw [hinv]
  have h3 : (e b * e b - 4 * ρ ^ 2) * Real.exp ((t b - t a) / 2) ≤ e a ^ 2 := by
    nlinarith [sq_nonneg ρ]
  have h4 : e b * e b - 4 * ρ ^ 2 ≤ e a ^ 2 * (Real.exp ((t b - t a) / 2))⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ hX]; exact h3
  nlinarith

/-- `χ` is nondecreasing on the carrier. -/
theorem chiReal_mono {L : ℕ} {a b : ℝ} (hab : a ≤ b) (hb : ENNReal.ofReal b < criticalIntensity L) :
    chiReal L a ≤ chiReal L b :=
  ENNReal.toReal_mono (susceptibility_lt_top hb).ne
    (susceptibility_mono L (Real.toNNReal_le_toNNReal hab))

/-- The time `t = log χ` is nondecreasing on the carrier. -/
theorem flowTime_mono {L : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : flowTime L a ≤ flowTime L b := by
  have ha : ENNReal.ofReal a < criticalIntensity L :=
    lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hab) hb
  exact Real.log_le_log (chiReal_pos ha) (chiReal_mono hab hb)

/-- Below `1/2` the susceptibility is at most `2`. -/
theorem chiReal_le_two {L : ℕ} (hL : 1 ≤ L) {b : ℝ} (hb : b ≤ 1 / 2) : chiReal L b ≤ 2 := by
  have h := PercLib.Percolation.Bond.chi_intensity_le (Bridge.boxKernel L) 1
    (Auxiliary269.rowSum_boxKernel_le hL) (1 / 2 : ℝ≥0) (by
      rw [show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 2⁻¹ by simp]
      simp [ENNReal.inv_lt_one]) 0
  have h2 : susceptibility L (1 / 2 : ℝ≥0) ≤ 2 := by
    rw [Bridge.susceptibility_eq_chi]
    refine h.trans ?_
    rw [show ((1 / 2 : ℝ≥0) : ℝ≥0∞) = 2⁻¹ by simp]
    simp
  have h3 : susceptibility L b.toNNReal ≤ 2 := by
    refine (susceptibility_mono L (β' := (1 / 2 : ℝ≥0)) ?_).trans h2
    rw [Real.toNNReal_le_iff_le_coe]
    simpa using hb
  have h4 := ENNReal.toReal_mono (by simp) h3
  simpa [chiReal] using h4

theorem hasDerivAt_flowTime {L : ℕ} {x : ℝ} (hx : 0 < x)
    (hc : ENNReal.ofReal x < criticalIntensity L) :
    HasDerivAt (flowTime L) (flowG L x * chiReal L x) x := by
  have hχ := (Auxiliary269.analyticOnNhd_chiReal L x ⟨hx, hc⟩).differentiableAt.hasDerivAt
  have hpos := (chiReal_pos hc).ne'
  have h := hχ.log hpos
  have hG := flowG_eq_deriv L hx
  have h' : HasDerivAt (flowTime L) (deriv (chiReal L) x / chiReal L x) x := h
  refine h'.congr_deriv ?_
  rw [hG]
  field_simp

/-- Starting point: a point where the time equals a given level `s` above `log 2`. -/
theorem exists_start {L : ℕ} (hL : 1 ≤ L) {β : ℝ} (hβ : ENNReal.ofReal β < criticalIntensity L)
    {s : ℝ} (hs : Real.log 2 < s) (hβs : s ≤ flowTime L β) :
    1 / 2 ≤ β ∧ ∃ b₁ ∈ Icc (1 / 2 : ℝ) β, flowTime L b₁ = s := by
  have hhalf : 1 / 2 ≤ β := by
    by_contra h
    have h := not_le.1 h
    have h1 := chiReal_le_two hL h.le
    have h2 : flowTime L β ≤ Real.log 2 :=
      Real.log_le_log (chiReal_pos hβ) h1
    linarith
  refine ⟨hhalf, ?_⟩
  have hcont : ContinuousOn (flowTime L) (Icc (1 / 2 : ℝ) β) := by
    intro x hx
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hx.2) hβ
    exact (hasDerivAt_flowTime (by linarith [hx.1]) hxc).continuousAt.continuousWithinAt
  have hlow : flowTime L (1 / 2) ≤ Real.log 2 := by
    have hhc : ENNReal.ofReal (1 / 2 : ℝ) < criticalIntensity L :=
      lt_of_le_of_lt (ENNReal.ofReal_le_ofReal hhalf) hβ
    exact Real.log_le_log (chiReal_pos hhc) (chiReal_le_two hL le_rfl)
  obtain ⟨b, hb, hbs⟩ := intermediate_value_Icc hhalf hcont ⟨hlow.trans hs.le, hβs⟩
  exact ⟨b, hb, hbs⟩

/-- The scalar equations transfer the forcing calibration to the slope residuals (algebra). -/
theorem residual_bound {g v u lam FV FS dV dU dl ε : ℝ} (hlam : 0 < lam)
    (hdV : dV + (1 + g + v / 3) * v = FV - 3 * g)
    (hdU : dU + (1 + g + u) * u = FS - 2 * g)
    (hdl : dl = (2 * v - 3 * u) * lam)
    (hF : |g + 3 * lam| + |FV + 15 * lam| + |FS + 13 / 2 * lam| ≤ ε * lam) :
    |(dV + 6 * dl) + (1 + (g + v / 3)) * (v + 6 * lam)| +
      |(dU + (1 / 2) * dl) + (1 + (g + u)) * (u + lam / 2)| ≤
      5 * (ε * lam) + 20 * ((|g| + |v| + |u|) * lam) := by
  have e1 : (dV + 6 * dl) + (1 + (g + v / 3)) * (v + 6 * lam) =
      (FV + 15 * lam) - 3 * (g + 3 * lam) + lam * (6 * (g + v / 3) + 12 * v - 18 * u) := by
    linear_combination hdV + 6 * hdl
  have e2 : (dU + (1 / 2) * dl) + (1 + (g + u)) * (u + lam / 2) =
      (FS + 13 / 2 * lam) - 2 * (g + 3 * lam) + lam * ((g + u) / 2 + v - 3 / 2 * u) := by
    linear_combination hdU + (1 / 2) * hdl
  have b1 : |6 * (g + v / 3) + 12 * v - 18 * u| ≤ 18 * (|g| + |v| + |u|) := by
    rw [abs_le]
    constructor <;> cases abs_cases g <;> cases abs_cases v <;> cases abs_cases u <;> linarith
  have b2 : |(g + u) / 2 + v - 3 / 2 * u| ≤ 2 * (|g| + |v| + |u|) := by
    rw [abs_le]
    constructor <;> cases abs_cases g <;> cases abs_cases v <;> cases abs_cases u <;> linarith
  have c1 : |lam * (6 * (g + v / 3) + 12 * v - 18 * u)| ≤ 18 * ((|g| + |v| + |u|) * lam) := by
    rw [abs_mul, abs_of_pos hlam]
    nlinarith
  have c2 : |lam * ((g + u) / 2 + v - 3 / 2 * u)| ≤ 2 * ((|g| + |v| + |u|) * lam) := by
    rw [abs_mul, abs_of_pos hlam]
    nlinarith
  rw [e1, e2]
  have t1 := abs_add_three (FV + 15 * lam) (-(3 * (g + 3 * lam)))
    (lam * (6 * (g + v / 3) + 12 * v - 18 * u))
  have t2 := abs_add_three (FS + 13 / 2 * lam) (-(2 * (g + 3 * lam)))
    (lam * ((g + u) / 2 + v - 3 / 2 * u))
  rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at t1
  rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at t2
  have s1 : (FV + 15 * lam) - 3 * (g + 3 * lam) + lam * (6 * (g + v / 3) + 12 * v - 18 * u) =
      (FV + 15 * lam) + -(3 * (g + 3 * lam)) + lam * (6 * (g + v / 3) + 12 * v - 18 * u) := by ring
  have s2 : (FS + 13 / 2 * lam) - 2 * (g + 3 * lam) + lam * ((g + u) / 2 + v - 3 / 2 * u) =
      (FS + 13 / 2 * lam) + -(2 * (g + 3 * lam)) + lam * ((g + u) / 2 + v - 3 / 2 * u) := by ring
  rw [s1, s2]
  have hg0 := abs_nonneg (g + 3 * lam)
  have hε : 0 ≤ ε * lam := le_trans (by positivity) hF
  nlinarith [abs_nonneg (FV + 15 * lam), abs_nonneg (FS + 13 / 2 * lam)]

/-- From the slope-error bounds to the calibrated ratios (algebra). -/
theorem final_bound {g v u lam dl ε γ : ℝ} (hlam : 0 < lam)
    (hdl : dl = (2 * v - 3 * u) * lam)
    (hg : |g + 3 * lam| ≤ ε * lam) (hV : |v + 6 * lam| ≤ γ * lam) (hS : |u + lam / 2| ≤ γ * lam) :
    |g / lam + 3| + |v / lam + 6| + |u / lam + 1 / 2| + |dl / lam ^ 2 + 21 / 2| ≤ ε + 7 * γ := by
  have r1 : ∀ x c b : ℝ, |x + c * lam| ≤ b * lam → |x / lam + c| ≤ b := by
    intro x c b h
    have : x / lam + c = (x + c * lam) / lam := by field_simp
    rw [this, abs_div, abs_of_pos hlam, div_le_iff₀ hlam]
    exact h
  have h1 := r1 g 3 ε hg
  have h2 := r1 v 6 γ hV
  have h3 : |u / lam + 1 / 2| ≤ γ := r1 u (1 / 2) γ (by
    have : u + 1 / 2 * lam = u + lam / 2 := by ring
    rw [this]; exact hS)
  have h4 : |dl / lam ^ 2 + 21 / 2| ≤ 2 * γ + 3 * γ := by
    have : dl / lam ^ 2 + 21 / 2 = 2 * (v / lam + 6) - 3 * (u / lam + 1 / 2) := by
      rw [hdl]; field_simp; ring
    rw [this]
    calc |2 * (v / lam + 6) - 3 * (u / lam + 1 / 2)|
        ≤ |2 * (v / lam + 6)| + |3 * (u / lam + 1 / 2)| := abs_sub _ _
      _ = 2 * |v / lam + 6| + 3 * |u / lam + 1 / 2| := by
          rw [abs_mul, abs_mul]; norm_num
      _ ≤ 2 * γ + 3 * γ := by gcongr
  linarith

theorem timeDeriv_add_mul {L : ℕ} {f g : ℝ → ℝ} {x : ℝ}
    (hf : DifferentiableWithinAt ℝ f (Ici 0) x) (hg : DifferentiableWithinAt ℝ g (Ici 0) x)
    (c : ℝ) :
    timeDeriv L (fun b => f b + c * g b) x = timeDeriv L f x + c * timeDeriv L g x := by
  unfold timeDeriv
  rw [derivWithin_fun_add hf (hg.const_mul c), derivWithin_const_mul c hg]
  ring

theorem hasDerivAt_of_timeDeriv {L : ℕ} {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (hc : ENNReal.ofReal x < criticalIntensity L) (hG : 0 < flowG L x)
    (hf : DifferentiableWithinAt ℝ f (Ici 0) x) :
    HasDerivAt f (timeDeriv L f x * (flowG L x * chiReal L x)) x := by
  have hT : derivWithin (flowTime L) (Ici 0) x = flowG L x * chiReal L x := by
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx)]
    exact (hasDerivAt_flowTime hx hc).deriv
  have hT0 : flowG L x * chiReal L x ≠ 0 := (mul_pos hG (chiReal_pos hc)).ne'
  have hd := (hf.differentiableAt (Ici_mem_nhds hx)).hasDerivAt
  have : timeDeriv L f x * (flowG L x * chiReal L x) = deriv f x := by
    unfold timeDeriv
    rw [hT, derivWithin_of_mem_nhds (Ici_mem_nhds hx), div_mul_cancel₀ _ hT0]
  rw [this]
  exact hd

end Auxiliary603
end Z6
