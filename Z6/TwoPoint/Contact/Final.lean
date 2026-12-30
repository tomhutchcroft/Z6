module

public import Z6.TwoPoint.Contact.Upper
public import Z6.TwoPoint.Contact.Powers

/-!
# Assembly of the smoothing bounds
Source: `tp:smooth`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Contact

/-- Source: `tp:smooth`, first display. -/
theorem smooth_first : ∀ᶠ L : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ α ∈ Ioo (0 : ℝ) (1/10000000),
    ∀ᶠ t : ℝ in atTop, ∀ x, |gaussSmoothing L (intAt L t) (t ^ (-α)) x -
      smoothKernelH (t ^ (-α)) (rad x / len L t)| ≤ C / (t ^ (-α))^6 * t ^ (-(1/40) : ℝ) := by
  obtain ⟨C2, hC2, htail⟩ := gm_tail
  filter_upwards [late_basic, late_freq] with L hb hf
  obtain ⟨C3, hC3, hf⟩ := hf
  refine ⟨2 * C3 + 2 * C2, by positivity, fun α hα => ?_⟩
  have e1 := exp_neg_rpow_le_rpow (p := 1/2000000) (a := 1/4) (by norm_num) (by norm_num) (1/40)
  filter_upwards [hb.2, hf, e1] with t hb hf e1 x
  obtain ⟨ht, hsub, -, -, -, hξ⟩ := hb
  have ht0 : 0 < t := by linarith
  have hd : t ^ (-α) ∈ Ioc (0:ℝ) 1 :=
    ⟨by positivity, Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith [hα.1])⟩
  have h1 := gaussSmoothing_compare hsub ((Real.exp_pos _).trans_le hξ) (R := t ^ (1/2000000 : ℝ))
    (ε := C3 * t ^ (-(1/40) : ℝ)) hd.1 (by positivity) (fun w hw => (hf.2 w hw).2.2) x
  have h2 := htail _ hd _ (Real.one_le_rpow ht (by norm_num : (0:ℝ) ≤ 1/2000000))
  have c2 := tail_power ht hα.2 (1/40) e1
  have h0 := gauss_zero_le hd.1
  have hd0 := hd.1
  change |_ - smoothKernelH _ (rad x / corrLength L (intAt L t))| ≤ _
  generalize t ^ (-α) = d at *
  have h3 := h2.trans (mul_le_mul_of_nonneg_left c2 (show 0 ≤ C2 / d^6 by positivity))
  have h4 := mul_le_mul_of_nonneg_left h0
    (show 0 ≤ 2 * (C3 * t ^ (-(1/40) : ℝ)) by positivity)
  refine h1.trans ((add_le_add h4 (mul_le_mul_of_nonneg_left h3 zero_le_two)).trans (le_of_eq ?_))
  ring

/-- Source: `tp:smooth`, the upper bound `eq:tp-sup`. -/
theorem smooth_second :
    EventuallyThin fun L α C t => ∀ x, 3 * Real.sqrt 6 * L < rad x → ∀ D : ℝ, 0 < D →
        (∀ u, rad x / 3 ≤ rad u → scaledMu L (intAt L t) u ≤ D) →
        scaledSigma L (intAt L t) x ≤ gaussSmoothing L (intAt L t) (t ^ (-α)) x +
          C * t^(-(α/16)) * (1+D) := by
  filter_upwards [contactSquare_proof, late_basic, late_G, profiles, smallSide]
    with L hs hb hG hp hsm
  obtain ⟨hL, hb⟩ := hb
  obtain ⟨a1, ha1, hs⟩ := hs
  obtain ⟨Q, hQ, hp⟩ := hp
  obtain ⟨a2, ha2, hsm⟩ := hsm
  refine ⟨min (1/10000000) (min a1 a2), by positivity, fun α hα => ?_⟩
  have hα0 := hα.1
  have hα1 : α < 1/10000000 := hα.2.trans_le (min_le_left _ _)
  have hαa : α < min a1 a2 := hα.2.trans_le (min_le_right _ _)
  obtain ⟨S, hS, hs⟩ := hs α ⟨hα0, hαa.trans_le (min_le_left _ _)⟩
  obtain ⟨P, hP, hsm⟩ := hsm α ⟨hα0, hαa.trans_le (min_le_right _ _)⟩
  refine ⟨Real.sqrt S * Real.sqrt Q + 2 + 2 * (P + (1 + Q) * P ^ (1/4 : ℝ)), by positivity, ?_⟩
  filter_upwards [hs, hb, hG, hp, hsm] with t hs hb hGt hp hsm x hx D hD hm
  obtain ⟨ht, hsub, -, hβ, hG, hξ⟩ := hb
  have ht0 : 0 < t := by linarith
  have hξ0 : 0 < corrLength L (intAt L t) := (Real.exp_pos _).trans_le hξ
  have hd0 : 0 < t ^ (-α) := by positivity
  obtain ⟨p1, -, p3, -, p5⟩ := hsm
  have hh0 : 0 < (t ^ (-α)) ^ (1/4 : ℝ) := by positivity
  have hj := ((joinLaw L hL (intAt L t) hβ hsub).2.2.2 x).2.1
  have h1 := scaledSigma_le_gaussSmoothing hL hsub hξ0 hG hd0 hh0 (by positivity) hQ.le hs hp.1 x hj
  have h2 := p5 x
  have hB : 0 ≤ Q * (1 + Real.log t)^2 := by positivity
  have h3 := rare_le hL hsub hξ0 hG hB (δ := P / t^20) (by positivity) hD p1 p3 hp.2.1 hx hm
  have h4 := rare_power ht hα0 hα1 hP hQ hD hGt
  have hr : 0 < rad x := lt_of_le_of_lt (by positivity) hx
  have h5 : scaledMu L (intAt L t) x ≤ D := hm x (by linarith)
  have h6 := cut_power ht hα0
  simp only [len] at h2
  rw [quarter_power ht] at h2
  have h7 : Real.sqrt (S * (t ^ (-α))^2) * Real.sqrt Q / ((t ^ (-α)) ^ (1/4 : ℝ))^2 =
      Real.sqrt S * Real.sqrt Q * (t ^ (-α) / ((t ^ (-α)) ^ (1/4 : ℝ))^2) := by
    rw [Real.sqrt_mul hS.le, Real.sqrt_sq hd0.le]; ring
  rw [h7] at h1
  have hSQ : 0 ≤ Real.sqrt S * Real.sqrt Q := by positivity
  have T0 : 0 < t ^ (-(α/16)) := by positivity
  have h8 := mul_le_mul_of_nonneg_left h6 hSQ
  have h9 : Real.sqrt S * Real.sqrt Q * t ^ (-(α/16)) ≤
      Real.sqrt S * Real.sqrt Q * t ^ (-(α/16)) * (1 + D) :=
    le_mul_of_one_le_right (by positivity) (by linarith)
  have h10 : 2 * t ^ (-(α/16)) * scaledMu L (intAt L t) x ≤ 2 * t ^ (-(α/16)) * (1 + D) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have h11 := h3.trans h4
  have h12 := h1.trans (add_le_add_right h2 _)
  rw [add_mul, add_mul, add_mul, add_mul]
  linarith

/-- Source: `tp:smooth`. -/
theorem smoothUpper_proof :
    EventuallyThin fun L α C t =>
      let β := intAt L t
      let d := t ^ (-α)
      ∀ x, |gaussSmoothing L β d x - smoothKernelH d (rad x / len L t)| ≤
        C / d^6 * t ^ (-(1/40) : ℝ) ∧
      (3 * Real.sqrt 6 * L < rad x → ∀ D : ℝ, 0 < D →
        (∀ u, rad x / 3 ≤ rad u → scaledMu L β u ≤ D) →
        scaledSigma L β x ≤ gaussSmoothing L β d x + C * t^(-(α/16)) * (1+D)) := by
  filter_upwards [smooth_first, smooth_second] with L h1 h2
  obtain ⟨C1, hC1, h1⟩ := h1
  obtain ⟨a, ha, h2⟩ := h2
  refine ⟨min (1/10000000) a, by positivity, fun α hα => ?_⟩
  obtain ⟨C2, hC2, h2⟩ := h2 α ⟨hα.1, hα.2.trans_le (min_le_right _ _)⟩
  refine ⟨C1 + C2, by positivity, ?_⟩
  filter_upwards [h1 α ⟨hα.1, hα.2.trans_le (min_le_left _ _)⟩, h2, eventually_ge_atTop 1]
    with t h1 h2 ht
  have ht0 : 0 < t := by linarith
  intro β d x
  refine ⟨(h1 x).trans ?_, fun hx D hD hm => (h2 x hx D hD hm).trans ?_⟩
  · have hd0 : 0 < d := by positivity
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by linarith) (by positivity))
      (by positivity)
  · exact add_le_add_right (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith)
      (by positivity)) (by linarith)) _

end Z6.TwoPoint.Contact
end
