module

public import Mathlib
public import Z6.Defs.Sec9
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.ThreePositiveLogTimeAmplitudes

/-! # Estimates for the stopped spatial clock mass -/

public section

open Filter MeasureTheory Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary781

abbrev Label := (Finset Site × Finset Bond) × ℕ × Site × Site

@[expose] noncomputable def distSq (p : Label) : ℝ :=
  ‖latticeEuclid (p.2.2.2 - p.2.2.1)‖ ^ 2

theorem sigmaZero (L : ℕ) (β : ℝ≥0) :
    clockSigma L β (0 : ℝ) =
      (∫ p, distSq p ∂clockLabelledMeasure L β) / (cycleUnitU L β 2 * xiSqReal L β) := by
  simp [clockSigma, clockLabelledH, clockTest, distSq]

private theorem hZero (L : ℕ) (β : ℝ≥0) :
    clockHTransform L β (0 : ℝ) = ∫ _ : ℕ, (1 : ℝ) ∂clockH L β := by
  simp [clockHTransform, clockTest]

theorem testReal {n z : ℝ} (hn : 0 < n) (hz : z ∈ Icc 0 n) (N : ℕ) :
    ‖clockTest n z N‖ ≤ 1 := by
  have hbase : 0 ≤ 1 - z / n := sub_nonneg.mpr ((div_le_one hn).2 hz.2)
  have hbase' : 1 - z / n ≤ 1 := sub_le_self _ (div_nonneg hz.1 hn.le)
  simpa [clockTest, Real.norm_of_nonneg (pow_nonneg hbase N)] using
    (pow_le_one₀ hbase hbase' : (1 - z / n) ^ N ≤ 1)

theorem testComplex {n : ℝ} (hn : 1 ≤ n) {z : ℂ}
    (hz : z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8)) (N : ℕ) :
    ‖clockTest n z N‖ ≤ 1 := by
  have hn0 : 0 < n := zero_lt_one.trans_le hn
  have hc : 0 ≤ 1 - (1 / 4 : ℝ) / n :=
    sub_nonneg.mpr ((div_le_one hn0).2 (by linarith))
  rw [Metric.mem_closedBall, dist_eq_norm] at hz
  have hb : ‖(1 : ℂ) - z / n‖ ≤ 1 := by
    rw [show 1 - z / (n : ℂ) =
      ((1 - (1 / 4 : ℝ) / n : ℝ) : ℂ) - (z - 1 / 4) / n by push_cast; ring]
    refine (norm_sub_le _ _).trans ?_
    rw [Complex.norm_real, Real.norm_of_nonneg hc, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hn0.le]
    refine (add_le_add le_rfl (div_le_div_of_nonneg_right hz hn0.le)).trans ?_
    linarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 8) hn0.le,
      show (1 / 4 : ℝ) / n = 2 * ((1 / 8 : ℝ) / n) by ring]
  simpa only [clockTest, RCLike.ofReal_eq_complex_ofReal, norm_pow] using
    (pow_le_one₀ (norm_nonneg _) hb : ‖(1 : ℂ) - z / n‖ ^ N ≤ 1)

private theorem weightedTest {𝕜 α : Type*} [RCLike 𝕜] [MeasurableSpace α]
    [MeasurableSingletonClass α] [Countable α] {μ : Measure α} {f : α → ℝ}
    (hf : Integrable f μ) (hf0 : ∀ a, 0 ≤ f a) {e : α → 𝕜}
    (he : ∀ a, ‖e a‖ ≤ 1) :
    Integrable (fun a => (f a : 𝕜) * e a) μ ∧
      ‖∫ a, (f a : 𝕜) * e a ∂μ‖ ≤ ∫ a, f a ∂μ := by
  have h : ∀ a, ‖(f a : 𝕜) * e a‖ ≤ f a := fun a => by
    rw [norm_mul, RCLike.norm_ofReal, abs_of_nonneg (hf0 a)]
    exact mul_le_of_le_one_right (hf0 a) (he a)
  exact ⟨hf.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all μ h),
    norm_integral_le_of_norm_le hf (ae_of_all μ h)⟩

theorem transforms {𝕜 : Type*} [RCLike 𝕜] {L : ℕ} {β : ℝ≥0} {z : 𝕜}
    (hd : 0 < cycleUnitU L β 2 * xiSqReal L β)
    (hH : clockH L β univ < ⊤) (hS : Integrable distSq (clockLabelledMeasure L β))
    (hz : ∀ N, ‖clockTest (clockScale L β) z N‖ ≤ 1) :
    Integrable (clockTest (clockScale L β) z) (clockH L β) ∧
      Integrable (fun p : Label => (distSq p : 𝕜) * clockTest (clockScale L β) z p.2.1)
        (clockLabelledMeasure L β) ∧
      ‖clockSigma L β z‖ ≤ clockSigma L β (0 : ℝ) ∧
      ‖clockX L β z‖ ≤ clockSigma L β (0 : ℝ) + 2 * clockHTransform L β (0 : ℝ) := by
  let : IsFiniteMeasure (clockH L β) := ⟨hH⟩
  obtain ⟨hiH, hbH⟩ := weightedTest (μ := clockH L β) (integrable_const (1 : ℝ))
    (fun _ => zero_le_one) hz
  obtain ⟨hiS, hbS⟩ := weightedTest hS (fun p => sq_nonneg (‖latticeEuclid
    (p.2.2.2 - p.2.2.1)‖)) (fun p => hz p.2.1)
  have hs : ‖clockSigma L β z‖ ≤ clockSigma L β (0 : ℝ) := by
    rw [clockSigma, norm_div, RCLike.norm_ofReal, abs_of_pos hd, sigmaZero]
    exact div_le_div_of_nonneg_right hbS hd.le
  have hh : ‖clockHTransform L β z‖ ≤ clockHTransform L β (0 : ℝ) := by
    rw [hZero]
    simpa only [clockHTransform, RCLike.ofReal_one, one_mul] using hbH
  refine ⟨by simpa using hiH, hiS, hs, ?_⟩
  rw [clockX]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, show ‖(2 : 𝕜)‖ = 2 by norm_num]
  linarith

theorem futureTime {L : ℕ} (hL : 1 ≤ L) {a : ℝ≥0}
    (ha : (a : ℝ≥0∞) < criticalIntensity L) :
    ∃ b : ℝ≥0, a < b ∧ (b : ℝ≥0∞) < criticalIntensity L ∧
      flowTime L b = flowTime L a + 1 := by
  let bc := (criticalIntensity L).toNNReal
  have hcrit : criticalIntensity L = (bc : ℝ≥0∞) :=
    (ENNReal.coe_toNNReal (criticalIntensity_lt_top L hL).ne).symm
  have habc : a < bc := by rwa [hcrit, ENNReal.coe_lt_coe] at ha
  have : (𝓝[<] bc).NeBot := nhdsLT_neBot_of_exists_lt ⟨a, habc⟩
  have hdSub : ∀ᶠ d in 𝓝[<] bc, d ∈ Iio bc := self_mem_nhdsWithin
  obtain ⟨d, hd, hdt⟩ := (hdSub.and
    ((tendsto_atTop.1 (Auxiliary742.tendsto_flowTime hL hcrit)) (flowTime L a + 1))).exists
  have hdcrit : ENNReal.ofReal (d : ℝ) < criticalIntensity L := by simpa [hcrit] using hd
  have had : (a : ℝ) ≤ d := Auxiliary774.le_of_flowTime_le hL (by simpa using ha) d.coe_nonneg
    (by linarith)
  obtain ⟨x, hx, hxt⟩ := Auxiliary774.exists_time hL a.coe_nonneg had hdcrit
    (show flowTime L a ≤ flowTime L a + 1 by linarith) hdt
  have hx0 : 0 ≤ x := a.coe_nonneg.trans hx.1
  refine ⟨x.toNNReal, ?_, (ENNReal.ofReal_le_ofReal hx.2).trans_lt hdcrit, ?_⟩
  · rw [← NNReal.coe_lt_coe, Real.coe_toNNReal _ hx0]
    refine lt_of_le_of_ne hx.1 ?_
    intro he
    rw [← he] at hxt
    linarith
  · rwa [Real.coe_toNNReal _ hx0]

theorem normalizedForcing {lam u g dl du Γ loss σ A F : ℝ}
    (hl : 0 < lam) (hsmall : lam ≤ 1) (hA : 0 < A)
    (hu : |u| ≤ A * lam) (hg : |g| ≤ A * lam) (hdl : |dl| ≤ A * lam ^ 2)
    (hΓ : Γ ≤ F * lam) (hloss : 0 ≤ loss)
    (heq : du + (1 + g + u) * u = Γ - loss - 2 * lam * σ - 2 * g) :
    du / lam - (u / lam) * (dl / lam) ≤ F + (1 + 2 * A) * A + 2 * A + A ^ 2 - 2 * σ := by
  have hu' : |u / lam| ≤ A := by
    rwa [abs_div, abs_of_pos hl, div_le_iff₀ hl]
  have hg' : |g / lam| ≤ A := by
    rwa [abs_div, abs_of_pos hl, div_le_iff₀ hl]
  have hd' : |dl / lam| ≤ A := by
    rw [abs_div, abs_of_pos hl, div_le_iff₀ hl]
    exact hdl.trans (by nlinarith [mul_nonneg (mul_nonneg hA.le hl.le) (sub_nonneg.mpr hsmall)])
  have hfactor : |1 + g + u| ≤ 1 + 2 * A := by
    have hgl := (abs_le.mp hg).1
    have hgu := (abs_le.mp hg).2
    have hul := (abs_le.mp hu).1
    have huu := (abs_le.mp hu).2
    have hs := mul_le_of_le_one_right hA.le hsmall
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hlinear : |(1 + g + u) * (u / lam)| ≤ (1 + 2 * A) * A := by
    rw [abs_mul]
    exact mul_le_mul hfactor hu' (abs_nonneg _) (by positivity)
  have hquad : |(u / lam) * (dl / lam)| ≤ A ^ 2 := by
    rw [abs_mul, pow_two]
    exact mul_le_mul hu' hd' (abs_nonneg _) hA.le
  have hmain : du / lam + (1 + g + u) * (u / lam) ≤ F - 2 * σ - 2 * (g / lam) := by
    have h := div_le_div_of_nonneg_right
      (show du + (1 + g + u) * u ≤ F * lam - 2 * lam * σ - 2 * g by linarith) hl.le
    calc
      _ = (du + (1 + g + u) * u) / lam := by ring
      _ ≤ (F * lam - 2 * lam * σ - 2 * g) / lam := h
      _ = _ := by field_simp
  linarith [(abs_le.mp hlinear).1, (abs_le.mp hquad).1, (abs_le.mp hg').1]

theorem unitWindow {t w σ : ℝ → ℝ} {a b A B J : ℝ}
    (hab : a < b) (htab : t b = t a + 1) (hJ : 0 ≤ J)
    (hd : ∀ x ∈ Icc a b, DifferentiableAt ℝ t x ∧ DifferentiableAt ℝ w x ∧
      DifferentiableAt ℝ σ x ∧ 0 < deriv t x ∧ 0 ≤ σ x ∧ |w x| ≤ A ∧
      -J ≤ deriv σ x / deriv t x + 3 * σ x ∧
      deriv w x / deriv t x ≤ B - 2 * σ x) :
    σ a ≤ Real.exp 3 * (J / 3 + (B + 2 * A) / 2) := by
  let E := fun x => Real.exp (3 * (t x - t a)) * (σ x + J / 3)
  have hE (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt E
      (Real.exp (3 * (t x - t a)) * deriv t x *
        (3 * (σ x + J / 3) + deriv σ x / deriv t x)) x := by
    obtain ⟨hT, _, hσ, hTpos, _⟩ := hd x hx
    convert (((hT.hasDerivAt.sub_const (t a)).const_mul 3).exp.mul
      (hσ.hasDerivAt.add_const (J / 3))) using 1
    field_simp [hTpos.ne']
  have hmono : MonotoneOn E (Icc a b) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hE x hx).continuousAt.continuousWithinAt)
      (fun x hx => (hE x (interior_subset hx)).differentiableAt.differentiableWithinAt) ?_
    intro x hx
    have hx' := interior_subset hx
    rw [(hE x hx').deriv]
    exact mul_nonneg (mul_pos (Real.exp_pos _) (hd x hx').2.2.2.1).le
      (by linarith [(hd x hx').2.2.2.2.2.2.1])
  obtain ⟨c, hc, heq⟩ := exists_ratio_hasDerivAt_eq_ratio_slope t (deriv t) hab
    (fun x hx => (hd x hx).1.continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).1.hasDerivAt)
    w (deriv w) (fun x hx => (hd x hx).2.1.continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Ioo_subset_Icc_self hx)).2.1.hasDerivAt)
  have ha := hd a (left_mem_Icc.mpr hab.le)
  have hb := hd b (right_mem_Icc.mpr hab.le)
  obtain ⟨_, _, _, hct, hcσ, _, _, hcW⟩ := hd c (Ioo_subset_Icc_self hc)
  have hcdiv : deriv w c / deriv t c = w b - w a := by
    apply (div_eq_iff hct.ne').2
    rw [htab, add_sub_cancel_left, one_mul] at heq
    linarith
  rw [hcdiv] at hcW
  have hcBound : σ c ≤ (B + 2 * A) / 2 := by
    linarith [(abs_le.mp ha.2.2.2.2.2.1).2, (abs_le.mp hb.2.2.2.2.2.1).1]
  have htc : t c ≤ t b := by
    have hmonoT : MonotoneOn t (Icc a b) := monotoneOn_of_deriv_nonneg (convex_Icc a b)
      (fun x hx => (hd x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (hd x (interior_subset hx)).1.differentiableWithinAt)
      (fun x hx => (hd x (interior_subset hx)).2.2.2.1.le)
    exact hmonoT (Ioo_subset_Icc_self hc) (right_mem_Icc.mpr hab.le) hc.2.le
  have hEc := hmono (left_mem_Icc.mpr hab.le) (Ioo_subset_Icc_self hc) hc.1.le
  simp only [E, sub_self, mul_zero, Real.exp_zero, one_mul] at hEc
  have hJσ : 0 ≤ σ c + J / 3 := by linarith
  have hbound := mul_le_mul (Real.exp_le_exp.mpr (by linarith : 3 * (t c - t a) ≤ 3))
    (show σ c + J / 3 ≤ J / 3 + (B + 2 * A) / 2 by linarith) hJσ (Real.exp_pos _).le
  linarith

end Z6.Auxiliary781
