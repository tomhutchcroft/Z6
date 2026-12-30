module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Gauss
public import Z6.TwoPoint.Switching
public import Z6.TwoPoint.Inputs
public import Z6.TwoPoint.Contact
public import Z6.TwoPoint.Lower.Fixed
public import Z6.TwoPoint.Lower.Scalars
public import Z6.Proofs.ChiBijection

/-!
# The lower comparison at late times
Source: `tp:lower`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Lower

theorem pos_of_flowTime_pos {L : ℕ} {β : ℝ≥0} (h : 0 < flowTime L β) : 0 < β := by
  rcases eq_or_ne β 0 with rfl | h0
  · rw [NNReal.coe_zero, flowTime, Auxiliary815.chiReal_zero', Real.log_one] at h
    exact absurd h (lt_irrefl 0)
  · exact pos_iff_ne_zero.2 h0

/-- The lattice Gaussian has total mass of order `ξ⁶`. -/
theorem lat_mass {C₀ d ξ : ℝ} (hC₀ : 0 < C₀) (hd : d ∈ Ioc (0 : ℝ) 1) (hξ : 0 < ξ)
    (hξd : ξ⁻¹ ≤ d ^ 13)
    (hmesh : ∀ h ∈ Ioc (0 : ℝ) d, ∀ f : Vec → ℝ,
      (f = gauss d ∨ ∃ b : Vec, f = fun x => gauss d x * gauss d (x + b)) →
      Summable (fun z : Pt => f (h • latticeEuclid z)) ∧
      |h^6 * (∑' z : Pt, f (h • latticeEuclid z)) - (∫ x, f x)| ≤ C₀*h/d^13) :
    Summable (lat d ξ) ∧ ∑' z, lat d ξ z ≤ (1 + C₀) * ξ ^ 6 := by
  have hd13 : d ^ 13 ≤ d := pow_le_of_le_one hd.1.le hd.2 (by norm_num)
  obtain ⟨h1, h2⟩ := hmesh ξ⁻¹ ⟨by positivity, hξd.trans hd13⟩ (gauss d) (Or.inl rfl)
  refine ⟨h1, ?_⟩
  rw [(gaussianFormulas.1 d hd.1).1] at h2
  have h3 := (abs_le.1 h2).2
  have h4 : C₀ * ξ⁻¹ / d ^ 13 ≤ C₀ := by
    rw [div_le_iff₀ (pow_pos hd.1 13)]
    gcongr
  have h5 : ξ⁻¹ ^ 6 * ∑' z, lat d ξ z ≤ 1 + C₀ := by
    change ξ⁻¹ ^ 6 * (∑' z : Pt, gauss d (ξ⁻¹ • latticeEuclid z)) ≤ 1 + C₀
    linarith
  rw [inv_pow, inv_mul_le_iff₀ (by positivity)] at h5
  linarith

/-- Source: `tp:lower`. -/
theorem smoothLower_proof :
    EventuallyThin fun L α C t =>
      let β := intAt L t
      let d := t ^ (-α)
      ∀ x, 3 * Real.sqrt 6 * L < rad x → Real.sqrt d ≤ rad x / len L t →
        ∀ D : ℝ, 0 < D → (∀ u, rad x / 3 ≤ rad u → scaledMu L β u ≤ D) →
        gaussSmoothing L β d x - C * t^(-(α/128)) * (1+D) ≤ scaledSigma L β x := by
  obtain ⟨C₀, hC₀, hmesh⟩ := meshEstimate
  unfold EventuallyThin
  filter_upwards [lateScales, profiles, pinTest, smallSide, eventually_ge_atTop 1]
    with L hclock hprof hpin hsmall hL
  obtain ⟨hint, -, hlam, ⟨_, _, -, -, hmul⟩, hlen, -⟩ := hclock
  obtain ⟨C₃, hC₃, hprof⟩ := hprof
  obtain ⟨a₁, ha₁, hpin⟩ := hpin
  obtain ⟨a₂, ha₂, hsmall⟩ := hsmall
  refine ⟨min (min a₁ a₂) (1/100), by positivity, fun α hα => ?_⟩
  have hα0 : 0 < α := hα.1
  have hα1 : α < a₁ := hα.2.trans_le ((min_le_left _ _).trans (min_le_left _ _))
  have hα2 : α < a₂ := hα.2.trans_le ((min_le_left _ _).trans (min_le_right _ _))
  have hα3 : α ≤ 1 / 100 := hα.2.le.trans (min_le_right _ _)
  obtain ⟨C₁, hC₁, hpin⟩ := hpin α ⟨hα0, hα1⟩
  obtain ⟨C₂, hC₂, hsmall⟩ := hsmall α ⟨hα0, hα2⟩
  have hC4 : 0 < continuumC4 := by unfold continuumC4; have := Real.pi_pos; positivity
  refine ⟨C₁ + 1 + 1 / continuumC4 +
    2 * (1 + (1 + C₀) * (C₂ + (1 + C₃) * C₂ ^ (1/4 : ℝ))), by positivity, ?_⟩
  have hlam1 : ∀ᶠ t : ℝ in atTop, t * flowLambda L (intAt L t) < 1 :=
    hlam.eventually (Iio_mem_nhds (by norm_num))
  have hξinv := eventually_inv_le_of_slope (len L) (13 * α) hlen
  filter_upwards [hprof, hpin, hsmall, hmul, hlen, hlam1, hξinv,
    eventually_log_sq_le (α / 128) (by positivity), eventually_far_le α hα0,
    eventually_ge_atTop 1]
    with t hprof hpin hsmall hmul hlen hlam1 hξinv hlog hfar ht
  intro β d x hx hρ D hD hm
  have ht0 : 0 < t := by linarith
  obtain ⟨hs, hft⟩ := hint t ht0.le
  have hβ : 0 < β := pos_of_flowTime_pos (L := L) (by rw [hft]; exact ht0)
  have hs' := ofReal_lt_critical hs
  have hξ : 0 < corrLength L β := hlen.1
  have hd0 : 0 < d := Real.rpow_pos_of_pos ht0 _
  have hd1 : d ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos ht (by linarith)
  have hξd : (corrLength L β)⁻¹ ≤ d ^ 13 := by
    refine hξinv.trans (le_of_eq ?_)
    simp only [d]
    rw [rpow_pow' ht0]; congr 1; push_cast; ring
  obtain ⟨hsum, hmass⟩ := lat_mass hC₀ ⟨hd0, hd1⟩ hξ hξd (hmesh d ⟨hd0, hd1⟩).1
  obtain ⟨hG0, -, -, hjoin⟩ := joinLaw L hL β hβ hs
  have hxpos : 0 < rad x := lt_of_le_of_lt (by positivity) hx
  have hh0 : 0 < (d ^ (1/4 : ℝ)) ^ (1/4 : ℝ) :=
    Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hd0 _) _
  have hmultlow : continuumC4 * t ≤ contactMult L β := by
    have hl0 : 0 < flowLambda L β := flowLambda_pos hL (NNReal.coe_pos.2 hβ) hs'
    have e : contactMult L β = continuumC4 / flowLambda L β := hmul.2.2
    rw [e, le_div_iff₀ hl0, mul_assoc]
    exact mul_le_of_le_one_right hC4.le hlam1.le
  have key := lower_fixed hs hG0 hξ hd0 hsum hmass x hxpos hρ hD hm
    (B := C₃ * (1 + Real.log t) ^ 2) (δ := C₂ * (d ^ (1/4 : ℝ)) ^ (1/4 : ℝ))
    (h := d ^ (1/4 : ℝ)) (N := continuumC4 * t)
    (by positivity) (by positivity) hprof.2.1 (by positivity) hmultlow
    hsmall.2.2.2.1 (hjoin x).2.1 (hpin x)
  refine le_trans (sub_le_sub_left ?_ _) key
  rw [mul_div_assoc]
  exact add_errors (Real.rpow_pos_of_pos ht0 _) hD hC₀ hC₁ (by positivity)
    (loss_scalars hα0 hα3 ht hD hC4) hfar (small_scalars hα0 ht hD hC₂ hC₃ hlog)
    (cutoff_scalars hα0 ht)

end Z6.TwoPoint.Lower
end
