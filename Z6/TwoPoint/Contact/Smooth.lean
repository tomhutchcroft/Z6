module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Contact.Pin
public import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# The independent smoothing
Source: `tp:smooth`, step 1 and the decomposition of step 2.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Contact

/-- The summand of the independent smoothing. -/
def indep (L : ℕ) (β : ℝ≥0) (d : ℝ) (x : Pt) (z : Pt × Pt) : ℝ :=
  normalizedTwoPoint L β z.1 * normalizedTwoPoint L β z.2 *
    gauss d ((corrLength L β)⁻¹ • latticeEuclid (x - z.1 - z.2))

theorem indep_nonneg (L : ℕ) (β : ℝ≥0) (d : ℝ) (x : Pt) (z : Pt × Pt) : 0 ≤ indep L β d x z :=
  mul_nonneg (mul_nonneg (normalizedTwoPoint_nonneg _ _ _) (normalizedTwoPoint_nonneg _ _ _))
    (gauss_nonneg _ _)

theorem indep_sum {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) {d : ℝ} (hd : 0 < d) (x : Pt) :
    Summable (indep L β d x) ∧ ∑' z, indep L β d x z = gaussSmoothing L β d x ∧
    ((gaussSmoothing L β d x : ℝ) : ℂ) = ∫ w, wavePhase ((corrLength L β)⁻¹ • latticeEuclid x) w *
      ((phi L β (tor (corrLength L β) w) ^ 2 : ℝ) : ℂ) ∂gm d := by
  set ξ := corrLength L β with hξdef
  have hμ := summable_normalizedTwoPoint hb
  have h0 := normalizedTwoPoint_nonneg L β
  obtain ⟨h1, h2⟩ := gauss_superposition hd
    (fun z : Pt × Pt => normalizedTwoPoint L β z.1 * normalizedTwoPoint L β z.2)
    (hμ.mul_of_nonneg hμ h0 h0) (fun z => mul_nonneg (h0 _) (h0 _))
    (fun z => ξ⁻¹ • latticeEuclid (x - z.1 - z.2))
  have h3 : ∑' z, indep L β d x z = gaussSmoothing L β d x := by
    rw [Summable.tsum_prod (f := indep L β d x) h1]; rfl
  refine ⟨h1, h3, ?_⟩
  rw [← h3]
  refine h2.trans (integral_congr_ae (Eventually.of_forall fun w => ?_))
  have hn : Summable (fun u : Pt => ‖(normalizedTwoPoint L β u : ℂ) *
    mFourier (-u) (tor ξ w)‖) := by
    refine hμ.congr fun u => ?_
    simp [Real.norm_of_nonneg (h0 u)]
  have hphi : ∑' u : Pt, (normalizedTwoPoint L β u : ℂ) * mFourier (-u) (tor ξ w) =
      (phi L β (tor ξ w) : ℂ) := by
    rw [← phiHat_eq_ofReal_phi, phiHat, ← (Equiv.neg Pt).tsum_eq]
    refine tsum_congr fun u => ?_
    simp [normalizedTwoPoint_neg]
  simp only
  rw [Complex.ofReal_pow, pow_two, ← hphi, tsum_mul_tsum_of_summable_norm hn hn, ← tsum_mul_left]
  refine tsum_congr fun z => ?_
  rw [← mFourier_tor, ← mFourier_tor, sub_eq_add_neg, sub_eq_add_neg, mFourier_add, mFourier_add]
  push_cast; ring

/-- `phi` has modulus at most one. -/
theorem abs_phi_le {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (θ : UnitAddTorus (Fin 6)) :
    |phi L β θ| ≤ 1 := by
  have hμ := hasSum_mu hb
  have h1 : ‖phiHat L β θ‖ ≤ 1 := by
    rw [phiHat]
    refine tsum_of_norm_bounded hμ fun x => ?_
    simp [Real.norm_of_nonneg (normalizedTwoPoint_nonneg L β x)]
  exact (Complex.abs_re_le_norm _).trans h1

theorem continuous_phi_tor {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (ξ : ℝ) :
    Continuous fun w : Vec => phi L β (tor ξ w) :=
  Complex.continuous_re.comp (continuous_latticeSum (summable_normalizedTwoPoint hb)
    (normalizedTwoPoint_nonneg L β) ξ)

/-- The independent smoothing against the smoothed continuum kernel. -/
theorem gaussSmoothing_compare {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (hξ : 0 < corrLength L β)
    {d R ε : ℝ}
    (hd : 0 < d) (hε : 0 ≤ ε)
    (hw : ∀ w : Vec, ‖w‖ ≤ R → |phi L β (tor (corrLength L β) w) - profilePsi w| ≤ ε) (x : Pt) :
    |gaussSmoothing L β d x - smoothKernelH d (rad x / corrLength L β)| ≤
      2 * ε * gauss d 0 + 2 * (gm d).real {u | R < ‖u‖} := by
  have hfin := isFiniteMeasure_gm hd
  set ξ := corrLength L β with hξdef
  have hr : rad x / ξ = ‖ξ⁻¹ • latticeEuclid x‖ := by
    rw [norm_smul, Real.norm_of_nonneg (inv_pos.2 hξ).le, rad]; ring
  have e1 := (indep_sum hb hd x).2.2
  have e2 := integral_wavePhase_psi hd (ξ⁻¹ • latticeEuclid x)
  have hp := abs_phi_le hb
  have hbd : ∀ f : Vec → ℝ, Continuous f → (∀ w, |f w| ≤ 1) → Integrable (fun w =>
      wavePhase (ξ⁻¹ • latticeEuclid x) w * ((f w ^ 2 : ℝ) : ℂ)) (gm d) := by
    intro f hf h1
    refine Integrable.of_bound ((Gauss.continuous_wavePhase _).mul
      (Complex.continuous_ofReal.comp (hf.pow 2))).aestronglyMeasurable 1
      (Eventually.of_forall fun w => ?_)
    rw [norm_mul, Gauss.norm_wavePhase, one_mul, Complex.norm_real, Real.norm_eq_abs, abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (h1 w)
  have hψ : ∀ w, |profilePsi w| ≤ 1 := fun w => by
    rw [abs_of_pos (psi_pos w)]; exact psi_le_one w
  have i1 := hbd _ (continuous_phi_tor hb ξ) (fun w => hp _)
  have i2 := hbd _ continuous_psi hψ
  have e2' : ∫ w, wavePhase (ξ⁻¹ • latticeEuclid x) w * ((profilePsi w ^ 2 : ℝ) : ℂ) ∂gm d =
      (smoothKernelH d ‖ξ⁻¹ • latticeEuclid x‖ : ℂ) := by
    rw [← e2]
  have key : ∀ w, ‖wavePhase (ξ⁻¹ • latticeEuclid x) w * ((phi L β (tor ξ w) ^ 2 : ℝ) : ℂ) -
      wavePhase (ξ⁻¹ • latticeEuclid x) w * ((profilePsi w ^ 2 : ℝ) : ℂ)‖ ≤
      2 * |phi L β (tor ξ w) - profilePsi w| := by
    intro w
    rw [← mul_sub, norm_mul, Gauss.norm_wavePhase, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, sq_sub_sq, abs_mul]
    exact mul_le_mul_of_nonneg_right ((abs_add_le _ _).trans (by linarith [hp (tor ξ w), hψ w]))
      (abs_nonneg _)
  have e3 := cutoff hd (fun w => wavePhase (ξ⁻¹ • latticeEuclid x) w *
      ((phi L β (tor ξ w) ^ 2 : ℝ) : ℂ) - wavePhase (ξ⁻¹ • latticeEuclid x) w *
      ((profilePsi w ^ 2 : ℝ) : ℂ)) R (2 * ε) 2 (by positivity)
    (fun w h => (key w).trans (by linarith [hw w h]))
    (fun w => by
      refine (norm_sub_le _ _).trans ?_
      rw [norm_mul, norm_mul, Gauss.norm_wavePhase, one_mul, one_mul, Complex.norm_real,
        Complex.norm_real,
        Real.norm_eq_abs, Real.norm_eq_abs, abs_pow, abs_pow]
      have a1 := pow_le_one₀ (n := 2) (abs_nonneg _) (hp (tor ξ w))
      have a2 := pow_le_one₀ (n := 2) (abs_nonneg _) (hψ w)
      linarith)
  rw [integral_sub i1 i2, ← e1, e2', ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
    ← hr] at e3
  exact e3

/-- The smoothed pinned sum is at most the independent smoothing. -/
theorem approx_pinnedMean {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) {d : ℝ} (hd : 0 < d) (x : Pt) :
    pinE L β x (fun A B => ENNReal.ofReal (approxContact L β d A B)) ≤
      ENNReal.ofReal (chiReal L β ^ 2 / zetaReal L β ^ 2 * gaussSmoothing L β d x) := by
  have hχ := chi_pos hb
  have hζ := zeta_pos hb
  set ξ := corrLength L β with hξdef
  rw [pinE_eq hb x _ (fun A B v => by simp only [approx_shift])]
  simp_rw [approx_ofReal]
  have h1 : ∀ p : FPair, shiftCount (p.1 : Shape) p.2 x * (ENNReal.ofReal ((zetaReal L β ^ 2)⁻¹) *
      sE ξ d p.1 p.2) = ENNReal.ofReal ((zetaReal L β ^ 2)⁻¹) *
        (shiftCount (p.1 : Shape) p.2 x * (1 * sE ξ d p.1 p.2)) := fun p => by ring
  simp_rw [← hξdef, h1]
  rw [lintegral_const_mul _ Measurable.of_discrete,
    ← pinE_eq hb x (fun A B => 1 * sE ξ d A B) (fun A B v => by simp only [sE_shift])]
  refine (mul_le_mul_right
    (pinnedMean_sum_le hb x (fun _ _ => 1) (gE ξ d) _ (plain_groups L β x)) _).trans
    (le_of_eq ?_)
  have hτ : ∀ u, twoPoint L β u = ENNReal.ofReal (chiReal L β * normalizedTwoPoint L β u) := by
    intro u
    have hle : twoPoint L β u ≤ susceptibility L β := by
      rw [← tsum_twoPoint]; exact le_tsum (twoPoint L β) u
    rw [normalizedTwoPoint, mul_div_cancel₀ _ hχ.ne',
      ENNReal.ofReal_toReal (hle.trans_lt (susceptibility_lt_top hb)).ne]
  obtain ⟨s1, s2, -⟩ := indep_sum hb hd x
  have h2 : ∑' u, ∑' v, gE ξ d (v - u) * (twoPoint L β u * twoPoint L β (v - x)) =
      ENNReal.ofReal (chiReal L β ^ 2) * ENNReal.ofReal (gaussSmoothing L β d x) := by
    rw [← s2, ENNReal.ofReal_tsum_of_nonneg (indep_nonneg L β d x) s1, _root_.tsum_prod',
      ← ENNReal.tsum_mul_left]
    refine tsum_congr fun u => ?_
    rw [← ENNReal.tsum_mul_left, ← (Equiv.subLeft x).tsum_eq]
    refine tsum_congr fun v => ?_
    have n1 := normalizedTwoPoint_nonneg L β u
    have n2 := normalizedTwoPoint_nonneg L β v
    have n3 := gauss_nonneg d (ξ⁻¹ • latticeEuclid (x - u - v))
    simp only [Equiv.subLeft_apply]
    rw [show x - v - x = -v by abel, show x - v - u = x - u - v by abel, twoPoint_neg, hτ, hτ, gE,
      indep, ← hξdef, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hi : 0 ≤ gaussSmoothing L β d x := by rw [← s2]; exact tsum_nonneg (indep_nonneg L β d x)
  rw [h2, ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
  congr 1; field_simp

/-- A finite extended pinned expectation is the real one. -/
theorem ofReal_pinnedMean {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (x : Pt) {f : Shape → Shape → ℝ}
    (h0 : ∀ A B, 0 ≤ f A B) (hf : pinE L β x (fun A B => ENNReal.ofReal (f A B)) ≠ ⊤) :
    pinE L β x (fun A B => ENNReal.ofReal (f A B)) = ENNReal.ofReal (pinnedMean L β x f) := by
  have e : pinE L β x (fun A B => ENNReal.ofReal (f A B)) =
      ∫⁻ ω, ENNReal.ofReal (if cluster ω 0 = cluster ω x then 0 else f (cluster ω 0) (cluster ω x))
        ∂percolationMeasure L β := by
    refine lintegral_congr fun ω => ?_
    split_ifs <;> simp
  rw [pinnedMean, integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => by
      simp only [Pi.zero_apply]; split_ifs; exacts [le_rfl, h0 _ _])
    (aemeasurable_two hb x fun A B => if A = B then 0 else f A B).aestronglyMeasurable, ← e,
    ENNReal.ofReal_toReal hf]

theorem contact_pinnedMean_finite {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : Subcritical L β) (x : Pt) :
    pinE L β x (fun A B => ENNReal.ofReal (contact L A B)) < ⊤ := by
  refine lt_of_le_of_lt ?_ (susceptibility_lt_top hb)
  rw [susceptibility]
  refine lintegral_mono fun ω => ?_
  simp only
  split_ifs
  · exact zero_le
  · exact ENNReal.ofReal_toReal_le.trans (Auxiliary427.mergeRate_le_encard hL _ _)

/-- The merger law against the smoothing, with the small part kept.
Source: `tp:smooth`, step 2. -/
theorem scaledSigma_le_gaussSmoothing {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : Subcritical L β)
    (hξ : 0 < corrLength L β)
    (hG : 0 < flowG L β) {d h S Q : ℝ} (hd : 0 < d)
    (hh : 0 < h) (hS : 0 ≤ S) (hQ : 0 ≤ Q) (h1 : contactSqErr L β d ≤ ENNReal.ofReal S)
    (h2 : corrLength L β ^ 6 * ∑' u, markedKernel L β u ^ 2 ≤ Q) (x : Pt)
    (hj : sigmaLaw L β x = pinnedMean L β x (contact L) / (flowG L β * chiReal L β ^ 2)) :
    scaledSigma L β x ≤ gaussSmoothing L β d x + Real.sqrt S * Real.sqrt Q / h^2 +
      corrLength L β ^ 6 / (flowG L β * chiReal L β ^ 2) *
        pinnedMean L β x (fun A B => if BothLarge L β h A B then 0 else contact L A B) := by
  have hχ := chi_pos hb
  have hζ := zeta_pos hb
  have hM := contactMult_pos hb hξ
  have hc : ∀ A B, 0 ≤ contact L A B := fun A B => ENNReal.toReal_nonneg
  let k : ℝ := flowG L β * chiReal L β / contactMult L β
  have hk : 0 < k := by positivity
  let D : Shape → Shape → ℝ := fun A B => if BothLarge L β h A B then
      |rescaledContact L β A B - approxContact L β d A B| else 0
  let s : Shape → Shape → ℝ := fun A B => if BothLarge L β h A B then 0 else contact L A B
  have hs0 : ∀ A B, 0 ≤ s A B := fun A B => by simp only [s]; split_ifs; exacts [le_rfl, hc _ _]
  have hD0 : ∀ A B, 0 ≤ D A B := fun A B => by
    simp only [D]; split_ifs; exacts [abs_nonneg _, le_rfl]
  have hpt : ∀ A B, contact L A B ≤ s A B + (k * D A B + k * approxContact L β d A B) := by
    intro A B
    have ha : contact L A B = k * rescaledContact L β A B := by
      simp only [k, rescaledContact]; field_simp
    have hap := approxContact_nonneg L β d A B
    by_cases hbig : BothLarge L β h A B
    · simp only [s, D, ite_eq_left hbig]
      rw [ha, zero_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ hk.le
      linarith [le_abs_self (rescaledContact L β A B - approxContact L β d A B)]
    · simp only [s, D, ite_eq_right hbig, mul_zero, zero_add]
      exact le_add_of_nonneg_right (by positivity)
  have hmeas : ∀ f : Shape → Shape → ℝ≥0∞, AEMeasurable (fun ω : Config =>
      if cluster ω 0 = cluster ω x then 0 else f (cluster ω 0) (cluster ω x))
      (percolationMeasure L β) := fun f => aemeasurable_two hb x fun A B => if A =
        B then 0 else f A B
  have hsplit : pinE L β x (fun A B => ENNReal.ofReal (contact L A B)) ≤
      pinE L β x (fun A B => ENNReal.ofReal (s A B)) + (ENNReal.ofReal k *
        pinE L β x (fun A B => ENNReal.ofReal (D A B)) + ENNReal.ofReal k *
          pinE L β x (fun A B => ENNReal.ofReal (approxContact L β d A B))) := by
    simp only [pinE]
    have m1 := hmeas fun A B => ENNReal.ofReal (s A B)
    have m2 := hmeas fun A B => ENNReal.ofReal (D A B)
    have m3 := hmeas fun A B => ENNReal.ofReal (approxContact L β d A B)
    rw [← lintegral_const_mul'' _ m2, ← lintegral_const_mul'' _ m3,
      ← lintegral_add_left' (m2.const_mul _), ← lintegral_add_left' m1]
    refine lintegral_mono fun ω => ?_
    simp only
    split_ifs
    · exact zero_le
    · rw [← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_mul hk.le,
        ← ENNReal.ofReal_add (mul_nonneg hk.le (hD0 _ _))
          (mul_nonneg hk.le (approxContact_nonneg _ _ _ _ _)),
        ← ENNReal.ofReal_add (hs0 _ _) (add_nonneg (mul_nonneg hk.le (hD0 _ _))
          (mul_nonneg hk.le (approxContact_nonneg _ _ _ _ _)))]
      exact ENNReal.ofReal_le_ofReal (hpt _ _)
  have hfin := contact_pinnedMean_finite hL hb x
  have hsf : pinE L β x (fun A B => ENNReal.ofReal (s A B)) ≠ ⊤ := by
    refine ne_top_of_le_ne_top hfin.ne (lintegral_mono fun ω => ?_)
    simp only
    split_ifs
    · exact le_rfl
    · refine ENNReal.ofReal_le_ofReal ?_
      simp only [s]; split_ifs; exacts [hc _ _, le_rfl]
  have hps : 0 ≤ pinnedMean L β x s := integral_nonneg fun ω => by
    simp only [Pi.zero_apply]; split_ifs; exacts [le_rfl, hs0 _ _]
  have hi : 0 ≤ gaussSmoothing L β d x := by
    rw [← (indep_sum hb hd x).2.1]; exact tsum_nonneg (indep_nonneg L β d x)
  have h3 := hsplit.trans (add_le_add_right (add_le_add
    (mul_le_mul_right (pinE_fixed hb hξ d hh hS hQ h1 h2 x) _)
    (mul_le_mul_right (approx_pinnedMean hb hd x) _)) _)
  rw [ofReal_pinnedMean hb x hs0 hsf, ofReal_pinnedMean hb x hc hfin.ne, ← ENNReal.ofReal_mul hk.le,
    ← ENNReal.ofReal_mul hk.le, ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_add hps (by positivity), ENNReal.ofReal_le_ofReal_iff (by positivity)] at h3
  rw [scaledSigma, hj, mul_div_assoc', mul_comm, mul_div_assoc, mul_comm]
  refine (mul_le_mul_of_nonneg_left h3 (by positivity)).trans (le_of_eq ?_)
  have e : contactMult L β = chiReal L β * corrLength L β ^ 6 / zetaReal L β ^ 2 := rfl
  simp only [k, s]
  rw [e]
  field_simp
  ring

end Z6.TwoPoint.Contact
end
