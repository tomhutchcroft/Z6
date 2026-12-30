module

public import Z6.TwoPoint.Gauss
public import Z6.TwoPoint.Contact.Pairs
public import TauCeti.Analysis.Fourier.Monomial

/-!
# Gaussian frequency measure and the smoothed kernel
`gm d` is `exp(-d²|w|²/2) dw/(2π)⁶`, and `tor ξ w` is the torus frequency of the wave vector `w/ξ`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Contact

/-- The Gaussian weight. -/
def gw (d : ℝ) (u : Vec) : ℝ := Real.exp (-(d^2) * ‖u‖^2 / 2)

/-- The Gaussian frequency measure. -/
def gm (d : ℝ) : Measure Vec :=
  ENNReal.ofReal (1 / (2 * Real.pi)^6) •
    (volume : Measure Vec).withDensity (fun u => ENNReal.ofReal (gw d u))

/-- The torus frequency of the wave vector `w/ξ`. -/
def tor (ξ : ℝ) (w : Vec) : UnitAddTorus (Fin 6) :=
  fun i => ((w i / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle)

theorem gw_pos (d : ℝ) (u : Vec) : 0 < gw d u := Real.exp_pos _

theorem gw_le_one (d : ℝ) (u : Vec) : gw d u ≤ 1 := by
  apply Real.exp_le_one_iff.mpr
  have : 0 ≤ d^2 * ‖u‖^2 := by positivity
  linarith

theorem continuous_gw (d : ℝ) : Continuous (gw d) := by unfold gw; fun_prop

theorem integral_gm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℝ) (f : Vec → E) :
    ∫ u, f u ∂gm d = (1 / (2 * Real.pi)^6) • ∫ u : Vec, gw d u • f u := by
  rw [gm, integral_smul_measure, integral_withDensity_eq_integral_toReal_smul
    (continuous_gw d).measurable.ennreal_ofReal (by simp)]
  rw [ENNReal.toReal_ofReal (by positivity)]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [ENNReal.toReal_ofReal (gw_pos d u).le]

theorem gauss_zero {d : ℝ} (hd : 0 < d) : gauss d 0 = (1 / (2 * Real.pi * d^2))^3 := by
  rw [gauss, heat]
  have : (3 / (Real.pi * (6 * d^2))) = 1 / (2 * Real.pi * d^2) := by field_simp; ring
  rw [this]; simp

theorem gauss_nonneg (d : ℝ) (y : Vec) : 0 ≤ gauss d y := by
  unfold gauss heat; positivity

theorem gauss_le_gauss_zero (d : ℝ) (y : Vec) : gauss d y ≤ gauss d 0 := by
  unfold gauss heat
  have h : Real.exp (-3 * ‖y‖^2 / (6 * d^2)) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    apply div_nonpos_of_nonpos_of_nonneg <;> nlinarith [sq_nonneg ‖y‖, sq_nonneg d]
  have h0 : Real.exp (-3 * ‖(0 : Vec)‖^2 / (6 * d^2)) = 1 := by simp
  rw [h0]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem gauss_neg (d : ℝ) (y : Vec) : gauss d (-y) = gauss d y := by simp [gauss]

theorem gauss_zero_le {d : ℝ} (hd : 0 < d) : gauss d 0 ≤ 1 / d^6 := by
  rw [gauss_zero hd, div_pow, one_pow]
  have h1 : 1 ≤ (2 * Real.pi)^3 := one_le_pow₀ (by linarith [Real.pi_gt_three])
  apply one_div_le_one_div_of_le (by positivity)
  calc d^6 = 1 * d^6 := (one_mul _).symm
    _ ≤ (2 * Real.pi)^3 * d^6 := by gcongr
    _ = _ := by ring

theorem wavePhase_zero (u : Vec) : wavePhase 0 u = 1 := by simp [wavePhase]

theorem wavePhase_add (y z u : Vec) : wavePhase (y + z) u = wavePhase y u * wavePhase z u := by
  simp only [wavePhase, ← Complex.exp_add]
  congr 1
  have : (∑ i, (y + z) i * u i) = (∑ i, y i * u i) + ∑ i, z i * u i := by
    rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => by simp [add_mul]
  rw [this]; push_cast; ring

theorem wavePhase_neg (y u : Vec) : wavePhase (-y) u = conj (wavePhase y u) := by
  simp only [wavePhase, ← Complex.exp_conj]
  congr 1
  have : (∑ i, (-y) i * u i) = -∑ i, y i * u i := by
    rw [← Finset.sum_neg_distrib]; exact Finset.sum_congr rfl fun i _ => by simp
  rw [this]; simp

theorem integral_gm_invG (d : ℝ) (k : ℕ) (y : Vec) :
    ∫ u, wavePhase y u * ((profilePsi u ^ k : ℝ) : ℂ) ∂gm d = invG d k y := by
  rw [integral_gm, invG, Complex.real_smul, div_eq_mul_inv, mul_comm]
  congr 1
  · refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    simp only [Complex.real_smul, gw]; push_cast; ring
  · push_cast; ring

/-- The Gaussian is the transform of the frequency measure. -/
theorem integral_wavePhase {d : ℝ} (hd : 0 < d) (y : Vec) :
    ∫ u, wavePhase y u ∂gm d = (gauss d y : ℂ) := by
  rw [← ((gaussianFormulas.1 d hd).2.1 y).1, ← integral_gm_invG]
  simp

theorem integral_wavePhase_psi {d : ℝ} (hd : 0 < d) (y : Vec) :
    ∫ u, wavePhase y u * ((profilePsi u ^ 2 : ℝ) : ℂ) ∂gm d = (smoothKernelH d ‖y‖ : ℂ) := by
  rw [← ((gaussianFormulas.1 d hd).2.1 y).2, ← integral_gm_invG]

theorem integrable_gw {d : ℝ} (hd : 0 < d) : Integrable (gw d) (volume : Measure Vec) := by
  have h := integral_wavePhase hd 0
  rw [integral_gm] at h
  have hne : (gauss d 0 : ℂ) ≠ 0 := by
    rw [gauss_zero hd]; exact_mod_cast (by positivity : (1 / (2 * Real.pi * d^2))^3 ≠ 0)
  have hi : Integrable (fun u : Vec => gw d u • wavePhase 0 u) := by
    by_contra hn
    rw [integral_undef hn, smul_zero] at h
    exact hne h.symm
  have := hi.norm
  refine this.congr (Eventually.of_forall fun u => ?_)
  simp [Gauss.norm_wavePhase, abs_of_pos (gw_pos d u)]

theorem isFiniteMeasure_gm {d : ℝ} (hd : 0 < d) : IsFiniteMeasure (gm d) := by
  have : IsFiniteMeasure ((volume : Measure Vec).withDensity
      (fun u => ENNReal.ofReal (gw d u))) := by
    refine isFiniteMeasure_withDensity ?_
    have := (integrable_gw hd).lintegral_lt_top
    exact this.ne
  unfold gm
  exact Measure.smul_finite _ ENNReal.ofReal_ne_top

theorem gm_mass {d : ℝ} (hd : 0 < d) : (gm d).real univ = gauss d 0 := by
  have h := integral_wavePhase hd 0
  simp only [wavePhase_zero, integral_const, Complex.real_smul, mul_one] at h
  exact_mod_cast h

/-- The heavier Gaussian as a density. -/
theorem integral_gm_sqrt_two {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (d : ℝ)
    (f : Vec → E) :
    ∫ u, f u ∂gm (Real.sqrt (d^2 + d^2)) = ∫ u, gw d u • f u ∂gm d := by
  rw [integral_gm, integral_gm]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u => ?_)
  simp only [smul_smul]
  congr 1
  rw [gw, gw, ← Real.exp_add, Real.sq_sqrt (by positivity)]
  congr 1; ring

/-- Gaussian tail of the frequency measure. -/
theorem gm_tail : ∃ C : ℝ, 0 < C ∧ ∀ d ∈ Ioc (0 : ℝ) 1, ∀ R : ℝ, 1 ≤ R →
    (gm d).real {u | R < ‖u‖} ≤ C / d^6 * Real.exp (-(d^2) * R^2 / 4) := by
  obtain ⟨C, hC, h⟩ := meshEstimate
  refine ⟨C, hC, fun d hd R hR => ?_⟩
  have h2 := (h d hd).2 R hR
  have hS : MeasurableSet {u : Vec | R < ‖u‖} := measurableSet_lt measurable_const measurable_norm
  have := isFiniteMeasure_gm hd.1
  have h3 : (gm d).real {u | R < ‖u‖} = ∫ u, ({u : Vec | R < ‖u‖}.indicator 1 u : ℝ) ∂gm d := by
    rw [integral_indicator_one hS]
  rw [h3, integral_gm]
  have h4 : ∫ u : Vec, gw d u • ({u : Vec | R < ‖u‖}.indicator 1 u : ℝ) =
      ∫ u in {u : Vec | R < ‖u‖}, Real.exp (-(d^2) * ‖u‖^2 / 2) := by
    rw [← integral_indicator hS]
    refine integral_congr_ae (Eventually.of_forall fun u => ?_)
    by_cases hu : R < ‖u‖ <;> simp [hu, gw]
  rw [h4, smul_eq_mul]
  have h5 : 0 ≤ ∫ u in {u : Vec | R < ‖u‖}, Real.exp (-(d^2) * ‖u‖^2 / 2) :=
    integral_nonneg fun u => (Real.exp_pos _).le
  have h6 : 1 / (2 * Real.pi)^6 ≤ 1 := by
    apply div_le_one_of_le₀ _ (by positivity)
    exact one_le_pow₀ (by linarith [Real.pi_gt_three])
  calc _ ≤ 1 * _ := mul_le_mul_of_nonneg_right h6 h5
    _ ≤ _ := by rw [one_mul]; exact h2

/-- Low frequencies are compared, high frequencies are paid by the tail. -/
theorem cutoff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : ℝ} (hd : 0 < d)
    (f : Vec → E) (R ε B : ℝ) (hε : 0 ≤ ε)
    (h1 : ∀ u, ‖u‖ ≤ R → ‖f u‖ ≤ ε) (h2 : ∀ u, ‖f u‖ ≤ B) :
    ‖∫ u, f u ∂gm d‖ ≤ ε * gauss d 0 + B * (gm d).real {u | R < ‖u‖} := by
  have := isFiniteMeasure_gm hd
  have hS : MeasurableSet {u : Vec | R < ‖u‖} := measurableSet_lt measurable_const measurable_norm
  have hi0 : Integrable (fun u : Vec => B * {u : Vec | R < ‖u‖}.indicator (1 : Vec → ℝ) u)
      (gm d) := by
    refine Integrable.const_mul ?_ B
    exact (integrable_const (1 : ℝ)).indicator hS
  have hi : Integrable (fun u : Vec => ε + B * {u : Vec | R < ‖u‖}.indicator (1 : Vec → ℝ) u)
      (gm d) := (integrable_const _).add hi0
  refine (norm_integral_le_of_norm_le hi (Eventually.of_forall fun u => ?_)).trans (le_of_eq ?_)
  · by_cases hu : R < ‖u‖
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hu, ite_true, Pi.one_apply, mul_one]
      linarith [h2 u]
    · simp only [Set.indicator_apply, Set.mem_ofPred_eq, hu, ite_false, mul_zero, add_zero]
      exact h1 u (not_lt.mp hu)
  · rw [integral_add (integrable_const _) hi0, integral_const, integral_const_mul,
      integral_indicator_one hS, gm_mass hd, smul_eq_mul, mul_comm]

/-! ### Torus frequencies -/

theorem mFourier_tor (ξ : ℝ) (n : Pt) (w : Vec) :
    mFourier n (tor ξ w) = wavePhase (ξ⁻¹ • latticeEuclid n) w := by
  have h := TauCeti.UnitAddTorus.mFourier_coe_apply n (fun i => w i / (2 * Real.pi * ξ))
  refine h.trans ?_
  rw [wavePhase]
  congr 1
  push_cast
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hpi : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  simp only [latticeEuclid, PiLp.smul_apply, smul_eq_mul]
  push_cast
  field_simp

theorem torusFreqNorm_tor {ξ : ℝ} (hξ : 0 < ξ) (w : Vec) (hw : ‖w‖ ≤ Real.pi * ξ) :
    torusFreqNorm (tor ξ w) * ξ = ‖w‖ := by
  have hpi := Real.pi_pos
  have h1 : ∀ i, ‖tor ξ w i‖ = |w i| / (2 * Real.pi * ξ) := by
    intro i
    have hi : |w i| ≤ Real.pi * ξ := by
      have := PiLp.norm_apply_le w i
      rw [Real.norm_eq_abs] at this
      exact this.trans hw
    have h2 : |w i / (2 * Real.pi * ξ)| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi * ξ),
        div_le_iff₀ (by positivity)]
      linarith
    change ‖((w i / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle)‖ = _
    rw [(AddCircle.norm_coe_eq_abs_iff 1 one_ne_zero).mpr (by simpa using h2)]
    rw [abs_div, abs_of_pos (by positivity : 0 < 2 * Real.pi * ξ)]
  have h2 : ∑ i, ‖tor ξ w i‖^2 = (‖w‖ / (2 * Real.pi * ξ))^2 := by
    simp_rw [h1, div_pow]
    rw [← Finset.sum_div, EuclideanSpace.norm_sq_eq]
    simp
  rw [torusFreqNorm, h2, Real.sqrt_sq (by positivity)]
  field_simp

/-! ### Marks -/

theorem continuous_tor (ξ : ℝ) : Continuous (tor ξ) := by
  unfold tor
  refine continuous_pi fun i => ?_
  exact (AddCircle.continuous_mk' 1).comp (by fun_prop)

/-- The marked volume of a finite shape is a finite exponential sum. -/
theorem substMark_finset (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (A : Finset Pt) :
    substMark L β θ (A : Shape) = ((zetaReal L β : ℝ) : ℂ)⁻¹ * ∑ x ∈ A, mFourier x θ := by
  rw [substMark, normalizedVolume, fourierMark, encard_coe, ENNReal.toReal_natCast]
  have hsum : ∑' x : ((A : Finset Pt) : Shape), mFourier (x : Pt) θ = ∑ x ∈ A, mFourier x θ :=
    Finset.tsum_subtype' A fun x => mFourier x θ
  rw [hsum]
  by_cases h : A.card = 0
  · simp [Finset.card_eq_zero.mp h]
  · have : (A.card : ℂ) ≠ 0 := by exact_mod_cast h
    push_cast
    field_simp

theorem norm_substMark_le (L : ℕ) {β : ℝ≥0} (hz : 0 < zetaReal L β) (θ : UnitAddTorus (Fin 6))
    (A : Finset Pt) : ‖substMark L β θ (A : Shape)‖ ≤ normalizedVolume L β (A : Shape) := by
  rw [substMark_finset, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hz.le,
    normalizedVolume, encard_coe, ENNReal.toReal_natCast, inv_mul_eq_div]
  gcongr
  refine (norm_sum_le _ _).trans (le_of_eq ?_)
  simp

theorem substMark_shift (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (x : Pt) (A : Shape) :
    substMark L β θ ((· + x) '' A) = mFourier x θ * substMark L β θ A := by
  have hi : Function.Injective (fun a : Pt => a + x) := add_left_injective x
  simp only [substMark, normalizedVolume, fourierMark, hi.encard_image]
  rw [tsum_image (fun y : Pt => mFourier y θ) hi.injOn]
  simp_rw [mFourier_add]
  rw [tsum_mul_right]
  ring

theorem substMark_zero (L : ℕ) (β : ℝ≥0) (A : Finset Pt) :
    substMark L β 0 (A : Shape) = (normalizedVolume L β (A : Shape) : ℂ) := by
  have h : ∀ x : Pt, mFourier x (0 : UnitAddTorus (Fin 6)) = 1 := by
    intro x; simp [mFourier]
  rw [substMark_finset, normalizedVolume, encard_coe, ENNReal.toReal_natCast]
  simp only [h, Finset.sum_const, nsmul_eq_mul, mul_one]
  push_cast; rw [div_eq_inv_mul]

/-- The smoothed kernel is the frequency integral of a product of marks. -/
theorem approxContact_fourier (L : ℕ) (β : ℝ≥0) {d : ℝ} (hd : 0 < d) (A B : Finset Pt) :
    (approxContact L β d (A : Shape) (B : Shape) : ℂ) =
      ∫ w, conj (substMark L β (tor (corrLength L β) w) (A : Shape)) *
        substMark L β (tor (corrLength L β) w) (B : Shape) ∂gm d := by
  have := isFiniteMeasure_gm hd
  set ξ := corrLength L β
  have hpt : ∀ w, conj (substMark L β (tor ξ w) (A : Shape)) * substMark L β (tor ξ w) (B : Shape) =
      (((zetaReal L β : ℝ) : ℂ)^2)⁻¹ * ∑ u ∈ A, ∑ v ∈ B,
        wavePhase (ξ⁻¹ • latticeEuclid (v - u)) w := by
    intro w
    rw [substMark_finset, substMark_finset, map_mul, map_inv₀, Complex.conj_ofReal, map_sum]
    have : ∀ u v : Pt, wavePhase (ξ⁻¹ • latticeEuclid (v - u)) w =
        conj (mFourier u (tor ξ w)) * mFourier v (tor ξ w) := by
      intro u v
      rw [← mFourier_tor, sub_eq_add_neg, mFourier_add, mul_comm, ← mFourier_neg]
    simp_rw [this, ← Finset.mul_sum, ← Finset.sum_mul]
    ring
  have hint : ∀ y : Vec, Integrable (wavePhase y) (gm d) := fun y =>
    Integrable.of_bound (Gauss.continuous_wavePhase y).aestronglyMeasurable 1
      (Eventually.of_forall fun u => (Gauss.norm_wavePhase y u).le)
  simp_rw [hpt]
  rw [integral_const_mul, integral_finsetSum _ fun u _ => integrable_finsetSum _ fun v _ => hint _]
  simp_rw [integral_finsetSum _ fun v _ => hint _, integral_wavePhase hd]
  have hs : (∑' u : ((A : Finset Pt) : Shape), ∑' v : ((B : Finset Pt) : Shape),
      gauss d (ξ⁻¹ • latticeEuclid ((v : Pt) - (u : Pt)))) =
      ∑ u ∈ A, ∑ v ∈ B, gauss d (ξ⁻¹ • latticeEuclid (v - u)) := by
    rw [Finset.tsum_subtype' A fun u => ∑' v : ((B : Finset Pt) : Shape),
      gauss d (ξ⁻¹ • latticeEuclid ((v : Pt) - u))]
    exact Finset.sum_congr rfl fun u _ => Finset.tsum_subtype' B fun v =>
      gauss d (ξ⁻¹ • latticeEuclid (v - u))
  rw [approxContact, hs]
  push_cast
  rw [div_eq_inv_mul]

theorem approxContact_nonneg (L : ℕ) (β : ℝ≥0) (d : ℝ) (A B : Shape) :
    0 ≤ approxContact L β d A B :=
  div_nonneg (tsum_nonneg fun _ => tsum_nonneg fun _ => gauss_nonneg _ _) (sq_nonneg _)

end Z6.TwoPoint.Contact
end
