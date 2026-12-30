module

public import Z6.TwoPoint.Contact.Fourier
public import Z6.TwoPoint.Library
public import Z6.Assembly.MomentGenerator

/-!
# The mixed term
Source: `tp:square`, step 1. The bracket of `|A||B|W(A,B) K_d(A,B)` is
the frequency integral of the operator form of the marks `Z_A X_w(A)`.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Contact

/-- Real weight `|A||B|W(A,B)`. -/
def Rw (L : ℕ) (A B : Shape) : ℝ := sizeR A * sizeR B * contact L A B

/-- The operator form of the marks at the wave vector `w/ξ`. -/
def form (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℂ :=
  clusterInner L β (substMark L β θ) (contactOperator L β (substMark L β θ))

theorem sizeR_coe (A : Finset Pt) : sizeR (A : Shape) = A.card := by
  rw [sizeR, encard_coe, ENNReal.toReal_natCast]

theorem Rw_nonneg (L : ℕ) (A B : Shape) : 0 ≤ Rw L A B :=
  mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

theorem mergeRate_ne_top (L : ℕ) (A B : Finset Pt) : mergeRate L (A : Shape) (B : Shape) ≠ ⊤ := by
  rw [mergeRate, Finset.tsum_subtype' A fun a => ∑' b : ((B : Finset Pt) : Shape),
    ENNReal.ofReal (interaction L ((b : Pt) - a))]
  refine ENNReal.sum_ne_top.mpr fun a _ => ?_
  rw [Finset.tsum_subtype' B fun b => ENNReal.ofReal (interaction L (b - a))]
  exact ENNReal.sum_ne_top.mpr fun b _ => ENNReal.ofReal_ne_top

theorem vol_nonneg {L : ℕ} {β : ℝ≥0} (hz : 0 < zetaReal L β) (A : Shape) :
    0 ≤ normalizedVolume L β A := div_nonneg ENNReal.toReal_nonneg hz.le

/-- The marked weight is integrable. -/
theorem integrable_marked {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : Subcritical L β)
    (hz : 0 < zetaReal L β) :
    Integrable (fun p : FPair => Rw L p.1 p.2 *
      (normalizedVolume L β p.1 * normalizedVolume L β p.2))
      (pairMeasure L β) := by
  refine ⟨Measurable.of_discrete.aestronglyMeasurable, ?_⟩
  have h := (moment_generator hL hb).1 3 (by norm_num) |>.1
  have h' : ∫⁻ p : FPair, mergeRate L (p.1 : Shape) p.2 *
      ((((p.1 : Shape).encard : ℝ≥0∞) + ((p.2 : Shape).encard : ℝ≥0∞))^(3+1) -
        (((p.1 : Shape).encard : ℝ≥0∞)^(3+1) + ((p.2 : Shape).encard : ℝ≥0∞)^(3+1)))
          ∂pairMeasure L β < ⊤ := by
    rw [← pairMass_eq hb fun A B : Shape => mergeRate L A B *
      (((A.encard : ℝ≥0∞) + (B.encard : ℝ≥0∞))^(3+1) -
        ((A.encard : ℝ≥0∞)^(3+1) + (B.encard : ℝ≥0∞)^(3+1)))]
    exact h
  have hle : ∀ p : FPair, ‖Rw L p.1 p.2 * (normalizedVolume L β p.1 * normalizedVolume L β p.2)‖ₑ ≤
      ENNReal.ofReal ((zetaReal L β ^ 2)⁻¹) * (mergeRate L (p.1 : Shape) p.2 *
      ((((p.1 : Shape).encard : ℝ≥0∞) + ((p.2 : Shape).encard : ℝ≥0∞))^(3+1) -
        (((p.1 : Shape).encard : ℝ≥0∞)^(3+1) + ((p.2 : Shape).encard : ℝ≥0∞)^(3+1)))) := by
    intro p
    have hnn : 0 ≤ Rw L p.1 p.2 * (normalizedVolume L β p.1 * normalizedVolume L β p.2) :=
      mul_nonneg (Rw_nonneg _ _ _) (mul_nonneg (vol_nonneg hz _) (vol_nonneg hz _))
    have e1 : Rw L p.1 p.2 * (normalizedVolume L β p.1 * normalizedVolume L β p.2) =
        (zetaReal L β ^ 2)⁻¹ * (contact L p.1 p.2 * ((p.1.card:ℝ)^2 * (p.2.card:ℝ)^2)) := by
      rw [Rw, sizeR_coe, sizeR_coe, normalizedVolume, normalizedVolume, encard_coe, encard_coe,
        ENNReal.toReal_natCast, ENNReal.toReal_natCast]
      field_simp
    rw [Real.eNorm_of_nonneg hnn, e1, ENNReal.ofReal_mul (by positivity),
      ENNReal.ofReal_mul (by exact ENNReal.toReal_nonneg)]
    gcongr
    · exact ENNReal.ofReal_toReal_le
    · rw [encard_coe, encard_coe]
      have h1 : ENNReal.ofReal ((p.1.card:ℝ)^2 * (p.2.card:ℝ)^2) =
          ((p.1.card^2 * p.2.card^2 : ℕ) : ℝ≥0∞) := by
        rw [← ENNReal.ofReal_natCast]; push_cast; rfl
      rw [h1]
      have h2 : p.1.card^2 * p.2.card^2 + (p.1.card^4 + p.2.card^4) ≤ (p.1.card + p.2.card)^4 := by
        have : (p.1.card + p.2.card)^4 = p.1.card^2 * p.2.card^2 + (p.1.card^4 + p.2.card^4) +
          (4 * p.1.card^3 * p.2.card + 5 * p.1.card^2 * p.2.card^2 +
            4 * p.1.card * p.2.card^3) := by
          ring
        omega
      refine ENNReal.le_sub_of_add_le_right ?_ (by exact_mod_cast h2)
      exact_mod_cast ENNReal.natCast_ne_top (p.1.card^4 + p.2.card^4)
  refine (lintegral_mono hle).trans_lt ?_
  rw [lintegral_const_mul _ Measurable.of_discrete]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top h'

theorem mark_sq_finite {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (hz : 0 < zetaReal L β)
    (θ : UnitAddTorus (Fin 6)) :
    volumeBiased L β (fun K => (‖substMark L β θ K‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
  rw [volumeBiased]
  refine ENNReal.div_lt_top ?_ (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hle : ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * (‖substMark L β θ (cluster ω 0)‖₊ : ℝ≥0∞)^2
      ∂percolationMeasure L β ≤ ENNReal.ofReal ((zetaReal L β)⁻¹)^2 * volumeMoment L β 3 := by
    rw [volumeMoment, ← lintegral_const_mul _ (measurable_encard_cluster.pow_const 3)]
    refine lintegral_mono_ae ?_
    filter_upwards [ae_all_clusters_finite hb] with ω hω
    obtain ⟨A, hA⟩ : ∃ A : Finset Pt, cluster ω 0 = (A : Shape) := ⟨(hω 0).toFinset, by simp⟩
    rw [hA]
    have h1 : (‖substMark L β θ (A : Shape)‖₊ : ℝ≥0∞) ≤
        ENNReal.ofReal ((zetaReal L β)⁻¹) * ((A : Shape).encard : ℝ≥0∞) := by
      have := norm_substMark_le L hz θ A
      rw [← eNorm_eq_nnNorm, ← ofReal_norm]
      refine (ENNReal.ofReal_le_ofReal this).trans (le_of_eq ?_)
      rw [normalizedVolume, encard_coe, ENNReal.toReal_natCast, div_eq_inv_mul,
        ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
    calc _ ≤ ((A : Shape).encard : ℝ≥0∞) *
        (ENNReal.ofReal ((zetaReal L β)⁻¹) * ((A : Shape).encard : ℝ≥0∞))^2 := by gcongr
      _ = _ := by ring
  exact (hle.trans_lt (ENNReal.mul_lt_top (by finiteness) (volumeMoment_lt_top hb 3))).ne

/-- The operator form is a pair bracket. -/
theorem form_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : Subcritical L β) (hz : 0 < zetaReal L β)
    (θ : UnitAddTorus (Fin 6)) :
    form L β θ = ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹ *
      ∫ p : FPair, (Rw L p.1 p.2 : ℂ) * (conj (substMark L β θ p.1) * substMark L β θ p.2)
        ∂pairMeasure L β := by
  have h := (contactOperator_self_adjoint hL hb θ (substMark L β θ) (substMark L β θ)
    (fun x A => substMark_shift L β θ x A) (fun x A => substMark_shift L β θ x A)
    (mark_sq_finite hb hz θ) (mark_sq_finite hb hz θ)).2
  rw [form, clusterInner, h]
  congr 1
  rw [← rootBracketComplex_eq hb fun A B : Shape =>
    (Rw L A B : ℂ) * (conj (substMark L β θ A) * substMark L β θ B)]
  · simp only [Rw, sizeR, contact, Complex.ofReal_mul]
  · refine lt_of_le_of_lt (lintegral_mono fun p => ?_) (integrable_marked hL hb hz).2
    rw [← ofReal_norm, ← ofReal_norm]
    refine ENNReal.ofReal_le_ofReal ?_
    simp only [norm_mul, RCLike.norm_conj, Complex.norm_real]
    gcongr
    · exact (norm_substMark_le L hz θ p.1).trans (le_abs_self _)
    · exact (norm_substMark_le L hz θ p.2).trans (le_abs_self _)

/-- The operator form is largest at zero frequency. -/
theorem norm_form_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : Subcritical L β) (hz : 0 < zetaReal L β)
    (θ : UnitAddTorus (Fin 6)) : ‖form L β θ‖ ≤ ‖form L β 0‖ := by
  rw [form_eq hL hb hz, form_eq hL hb hz, norm_mul, norm_mul]
  gcongr
  have h0 : ∫ p : FPair, (Rw L p.1 p.2 : ℂ) * (conj (substMark L β 0 p.1) * substMark L β 0 p.2)
      ∂pairMeasure L β = ((∫ p : FPair, Rw L p.1 p.2 *
        (normalizedVolume L β p.1 * normalizedVolume L β p.2) ∂pairMeasure L β : ℝ) : ℂ) := by
    rw [← integral_complex_ofReal]
    refine integral_congr_ae (Eventually.of_forall fun p => ?_)
    simp only [substMark_zero, Complex.conj_ofReal]; push_cast; ring
  rw [h0, Complex.norm_real]
  refine le_trans ?_ (le_abs_self _)
  refine norm_integral_le_of_norm_le (integrable_marked hL hb hz) (Eventually.of_forall fun p => ?_)
  rw [norm_mul, norm_mul, RCLike.norm_conj, Complex.norm_real,
    Real.norm_of_nonneg (Rw_nonneg _ _ _)]
  have := Rw_nonneg L p.1 p.2
  gcongr
  · exact vol_nonneg hz _
  · exact norm_substMark_le L hz θ p.1
  · exact norm_substMark_le L hz θ p.2

/-- The mixed term. Source: `tp:square`, step 1. -/
theorem mixed {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : Subcritical L β) (hz : 0 < zetaReal L β)
    (hG : 0 < flowG L β) {d : ℝ} (hd : 0 < d) :
    Integrable (fun p : FPair => Rw L p.1 p.2 * approxContact L β d p.1 p.2) (pairMeasure L β) ∧
    Integrable (fun w => form L β (tor (corrLength L β) w)) (gm d) ∧
    ((∫ p : FPair, Rw L p.1 p.2 * approxContact L β d p.1 p.2 ∂pairMeasure L β : ℝ) : ℂ) =
      ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ) *
        ∫ w, form L β (tor (corrLength L β) w) ∂gm d := by
  have := isFiniteMeasure_gm hd
  set ξ := corrLength L β
  let Φ : FPair × Vec → ℂ := fun z => (Rw L z.1.1 z.1.2 : ℂ) *
    (conj (substMark L β (tor ξ z.2) z.1.1) * substMark L β (tor ξ z.2) z.1.2)
  have hc : ∀ A : Finset Pt, Continuous (fun w : Vec => substMark L β (tor ξ w) (A : Shape)) := by
    intro A
    simp_rw [substMark_finset]
    exact continuous_const.mul (continuous_finsetSum _ fun x _ =>
      (mFourier x).continuous.comp (continuous_tor ξ))
  have hmeas : Measurable Φ := by
    refine measurable_from_prod_countable_right fun p => ?_
    have h : Continuous fun w : Vec => (Rw L p.1 p.2 : ℂ) *
        (conj (substMark L β (tor ξ w) p.1) * substMark L β (tor ξ w) p.2) :=
      continuous_const.mul ((Complex.continuous_conj.comp (hc p.1)).mul (hc p.2))
    exact h.measurable
  have hbound : ∀ z : FPair × Vec, ‖Φ z‖ ≤ Rw L z.1.1 z.1.2 *
      (normalizedVolume L β z.1.1 * normalizedVolume L β z.1.2) := by
    intro z
    simp only [Φ, norm_mul, RCLike.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg (Rw_nonneg _ _ _)]
    have := Rw_nonneg L z.1.1 z.1.2
    gcongr
    · exact vol_nonneg hz _
    · exact norm_substMark_le L hz _ _
    · exact norm_substMark_le L hz _ _
  have hΦ : Integrable Φ ((pairMeasure L β).prod (gm d)) :=
    ((integrable_marked hL hb hz).comp_fst (gm d)).mono' hmeas.aestronglyMeasurable
      (Eventually.of_forall hbound)
  have hin : ∀ p : FPair, ∫ w, Φ (p, w) ∂gm d =
      ((Rw L p.1 p.2 * approxContact L β d p.1 p.2 : ℝ) : ℂ) := by
    intro p
    simp only [Φ]
    rw [integral_const_mul, ← approxContact_fourier L β hd]
    push_cast; ring
  have hG' : ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ) ≠ 0 := by
    have : 0 < chiReal L β := chiReal_pos (by simpa [Subcritical] using hb)
    exact_mod_cast (by positivity : flowG L β * chiReal L β ^ 2 ≠ 0)
  have hf : ∀ w, ∫ p : FPair, Φ (p, w) ∂pairMeasure L β =
      ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ) * form L β (tor ξ w) := by
    intro w
    rw [form_eq hL hb hz, ← mul_assoc, mul_inv_cancel₀ hG', one_mul]
  have h1 := hΦ.integral_prod_left
  have h2 := hΦ.integral_prod_right
  simp only [hin] at h1
  simp only [hf] at h2
  refine ⟨by simpa using h1.re, ?_, ?_⟩
  · have := h2.const_mul (((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹)
    refine this.congr (Eventually.of_forall fun w => ?_)
    simp only
    rw [← mul_assoc, inv_mul_cancel₀ hG', one_mul]
  · rw [← integral_const_mul, ← integral_complex_ofReal]
    simp only [← hin, ← hf]
    exact integral_integral_swap hΦ

end Z6.TwoPoint.Contact
end
