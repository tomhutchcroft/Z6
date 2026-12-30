module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Contact.Groups
public import Z6.TwoPoint.Contact.Fourier
public import Z6.Evolution.MarkResidualAndKernelIdentities

/-!
# The smoothed square
Source: `tp:square`, step 2.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Contact

/-- Countable Gaussian superpositions as frequency integrals. -/
theorem gauss_superposition {ι : Type*} [Countable ι] {d : ℝ} (hd : 0 < d) (c : ι → ℝ)
    (hc : Summable c) (h0 : ∀ i, 0 ≤ c i) (y : ι → Vec) :
    Summable (fun i => c i * gauss d (y i)) ∧
    ((∑' i, c i * gauss d (y i) : ℝ) : ℂ) = ∫ w, ∑' i, (c i : ℂ) * wavePhase (y i) w ∂gm d := by
  have := isFiniteMeasure_gm hd
  have hs : Summable (fun i => c i * gauss d (y i)) := by
    refine Summable.of_nonneg_of_le (fun i => mul_nonneg (h0 i) (gauss_nonneg _ _))
      (fun i => mul_le_mul_of_nonneg_left (gauss_le_gauss_zero d (y i)) (h0 i))
        (hc.mul_right (gauss d 0))
  refine ⟨hs, ?_⟩
  have hint : ∀ i, Integrable (fun w => (c i : ℂ) * wavePhase (y i) w) (gm d) := fun i =>
    (Integrable.of_bound (Gauss.continuous_wavePhase (y i)).aestronglyMeasurable 1
      (Eventually.of_forall fun u => (Gauss.norm_wavePhase (y i) u).le)).const_mul _
  have hn : ∀ i, ∫ w, ‖(c i : ℂ) * wavePhase (y i) w‖ ∂gm d = c i * gauss d 0 := by
    intro i
    simp only [norm_mul, Gauss.norm_wavePhase, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (h0 i),
      integral_const, smul_eq_mul, gm_mass hd]
    ring
  rw [← integral_tsum_of_summable_integral_norm hint (by simpa only [hn] using hc.mul_right _)]
  rw [Complex.ofReal_tsum]
  refine tsum_congr fun i => ?_
  rw [integral_const_mul, integral_wavePhase hd]
  push_cast; ring

theorem continuous_latticeSum {c : Pt → ℝ} (hc : Summable c) (h0 : ∀ i, 0 ≤ c i) (ξ : ℝ) :
    Continuous (fun w : Vec => ∑' x, (c x : ℂ) * mFourier x (tor ξ w)) := by
  refine continuous_tsum (fun x => continuous_const.mul
    ((mFourier x).continuous.comp (continuous_tor ξ))) hc fun x w => ?_
  simp [Complex.norm_real, Real.norm_of_nonneg (h0 x)]

theorem vol2 {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) :
    volumeMoment L β 2 = ENNReal.ofReal (chiReal L β * zetaReal L β) := by
  rw [← volumeSecondMoment_toReal_eq hb, volumeMoment_two, ENNReal.ofReal_toReal]
  rw [← volumeMoment_two]; exact (volumeMoment_lt_top hb 2).ne

theorem q_nonneg (L : ℕ) (β : ℝ≥0) (x : Pt) : 0 ≤ markedKernel L β x :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem hm_eq {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (x : Pt) :
    hm L β x = ENNReal.ofReal (chiReal L β * zetaReal L β) *
      ENNReal.ofReal (markedKernel L β x) := by
  have h2 : (volumeMoment L β 2).toReal = chiReal L β * zetaReal L β := by
    rw [vol2 hb, ENNReal.toReal_ofReal (mul_pos (chi_pos hb) (zeta_pos hb)).le]
  have hpos := mul_pos (chi_pos hb) (zeta_pos hb)
  have hle : hm L β x ≤ volumeMoment L β 2 := by
    rw [← Auxiliary75.volumeMarked_sum]; exact le_tsum (hm L β) x
  rw [← ENNReal.ofReal_mul hpos.le, markedKernel, h2, mul_div_cancel₀ _ hpos.ne',
    ENNReal.ofReal_toReal (hle.trans_lt (volumeMoment_lt_top hb 2)).ne]

theorem hasSum_q {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) : HasSum (markedKernel L β) 1 := by
  have hpos := mul_pos (chi_pos hb) (zeta_pos hb)
  have h1 : ∑' x, ENNReal.ofReal (markedKernel L β x) = 1 := by
    have h := Auxiliary75.volumeMarked_sum L β
    simp_rw [show ∀ x, volumeMarkedTwoPoint L β x = _ from hm_eq hb, ENNReal.tsum_mul_left,
      vol2 hb] at h
    have h0 : ENNReal.ofReal (chiReal L β * zetaReal L β) ≠ 0 := by simpa using hpos
    exact (ENNReal.mul_right_inj h0 ENNReal.ofReal_ne_top).mp (by rw [h, mul_one])
  have hs : Summable (markedKernel L β) := by
    have := ENNReal.summable_toReal (f := fun x => ENNReal.ofReal (markedKernel L β x))
      (by rw [h1]; exact ENNReal.one_ne_top)
    simpa only [ENNReal.toReal_ofReal (q_nonneg L β _)] using this
  have := hs.hasSum
  rwa [show ∑' x, markedKernel L β x = 1 by
    have := ENNReal.ofReal_tsum_of_nonneg (q_nonneg L β) hs
    rw [h1] at this
    exact (ENNReal.ofReal_eq_one.mp this)] at this

/-- Extended Gaussian on the scaled lattice. -/
def gE (ξ d : ℝ) (x : Pt) : ℝ≥0∞ := ENNReal.ofReal (gauss d (ξ⁻¹ • latticeEuclid x))

/-- The site sum of the smoothed kernel. -/
def sE (ξ d : ℝ) (A B : Shape) : ℝ≥0∞ := ∑' u : A, ∑' v : B, gE ξ d ((v : Pt) - u)

theorem approx_ofReal (L : ℕ) (β : ℝ≥0) (d : ℝ) (A B : Finset Pt) :
    ENNReal.ofReal (approxContact L β d (A : Shape) (B : Shape)) =
      ENNReal.ofReal ((zetaReal L β ^ 2)⁻¹) * sE (corrLength L β) d (A : Shape) (B : Shape) := by
  set ξ := corrLength L β
  have h1 : (∑' u : ((A : Finset Pt) : Shape), ∑' v : ((B : Finset Pt) : Shape),
      gauss d (ξ⁻¹ • latticeEuclid ((v : Pt) - (u : Pt)))) =
      ∑ u ∈ A, ∑ v ∈ B, gauss d (ξ⁻¹ • latticeEuclid (v - u)) := by
    rw [Finset.tsum_subtype' A fun u => ∑' v : ((B : Finset Pt) : Shape),
      gauss d (ξ⁻¹ • latticeEuclid ((v : Pt) - u))]
    exact Finset.sum_congr rfl fun u _ => Finset.tsum_subtype' B fun v =>
      gauss d (ξ⁻¹ • latticeEuclid (v - u))
  have h2 : sE ξ d (A : Shape) (B : Shape) = ∑ u ∈ A, ∑ v ∈ B, gE ξ d (v - u) := by
    rw [sE, Finset.tsum_subtype' A fun u => ∑' v : ((B : Finset Pt) : Shape),
      gE ξ d ((v : Pt) - u)]
    exact Finset.sum_congr rfl fun u _ => Finset.tsum_subtype' B fun v => gE ξ d (v - u)
  rw [approxContact, h1, h2, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_sum_of_nonneg fun u _ => Finset.sum_nonneg fun v _ => gauss_nonneg _ _]
  congr 1
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [ENNReal.ofReal_sum_of_nonneg fun v _ => gauss_nonneg _ _]
  rfl

theorem sE_shift (ξ d : ℝ) (A B : Shape) (x : Pt) :
    sE ξ d ((· + x) '' A) ((· + x) '' B) = sE ξ d A B := by
  have hi : Function.Injective (fun a : Pt => a + x) := add_left_injective x
  unfold sE
  rw [tsum_image (fun a : Pt => ∑' b : (· + x) '' B, gE ξ d ((b : Pt) - a)) hi.injOn]
  refine tsum_congr fun a => ?_
  rw [tsum_image (fun b : Pt => gE ξ d (b - (a + x))) hi.injOn]
  simp only [add_sub_add_right_eq_sub]

theorem ofReal_volume {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (A : Finset Pt) :
    ENNReal.ofReal (normalizedVolume L β (A : Shape)) =
      ENNReal.ofReal ((zetaReal L β)⁻¹) * ((A : Shape).encard : ℝ≥0∞) := by
  rw [normalizedVolume, encard_coe, ENNReal.toReal_natCast, div_eq_inv_mul,
    ENNReal.ofReal_mul (inv_nonneg.mpr (zeta_pos hb).le), ENNReal.ofReal_natCast]

/-- The label bound for the smoothed square. -/
theorem smeared_labels {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) (ξ d : ℝ) :
    ∫⁻ p : FPair, ((p.1 : Shape).encard : ℝ≥0∞) * ((p.2 : Shape).encard : ℝ≥0∞) *
      sE ξ d p.1 p.2 * sE ξ d p.1 p.2 ∂pairMeasure L β ≤
    ∑' q : Pt × Pt, hm L β q.1 * hm L β q.2 *
      ∑' x, gE ξ d x * gE ξ d (x + (q.2 - q.1)) := by
  have h1 : ∀ p : FPair, ((p.1 : Shape).encard : ℝ≥0∞) * ((p.2 : Shape).encard : ℝ≥0∞) *
      sE ξ d p.1 p.2 * sE ξ d p.1 p.2 = ∑' x, gE ξ d x * (shiftCount (p.1 : Shape) p.2 x *
        (((p.1 : Shape).encard : ℝ≥0∞) * ((p.2 : Shape).encard : ℝ≥0∞) * sE ξ d p.1 p.2)) := by
    intro p
    conv_lhs => rw [mul_comm]
    conv_lhs => enter [1]; rw [sE, ← sum_shiftCount (gE ξ d) (p.1 : Shape) (p.2 : Shape)]
    rw [← ENNReal.tsum_mul_right]
    exact tsum_congr fun x => mul_assoc _ _ _
  simp_rw [h1]
  rw [lintegral_tsum fun x => Measurable.of_discrete.aemeasurable]
  have h2 : ∀ x, ∫⁻ p : FPair, gE ξ d x * (shiftCount (p.1 : Shape) p.2 x *
      (((p.1 : Shape).encard : ℝ≥0∞) * ((p.2 : Shape).encard : ℝ≥0∞) * sE ξ d p.1 p.2))
        ∂pairMeasure L β ≤ ∑' q : Pt × Pt, gE ξ d x * (gE ξ d (x + (q.2 - q.1)) *
          (hm L β q.1 * hm L β q.2)) := by
    intro x
    rw [lintegral_const_mul _ Measurable.of_discrete, ENNReal.tsum_mul_left]
    gcongr
    rw [← pinE_eq hb x (fun A B : Shape => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * sE ξ d A B)]
    · refine (pinnedMean_sum_le hb x (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞)) (gE ξ d) _
        (mark_groups L β x)).trans (le_of_eq ?_)
      rw [_root_.tsum_prod' (f := fun q : Pt × Pt => gE ξ d (x + (q.2 - q.1)) *
        (hm L β q.1 * hm L β q.2))]
      refine tsum_congr fun u => ?_
      rw [← (Equiv.addRight x).tsum_eq]
      refine tsum_congr fun v => ?_
      simp only [Equiv.coe_addRight, add_sub_cancel_right]
      congr 2; abel
    · intro A B v
      have hi : Function.Injective (fun a : Pt => a + v) := add_left_injective v
      simp only [sE_shift, hi.encard_image]
  refine (tsum_le_tsum h2).trans (le_of_eq ?_)
  rw [tsum_comm]
  refine tsum_congr fun q => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  ring

/-- One lattice sum by the mesh estimate. -/
theorem mesh_pair : ∃ C : ℝ, 0 < C ∧ ∀ d ∈ Ioc (0 : ℝ) 1, ∀ ξ : ℝ, 0 < ξ → ξ⁻¹ ≤ d → ∀ y : Pt,
    ∑' x, gE ξ d x * gE ξ d (x + y) ≤ ENNReal.ofReal
      (ξ^6 * (gauss (Real.sqrt (d^2 + d^2)) (ξ⁻¹ • latticeEuclid y) + C * ξ⁻¹ / d^13)) := by
  obtain ⟨C, hC, h⟩ := meshEstimate
  refine ⟨C, hC, fun d hd ξ hξ hle y => ?_⟩
  set b : Vec := ξ⁻¹ • latticeEuclid y
  obtain ⟨hs, hm'⟩ := (h d hd).1 ξ⁻¹ ⟨inv_pos.mpr hξ, hle⟩ _ (Or.inr ⟨b, rfl⟩)
  have hlat : ∀ x : Pt, ξ⁻¹ • latticeEuclid (x + y) = ξ⁻¹ • latticeEuclid x + b := by
    intro x
    rw [← smul_add]
    congr 1
    ext i; simp [latticeEuclid]
  have h1 : ∀ x, gE ξ d x * gE ξ d (x + y) = ENNReal.ofReal
      (gauss d (ξ⁻¹ • latticeEuclid x) * gauss d (ξ⁻¹ • latticeEuclid x + b)) := by
    intro x
    rw [gE, gE, hlat, ENNReal.ofReal_mul (gauss_nonneg _ _)]
  simp_rw [h1]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun x => mul_nonneg (gauss_nonneg _ _) (gauss_nonneg _ _)) hs]
  apply ENNReal.ofReal_le_ofReal
  have hconv : (∫ x : Vec, gauss d x * gauss d (x + b)) = gauss (Real.sqrt (d^2 + d^2)) b := by
    have := (gaussianFormulas.1 d hd.1).2.2 d hd.1 (-b)
    rw [gauss_neg] at this
    rw [← this]
    refine integral_congr_ae (Eventually.of_forall fun x => ?_)
    simp only
    rw [← gauss_neg d (x + b)]
    congr 2; abel
  rw [hconv] at hm'
  have h2 := (abs_le.mp hm').2
  have h3 : ξ^6 * (ξ⁻¹^6 * ∑' x : Pt, gauss d (ξ⁻¹ • latticeEuclid x) *
      gauss d (ξ⁻¹ • latticeEuclid x + b)) =
      ∑' x : Pt, gauss d (ξ⁻¹ • latticeEuclid x) * gauss d (ξ⁻¹ • latticeEuclid x + b) := by
    rw [← mul_assoc, ← mul_pow, mul_inv_cancel₀ hξ.ne', one_pow, one_mul]
  rw [← h3]
  gcongr
  linarith

/-- The transform of a pair of independent `q`-displacements. -/
theorem q_square {L : ℕ} {β : ℝ≥0} (hb : Subcritical L β) {d : ℝ} (hd : 0 < d) (ξ : ℝ) :
    Summable (fun z : Pt × Pt => markedKernel L β z.1 * markedKernel L β z.2 *
      gauss d (ξ⁻¹ • latticeEuclid (z.2 - z.1))) ∧
    ∑' z : Pt × Pt, markedKernel L β z.1 * markedKernel L β z.2 *
      gauss d (ξ⁻¹ • latticeEuclid (z.2 - z.1)) =
      ∫ w, ‖markedKernelHat L β (tor ξ w)‖^2 ∂gm d := by
  have hq := hasSum_q hb
  have hqq : Summable (fun z : Pt × Pt => markedKernel L β z.1 * markedKernel L β z.2) :=
    hq.summable.mul_of_nonneg hq.summable (q_nonneg L β) (q_nonneg L β)
  obtain ⟨h1, h2⟩ := gauss_superposition hd
    (fun z : Pt × Pt => markedKernel L β z.1 * markedKernel L β z.2) hqq
    (fun z => mul_nonneg (q_nonneg L β _) (q_nonneg L β _))
    (fun z => ξ⁻¹ • latticeEuclid (z.2 - z.1))
  refine ⟨h1, ?_⟩
  have h3 : ∀ w, ∑' z : Pt × Pt, ((markedKernel L β z.1 * markedKernel L β z.2 : ℝ) : ℂ) *
      wavePhase (ξ⁻¹ • latticeEuclid (z.2 - z.1)) w =
      ((‖markedKernelHat L β (tor ξ w)‖^2 : ℝ) : ℂ) := by
    intro w
    have hn : Summable (fun x : Pt => ‖(markedKernel L β x : ℂ) * mFourier x (tor ξ w)‖) := by
      refine hq.summable.congr fun x => ?_
      simp [Real.norm_of_nonneg (q_nonneg L β x)]
    have hn' : Summable
      (fun x : Pt => ‖conj ((markedKernel L β x : ℂ) * mFourier x (tor ξ w))‖) := by
      simpa only [RCLike.norm_conj] using hn
    have h4 : markedKernelHat L β (tor ξ w) = ∑' x, (markedKernel L β x : ℂ) *
      mFourier x (tor ξ w) :=
      rfl
    have h5 : ((‖markedKernelHat L β (tor ξ w)‖^2 : ℝ) : ℂ) =
        conj (markedKernelHat L β (tor ξ w)) * markedKernelHat L β (tor ξ w) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h5, h4, Complex.conj_tsum, tsum_mul_tsum_of_summable_norm hn' hn]
    refine tsum_congr fun z => ?_
    rw [← mFourier_tor, sub_eq_add_neg, mFourier_add, mFourier_neg, map_mul, Complex.conj_ofReal]
    push_cast; ring
  simp_rw [h3] at h2
  rw [integral_complex_ofReal] at h2
  exact_mod_cast h2

/-- The smoothed square. Source: `tp:square`, step 2. -/
theorem smeared : ∃ C : ℝ, 0 < C ∧ ∀ (L : ℕ) (β : ℝ≥0), Subcritical L β → 0 < corrLength L β →
    ∀ d ∈ Ioc (0 : ℝ) 1, (corrLength L β)⁻¹ ≤ d →
    ∫⁻ p : FPair, ENNReal.ofReal (normalizedVolume L β p.1 * normalizedVolume L β p.2 *
      approxContact L β d p.1 p.2 ^ 2) ∂pairMeasure L β ≤
    ENNReal.ofReal (chiReal L β ^ 2 * corrLength L β ^ 6 / zetaReal L β ^ 4 *
      (∫ w, gw d w * ‖markedKernelHat L β (tor (corrLength L β) w)‖^2 ∂gm d +
        C * (corrLength L β)⁻¹ / d^13)) := by
  obtain ⟨C, hC, hmesh⟩ := mesh_pair
  refine ⟨C, hC, fun L β hb hξ d hd hle => ?_⟩
  set ξ := corrLength L β
  have hζ := zeta_pos hb
  have hχ := chi_pos hb
  have hdd : 0 < Real.sqrt (d^2 + d^2) := Real.sqrt_pos.mpr (by have := hd.1; positivity)
  have h1 : ∀ p : FPair, ENNReal.ofReal (normalizedVolume L β p.1 * normalizedVolume L β p.2 *
      approxContact L β d p.1 p.2 ^ 2) = ENNReal.ofReal ((zetaReal L β ^ 6)⁻¹) *
      (((p.1 : Shape).encard : ℝ≥0∞) * ((p.2 : Shape).encard : ℝ≥0∞) *
        sE ξ d p.1 p.2 * sE ξ d p.1 p.2) := by
    intro p
    have hv : ∀ A : Shape, 0 ≤ normalizedVolume L β A := fun A =>
      div_nonneg ENNReal.toReal_nonneg hζ.le
    rw [pow_two, ENNReal.ofReal_mul (mul_nonneg (hv _) (hv _)), ENNReal.ofReal_mul (hv _),
      ENNReal.ofReal_mul (approxContact_nonneg _ _ _ _ _), ofReal_volume hb, ofReal_volume hb,
      approx_ofReal]
    have hz6 : ENNReal.ofReal ((zetaReal L β ^ 6)⁻¹) = ENNReal.ofReal ((zetaReal L β)⁻¹) *
        ENNReal.ofReal ((zetaReal L β)⁻¹) * (ENNReal.ofReal ((zetaReal L β ^ 2)⁻¹) *
          ENNReal.ofReal ((zetaReal L β ^ 2)⁻¹)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      congr 1; field_simp
    rw [hz6]; ring
  simp_rw [h1]
  rw [lintegral_const_mul _ Measurable.of_discrete]
  set e : ℝ := C * ξ⁻¹ / d^13
  have he : 0 ≤ e := by have := hd.1; positivity
  obtain ⟨hs, hq⟩ := q_square hb hdd ξ
  have hqs := hasSum_q hb
  have hqq : HasSum (fun z : Pt × Pt => markedKernel L β z.1 * markedKernel L β z.2) 1 := by
    have hsum := hqs.summable.mul_of_nonneg hqs.summable (q_nonneg L β) (q_nonneg L β)
    have h := HasSum.mul hqs hqs hsum
    simpa using h
  have h2 : ∑' q : Pt × Pt, hm L β q.1 * hm L β q.2 * ∑' x, gE ξ d x * gE ξ d (x + (q.2 - q.1)) ≤
      ∑' q : Pt × Pt, ENNReal.ofReal ((chiReal L β * zetaReal L β)^2 * ξ^6 *
        (markedKernel L β q.1 * markedKernel L β q.2 * gauss (Real.sqrt (d^2 + d^2))
          (ξ⁻¹ • latticeEuclid (q.2 - q.1)) +
            markedKernel L β q.1 * markedKernel L β q.2 * e)) := by
    refine tsum_le_tsum fun q => ?_
    have := hmesh d hd ξ hξ hle (q.2 - q.1)
    calc _ ≤ hm L β q.1 * hm L β q.2 * ENNReal.ofReal (ξ^6 * (gauss (Real.sqrt (d^2 + d^2))
            (ξ⁻¹ • latticeEuclid (q.2 - q.1)) + C * ξ⁻¹ / d^13)) := by gcongr
      _ = _ := by
        rw [hm_eq hb, hm_eq hb]
        have q1 := q_nonneg L β q.1
        have q2 := q_nonneg L β q.2
        have g1 := gauss_nonneg (Real.sqrt (d^2 + d^2)) (ξ⁻¹ • latticeEuclid (q.2 - q.1))
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
  refine (mul_le_mul_right ((smeared_labels hb ξ d).trans h2) _).trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_tsum_of_nonneg, tsum_mul_left, (hs.tsum_add (hqq.summable.mul_right e)),
    hq, tsum_mul_right, hqq.tsum_eq, integral_gm_sqrt_two, ← ENNReal.ofReal_mul (by positivity)]
  · congr 1
    simp only [smul_eq_mul, one_mul]
    field_simp
  · intro q
    have q1 := q_nonneg L β q.1
    have q2 := q_nonneg L β q.2
    have g1 := gauss_nonneg (Real.sqrt (d^2 + d^2)) (ξ⁻¹ • latticeEuclid (q.2 - q.1))
    positivity
  · exact (hs.add (hqq.summable.mul_right e)).mul_left _

end Z6.TwoPoint.Contact
end
