module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.RootedLaw
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Foundations.UniformIntegrability
import Z6.Model.Monotonicity
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Spatial.ConditionalSecondPlaneWaveAux

/-!
# High derivative bound for the conditional second moment

The order-24 derivative of a characteristic function along a unit vector is bounded by the
order-24 radial moment. The square of the seed's averaged order-24 displacement is controlled by
its averaged order-48 displacement.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary92

abbrev Site := Fin 6 → ℤ
private abbrev Space := EuclideanSpace ℝ (Fin 6)

private theorem directional_fourier {μ : Measure Space} [IsFiniteMeasure μ]
    {e : Space} (he : ‖e‖ = 1)
    (hm : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 24) ∂μ) < ⊤) :
    let f := fun r : ℝ => ∫ x, Complex.exp ((inner ℝ (r • e) x : ℝ) * Complex.I) ∂μ
    ContDiff ℝ ((24 : ℕ) : WithTop ℕ∞) f ∧ ∀ r : ℝ,
      ‖iteratedDeriv 24 f r‖ₑ ≤ ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 24) ∂μ := by
  let ν := μ.map (fun x => inner ℝ e x)
  have hmν (x : Space) : ‖inner ℝ e x‖ ≤ ‖x‖ := by
    simpa only [he, one_mul, Real.norm_eq_abs] using abs_real_inner_le_norm e x
  have hmeas : Measurable (fun x : Space => inner ℝ e x) := by fun_prop
  let : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ (fun x => inner ℝ e x)
  have hpow : (∫⁻ y, ENNReal.ofReal (‖y‖ ^ 24) ∂ν) ≤
      ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 24) ∂μ := by
    rw [lintegral_map (by fun_prop) hmeas]
    exact lintegral_mono fun x =>
      ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hmν x) _)
  have hid : MemLp id (24 : ℕ) ν := by
    have hme : AEStronglyMeasurable (id : ℝ → ℝ) ν := continuous_id.aestronglyMeasurable
    apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top (by norm_num) (by simp) hme).2
    simpa only [id_eq, ENNReal.toReal_natCast, ENNReal.rpow_natCast, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _)] using hpow.trans_lt hm
  have hf : (fun r : ℝ => ∫ x, Complex.exp ((inner ℝ (r • e) x : ℝ) * Complex.I) ∂μ) =
      charFun ν := by
    ext r : 1
    rw [charFun_apply_real, integral_map hmeas.aemeasurable (by fun_prop)]
    simp only [real_inner_smul_left, Complex.ofReal_mul]
  dsimp only
  rw [hf]
  refine ⟨contDiff_charFun hid, fun r => ?_⟩
  rw [iteratedDeriv_charFun hid]
  have hI : ‖Complex.I‖ₑ = 1 := by simp [← ofReal_norm]
  simp only [eNorm_mul, eNorm_pow, hI, one_pow, one_mul]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  refine le_trans (lintegral_mono fun y => ?_) hpow
  rw [eNorm_mul, eNorm_pow, ← ofReal_norm (x := (y : ℂ)), Complex.norm_real,
    ← ENNReal.ofReal_pow (norm_nonneg _)]
  have hexp : ‖Complex.exp ((r : ℂ) * (y : ℂ) * Complex.I)‖ₑ = 1 := by
    rw [← ofReal_norm, Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  rw [hexp, mul_one]

private theorem seed_lintegral_moment (L : ℕ) (s t : ℝ≥0) (A : Finset Site) (p : ℕ) :
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂seedMeasure L s t A) =
      ENNReal.ofReal ((corrLength L t)⁻¹ ^ p) * seedSpatialMoment L s t p A := by
  classical
  unfold seedMeasure seedSpatialMoment
  rw [lintegral_sum_measure, tsum_prod']
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul, norm_smul,
    Real.norm_of_nonneg (inv_nonneg.mpr (corrLength_nonneg L t)), mul_pow,
    ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr (corrLength_nonneg L t)) _)]
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_coe_sort, tsum_fintype]
  apply Finset.sum_congr rfl
  intro a ha
  simp only [← ENNReal.tsum_mul_left]
  apply tsum_congr
  intro v
  simp only [div_eq_mul_inv]
  let weight := ENNReal.ofReal (‖latticeEuclid (v - (a : Site))‖ ^ p)
  change _ * (_ * weight) = _ * (_ * (weight * _))
  ac_rfl

private theorem seed_finite {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) : IsFiniteMeasure (seedMeasure L s t A) := by
  classical
  constructor
  rw [← lintegral_one, show (fun _ : Space => (1 : ℝ≥0∞)) =
    (fun x : Space => ENNReal.ofReal (‖x‖ ^ (0 : ℕ))) by simp, seed_lintegral_moment]
  simp only [pow_zero, ENNReal.ofReal_one, one_mul]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [seedSpatialMoment]
  rw [Auxiliary57.seedSpatialMoment_zero_eq_exterior L s t A hA]
  have hχs := susceptibility_lt_top hs
  have hχt := (zero_lt_one.trans_le (one_le_susceptibility L t)).ne'
  have hcard : (A.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hA.card_ne_zero
  have hext := Auxiliary57.exterior_total_lt_top hL (b := s) ht A
  finiteness

-- The entry-history moment bounds are statements about real tsums. Subcritical uniform
-- integrability supplies summability before the real and extended moments are identified.
private theorem summable_twoPoint_moment {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    Summable (fun x : Site => ‖latticeEuclid x‖ ^ p * normalizedTwoPoint L b x) := by
  let w (x : Site) := ENNReal.ofReal (‖latticeEuclid x‖ ^ p)
  let F (ω : Bond → Bool) := ∑' x : cluster ω 0, w x
  have hF (ω : Bond → Bool) : F ω =
      ∑' x : Site, {η : Bond → Bool | x ∈ cluster η 0}.indicator (fun _ => w x) ω := by
    change (∑' x : cluster ω 0, w x) = _
    rw [tsum_subtype]
    exact tsum_congr fun _ => rfl
  have hmeas : Measurable F := by
    simp_rw [funext hF]
    exact Measurable.tsum fun x => measurable_const.indicator (measurableSet_mem_cluster x)
  have htend := (subcritical_uniform_integrability hL hb).2.2 p
  obtain ⟨N, hN⟩ := (htend.eventually (gt_mem_nhds (show (0 : ℝ≥0∞) < 1 by simp))).exists
  have htail : (∫⁻ ω in {ω | (N : ℝ≥0∞) ≤ F ω}, F ω ∂percolationMeasure L b) < 1 :=
    lt_of_le_of_lt (le_iSup_of_le b (by
      refine le_iSup_of_le (show b ≤ b from le_rfl) ?_
      rfl)) hN
  have hfin : (∫⁻ ω, F ω ∂percolationMeasure L b) < ⊤ := by
    let S := {ω | (N : ℝ≥0∞) ≤ F ω}
    have hS : MeasurableSet S := measurableSet_le measurable_const hmeas
    have hle : (∫⁻ ω in Sᶜ, F ω ∂percolationMeasure L b) ≤ (N : ℝ≥0∞) := by
      calc
        _ ≤ ∫⁻ _ in Sᶜ, (N : ℝ≥0∞) ∂percolationMeasure L b :=
          setLIntegral_mono' hS.compl fun _ hω => le_of_not_ge hω
        _ ≤ _ := by
          rw [setLIntegral_const]
          exact mul_le_of_le_one_right zero_le prob_le_one
    rw [← lintegral_add_compl F hS]
    exact ENNReal.add_lt_top.2 ⟨htail.trans (by simp), hle.trans_lt (ENNReal.natCast_lt_top N)⟩
  simp_rw [hF] at hfin
  rw [lintegral_tsum fun x =>
    (measurable_const.indicator (measurableSet_mem_cluster x)).aemeasurable] at hfin
  simp_rw [lintegral_indicator_const (measurableSet_mem_cluster _)] at hfin
  change (∑' x, w x * twoPoint L b x) < ⊤ at hfin
  have hs := (ENNReal.summable_toReal hfin.ne).div_const (chiReal L b)
  simpa only [w, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _),
    normalizedTwoPoint, mul_div_assoc] using hs

private noncomputable def twoPointDisplacement (L : ℕ) (b : ℝ≥0) : Measure Space :=
  Measure.sum fun x : Site =>
    ENNReal.ofReal (normalizedTwoPoint L b x) •
      Measure.dirac ((corrLength L b)⁻¹ • latticeEuclid x)

private theorem twoPointDisplacement_finite {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : IsFiniteMeasure (twoPointDisplacement L b) := by
  constructor
  simp only [twoPointDisplacement, Measure.sum_apply _ MeasurableSet.univ, smul_apply,
    Measure.dirac_apply_of_mem (Set.mem_univ _), smul_eq_mul, mul_one]
  rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L b)
    (summable_normalizedTwoPoint hb)]
  exact ENNReal.ofReal_lt_top

private theorem twoPointDisplacement_moment {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    (∫⁻ x, ENNReal.ofReal (‖x‖ ^ p) ∂twoPointDisplacement L b) =
      ENNReal.ofReal (twoPointMoment L b p / corrLength L b ^ p) := by
  simp only [twoPointDisplacement, lintegral_sum_measure, lintegral_smul_measure, lintegral_dirac,
    smul_eq_mul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (corrLength_nonneg L b))]
  simp_rw [← ENNReal.ofReal_mul (normalizedTwoPoint_nonneg L b _)]
  have heq (x : Site) : normalizedTwoPoint L b x * ((corrLength L b)⁻¹ * ‖latticeEuclid x‖) ^ p =
      (corrLength L b ^ p)⁻¹ * (‖latticeEuclid x‖ ^ p * normalizedTwoPoint L b x) := by
    rw [mul_pow, inv_pow]
    ring
  simp_rw [heq]
  rw [← ENNReal.ofReal_tsum_of_nonneg
    (fun i => mul_nonneg (inv_nonneg.mpr (pow_nonneg (corrLength_nonneg L b) _))
      (mul_nonneg (pow_nonneg (norm_nonneg _) _) (normalizedTwoPoint_nonneg L b i)))
    ((summable_twoPoint_moment hL hb p).mul_left _), tsum_mul_left]
  congr 1
  rw [twoPointMoment, div_eq_mul_inv, mul_comm]

-- The phase computation is the one used in Z6.Defs.Sec10.phase_rescaledTorusFrequency.
private theorem twoPoint_phase {ξ : ℝ} (hξ : 0 < ξ) (w : Space) (x : Site) :
    mFourier x (fun l => ((w l / (2 * Real.pi * ξ) : ℝ) : UnitAddCircle)) =
      Complex.exp ((inner ℝ w (ξ⁻¹ • latticeEuclid x) : ℝ) * Complex.I) := by
  rw [real_inner_comm]
  simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one]
  rw [← Complex.exp_sum]
  congr 1
  rw [PiLp.inner_apply, Complex.ofReal_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [RCLike.inner_apply, conj_trivial, latticeEuclid, PiLp.smul_apply, smul_eq_mul]
  push_cast
  have hπ : (↑Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hξ' : (ξ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
  field_simp

private theorem twoPoint_fourier {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L b) (w : Space) :
    (∫ x, Complex.exp ((inner ℝ w x : ℝ) * Complex.I) ∂twoPointDisplacement L b) =
      (phi L b (fun l => ((w l / (2 * Real.pi * corrLength L b) : ℝ) : UnitAddCircle)) : ℂ) := by
  rw [← phiHat_eq_ofReal_phi, phiHat, twoPointDisplacement]
  rw [integral_sum_dirac_eq_tsum (fun _ => ENNReal.ofReal_ne_top)]
  · refine tsum_congr fun z => ?_
    rw [twoPoint_phase hξ, ENNReal.toReal_ofReal (normalizedTwoPoint_nonneg L b z),
      Complex.real_smul, smul_eq_mul]
  · simpa [Complex.norm_exp, Complex.mul_re, Complex.mul_im,
      ENNReal.toReal_ofReal (normalizedTwoPoint_nonneg L b _)] using summable_normalizedTwoPoint hb

theorem sigmaMoment_nonneg (L : ℕ) (b : ℝ≥0) (p : ℕ) (hG : 0 ≤ flowG L b) :
    0 ≤ sigmaMoment L b p := by
  classical
  apply tsum_nonneg
  intro z
  have hm : Monotone (fun β : ℝ => (twoPoint L β.toNNReal z).toReal) := by
    intro x y hxy
    apply ENNReal.toReal_mono (twoPoint_ne_top L _ z)
    rw [twoPoint_eq_lintegral, twoPoint_eq_lintegral]
    apply lintegral_cluster_mono L (Real.toNNReal_le_toNNReal hxy)
      (measurable_one.indicator (measurableSet_mem z))
    intro A B hAB
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    by_cases hz : z ∈ A
    · simp [hz, hAB hz]
    · simp [hz]
  exact mul_nonneg (pow_nonneg (norm_nonneg _) _)
    (div_nonneg (hm.monotoneOn _).derivWithin_nonneg (mul_nonneg hG (sq_nonneg _)))

theorem corrLength_pos {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb₀ : 0 < (b : ℝ))
    (hb : (b : ℝ≥0∞) < criticalIntensity L) : 0 < corrLength L b := by
  have hS := flowS_pos hL hb₀ (by simpa using hb)
  rw [flowS] at hS
  apply Real.sqrt_pos_of_pos
  by_contra! hx
  exact hS.not_ge (div_nonpos_of_nonpos_of_nonneg hx ENNReal.toReal_nonneg)

-- The volume tree bound gives V ≤ 1 (also used in Z6.Evolution.StoppedCrudeVolumeMomentInduction).
theorem window_G_upper {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hb₀ : 1 / 2 ≤ (b : ℝ)) (hV : (b : ℝ) ^ 2 * flowG L b ^ 2 ≤ flowV L b) :
    flowG L b ≤ 2 := by
  have hχ : 0 < chiReal L b := chiReal_pos (by simpa using hb)
  have htree := volumeMoment_le_tree L b (k := 2) (by decide)
  change volumeMoment L b 2 ≤ (1 : ℕ) * susceptibility L b ^ 3 at htree
  simp only [Nat.cast_one, one_mul, volumeMoment_two] at htree
  have hm := ENNReal.toReal_mono (ENNReal.pow_ne_top (susceptibility_lt_top hb).ne) htree
  rw [volumeSecondMoment_toReal_eq hb, ENNReal.toReal_pow, ← chiReal_coe] at hm
  have hV₁ : flowV L b ≤ 1 := by
    apply (div_le_one (sq_pos_of_pos hχ)).2
    apply le_of_mul_le_mul_left (a := chiReal L b) _ hχ
    simpa only [pow_succ, mul_comm] using hm
  have hbt : (1 / 2 : ℝ) ^ 2 ≤ (b : ℝ) ^ 2 := by gcongr
  nlinarith [mul_le_mul_of_nonneg_right hbt (sq_nonneg (flowG L b))]

noncomputable def pairMoment (p : ℕ) (A : Finset Site) : ℝ :=
  (∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ p) / (A.card : ℝ) ^ 2

private theorem pairMoment_nonneg (p : ℕ) (A : Finset Site) : 0 ≤ pairMoment p A := by
  unfold pairMoment
  positivity

theorem ofReal_pairMoment (p : ℕ) (A : Finset Site) :
    ENNReal.ofReal (pairMoment p A) =
      ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
        ∑ u ∈ A, ∑ v ∈ A, ENNReal.ofReal (‖latticeEuclid (u - v)‖ ^ p) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp [pairMoment]
  rw [pairMoment, ENNReal.ofReal_div_of_pos (pow_pos (by exact_mod_cast hA.card_pos) _),
    ENNReal.ofReal_pow (Nat.cast_nonneg _), ENNReal.ofReal_natCast, div_eq_mul_inv, mul_comm]
  congr 1
  rw [ENNReal.ofReal_sum_of_nonneg (fun u _ => Finset.sum_nonneg fun v _ =>
    pow_nonneg (norm_nonneg (latticeEuclid (u - v))) p)]
  exact Finset.sum_congr rfl fun u _ =>
    ENNReal.ofReal_sum_of_nonneg (fun v _ => pow_nonneg (norm_nonneg (latticeEuclid (u - v))) p)

private theorem pairMoment_sq_le (A : Finset Site) :
    pairMoment 24 A ^ 2 ≤ pairMoment 48 A := by
  have h := sum_div_card_sq_le_sum_sq_div_card (s := A ×ˢ A)
    (f := fun z => ‖latticeEuclid (z.1 - z.2)‖ ^ (24 : ℕ))
  simp only [Finset.sum_product, Finset.card_product, Nat.cast_mul, ← pow_two (A.card : ℝ),
    ← pow_mul, Nat.reduceMul] at h
  exact h

theorem earlier_moment_bound {x y d a g W K₀ C₀ m : ℝ}
    (hd : 0 < d) (hd₁ : d ≤ 1)
    (ha : 0 < a) (hg : a * d ≤ g) (hW : 0 ≤ W)
    (hxy : x ^ 2 ≤ (1 + W) * d ^ 2 * y ^ 2)
    (hK : 0 ≤ K₀) (hC : 0 ≤ C₀)
    (hm : m ≤ K₀ * x ^ 48 ∨ m ≤ C₀ * x ^ 48 / g ^ 23) :
    m ≤ (K₀ * (1 + W) ^ 24 + C₀ * ((1 + W) ^ 24 / a ^ 23)) * y ^ 48 := by
  have hX : x ^ 48 ≤ (1 + W) ^ 24 * d ^ 48 * y ^ 48 := by
    have h := pow_le_pow_left₀ (sq_nonneg x) hxy 24
    simpa only [← pow_mul, mul_pow, Nat.reduceMul] using h
  have hW' : 0 ≤ (1 + W) ^ 24 := by positivity
  have hg' : 0 < g := (mul_pos ha hd).trans_le hg
  rcases hm with hm | hm
  · calc
      m ≤ K₀ * x ^ 48 := hm
      _ ≤ K₀ * ((1 + W) ^ 24 * d ^ 48 * y ^ 48) := by gcongr
      _ ≤ K₀ * ((1 + W) ^ 24 * 1 * y ^ 48) := by
        gcongr
        exact pow_le_one₀ hd.le hd₁
      _ ≤ _ := by
        rw [mul_one, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (by positivity)) (by positivity)
  · have hdG : d ^ 48 ≤ g ^ 23 / a ^ 23 := by
      apply (le_div_iff₀ (pow_pos ha _)).2
      rw [mul_comm]
      calc
        a ^ 23 * d ^ 48 ≤ a ^ 23 * d ^ 23 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hd.le hd₁ (show (23 : ℕ) ≤ 48 by decide)) (by positivity)
        _ = (a * d) ^ 23 := (mul_pow _ _ _).symm
        _ ≤ g ^ 23 := pow_le_pow_left₀ (mul_nonneg ha.le hd.le) hg _
    calc
      m ≤ C₀ * x ^ 48 / g ^ 23 := hm
      _ ≤ C₀ * ((1 + W) ^ 24 * d ^ 48 * y ^ 48) / g ^ 23 := by gcongr
      _ ≤ C₀ * ((1 + W) ^ 24 * (g ^ 23 / a ^ 23) * y ^ 48) / g ^ 23 := by gcongr
      _ = C₀ * ((1 + W) ^ 24 / a ^ 23) * y ^ 48 := by
        field_simp
      _ ≤ _ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_left (by positivity)) (by positivity)

private theorem integrated_square_bound {L : ℕ} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (F : Finset Site → ℂ) (g h : Finset Site → ℝ) {B H Q : ℝ}
    (hpt : ∀ A, A.Nonempty → ‖F A‖ ≤ B * (H + g A))
    (hgh : ∀ A, g A ^ 2 ≤ h A)
    (hh : volumeBiased L s (finLift fun A => ENNReal.ofReal (h A)) ≤ ENNReal.ofReal Q) :
    volumeBiased L s (finLift fun A => ‖F A‖ₑ ^ 2) ≤ ENNReal.ofReal (2 * B ^ 2) *
      (ENNReal.ofReal (H ^ 2) + ENNReal.ofReal Q) := by
  have : IsProbabilityMeasure (rootedLaw L s) := isProbabilityMeasure_rootedLaw hs
  rw [← Auxiliary257.lintegral_fst_rootedLaw hs] at hh ⊢
  let hf := fun q : Set Site × Site => finLift (fun A => ENNReal.ofReal (h A)) q.1
  have hm : Measurable hf := (Auxiliary52.meas_finLift _).comp measurable_fst
  calc
    _ ≤ ∫⁻ q, ENNReal.ofReal (2 * B ^ 2) * (ENNReal.ofReal (H ^ 2) + hf q)
        ∂rootedLaw L s := by
      apply lintegral_mono_ae
      filter_upwards [Auxiliary90.rooted_support L s] with q hq
      obtain ⟨⟨A, hA⟩, hAq⟩ := hq
      rw [← hAq, finLift_coe]
      dsimp only [hf]
      rw [← hAq, finLift_coe, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
        ← ENNReal.ofReal_add (sq_nonneg _) ((sq_nonneg _).trans (hgh A)),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc
        ‖F A‖ ^ 2 ≤ (B * (H + g A)) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hpt A hA) _
        _ ≤ 2 * B ^ 2 * (H ^ 2 + g A ^ 2) := by
          rw [mul_pow]
          nlinarith [mul_nonneg (sq_nonneg B) (sq_nonneg (H - g A))]
        _ ≤ _ := by gcongr; exact hgh A
    _ = ENNReal.ofReal (2 * B ^ 2) *
        (ENNReal.ofReal (H ^ 2) + ∫⁻ q, hf q ∂rootedLaw L s) := by
      have hsum : Measurable (fun q => ENNReal.ofReal (H ^ 2) + hf q) :=
        measurable_const.add hm
      rw [lintegral_const_mul _ hsum, lintegral_add_left measurable_const, lintegral_const,
        measure_univ, mul_one]
    _ ≤ _ := by gcongr

theorem window_xi_sq {x y d W : ℝ} (hd : 0 < d) (hy : 0 < y) (hW : 0 ≤ W)
    (h : |x ^ 2 / (y ^ 2 * Real.exp (-(2 * Real.log (1 / d)))) - 1| ≤
      W * d * Real.log (1 / d)) :
    x ^ 2 ≤ (1 + W) * d ^ 2 * y ^ 2 := by
  have he : Real.exp (-(2 * Real.log (1 / d))) = d ^ 2 := by
    rw [← mul_neg, ← Real.log_inv, inv_div, div_one,
      show (2 : ℝ) = ((2 : ℕ) : ℝ) by rfl, Real.exp_nat_mul, Real.exp_log hd]
  have hl : d * Real.log (1 / d) ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (one_div_pos.mpr hd)) hd.le
    rw [mul_sub, mul_one, mul_one_div_cancel hd.ne'] at this
    linarith
  rw [he] at h
  have hratio : x ^ 2 / (y ^ 2 * d ^ 2) ≤ 1 + W := by
    have hb := (abs_le.mp h).2
    rw [mul_assoc] at hb
    linarith [mul_le_mul_of_nonneg_left hl hW]
  have hmul := (div_le_iff₀ (mul_pos (pow_pos hy _) (pow_pos hd _))).mp hratio
  linarith only [show (1 + W) * (y ^ 2 * d ^ 2) = (1 + W) * d ^ 2 * y ^ 2 by ring, hmul]

private theorem normalized_pair_expectation {L : ℕ} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (ξ : ℝ) (hξ : 0 < ξ) {m : ℝ}
    (hm : 0 ≤ m)
    (hr : volumeBiased L s (finLift fun A => ENNReal.ofReal (pairMoment 48 A)) =
      ENNReal.ofReal m) :
    volumeBiased L s (finLift fun A => ENNReal.ofReal (pairMoment 48 A / ξ ^ 48)) =
      ENNReal.ofReal (m / ξ ^ 48) := by
  rw [← Auxiliary257.lintegral_fst_rootedLaw hs] at hr ⊢
  have hfn (q : Set Site × Site) :
      finLift (fun A => ENNReal.ofReal (pairMoment 48 A / ξ ^ 48)) q.1 =
        ENNReal.ofReal ((ξ ^ 48)⁻¹) *
          finLift (fun A => ENNReal.ofReal (pairMoment 48 A)) q.1 := by
    classical
    by_cases hfin : q.1.Finite
    · simp only [finLift, dite_eq_left hfin, div_eq_inv_mul, ENNReal.ofReal_mul (by positivity : 0 ≤
        (ξ ^ 48)⁻¹)]
    · simp [finLift, hfin]
  simp_rw [hfn]
  have hmeas : Measurable (fun q : Set Site × Site =>
      finLift (fun A => ENNReal.ofReal (pairMoment 48 A)) q.1) :=
    (Auxiliary52.meas_finLift _).comp measurable_fst
  rw [lintegral_const_mul _ hmeas, hr]
  rw [div_eq_mul_inv, ENNReal.ofReal_mul hm, mul_comm]

private theorem hMnon {L : ℕ} (b : ℝ≥0) (p : ℕ) : 0 ≤ twoPointMoment L b p :=
  tsum_nonneg fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _) (normalizedTwoPoint_nonneg L b z)

@[expose] noncomputable def directionalDifference (L : ℕ) (s t : ℝ≥0) (i : Fin 6)
    (A : Finset Site) (r : ℝ) : ℂ :=
  (∫ P, Complex.exp ((inner ℝ (r • EuclideanSpace.single i (1 : ℝ)) P : ℝ) * Complex.I)
    ∂seedMeasure L s t A) -
  (phi L t (fun l => (((r • EuclideanSpace.single i (1 : ℝ)) l /
    (2 * Real.pi * corrLength L t) : ℝ) : UnitAddCircle)) : ℂ)

theorem differentiate_seed_difference {L : ℕ} {s t : ℝ≥0} {Cseed H Q : ℝ}
    (hL₁ : 1 ≤ L) (hs : (s : ℝ≥0∞) < criticalIntensity L)
    (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (hGs : 0 < flowG L s) (hGs₂ : flowG L s ≤ 2) (hξ : 0 < corrLength L t)
    (hH : 1 ≤ H) (hQ : 0 ≤ Q) (hMt : twoPointMoment L t 24 ≤ H * corrLength L t ^ 24)
    (hM48 : twoPointMoment L s 48 ≤ Q * corrLength L t ^ 48)
    (hseed : ∀ A : Finset Site, A.Nonempty → seedSpatialMoment L s t 24 A ≤
      ENNReal.ofReal (Cseed / flowG L s) * (ENNReal.ofReal (twoPointMoment L t 24) +
        ENNReal.ofReal (pairMoment 24 A)))
    (hreroot : volumeBiased L s (finLift fun A => ENNReal.ofReal (pairMoment 48 A)) =
      ENNReal.ofReal (twoPointMoment L s 48)) (i : Fin 6) :
    (∀ A, ContDiff ℝ ((24 : ℕ) : WithTop ℕ∞) (directionalDifference L s t i A)) ∧
    ∀ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 →
      volumeBiased L s (finLift fun A => ‖iteratedDeriv 24 (directionalDifference L s t i A) r‖ₑ ^ 2) ≤
        ENNReal.ofReal ((Real.sqrt (2 * (1 + Q)) * (max Cseed 0 + 2) * H / flowG L s) ^ 2) := by
  let ξ := corrLength L t
  let D := max Cseed 0 + 2
  let e : Space := EuclideanSpace.single i (1 : ℝ)
  have he₁ : ‖e‖ = 1 := by simp [e, EuclideanSpace.single, PiLp.norm_single]
  let f := fun (A : Finset Site) (r : ℝ) =>
    ∫ P, Complex.exp ((inner ℝ (r • e) P : ℝ) * Complex.I) ∂seedMeasure L s t A
  let j := fun r : ℝ => (phi L t (fun l => (((r • e) l / (2 * Real.pi * ξ) : ℝ) :
    UnitAddCircle)) : ℂ)
  have hseedRad (A : Finset Site) (hA : A.Nonempty) :
      (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 24) ∂seedMeasure L s t A) ≤
        ENNReal.ofReal (max Cseed 0 / flowG L s * (H + pairMoment 24 A / ξ ^ 24)) := by
    rw [seed_lintegral_moment]
    refine (mul_le_mul_right (hseed A hA) _).trans ?_
    rw [← ENNReal.ofReal_add (hMnon t 24) (pairMoment_nonneg 24 A),
      ← ENNReal.ofReal_mul' (add_nonneg (hMnon t 24) (pairMoment_nonneg 24 A)),
      ← ENNReal.ofReal_mul (pow_nonneg (inv_nonneg.mpr hξ.le) _)]
    apply ENNReal.ofReal_le_ofReal
    have hm : twoPointMoment L t 24 / ξ ^ 24 ≤ H := (div_le_iff₀ (pow_pos hξ _)).2 hMt
    rw [show (corrLength L t)⁻¹ ^ 24 *
        (Cseed / flowG L s * (twoPointMoment L t 24 + pairMoment 24 A)) =
        Cseed / flowG L s * (twoPointMoment L t 24 / ξ ^ 24 + pairMoment 24 A / ξ ^ 24) by
      dsimp [ξ]
      rw [inv_pow]
      ring]
    exact mul_le_mul (div_le_div_of_nonneg_right (le_max_left _ _) hGs.le)
      (add_le_add hm le_rfl) (add_nonneg (div_nonneg (hMnon t 24) (by positivity))
        (div_nonneg (pairMoment_nonneg 24 A) (by positivity))) (by positivity)
  have hf (A : Finset Site) :
      ContDiff ℝ ((24 : ℕ) : WithTop ℕ∞) (f A) ∧ ∀ r,
      ‖iteratedDeriv 24 (f A) r‖ₑ ≤ ∫⁻ x, ENNReal.ofReal (‖x‖ ^ 24) ∂seedMeasure L s t A := by
    have := seed_finite hL₁ hs ht A
    apply directional_fourier he₁
    rcases A.eq_empty_or_nonempty with rfl | hA
    · rw [seed_lintegral_moment]
      simp [seedSpatialMoment]
    · exact (hseedRad A hA).trans_lt ENNReal.ofReal_lt_top
  have hj : ContDiff ℝ ((24 : ℕ) : WithTop ℕ∞) j ∧ ∀ r,
      ‖iteratedDeriv 24 j r‖ₑ ≤ ENNReal.ofReal (twoPointMoment L t 24 / ξ ^ 24) := by
    have := twoPointDisplacement_finite ht
    have hrad := twoPointDisplacement_moment hL₁ ht 24
    have h := directional_fourier he₁ (hrad.trans_lt ENNReal.ofReal_lt_top)
    simpa only [twoPoint_fourier ht hξ, hrad] using h
  refine ⟨fun A => (hf A).1.sub hj.1, fun r _ => ?_⟩
  let g := fun A => pairMoment 24 A / ξ ^ 24
  let g₂ := fun A => pairMoment 48 A / ξ ^ 48
  let B := D / flowG L s
  have hg₂ (A : Finset Site) : g A ^ 2 ≤ g₂ A := by
    dsimp [g, g₂]
    rw [div_pow, ← pow_mul]
    exact div_le_div_of_nonneg_right (pairMoment_sq_le A) (by positivity)
  have hav : volumeBiased L s (finLift fun A => ENNReal.ofReal (g₂ A)) ≤ ENNReal.ofReal Q :=
    (normalized_pair_expectation hs ξ hξ (hMnon s 48) hreroot).le.trans
      (ENNReal.ofReal_le_ofReal ((div_le_iff₀ (pow_pos hξ _)).2 hM48))
  let F := fun A => iteratedDeriv 24 (fun r' => f A r' - j r') r
  have hpt (A : Finset Site) (hA : A.Nonempty) : ‖F A‖ ≤ B * (H + g A) := by
    have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top ((hf A).2 r |>.trans (hseedRad A hA))
    have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top (hj.2 r)
    have hn : 0 ≤ g A := div_nonneg (pairMoment_nonneg _ _) (by positivity)
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (mul_nonneg (div_nonneg (le_max_right _ _) hGs.le)
        (add_nonneg (zero_le_one.trans hH) hn))] at h1
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _),
      ENNReal.toReal_ofReal (div_nonneg (hMnon t 24) (by positivity))] at h2
    dsimp only [F]
    rw [iteratedDeriv_fun_sub (hf A).1.contDiffAt hj.1.contDiffAt]
    have hm : twoPointMoment L t 24 / ξ ^ 24 ≤ H := (div_le_iff₀ (pow_pos hξ _)).2 hMt
    calc
      _ ≤ ‖iteratedDeriv 24 (f A) r‖ + ‖iteratedDeriv 24 j r‖ := norm_sub_le _ _
      _ ≤ max Cseed 0 / flowG L s * (H + g A) + H := add_le_add h1 (h2.trans hm)
      _ ≤ _ := by
        have hmul : H * flowG L s ≤ 2 * (H + g A) := calc
          _ ≤ H * 2 := mul_le_mul_of_nonneg_left hGs₂ (zero_le_one.trans hH)
          _ ≤ _ := by linarith only [hn]
        apply (le_div_iff₀ hGs).2 at hmul
        dsimp [B, D]
        linarith only [hmul, show (max Cseed 0 + 2) / flowG L s * (H + g A) =
          max Cseed 0 / flowG L s * (H + g A) + 2 * (H + g A) / flowG L s by ring]
  change volumeBiased L s (finLift fun A => ‖F A‖ₑ ^ 2) ≤ _
  refine (integrated_square_bound hs F g g₂ hpt hg₂ hav).trans ?_
  rw [← ENNReal.ofReal_add (sq_nonneg _) hQ, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  have hHQ : H ^ 2 + Q ≤ (1 + Q) * H ^ 2 := by
    have hH₂ : 1 ≤ H ^ 2 := one_le_pow₀ hH
    nlinarith only [mul_nonneg hQ (sub_nonneg.mpr hH₂)]
  calc
    2 * B ^ 2 * (H ^ 2 + Q) ≤ 2 * B ^ 2 * ((1 + Q) * H ^ 2) :=
      mul_le_mul_of_nonneg_left hHQ (by positivity)
    _ = _ := by
      simp only [B, D, div_pow, mul_pow, Real.sq_sqrt (by positivity : 0 ≤ 2 * (1 + Q))]
      ring

end Z6.Auxiliary92

end
