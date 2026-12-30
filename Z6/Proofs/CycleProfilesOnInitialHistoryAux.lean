module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.FlowVariables
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Foundations.Brackets
import Z6.Proofs.FourierVarianceThresholds

/-! # Auxiliary estimates for cycle profiles on an initial history -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary138

private abbrev Site := Fin 6 → ℤ

private noncomputable abbrev mass (A : Set Site) : ℝ≥0∞ := A.encard

private noncomputable abbrev shiftedWeight (θ : UnitAddTorus (Fin 6)) (x : Site) :=
  ENNReal.ofReal (1 + (mFourier x θ).re)

private noncomputable abbrev outgoing (θ : UnitAddTorus (Fin 6)) (p : Set Site × Site) :=
  ∑' y : p.1, shiftedWeight θ (y.1 - p.2)

private noncomputable abbrev transport (θ : UnitAddTorus (Fin 6)) (A : Set Site) :=
  ∑' w : A, outgoing θ (A, w)

private theorem transport_integral {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    (∫⁻ ω, transport θ (cluster ω 0) ∂percolationMeasure L β) =
      ∑' x, volumeMarkedTwoPoint L β x * shiftedWeight θ x := by
  classical
  have hF (A : Set Site) (w z : Site) :
      outgoing θ ((· + z) '' A, w + z) = outgoing θ (A, w) := by
    rw [outgoing, tsum_image (fun y => shiftedWeight θ (y - (w + z))) (add_left_injective z).injOn]
    simp only [add_sub_add_right_eq_sub, outgoing]
  unfold transport
  rw [lintegral_tsum_cluster_of_invariant hβ (outgoing θ) hF]
  let g (x : Site) (ω : Bond → Bool) := {ω' | x ∈ cluster ω' 0}.indicator
    (fun ω' => mass (cluster ω' 0) * shiftedWeight θ x) ω
  have hg (x : Site) : Measurable (g x) :=
    (measurable_encard_cluster.mul_const _).indicator (measurableSet_mem_cluster x)
  have hr : ∀ᵐ ω ∂percolationMeasure L β, mass (cluster ω 0) * outgoing θ (cluster ω 0, 0) =
      ∑' x, g x ω := by
    filter_upwards [] with ω
    simp only [outgoing, sub_zero]
    rw [← ENNReal.tsum_mul_left, tsum_subtype (cluster ω 0) (fun x => mass (cluster ω 0) * shiftedWeight θ x)]
    apply tsum_congr
    intro x
    simp [g, Set.indicator_apply]
  rw [lintegral_congr_ae hr, lintegral_tsum fun x => (hg x).aemeasurable]
  apply tsum_congr
  intro x
  rw [show (∫⁻ ω, g x ω ∂percolationMeasure L β) =
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, mass (cluster ω 0) * shiftedWeight θ x
        ∂percolationMeasure L β from lintegral_indicator (measurableSet_mem_cluster x) _,
    lintegral_mul_const _ measurable_encard_cluster]
  rfl

private theorem transport_finite (θ : UnitAddTorus (Fin 6)) (s : Finset Site) (hs : s.Nonempty) :
    (transport θ s).toReal = (mass s).toReal ^ 2 + (mass s).toReal ^ 2 * ‖fourierMark θ s‖ ^ 2 := by
  classical
  have hin (w : Site) : outgoing θ ((s : Set Site), w) = ∑ y ∈ s, shiftedWeight θ (y-w) :=
    Finset.tsum_subtype' s (fun y => shiftedWeight θ (y - w))
  rw [transport, Finset.tsum_subtype' s (fun w => outgoing θ ((s : Set Site), w))]
  simp_rw [hin]
  rw [ENNReal.toReal_sum (fun w _ => ENNReal.sum_ne_top.mpr fun y _ => ENNReal.ofReal_ne_top)]
  simp only [ENNReal.toReal_sum fun y _ => ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (Auxiliary23.one_add_re_mFourier_nonneg θ _), Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one]
  simp only [mass, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    fourierMark, Finset.tsum_subtype' s (fun x => mFourier x θ), norm_mul, norm_inv,
    Complex.norm_real, Real.norm_natCast, mul_pow, Auxiliary23.norm_sum_mFourier_sq]
  have hc : (s.card : ℝ) ≠ 0 := by exact_mod_cast hs.card_pos.ne'
  field_simp

private theorem markedKernelHat_re_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    (markedKernelHat L β θ).re =
      volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) := by
  let μ := percolationMeasure L β
  let M := volumeMoment L β 2
  let v := volumeMarkedTwoPoint L β
  let t := fun ω : Bond → Bool => transport θ (cluster ω 0)
  let d := fun ω : Bond → Bool => mass (cluster ω 0) ^ 2
  let Q := fun ω : Bond → Bool => (mass (cluster ω 0)).toReal ^ 2 * ‖fourierMark θ (cluster ω 0)‖ ^ 2
  have hd : (∫⁻ ω, d ω ∂μ) = M := rfl
  have hd₁ := (volumeMoment_lt_top hβ 2).ne
  have hv : ∑' x, v x = M := Auxiliary75.volumeMarked_sum L β
  have hv₁ (x) : v x ≠ ⊤ := ne_top_of_le_ne_top (hv.trans_ne hd₁) (le_tsum v x)
  have hvs : Summable (fun x => (v x).toReal) := ENNReal.summable_toReal (hv.trans_ne hd₁)
  have hcs : Summable (fun x => (v x).toReal * (mFourier x θ).re) := by
    apply Summable.of_norm_bounded hvs
    intro x
    rw [norm_mul, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary23.abs_re_mFourier_le θ x)
  have ht : (∫⁻ ω, t ω ∂μ) = ∑' x, v x * shiftedWeight θ x := transport_integral hβ θ
  have ht₁ : (∫⁻ ω, t ω ∂μ) ≠ ⊤ := by
    rw [ht]
    apply ne_top_of_le_ne_top (b := M * 2) (ENNReal.mul_ne_top hd₁ ENNReal.ofNat_ne_top)
    rw [← hv, ← ENNReal.tsum_mul_right]
    apply tsum_le_tsum
    intro x
    refine mul_le_mul_right (show shiftedWeight θ x ≤ 2 from ?_) (v x)
    change ENNReal.ofReal _ ≤ 2
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    apply ENNReal.ofReal_le_ofReal
    linarith [(abs_le.mp (Auxiliary23.abs_re_mFourier_le θ x)).2]
  have tm : AEMeasurable t μ := aemeasurable_comp_cluster' hβ (transport θ)
  have dm : AEMeasurable d μ := (measurable_encard_cluster.pow_const 2).aemeasurable
  have hti := integrable_toReal_of_lintegral_ne_top tm ht₁
  have hdi := integrable_toReal_of_lintegral_ne_top dm (hd.trans_ne hd₁)
  have he : (fun ω => (t ω).toReal - (d ω).toReal) =ᵐ[μ] Q := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have hf := Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hω)
    obtain ⟨s, hs⟩ := hf.exists_finset_coe
    have hne : s.Nonempty := Finset.coe_nonempty.mp (hs ▸ ⟨0, mem_cluster_self ω 0⟩)
    simp only [t, d, Q, ← hs, transport_finite θ s hne, ENNReal.toReal_pow]
    ring
  have hQt : (∫ ω, Q ω ∂μ) = ∑' x, (v x).toReal * (mFourier x θ).re := by
    rw [integral_congr_ae he.symm, integral_sub hti hdi,
      integral_toReal tm (ae_lt_top' tm ht₁), integral_toReal dm (ae_lt_top' dm (hd.trans_ne hd₁)),
      hd, ht, ENNReal.tsum_toReal_eq fun x => ENNReal.mul_ne_top (hv₁ x) ENNReal.ofReal_ne_top]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Auxiliary23.one_add_re_mFourier_nonneg θ _),
      mul_add, mul_one]
    rw [hvs.tsum_add hcs, ← ENNReal.tsum_toReal_eq hv₁, hv]
    ring
  have hi (ω) : (mass (cluster ω 0)).toReal * (normalizedVolume L β (cluster ω 0) *
      ‖fourierMark θ (cluster ω 0)‖ ^ 2) = Q ω / zetaReal L β := by
    unfold normalizedVolume Q
    ring
  rw [markedKernelHat, Complex.re_tsum (Auxiliary75.marked_fourier hβ θ).1,
    volumeBiasedReal, integral_congr_ae (Eventually.of_forall hi), integral_div, hQt]
  have hM : M.toReal = chiReal L β * zetaReal L β := volumeSecondMoment_toReal_eq hβ
  rw [div_div, mul_comm (zetaReal L β), ← hM, ← tsum_div_const]
  apply tsum_congr
  intro x
  rw [smul_eq_mul, Complex.re_ofReal_mul]
  unfold markedKernel
  ring

-- Shorten the history while keeping its terminal intensity.
theorem time_window_start {L : ℕ} {β₀ β : ℝ≥0}
    (hβ₀ : β₀ ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : ∀ b ∈ Set.Icc β₀ β, 0 < flowG L b) {d : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ flowTime L β - flowTime L β₀) :
    ∃ b ∈ Set.Icc β₀ β, flowTime L β - flowTime L b = d := by
  have hcont : ContinuousOn (flowTime L) (Set.Icc (β₀ : ℝ) (β : ℝ)) := by
    intro x hx
    have hx₀ : 0 ≤ x := β₀.coe_nonneg.trans hx.1
    let b : ℝ≥0 := ⟨x, hx₀⟩
    have hmem : b ∈ Set.Icc β₀ β := hx
    have hb : (b : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.coe_le_coe.mpr hmem.2).trans_lt hβ
    have hxcrit : ENNReal.ofReal x < criticalIntensity L := by
      change ENNReal.ofReal (b : ℝ) < criticalIntensity L
      rwa [ENNReal.ofReal_coe_nnreal]
    have hder := derivWithin_flowTime hx₀ hxcrit
    have hne : derivWithin (flowTime L) (Set.Ici 0) x ≠ 0 :=
      hder.trans_ne (mul_pos (hG b hmem) (chiReal_pos hxcrit)).ne'
    exact (differentiableWithinAt_of_derivWithin_ne_zero hne).continuousWithinAt.mono
      (fun y hy => β₀.coe_nonneg.trans hy.1)
  obtain ⟨x, hx, htime⟩ := intermediate_value_Icc
    (show (β₀ : ℝ) ≤ (β : ℝ) from hβ₀) hcont
    (show flowTime L β - d ∈ Set.Icc (flowTime L β₀) (flowTime L β) from
      ⟨by linarith, by linarith⟩)
  refine ⟨⟨x, β₀.coe_nonneg.trans hx.1⟩, hx, ?_⟩
  change flowTime L β - flowTime L x = d
  linarith

theorem point_profile (x : ℝ) :
    profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) x)) = (1 + x ^ 2 / 12)⁻¹ := by
  have hnorm : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) x) : EuclideanSpace ℝ (Fin 6))‖ =
      ‖x‖ := PiLp.norm_single 2 (fun _ : Fin 6 => ℝ) 0 x
  rw [profilePsi, hnorm, Real.norm_eq_abs, sq_abs, one_div]

private theorem mark_product {L : ℕ} {β : ℝ≥0} {θ : UnitAddTorus (Fin 6)}
    (hφ : 0 < phi L β θ) (A : Set Site) (n : ℕ) :
    conj (normalizedMark L β θ A) * (normalizedVolume L β A ^ n : ℂ) *
        normalizedMark L β θ A =
      ((phi L β θ : ℂ)⁻¹) *
        (conj (fourierMark θ A) * ((normalizedVolume L β A ^ n : ℂ) * fourierMark θ A)) := by
  have hscale : ((Real.sqrt (phi L β θ) : ℂ)⁻¹) ^ 2 = (phi L β θ : ℂ)⁻¹ := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt hφ.le]
  rw [← hscale]
  simp only [normalizedMark, map_div₀, Complex.conj_ofReal]
  simp only [div_eq_mul_inv]
  ring

private theorem mark_matrix_element {L : ℕ} {β : ℝ≥0} {θ : UnitAddTorus (Fin 6)}
    (hφ : 0 < phi L β θ) (n : ℕ) :
    clusterInner L β (normalizedMark L β θ)
      (fun A => (normalizedVolume L β A ^ n : ℂ) * normalizedMark L β θ A) =
      ((volumeBiasedReal L β (fun A => normalizedVolume L β A ^ n * ‖fourierMark θ A‖ ^ 2) /
        phi L β θ : ℝ) : ℂ) := by
  rw [clusterInner]
  simp_rw [← mul_assoc, mark_product hφ]
  rw [Auxiliary265.volumeBiasedComplex_const_mul, Complex.ofReal_div, div_eq_inv_mul]
  congr 1
  rw [← volumeBiasedComplex_ofReal]
  congr 1
  funext _ A
  push_cast
  rw [← Complex.conj_mul']
  ring

open scoped Pointwise in
private theorem normalized_volume_mark_covariant (L : ℕ) (b : ℝ≥0)
    (θ : UnitAddTorus (Fin 6)) (n : ℕ) :
    IsCovariant θ (fun A => (normalizedVolume L b A ^ n : ℂ) * fourierMark θ A) := by
  intro A hA x
  have hvol : normalizedVolume L b (x +ᵥ A) = normalizedVolume L b A := by
    change ((x +ᵥ A).encard : ℝ≥0∞).toReal / zetaReal L b =
      (A.encard : ℝ≥0∞).toReal / zetaReal L b
    have hx : x +ᵥ A = (x + ·) '' A := rfl
    rw [hx, (add_right_injective x).encard_image]
  dsimp only
  rw [hvol, Auxiliary265.isCovariant_fourierMark θ A hA x]
  ring

private theorem narrow_profile_rates {j R : ℝ} (hj : 0 < j) (hj₁ : j ≤ 1)
    (hR₀ : 0 ≤ R) (hR : R ≤ 2 * j ^ (-(1 / 128 : ℝ))) :
    R ^ 4 * Real.sqrt j ≤ 16 * j ^ (2 / 100000 : ℝ) ∧
      R ^ 4 * j * Real.log (1 / j) ≤ 64 * j ^ (2 / 100000 : ℝ) := by
  have hR₄ : R ^ 4 ≤ 16 * j ^ (-(1 / 32 : ℝ)) := calc
    R ^ 4 ≤ (2 * j ^ (-(1 / 128 : ℝ))) ^ 4 := pow_le_pow_left₀ hR₀ hR _
    _ = _ := by rw [mul_pow, ← Real.rpow_mul_natCast hj.le]; norm_num
  have hlog₀ : 0 ≤ Real.log (1 / j) := Real.log_nonneg ((le_div_iff₀ hj).2 (by simpa using hj₁))
  have hlog : Real.log (1 / j) ≤ 4 * j ^ (-(1 / 4 : ℝ)) := calc
    _ ≤ (1 / j) ^ (1 / 4 : ℝ) / (1 / 4 : ℝ) := Real.log_le_rpow_div (by positivity) (by norm_num)
    _ = _ := by rw [one_div, Real.inv_rpow hj.le, Real.rpow_neg hj.le]; ring
  constructor
  · calc
      _ ≤ (16 * j ^ (-(1 / 32 : ℝ))) * Real.sqrt j :=
        mul_le_mul_of_nonneg_right hR₄ (Real.sqrt_nonneg j)
      _ = 16 * j ^ (-(1 / 32 : ℝ) + 1 / 2) := by
        rw [Real.sqrt_eq_rpow, Real.rpow_add hj, mul_assoc]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num)) (by norm_num)
  · calc
      _ ≤ (16 * j ^ (-(1 / 32 : ℝ))) * j * (4 * j ^ (-(1 / 4 : ℝ))) := by
        gcongr
      _ = 64 * j ^ (-(1 / 32 : ℝ) + 1 + -(1 / 4 : ℝ)) := by
        rw [Real.rpow_add hj, Real.rpow_add hj, Real.rpow_one]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num)) (by norm_num)

private theorem matrix_ratio_bound {q φ ψ v E₁ E₂ : ℝ}
    (hφ : 0 < φ) (hφle : φ ≤ 1) (hratio : |q / φ ^ 2 - v| ≤ E₁)
    (hclose : |φ - ψ| ≤ E₂) : |q / φ - ψ * v| ≤ E₁ + E₂ * |v| := by
  have h : q / φ - ψ * v = φ * (q / φ ^ 2 - v) + (φ - ψ) * v := by
    field_simp [hφ.ne']
    ring
  rw [h]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos hφ, abs_mul]
  exact add_le_add ((mul_le_of_le_one_left (abs_nonneg _) hφle).trans hratio)
    (mul_le_mul_of_nonneg_right hclose (abs_nonneg _))

/-- Combine the endpoint estimates for a single frequency, including the two normalized mark matrix
elements. -/
theorem single_frequency {L : ℕ} {β : ℝ≥0} {θ : UnitAddTorus (Fin 6)}
    {j x ψ a H Cs Cm Cq : ℝ} {Φ err : ℝ≥0∞}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hj : 0 < j) (hj₁ : j ≤ 1) (hH₀ : 0 < H) (hCs : 0 < Cs) (hCm : 0 < Cm) (hCq : 0 < Cq)
    (hR : max 1 x ≤ 2 * j ^ (-(1 / 128 : ℝ)))
    (hψeq : ψ = (1 + x ^ 2 / 12)⁻¹)
    (hφlower : ψ / Cs ≤ phi L β θ)
    (hrec : |(phi L β θ)⁻¹ - 1 - x ^ 2 / 12| ≤ Cs * (max 1 x) ^ 4 * Real.sqrt j)
    (ha : |a - 1| ≤ Cs * (max 1 x) ^ 4 * j * Real.log (1 / j))
    (hqerr : |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| ≤ Cm * j ^ (1 / 32 : ℝ))
    (hΦeq : Φ = volumeBiased L β (fun A => ENNReal.ofReal
      (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2)))
    (hΦerr : |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ| ≤ Cm * j ^ (2 / 100000 : ℝ))
    (herr : err ≤ ENNReal.ofReal (H * j ^ (1 / 288 : ℝ)))
    (hvariance : eta1 L β + eta2 L β + (⨆ k, markVariance L β k) ≤ ENNReal.ofReal (H * j))
    (hpoly : 0 < phi L β θ → ∀ f g : Set (Fin 6 → ℤ) → ℂ, IsCovariant θ f → IsCovariant θ g →
      (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → max ‖f A‖ ‖g A‖ ≤ 1 + normalizedVolume L β A ^ 2) →
      Integrable (fun q => conj (fourierMark θ q.1) * g q.1) (rootedLaw L β)) :
    let C := 128 * Cs + 4 * Cm + H + Cq + 1
    let e := j ^ (2 / 100000 : ℝ)
    let u := normalizedMark L β θ
    let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
    (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
      (rootedLaw L β)) ∧ err < ⊤ ∧
    |(phi L β θ)⁻¹ - 1 - x ^ 2 / 12| + |a - 1| +
      |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
      |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ| + err.toReal ≤ C * e ∧
    ‖p 1 - (ψ : ℂ)‖ + ‖p 2 - (ψ * (1 + 2 * ψ) : ℝ)‖ ≤ C * e ∧
    markVariance L β θ ≤ ENNReal.ofReal (C * j ^ (3 / 5 - 4 / 1000000 : ℝ)) := by
  intro C e u p
  have he : 0 < e := Real.rpow_pos_of_pos hj _
  change |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ| ≤ Cm * e at hΦerr
  have rate (r : ℝ) (hr : (2 / 100000 : ℝ) ≤ r) : j ^ r ≤ e :=
    Real.rpow_le_rpow_of_exponent_ge hj hj₁ hr
  have hψ : 0 < ψ := by rw [hψeq]; positivity
  have hψle : ψ ≤ 1 := by
    rw [hψeq, inv_le_one₀ (by positivity)]
    nlinarith [sq_nonneg x]
  have hφ : 0 < phi L β θ := (div_pos hψ hCs).trans_le hφlower
  have hφle : phi L β θ ≤ 1 := by
    have h := Auxiliary265.nsq_fourierMark_le_one hβ θ
    rw [(Auxiliary265.nsq_fourierMark hβ θ).1, ← ENNReal.ofReal_one] at h
    exact (ENNReal.ofReal_le_ofReal_iff zero_le_one).mp h
  obtain ⟨hr₁, hr₂⟩ := narrow_profile_rates hj hj₁ (by positivity : 0 ≤ max 1 x) hR
  have hrec' : |(phi L β θ)⁻¹ - 1 - x ^ 2 / 12| ≤ (16 * Cs) * e := calc
    _ ≤ Cs * (max 1 x ^ 4 * Real.sqrt j) := by
      simpa only [mul_assoc] using hrec
    _ ≤ Cs * (16 * e) := mul_le_mul_of_nonneg_left hr₁ hCs.le
    _ = _ := by ring
  have ha' : |a - 1| ≤ (64 * Cs) * e := calc
    _ ≤ Cs * (max 1 x ^ 4 * j * Real.log (1 / j)) := by
      simpa only [mul_assoc] using ha
    _ ≤ Cs * (64 * e) := mul_le_mul_of_nonneg_left hr₂ hCs.le
    _ = _ := by ring
  have hqerr' : |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| ≤ Cm * e :=
    hqerr.trans (mul_le_mul_of_nonneg_left (rate _ (by norm_num)) hCm.le)
  have herrfin : err < ⊤ := herr.trans_lt ENNReal.ofReal_lt_top
  have herrreal : err.toReal ≤ H * e := calc
    _ ≤ H * j ^ (1 / 288 : ℝ) := by
      have hm := ENNReal.toReal_mono ENNReal.ofReal_ne_top herr
      rwa [ENNReal.toReal_ofReal (mul_nonneg hH₀.le (Real.rpow_nonneg hj.le _))] at hm
    _ ≤ _ := mul_le_mul_of_nonneg_left (rate _ (by norm_num)) hH₀.le
  refine ⟨?_, herrfin, ?_, ?_, ?_⟩
  · intro n hn
    have hn' : n = 1 ∨ n = 2 := by simpa using hn
    let X := fourierMark θ
    let ZX := fun A : Set Site => (normalizedVolume L β A ^ n : ℂ) * X A
    have hbounded (A : Finset Site) (_ : A.Nonempty) :
        max ‖X A‖ ‖ZX A‖ ≤ 1 + normalizedVolume L β A ^ 2 := by
      have hZ : 0 ≤ normalizedVolume L β (A : Set Site) := by
        unfold normalizedVolume zetaReal chiReal
        positivity
      rw [max_le_iff]
      constructor
      · exact (Auxiliary265.norm_fourierMark_le θ A).trans (le_add_of_nonneg_right (sq_nonneg _))
      · dsimp [ZX, X]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hZ]
        refine (mul_le_of_le_one_right (pow_nonneg hZ _) (Auxiliary265.norm_fourierMark_le θ A)).trans ?_
        rcases hn' with rfl | rfl
        · simp only [pow_one]
          nlinarith only [sq_nonneg (normalizedVolume L β (A : Set Site) - 1)]
        · exact le_add_of_nonneg_left zero_le_one
    have hw := hpoly hφ X ZX (Auxiliary265.isCovariant_fourierMark θ)
      (normalized_volume_mark_covariant L β θ n) hbounded
    refine (hw.const_mul ((phi L β θ : ℂ)⁻¹)).congr (ae_of_all _ fun q => ?_)
    exact (mark_product hφ q.1 n).symm
  · dsimp only [C]
    nlinarith only [hrec', ha', hqerr', hΦerr, herrreal,
      mul_nonneg hCs.le he.le, mul_nonneg hCm.le he.le, mul_nonneg hCq.le he.le, he]
  · have hinv : ψ⁻¹ = 1 + x ^ 2 / 12 := by rw [hψeq, inv_inv]
    have hclose : |phi L β θ - ψ| ≤ (16 * Cs) * e := calc
      _ = (phi L β θ * ψ) * |(phi L β θ)⁻¹ - ψ⁻¹| := by
        rw [← abs_of_nonneg (mul_nonneg hφ.le hψ.le), ← abs_mul, ← abs_neg (phi L β θ - ψ)]
        congr 1
        field_simp [hφ.ne', hψ.ne']
        ring
      _ ≤ |(phi L β θ)⁻¹ - ψ⁻¹| :=
        mul_le_of_le_one_left (abs_nonneg _)
          ((mul_le_of_le_one_right hφ.le hψle).trans hφle)
      _ ≤ _ := by rwa [hinv, ← sub_sub]
    have hp₁ : p 1 = (((markedKernelHat L β θ).re / phi L β θ : ℝ) : ℂ) := by
      dsimp only [p, u]
      rw [mark_matrix_element hφ]
      simp only [pow_one, ← markedKernelHat_re_eq hβ θ]
    have hp₂ : p 2 = ((Φ.toReal / phi L β θ : ℝ) : ℂ) := by
      dsimp only [p, u]
      rw [mark_matrix_element hφ, Auxiliary49.volumeBiasedReal_eq_toReal hβ _ (fun _ => by positivity), hΦeq]
    rw [hp₁, hp₂, ← Complex.ofReal_sub, ← Complex.ofReal_sub, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 := matrix_ratio_bound hφ hφle (ψ := ψ) hqerr' hclose
    have h2 := matrix_ratio_bound hφ hφle (ψ := ψ)
      (show |Φ.toReal / phi L β θ ^ 2 - (1 + 2 * ψ)| ≤ Cm * e by
        rwa [← sub_sub]) hclose
    simp only [abs_one, mul_one] at h1
    rw [abs_of_nonneg (by linarith only [hψ] : 0 ≤ 1 + 2 * ψ)] at h2
    have hscale : 0 ≤ (16 * Cs) * e := mul_nonneg (mul_nonneg (by norm_num) hCs.le) he.le
    have h2' := h2.trans (add_le_add (le_refl (Cm * e))
      (mul_le_mul_of_nonneg_left (show 1 + 2 * ψ ≤ 3 by linarith only [hψle]) hscale))
    dsimp only [C]
    nlinarith only [h1, h2', mul_nonneg hCs.le he.le, mul_nonneg hCm.le he.le,
      mul_nonneg hH₀.le he.le, mul_nonneg hCq.le he.le, he]
  · calc
      _ ≤ ⨆ k, markVariance L β k := le_iSup (fun k => markVariance L β k) θ
      _ ≤ eta1 L β + eta2 L β + ⨆ k, markVariance L β k := le_add_of_nonneg_left zero_le
      _ ≤ ENNReal.ofReal (H * j) := hvariance
      _ ≤ _ := by
        have hHC : H ≤ C := by dsimp only [C]; linarith only [hCs, hCm, hCq]
        have hjpow : j ≤ j ^ (3 / 5 - 4 / 1000000 : ℝ) :=
          (Real.rpow_one j).symm.le.trans
            (Real.rpow_le_rpow_of_exponent_ge hj hj₁ (by norm_num))
        exact ENNReal.ofReal_le_ofReal (mul_le_mul hHC hjpow hj.le (hH₀.le.trans hHC))

end Auxiliary138
end Z6
