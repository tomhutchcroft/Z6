module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.PhiBounds
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux

/-! # Residual and marked kernel identities -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary75

private abbrev Site := Fin 6 → ℤ

theorem volumeMarked_sum (L : ℕ) (β : ℝ≥0) :
    ∑' x, volumeMarkedTwoPoint L β x = volumeMoment L β 2 := by
  classical
  let c := fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞)
  have hi (x : Site) : volumeMarkedTwoPoint L β x =
      ∫⁻ ω, {ω' | x ∈ cluster ω' 0}.indicator c ω ∂percolationMeasure L β :=
    (lintegral_indicator (measurableSet_mem_cluster x) _).symm
  simp_rw [hi]
  rw [← lintegral_tsum (fun x => (measurable_encard_cluster.indicator
    (measurableSet_mem_cluster x)).aemeasurable)]
  apply lintegral_congr
  intro ω
  change _ = c ω ^ 2
  rw [pow_two, show (∑' x : Site, {ω' | x ∈ cluster ω' 0}.indicator c ω) =
      ∑' x : cluster ω 0, c ω from ?_]
  · conv_rhs => lhs; change ((cluster ω 0).encard : ℝ≥0∞); rw [← ENNReal.tsum_set_one]
    simp
  · rw [tsum_subtype (cluster ω 0) (fun _ => c ω)]
    simp [Set.indicator_apply]

private theorem second_ne_zero {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (volumeMoment L β 2).toReal ≠ 0 := by
  apply (ENNReal.toReal_pos _ (volumeMoment_lt_top hβ 2).ne).ne'
  apply ne_of_gt
  calc
    0 < (1 : ℝ≥0∞) := zero_lt_one
    _ = ∫⁻ _ : Bond → Bool, (1 : ℝ≥0∞) ∂percolationMeasure L β := by simp
    _ ≤ _ := lintegral_mono fun ω => one_le_pow₀ (one_le_encard_cluster ω)

theorem marked_mass {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Summable (markedKernel L β) ∧ ∑' x, markedKernel L β x = 1 := by
  have ht : ∑' x, volumeMarkedTwoPoint L β x ≠ ⊤ := by
    rw [volumeMarked_sum]
    exact (volumeMoment_lt_top hβ 2).ne
  refine ⟨(ENNReal.summable_toReal ht).div_const _, ?_⟩
  simp only [markedKernel]
  rw [tsum_div_const, ← ENNReal.tsum_toReal_eq (fun x =>
    ne_top_of_le_ne_top ht (le_tsum _ x)), volumeMarked_sum, div_self (second_ne_zero hβ)]

theorem marked_fourier {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    Summable (fun x => (markedKernel L β x : ℂ) • mFourier x θ) ∧
    Integrable (fun k => (markedKernelHat L β k).re ^ 2) (nuMeasure L β) := by
  have hs := (marked_mass hβ).1
  have hb (x : Site) (k : UnitAddTorus (Fin 6)) :
      ‖(markedKernel L β x : ℂ) • mFourier x k‖ ≤ markedKernel L β x := by
    have hn : 0 ≤ markedKernel L β x := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg hn]
    exact mul_le_of_le_one_right hn (Auxiliary23.norm_mFourier_apply_le k x)
  refine ⟨Summable.of_norm_bounded hs (fun x => hb x θ), ?_⟩
  have hc : Continuous (markedKernelHat L β) :=
    continuous_tsum (fun x => (continuous_const (y := (markedKernel L β x : ℂ))).smul (mFourier x).continuous) hs hb
  exact ((Complex.continuous_re.comp hc).pow 2).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private noncomputable abbrev mass (A : Set Site) : ℝ≥0∞ := A.encard
private noncomputable abbrev row (L : ℕ) (A : Finset Site) (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' B : clustersOff A ω, mass B * mergeRate L A B

private theorem mark_bound (θ : UnitAddTorus (Fin 6)) (B : Set Site) :
    ‖fourierMark θ B‖ ≤ 1 := by
  by_cases h : B.Finite
  · classical
    obtain ⟨s, rfl⟩ := h.exists_finset_coe
    simp only [fourierMark, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, Finset.tsum_subtype' s (fun x => mFourier x θ), norm_mul, norm_inv,
      Complex.norm_real, Real.norm_natCast]
    calc
      _ ≤ (s.card : ℝ)⁻¹ * ∑ x ∈ s, (1 : ℝ) := by
        gcongr
        exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun x _ => Auxiliary23.norm_mFourier_apply_le θ x)
      _ ≤ 1 := by
        by_cases hs : s.card = 0 <;> simp [hs]
  · simp [fourierMark, Set.Infinite.encard_eq h]

private theorem mark_zero (A : Set Site) (h : A.Finite) (hne : A.Nonempty) :
    fourierMark 0 A = 1 := by
  classical
  obtain ⟨s, rfl⟩ := h.exists_finset_coe
  have hn : (s.card : ℂ) ≠ 0 := by exact_mod_cast (Finset.coe_nonempty.mp hne).card_pos.ne'
  simp [fourierMark, mFourier, hn]

private theorem row_finite {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    (∫⁻ ω, row L A ω ∂percolationMeasure L β) ≠ ⊤ := by
  rw [show (∫⁻ ω, row L A ω ∂percolationMeasure L β) = attachMoment L β A 1 from
    Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment L β A]
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (susceptibility_lt_top hβ).ne)
    (Auxiliary49.attachMoment_one_le hL β A)

private noncomputable abbrev weighted (L : ℕ) (θ : UnitAddTorus (Fin 6)) (A : Finset Site) (B : Set Site) :=
  (mass B |>.toReal : ℂ) * ((mergeRate L A B).toReal : ℂ) * fourierMark θ B

private theorem row_norm (L : ℕ) (θ : UnitAddTorus (Fin 6)) (A : Finset Site)
    (ω : Bond → Bool) (h : row L A ω ≠ ⊤) :
    ‖∑' B : clustersOff A ω, weighted L θ A B‖ ≤ (row L A ω).toReal := by
  let w (B : clustersOff A ω) := mass B * mergeRate L A B
  have hs : Summable (fun B => (w B).toReal) := ENNReal.summable_toReal h
  have hb (B : clustersOff A ω) : ‖weighted L θ A B‖ ≤ (w B).toReal := by
    simp only [weighted, w, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_mul]
    exact mul_le_of_le_one_right (by positivity) (mark_bound θ _)
  calc
    _ ≤ ∑' B : clustersOff A ω, ‖weighted L θ A B‖ :=
      norm_tsum_le_tsum_norm (hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb)
    _ ≤ ∑' B, (w B).toReal := (hs.of_nonneg_of_le (fun _ => norm_nonneg _) hb).tsum_le_tsum hb hs
    _ = _ := (ENNReal.tsum_toReal_eq (fun B => ne_top_of_le_ne_top h (le_tsum w B))).symm

private theorem row_at_zero (L : ℕ) (A : Finset Site) (ω : Bond → Bool)
    (h : row L A ω ≠ ⊤) :
    (∑' B : clustersOff A ω, weighted L 0 A B) = ((row L A ω).toReal : ℂ) := by
  let w (B : clustersOff A ω) := mass B * mergeRate L A B
  change _ = ((∑' B, w B).toReal : ℂ)
  rw [ENNReal.tsum_toReal_eq (fun B => ne_top_of_le_ne_top h (le_tsum w B)), Complex.ofReal_tsum]
  refine tsum_congr fun B => ?_
  by_cases hf : B.1.Finite
  · have hn : B.1.Nonempty := by
      obtain ⟨x, _, hx⟩ := B.2
      exact ⟨x, hx ▸ mem_cluster_self _ _⟩
    simp [weighted, w, mark_zero B hf hn, ENNReal.toReal_mul]
  · simp [weighted, w, mass, Set.Infinite.encard_eq hf, ENNReal.toReal_mul]

private theorem contact_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (θ : UnitAddTorus (Fin 6)) (A : Finset Site) :
    ‖contactOperator L β (fourierMark θ) A‖ ≤ attachRate L β 1 A := by
  have hm := (Auxiliary57.measurable_exterior_first_rate L A).aemeasurable (μ := percolationMeasure L β)
  have ht := row_finite hL hβ A
  have ha := ae_lt_top' hm ht
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hi := norm_integral_le_of_norm_le (integrable_toReal_of_lintegral_ne_top hm ht)
    (ha.mono (fun ω h => row_norm L θ A ω h.ne))
  rw [integral_toReal hm ha, Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment] at hi
  rw [contactOperator, finLift_coe, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ flowG L β * chiReal L β * A.card),
    attachRate, volumeMoment_one, ← chiReal_coe, div_eq_inv_mul]
  rw [mul_right_comm (flowG L β)]
  exact mul_le_mul_of_nonneg_left hi (by positivity)

private theorem contact_zero {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    contactOperator L β (fourierMark 0) A = (attachRate L β 1 A : ℂ) := by
  have hm := (Auxiliary57.measurable_exterior_first_rate L A).aemeasurable (μ := percolationMeasure L β)
  have ha := ae_lt_top' hm (row_finite hL hβ A)
  rw [contactOperator, finLift_coe, integral_congr_ae (ha.mono (fun ω h => row_at_zero L A ω h.ne)),
    integral_complex_ofReal, integral_toReal hm ha, Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment,
    attachRate, volumeMoment_one, ← chiReal_coe, mul_right_comm (flowG L β)]
  push_cast
  ring

private theorem cluster_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, (cluster ω 0).Finite :=
  (ae_encard_cluster_ne_top hβ).mono fun _ h => Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp h)

private theorem cluster_meas {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {R : Type*} [Zero R] [MeasurableSpace R] (f : Set Site → R) :
    AEMeasurable (fun ω => f (cluster ω 0)) (percolationMeasure L β) := by
  have hm : Measurable (finLift fun s => f (s : Set Site)) := by
    apply (measurable_const (a := (0 : R))).measurable_of_countable_ne
    apply Set.Countable.ofPred_finite.mono
    intro B hB
    by_contra hn
    change ¬ B.Finite at hn
    exact hB (by simp [finLift, hn])
  refine (hm.comp (Bridge.measurable_cluster 0)).aemeasurable.congr ?_
  filter_upwards [cluster_finite hβ] with ω hω
  simp [finLift, hω]

private theorem variance_zero {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hm : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    markVariance L β 0 = eta1 L β := by
  have ha : ∀ᵐ ω ∂percolationMeasure L β, fourierMark 0 (cluster ω 0) = 1 ∧
      contactOperator L β (fourierMark 0) (cluster ω 0) =
        ((finLift (attachRate L β 1) (cluster ω 0) : ℝ) : ℂ) := by
    filter_upwards [cluster_finite hβ] with ω hf
    refine ⟨mark_zero _ hf ⟨0, mem_cluster_self ω 0⟩, ?_⟩
    obtain ⟨s, hs⟩ := hf.exists_finset_coe
    rw [← hs, finLift_coe, contact_zero hL hβ]
  have hφ : phi L β 0 = 1 := by
    rw [Auxiliary23.phi_eq_tsum hβ 0]
    simp only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero,
      Finset.prod_const_one, Complex.one_re, mul_one]
    rw [← ENNReal.tsum_toReal_eq (twoPoint_ne_top L β), tsum_twoPoint, ← chiReal_coe]
    exact div_self (chiReal_pos (by simpa using hβ)).ne'
  have hr : markRayleigh L β 0 = 1 := by
    rw [markRayleigh, hφ, Complex.ofReal_one, div_one, volumeBiasedComplex]
    trans (volumeBiasedReal L β (finLift (attachRate L β 1)) : ℂ)
    swap
    · simp [hm]
    rw [volumeBiasedReal, Complex.ofReal_div, ← integral_complex_ofReal]
    congr 1
    apply integral_congr_ae
    filter_upwards [ha] with ω h
    simp [h.1, h.2]
  unfold markVariance eta1 volumeBiased
  congr 1
  apply lintegral_congr_ae
  filter_upwards [cluster_finite hβ, ha] with ω hf h
  obtain ⟨s, hs⟩ := hf.exists_finset_coe
  simp only [markResidual, hr, h.1, h.2, mul_one, hm]
  rw [← hs, finLift_coe, finLift_coe]
  congr 1
  change ‖(attachRate L β 1 s : ℂ) - 1‖ₑ ^ 2 = _
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), ← Complex.ofReal_one,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, sq_abs]

private theorem weighted_int {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → ℂ) (C : ℝ) (hb : ∀ A : Finset Site, ‖f A‖ ≤ C) :
    Integrable (fun ω => ((mass (cluster ω 0)).toReal : ℂ) * f (cluster ω 0))
      (percolationMeasure L β) := by
  have hc := integrable_toReal_of_lintegral_ne_top measurable_encard_cluster.aemeasurable
    (susceptibility_lt_top hβ).ne
  apply (hc.mul_const C).mono' (cluster_meas hβ (fun A => ((mass A).toReal : ℂ) * f A)).aestronglyMeasurable
  filter_upwards [cluster_finite hβ] with ω hf
  obtain ⟨s, hs⟩ := hf.exists_finset_coe
  rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_of_nonneg_left (hs ▸ hb s) ENNReal.toReal_nonneg

private theorem orthogonal {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (hG : 0 < flowG L β) (hφ : 0 < phi L β θ)
    (hn : volumeBiasedReal L β (fun A => ‖fourierMark θ A‖ ^ 2) = phi L β θ) :
    Integrable (fun ω => ((mass (cluster ω 0)).toReal : ℂ) *
      (conj (markResidual L β θ (cluster ω 0)) * fourierMark θ (cluster ω 0)))
      (percolationMeasure L β) ∧
    volumeBiasedComplex L β (fun _ A => conj (markResidual L β θ A) * fourierMark θ A) = 0 := by
  let X := fourierMark θ
  let T := contactOperator L β X
  let r := markRayleigh L β θ
  let a (ω : Bond → Bool) : ℂ := (mass (cluster ω 0)).toReal
  let U := fun ω : Bond → Bool => a ω * (conj (X (cluster ω 0)) * T (cluster ω 0))
  let V := fun ω : Bond → Bool => a ω * (conj (X (cluster ω 0)) * X (cluster ω 0))
  let μ := percolationMeasure L β
  have hu : Integrable U μ := by
    apply weighted_int hβ (fun A => conj (X A) * T A) (flowG L β)⁻¹
    intro s
    rw [norm_mul, RCLike.norm_conj]
    calc
      _ ≤ 1 * attachRate L β 1 s := mul_le_mul (mark_bound θ _) (contact_bound hL hβ hG θ s)
        (norm_nonneg _) zero_le_one
      _ ≤ _ := by simpa using Auxiliary49.attachRate_one_le_inv_flowG hL hβ hG s
  have hv : Integrable V μ := by
    apply weighted_int hβ (fun A => conj (X A) * X A) 1
    intro s
    rw [norm_mul, RCLike.norm_conj]
    simpa using mul_le_mul (mark_bound θ (s : Set Site)) (mark_bound θ (s : Set Site))
      (norm_nonneg _) zero_le_one
  have he (ω) : a ω * (conj (markResidual L β θ (cluster ω 0)) * X (cluster ω 0)) =
      conj (U ω - r * V ω) := by
    simp only [markResidual, U, V, r, T, X, a, map_sub, map_mul, Complex.conj_ofReal,
      starRingEnd_self_apply]
    ring
  have hvv : (∫ ω, V ω ∂μ) / (chiReal L β : ℂ) = (phi L β θ : ℂ) := by
    rw [← hn, volumeBiasedReal, Complex.ofReal_div, ← integral_complex_ofReal]
    congr 1
    apply integral_congr_ae
    filter_upwards [] with ω
    simp only [V, a, X, Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq,
      ← Complex.mul_conj]
    ring
  constructor
  · change Integrable (fun ω => a ω * (conj (markResidual L β θ (cluster ω 0)) * X (cluster ω 0))) μ
    simp_rw [he]
    exact (@RCLike.conjLIE ℂ _).toLinearIsometry.toContinuousLinearMap.integrable_comp (hu.sub (hv.const_mul r))
  · change (∫ ω, a ω * (conj (markResidual L β θ (cluster ω 0)) * X (cluster ω 0)) ∂μ) / _ = 0
    simp_rw [he]
    rw [integral_conj, integral_sub hu (hv.const_mul r), integral_const_mul]
    have hχ : (chiReal L β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
      (chiReal_pos (by simpa using hβ)).ne'
    have hφ' : (phi L β θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ.ne'
    have hh : r = ((∫ ω, U ω ∂μ) / (chiReal L β : ℂ)) / (phi L β θ : ℂ) := rfl
    rw [hh, (div_eq_iff hχ).mp hvv]
    field_simp
    ring_nf
    simp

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

private theorem marked_neg (L : ℕ) (β : ℝ≥0) (x : Site) :
    markedKernel L β (-x) = markedKernel L β x := by
  classical
  have hi (y : Site) : volumeMarkedTwoPoint L β y =
      ∫⁻ ω, (if y ∈ cluster ω 0 then mass (cluster ω 0) else 0) ∂percolationMeasure L β := by
    rw [volumeMarkedTwoPoint, ← lintegral_indicator (measurableSet_mem_cluster y)]
    rfl
  have h := lintegral_cluster_add L β 0 x
    (fun A => if (0 : Site) ∈ A then mass A else 0)
  rw [zero_add] at h
  unfold markedKernel
  rw [hi, hi]
  congr 2
  trans ∫⁻ ω, (if 0 ∈ cluster ω x then mass (cluster ω x) else 0) ∂percolationMeasure L β
  · rw [h]
    apply lintegral_congr
    intro ω
    simp only [mass, (add_left_injective x).encard_image]
    simp only [Set.image_add_right, Set.mem_preimage, zero_add]
  · apply lintegral_congr
    intro ω
    by_cases hx : x ∈ cluster ω 0
    · rw [cluster_eq_of_mem hx]
      simp [hx, mem_cluster_self]
    · have hy : 0 ∉ cluster ω x := fun h => hx ((mem_cluster_comm ω x 0).mp h)
      simp [hx, hy]

private theorem marked_eq_re (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    markedKernelHat L β θ = ((markedKernelHat L β θ).re : ℂ) := by
  apply (Complex.conj_eq_iff_re.mp ?_).symm
  rw [markedKernelHat, Complex.conj_tsum]
  have h (x : Site) : conj ((markedKernel L β x : ℂ) • mFourier x θ) =
      (markedKernel L β (-x) : ℂ) • mFourier (-x) θ := by
    rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, mFourier_neg, marked_neg]
  simp_rw [h]
  exact (Equiv.neg Site).tsum_eq fun x => (markedKernel L β x : ℂ) • mFourier x θ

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

private theorem marked_integrals {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    Integrable (fun ω => (mass (cluster ω 0)).toReal *
      (normalizedVolume L β (cluster ω 0) * ‖fourierMark θ (cluster ω 0)‖ ^ 2))
      (percolationMeasure L β) ∧
    markedKernelHat L β θ =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) : ℂ) := by
  let μ := percolationMeasure L β
  let M := volumeMoment L β 2
  let v := volumeMarkedTwoPoint L β
  let t := fun ω : Bond → Bool => transport θ (cluster ω 0)
  let d := fun ω : Bond → Bool => mass (cluster ω 0) ^ 2
  let Q := fun ω : Bond → Bool => (mass (cluster ω 0)).toReal ^ 2 * ‖fourierMark θ (cluster ω 0)‖ ^ 2
  have hd : (∫⁻ ω, d ω ∂μ) = M := rfl
  have hd₁ := (volumeMoment_lt_top hβ 2).ne
  have hv : ∑' x, v x = M := volumeMarked_sum L β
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
    filter_upwards [cluster_finite hβ] with ω hf
    obtain ⟨s, hs⟩ := hf.exists_finset_coe
    have hne : s.Nonempty := Finset.coe_nonempty.mp (hs ▸ ⟨0, mem_cluster_self ω 0⟩)
    simp only [t, d, Q, ← hs, transport_finite θ s hne, ENNReal.toReal_pow]
    ring
  have hQi : Integrable Q μ := (hti.sub hdi).congr he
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
  refine ⟨(hQi.div_const _).congr (Eventually.of_forall fun ω => (hi ω).symm), ?_⟩
  rw [marked_eq_re, volumeBiasedReal]
  apply congrArg Complex.ofReal
  rw [markedKernelHat, Complex.re_tsum (marked_fourier hβ θ).1,
    integral_congr_ae (Eventually.of_forall hi), integral_div, hQt]
  have hM : M.toReal = chiReal L β * zetaReal L β := volumeSecondMoment_toReal_eq hβ
  rw [div_div, mul_comm (zetaReal L β), ← hM, ← tsum_div_const]
  apply tsum_congr
  intro x
  rw [smul_eq_mul, Complex.re_ofReal_mul]
  unfold markedKernel
  ring

end Auxiliary75

theorem mark_residual_and_kernel_identities_of_inputs
    (h_attachment_normalization : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B) < ⊤ ∧
      HasDerivWithinAt (chiReal L)
        (rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B)).toReal
        (Set.Ici 0) β ∧
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B) =
        clusterAverage L β (finLift fun A => (A.card : ℝ≥0∞) * attachMoment L β A 1) ∧
      volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f A) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f B) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)))
    (h_fourier_mark_norm : ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (θ : UnitAddTorus (Fin 6)),
      volumeBiasedReal L β (fun A =>
          ‖(((A.encard : ℝ≥0∞).toReal : ℂ))⁻¹ * ∑' x : A, mFourier (x : Fin 6 → ℤ) θ‖ ^ 2) =
        phi L β θ)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let card : Set (Fin 6 → ℤ) → ℝ := fun A => (A.encard : ℝ≥0∞).toReal
    let X := fourierMark θ
    let N := markResidual L β θ
    let μ := percolationMeasure L β
    Integrable (fun ω => (card (cluster ω 0) : ℂ) * (conj (N (cluster ω 0)) * X (cluster ω 0))) μ ∧
    volumeBiasedComplex L β (fun _ A => conj (N A) * X A) = 0 ∧
    markVariance L β 0 = eta1 L β ∧
    Integrable (fun ω => card (cluster ω 0) *
      (normalizedVolume L β (cluster ω 0) * ‖X (cluster ω 0)‖ ^ 2)) μ ∧
    markedKernelHat L β θ =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖X A‖ ^ 2) : ℂ) ∧
    Summable (normalizedTwoPoint L β) ∧ Summable (markedKernel L β) ∧
    Summable (fun x => (markedKernel L β x : ℂ) • mFourier x θ) ∧
    Integrable (fun k => (markedKernelHat L β k).re ^ 2) (nuMeasure L β) ∧
    (∑' x, normalizedTwoPoint L β x) = 1 ∧ (∑' x, markedKernel L β x) = 1 := by
  have hm := (h_attachment_normalization L hL β hβ).2.2.2.1
  have hG := Auxiliary49.flowG_pos_of_mean_one hβ hm
  have hb := phi_bounds_of_inputs h_fourier_mark_norm hL hβ θ
  have ho := Auxiliary75.orthogonal hL hβ θ hG (hb.2.2.1.trans_le hb.2.2.2)
    (h_fourier_mark_norm L β hβ θ)
  have hi := Auxiliary75.marked_integrals hβ θ
  have hf := Auxiliary75.marked_fourier hβ θ
  have hq := Auxiliary75.marked_mass hβ
  exact ⟨ho.1, ho.2, Auxiliary75.variance_zero hL hβ hm, hi.1, hi.2, summable_normalizedTwoPoint hβ,
    hq.1, hf.1, hf.2, tsum_normalizedTwoPoint hβ, hq.2⟩

end Z6
