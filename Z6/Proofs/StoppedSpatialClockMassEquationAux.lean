module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import all Z6.Proofs.NormalizedSpatialPathDeficitEquation
import all Z6.Proofs.NormalizedSpatialPathDeficitEquationAux
import all Z6.Proofs.NormalizedScalarPathDeficitEquations
import all Z6.Proofs.RankOnePathDeficitLossIdentities
import all Z6.Proofs.LabelledLatticeIntegrability
import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import Z6.Proofs.CycleRayleighRateCurvature
import all Z6.Proofs.SigmaTransformEqRayleigh
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Curvature and moments for the stopped spatial clock
Auxiliary for: clk:spatial-transport#mass-equation
-/
public section
open Filter MeasureTheory UnitAddTorus
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology ContDiff RealInnerProductSpace
namespace Z6
namespace Auxiliary783
open Set Classical
noncomputable section
private abbrev E := EuclideanSpace ℝ (Fin 6)
private abbrev Label := (Finset Site × Finset Bond) × ℕ × Site × Site

open Laplacian

private def ray (i : Fin 6) (t : ℝ) : E := t • EuclideanSpace.single i (1 : ℝ)

private theorem along {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F}
    (hf : ContDiffAt ℝ 2 f 0) (i : Fin 6) :
    ContDiffAt ℝ 2 (fun t => f (ray i t)) 0 :=
  (show ContDiffAt ℝ 2 f (ray i 0) by simpa [ray] using hf).comp 0
    (contDiffAt_id.smul contDiffAt_const)

private theorem second_le {f g : ℝ → ℝ} (hf : ContDiffAt ℝ 2 f 0) (hg : ContDiffAt ℝ 2 g 0)
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), g 0 - g t ≤ f 0 - f t) :
    iteratedDeriv 2 f 0 ≤ iteratedDeriv 2 g 0 := by
  have hm : IsLocalMax (f - g) 0 := by
    filter_upwards [h] with t ht
    change f t - g t ≤ f 0 - g 0
    linarith
  rw [← sub_nonpos, ← iteratedDeriv_sub (n := 2) hf hg]
  by_contra! hp
  have h' := hp
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one] at h'
  have hmin := isLocalMin_of_deriv_deriv_pos h' hm.deriv_eq_zero (hf.sub hg).continuousAt
  have he : f - g =ᶠ[𝓝 0] fun _ => (f - g) 0 := by
    filter_upwards [hm, hmin] with x hx hx' using le_antisymm hx hx'
  rw [he.iteratedDeriv_eq 2, iteratedDeriv_const] at hp
  simp at hp

private theorem cos_second (a : ℝ) :
    iteratedDeriv 2 (fun t : ℝ => Real.cos (t*a)) 0 = -a^2 := by
  have h : deriv (fun t : ℝ => Real.cos (t*a)) = fun t => -Real.sin (t*a) * a := by
    funext t
    simp
  rw [show (2 : ℕ) = 1 + 1 by rfl, iteratedDeriv_succ, iteratedDeriv_one, h]
  simp [sq]

section Fourier
variable {α : Type} [MeasurableSpace α] [Countable α] [MeasurableSingletonClass α]
  {μ : Measure α} {w : α → ℝ}

private def wave (μ : Measure α) (v : α → E) (w : α → ℝ) (k : E) : ℂ :=
  ∫ p, Complex.exp (Complex.I * (inner ℝ k (v p) : ℝ)) * (w p : ℂ) ∂μ

private theorem drop_eq {v : α → E} (hw : Integrable w μ) (k : E) :
    (wave μ v w 0).re - (wave μ v w k).re =
      ∫ p, (1 - Real.cos (inner ℝ k (v p))) * w p ∂μ := by
  have hi : Integrable (fun p => Complex.exp (Complex.I * (inner ℝ k (v p) : ℝ)) * (w p : ℂ)) μ := by
    refine hw.mono (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun p => ?_)
    simp [mul_comm Complex.I]
  unfold wave
  simp only [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul,
    integral_complex_ofReal, Complex.ofReal_re]
  change _ - RCLike.re (∫ p, Complex.exp (Complex.I * (inner ℝ k (v p) : ℝ)) * (w p : ℂ) ∂μ) = _
  rw [← integral_re hi, ← integral_sub hw hi.re]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp [RCLike.re_to_complex, Complex.mul_re, Complex.exp_re, sub_mul]

private theorem drop_nn {v : α → E} (hw : Integrable w μ) (h0 : ∀ p, 0 ≤ w p) (k : E) :
    0 ≤ (wave μ v w 0).re - (wave μ v w k).re := by
  rw [drop_eq hw]
  exact integral_nonneg fun p => mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (h0 p)

-- A bound for the loss of a positive transform controls every finite partial
-- sum of its second moment. This avoids assuming an extra spatial moment.
private theorem moment [IsFiniteMeasure μ] {v : α → E} (hw : Integrable w μ) (h0 : ∀ p, 0 ≤ w p)
    {F : E → ℝ} (hf : ∀ i, ContDiffAt ℝ 2 (fun t => F (ray i t)) 0)
    (h : ∀ᶠ k in 𝓝 (0 : E), (wave μ v w 0).re - (wave μ v w k).re ≤ F 0 - F k) :
    Integrable (fun p => ‖v p‖ ^ 2 * w p) μ := by
  have hc (i : Fin 6) : Integrable (fun p => (v p i)^2 * w p) μ := by
    rw [← Measure.sum_smul_dirac μ]
    refine integrable_sum_dirac (fun p => measure_ne_top μ {p})
      (summable_of_sum_le (c := -iteratedDeriv 2 (fun t => F (ray i t)) 0)
        (fun p => mul_nonneg ENNReal.toReal_nonneg (norm_nonneg _)) ?_)
    intro s
    let g (p : α) (t : ℝ) := μ.real {p} * (Real.cos (t * v p i) * w p)
    have hg (p : α) (_ : p ∈ s) : ContDiffAt ℝ (↑(2 : ℕ)) (g p) 0 := by unfold g; fun_prop
    have he := second_le (hf i) (g := fun t => ∑ p ∈ s, g p t) (ContDiffAt.sum hg)
    have h' : ∀ᶠ t in 𝓝 (0 : ℝ), (∑ p ∈ s, g p 0) - (∑ p ∈ s, g p t) ≤
        F (ray i 0) - F (ray i t) := by
      have hr : Tendsto (ray i) (𝓝 0) (𝓝 0) := by
        have hcont : Continuous (ray i) := by unfold ray; fun_prop
        simpa only [show ray i 0 = 0 by simp [ray]] using hcont.tendsto 0
      filter_upwards [hr.eventually h] with t ht
      rw [show ray i 0 = 0 by simp [ray]]
      refine le_trans ?_ ht
      rw [drop_eq hw]
      let a (p : α) := (1 - Real.cos (inner ℝ (ray i t) (v p))) * w p
      have ha : Integrable a μ := by
        refine (hw.norm.const_mul 2).mono (measurable_of_countable _).aestronglyMeasurable
          (ae_of_all _ fun p => ?_)
        dsimp only [a]
        rw [norm_mul, Real.norm_of_nonneg (by positivity : 0 ≤ 2 * ‖w p‖)]
        exact mul_le_mul_of_nonneg_right (by
          rw [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (Real.cos_le_one _))]
          linarith [Real.neg_one_le_cos (inner ℝ (ray i t) (v p))]) (norm_nonneg _)
      refine le_trans ?_ (setIntegral_le_integral ha (ae_of_all _ fun p =>
        mul_nonneg (sub_nonneg.mpr (Real.cos_le_one _)) (h0 p)) (s := (s : Set α)))
      rw [setIntegral_finset s ha.integrableOn, ← Finset.sum_sub_distrib]
      refine Finset.sum_le_sum fun p _ => le_of_eq ?_
      simp [a, g, ray, real_inner_smul_left, EuclideanSpace.inner_single_left, smul_eq_mul]
      ring
    specialize he h'
    rw [iteratedDeriv_fun_sum hg] at he
    refine le_neg.mpr (he.trans_eq ?_)
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    unfold g
    rw [iteratedDeriv_const_mul_field, iteratedDeriv_mul_const_field, cos_second,
      Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (h0 p)), measureReal_def]
    ring
  simpa only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, Finset.sum_mul] using
    (integrable_finsetSum Finset.univ fun i _ => hc i)

private theorem char_lap {ν : Measure E} [IsFiniteMeasure ν]
    (hi : Integrable (fun x => ‖x‖ ^ 2) ν) :
    ContDiffAt ℝ 2 (charFun ν) 0 ∧ laplacian (charFun ν) 0 = -↑(∫ x, ‖x‖ ^ 2 ∂ν) := by
  have hm : MemLp id (↑(2 : ℕ)) ν := by
    norm_num
    exact (memLp_two_iff_integrable_sq_norm (by fun_prop)).2 hi
  refine ⟨by simpa using (contDiff_charFun hm).contDiffAt (x := 0), ?_⟩
  have hc (i : Fin 6) (_ : i ∈ Finset.univ) : Integrable (fun x : E => (x i)^2) ν := by
    refine hi.mono (by fun_prop) (ae_of_all _ fun x => ?_)
    simp only [Real.norm_of_nonneg (sq_nonneg _), EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs]
    refine le_trans ?_ (le_abs_self _)
    exact Finset.single_le_sum (f := fun j => (x j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis _
    (EuclideanSpace.basisFun (Fin 6) ℝ)]
  simp only [EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, sq_abs, integral_finsetSum _ hc,
    Complex.ofReal_sum, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [iteratedFDeriv_charFun hm]
  simp [Fin.prod_univ_two, EuclideanSpace.inner_single_right, ← sq]
  simp only [← Complex.ofReal_pow, integral_complex_ofReal]

private theorem curvature {v : α → E} (hw : Integrable w μ) (h0 : ∀ p, 0 ≤ w p)
    (hi : Integrable (fun p => ‖v p‖ ^ 2 * w p) μ) :
    ContDiffAt ℝ 2 (wave μ v w) 0 ∧
    (laplacian (wave μ v w) 0).re = -(∫ p, ‖v p‖ ^ 2 * w p ∂μ) := by
  let d (p : α) : ℝ≥0 := ⟨w p, h0 p⟩
  let ν := μ.withDensity (fun p => (d p : ℝ≥0∞))
  have hd' (x : α) : (d x : ℝ) = w x := rfl
  have hd : Measurable d := measurable_of_countable _
  have hv : Measurable v := measurable_of_countable _
  have hi₀ : Integrable (fun _ => (1:ℝ)) ν :=
    (integrable_withDensity_iff_integrable_coe_smul hd).2 (by simpa [smul_eq_mul, hd'] using hw)
  let : IsFiniteMeasure ν := (integrable_const_iff.mp hi₀).resolve_left one_ne_zero
  have hi' : Integrable (fun x => ‖x‖ ^ 2) (ν.map v) := by
    rw [integrable_map_measure (by fun_prop) hv.aemeasurable]
    exact (integrable_withDensity_iff_integrable_coe_smul hd).2
      (by simpa [smul_eq_mul, hd', Function.comp_def, mul_comm] using hi)
  have he : wave μ v w = charFun (ν.map v) := by
    funext k
    rw [charFun, integral_map hv.aemeasurable (by fun_prop),
      integral_withDensity_eq_integral_toReal_smul hd.coe_nnreal_ennreal
        (ae_of_all _ fun _ => ENNReal.coe_lt_top)]
    unfold wave
    refine integral_congr_ae (ae_of_all _ fun p => ?_)
    simp [Complex.real_smul, hd', real_inner_comm k, mul_comm]
  rw [he]
  obtain ⟨hc,hl⟩ := char_lap hi'
  refine ⟨hc, ?_⟩
  rw [hl, integral_map hv.aemeasurable (by fun_prop), integral_withDensity_eq_integral_toReal_smul hd.coe_nnreal_ennreal
        (ae_of_all _ fun _ => ENNReal.coe_lt_top)]
  simp [smul_eq_mul, hd', mul_comm]

end Fourier

variable {L : ℕ} {β : ℝ≥0}

private def displacement (p : Label) := latticeEuclid (p.2.2.2 - p.2.2.1)
private def sourceDisp (p : ℕ × ℕ × Site) := latticeEuclid p.2.2
private def piv (p : Label) : ℝ := p.2.1
private def f (d : Site) : ℝ := ‖latticeEuclid d‖ ^ 2

private theorem rank_one (L : ℕ) (β : ℝ≥0) (k : E) :
    labelledPhasedClockH L β (F19.rescaledTorusFrequency 1 k) (fun _ => 1) =
      phasedPathDeficit L β 1 k := by
  unfold labelledPhasedClockH phasedPathDeficit rootBracketComplex
  simp_rw [Auxiliary555.pathSum_one]
  simp only [pathUnion, Finset.univ_unique, Fin.default_eq_zero, Finset.singleton_biUnion,
    one_mul, Auxiliary855.phase_eq]
  refine integral_congr_ae (ae_of_all _ fun η => ?_)
  dsimp only
  refine congrArg (fun x : ℂ => x / (((cluster η 0).encard : ℝ≥0∞).toReal : ℂ)) ?_
  apply congrArg (fun g : Finset Site → ℂ => finLift g (cluster η 0))
  funext A
  exact (Auxiliary580.pair_labels L A A (fun u v : Auxiliary580.Out A => Auxiliary580.vol L β A u v k)).trans
    (Auxiliary580.pair_vol L β A A A A (by rfl) k)

private theorem path_diff (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) : ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0 := by
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  obtain ⟨a,ha,ha'⟩ := exists_between hx
  have hi : (β : ℝ) ∈ Ioo a (t : ℝ) := ⟨ha',by exact_mod_cast hbt⟩
  have he := Auxiliary565.side_eq hL ha ht 1 hi
  rw [Real.toNNReal_coe] at he
  rw [he]
  exact ((Auxiliary565.sides hL ha ht (Auxiliary565.del₁ (n := 1)) hi).2.choose_spec.1.sub
    (Auxiliary565.sides hL ha ht (Auxiliary565.del₂ (n := 1)) hi).2.choose_spec.1).contDiffAt

private theorem mass_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    clockMuH L β univ = clockLabelledMeasure L β univ := by
  simp only [clockMuH, Measure.map_apply measurable_snd MeasurableSet.univ, preimage_univ,
    clockSeedH, clockLabelledMeasure, F18.seedClockSum, Measure.sum_apply _ MeasurableSet.univ,
    _root_.sum_apply, smul_apply, Measure.dirac_apply' _ MeasurableSet.univ,
    indicator_univ, Pi.one_apply, smul_eq_mul, mul_one, Measure.map_apply (measurable_of_countable _)
    MeasurableSet.univ, Auxiliary883.exteriorLabels_mass hb]

private theorem bdd : BddAbove (Set.range fun _ : ℕ => ‖(1:ℂ)‖) := by simp

private theorem path_wave (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    phasedPathDeficit L β 1 = wave (clockLabelledMeasure L β) displacement (fun _ => 1) := by
  funext k
  let θ := F19.rescaledTorusFrequency 1 k
  have hi := Auxiliary883.label_integrable hβ θ (φ := fun _ => 1) (ψ := fun _ => 1) bdd (by simp)
  rw [← rank_one, Auxiliary883.label_eq hβ θ _ hi]
  simp only [clockLabelledH, θ, Auxiliary855.phase_eq, wave, Complex.ofReal_one, displacement]

private theorem label_finite (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    IsFiniteMeasure (clockLabelledMeasure L β) := by
  have hi := Auxiliary883.label_integrable hβ (F19.rescaledTorusFrequency 1 0)
    (φ := fun _ => 1) (ψ := fun _ => 1) bdd (by simp)
  simp only [Auxiliary855.phase_eq, inner_zero_left, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, mul_one] at hi
  exact (integrable_const_iff.mp hi).resolve_left one_ne_zero

private theorem path_moment (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) :
    Integrable (fun p => ‖displacement p‖ ^ 2) (clockLabelledMeasure L β) ∧
    (laplacian (phasedPathDeficit L β 1) 0).re =
      -clockLabelledH L β f (fun _ => 1) := by
  let μ := clockLabelledMeasure L β
  have : IsFiniteMeasure μ := label_finite hb
  have hd := path_diff hL hb hx
  rw [path_wave hb] at hd ⊢
  have hw : Integrable (fun _ => (1 : ℝ)) μ := integrable_const _
  have hi := moment (v := displacement) hw (fun _ => zero_le_one)
    (F := Complex.reCLM ∘ wave μ displacement (fun _ => 1))
    (along (Complex.reCLM.contDiff.contDiffAt.comp 0 hd)) (Eventually.of_forall fun _ => le_rfl)
  exact ⟨by simpa only [mul_one] using hi, (curvature hw (fun _ => zero_le_one) hi).2⟩

private theorem path_zero (hb : (β : ℝ≥0∞) < criticalIntensity L) (hu : 0 < cycleUnitU L β 2) :
    clockH L β univ < ⊤ ∧
    (phasedPathDeficit L β 1 0).re = clockHTransform L β (0:ℝ) * cycleUnitU L β 2 := by
  have := label_finite hb
  have h : clockH L β univ =
      ENNReal.ofReal (cycleUnitU L β 2)⁻¹ * clockLabelledMeasure L β univ := by
    rw [clockH, smul_apply, smul_eq_mul, mass_eq hb]
  refine ⟨by rw [h]; finiteness, ?_⟩
  rw [path_wave hb]
  simp [wave, clockHTransform, clockTest, measureReal_def, h, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (inv_nonneg.mpr hu.le)]
  field_simp

private theorem gen_test (N : ℕ) :
    clockGeneratorTest (fun _ => (1:ℂ)) N = ((3 * (N : ℝ) : ℝ) : ℂ) := by
  simp [clockGeneratorTest]
  ring

private theorem piv_int (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable piv (clockLabelledMeasure L β) := by
  have hi := Auxiliary883.label_integrable hb (F19.rescaledTorusFrequency 1 0)
    (φ := fun _ => 1) (ψ := clockGeneratorTest (fun _ => 1)) bdd (by simp)
  simp only [Auxiliary855.phase_eq, inner_zero_left, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, one_mul, gen_test] at hi
  unfold piv
  simpa using hi.re.div_const 3

private theorem gen_wave (L : ℕ) (β : ℝ≥0) (k : E) :
    clockLabelledH L β (fun d => mFourier d (F19.rescaledTorusFrequency 1 k))
      (clockGeneratorTest (fun _ => (1:ℂ))) =
      3 * wave (clockLabelledMeasure L β) displacement piv k := by
  rw [clockLabelledH, wave, ← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun p => ?_)
  simp only [Auxiliary855.phase_eq, gen_test, Complex.ofReal_mul, Complex.ofReal_ofNat, displacement, piv]
  ring

-- Specialize the joining-pair identification from SigmaTransformEqRayleigh

private theorem rayleigh_data (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      (∀ θ : UnitAddTorus (Fin 6),
        HasDerivWithinAt (fun b : ℝ => Real.log (chiReal L b * phi L b.toNNReal θ))
          (flowG L β * chiReal L β * (markRayleigh L β θ).re) (Ici 0) (β : ℝ)) ∧
      (∀ i, ContDiffAt ℝ 2 (Auxiliary565.axis L β i) 0) ∧
      -(∑ i, iteratedDeriv 2 (Auxiliary565.axis L β i) 0) = xiSqReal L β * (1 + uRate L β) := by
  refine cycle_rayleigh_rate_curvature_of_inputs ?_ δ M c₀ K K' hc₀ hc₁
  intro L β hβ θ
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp [Auxiliary829.sigma_zero_left, Auxiliary829.contactOperator_zero_left, markRayleigh, volumeBiasedComplex]
  have he : (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ) =
      clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)) := by
    rw [← (Auxiliary140.sigma_pairing hL hβ θ).2]
    exact (Complex.conj_eq_iff_re.mp (Auxiliary829.conj_sigma_transform L β θ)).symm
  refine ⟨Auxiliary829.sigma_summable hL hβ, he, ?_⟩
  by_cases hp : phi L β θ = 0
  · change clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)) = _
    rw [Auxiliary829.inner_zero_of_phi_zero hL hβ θ hp, hp, Complex.ofReal_zero, mul_zero]
  exact (div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hp)).symm

private theorem split_moments {α γ : Type} [MeasurableSpace α] [MeasurableSpace γ]
    [Countable α] [Countable γ] [MeasurableSingletonClass α] [MeasurableSingletonClass γ]
    {μ : Measure α} {ν : Measure γ} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {x : α → E} {y : γ → E} {w : α → ℝ} {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hw : Integrable w μ) (h0 : ∀ p, 0 ≤ w p) {F : E → ℝ}
    (hd : ∀ i, ContDiffAt ℝ 2 (fun t => F (ray i t)) 0)
    (he : ∀ᶠ k in 𝓝 (0:E), F k =
      a * (wave μ x w k).re + b * (wave ν y (fun _ => 1) k).re) :
    Integrable (fun p => ‖x p‖ ^ 2 * w p) μ ∧ Integrable (fun p => ‖y p‖ ^ 2) ν := by
  have h1 : Integrable (fun _ => (1 : ℝ)) ν := integrable_const _
  constructor
  · refine moment hw h0 (F := fun k => F k / a) (fun i => (hd i).div_const a) ?_
    filter_upwards [he] with k hk
    rw [← sub_div, le_div_iff₀ ha, he.self_of_nhds, hk]
    linarith only [mul_nonneg hb.le (drop_nn (v := y) h1 (fun _ => zero_le_one) k)]
  · suffices Integrable (fun p => ‖y p‖ ^ 2 * 1) ν by simpa using this
    refine moment h1 (fun _ => zero_le_one) (F := fun k => F k / b)
      (fun i => (hd i).div_const b) ?_
    filter_upwards [he] with k hk
    rw [← sub_div, le_div_iff₀ hb, he.self_of_nhds, hk]
    linarith only [mul_nonneg ha.le (drop_nn (v := x) hw h0 k)]

private theorem lap_gen (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ))
    (ha : ∀ i, ContDiffAt ℝ 2 (Auxiliary565.axis L β i) 0)
    (hs : -(∑ i, iteratedDeriv 2 (Auxiliary565.axis L β i) 0) = xiSqReal L β * (1 + uRate L β))
    {D R : E → ℂ} (hd : ContDiffAt ℝ 2 D 0) (hr : ContDiffAt ℝ 2 R 0)
    {a b c : ℝ} (hb' : 0 < b) (hc : 0 < c)
    (he : ∀ᶠ k in 𝓝 (0:E), D k =
      (a : ℂ) * markRayleigh L β (Auxiliary580.θ k) * phasedPathDeficit L β 1 k +
      (b : ℂ) * wave (clockLabelledMeasure L β) displacement piv k +
      (c : ℂ) * clockPhasedSource L β (fun _ => 1) k + R k) :
    Integrable (fun p => ‖displacement p‖ ^ 2 * piv p) (clockLabelledMeasure L β) ∧
    Integrable (fun p => ‖sourceDisp p‖ ^ 2) (F18.sourceLaw L β) ∧
    ContDiffAt ℝ 2 (clockPhasedSource L β (fun _ => 1)) 0 ∧
    0 ≤ -(laplacian (clockPhasedSource L β (fun _ => 1)) 0).re ∧
    (laplacian D 0).re =
      a * ((laplacian (phasedPathDeficit L β 1) 0).re -
        xiSqReal L β * (1 + uRate L β) * (phasedPathDeficit L β 1 0).re) -
      b * clockLabelledH L β f (fun N => (N : ℝ)) +
      c * (laplacian (clockPhasedSource L β (fun _ => 1)) 0).re +
      (laplacian R 0).re := by
  let H := phasedPathDeficit L β 1
  let N := wave (clockLabelledMeasure L β) displacement piv
  let S := clockPhasedSource L β (fun _ => 1)
  let F := fun k => (D k).re - (R k).re - a * (markRayleigh L β (Auxiliary580.θ k)).re * (H k).re
  have hH := path_diff hL hb hx
  have hf (i : Fin 6) : ContDiffAt ℝ 2 (fun t => F (ray i t)) 0 := by
    have hax : ContDiffAt ℝ 2 (fun t => (markRayleigh L β (Auxiliary580.θ (ray i t))).re) 0 := by
      simp only [ray, Auxiliary565.axis_eq]
      exact ha i
    have re := Complex.reCLM.contDiff (n := (2 : WithTop ℕ∞))
    exact (((re.contDiffAt.comp 0 (along hd i)).sub (re.contDiffAt.comp 0 (along hr i))).sub
      ((contDiffAt_const.mul hax).mul (re.contDiffAt.comp 0 (along hH i))))
  have hn := piv_int hb
  have h0 (p : Label) : 0 ≤ piv p := Nat.cast_nonneg _
  have h1 : Integrable (fun _ => (1 : ℝ)) (F18.sourceLaw L β) := by
    simpa using (Auxiliary883.source_integrable hb (fun _ => (1:ℂ)) (M := 1) (by simp)).re
  have := label_finite hb
  have : IsFiniteMeasure (F18.sourceLaw L β) := (integrable_const_iff.mp h1).resolve_left one_ne_zero
  have hw : S = wave (F18.sourceLaw L β) sourceDisp (fun _ => 1) := by
    funext k
    simp only [S, clockPhasedSource, wave, sourceDisp, Complex.ofReal_one]
  obtain ⟨hi,hj⟩ := split_moments (x := displacement) (y := sourceDisp) (ν := F18.sourceLaw L β)
    hb' hc hn h0 (F := F) hf (by
      filter_upwards [he] with k hk
      unfold F
      rw [hk, ← hw, ← Auxiliary565.real_ray hb k]
      simp only [S, H, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.mul_im]
      ring)
  obtain ⟨hnc,hnl⟩ := curvature hn h0 hi
  obtain ⟨hsc,hsl⟩ := curvature (v := sourceDisp) h1 (fun _ => zero_le_one)
    (by simpa only [mul_one] using hj)
  rw [← hw] at hsc hsl
  refine ⟨hi,hj,hsc,?_,?_⟩
  · change 0 ≤ -(laplacian S 0).re
    rw [hsl,neg_neg]
    exact integral_nonneg fun p => mul_nonneg (sq_nonneg _) zero_le_one
  let G := fun k => (a : ℂ) * markRayleigh L β (Auxiliary580.θ k) * H k +
    (b : ℂ) * N k + (c • S) k + R k
  have heg : D =ᶠ[𝓝 0] G := by
    filter_upwards [he] with k hk
    simpa only [G, H, N, S, Pi.smul_apply, Complex.real_smul] using hk
  have hcs : ContDiffAt ℝ 2 (c • S) 0 := contDiffAt_const.smul hsc
  have h := Auxiliary565.lap_equation hL hb ha hs a b (hd.congr_of_eventuallyEq heg.symm)
    hH hnc hcs hr (fun _ => rfl)
  rw [← (InnerProductSpace.laplacian_congr_nhds heg).eq_of_nhds, hnl,
    InnerProductSpace.laplacian_smul c hsc, Complex.smul_re, smul_eq_mul, mul_neg, ← sub_eq_add_neg] at h
  exact h

private theorem sig_eq (L : ℕ) :
    (fun b : ℝ => clockSigma L b.toNNReal (0:ℝ)) = fun b : ℝ =>
      clockLabelledH L b.toNNReal f (fun _ => 1) /
        (cycleUnitU L b.toNNReal 2 * xiSqReal L b.toNNReal) := by
  funext b
  have he (n : ℝ) : clockTest n (0:ℝ) = fun _ => 1 := by funext N; simp [clockTest]
  simp only [clockSigma, he, RCLike.ofReal_real_eq_id, id_eq]
  rfl

private theorem raw_deriv (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) {d : ℝ}
    (hd : HasDerivAt (fun b : ℝ => (laplacian (phasedPathDeficit L b.toNNReal 1) 0).re)
      d (β : ℝ)) :
    HasDerivAt (fun b : ℝ => clockLabelledH L b.toNNReal f (fun _ => 1)) (-d) (β : ℝ) := by
  refine hd.neg.congr_of_eventuallyEq ?_
  have hc : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  filter_upwards [lt_mem_nhds hx, (ENNReal.continuous_ofReal.tendsto (β:ℝ)).eventually
    (gt_mem_nhds hc)] with b h₀ h
  have h' := (path_moment hL (β := b.toNNReal) h (by rwa [Real.coe_toNNReal _ h₀.le])).2
  exact (neg_eq_iff_eq_neg.mpr h').symm

private theorem normalized (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) (hg : 0 < flowG L β * chiReal L β)
    (hu : 0 < cycleUnitU L β 2) (hz : 0 < xiSqReal L β)
    {R : E → ℂ} {d : ℝ}
    (hd : HasDerivAt (fun b : ℝ => (laplacian (phasedPathDeficit L b.toNNReal 1) 0).re)
      d (β : ℝ))
    (he : d = 2 * (flowG L β * chiReal L β) * ((laplacian (phasedPathDeficit L β 1) 0).re -
        xiSqReal L β * (1 + uRate L β) * (phasedPathDeficit L β 1 0).re) -
      3 * switchingFactor L β * clockLabelledH L β f (fun N => (N : ℝ)) +
      cycleUnitU L β 3 * (laplacian (clockPhasedSource L β (fun _ => 1)) 0).re +
      (laplacian R 0).re) :
    let sig := fun b : ℝ => clockSigma L b.toNNReal (0:ℝ)
    let unit := flowG L β * chiReal L β * cycleUnitU L β 2 * xiSqReal L β
    DifferentiableWithinAt ℝ sig (Ici 0) β ∧
    timeDeriv L sig β + (2 + 2 * gRate L β + timeDeriv L (flowLambda L) β / flowLambda L β +
      uRate L β) * sig β =
      2 * (1 + uRate L β) * clockHTransform L β (0:ℝ) +
      3 * switchingFactor L β * clockLabelledH L β f (fun N => (N:ℝ)) / unit +
      (clockSpatialSource L β (fun _ => 1)).re - (laplacian R 0).re / unit := by
  have hc : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by simpa using hb
  have hp : 0 < cycleUnitU L (β:ℝ).toNNReal 2 * xiSqReal L (β:ℝ).toNNReal := by
    simpa using mul_pos hu hz
  obtain ⟨h₁,h₂⟩ := Auxiliary564.divide hx hc hg (Auxiliary565.spatial_unit hL hb hx hg 1) hp
    (raw_deriv hL hb hx hd)
  intro sig unit
  have hsig : sig = _ := sig_eq L
  rw [hsig]
  unfold unit
  refine ⟨h₁.differentiableWithinAt, ?_⟩
  rw [(path_moment hL hb hx).2, (path_zero hb hu).2, cycleUnitU_succ L β 2] at he
  simp only [Nat.cast_one, Real.toNNReal_coe, he] at h₂
  rw [clockSpatialSource, Complex.div_ofReal_re, Complex.neg_re]
  simp only [Real.toNNReal_coe]
  have hG := Auxiliary243.flowG_pos hL hb
  have hχ := chiReal_pos hc
  convert h₂ using 1
  · ring
  · field_simp
    ring

private theorem lower_bound {C c A : ℝ} (hC : 0 < C) (hc : 0 < c)
    (hg : 0 < flowG L β * chiReal L β) (hu : 0 < cycleUnitU L β 2)
    (hz : 0 < xiSqReal L β) (ha : 0 < switchingFactor L β)
    (hl : 0 < flowLambda L β) (hl' : flowLambda L β ≤ 1)
    (hsmall : A * flowLambda L β ≤ 1 / 4)
    (hr : |gRate L β| + |vRate L β| + |uRate L β| ≤ A * flowLambda L β)
    (hd : 10 * flowLambda L β ^ 2 ≤ -timeDeriv L (flowLambda L) β)
    {R : E → ℂ}
    (hR : ‖laplacian R 0‖ ≤ C * flowLambda L β ^ (c / 2) *
      (flowG L β * chiReal L β * cycleUnitU L β 2) * corrLength L β ^ 2)
    (hs : 0 ≤ -(laplacian (clockPhasedSource L β (fun _ => 1)) 0).re)
    (he : let sig := fun b : ℝ => clockSigma L b.toNNReal (0:ℝ)
          let unit := flowG L β * chiReal L β * cycleUnitU L β 2 * xiSqReal L β
          timeDeriv L sig β + (2 + 2 * gRate L β + timeDeriv L (flowLambda L) β / flowLambda L β +
            uRate L β) * sig β =
            2 * (1 + uRate L β) * clockHTransform L β (0:ℝ) +
            3 * switchingFactor L β * clockLabelledH L β f (fun N => (N:ℝ)) / unit +
            (clockSpatialSource L β (fun _ => 1)).re - (laplacian R 0).re / unit) :
    let sig := fun b : ℝ => clockSigma L b.toNNReal (0:ℝ);
    -C ≤ timeDeriv L sig β + 3 * sig β := by
  intro sig
  have hsig : 0 ≤ sig β := by
    change 0 ≤ clockSigma L (β : ℝ).toNNReal (0:ℝ)
    rw [Real.toNNReal_coe, clockSigma]
    simp only [clockTest, zero_div, sub_zero, one_pow, RCLike.ofReal_real_eq_id, id_eq,
      clockLabelledH]
    exact div_nonneg (integral_nonneg fun p => mul_nonneg (sq_nonneg _) zero_le_one)
      (mul_pos hu hz).le
  have hH : 0 ≤ clockHTransform L β (0:ℝ) := by
    simp only [clockHTransform, clockTest, zero_div, sub_zero, one_pow]
    exact integral_nonneg fun _ => zero_le_one
  have hn : 0 ≤ clockLabelledH L β f (fun N => (N:ℝ)) :=
    integral_nonneg fun _ => mul_nonneg (sq_nonneg _) (Nat.cast_nonneg _)
  have hsrc : 0 ≤ (clockSpatialSource L β (fun _ => 1)).re := by
    rw [clockSpatialSource, Complex.div_ofReal_re, Complex.neg_re]
    exact div_nonneg hs hz.le
  have hh := hr.trans hsmall
  have hv := abs_nonneg (vRate L β)
  have hga := abs_nonneg (gRate L β)
  have hu' : 0 ≤ 1 + uRate L β := by linarith only [hh, hv, hga, neg_le_abs (uRate L β)]
  have hd' : timeDeriv L (flowLambda L) β / flowLambda L β ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith only [hd, sq_nonneg (flowLambda L β)]) hl.le
  have hcoeff : 2 + 2 * gRate L β + timeDeriv L (flowLambda L) β / flowLambda L β +
      uRate L β ≤ 3 := by
    linarith only [hh, hv, hd', abs_nonneg (uRate L β), le_abs_self (gRate L β), le_abs_self (uRate L β)]
  have hunit := mul_pos (mul_pos hg hu) hz
  have hrem := (Complex.re_le_norm _).trans hR
  rw [corrLength_sq] at hrem
  have he' : (laplacian R 0).re /
      (flowG L β * chiReal L β * cycleUnitU L β 2 * xiSqReal L β) ≤ C := by
    rw [div_le_iff₀ hunit, ← mul_assoc]
    exact hrem.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_of_le_one_right hC.le (Real.rpow_le_one hl.le hl' (by positivity))) (mul_pos hg hu).le) hz.le)
  refine le_trans ?_ (add_le_add_right (mul_le_mul_of_nonneg_right hcoeff hsig) _)
  rw [he]
  linarith only [he', hsrc, mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hu') hH,
    div_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 3) ha.le) hn) hunit.le]

end
end Auxiliary783
end Z6
