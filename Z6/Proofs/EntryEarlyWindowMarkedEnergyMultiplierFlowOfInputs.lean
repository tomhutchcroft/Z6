module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import all Z6.Common.FlowRatesContinuous
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.AttachmentNormalizationAux
import Z6.Foundations.FourierMarkNorm
import Z6.Model.Monotonicity
import Z6.Proofs.EntryEarlyPivotalAndSmallSeedEstimates
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.MarkedFourierEnvelopeOfContractionAux
import Z6.Assembly.MarkResidualAndKernelIdentities
import Z6.Proofs.EntryEarlyWindowMarkedEnergyMultiplierFlowOfInputsAux

/-! # Marked energy evolution with a radial multiplier on the early window -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2614

open Auxiliary2965 (Site Config size measurable_size)

private abbrev Freq := UnitAddTorus (Fin 6)

private noncomputable abbrev moment (L : ℕ) (x : ℝ) : ℝ :=
  (volumeMoment L x.toNNReal 2).toReal

private noncomputable abbrev coefficient (L : ℕ) (β : ℝ≥0) (z : Site) : ℝ :=
  (volumeMarkedTwoPoint L β z).toReal

private theorem coefficient_sum {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Summable (coefficient L β) ∧ ∑' z, coefficient L β z = moment L β := by
  have ht : ∑' z, volumeMarkedTwoPoint L β z ≠ ⊤ := by
    rw [Auxiliary75.volumeMarked_sum]
    exact (volumeMoment_lt_top hβ 2).ne
  refine ⟨ENNReal.summable_toReal ht, ?_⟩
  unfold coefficient
  rw [← ENNReal.tsum_toReal_eq (fun z => ne_top_of_le_ne_top ht (le_tsum _ z)),
    Auxiliary75.volumeMarked_sum]
  simp only [moment, Real.toNNReal_coe]

private theorem coefficient_mono {L : ℕ} {β γ : ℝ≥0} (hβγ : β ≤ γ)
    (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (z : Site) :
    coefficient L β z ≤ coefficient L γ z := by
  apply ENNReal.toReal_mono
    (ne_top_of_le_ne_top (by rw [Auxiliary75.volumeMarked_sum]; exact (volumeMoment_lt_top hγ 2).ne)
      (le_tsum (volumeMarkedTwoPoint L γ) z))
  simp only [volumeMarkedTwoPoint, ← lintegral_indicator (measurableSet_mem_cluster z)]
  refine lintegral_cluster_mono L hβγ
    (Φ := {K : Set Site | z ∈ K}.indicator (fun K => (K.encard : ℝ≥0∞)))
    (Bridge.measurable_coe_encard.indicator (measurableSet_mem z)) ?_
  intro K K' h
  by_cases hz : z ∈ K
  · simpa [hz, h hz] using ENat.toENNReal_le.mpr (encard_le_encard h)
  · simp [hz]

private theorem one_le_moment {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) : 1 ≤ moment L β := by
  rw [moment, Real.toNNReal_coe, volumeMoment_two]
  have hc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := one_le_chiReal hc
  rw [chiReal_coe] at hχ
  exact hχ.trans (ENNReal.toReal_mono (volumeSecondMoment_lt_top hβ).ne
    (susceptibility_le_volumeSecondMoment L β))

private noncomputable def numerator (L : ℕ) (β : ℝ≥0) (θ : Freq) : ℂ :=
  ∑' z, (coefficient L β z : ℂ) * mFourier z θ

private theorem summable_numerator {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    Summable (fun z => (coefficient L β z : ℂ) * mFourier z θ) :=
  (coefficient_sum hβ).1.of_norm_bounded fun z => by
    rw [norm_mul, Complex.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary23.norm_mFourier_apply_le θ z)

private theorem numerator_sub_le {L : ℕ} {β γ : ℝ≥0}
    (hβγ : β ≤ γ) (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    ‖numerator L γ θ - numerator L β θ‖ ≤ moment L γ - moment L β := by
  have hβ : (β : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hβγ).trans_lt hγ
  have hs := (coefficient_sum hγ).1.sub (coefficient_sum hβ).1
  have hbound (z : Site) :
      ‖(coefficient L γ z : ℂ) * mFourier z θ - (coefficient L β z : ℂ) * mFourier z θ‖ ≤
        coefficient L γ z - coefficient L β z := by
    have hn := sub_nonneg.mpr (coefficient_mono hβγ hγ z)
    rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_of_nonneg hn]
    exact mul_le_of_le_one_right hn (Auxiliary23.norm_mFourier_apply_le θ z)
  rw [numerator, numerator, ← (summable_numerator hγ θ).tsum_sub (summable_numerator hβ θ)]
  exact (norm_tsum_le_tsum_norm (hs.of_nonneg_of_le (fun _ => norm_nonneg _) hbound)).trans
    ((hs.of_nonneg_of_le (fun _ => norm_nonneg _) hbound).tsum_le_tsum hbound hs |>.trans_eq (by
      rw [(coefficient_sum hγ).1.tsum_sub (coefficient_sum hβ).1, (coefficient_sum hγ).2,
        (coefficient_sum hβ).2]))

private theorem numerator_eq {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    numerator L β θ = (moment L β : ℂ) * markedKernelHat L β θ := by
  have h : moment L β ≠ 0 := (zero_lt_one.trans_le (one_le_moment hβ)).ne'
  rw [numerator, markedKernelHat, ← tsum_mul_left]
  apply tsum_congr
  intro z
  simp only [markedKernel, smul_eq_mul, Complex.ofReal_div]
  have hm : (volumeMoment L β 2).toReal = moment L β := by
    simp only [moment, Real.toNNReal_coe]
  rw [hm, ← mul_assoc, mul_comm (_ : ℂ) (_ / _),
    div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr h)]

private theorem q_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    ‖(markedKernelHat L β θ).re‖ ≤ 1 := by
  have h (z : Site) : ‖(markedKernel L β z : ℂ) • mFourier z θ‖ ≤ markedKernel L β z := by
    have hz : 0 ≤ markedKernel L β z := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
    rw [norm_smul, Complex.norm_of_nonneg hz]
    exact mul_le_of_le_one_right hz (Auxiliary23.norm_mFourier_apply_le θ z)
  have hs := (Auxiliary75.marked_mass hβ).1
  have hs' := hs.of_nonneg_of_le (fun _ => norm_nonneg _) h
  calc
    _ ≤ ‖markedKernelHat L β θ‖ := Complex.abs_re_le_norm _
    _ ≤ ∑' z, ‖(markedKernel L β z : ℂ) • mFourier z θ‖ := norm_tsum_le_tsum_norm hs'
    _ ≤ 1 := (hs'.tsum_le_tsum h hs).trans_eq (Auxiliary75.marked_mass hβ).2

private theorem q_continuous {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Continuous (fun θ => (markedKernelHat L β θ).re) := by
  apply Complex.continuous_re.comp
  apply continuous_tsum (fun z => (continuous_const (y := (markedKernel L β z : ℂ))).smul
    (mFourier z).continuous) (Auxiliary75.marked_mass hβ).1
  intro z θ
  change ‖(markedKernel L β z : ℂ) • mFourier z θ‖ ≤ markedKernel L β z
  have hz : 0 ≤ markedKernel L β z := div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [norm_smul, Complex.norm_of_nonneg hz]
  exact mul_le_of_le_one_right hz (Auxiliary23.norm_mFourier_apply_le θ z)

-- The increments of the unnormalized coefficients have one sign, so their sum
-- bounds the Fourier increment uniformly in frequency.
private theorem q_difference_ordered {L : ℕ} {β γ : ℝ≥0}
    (hβγ : β ≤ γ) (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    ‖(markedKernelHat L γ θ).re - (markedKernelHat L β θ).re‖ ≤
      2 * ‖moment L γ - moment L β‖ := by
  have hβ : (β : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hβγ).trans_lt hγ
  let Q := fun β => (markedKernelHat L β θ).re
  let M := fun β : ℝ≥0 => moment L β
  have hn := numerator_sub_le hβγ hγ θ
  have hm : 0 ≤ M γ - M β := (norm_nonneg _).trans hn
  have hRe : ‖M γ * Q γ - M β * Q β‖ ≤ M γ - M β := by
    have h := (Complex.abs_re_le_norm (numerator L γ θ - numerator L β θ)).trans hn
    rwa [numerator_eq hγ, numerator_eq hβ, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul] at h
  calc
    ‖Q γ - Q β‖ ≤ M γ * ‖Q γ - Q β‖ := le_mul_of_one_le_left (norm_nonneg _) (one_le_moment hγ)
    _ = ‖(M γ * Q γ - M β * Q β) + (M β - M γ) * Q β‖ := by
      have hM : 0 ≤ M γ := zero_le_one.trans (one_le_moment hγ)
      calc
        M γ * ‖Q γ - Q β‖ = ‖M γ * (Q γ - Q β)‖ := by rw [norm_mul, Real.norm_of_nonneg hM]
        _ = _ := by congr 1; ring
    _ ≤ ‖M γ * Q γ - M β * Q β‖ + ‖(M β - M γ) * Q β‖ := norm_add_le _ _
    _ ≤ 2 * ‖M γ - M β‖ := by
      rw [norm_mul, norm_sub_rev (M β), Real.norm_of_nonneg hm]
      linarith [mul_le_of_le_one_right hm (q_bound hβ θ)]

private theorem q_lipschitz {L : ℕ} {s : Set ℝ} {C : ℝ≥0}
    (hs : s ⊆ Auxiliary929.subcriticalWindow L) (hM : LipschitzOnWith C (moment L) s) (θ : Freq) :
    LipschitzOnWith (2 * C) (fun x : ℝ => (markedKernelHat L x.toNNReal θ).re) s := by
  have haux (x y : ℝ) (hx : x ∈ s) (hy : y ∈ s) (hxy : x ≤ y) :
      ‖(markedKernelHat L y.toNNReal θ).re - (markedKernelHat L x.toNNReal θ).re‖ ≤
        2 * ‖moment L y - moment L x‖ := by
    simpa only [Real.coe_toNNReal x (hs hx).1.le, Real.coe_toNNReal y (hs hy).1.le] using
      q_difference_ordered (Real.toNNReal_mono hxy) (hs hy).2 θ
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  rw [dist_eq_norm, NNReal.coe_mul, NNReal.coe_ofNat, mul_assoc]
  apply le_trans _ (mul_le_mul_of_nonneg_left (hM.dist_le_mul x hx y hy) (by positivity))
  rw [dist_eq_norm]
  rcases le_total x y with hxy | hyx
  · simpa only [norm_sub_rev] using haux x y hx hy hxy
  · exact haux y x hy hx hyx

private theorem centered_continuous {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Continuous (fun θ : Freq => volumeBiasedReal L β (finLift fun A =>
      (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
        ‖fourierMark θ (A : Set Site)‖ ^ 2)) := by
  classical
  have hcrit : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG := Auxiliary243.flowG_pos hL hβ
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hcrit)
  have hχ : 0 < (volumeMoment L β 1).toReal := by
    rw [volumeMoment_one, ← chiReal_coe]
    exact chiReal_pos hcrit
  have hr (A : Finset Site) : ‖attachRate L β 1 A - 1‖ ≤ (flowG L β)⁻¹ + 1 := by
    have hp : 0 ≤ attachRate L β 1 A := by unfold attachRate; positivity
    have hu : attachRate L β 1 A ≤ (flowG L β)⁻¹ := by
      by_cases hA : A.card = 0
      · simp [attachRate, hA, hG.le]
      have hcard : 0 < (A.card : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero hA
      unfold attachRate
      apply (div_le_iff₀ (mul_pos (mul_pos hG hcard) hχ)).mpr
      have ht : (A.card : ℝ≥0∞) * volumeMoment L β 1 ≠ ⊤ :=
        ENNReal.mul_ne_top (by simp) (volumeMoment_lt_top hβ 1).ne
      calc
        _ ≤ (A.card : ℝ) * (volumeMoment L β 1).toReal := by
          simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using
            ENNReal.toReal_mono ht (Auxiliary49.attachMoment_le hL β A 1)
        _ = _ := by field_simp
    exact (norm_sub_le _ _).trans (by simpa [Real.norm_of_nonneg hp] using add_le_add_right hu 1)
  let mass : (Bond → Bool) → ℝ := fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal
  let f (θ : Freq) (ω : Bond → Bool) : ℝ :=
    mass ω * finLift (fun A => (A.card : ℝ) / zetaReal L β *
      (attachRate L β 1 A - 1) * ‖fourierMark θ (A : Set Site)‖ ^ 2) (cluster ω 0)
  let C := ((flowG L β)⁻¹ + 1) / zetaReal L β
  change Continuous (fun θ => (∫ ω, f θ ω ∂percolationMeasure L β) / chiReal L β)
  apply Continuous.div_const
  refine continuous_of_dominated (bound := fun ω => C * mass ω ^ 2) ?_ ?_ ?_ ?_
  · intro θ
    exact (measurable_encard_cluster.ennreal_toReal.mul
      ((Auxiliary52.meas_finLift _).comp (Bridge.measurable_cluster 0))).aestronglyMeasurable
  · intro θ
    filter_upwards [Auxiliary2966.cluster_finite_ae L hβ] with ω hω
    obtain ⟨A, hA⟩ := (hω 0).exists_finset_coe
    have hm : mass ω = A.card := by simp [mass, ← hA]
    have hf : f θ ω = (A.card : ℝ) * ((A.card : ℝ) / zetaReal L β *
        (attachRate L β 1 A - 1) * ‖fourierMark θ (A : Set Site)‖ ^ 2) := by
      simp only [f, hm, ← hA, finLift_coe]
    rw [hf, hm, norm_mul, norm_mul, norm_mul, norm_pow, norm_norm, Real.norm_natCast,
      Real.norm_of_nonneg (by positivity : 0 ≤ (A.card : ℝ) / zetaReal L β)]
    calc
      _ ≤ (A.card : ℝ) * ((A.card : ℝ) / zetaReal L β *
          ((flowG L β)⁻¹ + 1) * 1) := by
        gcongr
        · exact hr A
        · exact pow_le_one₀ (norm_nonneg _) (Auxiliary2966.norm_fourierMark_le_one θ _
            A.finite_toSet)
      _ = _ := by unfold C; ring
  · have hi := integrable_toReal_of_lintegral_ne_top
      (measurable_encard_cluster.pow_const 2).aemeasurable (volumeMoment_lt_top hβ 2).ne
    simpa only [mass, ENNReal.toReal_pow] using hi.const_mul C
  · filter_upwards [Auxiliary2966.cluster_finite_ae L hβ] with ω hω
    obtain ⟨A, hA⟩ := (hω 0).exists_finset_coe
    have hmark : Continuous (fun θ : Freq => fourierMark θ (A : Set Site)) := by
      have heq (θ : Freq) : fourierMark θ (A : Set Site) =
          ((((A : Set Site).encard : ℝ≥0∞).toReal) : ℂ)⁻¹ * ∑ z ∈ A, mFourier z θ := by
        rw [fourierMark, Finset.tsum_subtype' A (fun z => mFourier z θ)]
      simp_rw [heq]
      exact continuous_const.mul (continuous_finsetSum _ fun z _ => (mFourier z).continuous)
    simp only [f, ← hA, finLift_coe]
    exact continuous_const.mul (continuous_const.mul (hmark.norm.pow 2))

private theorem length_contDiff {L : ℕ} (hL : 1 ≤ L) :
    ContDiffOn ℝ 1 (fun x : ℝ => corrLength L x.toNNReal) (Auxiliary929.subcriticalWindow L) := by
  have hχ := Auxiliary929.analytic_chi L
  have hξ : ContDiffOn ℝ 1 (xiSqReal L) (Auxiliary929.subcriticalWindow L) :=
    ((Auxiliary929.analytic_s2 L).div hχ (fun _ h => (chiReal_pos h.2).ne')).contDiffOn_of_completeSpace
  refine (hξ.sqrt fun x hx => ?_).congr fun x hx => ?_
  · have hS := flowS_pos hL hx.1 hx.2
    exact (div_pos_iff.mp hS).resolve_right (fun h => (chiReal_pos hx.2).not_gt h.2) |>.1.ne'
  · rw [corrLength, Real.coe_toNNReal x hx.1.le]

private theorem freq_continuous : Continuous (torusFreqNorm : Freq → ℝ) := by
  unfold torusFreqNorm
  fun_prop

private theorem multiplier_control {E : ℝ × ℝ → ℝ} (hE : ContDiff ℝ 1 E)
    {ξ : ℝ → ℝ} {U : Set ℝ} (hU : IsOpen U) (hξ : ContDiffOn ℝ 1 ξ U)
    {a d : ℝ} (hs : Icc a d ⊆ U) :
    ∃ B : ℝ, ∃ C : ℝ≥0,
      (∀ x ∈ Icc a d, ∀ θ : Freq, ‖E (torusFreqNorm θ * ξ x, x)‖ ≤ B) ∧
      ∀ θ : Freq, LipschitzOnWith C (fun x => E (torusFreqNorm θ * ξ x, x)) (Icc a d) := by
  let S := Icc a d ×ˢ (univ : Set Freq)
  let p (z : ℝ × Freq) := (torusFreqNorm z.2 * ξ z.1, z.1)
  let v (z : ℝ × Freq) := (torusFreqNorm z.2 * deriv ξ z.1, (1 : ℝ))
  have hS : IsCompact S := isCompact_Icc.prod isCompact_univ
  have hfst : MapsTo Prod.fst S U := fun _ h => hs h.1
  have hp : ContinuousOn p S :=
    ((freq_continuous.comp continuous_snd).continuousOn.mul
      (hξ.continuousOn.comp continuousOn_fst hfst)).prodMk continuousOn_fst
  have hv : ContinuousOn v S :=
    ((freq_continuous.comp continuous_snd).continuousOn.mul
      ((hξ.continuousOn_deriv_of_isOpen hU le_rfl).comp continuousOn_fst hfst)).prodMk
        continuousOn_const
  obtain ⟨B, hB⟩ := hS.exists_bound_of_continuousOn (hE.continuous.comp_continuousOn hp)
  have hD : ContinuousOn (fun z => fderiv ℝ E (p z) (v z)) S :=
    ((hE.continuous_fderiv one_ne_zero).comp_continuousOn hp).clm_apply hv
  obtain ⟨C, hC⟩ := hS.exists_bound_of_continuousOn hD
  refine ⟨B, C.toNNReal, fun x hx θ => hB (x, θ) ⟨hx, mem_univ _⟩, ?_⟩
  intro θ
  have hd (x : ℝ) (hx : x ∈ Icc a d) :
      HasDerivAt (fun t => E (torusFreqNorm θ * ξ t, t)) (fderiv ℝ E (p (x, θ)) (v (x, θ))) x := by
    have hξd := (hξ.contDiffAt (hU.mem_nhds (hs hx))).differentiableAt_one
    exact (hE.differentiable_one _).hasFDerivAt.comp_hasDerivAt x
      ((hξd.hasDerivAt.const_mul (torusFreqNorm θ)).prodMk (hasDerivAt_id x))
  apply (convex_Icc a d).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
    (fun x hx => (hd x hx).hasDerivWithinAt)
  intro x hx
  exact_mod_cast (hC (x, θ) ⟨hx, mem_univ _⟩).trans (Real.le_coe_toNNReal C)

private theorem measurable_slice_deriv {F : ℝ → Freq → ℝ} {s : Set ℝ} {x : ℝ}
    (hs : s ∈ 𝓝 x) (hx : x ∈ s) (hm : ∀ t ∈ s, Measurable (F t))
    (hd : ∀ θ, DifferentiableAt ℝ (fun t => F t θ) x) :
    Measurable (fun θ => deriv (fun t => F t θ) x) := by
  classical
  let G (t : ℝ) := if t ∈ s then F t else fun _ => 0
  have hG (t : ℝ) : Measurable (G t) := by
    by_cases ht : t ∈ s
    · simpa only [G, ite_eq_left ht] using hm t ht
    · simpa only [G, ite_eq_right ht] using (measurable_const (a := (0 : ℝ)))
  refine measurable_of_tendsto_metrizable' (𝓝[≠] x)
    (f := fun t θ => (t - x)⁻¹ * (G t θ - F x θ))
    (fun t => measurable_const.mul ((hG t).sub (hm x hx))) ?_
  apply tendsto_pi_nhds.mpr
  intro θ
  refine (hd θ).hasDerivAt.tendsto_slope.congr' ?_
  filter_upwards [nhdsWithin_le_nhds hs] with t ht
  simp [G, ht, slope_def_module, smul_eq_mul]

private theorem lipschitz_product {f g : ℝ → ℝ} {s : Set ℝ}
    {C D A B : ℝ≥0} (hf : LipschitzOnWith C f s) (hg : LipschitzOnWith D g s)
    (hA : ∀ x ∈ s, ‖f x‖ ≤ A) (hB : ∀ x ∈ s, ‖g x‖ ≤ B) :
    LipschitzOnWith (A * D + B * C) (fun x => f x * g x) s := by
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  have hf' := hf.dist_le_mul x hx y hy
  have hg' := hg.dist_le_mul x hx y hy
  simp only [dist_eq_norm] at hf' hg' ⊢
  have heq : f x * g x - f y * g y =
      f x * (g x - g y) + g y * (f x - f y) := by ring
  rw [heq, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul, add_mul]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, mul_assoc, mul_assoc]
  exact add_le_add (mul_le_mul (hA x hx) hg' (norm_nonneg _) A.coe_nonneg)
    (mul_le_mul (hB y hy) hf' (norm_nonneg _) B.coe_nonneg)

private theorem integral_nu (L : ℕ) (β : ℝ≥0) (f : Freq → ℝ) :
    (∫ θ, f θ ∂nuMeasure L β) = corrLength L β ^ 6 * ∫ θ, f θ := by
  rw [nuMeasure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

private theorem scale_derivative {L : ℕ} (hL : 1 ≤ L) {β : ℝ}
    (hβ : β ∈ Auxiliary929.subcriticalWindow L) :
    HasDerivAt (fun x : ℝ => corrLength L x.toNNReal ^ 6)
      (3 * (1 + uRate L β) * corrLength L β.toNNReal ^ 6 * deriv (flowTime L) β) β := by
  have hχ := (Auxiliary929.analytic_chi L β hβ).differentiableAt.hasDerivAt
  have hS := (Auxiliary929.analytic_flowS L β hβ).differentiableAt.hasDerivAt
  have hχpos := chiReal_pos hβ.2
  have hSpos := flowS_pos hL hβ.1 hβ.2
  have hn := Ici_mem_nhds hβ.1
  have hclock : deriv (flowTime L) β ≠ 0 := by
    rw [← derivWithin_of_mem_nhds hn, derivWithin_flowTime hβ.1.le hβ.2]
    exact (mul_pos (Auxiliary929.flowG_pos_real hL hβ) hχpos).ne'
  have ht : deriv (flowTime L) β = deriv (chiReal L) β / chiReal L β :=
    (hχ.log hχpos.ne').deriv
  have hu : uRate L β = deriv (flowS L) β / flowS L β / deriv (flowTime L) β := by
    rw [uRate, timeDeriv, derivWithin_of_mem_nhds hn, derivWithin_of_mem_nhds hn,
      (hS.log hSpos.ne').deriv]
  have heq : (fun x : ℝ => corrLength L x.toNNReal ^ 6) =ᶠ[𝓝 β]
      (fun x => (flowS L x * chiReal L x) ^ 3) := by
    filter_upwards [(Auxiliary929.isOpen_set L).mem_nhds hβ] with x hx
    calc
      corrLength L x.toNNReal ^ 6 = (corrLength L x.toNNReal ^ 2) ^ 3 := by ring
      _ = (flowS L x * chiReal L x) ^ 3 := by
        rw [corrLength_sq, Real.coe_toNNReal x hx.1.le, flowS, div_mul_cancel₀ _ (chiReal_pos hx.2).ne']
  have hd := ((hS.mul hχ).pow 3).congr_of_eventuallyEq heq
  convert hd using 1
  rw [heq.eq_of_nhds, hu]
  calc
    _ = 3 * (flowS L β * chiReal L β) ^ 3 *
        (deriv (flowTime L) β + deriv (flowS L) β / flowS L β) := by
      field_simp [hclock, hSpos.ne']
    _ = _ := by
      rw [ht]
      simp only [Pi.mul_apply, Nat.reduceSubDiff, Nat.cast_ofNat]
      field_simp [hχpos.ne', hSpos.ne']
      ring

end Auxiliary2614

open Auxiliary2614

set_option linter.unusedVariables false in
theorem entry_early_window_marked_energy_multiplier_flow_of_inputs
    (h_marked_kernel_hat_local_regularity : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L),
      let q := fun b : ℝ => fun θ : UnitAddTorus (Fin 6) => (markedKernelHat L b.toNNReal θ).re
      let c := fun θ : UnitAddTorus (Fin 6) =>
        volumeBiasedReal L β (finLift fun A =>
          (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
            ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
      let b := fun θ : UnitAddTorus (Fin 6) =>
        (volumeBiasedComplex L β (fun _ A =>
          ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)).re
      ∃ η > (0 : ℝ), ∃ C : ℝ,
        (∀ a ∈ Set.Ioo ((β : ℝ) - η) ((β : ℝ) + η),
          0 < a ∧ ENNReal.ofReal a < criticalIntensity L) ∧
        (∀ a ∈ Set.Ioo ((β : ℝ) - η) ((β : ℝ) + η), ∀ θ : UnitAddTorus (Fin 6),
          HasDerivAt (fun x => q x θ) (deriv (fun x => q x θ) a) a ∧
          |q a θ| ≤ C ∧ |deriv (fun x => q x θ) a| ≤ C) ∧
        (∀ a ∈ Set.Ioo ((β : ℝ) - η) ((β : ℝ) + η), Measurable (q a)) ∧
        Measurable (fun θ => deriv (fun x => q x θ) (β : ℝ)) ∧
        Measurable c ∧ Measurable b)
    (h_entry_coarse_inputs_for_early_analytic_estimates :
      ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
      ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A →
      ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
        EntrySigmaFourthMoment Cσ L ∧
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let H := Real.log (1 / entryJ L)
          ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
            |flowTime L β - flowTime L γ| ≤ Klook * H →
            let r := chiReal L γ / chiReal L β
            0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
            c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
            |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
            |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let j := entryJ L
        let H := Real.log (1 / j)
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        Cb * entryR L ≤ flowTime L β - Klook * H ∧
        c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        |gRate L β| + |vRate L β| + |uRate L β| +
          |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
        lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ order →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
          volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
            ENNReal.ofReal (Cmom k)) ∧
        j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
        (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
        ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
          let r := chiReal L γ / χ
          let scale := (1 - r) / (G * r * χ)
          0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧
          |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
    (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
    ∀ E : ℝ × ℝ → ℝ, ContDiff ℝ 1 E →
      let q := fun b : ℝ => fun θ : UnitAddTorus (Fin 6) => (markedKernelHat L b.toNNReal θ).re
      let e := fun b : ℝ => fun θ : UnitAddTorus (Fin 6) =>
        E (torusFreqNorm θ * corrLength L b.toNNReal, b)
      let I := fun b : ℝ => ∫ θ, e b θ * q b θ ^ 2 ∂nuMeasure L b.toNNReal
      let c := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedReal L β (finLift fun A =>
        (A.card : ℝ) / zetaReal L β * (attachRate L β 1 A - 1) *
          ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2)
      let b := fun θ : UnitAddTorus (Fin 6) =>
      (volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)).re
      DifferentiableAt ℝ I β ∧
      Integrable (fun θ => e β θ * q β θ ^ 2) (nuMeasure L β) ∧
      Integrable (fun θ => timeDeriv L (fun a => e a θ) β * q β θ ^ 2) (nuMeasure L β) ∧
      Integrable (fun θ => e β θ * q β θ * c θ) (nuMeasure L β) ∧
      Integrable (fun θ => e β θ * q β θ * b θ) (nuMeasure L β) ∧
      timeDeriv L I β + (1 + 2 * vRate L β - 3 * uRate L β) * I β =
        (∫ θ, timeDeriv L (fun a => e a θ) β * q β θ ^ 2 ∂nuMeasure L β) +
        2 * (∫ θ, e β θ * q β θ * c θ ∂nuMeasure L β) +
        4 * (∫ θ, e β θ * q β θ * b θ ∂nuMeasure L β) := by
  -- For large `L`, `log(1/j) ≥ 32·Klook`, so the window lies at positive times.
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (32 * Klook))
  refine ⟨max 1 N, le_max_left _ _, ?_⟩
  intro L hL β hβ hlow hhigh E hE q e I c b
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hH : Real.log (1 / entryJ L) = Real.log (rangeCount L) := by
    rw [one_div, entryJ, inv_inv]
  have hlarge := hN L ((le_max_right _ _).trans hL)
  have hHnn : 0 ≤ Real.log (rangeCount L) := Real.log_nonneg (by exact_mod_cast rangeCount_pos hL1)
  have hflowpos : 0 < flowTime L β := by
    refine lt_of_lt_of_le ?_ hlow
    rw [hH, entryS0_eq]
    nlinarith [mul_le_mul_of_nonneg_right hlarge hHnn]
  have hpos : 0 < (β : ℝ) := by
    by_contra h
    have hz : β = 0 := by
      have : (β : ℝ) = 0 := le_antisymm (not_lt.mp h) β.coe_nonneg
      exact_mod_cast this
    have ht : flowTime L (0 : ℝ≥0) = 0 := by
      simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
        PercLib.Percolation.Bond.chi_intensity_zero]
    rw [hz, ht] at hflowpos
    exact lt_irrefl _ hflowpos
  have hβU : (β : ℝ) ∈ Auxiliary929.subcriticalWindow L := ⟨hpos, by simpa using hβ⟩
  have hU := Auxiliary929.isOpen_set L
  obtain ⟨a, d, hmem, hs, hsub⟩ := exists_Icc_mem_subset_of_mem_nhds (hU.mem_nhds hβU)
  let s := Icc a d
  have hξ := length_contDiff hL1
  have hM : ContDiffOn ℝ 1 (moment L) (Auxiliary929.subcriticalWindow L) :=
    (Auxiliary929.analytic_m2 L).contDiffOn_of_completeSpace
  obtain ⟨Cq, hCq⟩ := (hM.mono hsub).exists_lipschitzOnWith one_ne_zero (convex_Icc a d)
    isCompact_Icc
  obtain ⟨B, Ce, hB, heLip⟩ := multiplier_control hE hU hξ hsub
  have hqLip (θ : Freq) : LipschitzOnWith (2 * Cq) (fun x => q x θ) s :=
    q_lipschitz hsub hCq θ
  have hqBound (x : ℝ) (hx : x ∈ s) (θ : Freq) : ‖q x θ‖ ≤ 1 :=
    q_bound (hsub hx).2 θ
  have heM (x : ℝ) : Measurable (e x) :=
    (hE.continuous.comp ((freq_continuous.mul continuous_const).prodMk continuous_const)).measurable
  have hqM (x : ℝ) (hx : x ∈ s) : Measurable (q x) := (q_continuous (hsub hx).2).measurable
  have hqd (θ : Freq) : DifferentiableAt ℝ (fun x => q x θ) β :=
    (q_flow hL1 hβ hpos θ).1
  have hqflow (θ : Freq) :
      timeDeriv L (fun x => q x θ) β = -(2 + vRate L β) * q β θ + c θ + 2 * b θ :=
    (q_flow hL1 hβ hpos θ).2
  have hed (θ : Freq) : DifferentiableAt ℝ (fun x => e x θ) β := by
    apply (hE.differentiable_one _).comp
    exact (((hξ.contDiffAt (hU.mem_nhds hβU)).differentiableAt_one).const_mul
      (torusFreqNorm θ)).prodMk differentiableAt_id
  let D := deriv (flowTime L) β
  have hn := Ici_mem_nhds hpos
  have hD : D ≠ 0 := by
    change deriv (flowTime L) β ≠ 0
    rw [← derivWithin_of_mem_nhds hn, derivWithin_flowTime hpos.le hβU.2]
    exact (mul_pos (Auxiliary243.flowG_pos hL1 hβ) (chiReal_pos hβU.2)).ne'
  have htime (f : ℝ → ℝ) : timeDeriv L f β = deriv f β / D := by
    rw [timeDeriv, derivWithin_of_mem_nhds hn, derivWithin_of_mem_nhds hn]
  let de θ := timeDeriv L (fun x => e x θ) β
  let dq θ := timeDeriv L (fun x => q x θ) β
  have hdeM : Measurable de := by
    simpa only [de, htime] using (measurable_slice_deriv hs hmem (fun x _ => heM x) hed).div_const D
  have hdqM : Measurable dq := by
    simpa only [dq, htime] using (measurable_slice_deriv hs hmem hqM hqd).div_const D
  have hdeB (θ : Freq) : ‖de θ‖ ≤ (Ce : ℝ) / ‖D‖ := by
    simp only [de, htime, norm_div]
    exact div_le_div_of_nonneg_right (norm_deriv_le_of_lipschitzOn hs (heLip θ)) (norm_nonneg _)
  have hdqB (θ : Freq) : ‖dq θ‖ ≤ (2 * Cq : ℝ≥0) / ‖D‖ := by
    simp only [dq, htime, norm_div]
    exact div_le_div_of_nonneg_right (norm_deriv_le_of_lipschitzOn hs (hqLip θ)) (norm_nonneg _)
  let F (x : ℝ) (θ : Freq) := e x θ * q x θ ^ 2
  let fe θ := de θ * q β θ ^ 2
  let fc θ := e β θ * q β θ * c θ
  let fb θ := e β θ * q β θ * b θ
  have hFMeas (x : ℝ) (hx : x ∈ s) : Measurable (F x) := (heM x).mul ((hqM x hx).pow_const 2)
  have hFinite {f : Freq → ℝ} {B : ℝ} (hf : Measurable f) (hb : ∀ θ, ‖f θ‖ ≤ B) :
      Integrable f volume :=
    (integrable_const B).mono' hf.aestronglyMeasurable (ae_of_all _ hb)
  have hFInt : Integrable (F β) volume := hFinite (hFMeas β hmem) fun θ => by
    simp only [F, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hqBound β hmem θ))
      |>.trans (hB β hmem θ)
  have heInt : Integrable fe volume := hFinite (hdeM.mul ((hqM β hmem).pow_const 2)) fun θ => by
    simp only [fe, norm_mul, norm_pow]
    exact mul_le_of_le_one_right (norm_nonneg _) (pow_le_one₀ (norm_nonneg _) (hqBound β hmem θ))
      |>.trans (hdeB θ)
  have heqInt : Integrable (fun θ => e β θ * q β θ) volume :=
    (hFinite (heM β) (hB β hmem)).mul_bdd (hqM β hmem).aestronglyMeasurable
      (ae_of_all _ (hqBound β hmem))
  have hcCont : Continuous c := centered_continuous hL1 hβ
  obtain ⟨Bc, hcB⟩ := isCompact_univ.exists_bound_of_continuousOn hcCont.continuousOn
  have hcInt : Integrable fc volume :=
    heqInt.mul_bdd hcCont.measurable.aestronglyMeasurable (ae_of_all _ fun θ => hcB θ (mem_univ _))
  have hdqInt : Integrable (fun θ => e β θ * q β θ * dq θ) volume :=
    heqInt.mul_bdd hdqM.aestronglyMeasurable (ae_of_all _ hdqB)
  have hbInt : Integrable fb volume := by
    have heq : fb = fun θ => (e β θ * q β θ * dq θ + (2 + vRate L β) * F β θ - fc θ) / 2 := by
      funext θ
      have h := hqflow θ
      change dq θ = _ at h
      simp only [fb, fc, F, h]
      ring
    rw [heq]
    exact ((hdqInt.add (hFInt.const_mul _)).sub hcInt).div_const _
  let R θ := fe θ - (2 * (2 + vRate L β)) * F β θ + 2 * fc θ + 4 * fb θ
  have hRInt : Integrable R volume :=
    (((heInt.sub (hFInt.const_mul _)).add (hcInt.const_mul _)).add (hbInt.const_mul _))
  have hDeriv (θ : Freq) : HasDerivAt (fun x => F x θ) (R θ * D) β := by
    have he' : HasDerivAt (fun x => e x θ) (de θ * D) β := by
      simpa only [de, htime, div_mul_cancel₀ _ hD] using (hed θ).hasDerivAt
    have hq' : HasDerivAt (fun x => q x θ) (dq θ * D) β := by
      simpa only [dq, htime, div_mul_cancel₀ _ hD] using (hqd θ).hasDerivAt
    convert he'.mul (hq'.pow 2) using 1
    have h := hqflow θ
    change dq θ = _ at h
    simp only [R, fe, F, fc, fb, h, Pi.pow_apply]
    ring
  have hLip (θ : Freq) : LipschitzOnWith
      (B.toNNReal * (1 * (2 * Cq) + 1 * (2 * Cq)) + 1 * Ce) (fun x => F x θ) s := by
    have hqB (x : ℝ) (hx : x ∈ s) : ‖q x θ‖ ≤ ((1 : ℝ≥0) : ℝ) := hqBound x hx θ
    have hqq := lipschitz_product (hqLip θ) (hqLip θ) hqB hqB
    have hqqB (x : ℝ) (hx : x ∈ s) : ‖q x θ * q x θ‖ ≤ ((1 : ℝ≥0) : ℝ) := by
      rw [← pow_two, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (hqBound x hx θ)
    have heB (x : ℝ) (hx : x ∈ s) : ‖e x θ‖ ≤ (B.toNNReal : ℝ) := (hB x hx θ).trans (Real.le_coe_toNNReal B)
    simpa only [F, pow_two] using lipschitz_product (heLip θ) hqq heB hqqB
  let J (x : ℝ) := ∫ θ, F x θ
  let U (x : ℝ) := corrLength L x.toNNReal ^ 6
  have hJ : HasDerivAt J ((∫ θ, R θ) * D) β := by
    let C : ℝ≥0 := B.toNNReal * (1 * (2 * Cq) + 1 * (2 * Cq)) + 1 * Ce
    have h := hasDerivAt_integral_of_dominated_loc_of_lip (μ := (volume : Measure Freq))
      (F := F) (F' := fun θ => R θ * D) (bound := fun _ => (C : ℝ)) hs
      (mem_of_superset hs fun x hx => (hFMeas x hx).aestronglyMeasurable) hFInt
      (hRInt.mul_const D).aestronglyMeasurable (ae_of_all _ fun θ => by
        simpa only [Real.nnabs_of_nonneg C.coe_nonneg, Real.toNNReal_coe] using hLip θ)
      (integrable_const _) (ae_of_all _ hDeriv)
    simpa only [J, integral_mul_const] using h.2
  have hIJ : I = fun x => U x * J x := by
    funext x
    exact integral_nu L x.toNNReal (F x)
  have hI : HasDerivAt I
      ((3 * (1 + uRate L β) * U β * D) * J β + U β * ((∫ θ, R θ) * D)) β := by
    rw [hIJ]
    exact (scale_derivative hL1 hβU).mul hJ
  have hIntNu {f : Freq → ℝ} (hf : Integrable f volume) : Integrable f (nuMeasure L β) :=
    hf.smul_measure ENNReal.ofReal_ne_top
  refine ⟨hI.differentiableAt, hIntNu hFInt, hIntNu heInt, hIntNu hcInt, hIntNu hbInt, ?_⟩
  have hIR : (∫ θ, R θ) =
      (∫ θ, fe θ) - (2 * (2 + vRate L β)) * J β + 2 * (∫ θ, fc θ) + 4 * (∫ θ, fb θ) := by
    let d := 2 * (2 + vRate L β)
    have hi := heInt.sub (hFInt.const_mul d)
    have hc' := hcInt.const_mul 2
    have hb' := hbInt.const_mul 4
    change (∫ θ, fe θ - d * F β θ + 2 * fc θ + 4 * fb θ) = _
    have hadd₁ := integral_add (hi.add hc') hb'
    have hadd₂ := integral_add hi hc'
    simp only [Pi.add_apply, Pi.sub_apply] at hadd₁ hadd₂
    rw [hadd₁, hadd₂, integral_sub heInt (hFInt.const_mul d),
      integral_const_mul, integral_const_mul, integral_const_mul]
  have hIt : timeDeriv L I β = 3 * (1 + uRate L β) * U β * J β + U β * ∫ θ, R θ := by
    rw [htime, hI.deriv]
    field_simp
  rw [hIt, hIR, congrFun hIJ (β : ℝ)]
  change _ = (∫ θ, fe θ ∂nuMeasure L β) + 2 * (∫ θ, fc θ ∂nuMeasure L β) +
    4 * (∫ θ, fb θ ∂nuMeasure L β)
  rw [integral_nu L β fe, integral_nu L β fc, integral_nu L β fb,
    show corrLength L β ^ 6 = U β by simp only [U, Real.toNNReal_coe]]
  ring

end Z6
