module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Defs.Sec5
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.PhiBounds
import Z6.Foundations.Brackets
import Z6.Foundations.FlowVariables
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Reciprocal evolution of the Fourier attachment profile -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem attachmentTransform_ofReal (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    ((∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ).re : ℂ) =
      ∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ := by
  apply Complex.conj_eq_iff_re.mp
  rw [Complex.conj_tsum]
  have h (z : Fin 6 → ℤ) : conj ((sigmaLaw L β z : ℂ) • mFourier z θ) =
      (sigmaLaw L β (-z) : ℂ) • mFourier (-z) θ := by
    rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, mFourier_neg]
    simp only [sigmaLaw, twoPoint_neg]
  simp_rw [h]
  exact (Equiv.neg (Fin 6 → ℤ)).tsum_eq (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ)

private abbrev ClusterMark := Set (Fin 6 → ℤ) → ℂ

private theorem reciprocalInner_conj (L : ℕ) (β : ℝ≥0) (f g : ClusterMark) :
    conj (clusterInner L β f g) = clusterInner L β g f := by
  simpa only [clusterInner, map_mul, starRingEnd_self_apply, mul_comm] using
    (Auxiliary45.volumeBiasedComplex_conj L β (fun _ K => conj (f K) * g K)).symm

private theorem reciprocalInner_self {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : ClusterMark) :
    clusterInner L β f f =
      ((volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2)).toReal : ℂ) := by
  have h := Auxiliary49.volumeBiasedReal_eq_toReal hβ (fun K => ‖f K‖ ^ 2)
    (fun K => sq_nonneg ‖f K‖)
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, eNorm_eq_nnNorm] at h
  rw [← h, clusterInner, ← volumeBiasedComplex_ofReal]
  congr 1
  funext _ K
  rw [Complex.conj_mul', Complex.ofReal_pow]

private theorem reciprocalSq_lt_top_of_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f : ClusterMark} {c : ℝ}
    (hf : ∀ K, ‖f K‖ ≤ c) :
    volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
  calc
    _ ≤ volumeBiased L β (fun _ => ENNReal.ofReal c ^ 2) := by
      apply Auxiliary265.volumeBiased_mono'
      intro K
      rw [← eNorm_eq_nnNorm, ← ofReal_norm]
      exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hf K)) 2
    _ = ENNReal.ofReal c ^ 2 := by
      simpa only [mul_one, Auxiliary265.volumeBiased_one hβ] using
        volumeBiased_const_mul hβ (ENNReal.ofReal c ^ 2) (fun _ => 1)
    _ < ⊤ := ENNReal.pow_lt_top ENNReal.ofReal_lt_top

private theorem reciprocalInner_add_right {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g h : ClusterMark}
    (hf : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
    (hg : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
    (hh : volumeBiased L β (fun K => (‖h K‖₊ : ℝ≥0∞) ^ 2) < ⊤) :
    clusterInner L β f (fun K => g K + h K) = clusterInner L β f g + clusterInner L β f h := by
  let weight (K : Set (Fin 6 → ℤ)) : ℂ := (K.encard : ℝ≥0∞).toReal
  have hi {v : ClusterMark}
      (hv : volumeBiased L β (fun K => (‖v K‖₊ : ℝ≥0∞) ^ 2) < ⊤) :
      Integrable (fun ω => weight (cluster ω 0) * (conj (f (cluster ω 0)) * v (cluster ω 0)))
        (percolationMeasure L β) := by
    refine ⟨Auxiliary265.aestronglyMeasurable_comp_cluster hβ (fun K => weight K * (conj (f K) * v K)), ?_⟩
    have hcs := Auxiliary265.lintegral_cs hβ (fun K => ‖f K‖ₑ) (fun K => ‖v K‖ₑ)
    simp only [eNorm_eq_nnNorm] at hcs
    refine (lintegral_mono fun ω => Auxiliary265.enorm_weight_mul_le
      ((cluster ω 0).encard : ℝ≥0∞) (f (cluster ω 0)) (v (cluster ω 0))).trans_lt ?_
    simp only [eNorm_eq_nnNorm]
    exact hcs.trans_lt (ENNReal.mul_lt_top (ENNReal.mul_lt_top
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hf.ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) hv.ne)) (susceptibility_lt_top hβ))
  simp only [clusterInner, volumeBiasedComplex]
  rw [← add_div, ← integral_add (hi hg) (hi hh)]
  congr 2
  funext ω
  simp only [weight]
  ring

private theorem reciprocalEnergy {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (hφ : phi L β θ ≠ 0) (ω : ℝ)
    (hinner : clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)) =
      (ω : ℂ))
    (hrayleigh : (ω : ℂ) = markRayleigh L β θ * (phi L β θ : ℂ))
    (hfinite : volumeBiased L β
      (fun K => (‖contactOperator L β (fourierMark θ) K‖₊ : ℝ≥0∞) ^ 2) < ⊤) :
    markVariance L β θ < ⊤ ∧
      (volumeBiased L β (fun K => (‖contactOperator L β (fourierMark θ) K‖₊ : ℝ≥0∞) ^ 2)).toReal =
        (markVariance L β θ).toReal + ω ^ 2 / phi L β θ := by
  let X := fourierMark θ
  let v := contactOperator L β X
  let r := markRayleigh L β θ
  let n := markResidual L β θ
  let w : ClusterMark := fun K => r * X K
  have hXbound : ∀ K, ‖X K‖ ≤ 1 := Auxiliary265.norm_fourierMark_le θ
  have hvbound := Auxiliary417.contactOperator_bound' hL hβ X hXbound
  have hwbound (K) : ‖w K‖ ≤ ‖r‖ := by
    change ‖r * X K‖ ≤ ‖r‖
    rw [norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hXbound K)
  have hnbound (K) : ‖n K‖ ≤ 1 * (flowG L β)⁻¹ + ‖r‖ :=
    (norm_sub_le (v K) (w K)).trans (add_le_add (hvbound K) (hwbound K))
  have hX := reciprocalSq_lt_top_of_bound hβ hXbound
  have hw := reciprocalSq_lt_top_of_bound hβ hwbound
  have hn := reciprocalSq_lt_top_of_bound hβ hnbound
  have hv : volumeBiased L β (fun K => (‖v K‖₊ : ℝ≥0∞) ^ 2) < ⊤ := hfinite
  have hsum : (fun K => n K + w K) = v := by
    funext K
    exact sub_add_cancel (v K) (w K)
  have hXw : clusterInner L β X w = clusterInner L β X v := by
    rw [Auxiliary265.inner_const_mul_right, Auxiliary265.inner_fourierMark_self hβ θ, hinner, hrayleigh]
  have hXn : clusterInner L β X n = 0 := by
    have h := reciprocalInner_add_right hβ hX hn hw
    rw [hsum, hXw] at h
    exact add_eq_right.mp h.symm
  have hwn : clusterInner L β w n = 0 := by
    rw [Auxiliary265.inner_const_mul_left, hXn, mul_zero]
  have hnw : clusterInner L β n w = 0 := by
    rw [← reciprocalInner_conj L β w n, hwn, map_zero]
  have hvn : clusterInner L β v n = clusterInner L β n n := by
    have h := reciprocalInner_add_right hβ hn hn hw
    rw [hsum, hnw, add_zero] at h
    exact (reciprocalInner_conj L β n v).symm.trans
      ((congrArg conj h).trans (reciprocalInner_conj L β n n))
  have hvw : clusterInner L β v w = clusterInner L β w w := by
    have h := reciprocalInner_add_right hβ hw hn hw
    rw [hsum, hwn, zero_add] at h
    exact (reciprocalInner_conj L β w v).symm.trans
      ((congrArg conj h).trans (reciprocalInner_conj L β w w))
  have hr : r = (↑(ω / phi L β θ) : ℂ) := by
    apply mul_right_cancel₀ (Complex.ofReal_ne_zero.mpr hφ)
    rw [← hrayleigh, ← Complex.ofReal_mul, div_mul_cancel₀ _ hφ]
  have hww : clusterInner L β w w = (↑(ω ^ 2 / phi L β θ) : ℂ) := by
    rw [Auxiliary265.inner_const_mul_left, Auxiliary265.inner_const_mul_right,
      Auxiliary265.inner_fourierMark_self hβ θ, hr, Complex.conj_ofReal,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    field_simp
  have hpyth := reciprocalInner_add_right hβ hv hn hw
  rw [hsum, hvn, hvw, reciprocalInner_self hβ v, reciprocalInner_self hβ n, hww,
    ← Complex.ofReal_add] at hpyth
  exact ⟨hn, Complex.ofReal_injective hpyth⟩

set_option linter.unusedVariables false in
theorem fourier_attachment_reciprocal_evolution_of_inputs
    (h_fourier_attachment_second_evolution : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
      let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
        (flowG L β ^ 2 * chiReal L β ^ 3)
      let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
      Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
      (∀ k, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z k)) ∧ N < ⊤ ∧
      DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ ω (Set.Ici 0) β ∧
      timeDeriv L (fun b => phi L b.toNNReal θ) β = ω β - phi L β θ ∧
      timeDeriv L ω β = 2 * N.toReal - R θ - (2 + gRate L β) * ω β ∧
      |R θ| ≤ R 0 ∧ R 0 = 2 * (eta1 L β).toReal - gRate L β)
    (h_sigma_transform_eq_rayleigh : ∀ (L : ℕ) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      Summable (fun z => sigmaLaw L β z) ∧
      (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
        volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
      volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
        markRayleigh L β θ * (phi L β θ : ℂ))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
      (flowG L β ^ 2 * chiReal L β ^ 3)
    let reciprocal (b : ℝ) := (phi L b.toNNReal θ)⁻¹ - 1
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z θ) ∧ markVariance L β θ < ⊤ ∧
    DifferentiableWithinAt ℝ a (Set.Ici 0) β ∧
    DifferentiableWithinAt ℝ reciprocal (Set.Ici 0) β ∧
    timeDeriv L a β =
      (2 * (markVariance L β θ).toReal - R θ - gRate L β * ω β) / phi L β θ ^ 2 ∧
    timeDeriv L reciprocal β = reciprocal β + (1 - a β) := by
  intro ω a R reciprocal
  obtain ⟨hs, hR, hN, hφd, hωd, hφt, hωt, _, _⟩ :=
    h_fourier_attachment_second_evolution L hL β hβ θ
  obtain ⟨_, hpair, hrayleigh⟩ := h_sigma_transform_eq_rayleigh L β hβ θ
  obtain ⟨_, _, hpos, hlower⟩ :=
    phi_bounds_of_inputs (fun _ _ hb k => fourier_mark_norm hb k) hL hβ θ
  have hφ := (hpos.trans_le hlower).ne'
  have hpair' : clusterInner L β (fourierMark θ) (contactOperator L β (fourierMark θ)) =
      (ω β : ℂ) :=
    ((attachmentTransform_ofReal L β θ).trans hpair).symm
  obtain ⟨hvar, henergy⟩ := reciprocalEnergy hL hβ θ hφ (ω β) hpair'
    (hpair'.symm.trans hrayleigh) hN
  let φ (b : ℝ) := phi L b.toNNReal θ
  let scale := flowG L β * chiReal L β
  have hφβ : φ β = phi L β θ := by simp only [φ, Real.toNNReal_coe]
  have hφ₀ : φ β ≠ 0 := hφβ ▸ hφ
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    simpa only [ENNReal.ofReal_coe_nnreal] using hβ
  have hscale : scale ≠ 0 :=
    mul_ne_zero (Auxiliary243.flowG_pos hL hβ).ne' (chiReal_pos hsub).ne'
  have hu := uniqueDiffOn_Ici (0 : ℝ) β β.coe_nonneg
  change DifferentiableWithinAt ℝ φ (Set.Ici 0) β at hφd
  change DifferentiableWithinAt ℝ ω (Set.Ici 0) β at hωd
  have hφ' : derivWithin φ (Set.Ici 0) β = (ω β - phi L β θ) * scale := by
    apply (div_eq_iff hscale).mp
    rw [← timeDeriv_eq φ β.coe_nonneg hsub]
    exact hφt
  have hω' : derivWithin ω (Set.Ici 0) β =
      (2 * ((markVariance L β θ).toReal + ω β ^ 2 / phi L β θ) -
        R θ - (2 + gRate L β) * ω β) * scale := by
    apply (div_eq_iff hscale).mp
    rw [← timeDeriv_eq ω β.coe_nonneg hsub, ← henergy]
    exact hωt
  have ha := hωd.hasDerivWithinAt.div (hφd.hasDerivWithinAt.pow 2) (pow_ne_zero 2 hφ₀)
  have hrec := (hφd.hasDerivWithinAt.inv hφ₀).sub_const 1
  refine ⟨hs, hR θ, hvar, ha.differentiableWithinAt, hrec.differentiableWithinAt, ?_, ?_⟩
  · rw [timeDeriv_eq a β.coe_nonneg hsub]
    change derivWithin (ω / φ ^ 2) (Set.Ici 0) (β : ℝ) / scale = _
    rw [ha.derivWithin hu, hφ', hω']
    simp only [Pi.pow_apply, hφβ, Nat.reduceSub, pow_one, Nat.cast_ofNat]
    field_simp [hφ, hscale]
    ring
  · rw [timeDeriv_eq reciprocal β.coe_nonneg hsub]
    change derivWithin (fun b => φ⁻¹ b - 1) (Set.Ici 0) (β : ℝ) / scale = _
    rw [hrec.derivWithin hu, hφ']
    change _ = (φ β)⁻¹ - 1 + (1 - ω β / φ β ^ 2)
    rw [hφβ]
    field_simp [hφ, hscale]
    ring

end Z6

end
