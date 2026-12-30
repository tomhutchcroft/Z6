/-
Parts of this file are adapted, with changes, from:
* lean/Z6/Bootstrap/SquareHistoryGapOperator.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/Bootstrap/SquareHistoryIndependentBoundary.lean (perclib_research)
  Author: Tom Hutchcroft.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Evolution.PhiBounds
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.FlowVariables
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Defs.Sec5

/-!
# Rayleigh quotient error for the alternating kernel

The finite-shape pairing uses the boundary-factor cancellation in the old independent exterior
laws. The Fourier normalization cancels the two factors of the square root in the pairing.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

section

open scoped Pointwise

private abbrev Site := Fin 6 → ℤ
private abbrev Mark := Set Site → ℂ

private theorem sqFinite_of_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f : Mark} {c : ℝ}
    (hf : ∀ K, ‖f K‖ ≤ c) :
    volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
  have h (K : Set Site) : (‖f K‖₊ : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal c ^ 2 := by
    rw [← eNorm_eq_nnNorm, ← ofReal_norm]
    exact pow_le_pow_left' (ENNReal.ofReal_le_ofReal (hf K)) 2
  calc
    _ ≤ volumeBiased L β (fun _ => ENNReal.ofReal c ^ 2) := Auxiliary265.volumeBiased_mono' h
    _ = ENNReal.ofReal c ^ 2 := by
      simpa only [mul_one, Auxiliary265.volumeBiased_one hβ] using
        volumeBiased_const_mul hβ (ENNReal.ofReal c ^ 2) (fun _ => 1)
    _ < ⊤ := ENNReal.pow_lt_top ENNReal.ofReal_lt_top

private theorem rootedIntegrable_of_bound {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {F : Mark} {c : ℝ}
    (hF : ∀ K, ‖F K‖ ≤ c) :
    Integrable (fun q => F q.1) (rootedLaw L β) := by
  have := isProbabilityMeasure_rootedLaw hβ
  exact (integrable_const c).mono'
    (Auxiliary257.aemeasurable_rootedLaw L β _).aestronglyMeasurable (ae_of_all _ fun q => hF q.1)

private theorem rooted_to_weighted {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {F : Mark}
    (hF : Integrable (fun q => F q.1) (rootedLaw L β)) :
    Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      F (cluster ω 0)) (percolationMeasure L β) := by
  have hi : (∫⁻ q, ‖F q.1‖ₑ ∂rootedLaw L β) < ⊤ :=
    hasFiniteIntegral_iff_eNorm.mp hF.hasFiniteIntegral
  rw [Auxiliary257.lintegral_fst_rootedLaw hβ (fun K => ‖F K‖ₑ), volumeBiased] at hi
  have ht : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * ‖F (cluster ω 0)‖ₑ
      ∂percolationMeasure L β) < ⊤ := by
    by_contra! h
    rw [top_le_iff.mp h, ENNReal.top_div_of_ne_top (susceptibility_lt_top hβ).ne] at hi
    exact (lt_irrefl _ hi)
  refine ⟨Auxiliary265.aestronglyMeasurable_comp_cluster hβ
    (fun K => ((K.encard : ℝ≥0∞).toReal : ℂ) * F K), hasFiniteIntegral_iff_eNorm.mpr ?_⟩
  refine (lintegral_mono fun ω => ?_).trans_lt ht
  rw [eNorm_mul, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_mul_left ENNReal.ofReal_toReal_le _

private theorem rootedPairIntegrable {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : Mark} {a b : ℝ}
    (hf : ∀ K, ‖f K‖ ≤ a) (hg : ∀ K, ‖g K‖ ≤ b) :
    Integrable (fun q => conj (f q.1) * g q.1) (rootedLaw L β) :=
  rootedIntegrable_of_bound hβ (F := fun K => conj (f K) * g K) (c := a * b) (fun K => by
    rw [norm_mul, Complex.norm_conj]
    exact mul_le_mul (hf K) (hg K) (norm_nonneg _) ((norm_nonneg _).trans (hf K)))

open Auxiliary93 (edge edge_ne_top edge_row_le edge_shift rootProb rootProb_eq rootedMass
  root_mass_total shapeProb shapeProb_shift)

private theorem contactRow {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {g : Mark} {c : ℝ}
    (hg : ∀ K, ‖g K‖ ≤ c) (A : Finset Site) :
    contactOperator L β g (A : Set Site) =
      (∑' C : Finset Site, ((edge L β A C).toReal : ℂ) * g C) /
        ((flowG L β * chiReal L β * A.card : ℝ) : ℂ) := by
  have hs : (∑' C, edge L β A C * ‖g (C : Set Site)‖ₑ) < ⊤ := by
    calc
      _ ≤ ∑' C, edge L β A C * ENNReal.ofReal c := by
        refine tsum_le_tsum fun C => mul_le_mul_right ?_ _
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hg _)
      _ < ⊤ := by
        rw [ENNReal.tsum_mul_right]
        exact ENNReal.mul_lt_top ((edge_row_le hL β A).trans_lt
          (ENNReal.mul_lt_top (by simp) (susceptibility_lt_top hβ))) ENNReal.ofReal_lt_top
  rw [contactOperator, finLift_coe]
  change _ * (∫ ω, ∑' C : clustersOff A ω, Auxiliary93.contactIntegrand L A g C.1
    ∂percolationMeasure L β) = _
  rw [(Auxiliary93.contact_integral hL β A g hs).2.2, div_eq_mul_inv, mul_comm]

private theorem pairing_row {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : Mark} {a b : ℝ}
    (hf : ∀ K, ‖f K‖ ≤ a) (hg : ∀ K, ‖g K‖ ≤ b) :
    clusterInner L β f (contactOperator L β g) =
      (∑' A : Finset Site, (rootProb L β A).toReal * (conj (f A) *
        ∑' C : Finset Site, ((edge L β A C).toReal : ℂ) * g C)) /
        (((flowG L β * chiReal L β : ℝ) : ℂ) * (chiReal L β : ℂ)) := by
  let d := ((flowG L β * chiReal L β : ℝ) : ℂ)
  have hd : d ≠ 0 := by
    have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
    exact Complex.ofReal_ne_zero.mpr (mul_pos (Auxiliary243.flowG_pos hL hβ) hχ).ne'
  let F : Mark := fun K => ((K.encard : ℝ≥0∞).toReal : ℂ) *
    (conj (f K) * contactOperator L β g K)
  have hF := rooted_to_weighted hβ (F := fun K => conj (f K) * contactOperator L β g K)
    (rootedPairIntegrable hβ hf (Auxiliary417.contactOperator_bound' hL hβ g hg))
  simp only [clusterInner, volumeBiasedComplex]
  change (∫ ω, F (cluster ω 0) ∂percolationMeasure L β) / _ = _
  rw [Auxiliary45.integral_comp_cluster_eq_tsum_complex hβ F
    (hasFiniteIntegral_iff_eNorm.mp hF.hasFiniteIntegral), ← div_div]
  congr 1
  rw [← Auxiliary93.tsum_div_eq]
  refine tsum_congr fun A => ?_
  change (rootProb L β A).toReal * F A = _
  dsimp only [F]
  rw [contactRow hL hβ hg A]
  obtain rfl | ha := A.eq_empty_or_nonempty
  · rw [rootProb, rootProb_eq]
    simp
  have hn : (A.card : ℂ) ≠ 0 := by exact_mod_cast ha.card_pos.ne'
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    Complex.ofReal_natCast]
  rw [show ((flowG L β * chiReal L β * A.card : ℝ) : ℂ) = d * (A.card : ℂ) by
    rw [Complex.ofReal_mul, Complex.ofReal_natCast]]
  change _ = _ / d
  field_simp [hd, hn]

private theorem pairing_conj (L : ℕ) (β : ℝ≥0) (f g : Mark) :
    conj (clusterInner L β f g) = clusterInner L β g f := by
  simpa only [clusterInner, map_mul, starRingEnd_self_apply, mul_comm] using
    (Auxiliary45.volumeBiasedComplex_conj L β (fun _ K => conj (f K) * g K)).symm

/-- Bounded covariant marks have a Hermitian contact pairing. -/
private theorem contact_pairing {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    {f g : Mark} (hf : IsCovariant θ f) (hg : IsCovariant θ g) {a b : ℝ}
    (hfa : ∀ K, ‖f K‖ ≤ a) (hgb : ∀ K, ‖g K‖ ≤ b) :
    clusterInner L β f (contactOperator L β g) =
      clusterInner L β (contactOperator L β f) g := by
  classical
  let j (A C : Finset Site) := shapeProb L β ∅ A * shapeProb L β A C * mergeRate L A C
  let F (A C : Finset Site) := ((j A C).toReal : ℂ) * (conj (f A) * g C)
  let c := ENNReal.ofReal a * ENNReal.ofReal b
  have hj (A C : Finset Site) : j A C ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _))
      (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL A C))
  have hweight (A C : Finset Site) :
      (if 0 ∈ A then (C.card : ℝ≥0∞) * j A C else 0) =
        rootProb L β A * edge L β A C := by
    rw [rootProb, rootProb_eq]
    by_cases ha : 0 ∈ A <;> simp only [ha, ite_true, ite_false, edge, j, zero_mul]
    ac_rfl
  have hs : (∑' A, ∑' C, if 0 ∈ A then (C.card : ℝ≥0∞) * ‖F A C‖ₑ else 0) < ⊤ := by
    calc
      _ ≤ ∑' A, ∑' C, rootProb L β A * edge L β A C * c := by
        refine tsum_le_tsum fun A => tsum_le_tsum fun C => ?_
        rw [← hweight]
        by_cases ha : 0 ∈ A
        · simp only [ha, ite_true, F, eNorm_mul, Auxiliary93.enorm_real _ (hj A C), RCLike.eNorm_conj, c]
          rw [← ofReal_norm, ← ofReal_norm]
          rw [mul_assoc (C.card : ℝ≥0∞) (j A C)]
          exact mul_le_mul_right (mul_le_mul_right
            (mul_le_mul' (ENNReal.ofReal_le_ofReal (hfa _)) (ENNReal.ofReal_le_ofReal (hgb _))) _) _
        · simp [ha]
      _ = (∑' A, rootProb L β A * ∑' C, edge L β A C) * c := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun A => ?_
        rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      _ ≤ (∑' A, rootedMass L β A * susceptibility L β) * c := by
        refine mul_le_mul_left (tsum_le_tsum fun A => ?_) _
        simpa only [rootedMass, mul_assoc] using
          mul_le_mul_right (edge_row_le hL β A) (rootProb L β A)
      _ < ⊤ := by
        rw [ENNReal.tsum_mul_right, root_mass_total hβ]
        exact ENNReal.mul_lt_top (ENNReal.mul_lt_top (susceptibility_lt_top hβ)
          (susceptibility_lt_top hβ)) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)
  have hcov (k : Mark) (hk : IsCovariant θ k) (A : Finset Site) (z : Site) :
      k (A.image (· + z) : Set Site) = mFourier z θ * k A := by
    have hv : ((A.image (· + z) : Finset Site) : Set Site) = z +ᵥ (A : Set Site) := by
      ext x
      simp only [Finset.coe_image, Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, add_comm _ _⟩
    rw [hv]
    exact hk A A.finite_toSet z
  have hshift (A C : Finset Site) (z : Site) :
      F (A.image (· + z)) (C.image (· + z)) = F A C := by
    have h := shapeProb_shift L β ∅ A z
    simp only [Finset.image_empty] at h
    unfold F
    rw [hcov f hf, hcov g hg]
    simp only [j, h, shapeProb_shift, Finset.coe_image, Auxiliary45.mergeRate_shift]
    rw [map_mul, mul_mul_mul_comm, ← mFourier_neg, ← mFourier_add, neg_add_cancel, mFourier_zero]
    congr 1
    exact one_mul _
  have hflip := Auxiliary93.reroot_pair_complex F hshift hs
  rw [← pairing_conj L β g (contactOperator L β f), pairing_row hL hβ hfa hgb,
    pairing_row hL hβ hgb hfa, map_div₀,
    map_mul, Complex.conj_ofReal, Complex.conj_ofReal]
  congr 1
  simp only [Complex.conj_tsum, map_mul, Complex.conj_ofReal, starRingEnd_self_apply,
    ← tsum_mul_left]
  refine (tsum_congr fun A => tsum_congr fun C => ?_).trans
    (hflip.trans (tsum_congr fun C => tsum_congr fun A => ?_))
  · rw [rootProb, rootProb_eq]
    by_cases ha : 0 ∈ A <;> simp only [ha, ite_true, ite_false, ENNReal.toReal_zero,
      Complex.ofReal_zero, zero_mul, F, j, edge, ENNReal.toReal_mul, Complex.ofReal_mul,
      ENNReal.toReal_natCast, Complex.ofReal_natCast]
    ring
  · rw [rootProb, rootProb_eq]
    by_cases hc : 0 ∈ C <;> simp only [hc, ite_true, ite_false, ENNReal.toReal_zero,
      Complex.ofReal_zero, zero_mul, F]
    rw [show j A C = j C A by
      simp only [j, Auxiliary93.pair_prob_swap hL β A C, Auxiliary45.mergeRate_symm L (A : Set Site) C]]
    simp only [j, edge, ENNReal.toReal_mul, Complex.ofReal_mul,
      ENNReal.toReal_natCast, Complex.ofReal_natCast]
    ring

private theorem pairing_add_right {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f g h : Mark)
    (hg : Integrable (fun q => conj (f q.1) * g q.1) (rootedLaw L β))
    (hh : Integrable (fun q => conj (f q.1) * h q.1) (rootedLaw L β)) :
    clusterInner L β f (fun K => g K + h K) =
      clusterInner L β f g + clusterInner L β f h := by
  unfold clusterInner volumeBiasedComplex
  rw [← add_div, ← integral_add
    (rooted_to_weighted hβ (F := fun K => conj (f K) * g K) hg)
    (rooted_to_weighted hβ (F := fun K => conj (f K) * h K) hh)]
  congr 2
  funext ω
  ring

private theorem pairing_self {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Mark) :
    clusterInner L β f f =
      ((volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2)).toReal : ℂ) := by
  have h := Auxiliary49.volumeBiasedReal_eq_toReal hβ (fun K => ‖f K‖ ^ 2)
    (fun K => sq_nonneg ‖f K‖)
  simp_rw [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, eNorm_eq_nnNorm] at h
  rw [← h, clusterInner, ← volumeBiasedComplex_ofReal]
  congr 1
  funext _ K
  rw [Complex.conj_mul', Complex.ofReal_pow]

private theorem pairing_pythagoras {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {f g : Mark} {a b : ℝ}
    (hf : ∀ K, ‖f K‖ ≤ a) (hg : ∀ K, ‖g K‖ ≤ b)
    (hfg : clusterInner L β f g = 0) :
    clusterInner L β (fun K => f K + g K) (fun K => f K + g K) =
      clusterInner L β f f + clusterInner L β g g := by
  have hsum (K : Set Site) : ‖f K + g K‖ ≤ a + b :=
    (norm_add_le _ _).trans (add_le_add (hf K) (hg K))
  have hgf : clusterInner L β g f = 0 := by
    rw [← pairing_conj L β f g, hfg, map_zero]
  rw [pairing_add_right hβ _ _ _ (rootedPairIntegrable hβ hsum hf)
    (rootedPairIntegrable hβ hsum hg),
    ← pairing_conj L β f (fun K => f K + g K),
    ← pairing_conj L β g (fun K => f K + g K),
    pairing_add_right hβ f f g (rootedPairIntegrable hβ hf hf) (rootedPairIntegrable hβ hf hg),
    pairing_add_right hβ g f g (rootedPairIntegrable hβ hg hf) (rootedPairIntegrable hβ hg hg),
    hfg, hgf, add_zero, zero_add, pairing_conj, pairing_conj]

private theorem markEnergy {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (hφ : 0 < phi L β θ) :
    let X := fourierMark θ
    let T := contactOperator L β
    markVariance L β θ < ⊤ ∧
      clusterInner L β X (T (T X)) =
        ((markVariance L β θ).toReal : ℂ) + (phi L β θ : ℂ) * markRayleigh L β θ ^ 2 := by
  intro X T
  let v := T X
  let r := markRayleigh L β θ
  let n := markResidual L β θ
  let w : Mark := fun K => r * X K
  have hX : ∀ K, ‖X K‖ ≤ 1 := Auxiliary265.norm_fourierMark_le θ
  have hv := Auxiliary417.contactOperator_bound' hL hβ X hX
  have hw (K : Set Site) : ‖w K‖ ≤ ‖r‖ := by
    rw [show w K = r * X K from rfl, norm_mul]
    exact mul_le_of_le_one_right (norm_nonneg _) (hX K)
  have hn (K : Set Site) : ‖n K‖ ≤ 1 * (flowG L β)⁻¹ + ‖r‖ :=
    (norm_sub_le (v K) (w K)).trans (add_le_add (hv K) (hw K))
  refine ⟨sqFinite_of_bound hβ hn, ?_⟩
  have hc := Auxiliary265.isCovariant_fourierMark θ
  have hvc : IsCovariant θ v := by
    intro K _ z
    have hs : (z +ᵥ K) = (· + z) '' K := by
      ext x
      simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
      constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, add_comm _ _⟩
    rw [hs]
    exact Auxiliary417.contactOperator_fourierMark_cov hL hβ θ z K
  have hpair := contact_pairing hL hβ hc hc hX hX
  have hr : r * (phi L β θ : ℂ) = clusterInner L β X v := by
    have hp : (phi L β θ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hφ.ne'
    exact div_mul_cancel₀ _ hp
  have hreal : conj r = r := by
    change conj (clusterInner L β X v / (phi L β θ : ℂ)) = _
    rw [map_div₀, Complex.conj_ofReal, pairing_conj, ← hpair]
    rfl
  have hsum : (fun K => n K + w K) = v := by
    funext K
    exact sub_add_cancel (v K) (w K)
  have hXw : clusterInner L β X w = clusterInner L β X v := by
    rw [Auxiliary265.inner_const_mul_right, Auxiliary265.inner_fourierMark_self hβ θ, hr]
  have hort : clusterInner L β X n = 0 := by
    have hadd := pairing_add_right hβ X n w (rootedPairIntegrable hβ hX hn)
      (rootedPairIntegrable hβ hX hw)
    rw [hsum, hXw] at hadd
    exact add_right_cancel (hadd.symm.trans (zero_add _).symm)
  have horth : clusterInner L β w n = 0 := by
    rw [Auxiliary265.inner_const_mul_left, hort, mul_zero]
  have hwself : clusterInner L β w w = (phi L β θ : ℂ) * r ^ 2 := by
    rw [Auxiliary265.inner_const_mul_left, Auxiliary265.inner_const_mul_right, Auxiliary265.inner_fourierMark_self hβ θ,
      hreal]
    ring
  have hpyth := pairing_pythagoras hβ hw hn horth
  simp only [add_comm (w _) (n _)] at hpyth
  rw [hsum, pairing_self hβ n, hwself, add_comm] at hpyth
  exact (contact_pairing hL hβ hc hvc hX hv).trans hpyth

end

set_option linter.unusedVariables false in
theorem alternating_kernel_rayleigh_error_of_inputs
    (h_bounded_marks_boundary_pairing : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
      (f g : Set (Fin 6 → ℤ) → ℂ) (F G : ℝ≥0)
      (hfCov : IsCovariant θ f) (hgCov : IsCovariant θ g)
      (hf : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ F)
      (hg : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖g A‖ ≤ G),
      let B := markedBlock L β (fun _ _ _ _ => 1)
      let delta := contactOperator L β (contactOperator L β g) - B g
      (∀ A C : Finset (Fin 6 → ℤ), Summable (fun z : Fin 6 → ℤ =>
        markedContactKernel L β (fun _ _ _ _ => 1) A (C.image (· + z)) *
          g ((· + z) '' (C : Set (Fin 6 → ℤ))))) ∧
      Integrable (fun q => conj (f q.1) * delta q.1) (rootedLaw L β) ∧ boundaryMass L β < ⊤ ∧
      ‖clusterInner L β f delta‖ ≤ (boundaryMass L β).toReal * F * G)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let u := normalizedMark L β θ
    let Bu := markedBlock L β (fun _ _ _ _ => 1) u
    Integrable (fun q => conj (u q.1) * Bu q.1) (rootedLaw L β) ∧
    markVariance L β θ < ⊤ ∧ boundaryMass L β < ⊤ ∧
    ‖clusterInner L β u Bu - markRayleigh L β θ ^ 2‖ ≤
      ((markVariance L β θ).toReal + (boundaryMass L β).toReal) / phi L β θ := by
  intro u Bu
  let X := fourierMark θ
  let B := markedBlock L β (fun _ _ _ _ => 1)
  let T := contactOperator L β
  let δ := T (T X) - B X
  let φ := phi L β θ
  let r := markRayleigh L β θ
  let A := (markVariance L β θ).toReal
  let ε := (boundaryMass L β).toReal
  have hφbounds := phi_bounds_of_inputs (fun _ _ hb θ => fourier_mark_norm hb θ) hL hβ θ
  have hφ : 0 < φ := hφbounds.2.2.1.trans_le hφbounds.2.2.2
  have hX : ∀ K, ‖X K‖ ≤ 1 := Auxiliary265.norm_fourierMark_le θ
  have hXCov := Auxiliary265.isCovariant_fourierMark θ
  have hfin : ∀ K : Finset Site, K.Nonempty → ‖X K‖ ≤ (1 : ℝ≥0) := by
    intro K _
    simpa using hX (K : Set Site)
  obtain ⟨_, hδ, hε, herror⟩ :=
    h_bounded_marks_boundary_pairing L hL β hβ θ X X 1 1 hXCov hXCov hfin hfin
  obtain ⟨hVar, hEnergy⟩ := markEnergy hL hβ θ hφ
  have hT := Auxiliary417.contactOperator_bound' hL hβ X hX
  have hT2 := Auxiliary417.contactOperator_bound' hL hβ (T X) hT
  have hi := rootedPairIntegrable hβ hX hT2
  have hB : Integrable (fun q => conj (X q.1) * B X q.1) (rootedLaw L β) := by
    refine (hi.sub hδ).congr (ae_of_all _ fun q => ?_)
    simp only [Pi.sub_apply]
    ring
  have hsum : (fun K => B X K + δ K) = T (T X) := by
    funext K
    exact add_sub_cancel (B X K) (T (T X) K)
  have hsplit := pairing_add_right hβ X (B X) δ hB hδ
  rw [hsum] at hsplit
  have hbound : ‖clusterInner L β X (B X) - (φ : ℂ) * r ^ 2‖ ≤ A + ε := by
    have he : clusterInner L β X (B X) - (φ : ℂ) * r ^ 2 =
        (A : ℂ) - clusterInner L β X δ := by
      change clusterInner L β X (T (T X)) = (A : ℂ) + (φ : ℂ) * r ^ 2 at hEnergy
      linear_combination hsplit.symm + hEnergy
    rw [he]
    exact (norm_sub_le _ _).trans (add_le_add
      (by rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg])
      (by simpa only [NNReal.coe_one, mul_one] using herror))
  let c : ℂ := ((Real.sqrt φ)⁻¹ : ℝ)
  have hu : u = fun K => c * X K := Auxiliary265.normalizedMark_eq θ
  have hBu : Bu = fun K => c * B X K := by
    change B u = _
    rw [hu]
    exact Auxiliary265.markedBlock_const_mul c _ X
  refine ⟨?_, hVar, hε, ?_⟩
  · rw [hu, hBu]
    refine (hB.const_mul (conj c * c)).congr (ae_of_all _ fun q => ?_)
    simp only [map_mul]
    ring
  have hc : conj c * c = ((φ : ℂ)⁻¹) := by
    dsimp [c]
    rw [Complex.conj_ofReal, ← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt hφ.le,
      Complex.ofReal_inv]
  have hnorm : clusterInner L β u Bu = (φ : ℂ)⁻¹ * clusterInner L β X (B X) := by
    rw [hu, hBu, Auxiliary265.inner_const_mul_right, Auxiliary265.inner_const_mul_left, ← mul_assoc,
      mul_comm c (conj c), hc]
  change ‖clusterInner L β u Bu - r ^ 2‖ ≤ (A + ε) / φ
  calc
    _ = ‖(φ : ℂ)⁻¹ * (clusterInner L β X (B X) - (φ : ℂ) * r ^ 2)‖ := by
      rw [hnorm, mul_sub, ← mul_assoc (φ : ℂ)⁻¹ (φ : ℂ), inv_mul_cancel₀
        (Complex.ofReal_ne_zero.mpr hφ.ne'), one_mul]
    _ = ‖clusterInner L β X (B X) - (φ : ℂ) * r ^ 2‖ / φ := by
      rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hφ.le, div_eq_mul_inv,
        mul_comm]
    _ ≤ _ := div_le_div_of_nonneg_right hbound hφ.le

end Z6
