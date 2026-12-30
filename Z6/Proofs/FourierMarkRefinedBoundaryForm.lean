module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Defs.Sec5
import Z6.Foundations.RootedLaw
import Z6.Foundations.Brackets
import Z6.Foundations.TwoPoint
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.LastVisitPairDeletionBoundAux
public import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.FutureVolumeSemigroupMeanAux

/-!
# Refined boundary form for the Fourier mark

Self-adjointness of `T_k` (an input) turns the energy `Ê‖T X_k‖²` into `Re (X_k, T² X_k)`; the
boundary-weight form (an input) with `m = 100` bounds `Re (X_k, (T² - 𝓑) X_k)`. Supporting facts
proved here: `T` is bounded on bounded functions with norm `≤ G⁻¹` (so `T X_k` and `T² X_k` are
bounded), and `T X_k` is `k`-covariant (through the explicit coefficient formula and the
translation invariance of the exterior rate).
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary417

abbrev Site := Fin 6 → ℤ

/-- `T` maps `‖g‖ ≤ c` to `‖T g‖ ≤ c D₁`. -/
theorem contactOperator_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (g : Set Site → ℂ) {c : ℝ} (hg : ∀ B, ‖g B‖ ≤ c) (A : Finset Site) :
    ‖contactOperator L β g (A : Set Site)‖ ≤ c * attachRate L β 1 A := by
  have hc : 0 ≤ c := (norm_nonneg _).trans (hg ∅)
  have hm := (Auxiliary57.measurable_exterior_first_rate L A).aemeasurable (μ := percolationMeasure L β)
  have ht : (∫⁻ ω, ∑' C : clustersOff A ω,
      ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C ∂percolationMeasure L β) ≠ ⊤ := by
    rw [Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment L β A]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) (susceptibility_lt_top hβ).ne)
      (Auxiliary49.attachMoment_one_le hL β A)
  have ha := ae_lt_top' hm ht
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hrow : ∀ᵐ ω ∂percolationMeasure L β,
      ‖∑' B : clustersOff A ω, (((B : Set Site).encard : ℝ≥0∞).toReal : ℂ) *
        ((mergeRate L A B).toReal : ℂ) * g B‖ ≤
      c * (∑' B : clustersOff A ω, ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B).toReal := by
    filter_upwards [ha] with ω h
    let w (B : clustersOff A ω) := ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B
    have hs : Summable (fun B => (w B).toReal) := ENNReal.summable_toReal h.ne
    have hb (B : clustersOff A ω) : ‖(((B : Set Site).encard : ℝ≥0∞).toReal : ℂ) *
        ((mergeRate L A B).toReal : ℂ) * g B‖ ≤ c * (w B).toReal := by
      simp only [w, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg ENNReal.toReal_nonneg, ENNReal.toReal_mul]
      calc _ ≤ (((B : Set Site).encard : ℝ≥0∞).toReal * (mergeRate L A B).toReal) * c := by
            gcongr
            exact hg B
        _ = _ := by ring
    have hs' : Summable (fun B => c * (w B).toReal) := hs.mul_left c
    calc _ ≤ ∑' B : clustersOff A ω, ‖(((B : Set Site).encard : ℝ≥0∞).toReal : ℂ) *
          ((mergeRate L A B).toReal : ℂ) * g B‖ :=
          norm_tsum_le_tsum_norm (hs'.of_nonneg_of_le (fun _ => norm_nonneg _) hb)
      _ ≤ ∑' B, c * (w B).toReal :=
          (hs'.of_nonneg_of_le (fun _ => norm_nonneg _) hb).tsum_le_tsum hb hs'
      _ = c * ∑' B, (w B).toReal := tsum_mul_left
      _ = _ := by
          rw [ENNReal.tsum_toReal_eq (fun B => ne_top_of_le_ne_top h.ne (le_tsum w B))]
  have hi := norm_integral_le_of_norm_le
    ((integrable_toReal_of_lintegral_ne_top hm ht).const_mul c) hrow
  rw [integral_const_mul, integral_toReal hm ha,
    Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment] at hi
  rw [contactOperator, finLift_coe, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ flowG L β * chiReal L β * A.card),
    attachRate, volumeMoment_one, ← chiReal_coe]
  by_cases hA : A.card = 0
  · simp [hA]
  · have hAp : (0 : ℝ) < A.card := by exact_mod_cast Nat.pos_of_ne_zero hA
    calc _ ≤ (flowG L β * chiReal L β * A.card)⁻¹ *
          (c * (attachMoment L β A 1).toReal) := by gcongr
      _ = _ := by
          field_simp

/-- Pointwise bound `‖T g‖ ≤ c / G`. -/
theorem contactOperator_bound' {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (g : Set Site → ℂ) {c : ℝ}
    (hg : ∀ B, ‖g B‖ ≤ c) (K : Set Site) :
    ‖contactOperator L β g K‖ ≤ c * (flowG L β)⁻¹ := by
  have hG := Auxiliary243.flowG_pos hL hβ
  have hc : 0 ≤ c := (norm_nonneg _).trans (hg ∅)
  by_cases hK : K.Finite
  · obtain ⟨A, rfl⟩ : ∃ A : Finset Site, (A : Set Site) = K := ⟨hK.toFinset, hK.coe_toFinset⟩
    exact (contactOperator_bound hL hβ hG g hg A).trans
      (mul_le_mul_of_nonneg_left (Auxiliary45.attachRate_one_le_inv_flowG hL hβ hG A) hc)
  · simp only [contactOperator, finLift, hK, dite_false, norm_zero]
    positivity

theorem contactOperator_fourierMark_cov {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) (x : Site)
    (K : Set Site) :
    contactOperator L β (fourierMark θ) ((· + x) '' K) =
      mFourier x θ * contactOperator L β (fourierMark θ) K := by
  by_cases hK : K.Finite
  · obtain ⟨A, rfl⟩ : ∃ A : Finset Site, (A : Set Site) = K := ⟨hK.toFinset, hK.coe_toFinset⟩
    have himg : (· + x) '' (A : Set Site) = ((A.image (· + x) : Finset Site) : Set Site) := by
      rw [Finset.coe_image]
    rw [himg, Auxiliary214.contactOperator_fourierMark_coe hL hβ θ,
      Auxiliary214.contactOperator_fourierMark_coe hL hβ θ,
      Finset.card_image_of_injective _ (add_left_injective x)]
    have key : ∫ ω, ∑' y, ((mergeRate L ((A.image (· + x) : Finset Site) : Set Site)
          (clusterOff (A.image (· + x)) ω y)).toReal : ℂ) * mFourier y θ
          ∂percolationMeasure L β =
        mFourier x θ * ∫ ω, ∑' y, ((mergeRate L (A : Set Site) (clusterOff A ω y)).toReal : ℂ) *
          mFourier y θ ∂percolationMeasure L β := by
      rw [← integral_const_mul,
        ← (measurePreserving_shiftConfig L β x).integral_comp
          (shiftConfig x).measurableEmbedding]
      refine integral_congr_ae (Filter.Eventually.of_forall fun ω => ?_)
      simp only
      rw [← (Equiv.addRight x).tsum_eq, ← tsum_mul_left]
      refine tsum_congr fun y => ?_
      simp only [Equiv.coe_addRight, Auxiliary227.clusterOff_shiftConfig, Finset.coe_image,
        Auxiliary45.mergeRate_shift, mFourier_add]
      ring
    rw [key]
    ring
  · have hK' : ¬ ((· + x) '' K).Finite := fun h =>
      hK (h.of_finite_image (add_left_injective x).injOn)
    have e1 : contactOperator L β (fourierMark θ) K = 0 := by
      simp only [contactOperator, finLift, hK, dite_false]
    have e2 : contactOperator L β (fourierMark θ) ((· + x) '' K) = 0 := by
      simp only [contactOperator, finLift, hK', dite_false]
    rw [e1, e2, mul_zero]

theorem fm_inf (θ : UnitAddTorus (Fin 6)) {B : Set Site} (h : ¬ B.Finite) :
    fourierMark θ B = 0 := by
  simp [fourierMark, Set.Infinite.encard_eq h]

theorem isCov_all (θ : UnitAddTorus (Fin 6)) (x : Site) (A : Set Site) :
    fourierMark θ ((· + x) '' A) = mFourier x θ * fourierMark θ A := by
  by_cases hA : A.Finite
  · have h := Auxiliary265.isCovariant_fourierMark θ A hA x
    rw [← h]
    congr 1
    ext y
    simp only [Set.mem_image, Set.mem_vadd_set, vadd_eq_add]
    constructor <;> rintro ⟨a, ha, rfl⟩ <;> exact ⟨a, ha, add_comm _ _⟩
  · have hA' : ¬ ((· + x) '' A).Finite := fun h =>
      hA (h.of_finite_image (add_left_injective x).injOn)
    rw [fm_inf θ hA, fm_inf θ hA', mul_zero]

theorem nnnorm_le_ofReal {z : ℂ} {c : ℝ} (h : ‖z‖ ≤ c) : (‖z‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal c := by
  rw [← eNorm_eq_nnNorm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal h

/-- The part of the proof valid for a fixed `β` below criticality. -/
theorem refined_form_fixed {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (h_w : ∀ (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ) (_hf : IsCovariant θ f)
        (_hb : ∃ c : ℝ, ∀ A, ‖f A‖ ≤ c) (m : ℝ) (_hm : 1 ≤ m),
        let κ := boundaryOverlapWeight L β
        let 𝓑 := markedBlock L β (fun _ _ _ _ => 1) f
        let diff (A : Set (Fin 6 → ℤ)) := conj (f A) *
          (contactOperator L β (contactOperator L β f) A - 𝓑 A)
        let middle := volumeBiased L β (fun A => κ A * (‖f A‖₊ : ℝ≥0∞) ^ 2)
        let supNorm := eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1) ⊤ (rootedLaw L β)
        Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * diff (cluster ω 0))
          (percolationMeasure L β) ∧ middle < ⊤ ∧
        (clusterInner L β f (fun A => contactOperator L β (contactOperator L β f) A - 𝓑 A)).re ≤
          middle.toReal ∧
        middle ≤ volumeBiased L β (fun A => κ A ^ m) ^ (1/m) * supNorm ^ (2/m) *
          volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) ^ (1-1/m))
    (h_sa : ∀ (θ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ)
        (_hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + x) '' A) = mFourier x θ * f A)
        (_hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), g ((· + x) '' A) = mFourier x θ * g A)
        (_hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
        (_hg2 : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤),
        volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
          volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) * g K))
    (hV : volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1/100 : ℝ) < ⊤)
    (θ : UnitAddTorus (Fin 6)) :
    let f := fourierMark θ
    let 𝓑 := markedBlock L β (fun _ _ _ _ => 1) f
    let product (ω : Bond → Bool) :=
      let A := cluster ω 0
      (((A.encard : ℝ≥0∞).toReal : ℂ) * (conj (f A) * 𝓑 A))
    let energy := volumeBiased L β (fun A => (‖contactOperator L β f A‖₊ : ℝ≥0∞) ^ 2)
    Integrable product (percolationMeasure L β) ∧ energy < ⊤ ∧
      energy.toReal ≤ (clusterInner L β f 𝓑).re +
        (volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1/100 : ℝ)).toReal *
          (phi L β θ) ^ (99/100 : ℝ) := by
  intro f 𝓑 product energy
  have hG := Auxiliary243.flowG_pos hL hβ
  have hGi : 0 ≤ (flowG L β)⁻¹ := inv_nonneg.2 hG.le
  have hfb : ∀ B, ‖f B‖ ≤ 1 := Auxiliary265.norm_fourierMark_le θ
  have hb1 : ∀ K, ‖contactOperator L β f K‖ ≤ 1 * (flowG L β)⁻¹ :=
    contactOperator_bound' hL hβ f hfb
  have hb2 : ∀ K, ‖contactOperator L β (contactOperator L β f) K‖ ≤
      1 * (flowG L β)⁻¹ * (flowG L β)⁻¹ :=
    contactOperator_bound' hL hβ _ hb1
  have hcov1 : ∀ (x : Site) (A : Set Site), contactOperator L β f ((· + x) '' A) =
      mFourier x θ * contactOperator L β f A := fun x A =>
    contactOperator_fourierMark_cov hL hβ θ x A
  -- energy is finite
  have hen : energy < ⊤ := by
    have h1 : energy ≤ ENNReal.ofReal ((flowG L β)⁻¹) ^ 2 * 1 := by
      rw [← Auxiliary265.volumeBiased_one hβ, ← volumeBiased_const_mul hβ]
      refine Auxiliary265.volumeBiased_mono' fun K => ?_
      have := nnnorm_le_ofReal (by simpa using hb1 K)
      exact (pow_le_pow_left' this 2).trans_eq (mul_one _).symm
    exact h1.trans_lt (by simp [ENNReal.ofReal_lt_top])
  have hfsq : ∀ K, (‖f K‖₊ : ℝ≥0∞) ^ 2 ≤ 1 := fun K => by
    have := nnnorm_le_ofReal (hfb K)
    rw [ENNReal.ofReal_one] at this
    exact pow_le_one' this 2
  have hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤ :=
    lt_of_le_of_lt (Auxiliary265.volumeBiased_mono' fun K => (hfsq K).trans_eq rfl |>.trans_eq
      (rfl : (1 : ℝ≥0∞) = (fun _ => (1 : ℝ≥0∞)) K))
      (by rw [Auxiliary265.volumeBiased_one hβ]; exact ENNReal.one_lt_top)
  have hsa := h_sa θ f (contactOperator L β f) (isCov_all θ) hcov1 hf2 hen
  have hE : energy.toReal = (clusterInner L β f
      (fun K => contactOperator L β (contactOperator L β f) K)).re := by
    have e1 : volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) *
        contactOperator L β f K) =
        ((volumeBiasedReal L β (fun K => ‖contactOperator L β f K‖ ^ 2) : ℝ) : ℂ) := by
      rw [← volumeBiasedComplex_ofReal]
      congr 1
      funext _ K
      rw [Complex.conj_mul']
      push_cast
      rfl
    have e2 := Auxiliary49.volumeBiasedReal_eq_toReal hβ (fun K => ‖contactOperator L β f K‖ ^ 2)
      (fun K => by positivity)
    have e3 : (volumeBiased L β fun K => ENNReal.ofReal (‖contactOperator L β f K‖ ^ 2)) =
        energy := by
      refine congrArg (volumeBiased L β) (funext fun K => ?_)
      rw [Auxiliary214.ofReal_norm_sq, eNorm_eq_nnNorm]
    rw [e3] at e2
    show energy.toReal = (volumeBiasedComplex L β _).re
    rw [hsa, e1, Complex.ofReal_re, e2]
  have hmeas : AEStronglyMeasurable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      (conj (f (cluster ω 0)) * contactOperator L β (contactOperator L β f) (cluster ω 0)))
      (percolationMeasure L β) :=
    Auxiliary265.aestronglyMeasurable_comp_cluster hβ (fun K => (((K.encard : ℝ≥0∞).toReal : ℂ) *
      (conj (f K) * contactOperator L β (contactOperator L β f) K)))
  have hT2int : Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
      (conj (f (cluster ω 0)) * contactOperator L β (contactOperator L β f) (cluster ω 0)))
      (percolationMeasure L β) := by
    refine Integrable.mono' ((Auxiliary49.integrable_root_card hβ).mul_const
      (1 * (flowG L β)⁻¹ * (flowG L β)⁻¹)) hmeas (Filter.Eventually.of_forall fun ω => ?_)
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      RCLike.norm_conj]
    refine mul_le_mul_of_nonneg_left ?_ ENNReal.toReal_nonneg
    calc ‖f (cluster ω 0)‖ * ‖contactOperator L β (contactOperator L β f) (cluster ω 0)‖
        ≤ 1 * (1 * (flowG L β)⁻¹ * (flowG L β)⁻¹) := by
          gcongr
          · exact hfb _
          · exact hb2 _
      _ = 1 * (flowG L β)⁻¹ * (flowG L β)⁻¹ := by ring
  have hmain := h_w θ f (Auxiliary265.isCovariant_fourierMark θ) ⟨1, hfb⟩ 100 (by norm_num)
  obtain ⟨hI, hmid, hre, hbd⟩ := hmain
  have hprod : Integrable product (percolationMeasure L β) := by
    refine (hT2int.sub hI).congr (Filter.Eventually.of_forall fun ω => ?_)
    simp only [Pi.sub_apply, product]
    ring
  have hsplit : clusterInner L β f (fun K => contactOperator L β (contactOperator L β f) K) =
      clusterInner L β f 𝓑 + clusterInner L β f
        (fun A => contactOperator L β (contactOperator L β f) A - 𝓑 A) := by
    unfold clusterInner volumeBiasedComplex
    rw [← add_div, ← integral_add hprod hI]
    congr 2
    funext ω
    simp only [product]
    ring
  -- the middle term
  have hsup : eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1) ⊤ (rootedLaw L β) ≤ 1 := by
    have hfm : f = finLift (fun B : Finset Site => fourierMark θ (B : Set Site)) := by
      funext K
      by_cases hK : K.Finite
      · obtain ⟨A, rfl⟩ : ∃ A : Finset Site, (A : Set Site) = K :=
          ⟨hK.toFinset, hK.coe_toFinset⟩
        rw [finLift_coe]
      · simp only [finLift, hK, dite_false]
        exact fm_inf θ hK
    have hmeasf : Measurable (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1) := by
      rw [hfm]
      exact (Auxiliary52.meas_finLift _).comp measurable_fst
    rw [eLpNorm_exponent_top hmeasf.aestronglyMeasurable]
    simpa using eLpNormEssSup_le_of_ae_bound (μ := rootedLaw L β)
      (f := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1) (C := 1)
      (Filter.Eventually.of_forall fun p => hfb p.1)
  have hS : eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => f p.1) ⊤ (rootedLaw L β) ^
      (2 / (100 : ℝ)) ≤ 1 := ENNReal.rpow_le_one hsup (by norm_num)
  have hphi : volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) = ENNReal.ofReal (phi L β θ) ∧
      0 ≤ phi L β θ := by
    have hfin : volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) ≠ ⊤ := hf2.ne
    have h := Auxiliary49.volumeBiasedReal_eq_toReal hβ (fun A => ‖fourierMark θ A‖ ^ 2)
      (fun K => by positivity)
    have h2 : (fun K => ENNReal.ofReal (‖fourierMark θ K‖ ^ 2)) =
        fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2 := by
      funext K
      rw [Auxiliary214.ofReal_norm_sq, eNorm_eq_nnNorm]
    have h3 : phi L β θ = (volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2)).toReal := by
      rw [← show volumeBiasedReal L β (fun A => ‖fourierMark θ A‖ ^ 2) = phi L β θ from
        fourier_mark_norm hβ θ, h, h2]
    refine ⟨?_, by rw [h3]; exact ENNReal.toReal_nonneg⟩
    rw [h3, ENNReal.ofReal_toReal hfin]
  have hk : (fun A => boundaryOverlapWeight L β A ^ (100 : ℝ)) =
      fun A => boundaryOverlapWeight L β A ^ (100 : ℕ) := by
    funext A
    rw [← ENNReal.rpow_natCast]
    norm_num
  rw [hk, hphi.1] at hbd
  have hN : ENNReal.ofReal (phi L β θ) ^ (1 - 1 / (100 : ℝ)) =
      ENNReal.ofReal (phi L β θ ^ (99 / 100 : ℝ)) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hphi.2 (by norm_num)]
    norm_num
  rw [hN] at hbd
  have hmid2 : (volumeBiased L β fun A => boundaryOverlapWeight L β A * (‖f A‖₊ : ℝ≥0∞) ^ 2) ≤
      volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1/100 : ℝ) *
        ENNReal.ofReal (phi L β θ ^ (99 / 100 : ℝ)) := by
    refine hbd.trans ?_
    calc _ ≤ volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1/100 : ℝ) * 1 *
          ENNReal.ofReal (phi L β θ ^ (99 / 100 : ℝ)) := mul_le_mul' (mul_le_mul' le_rfl hS) le_rfl
      _ = _ := by rw [mul_one]
  have hmt : (volumeBiased L β fun A => boundaryOverlapWeight L β A * (‖f A‖₊ : ℝ≥0∞) ^ 2).toReal ≤
      (volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1/100 : ℝ)).toReal *
        phi L β θ ^ (99 / 100 : ℝ) := by
    have := ENNReal.toReal_mono (ENNReal.mul_ne_top hV.ne ENNReal.ofReal_ne_top) hmid2
    rwa [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg hphi.2 _)] at this
  refine ⟨hprod, hen, ?_⟩
  rw [hE, hsplit, Complex.add_re]
  linarith

end Auxiliary417

end Z6

end
