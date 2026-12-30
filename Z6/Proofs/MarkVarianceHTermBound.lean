module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.FourierMarkNorm
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FourierResidualEstimatesAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.FourierMarkRefinedBoundaryForm
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# The two deletion terms in the Fourier variance evolution

We normalize the residual, estimate the exterior integral before conditioning on the root cluster,
and use pair symmetry for the loss at the other end.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6
namespace Auxiliary906

private abbrev Site := Fin 6 → ℤ
private abbrev Block := Finset Site
private abbrev Pair := Set Site → Set Site → ℝ≥0∞

variable {L : ℕ} {β : ℝ≥0}

private theorem unnormalized_marks (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    let F := fun A : Block => ∑ x ∈ A, mFourier x θ
    let s := fun A : Block => ∑' x : Site, (attachWeight L A x : ℂ) *
      ∑' z : Site, ((twoPointOff L β A x z).toReal : ℂ) * mFourier z θ
    ∀ A : Block, A.Nonempty →
      F A = (A.card : ℂ) * fourierMark θ A ∧
      s A = ((flowG L β * chiReal L β : ℝ) : ℂ) * A.card *
        contactOperator L β (fourierMark θ) A := by
  intro F s
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hG := Auxiliary243.flowG_pos hL hβ
  have hF (B : Block) (hB : B.Nonempty) : F B = (B.card : ℂ) * fourierMark θ B := by
    have hn := Finset.card_pos.mpr hB
    rw [Auxiliary214.fourierMark_coe, Complex.ofReal_natCast, ← mul_assoc,
      mul_inv_cancel₀ (Nat.cast_ne_zero.mpr hn.ne'), one_mul]
  intro A hA
  refine ⟨hF A hA, ?_⟩
  have hn := Finset.card_pos.mpr hA
  have hs : (∫ ω, ∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) * finLift F C
      ∂percolationMeasure L β) = s A := Auxiliary875.attachment_eq_exterior_mark hβ θ A
  rw [← hs, contactOperator, finLift_coe, ← mul_assoc, Complex.ofReal_mul
    (flowG L β * chiReal L β) _, Complex.ofReal_natCast,
    mul_inv_cancel₀ (mul_ne_zero (Complex.ofReal_ne_zero.mpr (mul_pos hG hχ).ne')
      (Nat.cast_ne_zero.mpr hn.ne')), one_mul]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  refine tsum_congr fun C => ?_
  have hf := Auxiliary214.finite_of_mem_clustersOff hω C
  obtain ⟨x, _, hx⟩ := C.2
  have hne : C.val.Nonempty := ⟨x, hx ▸ mem_cluster_self _ _⟩
  obtain ⟨B, hB⟩ := hf.exists_finset_coe
  have hb : B.Nonempty := Finset.coe_nonempty.mp (hB ▸ hne)
  rw [← hB, finLift_coe, hF B hb, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, Complex.ofReal_natCast]
  ring

private theorem residual_normalization (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (F s : Block → ℂ)
    (hm : ∀ A : Block, A.Nonempty →
      F A = (A.card : ℂ) * fourierMark θ A ∧
      s A = ((flowG L β * chiReal L β : ℝ) : ℂ) * A.card *
        contactOperator L β (fourierMark θ) A) :
    let α := rootBracketComplex L β (fun _ A => conj (finLift F A) * finLift s A) /
      (clusterAverageReal L β (finLift fun A => ‖F A‖ ^ 2) : ℂ)
    ∀ A : Block, A.Nonempty → s A - α * F A =
      ((flowG L β * chiReal L β : ℝ) : ℂ) * A.card * markResidual L β θ A := by
  let d : ℂ := ((flowG L β * chiReal L β : ℝ) : ℂ)
  let X := fourierMark θ
  let Y := contactOperator L β X
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have ha : ∀ᵐ ω ∂percolationMeasure L β, ∃ A : Block, A.Nonempty ∧ cluster ω 0 = A := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    obtain ⟨A, he⟩ := (hω 0).exists_finset_coe
    exact ⟨A, Finset.coe_nonempty.mp (he ▸ ⟨0, mem_cluster_self ω 0⟩), he.symm⟩
  have hden : (∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal * ‖X (cluster ω 0)‖ ^ 2
      ∂percolationMeasure L β) = clusterAverageReal L β (finLift fun A => ‖F A‖ ^ 2) := by
    unfold clusterAverageReal
    apply integral_congr_ae
    filter_upwards [ha] with ω hω
    obtain ⟨A, hn, he⟩ := hω
    have hp : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hn).ne'
    rw [he, finLift_coe, (hm A hn).1, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, norm_mul, Complex.norm_natCast]
    dsimp only [X]
    field_simp
  have hnum : rootBracketComplex L β (fun _ A => conj (finLift F A) * finLift s A) =
      d * ∫ ω, (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
        (conj (X (cluster ω 0)) * Y (cluster ω 0)) ∂percolationMeasure L β := by
    rw [rootBracketComplex, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ha] with ω hω
    obtain ⟨A, hn, he⟩ := hω
    have hp : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hn).ne'
    rw [he, finLift_coe, finLift_coe, (hm A hn).1, (hm A hn).2, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast, Complex.ofReal_natCast, map_mul, map_natCast]
    dsimp only [d, X, Y]
    field_simp
  have hphi : phi L β θ = volumeBiasedReal L β (fun A => ‖X A‖ ^ 2) :=
    (fourier_mark_norm hβ θ).symm
  intro α A hn
  have hα : α = d * markRayleigh L β θ := by
    dsimp only [α]
    rw [hnum, markRayleigh, hphi, volumeBiasedReal, hden, volumeBiasedComplex,
      Complex.ofReal_div, div_div_div_cancel_right₀ (Complex.ofReal_ne_zero.mpr hχ.ne'),
      mul_div_assoc]
  rw [hα, (hm A hn).1, (hm A hn).2, markResidual]
  dsimp only [d]
  ring

private noncomputable def row (L : ℕ) (β : ℝ≥0) (f : Pair) (A : Block) :=
  ∫⁻ ω, ∑' C : clustersOff A ω,
    ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C ∂percolationMeasure L β

-- Conditioning works even for a kernel which does not vanish at infinite partners.
private theorem pair_expansion (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Pair) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) =
      ∑' A : Block, percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} *
        row L β f A := by
  classical
  let P : Pair := fun A C =>
    if C.Finite then (C.encard : ℝ≥0∞) * mergeRate L A C * f A C else 0
  have hm (A : Block) : Measurable fun ω => ∑' C : clustersOff A ω, P A C :=
    Auxiliary45.measurable_tsum_clustersOff A (P A) (fun C hC => ite_eq_right hC)
  rw [← Auxiliary45.lintegral_pair_row_eq_rootBracket hβ]
  refine Eq.trans ?_ ((Auxiliary875.exterior_condition hβ P hm).trans ?_)
  · apply lintegral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    refine tsum_congr fun C => ?_
    have hf : C.val.Finite := by
      obtain ⟨x, hx⟩ := C.2.1
      exact hx ▸ hω x
    exact (ite_eq_left hf).symm
  · refine tsum_congr fun A => congrArg (_ * ·) ?_
    unfold row
    apply lintegral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    exact tsum_congr fun C => ite_eq_left (Auxiliary214.finite_of_mem_clustersOff hω C)

private theorem far_swap (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (l : Block → Block → ℝ≥0∞)
    (hl : ∀ A C (z : Site), l (A.image (· + z)) (C.image (· + z)) = l A C) :
    let f : Pair := fun A C => ‖markResidual L β θ C‖ₑ * finLift (fun a => finLift (l a) C) A
    Auxiliary276.Ebr L β f = Auxiliary276.Ebr L β (fun A C => f C A) := by
  intro f
  rw [Auxiliary276.Ebr_eq hβ, Auxiliary276.Ebr_eq hβ]
  apply Auxiliary276.lintegral_Rrow_swap
  · intro z A C
    have hn : markResidual L β θ ((· + z) '' C) = mFourier z θ * markResidual L β θ C := by
      rw [markResidual, Auxiliary417.contactOperator_fourierMark_cov hL hβ, Auxiliary417.isCov_all, markResidual]
      ring
    have hu : ‖mFourier z θ‖ₑ = 1 := by
      simp [← ofReal_norm, mFourier, fourier_apply, norm_prod]
    dsimp only [f]
    rw [hn, eNorm_mul, hu, one_mul, Auxiliary276.finLift2_image l hl]
  · intro A C h
    exact mul_eq_zero_of_right _ (Auxiliary276.finLift2_zero l A C h)

-- Take norms before either integration. Neither series needs an a priori
-- summability estimate for these upper bounds in the extended nonnegative reals.
private theorem exterior_norm (L : ℕ) (β : ℝ≥0) (A : Block)
    (ℓ : Block → Block → ℂ) (u : Block → Block → ℝ≥0∞)
    (hl : ∀ B C, Disjoint B C → ‖ℓ B C‖ ≤ (u B C).toReal) :
    ‖∫ ω, ∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) *
        finLift (fun C => ℓ A C + 2 * ℓ C A) C ∂percolationMeasure L β‖ₑ ≤
      (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * finLift (u A) C
        ∂percolationMeasure L β) +
      2 * ∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * finLift (fun B => u B A) C
        ∂percolationMeasure L β := by
  have hm := Auxiliary45.measurable_tsum_clustersOff A
    (fun C => mergeRate L A C * finLift (u A) C) (by
      intro C hC
      simp [finLift, hC])
  have hu (B C) (h : Disjoint B C) : ‖ℓ B C‖ₑ ≤ u B C := by
    rw [← ofReal_norm]
    exact (ENNReal.ofReal_le_ofReal (hl B C h)).trans ENNReal.ofReal_toReal_le
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top, ← lintegral_add_left hm]
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun ω => ?_)
  dsimp only
  rw [← ENNReal.tsum_mul_left, ← tsum_add]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun C => ?_)
  have hw : ‖((mergeRate L A C).toReal : ℂ)‖ₑ ≤ mergeRate L A C := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  rw [eNorm_mul, mul_left_comm 2, ← mul_add]
  refine mul_le_mul' hw ?_
  by_cases hf : C.val.Finite
  · obtain ⟨B, he⟩ := hf.exists_finset_coe
    have hd : Disjoint B A := Finset.disjoint_coe.mp
      (he ▸ Auxiliary57.clustersOff_disjoint_seed A ω C.property)
    rw [← he, finLift_coe, finLift_coe, finLift_coe]
    refine (eNorm_add_le _ _).trans (add_le_add (hu A B hd.symm) ?_)
    rw [eNorm_mul, show ‖(2 : ℂ)‖ₑ = 2 by norm_num [← ofReal_norm]]
    exact mul_le_mul_right (hu B A hd) _
  · simp [finLift, hf]

private theorem scaled_row (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Pair) (A : Block)
    (d : ℝ≥0∞) (hd : d ≠ ⊤) (n : ℂ) (g : Set Site → ℝ≥0∞)
    (hg : ∀ B : Block, B.Nonempty → ‖n‖ₑ * g B =
      d * ((B.card : ℝ≥0∞) * mergeRate L A B * f A B)) :
    ‖n‖ₑ * (∫⁻ ω, ∑' C : clustersOff A ω, g C ∂percolationMeasure L β) =
      d * row L β f A := by
  unfold row
  rw [← lintegral_const_mul' _ _ (by rw [← ofReal_norm]; exact ENNReal.ofReal_ne_top),
    ← lintegral_const_mul' _ _ hd]
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
  refine tsum_congr fun C => ?_
  obtain ⟨B, he⟩ := (Auxiliary214.finite_of_mem_clustersOff hω C).exists_finset_coe
  obtain ⟨x, _, hx⟩ := C.2
  have hne : C.val.Nonempty := ⟨x, hx ▸ mem_cluster_self _ _⟩
  rw [← he, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
  exact hg B (Finset.coe_nonempty.mp (he ▸ hne))

-- Identify the public pair functional through its site sum.
private theorem bracket_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Pair) :
    rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
        (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) =
      Auxiliary276.Ebr L β f := by
  rw [← Auxiliary45.lintegral_pair_row_eq_rootBracket hβ, Auxiliary276.Ebr_eq hβ]
  refine lintegral_congr fun ω => ?_
  rw [Auxiliary276.Rrow_eq_tsum, Auxiliary45.tsum_cluster_partition_except ω (cluster ω 0)
    (fun C => mergeRate L (cluster ω 0) C * f (cluster ω 0) C)]
  exact tsum_congr fun _ => mul_assoc _ _ _

private theorem normalized_exterior (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {d : ℝ} (hd : 0 < d) (N : Set Site → ℂ) (A : Block)
    (ℓ : Block → Block → ℂ) (u : Block → Block → ℝ≥0∞)
    (hl : ∀ B C, Disjoint B C → ‖ℓ B C‖ ≤ (u B C).toReal)
    (hs : (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * finLift (u A) C
      ∂percolationMeasure L β) =
      ∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C ^ 2 * ((C : Set Site).encard : ℝ≥0∞)
        ∂percolationMeasure L β) :
    let near : Pair := fun A C => ‖N A‖ₑ * (mergeRate L A C / ENNReal.ofReal d)
    let far : Pair := fun A C => ‖N A‖ₑ *
      finLift (fun B => finLift (fun D => u B D / ENNReal.ofReal (d * B.card)) A) C
    ‖N A‖ₑ * ‖∫ ω, ∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) *
        finLift (fun C => ℓ A C + 2 * ℓ C A) C ∂percolationMeasure L β‖ₑ ≤
      ENNReal.ofReal d * (row L β near A + 2 * row L β far A) := by
  intro near far
  let D := ENNReal.ofReal d
  have hn := scaled_row hβ near A D ENNReal.ofReal_ne_top (N A)
    (fun C => mergeRate L A C ^ 2 * (C.encard : ℝ≥0∞)) (by
      intro B _
      rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      dsimp only [near, D]
      rw [div_eq_mul_inv]
      have h := ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hd).ne' ENNReal.ofReal_ne_top
      calc
        _ = ENNReal.ofReal d * (ENNReal.ofReal d)⁻¹ *
            (‖N A‖ₑ * (mergeRate L A B ^ 2 * (B.card : ℝ≥0∞))) := by rw [h, one_mul]
        _ = _ := by ring)
  have hf := scaled_row hβ far A D ENNReal.ofReal_ne_top (N A)
    (fun C => mergeRate L A C * finLift (fun B => u B A) C) (by
      intro B hB
      dsimp only [far, D]
      rw [finLift_coe, finLift_coe, finLift_coe, div_eq_mul_inv]
      have hpos : 0 < d * B.card := mul_pos hd (Nat.cast_pos.mpr (Finset.card_pos.mpr hB))
      have h := ENNReal.mul_inv_cancel (ENNReal.ofReal_pos.mpr hpos).ne' ENNReal.ofReal_ne_top
      calc
        _ = ENNReal.ofReal (d * B.card) * (ENNReal.ofReal (d * B.card))⁻¹ *
            (‖N A‖ₑ * (mergeRate L A B * u B A)) := by rw [h, one_mul]
        _ = _ := by rw [ENNReal.ofReal_mul hd.le, ENNReal.ofReal_natCast]; ring)
  have he := exterior_norm L β A ℓ u hl
  rw [hs] at he
  refine (mul_le_mul_right he ‖N A‖ₑ).trans ?_
  rw [mul_add, hn, mul_left_comm ‖N A‖ₑ, hf]
  dsimp only [D]
  exact le_of_eq (by ring)

private theorem root_estimate (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {d : ℝ} (hd : 0 < d) (n H : Block → ℂ) (N : Set Site → ℂ) (p q : Pair)
    (hn : ∀ A : Block, A.Nonempty → n A = (d : ℂ) * A.card * N A)
    (hr : ∀ A : Block, ‖N A‖ₑ * ‖H A‖ₑ ≤
      ENNReal.ofReal d * (row L β p A + 2 * row L β q A)) :
    ENNReal.ofReal
        (-2 * (rootBracketComplex L β (fun _ A => conj (finLift n A) * finLift H A)).re) ≤
      2 * (ENNReal.ofReal d) ^ 2 * (Auxiliary276.Ebr L β p + 2 * Auxiliary276.Ebr L β q) := by
  let Z := rootBracketComplex L β (fun _ A => conj (finLift n A) * finLift H A)
  have hz : ENNReal.ofReal (-2 * Z.re) ≤ 2 * ‖Z‖ₑ := by
    rw [← ofReal_norm, ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2), neg_mul, ← mul_neg]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      ((neg_le_abs Z.re).trans (Complex.abs_re_le_norm Z)) (by norm_num))
  refine hz.trans ?_
  rw [mul_assoc 2]
  apply mul_le_mul_right
  dsimp only [Z, rootBracketComplex]
  refine (eNorm_integral_le_lintegral_eNorm _).trans ?_
  rw [lintegral_comp_cluster_eq_tsum hβ
    (fun A => ‖conj (finLift n A) * finLift H A / ((A.encard : ℝ≥0∞).toReal : ℂ)‖ₑ),
    ← bracket_eq hβ p, ← bracket_eq hβ q, pair_expansion hβ p, pair_expansion hβ q,
    ← ENNReal.tsum_mul_left, ← tsum_add, ← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  rw [finLift_coe, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, Complex.ofReal_natCast]
  by_cases hA : A.Nonempty
  · have hp : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hA).ne'
    have he : ‖conj (n A) * H A / (A.card : ℂ)‖ₑ = ENNReal.ofReal d * (‖N A‖ₑ * ‖H A‖ₑ) := by
      rw [hn A hA, ← ofReal_norm, norm_div, norm_mul, Complex.norm_conj, norm_mul, norm_mul,
        Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hd.le,
        ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_mul (norm_nonneg _),
        ← ENNReal.ofReal_mul hd.le]
      congr 1
      field_simp
    rw [he]
    refine (mul_le_mul_right (mul_le_mul_right (hr A) _) _).trans ?_
    exact le_of_eq (by ring)
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA]

private theorem rescale {G χ : ℝ} (hG : 0 < G) (hχ : 0 < χ) (p q : ℝ≥0∞) :
    2 * ENNReal.ofReal (G * χ) ^ 2 * (p + 2 * q) =
      ENNReal.ofReal (G ^ 3 * χ ^ 4) *
        (4 * (q / ENNReal.ofReal (G * χ ^ 2)) + 2 * (p / ENNReal.ofReal (G * χ ^ 2))) := by
  have hd := ENNReal.mul_inv_cancel
    (ENNReal.ofReal_pos.mpr (show 0 < G * χ ^ 2 by positivity)).ne' ENNReal.ofReal_ne_top
  have he : ENNReal.ofReal (G ^ 3 * χ ^ 4) =
      ENNReal.ofReal (G * χ) ^ 2 * ENNReal.ofReal (G * χ ^ 2) := by
    rw [← ENNReal.ofReal_pow (by positivity : 0 ≤ G * χ),
      ← ENNReal.ofReal_mul (sq_nonneg _)]
    congr 1
    ring
  rw [he, div_eq_mul_inv, div_eq_mul_inv]
  calc
    _ = 2 * ENNReal.ofReal (G * χ) ^ 2 * (p + 2 * q) *
        (ENNReal.ofReal (G * χ ^ 2) * (ENNReal.ofReal (G * χ ^ 2))⁻¹) := by rw [hd, mul_one]
    _ = _ := by ring

end Auxiliary906

open Auxiliary906

set_option linter.unusedVariables false in
/-- Bound the complex exterior contribution using the same-end deletion identity and the fixed-set
Fourier loss estimate. -/
theorem mark_variance_H_term_bound_of_inputs
    (h_exterior_same_end_deletion_identity : ∀ (L : ℕ) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset (Fin 6 → ℤ)) (m : ℕ) (hm : 1 ≤ m),
      let ℓ := fun C : Finset (Fin 6 → ℤ) => ∑' x,
        ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
      let right := ∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C ^ 2 *
        ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ m ∂percolationMeasure L β
      right < ⊤ ∧
      (∫⁻ ω, ∑' C : clustersOff A ω, mergeRate L A C * finLift ℓ C ∂percolationMeasure L β) =
        right)
    (h_fourier_attachment_fixed_set_derivative : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      let Site := Fin 6 → ℤ
      let F := fun (A : Finset Site) => ∑ x ∈ A, mFourier x θ
      let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
        ∑' x : Site, (attachWeight L A x : ℂ) *
          ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
      let s := fun b A => attach b A A
      let ℓ := fun A C => s β A - attach β A (A ∪ C)
      let T := fun A (f : Finset Site → ℂ) ω =>
        ∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) * finLift f C
      let α := (clusterAverageReal L β (finLift fun A => ‖F A‖ ^ 2) : ℂ)⁻¹ *
        rootBracketComplex L β (fun _ A => conj (finLift F A) * finLift (s β) A)
      let n := fun A => s β A - α * F A
      let μ := percolationMeasure L β
      let a := fun A : Set Site => (A.encard : ℝ≥0∞).toReal
      Integrable (fun ω => finLift (fun A => ‖F A‖ ^ 2) (cluster ω 0) / a (cluster ω 0)) μ ∧
      Integrable (fun ω => (conj (finLift F (cluster ω 0)) * finLift (s β) (cluster ω 0)) /
        (a (cluster ω 0) : ℂ)) μ ∧
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → ∀ A U,
        (∀ x : Site, Summable (fun z : Site => ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ)) ∧
        Summable (fun x : Site => (attachWeight L A x : ℂ) *
          ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ)) ∧
      (∀ A C, Disjoint A C →
        n (A ∪ C) = n A + n C - ℓ A C - ℓ C A ∧
        ‖ℓ A C‖ ≤ (∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)).toReal) ∧
      ∀ A,
        (∀ᵐ ω ∂percolationMeasure L β,
          ∀ f ∈ ({s β, fun C => ℓ C A} : Set (Finset Site → ℂ)),
            Summable (fun C : clustersOff A ω => ((mergeRate L A C).toReal : ℂ) * finLift f C)) ∧
        Integrable (T A (s β)) (percolationMeasure L β) ∧
        Integrable (T A (fun C => ℓ C A)) (percolationMeasure L β) ∧
        HasDerivWithinAt (fun b : ℝ => s b.toNNReal A)
          ((∫ ω, T A (s β) ω ∂percolationMeasure L β) -
            ∫ ω, T A (fun C => ℓ C A) ω ∂percolationMeasure L β) (Set.Ici 0) (β : ℝ))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    let Site := Fin 6 → ℤ
    let F := fun (A : Finset Site) => ∑ x ∈ A, mFourier x θ
    let attach := fun (b : ℝ≥0) (A U : Finset Site) =>
      ∑' x : Site, (attachWeight L A x : ℂ) *
        ∑' z : Site, ((twoPointOff L b U x z).toReal : ℂ) * mFourier z θ
    let s := fun b A => attach b A A
    let α := fun (b : ℝ≥0) =>
      rootBracketComplex L b (fun _ A => conj (finLift F A) * finLift (s b) A) /
        (clusterAverageReal L b (finLift fun A => ‖F A‖ ^ 2) : ℂ)
    let n := fun b A => s b A - α b * F A
    let ℓ := fun A C => s β A - attach β A (A ∪ C)
    let Hterm := fun A ω (C : clustersOff A ω) =>
      ((mergeRate L A C).toReal : ℂ) * finLift (fun C => ℓ A C + 2 * ℓ C A) C
    let H := fun A => ∫ ω, ∑' C : clustersOff A ω, Hterm A ω C ∂percolationMeasure L β
    let N := markResidual L β θ
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ₁ := fun (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A 1 x - offMoment L β (A ∪ C) 1 x)
    let loss := fun A C => finLift (fun A' => finLift (fun C' =>
      ℓ₁ A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A'.card)) C) A
    let far := E (fun A C => ‖N C‖ₑ * loss A C)
    let near := E (fun A C => ‖N A‖ₑ * (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    ENNReal.ofReal
        (-2 * (rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift H A)).re) ≤
      ENNReal.ofReal (flowG L β ^ 3 * chiReal L β ^ 4) * (4 * far + 2 * near) := by
  intro Site F attach s α n ℓ Hterm H N E ℓ₁ loss far near
  have hG := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  let d := flowG L β * chiReal L β
  have hd : 0 < d := mul_pos hG hχ
  have hv : (volumeMoment L β 1).toReal = chiReal L β := by
    rw [volumeMoment_one, chiReal_coe]
  let p : Pair := fun A C => ‖N A‖ₑ * (mergeRate L A C / ENNReal.ofReal d)
  let f : Pair := fun A C => ‖N C‖ₑ * loss A C
  let q : Pair := fun A C => f C A
  have hswap : Auxiliary276.Ebr L β f = Auxiliary276.Ebr L β q :=
    far_swap hL hβ θ
      (fun A C => ℓ₁ A C / ENNReal.ofReal (flowG L β * (volumeMoment L β 1).toReal * A.card))
      (Auxiliary276.loss_image_finset L β 1 _)
  have hn : ∀ A : Finset Site, A.Nonempty → n β A = (d : ℂ) * A.card * N A :=
    residual_normalization hβ θ F (s β) (unnormalized_marks hL hβ θ)
  have hl : ∀ A C, Disjoint A C → ‖ℓ A C‖ ≤ (ℓ₁ A C).toReal :=
    fun A C h => ((h_fourier_attachment_fixed_set_derivative L hL β hβ θ).2.2.2.1 A C h).2
  have hr (A : Finset Site) : ‖N A‖ₑ * ‖H A‖ₑ ≤
      ENNReal.ofReal d * (row L β p A + 2 * row L β q A) := by
    dsimp only [q, f, loss]
    simp only [hv]
    refine normalized_exterior hβ hd N A ℓ ℓ₁ hl ?_
    simpa only [pow_one] using (h_exterior_same_end_deletion_identity L β hβ A 1 le_rfl).2
  refine (root_estimate hβ hd (n β) H N p q hn hr).trans_eq ?_
  rw [← hswap, rescale hG hχ]
  rw [← bracket_eq hβ f, ← bracket_eq hβ p]

end Z6
