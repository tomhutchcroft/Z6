module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FourierResidualEstimatesAux
import Z6.Evolution.FutureFourierMarkTransportAux
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Normalization of the Fourier residual

The finite-cluster factors convert the unnormalized brackets into expectations under the
volume-biased law.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6
namespace Auxiliary908

private abbrev Site := Fin 6 → ℤ
private abbrev Block := Finset Site

variable {L : ℕ} {β : ℝ≥0}

private theorem ae_root_block (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∀ᵐ ω ∂percolationMeasure L β, ∃ A : Block, A.Nonempty ∧ cluster ω 0 = (A : Set Site) := by
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
  obtain ⟨A, hA⟩ := (Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hω)).exists_finset_coe
  exact ⟨A, Finset.coe_nonempty.mp (hA ▸ ⟨0, mem_cluster_self ω 0⟩), hA.symm⟩

private theorem rootBracket_scaled (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (u v : Block → ℂ) (f g : Set Site → ℂ) (c d : ℂ)
    (hu : ∀ A : Block, A.Nonempty → u A = c * A.card * f A)
    (hv : ∀ A : Block, A.Nonempty → v A = d * A.card * g A) :
    rootBracketComplex L β (fun _ A => conj (finLift u A) * finLift v A) =
      (conj c * d * (chiReal L β : ℂ)) *
        volumeBiasedComplex L β (fun _ A => conj (f A) * g A) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  rw [rootBracketComplex, volumeBiasedComplex, mul_assoc, ← mul_div_assoc,
    mul_comm (chiReal L β : ℂ), mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hχ.ne'),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_root_block hβ] with ω hω
  obtain ⟨A, hA, he⟩ := hω
  have hc : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  rw [he, finLift_coe, finLift_coe, hu A hA, hv A hA, Set.encard_coe_eq_coe_finsetCard,
    ENat.toENNReal_coe, ENNReal.toReal_natCast, Complex.ofReal_natCast]
  simp only [map_mul, map_natCast]
  field_simp

private theorem average_sq_scaled (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (u : Block → ℂ) (f : Set Site → ℂ) (c : ℝ)
    (hu : ∀ A : Block, A.Nonempty → u A = (c : ℂ) * A.card * f A) :
    clusterAverageReal L β (finLift fun A => ‖u A‖ ^ 2) =
      c ^ 2 * ∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal * ‖f (cluster ω 0)‖ ^ 2
        ∂percolationMeasure L β := by
  rw [clusterAverageReal, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_root_block hβ] with ω hω
  obtain ⟨A, hA, he⟩ := hω
  have hc : (A.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  rw [he, finLift_coe, hu A hA, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, norm_mul, norm_mul, Complex.norm_real, Complex.norm_natCast,
    mul_pow, mul_pow, Real.norm_eq_abs, sq_abs]
  field_simp

private theorem exterior_scaled (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (u : Block → ℂ) (f : Set Site → ℂ)
    (hu : ∀ A : Block, A.Nonempty → u A = ((flowG L β * chiReal L β : ℝ) : ℂ) * A.card * f A)
    (A : Block) (hA : A.Nonempty)
    (hsum : ∀ᵐ ω ∂percolationMeasure L β, Summable fun C : clustersOff A ω =>
      ((mergeRate L A C).toReal : ℂ) * finLift u C) :
    (∫ ω, ∑' C : clustersOff A ω, ((mergeRate L A C).toReal : ℂ) * finLift u C
      ∂percolationMeasure L β) =
      (((flowG L β * chiReal L β : ℝ) : ℂ) ^ 2 * A.card) * contactOperator L β f A := by
  let d : ℂ := ((flowG L β * chiReal L β : ℝ) : ℂ)
  have hd : d ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_pos (Auxiliary243.flowG_pos hL hβ) (chiReal_pos (by simpa using hβ))).ne'
  have hc : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
  rw [contactOperator, finLift_coe, Complex.ofReal_mul (flowG L β * chiReal L β) _,
    Complex.ofReal_natCast]
  change _ = (d ^ 2 * A.card) * ((d * A.card)⁻¹ * _)
  rw [← mul_assoc, pow_two, mul_assoc d d, mul_inv_cancel_right₀ (mul_ne_zero hd hc),
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ, hsum] with ω hω hsumω
  let term (C : clustersOff A ω) : ℂ :=
    (((C.val.encard : ℝ≥0∞).toReal : ℂ) * ((mergeRate L A C).toReal : ℂ)) * f C
  have hterm (C : clustersOff A ω) :
      ((mergeRate L A C).toReal : ℂ) * finLift u C = d * term C := by
    have hf := Auxiliary214.finite_of_mem_clustersOff hω C
    obtain ⟨B, hB⟩ := hf.exists_finset_coe
    obtain ⟨x, _, hx⟩ := C.2
    have hn : B.Nonempty := Finset.coe_nonempty.mp
      (hB ▸ ⟨x, hx ▸ mem_cluster_self _ _⟩)
    change ((mergeRate L A C.val).toReal : ℂ) * finLift u C.val =
      d * (((C.val.encard : ℝ≥0∞).toReal : ℂ) * ((mergeRate L A C.val).toReal : ℂ) * f C.val)
    rw [← hB, finLift_coe, hu B hn, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, Complex.ofReal_natCast]
    change _ * (d * _ * _) = _
    ring
  simp_rw [hterm] at hsumω ⊢
  exact ((summable_mul_left_iff hd).mp hsumω).tsum_mul_left d

end Auxiliary908

/-- The four consequences of the contact identity: `α = G χ r_k`, `n = G χ |A| N_k`, `⟨|n|²⟩ = G²χ³
A_k`, and the merger bracket of `n` is `G³χ⁴` times `Re (N_k, T_k N_k)`. The proof uses the
rerooting `φ = Ê|X|² = ⟨|F|²⟩/χ` and the summability of the attachment sums below criticality. -/
theorem mark_variance_normalization_of_contact_identity {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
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
    let Tterm := fun A ω (C : clustersOff A ω) =>
      ((mergeRate L A C).toReal : ℂ) * finLift (n β) C
    let Tn := fun A => ∫ ω, ∑' C : clustersOff A ω, Tterm A ω C ∂percolationMeasure L β
    let V := fun b => clusterAverageReal L b (finLift fun A => ‖n b A‖ ^ 2)
    let N := markResidual L β θ
    let G := flowG L β
    let χ := chiReal L β
    (∀ A : Finset Site,
      s β A = ((G * χ * A.card : ℝ) : ℂ) * contactOperator L β (fourierMark θ) (A : Set Site)) →
    α β = ((G * χ : ℝ) : ℂ) * markRayleigh L β θ ∧
    (∀ A : Finset Site, n β A = ((G * χ * A.card : ℝ) : ℂ) * N (A : Set Site)) ∧
    V β = G ^ 2 * χ ^ 3 * (markVariance L β θ).toReal ∧
    (rootBracketComplex L β (fun _ A => conj (finLift (n β) A) * finLift Tn A)).re =
      G ^ 3 * χ ^ 4 *
        (volumeBiasedComplex L β (fun _ A => conj (N A) * contactOperator L β N A)).re := by
  intro Site F attach s α n Tterm Tn V N G χ hs
  let d : ℝ := G * χ
  let X := fourierMark θ
  let Y := contactOperator L β X
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hF (A : Finset Site) : F A = (A.card : ℂ) * X A := by
    by_cases hA : A.Nonempty
    · have hc : (A.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hA.card_pos.ne'
      rw [show X (A : Set Site) = (A.card : ℂ)⁻¹ * F A by
        simpa only [Complex.ofReal_natCast] using Auxiliary214.fourierMark_coe θ A,
        ← mul_assoc, mul_inv_cancel₀ hc, one_mul]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
      simp [F]
  have hs' (A : Finset Site) : s β A = (d : ℂ) * A.card * Y A := by
    rw [hs A, ← show d = G * χ from rfl, Complex.ofReal_mul, Complex.ofReal_natCast]
  have hden : clusterAverageReal L β (finLift fun A => ‖F A‖ ^ 2) = χ * phi L β θ := by
    rw [Auxiliary908.average_sq_scaled hβ F X 1 (fun A _ => by simpa using hF A),
      one_pow, one_mul]
    have hphi : volumeBiasedReal L β (fun A => ‖X A‖ ^ 2) = phi L β θ :=
      fourier_mark_norm hβ θ
    rw [volumeBiasedReal] at hphi
    exact (div_eq_iff hχ.ne').mp hphi |>.trans (mul_comm _ _)
  have hα : α β = (d : ℂ) * markRayleigh L β θ := by
    dsimp only [α]
    rw [Auxiliary908.rootBracket_scaled hβ F (s β) X Y 1 (d : ℂ)
      (fun A _ => by simpa using hF A) (fun A _ => hs' A),
      hden, markRayleigh, Complex.ofReal_mul χ, map_one, one_mul, mul_assoc, mul_div_assoc,
      ← show χ = chiReal L β from rfl, mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr hχ.ne')]
  have hn (A : Finset Site) : n β A = (d : ℂ) * A.card * N A := by
    dsimp only [n]
    rw [hs' A, hα, hF A, show N (A : Set Site) = Y A - markRayleigh L β θ * X A from rfl]
    ring
  refine ⟨hα, fun A => ?_, ?_, ?_⟩
  · change n β A = ((d * A.card : ℝ) : ℂ) * N A
    rw [Complex.ofReal_mul, Complex.ofReal_natCast, hn A]
  · have hV : (markVariance L β θ).toReal =
        (∫ ω, ((cluster ω 0).encard : ℝ≥0∞).toReal * ‖N (cluster ω 0)‖ ^ 2
          ∂percolationMeasure L β) / χ := by
      let R (A : Set Site) : ℝ≥0∞ := (A.encard : ℝ≥0∞) * (‖N A‖₊ : ℝ≥0∞) ^ 2
      have hm := aemeasurable_comp_cluster' hβ R
      have hf : ∀ᵐ ω ∂percolationMeasure L β, R (cluster ω 0) < ⊤ :=
        (ae_encard_cluster_ne_top hβ).mono fun ω hω =>
          ENNReal.mul_lt_top hω.lt_top (ENNReal.pow_lt_top ENNReal.coe_lt_top)
      rw [markVariance, volumeBiased, ENNReal.toReal_div, ← chiReal_coe, ← integral_toReal hm hf]
      simp only [R, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.coe_toReal, coe_nnNorm, χ]
    dsimp only [V]
    rw [Auxiliary908.average_sq_scaled hβ (n β) N d (fun A _ => hn A), hV]
    dsimp only [d]
    field_simp
  · let M : ℝ := (flowG L β)⁻¹ + ‖markRayleigh L β θ‖
    have hd : 0 < d := mul_pos (Auxiliary243.flowG_pos hL hβ) hχ
    have hM : 0 ≤ M := add_nonneg (inv_nonneg.mpr (Auxiliary243.flowG_pos hL hβ).le) (norm_nonneg _)
    have hN (B : Finset Site) : ‖N (B : Set Site)‖ ≤ M := by
      change ‖Y B - markRayleigh L β θ * X B‖ ≤ M
      calc
        _ ≤ ‖Y B‖ + ‖markRayleigh L β θ‖ * ‖X B‖ := by
          simpa only [norm_mul] using norm_sub_le (Y B) (markRayleigh L β θ * X B)
        _ ≤ M := add_le_add (Auxiliary214.norm_contactOperator_fourierMark_le hL hβ θ B)
          (mul_le_of_le_one_right (norm_nonneg _) (Auxiliary2966.norm_fourierMark_le_one θ B B.finite_toSet))
    have hbound (B : Finset Site) (hB : B.Nonempty) :
        ‖n β B‖ₑ ≤ ENNReal.ofReal (d * M) * (B.card : ℝ≥0∞) ^ 2 := by
      have hc : (1 : ℝ) ≤ B.card := by exact_mod_cast hB.card_pos
      rw [← ofReal_norm, hn B, norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hd.le,
        Complex.norm_natCast, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow (Nat.cast_nonneg _),
        ← ENNReal.ofReal_mul (mul_nonneg hd.le hM)]
      apply ENNReal.ofReal_le_ofReal
      calc
        _ ≤ d * (B.card : ℝ) * M := mul_le_mul_of_nonneg_left (hN B) (by positivity)
        _ = (d * M) * (B.card : ℝ) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hd.le hM)
    have hT (A : Finset Site) (hA : A.Nonempty) :
        Tn A = (d : ℂ) ^ 2 * A.card * contactOperator L β N A :=
      Auxiliary908.exterior_scaled hL hβ (n β) N (fun A _ => hn A) A hA
        (Auxiliary875.exterior_row_bound hL hβ A (n β) _ ENNReal.ofReal_ne_top hbound).1
    rw [Auxiliary908.rootBracket_scaled hβ (n β) Tn N (contactOperator L β N)
      (d : ℂ) ((d : ℂ) ^ 2) (fun A _ => hn A) hT]
    simp only [Complex.conj_ofReal, ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    dsimp only [d]
    ring

end Z6
