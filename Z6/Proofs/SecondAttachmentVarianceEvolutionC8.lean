module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FirstSecondAttachRateBounds
import Z6.Foundations.Brackets
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Proofs.MixedContactMassIncrementAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Second attachment variance evolution

Normalize the centred second attachment equation, use self-adjointness at frequency zero, and
apply the linear and quadratic loss bounds.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem secondAttachment_centred_image (L : ℕ) (β : ℝ≥0)
    (A : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :
    centredD2 L β (A.image (· + z)) = centredD2 L β A := by
  have full (B : Finset (Fin 6 → ℤ)) : attachMoment L β B 2 =
      ∑' x, ENNReal.ofReal (attachWeight L B x) * offMoment L β B 2 x := by
    change (∑' x : ↥((B : Set (Fin 6 → ℤ))ᶜ),
      ENNReal.ofReal (attachWeight L B x) * offMoment L β B 2 x) = _
    rw [tsum_subtype ((B : Set (Fin 6 → ℤ))ᶜ)
      (fun x => ENNReal.ofReal (attachWeight L B x) * offMoment L β B 2 x)]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ B
    · simp [hx, offMoment_of_mem L β hx (by decide : (2 : ℕ) ≠ 0)]
    · simp [hx]
  have hm : attachMoment L β (A.image (· + z)) 2 = attachMoment L β A 2 := by
    rw [full (A.image (· + z)), full A,
      ← (Equiv.addRight z).tsum_eq (fun x => ENNReal.ofReal (attachWeight L (A.image (· + z)) x) *
        offMoment L β (A.image (· + z)) 2 x)]
    exact tsum_congr fun x => by
      simp only [Equiv.coe_addRight, Auxiliary276.attachWeight_image, Auxiliary276.offMoment_image]
  simp only [centredD2, attachRate, hm, Finset.card_image_of_injective _ (add_left_injective z)]

private theorem secondAttachment_square_lt_top {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Set (Fin 6 → ℤ) → ℝ) (C : ℝ) (k : ℕ) (hC : 0 ≤ C)
    (hf : ∀ A, |f A| ≤ C * ((A.encard : ℝ≥0∞).toReal) ^ k) :
    volumeBiased L β (fun A => (‖(f A : ℂ)‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
  have hbound (A : Set (Fin 6 → ℤ)) :
      (‖(f A : ℂ)‖₊ : ℝ≥0∞) ≤ ENNReal.ofReal C * (A.encard : ℝ≥0∞) ^ k := by
    have hn : (‖(f A : ℂ)‖₊ : ℝ≥0∞) = ENNReal.ofReal |f A| := by
      rw [← ENNReal.ofReal_toReal ENNReal.coe_ne_top, toReal_coe_nnNorm,
        Complex.norm_real, Real.norm_eq_abs]
    rw [hn]
    refine (ENNReal.ofReal_le_ofReal (hf A)).trans ?_
    rw [ENNReal.ofReal_mul hC, ENNReal.ofReal_pow ENNReal.toReal_nonneg]
    gcongr
    exact ENNReal.ofReal_toReal_le
  unfold volumeBiased
  calc
    _ ≤ (∫⁻ ω, (cluster ω 0).encard *
          (ENNReal.ofReal C * (cluster ω 0).encard ^ k) ^ 2
          ∂percolationMeasure L β) / susceptibility L β := by
      gcongr with ω
      exact pow_le_pow_left' (hbound (cluster ω 0)) 2
    _ < ⊤ := by
      have heq (A : Set (Fin 6 → ℤ)) :
          (A.encard : ℝ≥0∞) * (ENNReal.ofReal C * (A.encard : ℝ≥0∞) ^ k) ^ 2 =
            ENNReal.ofReal C ^ 2 * (A.encard : ℝ≥0∞) ^ (2 * k + 1) := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm 2 k, pow_succ (A.encard : ℝ≥0∞)]
        ac_rfl
      simp_rw [heq]
      rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
      exact ENNReal.div_lt_top (ENNReal.mul_ne_top
        (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) (volumeMoment_lt_top hβ _).ne)
        (ne_of_gt (zero_lt_one.trans_le (one_le_susceptibility L β)))

private theorem secondAttachment_contact_ofReal (L : ℕ) (β : ℝ≥0)
    (f : Set (Fin 6 → ℤ) → ℝ) (A : Set (Fin 6 → ℤ)) :
    contactOperator L β (fun C => (f C : ℂ)) A =
      ((contactOperator L β (fun C => (f C : ℂ)) A).re : ℂ) := by
  by_cases hA : A.Finite
  · obtain ⟨B, rfl⟩ := hA.exists_finset_coe
    rw [contactOperator, finLift_coe]
    simp_rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← Complex.ofReal_tsum,
      integral_complex_ofReal, ← Complex.ofReal_mul, Complex.ofReal_re]
  · simp [contactOperator, finLift, hA]

private theorem secondAttachment_scores
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) :
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Z := normalizedVolume L β
    volumeBiased L β (fun A => (‖(n₂ A : ℂ)‖₊ : ℝ≥0∞) ^ 2) < ⊤ ∧
    volumeBiased L β (fun A => (‖((Z A * n₁ A : ℝ) : ℂ)‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
  intro n₁ n₂ Z
  let d := (flowG L β)⁻¹
  let mean := volumeBiasedReal L β (finLift (attachRate L β 2))
  have hd : 0 ≤ d := inv_nonneg.mpr hG.le
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hn₁ (A : Set (Fin 6 → ℤ)) : |n₁ A| ≤ d + 1 := by
    by_cases hA : A.Finite
    · obtain ⟨B, rfl⟩ := hA.exists_finset_coe
      have h := Auxiliary45.finLift_attachRate_one_bounds hL hβ hG (B : Set (Fin 6 → ℤ))
      rw [finLift_coe] at h
      change |finLift (fun A => attachRate L β 1 A - 1) (B : Set (Fin 6 → ℤ))| ≤ _
      rw [finLift_coe, abs_le]
      constructor <;> dsimp [d] at * <;> linarith [h.1, h.2]
    · simpa [n₁, finLift, hA] using add_nonneg hd zero_le_one
  constructor
  · apply secondAttachment_square_lt_top hβ n₂ (d + |mean|) 0 (add_nonneg hd (abs_nonneg _))
    intro A
    simp only [pow_zero, mul_one]
    by_cases hA : A.Finite
    · obtain ⟨B, rfl⟩ := hA.exists_finset_coe
      have hb : |attachRate L β 2 B| ≤ d := by
        by_cases hB : B.Nonempty
        · have hr := (first_second_attach_rate_bounds_of_inputs cluster_conditioning_indep hL hβ B hB).2
          rw [abs_of_nonneg hr.1]
          exact hr.2
        · rw [Finset.not_nonempty_iff_eq_empty.mp hB]
          simpa [attachRate] using hd
      change |finLift (centredD2 L β) (B : Set (Fin 6 → ℤ))| ≤ _
      rw [finLift_coe, centredD2]
      have h : |attachRate L β 2 B - mean| ≤ |attachRate L β 2 B| + |mean| := by
        simpa only [sub_zero, zero_sub, abs_neg] using abs_sub_le (attachRate L β 2 B) 0 mean
      exact h.trans (add_le_add_left hb _)
    · simpa [n₂, finLift, hA] using add_nonneg hd (abs_nonneg mean)
  · apply secondAttachment_square_lt_top hβ (fun A => Z A * n₁ A)
      ((d + 1) / zetaReal L β) 1 (div_nonneg (add_nonneg hd zero_le_one) hζ.le)
    intro A
    rw [abs_mul]
    change |(A.encard : ℝ≥0∞).toReal / zetaReal L β| * |n₁ A| ≤ _
    rw [abs_div, abs_of_nonneg ENNReal.toReal_nonneg, abs_of_pos hζ, pow_one,
      div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm (d + 1)]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (hn₁ A) ENNReal.toReal_nonneg) hζ.le

set_option linter.unusedVariables false in
/-- Quadratic evolution of the centred second attachment rate, assembled from the stated inputs. -/
theorem second_attachment_variance_evolution_c8_of_inputs
    (h_second_attachment_means_and_variance : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let a := fun A : Finset Site => (A.card : ℝ)
    let S := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => (attachMoment L b A m).toReal
    let c := fun (b : ℝ≥0) (m : ℕ) =>
      clusterAverageReal L b (finLift fun A => a A * S b m A) / chiReal L b
    let e := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => S b m A - c b m * a A
    let br := fun f : Finset Site → ℝ => clusterAverageReal L β (finLift f)
    let G := flowG L β
    let χ := chiReal L β
    let m₂ := (volumeSecondMoment L β).toReal
    c β 1 = G * χ ∧
    c β 2 = G * m₂ * (1 + vRate L β / 3) ∧
    (∀ A : Finset Site, e β 1 A = G * χ * a A * (attachRate L β 1 A - 1)) ∧
    (∀ A : Finset Site, e β 2 A = G * m₂ * a A * centredD2 L β A) ∧
    br (fun A => e β 2 A ^ 2) = G ^ 2 * m₂ ^ 2 * χ * (eta2 L β).toReal)
    (h_second_attachment_cross_brackets_of_residuals : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let a := fun A : Finset Site => (A.card : ℝ)
    let S := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => (attachMoment L b A m).toReal
    let c := fun (b : ℝ≥0) (m : ℕ) =>
      clusterAverageReal L b (finLift fun A => a A * S b m A) / chiReal L b
    let e := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => S b m A - c b m * a A
    let T := fun (A : Finset Site) (f : Finset Site → ℝ) =>
      ∫ ω, ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C ∂percolationMeasure L β
    let br := fun f : Finset Site → ℝ => clusterAverageReal L β (finLift f)
    let G := flowG L β
    let χ := chiReal L β
    let m₂ := (volumeSecondMoment L β).toReal
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
    let Z := normalizedVolume L β
    let cross₁ := fun A => n₂ A * n₁ A
    let quad := fun A => n₂ A * Tn₂ A
    (∀ A : Finset Site, e β 1 A = G * χ * a A * (attachRate L β 1 A - 1)) →
    (∀ A : Finset Site, e β 2 A = G * m₂ * a A * centredD2 L β A) →
    br (fun A => e β 2 A * e β 1 A) = G ^ 2 * m₂ * χ ^ 2 * volumeBiasedReal L β cross₁ ∧
    br (fun A => e β 2 A * T A (e β 2)) = G ^ 3 * m₂ ^ 2 * χ ^ 2 * volumeBiasedReal L β quad ∧
    br (fun A => e β 2 A * T A (fun C => a C * e β 1 C)) =
      G ^ 3 * m₂ ^ 2 * χ ^ 2 * volumeBiasedReal L β
        (fun A => n₂ A * (contactOperator L β (fun C => ((Z C * n₁ C : ℝ) : ℂ)) A).re))
    (h_second_attachment_fixed_set_integrability : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let μ := percolationMeasure L β
    let S := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => (attachMoment L b A m).toReal
    let ℓ := fun (m : ℕ) (A C : Finset Site) =>
      (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)).toReal
    let Tint := fun (A : Finset Site) (f : Finset Site → ℝ) (ω : Bond → Bool) =>
      ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C
    ∀ A : Finset Site,
      attachMoment L β A 1 < ⊤ ∧ attachMoment L β A 2 < ⊤ ∧
      Integrable (Tint A (S β 2)) μ ∧
      Integrable (Tint A (fun C => (C.card : ℝ) * S β 1 C)) μ ∧
      Integrable (Tint A (fun C => ℓ 2 C A + 2 * (C.card : ℝ) * ℓ 1 C A)) μ)
    (h_second_attachment_fixed_set_hasDerivWithinAt : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let μ := percolationMeasure L β
    let S := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => (attachMoment L b A m).toReal
    let ℓ := fun (m : ℕ) (A C : Finset Site) =>
      (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)).toReal
    let Tint := fun (A : Finset Site) (f : Finset Site → ℝ) (ω : Bond → Bool) =>
      ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C
    ∀ A : Finset Site,
      (attachMoment L β A 1 < ⊤ ∧ attachMoment L β A 2 < ⊤ ∧
        Integrable (Tint A (S β 2)) μ ∧
        Integrable (Tint A (fun C => (C.card : ℝ) * S β 1 C)) μ ∧
        Integrable (Tint A (fun C => ℓ 2 C A + 2 * (C.card : ℝ) * ℓ 1 C A)) μ) →
      HasDerivWithinAt (fun b : ℝ => S b.toNNReal 2 A)
        ((∫ ω, Tint A (S β 2) ω ∂μ) +
          2 * (∫ ω, Tint A (fun C => (C.card : ℝ) * S β 1 C) ω ∂μ) -
          ∫ ω, Tint A (fun C => ℓ 2 C A + 2 * (C.card : ℝ) * ℓ 1 C A) ω ∂μ)
        (Set.Ici 0) (β : ℝ))
    (h_second_attachment_centering_and_square_loss : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let a := fun A : Finset Site => (A.card : ℝ)
    let S := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => (attachMoment L b A m).toReal
    let c := fun (b : ℝ≥0) (m : ℕ) =>
      clusterAverageReal L b (finLift fun A => a A * S b m A) / chiReal L b
    let e := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => S b m A - c b m * a A
    let ℓ := fun (m : ℕ) (A C : Finset Site) =>
      (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)).toReal
    let Y₂ := rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
        finLift (fun A' => finLift (fun C' => ENNReal.ofReal ((ℓ 2 A' C' + ℓ 2 C' A') ^ 2)) C) A)
    let br := fun f : Finset Site → ℝ => clusterAverageReal L β (finLift f)
    br (fun A => e β 2 A * a A) = 0 ∧ Y₂ < ⊤)
    (h_second_attachment_unnormalized_derivative_of_centering : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let a := fun A : Finset Site => (A.card : ℝ)
    let S := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => (attachMoment L b A m).toReal
    let c := fun (b : ℝ≥0) (m : ℕ) =>
      clusterAverageReal L b (finLift fun A => a A * S b m A) / chiReal L b
    let e := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => S b m A - c b m * a A
    let ℓ := fun (m : ℕ) (A C : Finset Site) =>
      (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)).toReal
    let T := fun (A : Finset Site) (f : Finset Site → ℝ) =>
      ∫ ω, ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C ∂percolationMeasure L β
    let H₂ := fun A => T A (fun C => ℓ 2 A C + 2 * ℓ 2 C A + 2 * (C.card : ℝ) * ℓ 1 C A)
    let Y₂ := rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
        finLift (fun A' => finLift (fun C' => ENNReal.ofReal ((ℓ 2 A' C' + ℓ 2 C' A') ^ 2)) C) A)
    let E2 := fun b => clusterAverageReal L b (finLift fun A => e b 2 A ^ 2)
    let br := fun f : Finset Site → ℝ => clusterAverageReal L β (finLift f)
    let μ := percolationMeasure L β
    let Tint := fun (A : Finset Site) (f : Finset Site → ℝ) (ω : Bond → Bool) =>
      ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C
    br (fun A => e β 2 A * a A) = 0 →
    Y₂ < ⊤ →
    (∀ A : Finset Site,
      attachMoment L β A 1 < ⊤ ∧ attachMoment L β A 2 < ⊤ ∧
      Integrable (Tint A (S β 2)) μ ∧
      Integrable (Tint A (fun C => (C.card : ℝ) * S β 1 C)) μ ∧
      Integrable (Tint A (fun C => ℓ 2 C A + 2 * (C.card : ℝ) * ℓ 1 C A)) μ ∧
      HasDerivWithinAt (fun b : ℝ => S b.toNNReal 2 A)
        ((∫ ω, Tint A (S β 2) ω ∂μ) +
          2 * (∫ ω, Tint A (fun C => (C.card : ℝ) * S β 1 C) ω ∂μ) -
          ∫ ω, Tint A (fun C => ℓ 2 C A + 2 * (C.card : ℝ) * ℓ 1 C A) ω ∂μ)
        (Set.Ici 0) (β : ℝ)) →
    HasDerivWithinAt (fun b : ℝ => E2 b.toNNReal)
      (4 * c β 1 * E2 β + 3 * br (fun A => e β 2 A * T A (e β 2)) +
        2 * c β 2 * br (fun A => e β 2 A * e β 1 A) +
        4 * br (fun A => e β 2 A * T A (fun C => a C * e β 1 C)) -
        2 * br (fun A => e β 2 A * H₂ A) + Y₂.toReal / 2)
      (Set.Ici 0) (β : ℝ))
    (h_second_attachment_time_derivative_of_unnormalized : ∀ (L : ℕ) (β : ℝ≥0)
    (E2 : ℝ → ℝ) (E2' : ℝ)
    (hE : HasDerivWithinAt E2 E2' (Set.Ici 0) (β : ℝ))
    (hEeq : ∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ),
      E2 b = flowG L b ^ 2 * (volumeSecondMoment L b.toNNReal).toReal ^ 2 * chiReal L b *
        (eta2 L b.toNNReal).toReal)
    (hG : DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) (β : ℝ))
    (hχ : DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) (β : ℝ))
    (hm : DifferentiableWithinAt ℝ (fun b : ℝ => (volumeSecondMoment L b.toNNReal).toReal)
      (Set.Ici 0) (β : ℝ))
    (hG0 : 0 < flowG L β) (hχ0 : 0 < chiReal L β) (hm0 : 0 < (volumeSecondMoment L β).toReal),
    let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
    timeDeriv L eta β + (7 + 2 * gRate L β + 2 * vRate L β) * eta β =
      E2' / (flowG L β ^ 3 * (volumeSecondMoment L β).toReal ^ 2 * chiReal L β ^ 2))
    (h_second_attachment_H_term_bound : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let a := fun A : Finset Site => (A.card : ℝ)
    let S := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => (attachMoment L b A m).toReal
    let c := fun (b : ℝ≥0) (m : ℕ) =>
      clusterAverageReal L b (finLift fun A => a A * S b m A) / chiReal L b
    let e := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => S b m A - c b m * a A
    let ℓ := fun (m : ℕ) (A C : Finset Site) =>
      (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)).toReal
    let T := fun (A : Finset Site) (f : Finset Site → ℝ) =>
      ∫ ω, ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C ∂percolationMeasure L β
    let H₂ := fun A => T A (fun C => ℓ 2 A C + 2 * ℓ 2 C A + 2 * (C.card : ℝ) * ℓ 1 C A)
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Z := normalizedVolume L β
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ' := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ' m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    ENNReal.ofReal (-2 * clusterAverageReal L β (finLift fun A => e β 2 A * H₂ A)) ≤
      ENNReal.ofReal (flowG L β ^ 3 * (volumeSecondMoment L β).toReal ^ 2 * chiReal L β ^ 2) *
        (2 * near + 4 * far + 4 * far₁))
    (h_second_attachment_Y_term_bound : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let ℓ := fun (m : ℕ) (A C : Finset Site) =>
      (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)).toReal
    let Y₂ := rootBracket L β (fun ω A =>
      ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
        finLift (fun A' => finLift (fun C' => ENNReal.ofReal ((ℓ 2 A' C' + ℓ 2 C' A') ^ 2)) C) A)
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ' := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ' m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
    Y₂ ≤ ENNReal.ofReal (flowG L β ^ 3 * (volumeSecondMoment L β).toReal ^ 2 * chiReal L β ^ 2) *
      (4 * sq))
    (h_contactOperator_self_adjoint : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f g : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + x) '' A) = mFourier x θ * f A)
    (hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), g ((· + x) '' A) = mFourier x θ * g A)
    (hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
    (hg2 : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤),
    volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
        volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) * g K) ∧
    volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
      ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹ *
        rootBracketComplex L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (((A.encard : ℝ≥0∞).toReal : ℂ) *
                ((((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ)) *
                ((mergeRate L A B).toReal : ℂ)) *
              (conj (f A) * g B)))
    (h_g_forcing_identity : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    DifferentiableWithinAt ℝ (flowG L) (Set.Ici 0) β ∧
    lossP L β < ⊤ ∧ eta1 L β < ⊤ ∧
    Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
    gRate L β = 2 * (eta1 L β).toReal -
      ((lossP L β).toReal + 2 * lossQ L β) / (flowG L β ^ 2 * chiReal L β ^ 3))
    (h_volume_forcing_identity : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
    DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
    lossP2 L β < ⊤ ∧
    Integrable (fun ω => finLift (fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 +
        boundaryDeficit L β A 1 2) (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) ∧
    derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
        2 / 3 * vRate L β ^ 2 =
      6 * secondBiasedVar L β (attachRate L β 1) +
        6 * vbCov L β (attachRate L β 1) (attachRate L β 2) -
        (3 * (lossP2 L β).toReal +
            6 * clusterAverageReal L β (finLift fun A => (A.card : ℝ) *
              boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2)) /
          (flowG L β ^ 2 * chiReal L β ^ 3 * zetaReal L β))
    (h_second_attachment_variance_evolution_c3 : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
    let Z := normalizedVolume L β
    let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
    let cross₁ := fun A => n₂ A * n₁ A
    let quad := fun A => n₂ A * Tn₂ A
    let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
    near < ⊤)
    (h_second_attachment_variance_evolution_c4 : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
    let Z := normalizedVolume L β
    let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
    let cross₁ := fun A => n₂ A * n₁ A
    let quad := fun A => n₂ A * Tn₂ A
    let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
    far < ⊤)
    (h_second_attachment_variance_evolution_c5 : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
    let Z := normalizedVolume L β
    let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
    let cross₁ := fun A => n₂ A * n₁ A
    let quad := fun A => n₂ A * Tn₂ A
    let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
    far₁ < ⊤)
    (h_second_attachment_variance_evolution_c6 : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let Site := Fin 6 → ℤ
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
    let Z := normalizedVolume L β
    let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
    let cross₁ := fun A => n₂ A * n₁ A
    let quad := fun A => n₂ A * Tn₂ A
    let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
    sq < ⊤)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let n₁ := finLift (fun A => attachRate L β 1 A - 1)
    let n₂ := finLift (centredD2 L β)
    let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
    let Z := normalizedVolume L β
    let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
    let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
    let ℓ := fun m (A C : Finset Site) =>
      ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
      ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
    let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
      (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
    let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
    let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
    let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
    let cross₁ := fun A => n₂ A * n₁ A
    let quad := fun A => n₂ A * Tn₂ A
    let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
    timeDeriv L eta β + (3 + 2 * gRate L β + 2 * vRate L β) * eta β ≤
      2 * (1 + vRate L β / 3) * volumeBiasedReal L β cross₁ +
        3 * volumeBiasedReal L β quad + 4 * volumeBiasedReal L β cross₂ +
        2 * near.toReal + 4 * far.toReal + 4 * far₁.toReal + 2 * sq.toReal := by
  intro Site n₁ n₂ Tn₂ Z eta E ℓ loss near far far₁ sq cross₁ quad cross₂
  have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hG := Auxiliary243.flowG_pos hL hβ
  have hχ := chiReal_pos hβr
  have hm : 0 < (volumeSecondMoment L β).toReal := by
    rw [volumeSecondMoment_toReal_eq hβ]
    exact mul_pos hχ (zero_lt_one.trans_le (one_le_zetaReal hβr))
  have hχ' : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) (β : ℝ) := by
    apply differentiableWithinAt_of_derivWithin_ne_zero
    intro h
    simp [flowG, h] at hG
  have hm' := (h_volume_forcing_identity L hL β hβ).1.self_of_nhdsWithin
    (show (β : ℝ) ∈ Ici 0 from β.coe_nonneg)

  have hmeans := h_second_attachment_means_and_variance L hL β hβ
  have hcross := h_second_attachment_cross_brackets_of_residuals L hL β hβ
    hmeans.2.2.1 hmeans.2.2.2.1
  have hcenter := h_second_attachment_centering_and_square_loss L hL β hβ
  have hint := h_second_attachment_fixed_set_integrability L hL β hβ
  have hfixed := h_second_attachment_fixed_set_hasDerivWithinAt L hL β hβ
  have hdiff := h_second_attachment_unnormalized_derivative_of_centering L hL β hβ
    hcenter.1 hcenter.2 (fun A =>
      let hA := hint A
      ⟨hA.1, hA.2.1, hA.2.2.1, hA.2.2.2.1, hA.2.2.2.2, hfixed A hA⟩)
  have htime := h_second_attachment_time_derivative_of_unnormalized L β _ _ hdiff (by
    have hnear : ∀ᶠ b : ℝ in 𝓝[Ici 0] (β : ℝ),
        (b.toNNReal : ℝ≥0∞) < criticalIntensity L :=
      mem_nhdsWithin_of_mem_nhds ((isOpen_lt (ENNReal.continuous_coe.comp continuous_real_toNNReal)
        continuous_const).mem_nhds (by simpa using hβ))
    filter_upwards [hnear, self_mem_nhdsWithin] with b hb hb0
    have heq := (h_second_attachment_means_and_variance L hL b.toNNReal hb).2.2.2.2
    simpa only [Real.coe_toNNReal b (show 0 ≤ b from hb0)] using heq)
    (h_g_forcing_identity L hL β hβ).1 hχ' hm' hG hχ hm

  let f : Set Site → ℂ := fun A => (n₂ A : ℂ)
  let g : Set Site → ℂ := fun A => ((Z A * n₁ A : ℝ) : ℂ)
  have hf (x : Site) (A : Set Site) :
      f ((· + x) '' A) = mFourier x (0 : UnitAddTorus (Fin 6)) * f A := by
    have ht := Auxiliary149.finLift_translate (centredD2 L β)
      (secondAttachment_centred_image L β) x A
    simpa [f, n₂, mFourier] using congrArg Complex.ofReal ht
  have hg (x : Site) (A : Set Site) :
      g ((· + x) '' A) = mFourier x (0 : UnitAddTorus (Fin 6)) * g A := by
    have hn : n₁ ((· + x) '' A) = n₁ A :=
      Auxiliary149.finLift_translate (fun B => attachRate L β 1 B - 1)
        (fun B z => by rw [Auxiliary149.attach_one_shift]) x A
    have hZ : Z ((· + x) '' A) = Z A := by
      change (↑(((· + x) '' A).encard) : ℝ≥0∞).toReal / zetaReal L β = _
      rw [(add_left_injective x).encard_image A]
      rfl
    have hphase : mFourier x (0 : UnitAddTorus (Fin 6)) = 1 := by simp [mFourier]
    rw [hphase, one_mul]
    change ((Z ((· + x) '' A) * n₁ ((· + x) '' A) : ℝ) : ℂ) = _
    rw [hZ, hn]
  obtain ⟨hf2, hg2⟩ := secondAttachment_scores hL hβ hG
  have hadj := (h_contactOperator_self_adjoint L hL β hβ 0 f g hf hg hf2 hg2).1
  have hswap : volumeBiasedReal L β (fun A => n₂ A * (contactOperator L β g A).re) =
      volumeBiasedReal L β cross₂ := by
    have he₁ : (fun (_ : Bond → Bool) A => conj (f A) * contactOperator L β g A) =
        fun _ A => ((n₂ A * (contactOperator L β g A).re : ℝ) : ℂ) := by
      funext ω A
      rw [show conj (f A) = (n₂ A : ℂ) by simp [f], Complex.ofReal_mul]
      exact congrArg ((n₂ A : ℂ) * ·) (secondAttachment_contact_ofReal L β _ A)
    have he₂ : (fun (_ : Bond → Bool) A => conj (contactOperator L β f A) * g A) =
        fun _ A => ((cross₂ A : ℝ) : ℂ) := by
      funext ω A
      change conj (contactOperator L β f A) * g A = ((Tn₂ A * (Z A * n₁ A) : ℝ) : ℂ)
      rw [show conj (contactOperator L β f A) = (Tn₂ A : ℂ) by
        change conj (contactOperator L β f A) = ((contactOperator L β f A).re : ℂ)
        calc
          _ = conj ((contactOperator L β f A).re : ℂ) :=
            congrArg conj (secondAttachment_contact_ofReal L β (fun C => n₂ C) A)
          _ = _ := Complex.conj_ofReal _]
      exact (Complex.ofReal_mul _ _).symm
    rw [he₁, he₂, volumeBiasedComplex_ofReal, volumeBiasedComplex_ofReal] at hadj
    exact Complex.ofReal_injective hadj

  let D := flowG L β ^ 3 * (volumeSecondMoment L β).toReal ^ 2 * chiReal L β ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hnear : near ≠ ⊤ := (h_second_attachment_variance_evolution_c3 L hL β hβ).ne
  have hfar : far ≠ ⊤ := (h_second_attachment_variance_evolution_c4 L hL β hβ).ne
  have hfar₁ : far₁ ≠ ⊤ := (h_second_attachment_variance_evolution_c5 L hL β hβ).ne
  have hsq : sq ≠ ⊤ := (h_second_attachment_variance_evolution_c6 L hL β hβ).ne
  have hH := h_second_attachment_H_term_bound L hL β hβ
  have hY := h_second_attachment_Y_term_bound L hL β hβ
  dsimp only at hH hY
  let a := fun A : Finset Site => (A.card : ℝ)
  let S := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => (attachMoment L b A m).toReal
  let c := fun (b : ℝ≥0) (m : ℕ) =>
    clusterAverageReal L b (finLift fun A => a A * S b m A) / chiReal L b
  let e := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => S b m A - c b m * a A
  let T := fun (A : Finset Site) (f : Finset Site → ℝ) =>
    ∫ ω, ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C ∂percolationMeasure L β
  let H₂ := fun A => T A (fun C => (ℓ 2 A C).toReal + 2 * (ℓ 2 C A).toReal +
    2 * a C * (ℓ 1 C A).toReal)
  let H := -2 * clusterAverageReal L β (finLift fun A => e β 2 A * H₂ A)
  let Y := rootBracket L β (fun ω A =>
    ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A}, mergeRate L A C *
      finLift (fun A' => finLift (fun C' => ENNReal.ofReal (((ℓ 2 A' C').toReal +
        (ℓ 2 C' A').toReal) ^ 2)) C) A)
  change ENNReal.ofReal H ≤ ENNReal.ofReal D * (2 * near + 4 * far + 4 * far₁) at hH
  change Y ≤ ENNReal.ofReal D * (4 * sq) at hY
  have hH' : H / D ≤ 2 * near.toReal + 4 * far.toReal + 4 * far₁.toReal := by
    apply (div_le_iff₀ hD).2
    have h₂n : (2 * near : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hnear
    have h₄f : (4 * far : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hfar
    have h₄f₁ : (4 * far₁ : ℝ≥0∞) ≠ ⊤ := ENNReal.mul_ne_top (by norm_num) hfar₁
    have hsum := ENNReal.add_ne_top.mpr ⟨ENNReal.add_ne_top.mpr ⟨h₂n, h₄f⟩, h₄f₁⟩
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hsum) hH
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le,
      ENNReal.toReal_add (ENNReal.add_ne_top.mpr ⟨h₂n, h₄f⟩) h₄f₁,
      ENNReal.toReal_add h₂n h₄f, ENNReal.toReal_ofReal'] at h
    norm_num at h
    simpa [mul_comm D] using h.1
  have hY' : Y.toReal / 2 / D ≤ 2 * sq.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (ENNReal.mul_ne_top (by norm_num) hsq)) hY
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hD.le, ENNReal.toReal_mul] at h
    norm_num at h
    apply (div_le_iff₀ hD).2
    apply (div_le_iff₀ (by norm_num : (0 : ℝ) < 2)).2
    calc
      Y.toReal ≤ D * (4 * sq.toReal) := h
      _ = 2 * sq.toReal * D * 2 := by ring

  let v := vRate L β
  let χ := chiReal L β
  let G := flowG L β
  let m := (volumeSecondMoment L β).toReal
  let B₁ := volumeBiasedReal L β cross₁
  let B₂ := volumeBiasedReal L β quad
  let B₃ := volumeBiasedReal L β cross₂
  let br := fun f : Finset Site → ℝ => clusterAverageReal L β (finLift f)
  dsimp only at htime
  rw [sub_eq_add_neg, ← neg_mul] at htime
  change timeDeriv L eta β + (7 + 2 * gRate L β + 2 * v) * eta β =
    (4 * c β 1 * br (fun A => e β 2 A ^ 2) + 3 * br (fun A => e β 2 A * T A (e β 2)) +
      2 * c β 2 * br (fun A => e β 2 A * e β 1 A) +
      4 * br (fun A => e β 2 A * T A (fun C => a C * e β 1 C)) +
      H + Y.toReal / 2) / D at htime
  change br (fun A => e β 2 A * e β 1 A) = G ^ 2 * m * χ ^ 2 * B₁ ∧
    br (fun A => e β 2 A * T A (e β 2)) = D * B₂ ∧
    br (fun A => e β 2 A * T A (fun C => a C * e β 1 C)) =
      D * volumeBiasedReal L β (fun A => n₂ A * (contactOperator L β g A).re) at hcross
  have hc₁ : c β 1 = G * χ := hmeans.1
  have hc₂ : c β 2 = G * m * (1 + v / 3) := hmeans.2.1
  have hvar : br (fun A => e β 2 A ^ 2) = G ^ 2 * m ^ 2 * χ * eta β := by
    simpa only [eta, Real.toNNReal_coe] using hmeans.2.2.2.2
  rw [hcross.1, hcross.2.1, hcross.2.2, hswap, hvar, hc₁, hc₂] at htime
  have hnormalize :
      (4 * (G * χ) * (G ^ 2 * m ^ 2 * χ * eta β) + 3 * (D * B₂) +
        2 * (G * m * (1 + v / 3)) * (G ^ 2 * m * χ ^ 2 * B₁) +
        4 * (D * B₃) + H + Y.toReal / 2) / D =
      4 * eta β + 3 * B₂ + 2 * (1 + v / 3) * B₁ + 4 * B₃ + H / D + Y.toReal / 2 / D := by
    field_simp [hD.ne']
    have hscale : D = G ^ 3 * m ^ 2 * χ ^ 2 := rfl
    rw [hscale]
    ring
  rw [hnormalize] at htime
  change timeDeriv L eta β + (3 + 2 * gRate L β + 2 * v) * eta β ≤
    2 * (1 + v / 3) * B₁ + 3 * B₂ + 4 * B₃ +
      2 * near.toReal + 4 * far.toReal + 4 * far₁.toReal + 2 * sq.toReal
  linarith only [htime, hH', hY']

end Z6
