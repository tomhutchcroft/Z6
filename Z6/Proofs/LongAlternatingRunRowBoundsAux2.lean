module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.LongAlternatingRunRowBoundsAux
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CoarseOperatorStopsStrictAux
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux

/-!
# Frequency domination of the alternating block

The block at any frequency is dominated in operator norm by the block at zero frequency, since its
kernel is dominated entrywise by the positive zero-frequency kernel.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2974
namespace LongAlternatingRunRowBounds

open Auxiliary1208 (Site Shape prob prob_total prob_ne_top)
open Auxiliary386
open scoped lp

noncomputable section

variable {L : ℕ} {β : ℝ≥0}

private theorem block_terms_summable (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) (x : H Shape)
    (A : Shape) :
    Summable fun C => sqrtWeight L b A * Auxiliary77.kernel L b θ A C * sqrtWeight L b C * x C := by
  refine (lp.summable_inner (rowVec hL (pt b θ) A) x).congr fun C => ?_
  simp only [RCLike.inner_apply, Complex.conj_conj, rowVec, coord, pt]
  ring

private theorem block_pointwise_dom (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) (x y : H Shape)
    (hy : ∀ S, y S = ((‖x S‖ : ℝ) : ℂ)) (A : Shape) :
    ‖blockOp hL (pt b θ) x A‖ ≤ ‖blockOp hL (pt b 0) y A‖ := by
  rw [block_apply, block_apply]
  refine (abs_sum (block_terms_summable hL b θ x A) (block_terms_summable hL b 0 y A)
    fun C => ?_).1
  have hk := kernel_dom b θ A C
  rw [hy C]
  constructor
  · simp only [norm_mul, Complex.norm_real, norm_norm]
    gcongr
    exact hk.1
  · have hs : ∀ D : Shape, ((‖sqrtWeight L b D‖ : ℝ) : ℂ) = sqrtWeight L b D := fun D => by
      simp only [sqrtWeight]
      rw [Complex.norm_of_nonneg (Real.sqrt_nonneg _)]
    have e1 : ‖sqrtWeight L b A * Auxiliary77.kernel L b 0 A C * sqrtWeight L b C *
        ((‖x C‖ : ℝ) : ℂ)‖ = ‖sqrtWeight L b A‖ * ‖Auxiliary77.kernel L b 0 A C‖ *
        ‖sqrtWeight L b C‖ * ‖x C‖ := by
      simp only [norm_mul, Complex.norm_real, norm_norm]
    rw [e1]
    push_cast
    rw [hs, hs, hk.2]

private theorem block_norm_dom (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) :
    ‖blockOp hL (pt b θ)‖ ≤ ‖blockOp hL (pt b 0)‖ := by
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun x => ?_
  let y : H Shape := ⟨fun S => ((‖x S‖ : ℝ) : ℂ), lp_two_mk _
    (by simpa only [Complex.norm_real, norm_norm] using (lp_two_sum x).summable)⟩
  have hy : ∀ S, y S = ((‖x S‖ : ℝ) : ℂ) := fun _ => rfl
  have hyn : ‖y‖ = ‖x‖ := by
    have h1 := lp_two_sum y
    have h2 := lp_two_sum x
    have h3 : ∀ S, ‖y S‖ ^ 2 = ‖x S‖ ^ 2 := fun S => by
      rw [hy, Complex.norm_real, norm_norm]
    simp_rw [h3] at h1
    exact (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).mp (h1.unique h2)
  have hsq : ‖blockOp hL (pt b θ) x‖ ^ 2 ≤ ‖blockOp hL (pt b 0) y‖ ^ 2 :=
    hasSum_le (fun A => pow_le_pow_left₀ (norm_nonneg _) (block_pointwise_dom hL b θ x y hy A) 2)
      (lp_two_sum _) (lp_two_sum _)
  calc
    _ ≤ ‖blockOp hL (pt b 0) y‖ := (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _)
      two_ne_zero).mp hsq
    _ ≤ ‖blockOp hL (pt b 0)‖ * ‖y‖ := (blockOp hL (pt b 0)).le_opNorm y
    _ = _ := by rw [hyn]

private theorem op_le_of_error (hL : 1 ≤ L) (b : PosSub L) {e : ℝ} (he : 0 ≤ e)
    (hp : F22.operatorProfileError L b 0 ≤ ENNReal.ofReal e) (θ : Freq) :
    op L b θ ≤ ENNReal.ofReal (1 + e) := by
  rw [op_eq hL, ← ofReal_norm]
  refine ENNReal.ofReal_le_ofReal ((block_norm_dom hL b θ).trans ?_)
  have h := from_error hL b he hp
  refine (norm_le_norm_sub_add (blockOp hL (pt b 0)) (projOp hL (pt b 0))).trans ?_
  rw [show ‖projOp hL (pt b 0)‖ = 1 by simp [projOp, uVec_norm], add_comm]
  exact add_le_add le_rfl h

private theorem integral_of_352 (hL : 1 ≤ L) (b : PosSub L) {e D : ℝ} (he : 0 ≤ e)
    (hp : F22.operatorProfileError L b 0 ≤ ENNReal.ofReal e) (q : ℕ) (hq : 352 ≤ q)
    (hint : (∫⁻ θ, op L b θ ^ 352 ∂nuMeasure L b) ≤ ENNReal.ofReal D) :
    (∫⁻ θ, op L b θ ^ q ∂nuMeasure L b) ≤ ENNReal.ofReal ((1 + e) ^ (q - 352) * D) := by
  have hle : ∀ θ, op L b θ ^ q ≤ ENNReal.ofReal (1 + e) ^ (q - 352) * op L b θ ^ 352 := by
    intro θ
    rw [show q = (q - 352) + 352 by omega, pow_add, show q - 352 + 352 - 352 = q - 352 by omega]
    exact mul_le_mul_left (pow_le_pow_left' (op_le_of_error hL b he hp θ) _) _
  calc
    _ ≤ ∫⁻ θ, ENNReal.ofReal (1 + e) ^ (q - 352) * op L b θ ^ 352 ∂nuMeasure L b :=
      lintegral_mono hle
    _ = ENNReal.ofReal (1 + e) ^ (q - 352) * ∫⁻ θ, op L b θ ^ 352 ∂nuMeasure L b :=
      lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)
    _ ≤ ENNReal.ofReal (1 + e) ^ (q - 352) * ENNReal.ofReal D := mul_le_mul_right hint _
    _ = _ := by
      rw [← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity)]

private noncomputable def residualMass (L : ℕ) (β : ℝ≥0) (C : Shape) : ℂ :=
  contactOperator L β (contactOperator L β (fun _ => 1)) C.1 - block L β (fun _ => 1) C.1

private theorem residual_sum {ι : Type*} {F : ι → ℂ} (hf : Summable F)
    (hp : ∀ i, (F i).im = 0 ∧ 0 ≤ (F i).re) :
    (∑' i, F i).im = 0 ∧ 0 ≤ (∑' i, F i).re ∧
      ‖∑' i, F i‖ₑ = ∑' i, ENNReal.ofReal (F i).re := by
  have hi : (∑' i, F i).im = 0 := by
    simp [Complex.im_tsum hf, fun i => (hp i).1]
  have hre : 0 ≤ (∑' i, F i).re := by
    rw [Complex.re_tsum hf]
    exact tsum_nonneg (fun i => (hp i).2)
  refine ⟨hi, hre, ?_⟩
  have heq : ((∑' i, F i).re : ℂ) = ∑' i, F i := Complex.ext (by simp) (by simpa using hi.symm)
  have hfr : Summable (fun i => (F i).re) := RCLike.reCLM.summable hf
  conv_lhs => rw [← ofReal_norm, ← heq, Complex.norm_real, Real.norm_of_nonneg hre,
    Complex.re_tsum hf, ENNReal.ofReal_tsum_of_nonneg (fun i => (hp i).2) hfr]

set_option linter.unusedVariables false in
private theorem kernel_input (S : ℕ → ℝ → Prop)
    (h : ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, S L T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let G := flowG L β
        let normal := fun (A C : Sh) => G ^ 2 * chiReal L β * A.val.card * C.val.card
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ) (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β (fun _ E _ _ => f E) A.val (z +ᵥ C.val) / (normal A C : ℂ)
        let B₀ := fun A C => ∑' z, term 0 (fun _ => 1) A C z
        let residualTerm := fun (θ : UnitAddTorus (Fin 6)) (f : Set (Fin 6 → ℤ) → ℂ)
            (A C : Sh) (p : (Fin 6 → ℤ) × Sh) =>
          let C' := p.1 +ᵥ C.val
          let E := p.2.val
          let μ := percolationMeasure L β {ω | (E : Set (Fin 6 → ℤ)) ∈ clustersOff (A.val ∪ C') ω}
          let wt := μ * mergeRate L A.val E * mergeRate L E C'
          let extra := Real.exp ((β : ℝ) * (mergeRate L E (A.val ∩ C')).toReal) - 1
          mFourier p.1 θ * f E * (wt.toReal : ℂ) * (extra : ℂ) / (normal A C : ℂ)
        let R := fun θ f A C => ∑' p, residualTerm θ f A C p
        let R₀ := R 0 (fun _ => 1)
        (∀ A C, (B₀ A C).im = 0 ∧ 0 ≤ (B₀ A C).re ∧ (B₀ A C).re ≤
            G⁻¹ * min (attachRate L β 1 A.val) (attachRate L β 1 C.val)) ∧
        (∑' (A : Sh) (C : Sh), prob A * prob C * ‖B₀ A C‖ₑ ^ 2) ≤ ENNReal.ofReal (C₀ / G) ∧
        (∀ A C, (R₀ A C).im = 0 ∧ 0 ≤ (R₀ A C).re ∧ R₀ A C = R₀ C A) ∧
        (∀ A : Sh, 0 < prob A →
          (∑' C, prob C * ENNReal.ofReal (R₀ A C).re) = boundaryOverlapWeight L β A.val) ∧
        volumeBiased L β (boundaryOverlapWeight L β) = boundaryMass L β ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * flowLambda L β ^ (3 / 5 : ℝ)) ∧
        ∀ (θ₁ θ₂ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ) (b d : ℝ≥0),
          (∀ A : Sh, ‖f A.val‖ ≤ b ∧ ‖g A.val‖ ≤ d) →
          IsCovariant (θ₁ - θ₂) f → IsCovariant θ₂ g →
          (∀ A C, Summable (term θ₂ f A C) ∧ Summable (residualTerm θ₂ f A C) ∧
            ‖R θ₂ f A C‖ ≤ b * (R₀ A C).re) ∧
          ∀ A : Sh,
            let error := fun C : Sh => ((prob C).toReal : ℂ) * R θ₂ f A C * g C.val
            Summable error ∧ markedBlock L β (fun _ E _ _ => f E) g A.val =
              contactOperator L β (fun E => f E * contactOperator L β g E) A.val - ∑' C, error C) :
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, S L T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        energy L β 0 ≤ ENNReal.ofReal (C₀ / flowG L β) ∧
        (∀ A C, (Auxiliary77.kernel L β 0 A C).im = 0 ∧ 0 ≤ (Auxiliary77.kernel L β 0 A C).re ∧
          (Auxiliary77.kernel L β 0 A C).re ≤ (flowG L β)⁻¹ *
            min (attachRate L β 1 A.1) (attachRate L β 1 C.1)) ∧
        (∀ C : Shape, ∃ R : Shape → ℂ, Summable R ∧
          (∀ A, (R A).im = 0 ∧ 0 ≤ (R A).re) ∧
          block L β (fun _ => 1) C.1 =
            contactOperator L β (contactOperator L β (fun _ => 1)) C.1 - ∑' A, R A) ∧
        (∀ C, (residualMass L β C).im = 0 ∧ 0 ≤ (residualMass L β C).re) ∧
        (∑' C, prob L β C * ‖residualMass L β C‖ₑ) ≤
          ENNReal.ofReal (C₀ * flowLambda L β ^ (3 / 5 : ℝ)) := by
  obtain ⟨C₀, hC₀, L₀, h⟩ := h
  refine ⟨C₀, hC₀, L₀, ?_⟩
  intro L hL T H β hβ hs ht
  obtain ⟨hk, hhs, hr, hmarg, hmean, hε, hb⟩ := h L hL T H β hβ hs ht
  have hterm (A C : Shape) : Auxiliary77.kernel L β 0 A C = ∑' z, term L β 0 A C z :=
    (term_eq ..).symm
  refine ⟨?_, ?_, ?_⟩
  · rw [energy_zero]
    simp_rw [hterm]
    exact hhs
  · intro A C
    rw [hterm]
    exact hk A C
  · let R₀ (C A : Shape) : ℂ := ∑' p : Site × Shape,
      let A' := p.1 +ᵥ A.val
      let E := p.2.val
      let μ := percolationMeasure L β {ω | (E : Set Site) ∈ clustersOff (C.val ∪ A') ω}
      let wt := μ * mergeRate L C.val E * mergeRate L E A'
      let extra := Real.exp ((β : ℝ) * (mergeRate L E (C.val ∩ A')).toReal) - 1
      mFourier p.1 0 * (1 : ℂ) * (wt.toReal : ℂ) * (extra : ℂ) /
        ((flowG L β ^ 2 * chiReal L β * C.val.card * A.val.card : ℝ) : ℂ)
    have hR₀ C A : (R₀ C A).im = 0 ∧ 0 ≤ (R₀ C A).re := ⟨(hr C A).1, (hr C A).2.1⟩
    let R C A := ((prob L β A).toReal : ℂ) * R₀ C A
    have hR (C : Shape) : Summable (R C) ∧
        block L β (fun _ => 1) C.1 =
          contactOperator L β (contactOperator L β (fun _ => 1)) C.1 - ∑' A, R C A := by
      simpa only [mul_one, one_mul, R, R₀, block] using (hb 0 0 (fun _ => 1) (fun _ => 1) 1 1
        (by simp) (by rw [sub_zero]; exact cov_one) cov_one).2 C
    have hpos C A : (R C A).im = 0 ∧ 0 ≤ (R C A).re := by
      simp only [R, Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        (hR₀ C A).1, mul_zero, zero_mul, add_zero, sub_zero]
      exact ⟨trivial, mul_nonneg ENNReal.toReal_nonneg (hR₀ C A).2⟩
    have hres C : residualMass L β C = ∑' A, R C A := by
      rw [residualMass, (hR C).2]
      ring
    refine ⟨fun C => ⟨R C, (hR C).1, hpos C, (hR C).2⟩,
      fun C => by rw [hres]; exact ⟨(residual_sum (hR C).1 (hpos C)).1,
        (residual_sum (hR C).1 (hpos C)).2.1⟩, ?_⟩
    refine le_trans ?_ hε
    rw [← hmean, Auxiliary1208.volume_sum hβ]
    apply le_of_eq
    refine tsum_congr fun C => ?_
    by_cases hc : prob L β C = 0
    · simp [hc]
    have heq (A : Shape) : ENNReal.ofReal (R C A).re = prob L β A * ENNReal.ofReal (R₀ C A).re := by
      simp only [R, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (Auxiliary1208.prob_ne_top hβ A)]
    rw [hres, (residual_sum (hR C).1 (hpos C)).2.2]
    simp_rw [heq]
    exact congrArg (prob L β C * ·) (hmarg C (pos_iff_ne_zero.mpr hc))
end
end LongAlternatingRunRowBounds
end Auxiliary2974
end Z6
