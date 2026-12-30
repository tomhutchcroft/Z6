module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
import all Z6.Proofs.MixedContactTranslationKernelBound
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.AlternatingExposureBoundaryIdentity
import all Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.MixedReturnVolumeMarkTruncationAux
import Z6.Proofs.TripleContactPairMoments

/-! # The positive two-contact kernel and its common boundary -/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary2975
namespace PositiveTwoContactKernelAndBoundary
open Auxiliary77 (Shape Site shift)

private theorem shifted (C : Shape) (z : Site) : z +ᵥ C.1 = (shift C z).1 := by
  simp [Auxiliary257.finset_vadd_eq_image, shift, Finset.map_eq_image]

private theorem sharp {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (A C : Shape) :
    let B := ∑' z : Site, mFourier z (0 : UnitAddTorus (Fin 6)) *
      markedContactKernel L β (fun _ _ _ _ => 1) A.1 (z +ᵥ C.1) /
        ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)
    B.im = 0 ∧ 0 ≤ B.re ∧ B.re ≤
      (flowG L β)⁻¹ * min (attachRate L β 1 A.1) (attachRate L β 1 C.1) := by
  dsimp only
  simp_rw [shifted, marked_one_eq_contact, fourier_at_zero, one_mul, ← Complex.ofReal_div,
    ← Complex.ofReal_tsum, Complex.ofReal_im, Complex.ofReal_re]
  rw [tsum_div_const]
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hA : 0 < (A.1.card : ℝ) := Nat.cast_pos.mpr A.2.card_pos
  have hC : 0 < (C.1.card : ℝ) := Nat.cast_pos.mpr C.2.card_pos
  have hden := mul_pos (mul_pos (mul_pos (sq_pos_of_pos hG) hχ) hA) hC
  refine ⟨by trivial, div_nonneg (tsum_nonneg fun _ => Auxiliary77.contact_nonneg ..) hden.le, ?_⟩
  rw [mul_min_of_nonneg _ _ (inv_nonneg.mpr hG.le), le_min_iff]
  simp only [attachRate, volumeMoment_one]
  rw [← chiReal_coe]
  constructor
  · apply (div_le_div_of_nonneg_right (contact_total_le hL hβ A C) hden.le).trans_eq
    field_simp
  · rw [contact_total_symm L β A C]
    apply (div_le_div_of_nonneg_right (contact_total_le hL hβ C A) hden.le).trans_eq
    field_simp

private noncomputable def wt (L : ℕ) (β : ℝ≥0) (A C E : Finset Site) : ℝ≥0∞ :=
  Auxiliary93.shapeProb L β (A ∪ C) E * mergeRate L A E * mergeRate L E C

private noncomputable def extra (L : ℕ) (β : ℝ≥0) (A C E : Finset Site) : ℝ :=
  Real.exp ((β : ℝ) * (mergeRate L E (A ∩ C)).toReal) - 1

private theorem wt_total {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Finset Site) :
    ∑' E, wt L β A C E = Auxiliary93.kernel L β A C := by
  rw [Auxiliary93.kernel_expand hβ]
  exact tsum_congr fun E => by rw [wt, Auxiliary45.mergeRate_symm L (E : Set Site) C, mul_assoc]

private theorem summable_wt {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Shape) :
    Summable fun p : Site × Shape => (wt L β A.1 (p.1 +ᵥ C.1) p.2.1).toReal := by
  apply ENNReal.summable_toReal
  rw [tsum_prod']
  have hfin : attachMoment L β A.1 1 ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (susceptibility_lt_top hβ).ne) (Auxiliary49.attachMoment_one_le hL β A.1)
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top hfin (ENNReal.natCast_ne_top C.1.card))
    (le_trans (tsum_le_tsum fun z => ?_) (contactMass_total_le hL β A C))
  dsimp only
  rw [shifted C z, ← show Auxiliary93.kernel L β A.1 (shift C z).1 = contactMass L β A (shift C z) from rfl,
    ← wt_total hβ]
  exact tsum_comp_le_tsum_of_injective Subtype.val_injective _

private theorem extra_bounds {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A C E : Finset Site) :
    0 ≤ extra L β A C E ∧ extra L β A C E ≤ Real.exp ((β : ℝ) * A.card) := by
  have hW := Auxiliary243.mergeRate_le_card hL (A ∩ C) (E : Set Site)
  rw [Auxiliary45.mergeRate_symm] at hW
  have h := ENNReal.toReal_mono (ENNReal.natCast_ne_top _) hW
  rw [ENNReal.toReal_natCast, Finset.coe_inter] at h
  have hn : 0 ≤ (β : ℝ) * (mergeRate L E (A ∩ C)).toReal :=
    mul_nonneg β.coe_nonneg ENNReal.toReal_nonneg
  refine ⟨sub_nonneg.mpr (Real.one_le_exp hn), ?_⟩
  apply (sub_le_self _ zero_le_one).trans
  apply Real.exp_le_exp.mpr
  exact mul_le_mul_of_nonneg_left (h.trans (Nat.cast_le.mpr
    (Finset.card_le_card Finset.inter_subset_left))) β.coe_nonneg

private noncomputable def denom (L : ℕ) (β : ℝ≥0) (A C : Shape) : ℝ :=
  flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card

private theorem denom_nonneg {L : ℕ} {β : ℝ≥0} (A C : Shape) : 0 ≤ denom L β A C := by
  unfold denom
  rw [chiReal_coe]
  positivity

private noncomputable def residualWeight (L : ℕ) (β : ℝ≥0) (A C : Shape) (p : Site × Shape) : ℝ :=
  (wt L β A.1 (p.1 +ᵥ C.1) p.2.1).toReal * extra L β A.1 (p.1 +ᵥ C.1) p.2.1 / denom L β A C

private theorem residual_nonneg {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A C : Shape) (p : Site × Shape) :
    0 ≤ residualWeight L β A C p :=
  div_nonneg (mul_nonneg ENNReal.toReal_nonneg (extra_bounds hL β _ _ _).1) (denom_nonneg A C)

private theorem summable_residualWeight {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Shape) :
    Summable (residualWeight L β A C) := by
  apply (((summable_wt hL hβ A C).mul_right (Real.exp ((β : ℝ) * A.1.card))).div_const
    (denom L β A C)).of_nonneg_of_le (residual_nonneg hL β A C)
  intro p
  apply div_le_div_of_nonneg_right _ (denom_nonneg A C)
  exact mul_le_mul_of_nonneg_left (extra_bounds hL β _ _ _).2 ENNReal.toReal_nonneg

private noncomputable def residual (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (f : Set Site → ℂ) (A C : Shape) (p : Site × Shape) : ℂ :=
  mFourier p.1 θ * f p.2.1 * ((wt L β A.1 (p.1 +ᵥ C.1) p.2.1).toReal : ℂ) *
    (extra L β A.1 (p.1 +ᵥ C.1) p.2.1 : ℂ) / (denom L β A C : ℂ)

private theorem residual_eq (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6))
    (f : Set Site → ℂ) (A C : Shape) (p : Site × Shape) :
    residual L β θ f A C p = mFourier p.1 θ * f p.2.1 * (residualWeight L β A C p : ℂ) := by
  simp only [residual, residualWeight, Complex.ofReal_inv, Complex.ofReal_mul, div_eq_mul_inv,
    mul_assoc]

private theorem residual_zero (L : ℕ) (β : ℝ≥0) (A C : Shape) :
    (∑' p, residual L β 0 (fun _ => 1) A C p) = ((∑' p, residualWeight L β A C p : ℝ) : ℂ) := by
  simp only [residual_eq, fourier_at_zero, one_mul, Complex.ofReal_tsum]

private theorem residual_test {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f : Set Site → ℂ) (b : ℝ≥0) (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) (A C : Shape) :
    Summable (residual L β θ f A C) ∧
      ‖∑' p, residual L β θ f A C p‖ ≤ b * (∑' p, residual L β 0 (fun _ => 1) A C p).re := by
  have hbound (p : Site × Shape) :
      ‖residual L β θ f A C p‖ ≤ b * residualWeight L β A C p := by
    rw [residual_eq, norm_mul, norm_mul, Auxiliary77.phase_norm, one_mul, Complex.norm_real,
      Real.norm_of_nonneg (residual_nonneg hL β A C p)]
    exact mul_le_mul_of_nonneg_right (hf p.2) (residual_nonneg hL β A C p)
  have hs := (summable_residualWeight hL hβ A C).mul_left (b : ℝ)
  have hn := hs.of_nonneg_of_le (fun p => norm_nonneg _) hbound
  refine ⟨hn.of_norm, (norm_tsum_le_tsum_norm hn).trans ?_⟩
  rw [residual_zero, Complex.ofReal_re, ← tsum_mul_left]
  exact hn.tsum_le_tsum hbound hs

private theorem wt_shift (L : ℕ) (β : ℝ≥0) (A C E : Shape) (z : Site) :
    wt L β (shift A z).1 (shift C z).1 (shift E z).1 = wt L β A.1 C.1 E.1 := by
  simp only [wt, shift, Finset.map_eq_image, Equiv.coe_toEmbedding, Equiv.coe_addRight,
    ← Finset.image_union, Auxiliary93.shapeProb_shift, Finset.coe_image, Auxiliary45.mergeRate_shift]

private theorem extra_shift (L : ℕ) (β : ℝ≥0) (A C E : Shape) (z : Site) :
    extra L β (shift A z).1 (shift C z).1 (shift E z).1 = extra L β A.1 C.1 E.1 := by
  simp only [extra, shift, Finset.map_eq_image, Equiv.coe_toEmbedding, Equiv.coe_addRight,
    Finset.coe_image, ← Set.image_inter (add_left_injective z), Auxiliary45.mergeRate_shift]

private def reverseEnds : Site × Shape ≃ Site × Shape :=
  Equiv.mk (fun ⟨z, E⟩ => (-z, shift E (-z))) (fun ⟨z, E⟩ => (-z, shift E (-z)))
    (by rintro ⟨z, E⟩; simp [Auxiliary77.shift_shift, Auxiliary77.shift_zero])
    (by rintro ⟨z, E⟩; simp [Auxiliary77.shift_shift, Auxiliary77.shift_zero])

private theorem residual_swap (L : ℕ) (β : ℝ≥0) (A C : Shape) (p : Site × Shape) :
    residualWeight L β C A (reverseEnds p) = residualWeight L β A C p := by
  rcases p with ⟨z, E⟩
  change (wt L β C.1 ((-z) +ᵥ A.1) (shift E (-z)).1).toReal *
      extra L β C.1 ((-z) +ᵥ A.1) (shift E (-z)).1 / denom L β C A =
    (wt L β A.1 (z +ᵥ C.1) E.1).toReal * extra L β A.1 (z +ᵥ C.1) E.1 / denom L β A C
  rw [shifted A, shifted C, ← wt_shift L β C (shift A (-z)) (shift E (-z)) z,
    ← extra_shift L β C (shift A (-z)) (shift E (-z)) z]
  simp only [Auxiliary77.shift_shift, neg_add_cancel, Auxiliary77.shift_zero]
  rw [show wt L β (shift C z).1 A.1 E.1 = wt L β A.1 (shift C z).1 E.1 by
    unfold wt
    rw [Finset.union_comm, Auxiliary45.mergeRate_symm L (shift C z).1 E.1,
      Auxiliary45.mergeRate_symm L E.1 A.1]
    ac_rfl, show extra L β (shift C z).1 A.1 E.1 = extra L β A.1 (shift C z).1 E.1 by
      simp only [extra, Set.inter_comm]]
  congr 1
  unfold denom
  ring

private theorem residual_properties {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A C : Shape) :
    let R (A C : Shape) := ∑' p, residual L β 0 (fun _ => 1) A C p
    (R A C).im = 0 ∧ 0 ≤ (R A C).re ∧ R A C = R C A := by
  simp only [residual_zero, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_inj,
    true_and]
  exact ⟨tsum_nonneg (residual_nonneg hL β A C),
    (tsum_congr fun p => (residual_swap L β A C p).symm).trans (reverseEnds.tsum_eq _)⟩

private theorem attach_sum (L : ℕ) (A : Finset Site) (E : Set Site) :
    (∑' x : E, ((attachWeight L A x : ℝ) : ℂ)) = ((mergeRate L A E).toReal : ℂ) := by
  rw [Auxiliary49.mergeRate_finite_left, ENNReal.tsum_toReal_eq (fun _ => ENNReal.ofReal_ne_top),
    ← Complex.ofReal_tsum]
  simp only [ENNReal.toReal_ofReal (Auxiliary257.attachWeight_nonneg ..)]

private theorem wt_sum_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset Site) : (∑' E : Finset Site, wt L β A C E) ≠ ⊤ := by
  rw [wt_total hβ]
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top
    (Auxiliary257.tsum_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L A) (Auxiliary257.summable_attachWeight L A))
    (Auxiliary257.tsum_ofReal_ne_top (Auxiliary257.attachWeight_nonneg L C) (Auxiliary257.summable_attachWeight L C))) ?_
  unfold Auxiliary93.kernel
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun v => ?_
  rw [mul_right_comm]
  exact mul_le_of_le_one_right' prob_le_one

private theorem kernel_mark {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Finset Site)
    (f : Set Site → ℂ) (b : ℝ≥0) (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) :
    markedContactKernel L β (fun _ E _ _ => f E) A C =
      ∑' E : Finset Site, ((wt L β A C E).toReal : ℂ) * f E := by
  classical
  let U := A ∪ C
  let s (E : Finset Site) : Set (Bond → Bool) := {ω | (E : Set Site) ∈ clustersOff U ω}
  let H (E : Set Site) : ℂ :=
    ((mergeRate L A E).toReal : ℂ) * ((mergeRate L E C).toReal : ℂ) * f E
  let T (E : Finset Site) := (s E).indicator (fun _ => H E)
  have hm (E : Finset Site) : MeasurableSet (s E) := Auxiliary45.measurableSet_mem_clustersOff U E
  have hw (E : Finset Site) : (∫⁻ ω, ‖T E ω‖ₑ ∂percolationMeasure L β) =
      wt L β A C E * ‖f E‖ₑ := by
    rw [show (fun ω => ‖T E ω‖ₑ) = (s E).indicator (fun _ => ‖H E‖ₑ) by
      ext ω; by_cases h : ω ∈ s E <;> simp [T, h], lintegral_indicator_const (hm E)]
    have hfin (D : Finset Site) (F : Set Site) : mergeRate L D F ≠ ⊤ :=
      ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL D F)
    simp only [H, eNorm_mul, Auxiliary93.enorm_real _ (hfin _ _), wt, Auxiliary93.shapeProb, s, U]
    ac_rfl
  have htotal := wt_sum_finite hβ A C
  have hs : (∑' E, ∫⁻ ω, ‖T E ω‖ₑ ∂percolationMeasure L β) ≠ ⊤ := by
    simp_rw [hw]
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top htotal (ENNReal.coe_ne_top (r := b))) ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun E => ?_
    obtain rfl | hE := E.eq_empty_or_nonempty
    · simp [wt, mergeRate]
    · gcongr
      rw [← ofReal_norm]
      simpa only [ENNReal.ofReal_coe_nnreal] using ENNReal.ofReal_le_ofReal (hf ⟨E, hE⟩)
  unfold markedContactKernel
  have hp (E : Set Site) :
      (∑' x : E, ∑' y : E, ((attachWeight L A x : ℝ) : ℂ) * ((attachWeight L C y : ℝ) : ℂ) *
        f E) = H E := by
    simp only [tsum_mul_right, tsum_mul_left, attach_sum, H]
    rw [Auxiliary45.mergeRate_symm L (C : Set Site) E]
  have hev : ∀ᵐ ω ∂percolationMeasure L β, ∀ E ∈ clustersOff U ω, (E : Set Site).Finite := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    rintro E ⟨x, _, rfl⟩
    exact (hω x).subset (fun _ hy => isUpperSet_connection _ _ (Auxiliary13.closeAt_le U ω) hy)
  have hsum (ω : Bond → Bool) (hω : ∀ E ∈ clustersOff U ω, (E : Set Site).Finite) :
      (∑' E : clustersOff U ω, H E.1) = ∑' E, T E ω := by
    let H' (E : Set Site) := if E.Finite then H E else 0
    rw [show (∑' E : clustersOff U ω, H E.1) = ∑' E : clustersOff U ω, H' E.1 from
      tsum_congr fun E => (ite_eq_left (hω E E.2)).symm]
    rw [tsum_subtype (clustersOff U ω) H']
    rw [← tsum_subtype_eq_of_support_subset (s := {E : Set Site | E.Finite})
      (f := (clustersOff U ω).indicator H') (by
        intro E hE
        by_contra h
        change ¬ E.Finite at h
        exact hE (by simp [H', h]))]
    refine (Auxiliary45.finsetFiniteEquiv.tsum_eq (fun q => (clustersOff U ω).indicator H' q.1)).symm.trans ?_
    refine tsum_congr fun E => ?_
    change (clustersOff U ω).indicator H' (E : Set Site) = T E ω
    simp [H', T, s, Set.indicator_apply]
  simp_rw [hp]
  rw [integral_congr_ae (hev.mono hsum), integral_tsum
    (fun E => (measurable_const.indicator (hm E)).aestronglyMeasurable) hs]
  refine tsum_congr fun E => ?_
  rw [integral_indicator_const _ (hm E)]
  simp only [wt, Auxiliary93.shapeProb, H, s, U, measureReal_def, Complex.real_smul,
    ENNReal.toReal_mul, Complex.ofReal_mul, mul_assoc]

private theorem kernel_norm {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Shape)
    (f : Set Site → ℂ) (b : ℝ≥0) (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) :
    ‖markedContactKernel L β (fun _ E _ _ => f E) A.1 C.1‖ ≤ b * Auxiliary77.contact L β A C := by
  rw [kernel_mark hL hβ _ _ f b hf]
  have ht := wt_sum_finite hβ A.1 C.1
  have hs := (ENNReal.summable_toReal ht).mul_left (b : ℝ)
  have hB (E : Finset Site) :
      ‖((wt L β A.1 C.1 E).toReal : ℂ) * f E‖ ≤ b * (wt L β A.1 C.1 E).toReal := by
    obtain rfl | hE := E.eq_empty_or_nonempty
    · simp [wt, mergeRate]
    · rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg, mul_comm]
      exact mul_le_mul_of_nonneg_right (hf ⟨E, hE⟩) ENNReal.toReal_nonneg
  have hN := hs.of_nonneg_of_le (fun _ => norm_nonneg _) hB
  apply (norm_tsum_le_tsum_norm hN).trans ((hN.tsum_le_tsum hB hs).trans_eq ?_)
  rw [tsum_mul_left, ← ENNReal.tsum_toReal_eq (fun E => ne_top_of_le_ne_top ht (le_tsum _ E)),
    wt_total hβ, Auxiliary93.kernel_real L β A.1 C.1 A.2 C.2]
  rfl

private theorem summable_term {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f : Set Site → ℂ) (b : ℝ≥0) (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) (A C : Shape) :
    Summable fun z : Site => mFourier z θ *
      markedContactKernel L β (fun _ E _ _ => f E) A.1 (z +ᵥ C.1) / (denom L β A C : ℂ) := by
  apply Summable.div_const
  have hS := (Auxiliary77.majorant_summable hβ A C).of_nonneg_of_le
    (fun _ => Auxiliary77.contact_nonneg ..) (Auxiliary77.contact_shift_le L β A C)
  refine Summable.of_norm_bounded (g := fun z => b * Auxiliary77.contact L β A (shift C z))
    (hS.mul_left (b : ℝ)) fun z => ?_
  rw [norm_mul, Auxiliary77.phase_norm, one_mul, shifted C z]
  exact kernel_norm hL hβ A (shift C z) f b hf

private theorem sum_shape {V : Type*} [AddCommMonoid V] [TopologicalSpace V]
    (f : Finset Site → V) (hf : f ∅ = 0) : (∑' A : Shape, f A.1) = ∑' A : Finset Site, f A := by
  apply tsum_subtype_eq_of_support_subset (f := f) (s := {A | A.Nonempty})
  intro A h
  rcases A.eq_empty_or_nonempty with rfl | hA
  · exact (h hf).elim
  · exact hA

private noncomputable def prob (L : ℕ) (β : ℝ≥0) (A : Finset Site) : ℝ≥0∞ :=
  ((A.card : ℝ≥0∞) * percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)}) / susceptibility L β

private theorem prob_vb {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℝ≥0∞) : volumeBiased L β F = ∑' A : Shape, prob L β A.1 * F A.1 := by
  rw [volumeBiased, Auxiliary93.root_mass_lintegral hβ, sum_shape (fun A => prob L β A * F A)
    (by simp [prob]), div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  exact tsum_congr fun A => by unfold Auxiliary93.rootedMass Auxiliary93.rootProb prob; rw [div_eq_mul_inv]; ac_rfl

private theorem prob_sum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' A : Shape, prob L β A.1) = 1 := by
  rw [sum_shape _ (by simp [prob])]
  simp only [prob, div_eq_mul_inv, ENNReal.tsum_mul_right]
  have h := Auxiliary93.root_mass_total hβ
  simp only [Auxiliary93.rootedMass, Auxiliary93.rootProb] at h
  simp_rw [mul_comm (_ : ℝ≥0∞) (percolationMeasure L β _)]
  rw [h, ← div_eq_mul_inv, ENNReal.div_self (zero_lt_one.trans_le (one_le_susceptibility L β)).ne' (susceptibility_lt_top hβ).ne]

private theorem prob_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Shape) : prob L β A.1 ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top ((le_tsum (fun B : Shape => prob L β B.1) A).trans_eq
    (prob_sum hβ))

private theorem prob_vb_complex {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℂ) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hb : ∀ A : Shape, ‖F A.1‖ₑ ≤ c) :
    volumeBiasedComplex L β (fun _ A => F A) =
      ∑' A : Shape, ((prob L β A.1).toReal : ℂ) * F A.1 := by
  have hfin : (∑' A : Finset Site, Auxiliary93.rootedMass L β A * ‖F A‖ₑ) < ⊤ := by
    calc
      _ ≤ ∑' A : Finset Site, Auxiliary93.rootedMass L β A * c := by
        refine tsum_le_tsum fun A => ?_
        rcases A.eq_empty_or_nonempty with rfl | hA
        · simp [Auxiliary93.rootedMass]
        · exact mul_le_mul_right (hb ⟨A, hA⟩) _
      _ < ⊤ := by rw [ENNReal.tsum_mul_right, Auxiliary93.root_mass_total hβ]
                  exact ENNReal.mul_lt_top (susceptibility_lt_top hβ) hc.lt_top
  rw [(Auxiliary93.weighted_data hβ F hfin).2, sum_shape (fun A => ((prob L β A).toReal : ℂ) * F A)
    (by simp [prob]), ← tsum_div_const]
  exact tsum_congr fun A => by
    simp only [Auxiliary93.rootedMass, Auxiliary93.rootProb, prob, ENNReal.toReal_div, ENNReal.toReal_mul,
      Complex.ofReal_mul, Complex.ofReal_div, chiReal_coe]
    ring

private noncomputable def bare (L : ℕ) (β : ℝ≥0) (A C : Finset Site) : ℂ :=
  (∑' z : Site, markedContactKernel L β (fun _ _ _ _ => 1) A (z +ᵥ C)) /
    ((flowG L β ^ 2 * chiReal L β * A.card * C.card : ℝ) : ℂ)

private theorem bare_sharp {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (A C : Shape) :
    (bare L β A.1 C.1).im = 0 ∧ 0 ≤ (bare L β A.1 C.1).re ∧
      (bare L β A.1 C.1).re ≤ (flowG L β)⁻¹ * min (attachRate L β 1 A.1) (attachRate L β 1 C.1) := by
  simpa only [bare, fourier_at_zero, one_mul, tsum_div_const] using sharp hL hβ hG A C

private theorem norm_real_complex {z : ℂ} (hr : 0 ≤ z.re) (hi : z.im = 0) :
    ‖z‖ = z.re := by
  rw [← Complex.re_add_im z, hi, Complex.ofReal_zero, zero_mul, add_zero, Complex.norm_real,
    Complex.ofReal_re, Real.norm_of_nonneg hr]

private theorem bare_row_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (A C : Shape) :
    ‖bare L β A.1 C.1‖ ≤ (flowG L β)⁻¹ * attachRate L β 1 A.1 := by
  obtain ⟨hi, hr, hu⟩ := bare_sharp hL hβ hG A C
  rw [norm_real_complex hr hi]
  exact hu.trans (mul_le_mul_of_nonneg_left (min_le_left ..) (inv_nonneg.mpr hG.le))

private noncomputable def blockOne (L : ℕ) (β : ℝ≥0) : Set Site → ℂ :=
  markedBlock L β (fun _ _ _ _ => 1) (fun _ => 1)

private theorem blockOne_row {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (A : Shape) :
    blockOne L β A.1 = ∑' C : Shape, ((prob L β C.1).toReal : ℂ) * bare L β A.1 C.1 := by
  simp only [blockOne, markedBlock, finLift_coe, mul_one]
  change volumeBiasedComplex L β (fun _ C => finLift (bare L β A.1) C) = _
  rw [prob_vb_complex hβ _ (ENNReal.ofReal ((flowG L β)⁻¹ * attachRate L β 1 A.1))
    ENNReal.ofReal_ne_top (fun C => by
      rw [finLift_coe, ← ofReal_norm]
      exact ENNReal.ofReal_le_ofReal (bare_row_bound hL hβ hG A C))]
  simp only [finLift_coe]

private theorem blockOne_row_mass {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (A : Shape) :
    (∑' C : Shape, prob L β C.1 * ‖bare L β A.1 C.1‖ₑ) = ‖blockOne L β A.1‖ₑ := by
  let m (C : Shape) := prob L β C.1 * ‖bare L β A.1 C.1‖ₑ
  have hsum : ∑' C, m C ≠ ⊤ := by
    refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ((prob_sum hβ) ▸ ENNReal.one_ne_top)
      (ENNReal.ofReal_ne_top (r := (flowG L β)⁻¹ * attachRate L β 1 A.1))) ?_
    rw [← ENNReal.tsum_mul_right]
    exact tsum_le_tsum fun C => mul_le_mul_right ((ofReal_norm _).symm.le.trans
      (ENNReal.ofReal_le_ofReal (bare_row_bound hL hβ hG A C))) _
  have hC (C : Shape) : ((prob L β C.1).toReal : ℂ) * bare L β A.1 C.1 = ((m C).toReal : ℂ) := by
    have h := bare_sharp hL hβ hG A C
    dsimp only [m]
    rw [ENNReal.toReal_mul, Complex.ofReal_mul]
    congr 1
    rw [← ofReal_norm, ENNReal.toReal_ofReal (norm_nonneg _), norm_real_complex h.2.1 h.1]
    exact (Complex.ext rfl (by simp [h.1]))
  rw [blockOne_row hL hβ hG, tsum_congr hC, ← Complex.ofReal_tsum,
    ← ENNReal.tsum_toReal_eq (fun C => ne_top_of_le_ne_top hsum (le_tsum m C)),
    Auxiliary93.enorm_real _ hsum]

private theorem rate_square {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hm : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) (hη : eta1 L β ≤ 1) :
    (∑' A : Shape, prob L β A.1 * (ENNReal.ofReal (attachRate L β 1 A.1)) ^ 2) ≤ 4 := by
  rw [eta1, hm, prob_vb hβ] at hη
  simp only [finLift_coe] at hη
  have hpt (x : ℝ) : ENNReal.ofReal x ^ 2 ≤
      2 * ENNReal.ofReal ((x - 1) ^ 2) + 2 := by
    by_cases hx : 0 ≤ x
    · rw [← ENNReal.ofReal_pow hx, ← ENNReal.ofReal_ofNat (n := 2),
        ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by norm_num)]
      exact ENNReal.ofReal_le_ofReal (by nlinarith [sq_nonneg (x - 2)])
    · simp [ENNReal.ofReal_eq_zero.mpr (le_of_not_ge hx)]
  calc
    _ ≤ ∑' A : Shape, prob L β A.1 * (2 * ENNReal.ofReal ((attachRate L β 1 A.1 - 1)^2) + 2) :=
      tsum_le_tsum fun A => mul_le_mul_right (hpt _) _
    _ = 2 * (∑' A : Shape, prob L β A.1 * ENNReal.ofReal ((attachRate L β 1 A.1 - 1)^2)) +
        (∑' A : Shape, prob L β A.1) * 2 := by
      simp only [mul_add, mul_left_comm (prob L β _ ) 2, tsum_add, ENNReal.tsum_mul_left,
        ENNReal.tsum_mul_right]
    _ ≤ 2 * 1 + 1 * 2 := by rw [prob_sum hβ]; gcongr
    _ = 4 := by norm_num

private theorem square_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (hm : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) (hη : eta1 L β ≤ 1)
    (hop : volumeBiased L β (fun K => ‖blockOne L β K‖ₑ ^ 2) ≤ 2) :
    (∑' A : Shape, ∑' C : Shape, prob L β A.1 * prob L β C.1 * ‖bare L β A.1 C.1‖ₑ ^ 2)
      ≤ ENNReal.ofReal (6 / flowG L β) := by
  let e := ENNReal.ofReal (flowG L β)⁻¹
  let D (A : Shape) := ENNReal.ofReal (attachRate L β 1 A.1)
  let R (A : Shape) := ‖blockOne L β A.1‖ₑ
  have hp (A C : Shape) : ‖bare L β A.1 C.1‖ₑ ≤ e * D A := by
    rw [← ofReal_norm, ← ENNReal.ofReal_mul (inv_nonneg.mpr hG.le)]
    exact ENNReal.ofReal_le_ofReal (bare_row_bound hL hβ hG A C)
  have hrow (A : Shape) :
      (∑' C : Shape, prob L β A.1 * prob L β C.1 * ‖bare L β A.1 C.1‖ₑ ^ 2) ≤
        e * (prob L β A.1 * (D A ^ 2 + R A ^ 2)) := by
    calc
      _ ≤ ∑' C : Shape, (e * (prob L β A.1 * D A)) * (prob L β C.1 * ‖bare L β A.1 C.1‖ₑ) := by
        refine tsum_le_tsum fun C => ?_
        rw [pow_two]
        calc
          _ ≤ prob L β A.1 * prob L β C.1 * ((e * D A) * ‖bare L β A.1 C.1‖ₑ) := by gcongr; exact hp A C
          _ = _ := by ac_rfl
      _ = e * (prob L β A.1 * (D A * R A)) := by rw [ENNReal.tsum_mul_left, blockOne_row_mass hL hβ hG]; ac_rfl
      _ ≤ _ := by gcongr; exact Auxiliary93.norm_prod_le _ _
  apply (tsum_le_tsum hrow).trans
  simp only [mul_add, tsum_add, ENNReal.tsum_mul_left]
  rw [← mul_add]
  have hd := rate_square hβ hm hη
  rw [prob_vb hβ] at hop
  calc
    _ ≤ e * (4 + 2) := by gcongr
    _ = _ := by
      norm_num only
      rw [div_eq_mul_inv, ENNReal.ofReal_mul (by norm_num)]
      simp [e, mul_comm]

private theorem blockOne_energy {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hop : (⨆ f : clusterHilbert L β 0,
        ⨆ (_ : (volumeBiased L β (fun A => ‖f.1 A‖ₑ ^ 2)) ^ (1 / 2 : ℝ) ≤ 1),
          (volumeBiased L β (fun A => ‖markedBlock L β (fun _ _ _ _ => 1) f.1 A‖ₑ ^ 2)) ^
            (1 / 2 : ℝ)) ≤ 33 / 32) :
    volumeBiased L β (fun K => ‖blockOne L β K‖ₑ ^ 2) ≤ 2 := by
  have hone : volumeBiased L β (fun _ => (1 : ℝ≥0∞)) = 1 := by
    simpa only [prob_vb hβ, mul_one] using prob_sum hβ
  have hh : (fun _ => (1 : ℂ)) ∈ clusterHilbert L β 0 := by
    refine ⟨fun A _ z => by simp [fourier_at_zero], ?_⟩
    simp [hone]
  have hnorm : (volumeBiased L β (fun _ => ‖(1 : ℂ)‖ₑ ^ 2)) ^ (1 / 2 : ℝ) ≤ 1 := by
    simp [hone]
  have hroot : (volumeBiased L β (fun K => ‖blockOne L β K‖ₑ ^ 2)) ^ (1 / 2 : ℝ) ≤ 33 / 32 := by
    unfold blockOne
    apply le_trans _ hop
    apply le_iSup_of_le (⟨_, hh⟩ : clusterHilbert L β 0)
    exact le_iSup_of_le hnorm le_rfl
  have hs := pow_le_pow_left' hroot 2
  rw [← ENNReal.rpow_mul_natCast] at hs
  norm_num at hs ⊢
  apply hs.trans
  apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
  norm_num [ENNReal.toReal_pow, ENNReal.toReal_div]

private noncomputable def inc (L : ℕ) (β : ℝ≥0) (A C E : Finset Site) : ℝ :=
  Real.exp ((β : ℝ) * (mergeRate L E ((A : Set Site) ∩ C)).toReal)

private theorem tilt_product {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A C E : Finset Site) :
    (Auxiliary93.shapeProb L β A E).toReal * (Auxiliary93.shapeProb L β E C).toReal =
      (Auxiliary93.shapeProb L β ∅ C).toReal * (Auxiliary93.shapeProb L β (A ∪ C) E).toReal * inc L β A C E := by
  by_cases ha : Disjoint E A
  · by_cases hc : Disjoint E C
    · have hac := Finset.disjoint_union_right.mpr ⟨ha, hc⟩
      let W (D : Set Site) := (mergeRate L E D).toReal
      have hdel (U D : Finset Site) (hd : Disjoint D U) :
          (Auxiliary93.shapeProb L β U D).toReal = (Auxiliary93.shapeProb L β ∅ D).toReal *
            Real.exp ((β : ℝ) * (mergeRate L D U).toReal) := by
        rw [Auxiliary93.shapeProb_delete hL β hd, ENNReal.toReal_mul,
          ENNReal.toReal_ofReal (Real.exp_pos _).le, neg_mul, Real.exp_neg]
        field_simp
      rw [hdel A E ha, hdel E C hc.symm, hdel (A ∪ C) E hac, Auxiliary45.mergeRate_symm L C E]
      have hW : W A + W C = W ((A : Set Site) ∪ C) + W ((A : Set Site) ∩ C) := by
        have hfin (S : Set Site) : mergeRate L E S ≠ ⊤ :=
          ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL E S)
        simpa only [W, ENNReal.toReal_add (hfin _) (hfin _)] using
          congrArg ENNReal.toReal (Auxiliary93.merge_union_inter L E (A : Set Site) C)
      change _ * Real.exp (β * W A) * (_ * Real.exp (β * W C)) =
        _ * (_ * Real.exp (β * W (↑(A ∪ C : Finset Site)))) * Real.exp (β * W ((A : Set Site) ∩ C))
      rw [Finset.coe_union]
      have he := congrArg (fun x : ℝ => Real.exp ((β : ℝ) * x)) hW
      simp only [mul_add, Real.exp_add] at he
      linear_combination (Auxiliary93.shapeProb L β ∅ E).toReal * (Auxiliary93.shapeProb L β ∅ C).toReal * he
    · rw [Auxiliary93.shapeProb_eq_zero (fun h => hc h.symm),
        Auxiliary93.shapeProb_eq_zero (fun h => hc (Finset.disjoint_union_right.mp h).2)]
      simp
  · rw [Auxiliary93.shapeProb_eq_zero ha,
      Auxiliary93.shapeProb_eq_zero (fun h => ha (Finset.disjoint_union_right.mp h).1)]
    simp

private theorem inc_split (L : ℕ) (β : ℝ≥0) (A C E : Finset Site) :
    inc L β A C E = 1 + extra L β A C E := by unfold inc extra; ring

private noncomputable def normalizedSum (L : ℕ) (β : ℝ≥0) (A C : Shape) (H : Finset Site → ℂ) : ℂ :=
  (∑' z : Site, H (z +ᵥ C.1)) / (denom L β A C : ℂ)

private theorem normalize_root_sum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Shape) (H : Finset Site → ℂ) (k : ℝ≥0∞) (hk : k ≠ ⊤)
    (hN : ∀ C : Shape, (∑' z : Site, ‖H (z +ᵥ C.1)‖ₑ) ≤ k * C.1.card) :
    (∑' C : Shape, ((prob L β C.1).toReal : ℂ) * normalizedSum L β A C H) =
      (∑' C : Finset Site, ((Auxiliary93.shapeProb L β ∅ C * C.card).toReal : ℂ) * H C) /
        ((flowG L β ^ 2 * chiReal L β ^ 2 * A.1.card : ℝ) : ℂ) := by
  have hf : (∑' C : Finset Site, ∑' z : Site, Auxiliary93.rootProb L β C * ‖H (C.image (· + z))‖ₑ) < ⊤ := by
    simp_rw [ENNReal.tsum_mul_left]
    calc
      _ ≤ ∑' C : Finset Site, Auxiliary93.rootedMass L β C * k := by
        apply tsum_le_tsum
        intro C
        rcases C.eq_empty_or_nonempty with rfl | hC
        · have he : Auxiliary93.rootProb L β ∅ = 0 := (Auxiliary93.rootProb_eq L β ∅).trans (ite_eq_right (Finset.notMem_empty _))
          simp [he, Auxiliary93.rootedMass]
        · have hu := hN ⟨C, hC⟩
          simp only [Auxiliary257.finset_vadd_eq_image] at hu
          exact (mul_le_mul_right hu _).trans_eq (by unfold Auxiliary93.rootedMass; ac_rfl)
      _ < ⊤ := by rw [ENNReal.tsum_mul_right, Auxiliary93.root_mass_total hβ]
                  exact ENNReal.mul_lt_top (susceptibility_lt_top hβ) hk.lt_top
  rw [← Auxiliary93.sum_shift_rooted L β H hf, ← tsum_div_const]
  rw [← sum_shape (fun C : Finset Site =>
    ((Auxiliary93.rootProb L β C).toReal * (∑' z : Site, H (C.image (· + z)))) /
      ((flowG L β ^ 2 * chiReal L β ^ 2 * A.1.card : ℝ) : ℂ)) (by simp [Auxiliary93.rootProb])]
  refine tsum_congr fun C => ?_
  simp only [prob, Auxiliary93.rootProb, normalizedSum, denom, Auxiliary257.finset_vadd_eq_image,
    ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_natCast, Complex.ofReal_div,
    Complex.ofReal_mul, Complex.ofReal_pow, Complex.ofReal_natCast, ← chiReal_coe]
  have hc : (C.1.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.2.card_pos.ne'
  simp only [div_eq_mul_inv, mul_inv_rev, pow_two]
  field_simp

private noncomputable def markedAt (L : ℕ) (β : ℝ≥0) (f g : Set Site → ℂ) (A C : Finset Site) : ℂ :=
  markedContactKernel L β (fun _ E _ _ => f E) A C * g C

private theorem shift_wt_sum_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (A C : Shape) :
    (∑' z : Site, ∑' E : Finset Site, wt L β A.1 (z +ᵥ C.1) E) ≤
        attachMoment L β A.1 1 * C.1.card := by
  simp only [wt_total hb, shifted]
  exact contactMass_total_le hL β A C

private noncomputable def series (L : ℕ) (β : ℝ≥0) (A : Finset Site)
    (F : Finset Site → Finset Site → ℂ) (C : Finset Site) : ℂ :=
  ∑' E : Finset Site, ((wt L β A C E).toReal : ℂ) * F C E

private theorem atom_norm_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset Site) (F : Finset Site → ℂ) {k : ℝ≥0∞} (hF : ∀ E : Shape, ‖F E.1‖ₑ ≤ k)
    (E : Finset Site) : ‖((wt L β A C E).toReal : ℂ) * F E‖ₑ ≤ wt L β A C E * k := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp [wt]
  · rw [eNorm_mul, Auxiliary93.enorm_real _ (ne_top_of_le_ne_top (wt_sum_finite hβ A C) (le_tsum _ E))]
    exact mul_le_mul_right (hF ⟨E, hE⟩) _

private theorem series_shift_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Shape) (F : Finset Site → Finset Site → ℂ)
    {k : ℝ≥0∞} (hF : ∀ C E : Shape, ‖F C.1 E.1‖ₑ ≤ k) :
    (∑' z : Site, ‖series L β A.1 F (z +ᵥ C.1)‖ₑ) ≤ (k * attachMoment L β A.1 1) * C.1.card := by
  calc
    _ ≤ ∑' z : Site, ∑' E : Finset Site, wt L β A.1 (z +ᵥ C.1) E * k := by
      refine tsum_le_tsum fun z => eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun E => ?_)
      exact atom_norm_bound hβ _ _ (F (z +ᵥ C.1)) (fun B => shifted C z ▸ hF (shift C z) B) E
    _ ≤ _ := by
      simp_rw [ENNReal.tsum_mul_right]
      exact (mul_le_mul_left (shift_wt_sum_bound hL hβ A C) k).trans_eq (by ac_rfl)

private theorem normalized_norm {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (A C : Shape) (H : Finset Site → ℂ)
    {k : ℝ≥0∞} (hH : (∑' z : Site, ‖H (z +ᵥ C.1)‖ₑ) ≤ k * C.1.card) :
    ‖normalizedSum L β A C H‖ₑ ≤ k / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β * A.1.card) := by
  have hn : 0 ≤ flowG L β ^ 2 * chiReal L β * A.1.card := by rw [chiReal_coe]; positivity
  have hx : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have ha : 0 < (A.1.card : ℝ) := Nat.cast_pos.mpr A.2.card_pos
  have hc : 0 < (C.1.card : ℝ) := Nat.cast_pos.mpr C.2.card_pos
  have hp : 0 < denom L β A C := by unfold denom; positivity
  rw [normalizedSum, ← ofReal_norm, norm_div, Complex.norm_real, Real.norm_of_nonneg hp.le,
    ENNReal.ofReal_div_of_pos hp, ofReal_norm, denom, ENNReal.ofReal_mul hn]
  calc
    _ ≤ _ := ENNReal.div_le_div (eNorm_tsum_le_tsum_eNorm.trans hH) le_rfl
    _ = _ := by
      rw [ENNReal.ofReal_natCast, div_eq_mul_inv, div_eq_mul_inv,
        ENNReal.mul_inv (.inr (ENNReal.natCast_ne_top _)) (.inl ENNReal.ofReal_ne_top)]
      calc
        _ = (k * (ENNReal.ofReal (flowG L β ^ 2 * chiReal L β * A.1.card))⁻¹) * ((C.1.card : ℝ≥0∞) * (C.1.card : ℝ≥0∞)⁻¹) := by ac_rfl
        _ = _ := by rw [ENNReal.mul_inv_cancel (by exact_mod_cast C.2.card_pos.ne')
                      (ENNReal.natCast_ne_top _), mul_one]

private theorem summable_normalized {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Shape) (hG : 0 < flowG L β) (H : Finset Site → ℂ) {k : ℝ≥0∞} (hk : k ≠ ⊤)
    (hN : ∀ C : Shape, (∑' z : Site, ‖H (z +ᵥ C.1)‖ₑ) ≤ k * C.1.card) :
    Summable fun C : Shape => ((prob L β C.1).toReal : ℂ) * normalizedSum L β A C H := by
  apply Summable.of_eNorm
  simp_rw [eNorm_mul, Auxiliary93.enorm_real _ (prob_finite hβ _)]
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hA : 0 < (A.1.card : ℝ) := Nat.cast_pos.mpr A.2.card_pos
  refine ne_top_of_le_ne_top (ENNReal.mul_ne_top ((prob_sum hβ) ▸ ENNReal.one_ne_top)
    (ENNReal.div_ne_top hk (ENNReal.ofReal_pos.mpr (mul_pos (mul_pos (sq_pos_of_pos hG) hχ) hA)).ne')) ?_
  rw [← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun C => mul_le_mul_right (normalized_norm hβ hG A C H (hN C)) _

private theorem markedAt_series {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site)
    (f g : Set Site → ℂ) (b : ℝ≥0) (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) :
    markedAt L β f g A = series L β A (fun C E => f E * g C) := by
  funext C
  rw [markedAt, kernel_mark hL hβ A C f b hf, series, ← tsum_mul_right]
  exact tsum_congr fun _ => mul_assoc .. 

private theorem attach_ne_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Shape) : attachMoment L β A.1 1 ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (susceptibility_lt_top hβ).ne)
    (Auxiliary49.attachMoment_one_le hL β A.1)

private theorem test_atom_bound {f g : Set Site → ℂ} {b d : ℝ≥0}
    (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) (hg : ∀ E : Shape, ‖g E.1‖ ≤ d) (C E : Shape) :
    ‖f E.1 * g C.1‖ₑ ≤ ((b*d : ℝ≥0) : ℝ≥0∞) := by
  rw [eNorm_mul, ENNReal.coe_mul]
  gcongr
  · exact (ofReal_norm _).symm.le.trans (by simpa using ENNReal.ofReal_le_ofReal (hf E))
  · exact (ofReal_norm _).symm.le.trans (by simpa using ENNReal.ofReal_le_ofReal (hg C))

private theorem markedBlock_row {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (A : Shape)
    (f g : Set Site → ℂ) (b d : ℝ≥0) (hf : ∀ E : Shape, ‖f E.1‖ ≤ b)
    (hg : ∀ E : Shape, ‖g E.1‖ ≤ d) :
    markedBlock L β (fun _ E _ _ => f E) g A.1 =
      ∑' C : Shape, ((prob L β C.1).toReal : ℂ) * normalizedSum L β A C (markedAt L β f g A.1) := by
  let k : ℝ≥0∞ := (b * d : ℝ≥0) * attachMoment L β A.1 1
  have hN (C : Shape) : (∑' z : Site, ‖markedAt L β f g A.1 (z +ᵥ C.1)‖ₑ) ≤ k * C.1.card := by
    rw [markedAt_series hL hβ _ f g b hf]
    exact series_shift_bound hL hβ A C _ (test_atom_bound hf hg)
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hA : 0 < (A.1.card : ℝ) := Nat.cast_pos.mpr A.2.card_pos
  have hk : k ≠ ⊤ := ENNReal.mul_ne_top ENNReal.coe_ne_top (attach_ne_top hL hβ A)
  rw [markedBlock, finLift_coe, prob_vb_complex hβ _
    (k / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β * A.1.card))
    (ENNReal.div_ne_top hk (ENNReal.ofReal_pos.mpr (by positivity)).ne') _]
  · exact tsum_congr fun C => by rw [finLift_coe]; rfl
  · intro C
    rw [finLift_coe]
    exact normalized_norm hβ hG A C (markedAt L β f g A.1) (hN C)

private theorem cov_shift {g : Set Site → ℂ} {θ : UnitAddTorus (Fin 6)} (hc : IsCovariant θ g)
    (C : Finset Site) (z : Site) : g (↑(z +ᵥ C) : Set Site) = mFourier z θ * g C := by
  rw [← hc (C : Set Site) C.finite_toSet z]
  congr 1
  ext x
  simp [Set.mem_vadd_set]

private theorem residual_series {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {θ : UnitAddTorus (Fin 6)}
    (f g : Set Site → ℂ) (b : ℝ≥0) (hf : ∀ E : Shape, ‖f E.1‖ ≤ b) (hg : IsCovariant θ g)
    (A C : Shape) :
    (∑' p, residual L β θ f A C p) * g C.1 = normalizedSum L β A C
      (series L β A.1 (fun D E => (extra L β A.1 D E : ℂ) * (f E * g D))) := by
  have hs := (residual_test hL hβ θ f b hf A C).1
  rw [hs.tsum_prod, ← tsum_mul_right, normalizedSum, ← tsum_div_const]
  refine tsum_congr fun z => ?_
  rw [← tsum_mul_right, series, ← sum_shape (fun E => ((wt L β A.1 (z +ᵥ C.1) E).toReal : ℂ) *
    ((extra L β A.1 (z +ᵥ C.1) E : ℂ) * (f E * g (z +ᵥ C.1 : Finset Site)))) (by simp [wt]),
    ← tsum_div_const]
  exact tsum_congr fun E => by simp only [residual, cov_shift hg]; ring

end PositiveTwoContactKernelAndBoundary
end Auxiliary2975
end Z6
end
