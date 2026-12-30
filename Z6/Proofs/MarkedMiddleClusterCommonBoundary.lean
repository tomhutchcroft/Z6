module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Marking the middle cluster at the common boundary

The deletion law gives the comparison at fixed lattice positions. For fixed endpoints, undoing the
overlap tilt costs at most an exponential in the size of the endpoint intersection. The unmarked
alternating kernel therefore controls the total mass of the remainder.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary169
open Auxiliary93

private theorem full_shape (L : ℕ) (β : ℝ≥0) (E : Finset Site) :
    percolationMeasure L β {ω | (E : Set Site) ∈ clusters ω} = shapeProb L β ∅ E := by
  have hempty (ω : Config) : clustersOff ∅ ω = clusters ω := by
    have hc : closeAt ∅ ω = ω := by funext e; simp [closeAt]
    ext S
    simp [clustersOff, clusters, hc, eq_comm]
  simp only [shapeProb, hempty]

private theorem reweight {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A C E : Finset Site) :
    shapeProb L β (A ∪ C) E =
      (if Disjoint A E ∧ Disjoint C E then
        shapeProb L β ∅ E *
          ENNReal.ofReal (Real.exp ((β : ℝ) *
            ((mergeRate L E A).toReal + (mergeRate L E C).toReal)))
       else 0) * closedFactor L β E (A ∩ C : Finset Site) := by
  by_cases hd : Disjoint A E ∧ Disjoint C E
  · have hu : Disjoint E (A ∪ C) := (Finset.disjoint_union_left.mpr hd).symm
    have hc : closedFactor L β E (A ∪ C : Finset Site) *
        closedFactor L β E (A ∩ C : Finset Site) *
        ENNReal.ofReal (Real.exp ((β : ℝ) *
          ((mergeRate L E A).toReal + (mergeRate L E C).toReal))) = 1 := by
      rw [Finset.coe_union, Finset.coe_inter, ← closedFactor_union_inter hL]
      unfold closedFactor
      rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
        ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add,
        neg_mul, neg_add_cancel, Real.exp_zero, ENNReal.ofReal_one]
    rw [ite_eq_left hd, shapeProb_delete hL β hu]
    exact (one_mul _).symm.trans ((congrArg (· * shapeProb L β (A ∪ C) E) hc.symm).trans
      (by unfold closedFactor; ac_rfl))
  · have hu : ¬ Disjoint E (A ∪ C) := fun h => hd (Finset.disjoint_union_left.mp h.symm)
    rw [ite_eq_right hd, zero_mul, shapeProb_eq_zero hu]

private theorem kernel_finite {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A C : Finset Site) :
    kernel L β A C < ⊤ := by
  refine lt_of_le_of_lt (b := (A.card : ℝ≥0∞) * C.card) ?_
    (ENNReal.mul_lt_top (by simp) (by simp))
  rw [← Auxiliary243.weight_sum hL A, ← Auxiliary243.weight_sum hL C, ← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun u => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun v => ?_
  exact mul_le_mul_left (mul_le_of_le_one_right bot_le (show twoPointOff L β (A ∪ C) u v ≤ 1 from
    prob_le_one (μ := percolationMeasure L β))) _

private theorem marked_bound {ι : Type*} (w : ι → ℝ≥0∞) (hw : (∑' i, w i) < ⊤)
    (b : ℝ≥0) (f : ι → ℂ) (hf : ∀ i, ‖f i‖ ≤ b) :
    Summable (fun i => ((w i).toReal : ℂ) * f i) ∧
      ‖∑' i, ((w i).toReal : ℂ) * f i‖ₑ ≤ b * ∑' i, w i := by
  have hsum : (∑' i, ‖((w i).toReal : ℂ) * f i‖ₑ) ≤ b * ∑' i, w i := by
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i => ?_
    rw [eNorm_mul, enorm_real (w i) (ne_top_of_le_ne_top hw.ne (le_tsum w i)), mul_comm,
      ← ofReal_norm]
    exact mul_le_mul_left ((ENNReal.ofReal_le_ofReal (hf i)).trans_eq
      ENNReal.ofReal_coe_nnreal) _
  exact ⟨(tsum_eNorm_ne_top_iff_summable_norm.mp
    (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hw.ne) hsum)).of_norm,
    eNorm_tsum_le_tsum_eNorm.trans hsum⟩

private theorem untilt_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0)
    (S E : Finset Site) (a : ℝ≥0∞) :
    a * (1 - closedFactor L β E S) ≤
      ENNReal.ofReal (Real.exp ((β : ℝ) * S.card)) * (a * closedFactor L β E S) := by
  have hr : (mergeRate L E S).toReal ≤ S.card := by
    rw [Auxiliary45.mergeRate_symm]
    simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top _)
      (Auxiliary243.mergeRate_le_card hL S E)
  have hinv : 1 ≤ ENNReal.ofReal (Real.exp ((β : ℝ) * S.card)) * closedFactor L β E S := by
    rw [closedFactor, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← ENNReal.ofReal_one, neg_mul, ← sub_eq_add_neg, ← mul_sub]
    exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr
      (mul_nonneg β.coe_nonneg (sub_nonneg.mpr hr)))
  rw [mul_left_comm]
  exact mul_le_mul_right (le_trans tsub_le_self hinv) _

end Auxiliary169

set_option linter.unusedVariables false in
/-- The identities are at actual lattice positions, before Fourier transformation. Both kernels have
the same two contact weights. -/
theorem marked_middle_cluster_common_boundary_of_inputs
    (h_contact_operator_boundary_form : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
    (f : Set (Fin 6 → ℤ) → ℂ)
    (hf : ∀ (z : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + z) '' A) = mFourier z θ * f A)
    (hf₂ : volumeBiased L β (fun A => (‖f A‖₊ : ℝ≥0∞) ^ 2) < ⊤),
    let G := flowG L β
    let χ := chiReal L β
    let kernel (A B : Finset (Fin 6 → ℤ)) :=
      ∑' (u : Fin 6 → ℤ) (v : Fin 6 → ℤ),
        ENNReal.ofReal (attachWeight L A u) * twoPointOff L β (A ∪ B) u v *
          ENNReal.ofReal (attachWeight L B v)
    let summand (A B : Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ) :=
      ((kernel A (B.image (· + z))).toReal : ℂ) * mFourier z θ * f (B : Set (Fin 6 → ℤ))
    let applyKernel (A B : Finset (Fin 6 → ℤ)) :=
      (∑' z, summand A B z) / ((G ^ 2 * χ * A.card * B.card : ℝ) : ℂ)
    let 𝓑 := finLift fun A =>
      volumeBiasedComplex L β (fun _ B => finLift (applyKernel A) B)
    let boundaryWeight (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
      1 - Real.exp (-((β : ℝ) * (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal))
    let integrand (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
      conj (f q.2.1) * f q.2.2 * (boundaryWeight q : ℂ)
    let diff (A : Set (Fin 6 → ℤ)) :=
      conj (f A) * (contactOperator L β (contactOperator L β f) A - 𝓑 A)
    let weighted (F : Set (Fin 6 → ℤ) → ℂ) (ω : Bond → Bool) :=
      (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)
    let contactTerm (g : Set (Fin 6 → ℤ) → ℂ) (A : Finset (Fin 6 → ℤ))
        (ω : Bond → Bool) (B : clustersOff A ω) :=
      (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ) *
        ((mergeRate L A B).toReal : ℂ) * g B
    (∀ A B : Finset (Fin 6 → ℤ), Summable (summand A B)) ∧
    (∀ (g : Set (Fin 6 → ℤ) → ℂ), g = f ∨ g = contactOperator L β f →
      ∀ A : Finset (Fin 6 → ℤ),
        (∀ᵐ ω ∂percolationMeasure L β, Summable (contactTerm g A ω)) ∧
        Integrable (fun ω => ∑' B, contactTerm g A ω B) (percolationMeasure L β)) ∧
    (∀ A : Finset (Fin 6 → ℤ),
      Integrable (weighted (finLift (applyKernel A))) (percolationMeasure L β)) ∧
    Integrable (weighted diff) (percolationMeasure L β) ∧
    Integrable integrand (boundaryMeasure L β) ∧
    (volumeBiasedComplex L β (fun _ A => diff A) =
      ∫ q, integrand q ∂boundaryMeasure L β) ∧
    boundaryMass L β =
      ∫⁻ q, ENNReal.ofReal (boundaryWeight q) ∂boundaryMeasure L β)
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
    percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
      percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
        percolationMeasure L β (closeAt A ⁻¹' E))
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
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let μ := percolationMeasure L β
        let middle := fun (A C E : Finset (Fin 6 → ℤ)) =>
          μ {ω | (E : Set (Fin 6 → ℤ)) ∈ clustersOff (A ∪ C) ω}
        let individual := fun (A C E : Finset (Fin 6 → ℤ)) =>
          if Disjoint A E ∧ Disjoint C E then
            μ {ω | (E : Set (Fin 6 → ℤ)) ∈ clusters ω} *
              ENNReal.ofReal (Real.exp ((β : ℝ) * ((mergeRate L E A).toReal + (mergeRate L E C).toReal)))
          else 0
        let tilt := fun (A C E : Finset (Fin 6 → ℤ)) =>
          ENNReal.ofReal (Real.exp (-(β : ℝ) * (mergeRate L E (A ∩ C)).toReal))
        let R := fun (A C E : Finset (Fin 6 → ℤ)) =>
          individual A C E * (1 - tilt A C E) * mergeRate L A E * mergeRate L E C
        (∀ A C E, middle A C E = individual A C E * tilt A C E ∧
          (individual A C E - middle A C E) * mergeRate L A E * mergeRate L E C = R A C E) ∧
        (∀ A C, ∀ (b : ℝ≥0) (f : Finset (Fin 6 → ℤ) → ℂ),
          (∀ E, ‖f E‖ ≤ b) →
          Summable (fun E => ((R A C E).toReal : ℂ) * f E) ∧
          ‖∑' E, ((R A C E).toReal : ℂ) * f E‖ₑ ≤ b * ∑' E, R A C E) ∧
        (∫⁻ q, overlapFactor L β q ∂boundaryMeasure L β) = boundaryMass L β ∧
        volumeBiased L β (boundaryOverlapWeight L β) = boundaryMass L β := by
  refine ⟨1, ?_⟩
  intro L hL T _ β hβ _ _ μ middle individual tilt R
  -- The deletion law already encodes the conditioning needed at fixed positions.
  have compare (A C E) : middle A C E = individual A C E * tilt A C E := by
    unfold middle individual μ tilt
    rw [Auxiliary169.full_shape, ← Finset.coe_inter]
    exact Auxiliary169.reweight hL β A C E
  refine ⟨?_, ?_, rfl, ?_⟩
  · intro A C E
    have hi : individual A C E ≠ ⊤ := by
      unfold individual μ
      split
      · exact ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top
      · exact ENNReal.zero_ne_top
    refine ⟨compare A C E, ?_⟩
    unfold R
    rw [compare, ENNReal.mul_sub (fun _ _ => hi), mul_one]
  · intro A C
    refine Auxiliary169.marked_bound (R A C) ?_
    let k := ENNReal.ofReal (Real.exp ((β : ℝ) * (A ∩ C).card))
    refine lt_of_le_of_lt (b := k * Auxiliary93.kernel L β A C) ?_
      (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (Auxiliary169.kernel_finite hL β A C))
    rw [Auxiliary93.kernel_expand hβ, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun E => ?_
    calc
      R A C E ≤ k * middle A C E * mergeRate L A E * mergeRate L E C := by
        unfold R
        rw [compare]
        unfold tilt
        rw [← Finset.coe_inter]
        exact mul_le_mul_left (mul_le_mul_left
          (Auxiliary169.untilt_le hL β (A ∩ C) E (individual A C E)) _) _
      _ = _ := by
        rw [Auxiliary45.mergeRate_symm L (E : Set (Fin 6 → ℤ)) C]
        simp only [middle, μ, Auxiliary93.shapeProb, mul_assoc]
  · simpa only [mul_one, one_mul] using!
      volumeBiased_boundaryOverlapWeight_mul hβ (fun _ => 1) (fun _ _ => rfl)

end Z6
