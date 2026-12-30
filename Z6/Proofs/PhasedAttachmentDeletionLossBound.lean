module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.CovarianceSign
import Z6.Proofs.MarkedMixedEndPairForcingBound

/-! # Phased attachment deletion loss -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary542

/-- Deletion removes a measurable subevent of each connection event. -/
theorem deletion_event (L : ℕ) (β : ℝ≥0) (B U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    twoPointOff L β (B ∪ U) x y ≤ twoPointOff L β B x y ∧
    twoPointOff L β B x y - twoPointOff L β (B ∪ U) x y =
      percolationMeasure L β {ω | y ∈ clusterOff B ω x ∧ y ∉ clusterOff (B ∪ U) ω x} := by
  have hsub : {ω | y ∈ clusterOff (B ∪ U) ω x} ⊆ {ω | y ∈ clusterOff B ω x} :=
    fun ω hy => Auxiliary274.clusterOff_mono (Finset.subset_union_left : B ⊆ B ∪ U) ω x hy
  have hmeas : MeasurableSet {ω | y ∈ clusterOff (B ∪ U) ω x} :=
    (Auxiliary47.measurable_clusterOff' (B ∪ U) x) (measurableSet_mem y)
  exact ⟨measure_mono hsub, (measure_sdiff hsub hmeas.nullMeasurableSet
    (measure_ne_top (percolationMeasure L β) _)).symm⟩

/-- The unphased row sum is the first exterior moment, also in real values. -/
theorem row_hasSum {L : ℕ} {β : ℝ≥0} (B : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ)
    (h : offMoment L β B 1 x < ⊤) :
    HasSum (fun y => (twoPointOff L β B x y).toReal) (offMoment L β B 1 x).toReal := by
  rw [Auxiliary47.offMoment_one_eq_tsum_twoPointOff] at h ⊢
  rw [ENNReal.tsum_toReal_eq (fun y => ne_top_of_tsum_ne_top h.ne y)]
  exact (ENNReal.summable_toReal h.ne).hasSum

/-- Taking absolute values removes the phase. At zero the row sum is exact. -/
theorem increment (L : ℕ) (β : ℝ≥0) (B U : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ)
    (hx : offMoment L β (B ∪ U) 1 x ≤ offMoment L β B 1 x ∧ offMoment L β B 1 x < ⊤) :
    let d := (offMoment L β B 1 x).toReal - (offMoment L β (B ∪ U) 1 x).toReal
    (∀ k, ‖phasedDeletionIncrement L β B U x k‖ ≤ d) ∧
    phasedDeletionIncrement L β B U x 0 = (d : ℂ) := by
  have hs := (row_hasSum B x hx.2).sub (row_hasSum (B ∪ U) x (hx.1.trans_lt hx.2))
  constructor
  · intro k
    unfold phasedDeletionIncrement
    refine tsum_of_norm_bounded hs fun y => ?_
    have hy : 0 ≤ (twoPointOff L β B x y).toReal -
        (twoPointOff L β (B ∪ U) x y).toReal :=
      sub_nonneg.mpr (ENNReal.toReal_mono (measure_ne_top _ _) (deletion_event L β B U x y).1)
    rw [norm_mul, F16.latticePhase, Complex.norm_exp_I_mul_ofReal, one_mul,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hy]
  · unfold phasedDeletionIncrement
    rw [← hs.tsum_eq, Complex.ofReal_tsum]
    simp [F16.latticePhase]

end Auxiliary542

set_option linter.unusedVariables false in
/-- At zero it is L₁. -/
theorem phased_attachment_deletion_loss_bound_of_inputs
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (A C : Finset (Fin 6 → ℤ)) (hAC : Disjoint A C) (m : ℕ) (hm : 1 ≤ m),
      let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)
      let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
      let Lm := ℓ.toReal / normalizer
      let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
      (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
      ℓ < ⊤ ∧
      Summable (fun x => attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
      ℓ.toReal = ∑' x, attachWeight L A x *
        ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
      0 ≤ ℓ.toReal ∧
      mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
      (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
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
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (B U : Finset (Fin 6 → ℤ)) (hBU : Disjoint B U) (hB : B.Nonempty) :
    let f (k : EuclideanSpace ℝ (Fin 6)) :=
      fun x => (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)
    let unit := flowG L β * chiReal L β * B.card
    let loss := fun k => (∑' x, f k x) / (unit : ℂ)
    let μ := percolationMeasure L β
    (∀ x y, twoPointOff L β (B ∪ U) x y ≤ twoPointOff L β B x y ∧
      twoPointOff L β B x y - twoPointOff L β (B ∪ U) x y =
        μ {ω | y ∈ clusterOff B ω x ∧ y ∉ clusterOff (B ∪ U) ω x}) ∧
    0 < unit ∧ (∀ k, Summable (f k) ∧ ‖loss k‖ ≤ contactLoss L β 1 B U ∧
      (unit : ℂ) * loss k = ∑' x, f k x) ∧
    loss 0 = (contactLoss L β 1 B U : ℂ) := by
  intro f unit loss μ
  -- The event identity follows from deterministic inclusion. No conditional law or
  -- operator identity is needed for this bound on the explicit deletion kernel.
  clear h_cluster_conditioning_indep h_contactOperator_self_adjoint
  have hdel := h_exterior_deletion_loss_nonneg L hL β hβ B U hBU 1 le_rfl
  obtain ⟨hm, _, hs, -⟩ := hdel
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hu : 0 < unit :=
    mul_pos (mul_pos (Auxiliary274.flowG_pos hL hβ) hχ) (Nat.cast_pos.mpr hB.card_pos)
  have hnorm : contactLoss L β 1 B U = contactLossNum L β 1 B U / unit := by
    simp only [contactLoss, Nat.sub_self, pow_zero, mul_one, unit]
  refine ⟨Auxiliary542.deletion_event L β B U, hu, ?_, ?_⟩
  · intro k
    have hbound (x : Fin 6 → ℤ) : ‖f k x‖ ≤ attachWeight L B x *
        ((offMoment L β B 1 x).toReal - (offMoment L β (B ∪ U) 1 x).toReal) := by
      dsimp only [f]
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (attachWeight_nonneg L B x)]
      exact mul_le_mul_of_nonneg_left ((Auxiliary542.increment L β B U x (hm x)).1 (-k))
        (attachWeight_nonneg L B x)
    refine ⟨Summable.of_norm_bounded hs hbound, ?_,
      mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr hu.ne')⟩
    dsimp only [loss]
    rw [hnorm, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hu]
    exact div_le_div_of_nonneg_right (tsum_of_norm_bounded hs.hasSum hbound) hu.le
  · dsimp only [loss]
    rw [hnorm, Complex.ofReal_div, contactLossNum, Complex.ofReal_tsum]
    congr 1
    refine tsum_congr fun x => ?_
    dsimp only [f]
    rw [neg_zero, (Auxiliary542.increment L β B U x (hm x)).2, Complex.ofReal_mul]

end Z6
