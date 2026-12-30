module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Foundations.Rerooting
public import Z6.Proofs.MarkedTransformFactorizedEquationAux
public import Z6.Proofs.MarkedTransformFactorizedEquationAux2
import Z6.Foundations.Brackets
import Z6.Evolution.ContactoperatorSelfAdjointAux2

/-!
# Marked transform factorized equation: the merger term as a cluster inner product
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary807

theorem enorm_conj' (z : ℂ) : ‖(starRingEnd ℂ) z‖ₑ = ‖z‖ₑ := by
  simp [eNorm_eq_nnNorm]

theorem pkt_norm_le (L : ℕ) (f g : Set Site → ℂ) (A B : Set Site) :
    ‖Auxiliary45.pairKernelTerm L f g A B‖ₑ ≤ mergeRate L A B * ‖f A‖ₑ * ‖g B‖ₑ := by
  by_cases h : A.Finite ∧ B.Finite
  · unfold Auxiliary45.pairKernelTerm
    rw [ite_eq_left h]
    simp only [eNorm_mul, enorm_conj']
    have hreal : ‖((mergeRate L A B).toReal : ℂ)‖ₑ = ENNReal.ofReal (mergeRate L A B).toReal := by
      simp only [eNorm_eq_nnNorm, Complex.nnNorm_real]
      exact Real.eNorm_of_nonneg ENNReal.toReal_nonneg
    rw [hreal, mul_assoc]
    gcongr
    exact ENNReal.ofReal_toReal_le
  · unfold Auxiliary45.pairKernelTerm
    rw [ite_eq_right h, eNorm_zero]
    exact zero_le

theorem term_eq_inner {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (hindep : ∀ (A : Finset (Fin 6 → ℤ)) (E : Set (Bond → Bool)),
      MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} ∩
        closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (f g : Set Site → ℂ)
    (hfin : rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        ((A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B) *
          ‖conj (f A) * g B.1‖ₑ) < ⊤) :
    rootBracketComplex L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        ((((A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B).toReal : ℝ) : ℂ) *
          (conj (f A) * g B.1)) / ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ) =
      clusterInner L β f (contactOperator L β g) := by
  have hnorm : (∫⁻ ω,
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
        (B.1.encard : ℝ≥0∞) * ‖Auxiliary45.pairKernelTerm L f g (cluster ω 0) B.1‖ₑ
        ∂percolationMeasure L β) < ⊤ := by
    refine lt_of_le_of_lt ?_ hfin
    unfold rootBracket
    refine lintegral_mono_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
    set A := cluster ω 0 with hAdef
    have hA0 : (A.encard : ℝ≥0∞) ≠ 0 := by
      have : (0 : Fin 6 → ℤ) ∈ A := mem_cluster_self ω 0
      exact_mod_cast (Set.encard_pos.mpr ⟨0, this⟩).ne'
    rw [ENNReal.le_div_iff_mul_le (Or.inl hA0) (Or.inl hω), ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun B => ?_
    calc (B.1.encard : ℝ≥0∞) * ‖Auxiliary45.pairKernelTerm L f g A B.1‖ₑ * (A.encard : ℝ≥0∞)
        ≤ (B.1.encard : ℝ≥0∞) * (mergeRate L A B.1 * ‖f A‖ₑ * ‖g B.1‖ₑ) * (A.encard : ℝ≥0∞) := by
          gcongr
          exact pkt_norm_le L f g A B.1
      _ = _ := by
          simp only [eNorm_mul, enorm_conj']
          ring
  have hbridge := pairInner_eq_bracket hβ hG hχ hindep f g hnorm
  unfold clusterInner
  rw [hbridge, div_eq_inv_mul]
  congr 2
  funext ω A
  refine tsum_congr fun B => ?_
  rw [Auxiliary45.pairTerm_eq, ENNReal.toReal_mul, ENNReal.toReal_mul]
  push_cast
  ring

end Auxiliary807
end Z6

end
