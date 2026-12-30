module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.TreeGraph

/-! # Bounds on the flow variables -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The subcritical flow bounds from the derivative bound and moment generator. -/
theorem flowG_flowV_bounds_of_inputs
    (h_chi_deriv_le_chi_sq : ∀ (L : ℕ) (_ : 1 ≤ L) (β : ℝ≥0)
        (_ : (β : ℝ≥0∞) < criticalIntensity L),
      DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
      derivWithin (chiReal L) (Set.Ici 0) β ≤ chiReal L β ^ 2)
    (h_moment_generator : ∀ (L : ℕ) (_ : 1 ≤ L) (β : ℝ≥0)
        (_ : (β : ℝ≥0∞) < criticalIntensity L),
      (∀ k : ℕ, 1 ≤ k →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
        HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
          ((rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              mergeRate L A B *
                (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                  ((A.encard : ℝ≥0∞) ^ (k + 1) +
                    ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
          (Set.Ici 0) β) ∧
      volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f A) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f B) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
      DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
      vRate L β = 3 * vbCov L β (attachRate L β 1)
        (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < flowG L β ∧ flowG L β ≤ 1 ∧ 0 < flowV L β ∧ flowV L β ≤ 1 := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hχ₂ := pow_pos hχ 2
  refine ⟨?_, ?_, flowV_pos hβ', ?_⟩
  · refine lt_of_le_of_ne (flowG_nonneg hβ') ?_
    intro hzero
    have hmean := (h_moment_generator L hL β hβ).2.1
    simp [volumeBiasedReal, finLift, attachRate, hzero.symm] at hmean
  · exact (div_le_one hχ₂).2 (h_chi_deriv_le_chi_sq L hL β hβ).2
  · have htree := volumeMoment_le_tree L β (k := 2) (by decide)
    change volumeMoment L β 2 ≤ (1 : ℕ) * susceptibility L β ^ 3 at htree
    simp only [Nat.cast_one, one_mul, volumeMoment_two] at htree
    have hm := ENNReal.toReal_mono (ENNReal.pow_ne_top (susceptibility_lt_top hβ).ne) htree
    rw [volumeSecondMoment_toReal_eq hβ, ENNReal.toReal_pow, ← chiReal_coe] at hm
    apply (div_le_one hχ₂).2
    apply le_of_mul_le_mul_left (a := chiReal L β) _ hχ
    simpa only [pow_succ, mul_comm] using hm

end Z6
