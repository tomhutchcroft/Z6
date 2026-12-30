module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.Sec6
public import Z6.Proofs.BackwardAdditiveMarkDissipationAux
public import Z6.Proofs.TransportedAdmissibleMarkEnergyEstimateOfInputsHdAux
import all Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import Z6.Proofs.AdmissibleKernelSchurBoundsAux
import Z6.Proofs.MixedContactMassIncrementAux
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux

/-!
# Covariance and the pointwise bound of the transported mark

The restricted kernel `K⁺ v` is covariant, so the 2→∞ row bound of op:mixed at anchored shapes of
positive weight reaches every shape of positive probability. Backward averaging is an average over
subshapes of positive earlier probability, so it keeps the bound.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2342

open Auxiliary77 (Site Shape shift weight rep covariant shift_shift shift_zero)

/-- A backward-averaging coefficient vanishes at a subshape of zero earlier probability. -/
theorem coeff_zero_of_prob {L : ℕ} {s b : ℝ≥0} (A D : Shape) (hD : Auxiliary831.prob L s D = 0) :
    Auxiliary831.coeff L s b A D = 0 := by
  have h0 : Auxiliary120.coupling L s b (Prod.fst ⁻¹' Auxiliary150.atom ∅ D) = 0 := by
    rw [Auxiliary120.coupling, ← Set.prod_univ, Measure.prod_prod]
    change Auxiliary831.prob L s D * _ = 0
    rw [hD, zero_mul]
  have hJ : Auxiliary831.J L s b A D = 0 := by
    have h : Auxiliary120.coupling L s b (Auxiliary831.event A D) = 0 :=
      le_antisymm ((measure_mono (show Auxiliary831.event A D ⊆ Prod.fst ⁻¹' Auxiliary150.atom ∅ D from
        fun q hq => hq.2.1)).trans h0.le) (by positivity)
    simp [Auxiliary831.J, measureReal_def, h]
  rw [Auxiliary831.coeff_eq, hJ]
  simp

/-- Backward averaging keeps a bound that holds at every subshape of nonzero coefficient. -/
theorem back_bound {L : ℕ} {s b : ℝ≥0} {f : Shape → ℂ} {M : ℝ} (hM : 0 ≤ M)
    (hc : Auxiliary831.avg L s b) (hf : ∀ D, Auxiliary831.prob L s D ≠ 0 → ‖f D‖ ≤ M) (A : Shape) :
    ‖Auxiliary831.back L s b f A‖ ≤ M := by
  by_cases hp : percolationMeasure L b {ω | Auxiliary831.occurs A ω} = 0
  · simp [Auxiliary831.back, Auxiliary831.coeff, hp, hM]
  obtain ⟨hs, he, hn⟩ := hc A (pos_iff_ne_zero.mpr hp)
  have h (D : Shape) : ‖(Auxiliary831.coeff L s b A D : ℂ) * f D‖ ≤ Auxiliary831.coeff L s b A D * M := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hn D)]
    by_cases hD : Auxiliary831.prob L s D = 0
    · rw [coeff_zero_of_prob A D hD]; simp
    · exact mul_le_mul_of_nonneg_left (hf D hD) (hn D)
  have hs' : Summable fun D => Auxiliary831.coeff L s b A D * M := hs.mul_right M
  have h' := Summable.of_nonneg_of_le (fun _ => norm_nonneg _) h hs'
  refine (norm_tsum_le_tsum_norm h').trans ((h'.tsum_le_tsum h hs').trans_eq ?_)
  rw [tsum_mul_right, he, one_mul]

/-- A covariant function bounded at the anchored shapes of positive weight is bounded at every
shape of positive probability. -/
theorem cov_bound {L : ℕ} {s : ℝ≥0} (hs : (s : ℝ≥0∞) < criticalIntensity L) {a : Shape → Site}
    (ha : covariant a) {k : UnitAddTorus (Fin 6)} {f : Shape → ℂ} (hf : Auxiliary831.Cov k f) {M : ℝ}
    (hrow : ∀ A, 0 < weight L s a A → ‖f A‖ ≤ M) (D : Shape) (hD : Auxiliary831.prob L s D ≠ 0) :
    ‖f D‖ ≤ M := by
  have hrep : shift (rep a D) (a D) = D := by rw [rep, shift_shift, neg_add_cancel, shift_zero]
  have ha0 : a (rep a D) = 0 := by rw [rep, ha, add_neg_cancel]
  have hm := Auxiliary831.mass_eq hs ha (rep a D)
  simp only [ha0, ite_true] at hm
  have hp : Auxiliary831.prob L s (rep a D) = Auxiliary831.prob L s D := by
    have h := Auxiliary93.shapeProb_shift L s ∅ (rep a D).1 (a D)
    rw [Finset.image_empty, ← Auxiliary153.shift_image, hrep] at h
    exact h.symm
  rw [hp] at hm
  have hw : 0 < weight L s a (rep a D) := by
    by_contra hneg
    have hz : weight L s a (rep a D) = 0 :=
      le_antisymm (not_lt.mp hneg) ENNReal.toReal_nonneg
    have : Auxiliary831.mass L s a (rep a D) = 0 := by simp [Auxiliary831.mass, hz]
    exact hD (hm.symm.trans this)
  rw [← hrep, hf, norm_mul, Auxiliary77.phase_norm, one_mul]
  exact hrow _ hw

end Auxiliary2342
end Z6
