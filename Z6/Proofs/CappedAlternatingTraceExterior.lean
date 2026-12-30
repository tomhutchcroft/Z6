module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec5
public import Z6.Defs.EntryStanding
import all Z6.Proofs.CappedAlternatingTraceExteriorAux
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Exterior frequencies of the capped alternating trace

Two ordinary factors provide a square-integral bound. The operator norms of the remaining factors
give the exterior power.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6.Auxiliary2975.CappedAlternatingTraceExterior

private theorem trace_factor {m : ℕ} [NeZero m] {S : Finset (Fin m)} {j : Fin m}
    (hj : j ∈ S) (hj' : j+1 ∈ S) (hne : j ≠ j+1)
    (C : Fin m → ℝ≥0∞) (R q : ℝ≥0∞) :
    C (j+1) * C j * (∏ i ∈ (Finset.univ.erase j).erase (j+1), C i * (R * (if i ∈ S then q else 1))) =
      (∏ i, C i) * R ^ (m-2) * q ^ (S.card-2) := by
  classical
  let T := (Finset.univ.erase j).erase (j+1)
  have hjall : j ∈ (Finset.univ : Finset (Fin m)) := Finset.mem_univ _
  have hj'all : j+1 ∈ Finset.univ.erase j := by simp [hne.symm]
  have hc : T.card = m-2 := by
    dsimp only [T]
    rw [Finset.card_erase_of_mem hj'all, Finset.card_erase_of_mem hjall, Finset.card_univ,
      Fintype.card_fin]
    omega
  have hh : (∏ i ∈ T, C i) * C (j+1) * C j = ∏ i, C i := by
    dsimp only [T]
    rw [Finset.prod_erase_mul _ _ hj'all, Finset.prod_erase_mul _ _ hjall]
  have hTs : (T.filter (· ∈ S)) = (S.erase j).erase (j+1) := by
    ext i
    simp [T, and_assoc]
  have hT : (T.filter (· ∈ S)).card = S.card - 2 := by
    rw [hTs, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hne.symm, hj'⟩), Finset.card_erase_of_mem hj]
    omega
  change C (j+1) * C j * (∏ i ∈ T, C i * (R * (if i ∈ S then q else 1))) = _
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, hc,
    ← Finset.prod_filter, Finset.prod_const, hT, ← hh]
  ac_rfl

private theorem sandwich_energy {X : Type*} (w : X → ℝ) (g : X → Prop)
    (f : X → ℂ) (K : X → X → ℂ) {C : ℝ} (_hC : 0 ≤ C) (hf : ∀ A, ‖f A‖ ≤ C) :
    Auxiliary170.halfPow (kernelEnergy w (fun A B => if g A ∧ g B then f A * K A B else 0)) ≤
      ENNReal.ofReal C * Auxiliary170.halfPow (kernelEnergy w K) := by
  have h (A B : X) :
      ‖(if g A ∧ g B then f A * K A B else 0)‖ₑ ≤ ENNReal.ofReal C * ‖K A B‖ₑ := by
    split_ifs
    · have hf' : ‖f A‖ₑ ≤ ENNReal.ofReal C := by
        rw [← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hf A)
      rw [eNorm_mul]
      exact mul_le_mul_left hf' _
    · simp
  have he : kernelEnergy w (fun A B => if g A ∧ g B then f A * K A B else 0) ≤
      ENNReal.ofReal C ^ 2 * kernelEnergy w K := by
    unfold kernelEnergy
    simp only [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun A => tsum_le_tsum fun B => ?_
    rw [mul_left_comm, ← mul_pow]
    exact mul_le_mul_right (pow_le_pow_left' (h A B) 2) _
  refine (ENNReal.rpow_le_rpow he (by norm_num : (0 : ℝ) ≤ 1/2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast_mul]
  norm_num [Auxiliary170.halfPow]

private theorem ordinaryEnergy_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    kernelEnergy (shapeWeight L β) (ordinaryBlock L β θ) =
      volumeBiased L β (finLift fun A => volumeBiased L β (finLift fun C =>
        ‖(∑' z : Site, mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A
          (C.image (· + z))) /
          ((flowG L β ^ 2 * chiReal L β * A.card * C.card : ℝ) : ℂ)‖ₑ ^ 2)) := by
  simp only [kernelEnergy, weight_ofReal, Auxiliary1034.prob_eval hb, finLift_coe]
  refine tsum_congr fun A => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun C => ?_
  rw [mul_assoc]
  congr 1
  have he : ordinaryBlock L β θ A C =
      (∑' z : Site, mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val
        (C.val.image (· + z))) /
        ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ) := by
    unfold ordinaryBlock weightedBlock
    congr 1
    refine tsum_congr fun (z : Site) => ?_
    rw [Auxiliary170.image_eq_vadd]
    exact congrArg (mFourier z θ * ·) (ordinary_coeff hL hb A (shiftShape C z))
  simp only [he]

end Z6.Auxiliary2975.CappedAlternatingTraceExterior

end
