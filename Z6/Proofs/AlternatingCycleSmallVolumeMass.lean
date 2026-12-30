module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Proofs.AlternatingCycleSmallVolumeMassAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.FourierVarianceThresholds

/-! # Small alternating clusters -/

public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
open Auxiliary170 Auxiliary1034

private theorem energy_scale {B B' c x G : ℝ} (hB' : 0 ≤ B') (hB : B' ≤ B)
    (hc : 0 < c) (hx : 0 < x) (hx₁ : x ≤ 1) (hG : c * x ≤ G) :
    B' * G ^ (-(3 : ℤ)) ≤ (Real.sqrt (B * c⁻¹ ^ 3) * x ^ (-2 : ℝ)) ^ 2 := by
  have hB₀ : 0 ≤ B := hB'.trans hB
  have hG' : 0 < G := (mul_pos hc hx).trans_le hG
  have hinv : G⁻¹ ≤ c⁻¹ * x⁻¹ := by
    rw [← mul_inv]
    exact inv_anti₀ (mul_pos hc hx) hG
  have hxinv : 1 ≤ x⁻¹ := by simpa using inv_anti₀ hx hx₁
  rw [zpow_neg, zpow_ofNat, ← inv_pow, Real.rpow_neg hx.le, Real.rpow_two, ← inv_pow,
    mul_pow, Real.sq_sqrt (by positivity : 0 ≤ B * c⁻¹ ^ 3), ← pow_mul]
  calc
    _ ≤ B * (c⁻¹ * x⁻¹) ^ 3 :=
      mul_le_mul hB (pow_le_pow_left₀ (inv_nonneg.mpr hG'.le) hinv _) (by positivity)
        (hB'.trans hB)
    _ = (B * c⁻¹ ^ 3) * (x⁻¹)^3 := by rw [mul_pow, mul_assoc]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hxinv (by decide)) (by positivity)

private theorem tail_scale {x ν D C : ℝ} {Q n : ℕ} (hx : 0 < x) (hx₁ : x ≤ 1)
    (hD : 0 ≤ D) (hC : 0 ≤ C) (hQ : 1 ≤ ν * Q - 2 * n) :
    x ^ (ν * Q) * ((D * x ^ (-2 : ℝ))^n * C) ≤ D^n * C * x := by
  rw [mul_pow, ← Real.rpow_mul_natCast hx.le]
  calc
    _ = (D^n * C) * (x ^ (ν * Q) * x ^ ((-2 : ℝ) * n)) := by ring
    _ = (D^n * C) * x ^ (ν * Q - 2 * n) := by rw [← Real.rpow_add hx]; ring_nf
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (by simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_ge hx hx₁ hQ) (by positivity)

private theorem site_products {m : ℕ} (j : Fin m) (A : Tuple m) (f : Finset Site → ℝ≥0∞) :
    (∏ i : Fin (2*m), if (ContactGraph.cycle m).odd i then 1 else if half i = j then f (A i) else 1) =
        f (A (even j)) ∧
      (∏ i : Fin (2*m), if (ContactGraph.cycle m).odd i then (if half i = j then f (A i) else 1) else 1) =
        f (A (odd j)) := by
  constructor
  · rw [← Fintype.prod_ite_eq' (even j) (fun i => f (A i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h := (split_test j i).1
    by_cases hi : (ContactGraph.cycle m).odd i = true
    · rw [ite_eq_left hi] at h ⊢
      rw [ite_eq_right (fun hj => h.mpr hj)]
    · rw [ite_eq_right hi] at h ⊢
      by_cases hj : half i = j
      · rw [ite_eq_left hj, ite_eq_left (h.mp hj)]
      · rw [ite_eq_right hj, ite_eq_right (fun he => hj (h.mpr he))]
  · rw [← Fintype.prod_ite_eq' (odd j) (fun i => f (A i))]
    refine Finset.prod_congr rfl fun i _ => ?_
    have h := (split_test j i).2
    by_cases hi : (ContactGraph.cycle m).odd i = true
    · rw [ite_eq_left hi] at h ⊢
      by_cases hj : half i = j
      · rw [ite_eq_left hj, ite_eq_left (h.mp hj)]
      · rw [ite_eq_right hj, ite_eq_right (fun he => hj (h.mpr he))]
    · rw [ite_eq_right hi] at h ⊢
      rw [ite_eq_right (fun hj => h.mpr hj)]

private theorem unmarked_normalized {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) :
    vol (m := m) L β 0 0 = normalizedMass (m := m) L β (fun _ => ∏ i : Fin (2*m),
      if (ContactGraph.cycle m).odd i then (1 : ℝ≥0∞) * ((1 : ℝ≥0) : ℝ≥0∞) else 1) := by
  have h : (fun _ : Fin (2*m) => volumeMark L β 0) = fun _ _ => 1 := by
    funext i A
    simp [volumeMark]
  simpa only [vol, degrees, Pi.zero_apply, ite_self, h, ENNReal.coe_one, mul_one]
    using (normalized_prod (m := m) L β (fun _ _ => 1)).symm

private theorem bound_site_moment {m k : ℕ} [NeZero m] [NeZero (k+k)] (hm : k+k+2 ≤ m)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {D : ℝ} (hD : 0 ≤ D) {q : ℕ} (hzero : Bounds L β 0 0 D)
    (heven : Bounds L β q 0 D) (hodd : Bounds L β 0 q D) (i : Fin (2*m)) :
    normalizedMass L β (fun A => volumeMark L β q (A i)) ≤
      ENNReal.ofReal (D^(m-(k+k))) * vol (m := k+k) L β 0 0 := by
  let F (j : Fin (2*m)) := normalizedMass L β (fun A => volumeMark L β q (A j))
  have hs : spike (half i) 0 = 0 := by funext j; simp [spike]
  rcases site_parity i with hi | hi
  · calc
      F i = F (even (half i)) := congrArg F hi
      _ = vol L β (spike (half i) q) 0 := (marked_site L β q (half i)).1.symm
      _ ≤ _ := by simpa only [hs] using
        high_moment (m := m) (k := k) (a := q) (b := 0) hm hL hb (half i) hD hzero heven
  · calc
      F i = F (odd (half i)) := congrArg F hi
      _ = vol L β 0 (spike (half i) q) := (marked_site L β q (half i)).2.symm
      _ ≤ _ := by simpa only [hs] using
        high_moment (m := m) (k := k) (a := 0) (b := q) hm hL hb (half i) hD hzero hodd

-- For a positive number of marks, a high moment of the largest volume bounds the tail.
private theorem cap_estimate {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (a : Fin (2*m) → ℕ) (hn : ∑ i, a i ≤ 4)
    {x ν : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (hν : 0 ≤ ν) (Q : ℕ)
    {Ctail : ℝ}
    (hTail : 0 < ∑ i, a i → ∀ i : Fin (2*m),
      ENNReal.ofReal (x ^ (ν*Q)) * normalizedMass L β (fun A => volumeMark L β (Q+4) (A i)) ≤
        ENNReal.ofReal (Ctail * x))
    (F : Tuple m → ℝ≥0∞) (f : Finset Site → ℝ≥0∞) (U : ℝ≥0∞)
    (hF : ∀ A, F A ≤ 1 ∧ F A ≤ ∑ i, f (A i))
    (hf : ∀ i : Fin (2*m), normalizedMass L β (fun A => f (A i)) ≤ U) :
    normalizedMass L β (fun A => marks L β a A * F A) ≤
      ENNReal.ofReal (x ^ (-4*ν)) * ((2*m : ℕ) * U) + ENNReal.ofReal ((↑(2*m : ℕ) : ℝ) * Ctail * x) := by
  let V := fun (i : Fin (2*m)) (A : Tuple m) => f (A i)
  have hsum : (∑ i, normalizedMass L β (V i)) ≤ (2*m : ℕ) * U := by
    simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
      Finset.sum_le_sum (s := (Finset.univ : Finset (Fin (2*m)))) (fun i _ => hf i)
  by_cases ha₀ : ∑ i, a i = 0
  · have hzeroMark (A : Tuple m) : marks L β a A = 1 := by
      have ha' : ∀ i, a i = 0 := fun i => Nat.eq_zero_of_le_zero
        ((Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans_eq ha₀)
      simp [marks, ha', volumeMark]
    refine (normalized_le L β _ (ENNReal.ofReal (x ^ (-4*ν))) 0 V (fun _ _ => 0) (fun A => ?_)).trans ?_
    · rw [hzeroMark, one_mul, zero_mul, add_zero]
      exact (hF A).2.trans (le_mul_of_one_le_left' (by
        simpa only [← ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal
          (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx₁ (by linarith : -4 * ν ≤ 0))))
    · simp only [zero_mul, add_zero]
      exact le_add_right (mul_le_mul_right hsum _)
  · let W := fun (i : Fin (2*m)) (A : Tuple m) => volumeMark L β (Q+4) (A i)
    refine (normalized_le L β _ (ENNReal.ofReal (x ^ (-4*ν))) (ENNReal.ofReal (x ^ (ν*Q)))
      V W (fun A => ?_)).trans (add_le_add (mul_le_mul_right hsum _) ?_)
    · exact capped_product a hn (fun i => normalizedVolume L β (A i))
        (fun _ => div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg))
        hx hx₁ hν Q (F A) (V · A) (hF A).1 (hF A).2
    · rw [Finset.mul_sum]
      calc
        _ ≤ ∑ _i : Fin (2*m), ENNReal.ofReal (Ctail * x) :=
          Finset.sum_le_sum fun i _ => hTail (Nat.pos_of_ne_zero ha₀) i
        _ = _ := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]
          rw [ENNReal.ofReal_mul (Nat.cast_nonneg (2*m)), ENNReal.ofReal_natCast]

end Z6
