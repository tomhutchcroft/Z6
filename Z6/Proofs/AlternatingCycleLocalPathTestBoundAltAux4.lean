module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.Rerooting
public import Z6.Proofs.AlternatingCycleLocalPathTestBoundAltAux2

/-!
# Capped volume marks

A test that ignores the vertex labels has the labelled weight with marks `a` equal to the product
of the cluster sizes to the powers `a` times the unmarked weight; a cap on the normalized volumes
then bounds the marked exposure measure by `c^n` times the unmarked one.
-/

@[expose] public section
open MeasureTheory
open scoped NNReal ENNReal
namespace Z6
namespace Auxiliary2984.AlternatingCycleLocalPathTestBound

theorem prod_tsum_w {n : ℕ} {X : Fin n → Type*} (w : (i : Fin n) → X i → ℝ≥0∞) :
    (∑' u : (i : Fin n) → X i, ∏ i, w i (u i)) = ∏ i, ∑' x, w i x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [← (Fin.consEquiv X).tsum_eq, tsum_prod']
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    simp_rw [ENNReal.tsum_mul_left, ih]
    exact ENNReal.tsum_mul_right

theorem count_marks {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Finset (Fin 6 → ℤ)) :
    (∑' v : (i : Fin n) → Fin (a i) → Fin 6 → ℤ,
      ∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) =
      ∏ i, ((A i).card : ℝ≥0∞) ^ a i := by
  classical
  rw [prod_tsum_w (fun i (v : Fin (a i) → Fin 6 → ℤ) =>
    ∏ s, if v s ∈ A i then (1 : ℝ≥0∞) else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_tsum_w (fun (_ : Fin (a i)) (x : Fin 6 → ℤ) => if x ∈ A i then (1 : ℝ≥0∞) else 0)]
  rw [tsum_eq_sum (s := A i) (fun x hx => ite_eq_right_iff.2 fun h => absurd h hx)]
  simp

theorem labelledWeight_marks (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (F0 : (Fin g.n → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) →
      (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) → ℝ≥0∞)
    (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    labelledWeight L g a (fun η A ℓ _ => F0 η A ℓ) η A =
      (∏ i, ((A i).card : ℝ≥0∞) ^ a i) *
        labelledWeight L g (fun _ => 0) (fun η A ℓ _ => F0 η A ℓ) η A := by
  classical
  have h0 := count_marks (fun _ : Fin g.n => 0) A
  simp only [pow_zero, Finset.prod_const_one] at h0
  unfold labelledWeight
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun ℓ => ?_
  have hL : ∀ b : Fin g.n → ℕ, (∑' v : (i : Fin g.n) → Fin (b i) → Fin 6 → ℤ,
      (∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
        ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) *
      (∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) * F0 η A ℓ) =
      (∏ e, if (ℓ e).1 ∈ A (g.ends e).1 ∧ (ℓ e).2 ∈ A (g.ends e).2 then
        ENNReal.ofReal (interaction L ((ℓ e).2 - (ℓ e).1)) else 0) * F0 η A ℓ *
        ∏ i, ((A i).card : ℝ≥0∞) ^ b i := by
    intro b
    simp_rw [mul_assoc, mul_comm (∏ i, ∏ s, _) (F0 η A ℓ), ← mul_assoc]
    rw [ENNReal.tsum_mul_left, ← count_marks b A, ← ENNReal.tsum_mul_left]
  rw [hL a, hL (fun _ => 0)]
  simp only [pow_zero, Finset.prod_const_one, mul_one]
  ring

/-- The 0/1 cap on the marked normalized volumes. -/
noncomputable def capInd (L : ℕ) (β : ℝ≥0) {n : ℕ} (a : Fin n → ℕ) (c : ℝ)
    (A : Fin n → Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  open Classical in ∏ j, if a j = 0 ∨ normalizedVolume L β (A j) ≤ c then 1 else 0

theorem marks_mul_capInd_le (L : ℕ) (β : ℝ≥0) {n : ℕ} (a : Fin n → ℕ) (c : ℝ)
    (hζ : 0 < zetaReal L β) (A : Fin n → Finset (Fin 6 → ℤ)) :
    (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * capInd L β a c A ≤
      ENNReal.ofReal (zetaReal L β * c) ^ (∑ i, a i) := by
  classical
  by_cases h : capInd L β a c A = 0
  · rw [h, mul_zero]; exact bot_le
  · have hj : ∀ j, a j = 0 ∨ normalizedVolume L β (A j) ≤ c := by
      intro j
      by_contra hn
      apply h
      unfold capInd
      exact Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right_iff.2 fun hh => absurd hh hn)
    have h1 : capInd L β a c A = 1 := by
      unfold capInd
      exact Finset.prod_eq_one fun j _ => ite_eq_left_iff.2 fun hh => absurd (hj j) hh
    rw [h1, mul_one, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun j _ => ?_
    rcases hj j with h0 | hz
    · rw [h0]; simp
    · refine pow_le_pow_left' ?_ _
      have hcard : ((A j).card : ℝ) ≤ zetaReal L β * c := by
        have : normalizedVolume L β (A j) = ((A j).card : ℝ) / zetaReal L β := by
          unfold normalizedVolume
          simp
        rw [this, div_le_iff₀ hζ] at hz
        linarith
      calc ((A j).card : ℝ≥0∞) = ENNReal.ofReal ((A j).card : ℝ) := by simp
        _ ≤ _ := ENNReal.ofReal_le_ofReal hcard

theorem labelledWeight_const_mul (L : ℕ) (g : ContactGraph) (b : Fin g.n → ℕ)
    (c : (Fin g.n → Finset (Fin 6 → ℤ)) → ℝ≥0∞)
    (F0 : (Fin g.n → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) →
      (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) → ℝ≥0∞)
    (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) :
    labelledWeight L g b (fun η A ℓ _ => c A * F0 η A ℓ) η A =
      c A * labelledWeight L g b (fun η A ℓ _ => F0 η A ℓ) η A := by
  classical
  unfold labelledWeight
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun ℓ => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  ring

theorem exposureSum_cap (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i : Fin g.n)
    (law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Prop)
    (η : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) → Fin g.n →
      Bond → Bool)
    (a : Fin g.n → ℕ) (c : ℝ) (hζ : 0 < zetaReal L β)
    (F0 : (Fin g.n → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) →
      (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) → ℝ≥0∞) :
    exposureSum L β g i law η a (fun η' A ℓ _ => capInd L β a c A * F0 η' A ℓ) ≤
      ENNReal.ofReal (zetaReal L β * c) ^ (∑ j, a j) *
        exposureSum L β g i law η (fun _ => 0) (fun η' A ℓ _ => F0 η' A ℓ) := by
  classical
  unfold exposureSum
  rw [← lintegral_const_mul' _ _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)]
  refine lintegral_mono fun ω => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun A => ?_
  by_cases h : law ω A ∧ (0 : Fin 6 → ℤ) ∈ A i
  · simp only [h, and_self, ite_true]
    rw [labelledWeight_marks L g a (fun η' A ℓ => capInd L β a c A * F0 η' A ℓ),
      labelledWeight_const_mul L g (fun _ => 0) (capInd L β a c) F0, ← mul_assoc,
      mul_div_assoc]
    exact mul_le_mul_left (marks_mul_capInd_le L β a c hζ A) _
  · simp [h]

theorem exposureUnit_marks (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (a : Fin g.n → ℕ)
    (hζ : 0 < zetaReal L β) :
    exposureUnit L β g a = exposureUnit L β g (fun _ => 0) * zetaReal L β ^ (∑ j, a j) := by
  unfold exposureUnit
  have h : zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2) =
      zetaReal L β ^ ((((∑ j : Fin g.n, (fun _ => 0) j : ℕ) : ℤ)) - 2) *
        zetaReal L β ^ (∑ j, a j) := by
    rw [← zpow_natCast, ← zpow_add₀ hζ.ne']
    congr 1
    simp only [Finset.sum_const_zero, Nat.cast_zero, Nat.cast_sum]
    ring
  rw [h]
  ring

theorem exposureIe_cap (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (i : Fin g.n)
    (a : Fin g.n → ℕ) (c : ℝ) (hc : 0 ≤ c) (hζ : 0 < zetaReal L β)
    (hu : 0 ≤ exposureUnit L β g (fun _ => 0))
    (F0 : (Fin g.n → Bond → Bool) → (Fin g.n → Finset (Fin 6 → ℤ)) →
      (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) → ℝ≥0∞)
    (hfin : exposureSum L β g i (lawIe g) (etaIe g) (fun _ => 0) (fun η' A ℓ _ => F0 η' A ℓ) ≠ ⊤) :
    exposureIe L β g i a (fun η' A ℓ _ => capInd L β a c A * F0 η' A ℓ) ≤
      c ^ (∑ j, a j) *
        exposureIe L β g i (fun _ => 0) (fun η' A ℓ _ => F0 η' A ℓ) := by
  have h := exposureSum_cap L β g i (lawIe g) (etaIe g) a c hζ F0
  have h1 := ENNReal.toReal_mono (ENNReal.mul_ne_top
    (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) hfin) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal (mul_nonneg hζ.le hc)] at h1
  unfold exposureIe
  rw [exposureUnit_marks L β g a hζ]
  have hz : 0 < zetaReal L β ^ (∑ j, a j) := pow_pos hζ _
  rcases hu.eq_or_lt with h0 | hpos
  · rw [← h0]; simp
  · calc _ ≤ ((zetaReal L β * c) ^ (∑ j, a j) * _) /
          (exposureUnit L β g (fun _ => 0) * zetaReal L β ^ (∑ j, a j)) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      _ = _ := by
        rw [mul_pow]
        field_simp
        rfl

end Auxiliary2984.AlternatingCycleLocalPathTestBound
end Z6
