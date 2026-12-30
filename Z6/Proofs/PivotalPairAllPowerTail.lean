module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Foundations.FlowVariables

/-!
# All-power tail of the pair-law variable Xi

cyc:pair-tails#volume-tail, cyc:pair-tails#rate-tail, cyc:pair-tails#pivotal-tail and base:window
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1006

/-- The `r`-th power of a finite sum of the pieces of `Xi`. -/
lemma xi_rpow_le (n : ℕ) (a b c : ℝ≥0∞) (N : Fin n → ℝ≥0∞) {r : ℝ} (hr : 1 ≤ r) :
    (1 + a + b + c + ∑ k, N k) ^ r ≤
      ((n + 4 : ℕ) : ℝ≥0∞) ^ (r - 1) * (1 + a ^ r + b ^ r + c ^ r + ∑ k, N k ^ r) := by
  have h := ENNReal.rpow_sum_le_const_mul_sum_rpow (Finset.univ : Finset (Fin 4 ⊕ Fin n))
    (Sum.elim ![1, a, b, c] N) hr
  simp only [Fintype.sum_sum_type, Fin.sum_univ_four, Finset.card_univ, Fintype.card_sum,
    Fintype.card_fin, Sum.elim_inl, Sum.elim_inr] at h
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, ENNReal.one_rpow] at h
  rw [add_comm 4 n] at h
  simpa [add_assoc] using h

/-- Integral of the `r`-th power of `Xi` against a measure on the shape and mark space. -/
lemma lintegral_xi_rpow_le (n : ℕ)
    (μ : Measure ((ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin n → ℝ≥0∞))) {r : ℝ} (hr : 1 ≤ r)
    (A0 A1 A2 A3 : ℝ≥0∞)
    (h0 : ∫⁻ _, (1 : ℝ≥0∞) ∂μ ≤ A0)
    (h1 : ∫⁻ p, p.1.1 ^ r ∂μ ≤ A1) (h1' : ∫⁻ p, p.1.2.1 ^ r ∂μ ≤ A1)
    (h2 : ∫⁻ p, p.1.2.2 ^ r ∂μ ≤ A2) (h3 : ∀ k : Fin n, ∫⁻ p, (p.2 k) ^ r ∂μ ≤ A3) :
    ∫⁻ p, (1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ k, p.2 k) ^ r ∂μ ≤
      ((n + 4 : ℕ) : ℝ≥0∞) ^ (r - 1) * (A0 + A1 + A1 + A2 + n * A3) := by
  have hfin : ((n + 4 : ℕ) : ℝ≥0∞) ^ (r - 1) ≠ ⊤ := by
    apply ENNReal.rpow_ne_top_of_nonneg (by linarith) (by simp)
  calc ∫⁻ p, (1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ k, p.2 k) ^ r ∂μ
      ≤ ∫⁻ p, ((n + 4 : ℕ) : ℝ≥0∞) ^ (r - 1) *
          (1 + p.1.1 ^ r + p.1.2.1 ^ r + p.1.2.2 ^ r + ∑ k, p.2 k ^ r) ∂μ :=
        lintegral_mono fun p => xi_rpow_le n _ _ _ _ hr
    _ = ((n + 4 : ℕ) : ℝ≥0∞) ^ (r - 1) *
          ∫⁻ p, (1 + p.1.1 ^ r + p.1.2.1 ^ r + p.1.2.2 ^ r + ∑ k, p.2 k ^ r) ∂μ :=
        lintegral_const_mul' _ _ hfin
    _ ≤ _ := by
        gcongr
        have m1 : Measurable fun p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin n → ℝ≥0∞) => p.1.1 ^ r := by
          fun_prop
        have m2 : Measurable fun p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin n → ℝ≥0∞) => p.1.2.1 ^ r := by
          fun_prop
        have m3 : Measurable fun p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin n → ℝ≥0∞) => p.1.2.2 ^ r := by
          fun_prop
        have m4 : ∀ k : Fin n,
            Measurable fun p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin n → ℝ≥0∞) => p.2 k ^ r := by
          intro k; fun_prop
        have e5 := lintegral_add_left (μ := μ)
          (f := fun p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin n → ℝ≥0∞) =>
            1 + p.1.1 ^ r + p.1.2.1 ^ r + p.1.2.2 ^ r)
          (((measurable_const.add m1).add m2).add m3) (fun p => ∑ k, p.2 k ^ r)
        have e4 := lintegral_add_left (μ := μ)
          (f := fun p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin n → ℝ≥0∞) => 1 + p.1.1 ^ r + p.1.2.1 ^ r)
          ((measurable_const.add m1).add m2) (fun p => p.1.2.2 ^ r)
        have e3 := lintegral_add_left (μ := μ)
          (f := fun p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin n → ℝ≥0∞) => 1 + p.1.1 ^ r)
          (measurable_const.add m1) (fun p => p.1.2.1 ^ r)
        have e2 := lintegral_add_left (μ := μ)
          (f := fun p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin n → ℝ≥0∞) => (1 : ℝ≥0∞))
          measurable_const (fun p => p.1.1 ^ r)
        have e6 := lintegral_finsetSum (μ := μ) Finset.univ
          (f := fun (k : Fin n) (p : (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin n → ℝ≥0∞)) => p.2 k ^ r)
          (fun k _ => m4 k)
        rw [e5, e4, e3, e2, e6]
        gcongr
        exact (Finset.sum_le_sum fun k _ => h3 k).trans
          (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul])

/-- Pointwise Markov step for the truncated power of `Xi`. -/
lemma pointwise_tail (x y : ℝ≥0∞) (hy : y ≤ x) (hx1 : 1 ≤ x) (lam ν q aY j r G aG : ℝ)
    (hlam : 0 < lam) (hq : 0 ≤ q) (haY : 0 ≤ aY) (hj : 0 ≤ j) (hr : q + aY + j ≤ r) :
    (if ENNReal.ofReal (lam ^ (-ν)) < x then
        x ^ q * y ^ aY * ENNReal.ofReal (G⁻¹ ^ aG) else 0) ≤
      ENNReal.ofReal (lam ^ (ν * j)) * ENNReal.ofReal (G⁻¹ ^ aG) * x ^ r := by
  split_ifs with h
  · have hy' : y ^ aY ≤ x ^ aY := ENNReal.rpow_le_rpow hy haY
    have h1 : x ^ q * y ^ aY ≤ x ^ (q + aY) := by
      rw [ENNReal.rpow_add_of_nonneg _ _ hq haY]
      gcongr
    have hone : ENNReal.ofReal (lam ^ (ν * j)) * ENNReal.ofReal ((lam ^ (-ν)) ^ j) = 1 := by
      rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _), ← Real.rpow_mul hlam.le,
        ← Real.rpow_add hlam]
      simp
    have hs : ENNReal.ofReal (lam ^ (-ν)) ^ j ≤ x ^ j := ENNReal.rpow_le_rpow h.le hj
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hlam.le _) hj] at hs
    have h2 : x ^ (q + aY) ≤ ENNReal.ofReal (lam ^ (ν * j)) * x ^ (q + aY + j) := by
      calc x ^ (q + aY) = x ^ (q + aY) * (ENNReal.ofReal (lam ^ (ν * j)) *
            ENNReal.ofReal ((lam ^ (-ν)) ^ j)) := by rw [hone, mul_one]
        _ ≤ x ^ (q + aY) * (ENNReal.ofReal (lam ^ (ν * j)) * x ^ j) := by gcongr
        _ = ENNReal.ofReal (lam ^ (ν * j)) * x ^ (q + aY + j) := by
            rw [ENNReal.rpow_add_of_nonneg _ _ (add_nonneg hq haY) hj]; ring
    have h3 : x ^ (q + aY + j) ≤ x ^ r := ENNReal.rpow_le_rpow_of_exponent_le hx1 hr
    calc x ^ q * y ^ aY * ENNReal.ofReal (G⁻¹ ^ aG)
        ≤ (ENNReal.ofReal (lam ^ (ν * j)) * x ^ r) * ENNReal.ofReal (G⁻¹ ^ aG) := by
          exact mul_le_mul' (h1.trans (h2.trans (mul_le_mul' le_rfl h3))) le_rfl
      _ = _ := by ring
  · exact bot_le

/-- The truncated integral of `Xi` powers, in terms of the integral bounds. -/
lemma tail_bound (n : ℕ)
    (μ : Measure ((ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞) × (Fin n → ℝ≥0∞)))
    (lam ν q aY j r G aG : ℝ) (hlam : 0 < lam) (hq : 0 ≤ q) (haY : 0 ≤ aY) (hj : 0 ≤ j)
    (hrj : q + aY + j ≤ r) (hr : 1 ≤ r) (A0 A1 A2 A3 : ℝ≥0∞)
    (h0 : ∫⁻ _, (1 : ℝ≥0∞) ∂μ ≤ A0)
    (h1 : ∫⁻ p, p.1.1 ^ r ∂μ ≤ A1) (h1' : ∫⁻ p, p.1.2.1 ^ r ∂μ ≤ A1)
    (h2 : ∫⁻ p, p.1.2.2 ^ r ∂μ ≤ A2) (h3 : ∀ k : Fin n, ∫⁻ p, (p.2 k) ^ r ∂μ ≤ A3) :
    (∫⁻ p, (let Xi := 1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ k, p.2 k
                if ENNReal.ofReal (lam ^ (-ν)) < Xi then
                  Xi ^ q * p.1.2.2 ^ aY * ENNReal.ofReal (G⁻¹ ^ aG)
                else 0) ∂μ) ≤
      ENNReal.ofReal (lam ^ (ν * j)) * ENNReal.ofReal (G⁻¹ ^ aG) *
        (((n + 4 : ℕ) : ℝ≥0∞) ^ (r - 1) * (A0 + A1 + A1 + A2 + n * A3)) := by
  have hc : ENNReal.ofReal (lam ^ (ν * j)) * ENNReal.ofReal (G⁻¹ ^ aG) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top
  calc (∫⁻ p, (let Xi := 1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ k, p.2 k
                if ENNReal.ofReal (lam ^ (-ν)) < Xi then
                  Xi ^ q * p.1.2.2 ^ aY * ENNReal.ofReal (G⁻¹ ^ aG)
                else 0) ∂μ)
      ≤ ∫⁻ p, ENNReal.ofReal (lam ^ (ν * j)) * ENNReal.ofReal (G⁻¹ ^ aG) *
          (1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ k, p.2 k) ^ r ∂μ := by
        refine lintegral_mono fun p => ?_
        refine pointwise_tail _ _ ?_ ?_ lam ν q aY j r G aG hlam hq haY hj hrj
        · exact le_add_self.trans le_self_add
        · exact le_add_right (le_add_right (le_add_right (le_add_right le_rfl)))
    _ = ENNReal.ofReal (lam ^ (ν * j)) * ENNReal.ofReal (G⁻¹ ^ aG) *
          ∫⁻ p, (1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ k, p.2 k) ^ r ∂μ :=
        lintegral_const_mul' _ _ hc
    _ ≤ _ := by
        gcongr
        exact lintegral_xi_rpow_le n μ hr A0 A1 A2 A3 h0 h1 h1' h2 h3

/-- Real estimate, small coupling. -/
lemma real_case1 (lam G c e aG ν j P D0 D1 : ℝ) (hlam : 0 < lam) (hlam1 : lam ≤ 1) (hc : 0 < c)
    (he : 0 ≤ e) (hG : c * lam ^ e ≤ G) (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1) (haG : 0 ≤ aG)
    (hνj : ν * j = P + e * (aG + 1)) :
    lam ^ (ν * j) * G⁻¹ ^ aG * (D0 + D1 * G⁻¹) ≤
      ((c⁻¹ ^ aG) * (D0 + D1 * c⁻¹)) * lam ^ P := by
  have hv : 0 < lam ^ e := Real.rpow_pos_of_pos hlam e
  have hG0 : 0 < G := lt_of_lt_of_le (mul_pos hc hv) hG
  have hGi : G⁻¹ ≤ c⁻¹ * (lam ^ e)⁻¹ := by
    rw [← mul_inv]; exact inv_anti₀ (mul_pos hc hv) hG
  have hv1 : lam ^ e ≤ 1 := Real.rpow_le_one hlam.le hlam1 he
  have hvi : 1 ≤ (lam ^ e)⁻¹ := one_le_inv_iff₀.mpr ⟨hv, hv1⟩
  have hpow : G⁻¹ ^ aG ≤ (c⁻¹ * (lam ^ e)⁻¹) ^ aG :=
    Real.rpow_le_rpow (inv_nonneg.mpr hG0.le) hGi haG
  rw [Real.mul_rpow (inv_nonneg.mpr hc.le) (inv_nonneg.mpr hv.le),
    Real.inv_rpow hv.le, ← Real.rpow_mul hlam.le] at hpow
  have hu : 0 < lam ^ (e * aG) := Real.rpow_pos_of_pos hlam _
  have hsplit : lam ^ (ν * j) = lam ^ P * (lam ^ (e * aG) * lam ^ e) := by
    rw [hνj, show P + e * (aG + 1) = P + (e * aG + e) by ring,
      Real.rpow_add hlam, Real.rpow_add hlam]
  have hsum : D0 + D1 * G⁻¹ ≤ (D0 + D1 * c⁻¹) * (lam ^ e)⁻¹ := by
    have : D1 * G⁻¹ ≤ D1 * (c⁻¹ * (lam ^ e)⁻¹) := mul_le_mul_of_nonneg_left hGi hD1
    have h2 : D0 ≤ D0 * (lam ^ e)⁻¹ := le_mul_of_one_le_right hD0 hvi
    nlinarith
  have hGa : 0 ≤ G⁻¹ ^ aG := Real.rpow_nonneg (inv_nonneg.mpr hG0.le) _
  have hDG : 0 ≤ D0 + D1 * G⁻¹ := by positivity
  calc lam ^ (ν * j) * G⁻¹ ^ aG * (D0 + D1 * G⁻¹)
      ≤ lam ^ (ν * j) * (c⁻¹ ^ aG * (lam ^ (e * aG))⁻¹) *
          ((D0 + D1 * c⁻¹) * (lam ^ e)⁻¹) := by
        gcongr
    _ = _ := by
        rw [hsplit]; field_simp

/-- Real estimate, large coupling. -/
lemma real_case2 (lam G c e aG P D0 D1 : ℝ) (hlam1 : 1 ≤ lam) (hc : 0 < c)
    (he : 0 ≤ e) (hG : c * lam ^ e ≤ G) (hD0 : 0 ≤ D0) (hD1 : 0 ≤ D1) (haG : 0 ≤ aG)
    (hP : 0 ≤ P) :
    G⁻¹ ^ aG * (D0 + D1 * G⁻¹) ≤ ((c⁻¹ ^ aG) * (D0 + D1 * c⁻¹)) * lam ^ P := by
  have hlam : 0 < lam := lt_of_lt_of_le one_pos hlam1
  have hv1 : 1 ≤ lam ^ e := Real.one_le_rpow hlam1 he
  have hcG : c ≤ G := le_trans (le_mul_of_one_le_right hc.le hv1) hG
  have hG0 : 0 < G := lt_of_lt_of_le hc hcG
  have hGi : G⁻¹ ≤ c⁻¹ := inv_anti₀ hc hcG
  have hpow : G⁻¹ ^ aG ≤ c⁻¹ ^ aG := Real.rpow_le_rpow (inv_nonneg.mpr hG0.le) hGi haG
  have hlP : 1 ≤ lam ^ P := Real.one_le_rpow hlam1 hP
  have hsum : D0 + D1 * G⁻¹ ≤ D0 + D1 * c⁻¹ := by gcongr
  have h1 : 0 ≤ c⁻¹ ^ aG := Real.rpow_nonneg (inv_nonneg.mpr hc.le) _
  have h2 : 0 ≤ D0 + D1 * c⁻¹ := by positivity
  calc G⁻¹ ^ aG * (D0 + D1 * G⁻¹) ≤ (c⁻¹ ^ aG) * (D0 + D1 * c⁻¹) := by gcongr
    _ ≤ _ := le_mul_of_one_le_right (mul_nonneg h1 h2) hlP

/-- Assemble the extended nonnegative bound as one `ofReal`. -/
lemma assemble (n : ℕ) (a b e c0 c1 c2 c3 : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 1 ≤ e)
    (h0 : 0 ≤ c0) (h1 : 0 ≤ c1) (h2 : 0 ≤ c2) (h3 : 0 ≤ c3) :
    ENNReal.ofReal a * ENNReal.ofReal b *
      (((n + 4 : ℕ) : ℝ≥0∞) ^ (e - 1) * (ENNReal.ofReal c0 + ENNReal.ofReal c1 +
        ENNReal.ofReal c1 + ENNReal.ofReal c2 + n * ENNReal.ofReal c3)) =
    ENNReal.ofReal (a * b * (((n + 4 : ℕ) : ℝ) ^ (e - 1) *
      (c0 + c1 + c1 + c2 + n * c3))) := by
  have hm : (0 : ℝ) ≤ ((n + 4 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [← ENNReal.ofReal_natCast (n + 4), ENNReal.ofReal_rpow_of_nonneg hm (by linarith),
    ← ENNReal.ofReal_natCast n,
    ← ENNReal.ofReal_mul (Nat.cast_nonneg _), ← ENNReal.ofReal_add h0 h1,
    ← ENNReal.ofReal_add (by positivity) h1, ← ENNReal.ofReal_add (by positivity) h2,
    ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (Real.rpow_nonneg hm _), ← ENNReal.ofReal_mul ha,
    ← ENNReal.ofReal_mul (mul_nonneg ha hb)]

lemma meas_pair (r : ℝ) :
    Measurable fun s : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => s.1 ^ r + s.2.1 ^ r := by fun_prop

lemma meas_rate (r : ℝ) : Measurable fun s : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => s.2.2 ^ r := by fun_prop

lemma meas_pow (r : ℝ) : Measurable fun x : ℝ≥0∞ => x ^ r := by fun_prop

end Auxiliary1006

set_option linter.unusedVariables false in
/-- The all-power tail of the pair-law variable, conditional on the four inputs. The insertion
hypothesis is not needed by this proof. -/
theorem pivotal_pair_all_power_tail_of_inputs
    (h_joining_pair_volume_moment : ∀ (q : ℝ) (_hq : 0 ≤ q)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal C)
    (h_joining_pair_rate_moment : ∀ (q : ℝ) (_hq : 0 ≤ q)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal C)
    (h_selecting_contact_pivotal_volume_tail : ∀ (q : ℝ) (_hq : 0 < q)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
      (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := G * χ / a
          let marked (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
            rootBracket L β (fun _ A => finLift (fun A' : Finset Site =>
              (A'.card : ℝ≥0∞) * ∫⁻ ω,
                ∑' C : clustersOff A' ω, ∑' x : (C : Set Site),
                  ENNReal.ofReal (attachWeight L A' x) *
                    ∑' v : (C : Set Site), f (closeAt A' ω) A C x v
                ∂percolationMeasure L β) A) / ENNReal.ofReal (G * χ ^ 2)
          marked (fun ω _ _ x v => ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ) ^ q) ≤
            ENNReal.ofReal (C * G⁻¹))
    (h_stopped_scale_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (n : ℕ) (q P ν aY aG : ℝ) (hq : 0 < q) (hP : 0 < P) (hν : 0 < ν)
    (haY : 0 ≤ aY) (haG : 0 ≤ aG) (hInsert : aY = 0 ∨ aG = 0)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := G * χ / a
          let marked (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
            rootBracket L β (fun _ A => finLift (fun A' : Finset Site =>
              (A'.card : ℝ≥0∞) * ∫⁻ ω,
                ∑' C : clustersOff A' ω, ∑' x : (C : Set Site),
                  ENNReal.ofReal (attachWeight L A' x) *
                    ∑' v : (C : Set Site), f (closeAt A' ω) A C x v
                ∂percolationMeasure L β) A) / ENNReal.ofReal (G * χ ^ 2)
          let ShapeMarks := ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞
          ∀ μ : Measure (ShapeMarks × (Fin n → ℝ≥0∞)),
            (∀ f : ShapeMarks → ℝ≥0∞, Measurable f →
              (∫⁻ p, f p.1 ∂μ) = E (fun A C => f (Z A, Z C, Y A C))) →
            (∀ k : Fin n, ∀ f : ℝ≥0∞ → ℝ≥0∞, Measurable f →
              (∫⁻ p, f (p.2 k) ∂μ) =
                marked (fun ω _ _ x v => f (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ)))) →
            (∫⁻ p, let Xi := 1 + p.1.1 + p.1.2.1 + p.1.2.2 + ∑ k, p.2 k
                    if ENNReal.ofReal (lam ^ (-ν)) < Xi then
                      Xi ^ q * p.1.2.2 ^ aY * ENNReal.ofReal (G⁻¹ ^ aG)
                    else 0 ∂μ) ≤ ENNReal.ofReal (C * lam ^ P) := by
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, Lw, hw⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
  set j : ℝ := (P + (0.287 : ℝ) * (aG + 1)) / ν with hj
  have hj0 : 0 ≤ j := by rw [hj]; positivity
  have hνj : ν * j = P + (0.287 : ℝ) * (aG + 1) := by rw [hj]; field_simp
  set r : ℝ := max 1 (q + aY + j) with hr
  have hr1 : 1 ≤ r := le_max_left _ _
  have hrj : q + aY + j ≤ r := le_max_right _ _
  have hr0 : q + aY + 0 ≤ r := by
    have : q + aY + 0 ≤ q + aY + j := by linarith
    exact this.trans hrj
  obtain ⟨C0, hC0, L0, h0⟩ := h_joining_pair_volume_moment 0 le_rfl δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C1, hC1, L1, h1⟩ := h_joining_pair_volume_moment r (by linarith) δ M c₀ K K' hδ hc₀
    hc₀₁
  obtain ⟨C2, hC2, L2, h2⟩ := h_joining_pair_rate_moment r (by linarith) δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨C3, hC3, L3, h3⟩ := h_selecting_contact_pivotal_volume_tail r (by linarith) δ M c₀ K K'
    hc₀ hc₀₁ hδ
  set m : ℝ := ((n + 4 : ℕ) : ℝ) ^ (r - 1) with hm
  have hm0 : 0 < m := Real.rpow_pos_of_pos (by positivity) _
  set D0 : ℝ := m * (C0 + C1 + C1 + C2) with hD0
  set D1 : ℝ := m * (n * C3) with hD1
  have hD0p : 0 < D0 := by positivity
  have hD1p : 0 ≤ D1 := by positivity
  refine ⟨(c⁻¹ ^ aG) * (D0 + D1 * c⁻¹), ?_, max Lw (max L0 (max L1 (max L2 L3))), ?_⟩
  · have : 0 < c⁻¹ ^ aG := Real.rpow_pos_of_pos (inv_pos.mpr hc) _
    have : 0 < D0 + D1 * c⁻¹ := by positivity
    positivity
  intro L hL T hE β hβ hs hT
  have hLw : Lw ≤ L := (le_max_left _ _).trans hL
  have hL0 : L0 ≤ L := ((le_max_left _ _).trans (le_max_right _ _)).trans hL
  have hL1 : L1 ≤ L := ((le_max_left _ _).trans ((le_max_right _ _).trans
    (le_max_right _ _))).trans hL
  have hL2 : L2 ≤ L := ((le_max_left _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hL
  have hL3 : L3 ≤ L := ((le_max_right _ _).trans ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _)))).trans hL
  have hs0 : 0 ≤ entryS0 L := by unfold entryS0; positivity
  obtain ⟨_, hwin2, hwin3⟩ := hw L hLw T hE
  obtain ⟨hb1, hb2, hb3, hGc, -⟩ := hwin3 β hβ (by linarith) hT
  obtain ⟨hu, -⟩ := hwin2 β hβ hs hT
  -- positivity of lam
  have hlam0 : 0 ≤ flowLambda L β := by
    unfold flowLambda flowS xiSqReal
    have h4 : 0 ≤ continuumC4 := by unfold continuumC4; positivity
    have h5 : 0 ≤ chiReal L β := ENNReal.toReal_nonneg
    have h6 : 0 ≤ (spatialSecondMoment L (β : ℝ).toNNReal).toReal / chiReal L β :=
      div_nonneg ENNReal.toReal_nonneg h5
    have h7 : 0 ≤ ((spatialSecondMoment L (β : ℝ).toNNReal).toReal / chiReal L β / chiReal L β) ^ 3 :=
      pow_nonneg (div_nonneg h6 h5) _
    exact mul_nonneg h4 (div_nonneg (sq_nonneg _) h7)
  have hlam : 0 < flowLambda L β := by
    rcases hlam0.lt_or_eq with h | h
    · exact h
    · exfalso
      rw [← h] at hu
      norm_num at hu
      linarith
  intro Site G χ ζ lam E Y Z a nχ marked ShapeMarks μ hμ1 hμ2
  have hG0 : 0 < flowG L β := by
    have : 0 < c * flowLambda L β ^ (0.287 : ℝ) :=
      mul_pos hc (Real.rpow_pos_of_pos hlam _)
    exact this.trans_le hGc
  have hGi : 0 ≤ (flowG L β)⁻¹ := inv_nonneg.mpr hG0.le
  have f0 : ∫⁻ _, (1 : ℝ≥0∞) ∂μ ≤ ENNReal.ofReal C0 := by
    have hV := h0 L hL0 T hE β hβ hs hT
    have e0 := hμ1 (fun s => s.1 ^ (0 : ℝ) + s.2.1 ^ (0 : ℝ)) (Auxiliary1006.meas_pair 0)
    calc ∫⁻ _, (1 : ℝ≥0∞) ∂μ ≤ ∫⁻ p, (p.1.1 ^ (0 : ℝ) + p.1.2.1 ^ (0 : ℝ)) ∂μ :=
          lintegral_mono fun p => by simp [ENNReal.rpow_zero]
      _ = _ := e0
      _ ≤ _ := hV
  have hV1 := h1 L hL1 T hE β hβ hs hT
  have e1 := hμ1 (fun s => s.1 ^ r + s.2.1 ^ r) (Auxiliary1006.meas_pair r)
  have f1 : ∫⁻ p, p.1.1 ^ r ∂μ ≤ ENNReal.ofReal C1 :=
    calc ∫⁻ p, p.1.1 ^ r ∂μ ≤ ∫⁻ p, (p.1.1 ^ r + p.1.2.1 ^ r) ∂μ :=
          lintegral_mono fun p => le_self_add
      _ = _ := e1
      _ ≤ _ := hV1
  have f1' : ∫⁻ p, p.1.2.1 ^ r ∂μ ≤ ENNReal.ofReal C1 :=
    calc ∫⁻ p, p.1.2.1 ^ r ∂μ ≤ ∫⁻ p, (p.1.1 ^ r + p.1.2.1 ^ r) ∂μ :=
          lintegral_mono fun p => le_add_self
      _ = _ := e1
      _ ≤ _ := hV1
  have f2 : ∫⁻ p, p.1.2.2 ^ r ∂μ ≤ ENNReal.ofReal C2 := by
    have hV := h2 L hL2 T hE β hβ hs hT
    have e2 := hμ1 (fun s => s.2.2 ^ r) (Auxiliary1006.meas_rate r)
    calc ∫⁻ p, p.1.2.2 ^ r ∂μ = _ := e2
      _ ≤ _ := hV
  have f3 : ∀ k : Fin n, ∫⁻ p, (p.2 k) ^ r ∂μ ≤ ENNReal.ofReal (C3 * (flowG L β)⁻¹) := by
    intro k
    have hV := h3 L hL3 T hE β hβ hs hT
    have e3 := hμ2 k (fun x => x ^ r) (Auxiliary1006.meas_pow r)
    calc ∫⁻ p, (p.2 k) ^ r ∂μ = _ := e3
      _ ≤ _ := hV
  have hC0' := hC0.le
  have hC1' := hC1.le
  have hC2' := hC2.le
  have hC3' := hC3.le
  have hmC : ((n + 4 : ℕ) : ℝ) ^ (r - 1) * (C0 + C1 + C1 + C2 + n * (C3 * (flowG L β)⁻¹)) =
      D0 + D1 * (flowG L β)⁻¹ := by
    simp only [hD0, hD1, hm]; ring
  by_cases hl1 : flowLambda L β ≤ 1
  · have k := Auxiliary1006.tail_bound n μ (flowLambda L β) ν q aY j r (flowG L β) aG hlam hq.le haY hj0 hrj
      hr1 _ _ _ _ f0 f1 f1' f2 f3
    rw [Auxiliary1006.assemble n _ _ r C0 C1 C2 (C3 * (flowG L β)⁻¹) (Real.rpow_nonneg hlam.le _)
      (Real.rpow_nonneg hGi _) hr1 hC0' hC1' hC2' (mul_nonneg hC3' hGi)] at k
    refine k.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hmC]
    exact Auxiliary1006.real_case1 _ _ c _ aG ν j P D0 D1 hlam hl1 hc (by norm_num) hGc hD0p.le hD1p haG hνj
  · have hl1' : 1 ≤ flowLambda L β := (not_le.mp hl1).le
    have k := Auxiliary1006.tail_bound n μ (flowLambda L β) ν q aY 0 r (flowG L β) aG hlam hq.le haY le_rfl hr0
      hr1 _ _ _ _ f0 f1 f1' f2 f3
    rw [Auxiliary1006.assemble n _ _ r C0 C1 C2 (C3 * (flowG L β)⁻¹) (Real.rpow_nonneg hlam.le _)
      (Real.rpow_nonneg hGi _) hr1 hC0' hC1' hC2' (mul_nonneg hC3' hGi)] at k
    refine k.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hmC, mul_zero, Real.rpow_zero, one_mul]
    exact Auxiliary1006.real_case2 _ _ c _ aG P D0 D1 hl1' hc (by norm_num) hGc hD0p.le hD1p haG hP.le

end Z6
end
