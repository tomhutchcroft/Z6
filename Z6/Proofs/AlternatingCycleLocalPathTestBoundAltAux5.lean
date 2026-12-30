module

public import Mathlib
public import Z6.Defs.Sec6
import all Z6.Proofs.AlternatingCycleSeparatedPathIntersectionAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import Z6.Proofs.AlternatingCycleNearDeletionChargeAux

/-! # Spatial run bounds for the local cycle test -/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2984.AlternatingCycleLocalPathTestBound
noncomputable section

private theorem spatial_run {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hx : 0 < corrLength L β)
    (hs : ∀ θ A C, Summable (Auxiliary1294.wave L β θ A C))
    (hp : ∀ θ j A C, Summable (Auxiliary1294.step L β θ (Auxiliary1294.power L β θ j) A C))
    (n : ℕ) (R : ℝ)
    (h : ∀ A C z, ENNReal.ofReal (corrLength L β ^ 6) *
      ‖∫ θ, Auxiliary1294.power L β θ n A C * conj (mFourier z θ)‖ₑ ≤
        ENNReal.ofReal R * Auxiliary1294.row L β A * Auxiliary1294.row L β C) :
    ∀ A C : Auxiliary170.Shape, Auxiliary1294.run L β n A C ≤
      (ENNReal.ofReal R / ENNReal.ofReal (corrLength L β ^ 6)) *
        Auxiliary1294.row L β A * Auxiliary1294.row L β C := by
  intro A C
  simpa only [Auxiliary1294.sh_zero] using Auxiliary1294.space_bound hL hb hx hs hp n R h A C 0 0

private theorem shifted_row {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hs : ∀ θ A C, Summable (Auxiliary1294.wave L β θ A C))
    (hp : ∀ θ j A C, Summable (Auxiliary1294.step L β θ (Auxiliary1294.power L β θ j) A C))
    (A : Auxiliary170.Shape) (s : Auxiliary170.Site) :
    Auxiliary1294.row L β (Auxiliary1294.sh A s) = Auxiliary1294.row L β A := by
  refine congrArg (fun x : ℝ≥0∞ => x ^ (1 / 2 : ℝ)) (tsum_congr fun C => ?_)
  obtain ⟨ha, ea⟩ := Auxiliary1294.run_ft hL hb hs hp 47 A C
  obtain ⟨hsa, esa⟩ := Auxiliary1294.run_ft hL hb hs hp 47 (Auxiliary1294.sh A s) C
  have hshift (z : Auxiliary170.Site) :
      Auxiliary1294.run L β 47 (Auxiliary1294.sh A s) (Auxiliary1294.sh C z) =
        Auxiliary1294.run L β 47 A (Auxiliary1294.sh C (z - s)) := by
    rw [← Auxiliary1294.run_shift (L := L) (β := β) 47 A (Auxiliary1294.sh C (z-s)) s,
      Auxiliary1294.sh_add, add_sub_cancel]
  rw [← ea, ← esa, Auxiliary1294.ft_zero _ ha, Auxiliary1294.ft_zero _ hsa]
  simp_rw [hshift]
  have he := (Equiv.subRight s).tsum_eq (fun z => Auxiliary1294.run L β 47 A (Auxiliary1294.sh C z))
  change (∑' z : Auxiliary170.Site, Auxiliary1294.run L β 47 A (Auxiliary1294.sh C (z - s))) = _ at he
  rw [he]

private theorem row_tail {X : Type*} (p r : X → ℝ≥0∞) {b : ℝ} (hb : 0 < b) {B : ℝ≥0∞}
    (h : (∑' x, p x * r x ^ 2) ≤ B) :
    (∑' x, p x * if ENNReal.ofReal b < r x then 1 else 0) ≤
      B / ENNReal.ofReal (b ^ 2) := by
  classical
  have hb₂ : ENNReal.ofReal (b ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos hb)).ne'
  rw [ENNReal.le_div_iff_mul_le (.inl hb₂) (.inl ENNReal.ofReal_ne_top),
    ← ENNReal.tsum_mul_right]
  refine (tsum_le_tsum fun x => ?_).trans h
  by_cases hx : ENNReal.ofReal b < r x
  · rw [ite_eq_left hx, mul_one, ENNReal.ofReal_pow hb.le]
    exact mul_le_mul_right (pow_le_pow_left' hx.le _) _
  · simp [hx]

private theorem optimize {x a d B P : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hB : 0 ≤ B) (hP : 0 ≤ P) (ht : x ≤ B) (h : ∀ b > (0 : ℝ),
      x ≤ B / b ^ 2 + B * d + P * b ^ 2 * a) :
    x ≤ (B + P) * (Real.sqrt a + d) := by
  rcases ha.eq_or_lt with rfl | hpos
  · have hh : x ≤ B * d := by
      by_contra! hn
      let b := Real.sqrt (B / (x - B * d) + 1)
      have hb : 0 < b := Real.sqrt_pos.2 (by positivity)
      have hb₂ : b ^ 2 = B / (x - B * d) + 1 :=
        Real.sq_sqrt (by positivity)
      have hh' := h b hb
      rw [mul_zero, add_zero, hb₂] at hh'
      have hdif : 0 < x - B * d := sub_pos.mpr hn
      have hden : 0 < B / (x - B * d) + 1 := by positivity
      have hle := (le_div_iff₀ hden).mp (show x - B * d ≤ B / (B / (x - B * d) + 1) by
        linarith)
      have he : (x - B * d) * (B / (x - B * d)) = B := by field_simp
      rw [mul_add, he, mul_one] at hle
      linarith
    simpa only [Real.sqrt_zero, zero_add] using
      hh.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hP) hd)
  by_cases hlarge : 1 ≤ a
  · have hroot : 1 ≤ Real.sqrt a := by simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt hlarge
    calc x ≤ B := ht
      _ ≤ B + P := le_add_of_nonneg_right hP
      _ ≤ (B + P) * (Real.sqrt a + d) := by nlinarith
  let s := Real.sqrt a
  have hs : 0 < s := Real.sqrt_pos.2 hpos
  let b := Real.sqrt s⁻¹
  have hb : 0 < b := Real.sqrt_pos.2 (inv_pos.2 hs)
  have hb₂ : b ^ 2 = s⁻¹ := Real.sq_sqrt (inv_nonneg.2 hs.le)
  have hsa : s ^ 2 = a := Real.sq_sqrt hpos.le
  have hpa : P * s⁻¹ * a = P * s := by
    rw [← hsa, sq]
    field_simp
  have hh := h b hb
  rw [hb₂, div_inv_eq_mul, hpa] at hh
  change x ≤ (B + P) * (s + d)
  nlinarith

end
end Z6.Auxiliary2984.AlternatingCycleLocalPathTestBound
