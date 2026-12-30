module

public import Mathlib
public import Z6.Proofs.TwoContactEndsPivotalBoundsAux2
import Z6.Spatial.PivotalPathSwitchingAux

/-!
# Marked-measure algebra for the separated-triple short-stretch errors

The volume and source errors of the separated-triple transport are bounded by the marked pivotal
and short-stretch moments, using additivity, scaling and Cauchy–Schwarz for the marked measure.
-/

public section

open Classical
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary2366

open Auxiliary89

theorem measurable_pdist (i : Fin 3) (u : Fin 3 → Site) (w : Site) :
    Measurable (fun ω : Config =>
      (fun (σ : Config) (_ : Set Site) (u : Fin (2 + 1) → Site) (w : Site) =>
        (pivotalDist σ (u i) w : ℝ≥0∞)) ω (cluster ω w) u w) :=
  (measurable_from_nat (f := fun k : ℕ => (k : ℝ≥0∞))).comp
    (Auxiliary107.pivotalDist_measurable (u i) w)

theorem pdist_eq_markPower {N : ℝ} (hN : 0 < N) (k : ℕ) :
    (k : ℝ≥0∞) = ENNReal.ofReal N * ENNReal.ofReal (((k : ℝ) / N) ^ 1) := by
  rw [pow_one, ← ENNReal.ofReal_mul hN.le, mul_div_cancel₀ _ hN.ne', ENNReal.ofReal_natCast]

theorem pdist_le_shifted {N : ℝ} (hN : 0 < N) (k : ℕ) :
    (k : ℝ≥0∞) ≤ ENNReal.ofReal N * ENNReal.ofReal ((1 + (k : ℝ) / N) ^ 1) := by
  rw [pdist_eq_markPower hN k]
  gcongr
  linarith

theorem pdist_sq_eq {N : ℝ} (hN : 0 < N) (k : ℕ) :
    (k : ℝ≥0∞) ^ 2 = ENNReal.ofReal (N ^ 2) * ENNReal.ofReal (((k : ℝ) / N) ^ 2) := by
  rw [← ENNReal.ofReal_mul (by positivity), ← mul_pow, mul_div_cancel₀ _ hN.ne',
    ← ENNReal.ofReal_natCast, ENNReal.ofReal_pow (Nat.cast_nonneg k)]

/-- The volume error. -/
theorem vol_le {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {N : ℝ} (hN : 0 < N) (m : ℕ) (R e : ℝ) :
    marked L b 2 (fun σ _ u w => (pivotalDist σ (u 0) w : ℝ≥0∞) *
        ((if stretch σ (u 0) w m R then 1 else 0) + ENNReal.ofReal e)) ≤
      ENNReal.ofReal N * (marked L b 2 (fun ω A u w =>
          stretchMark m R 0 ω A u w * shiftedMark N 1 0 ω A u w) +
        ENNReal.ofReal e * marked L b 2 (markPower N 1 0)) := by
  have hm : ∀ u w, Measurable (fun ω => (fun ω A u w =>
      stretchMark m R (0 : Fin (2 + 1)) ω A u w * shiftedMark N 1 0 ω A u w :
        MarkTest 2) ω (cluster ω w) u w) := fun u w =>
    (measurable_stretchMark m R 0 u w).mul (measurable_shiftedMark N 1 0 u w)
  rw [← marked_scale _ ENNReal.ofReal_ne_top, ← marked_add hb hm,
    ← marked_scale _ ENNReal.ofReal_ne_top]
  apply marked_mono
  intro C ω A u w
  dsimp only [stretchMark, shiftedMark, markPower]
  rw [mul_add, mul_add]
  refine add_le_add ?_ (le_of_eq ?_)
  · by_cases h : stretch (closeAt C ω) (u 0) w m R
    · simp only [h, ite_true, mul_one, one_mul]
      exact pdist_le_shifted hN _
    · simp [h]
  · rw [pdist_eq_markPower hN]
    ring

/-- A diagonal source error. -/
theorem src_diag_le {L : ℕ} {b : ℝ≥0}
    {N : ℝ} (hN : 0 < N) (m : ℕ) (R : ℝ) (i : Fin 3) :
    marked L b 2 (fun σ _ u w => if stretch σ (u i) w m R then
        (pivotalDist σ (u i) w : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal N * marked L b 2 (fun ω A u w =>
          stretchMark m R i ω A u w * shiftedMark N 1 i ω A u w) := by
  rw [← marked_scale _ ENNReal.ofReal_ne_top]
  apply marked_mono
  intro C ω A u w
  dsimp only [stretchMark, shiftedMark]
  by_cases h : stretch (closeAt C ω) (u i) w m R
  · simp only [h, ite_true, one_mul]
    exact pdist_le_shifted hN _
  · simp [h]

theorem stretchMark_le {L : ℕ} {b : ℝ≥0} {N : ℝ} (hN : 0 < N) (m : ℕ) (R : ℝ) (i : Fin 3) :
    marked L b 2 (stretchMark m R i) ≤ marked L b 2 (fun ω A u w =>
          stretchMark m R i ω A u w * shiftedMark N 1 i ω A u w) := by
  apply marked_mono
  intro C ω A u w
  dsimp only [stretchMark, shiftedMark]
  by_cases h : stretch (closeAt C ω) (u i) w m R
  · simp only [h, ite_true, one_mul]
    rw [← ENNReal.ofReal_one]
    apply ENNReal.ofReal_le_ofReal
    rw [pow_one]
    have : 0 ≤ (pivotalDist (closeAt C ω) (u i) w : ℝ) / N := by positivity
    linarith
  · simp [h]

/-- A cross source error, by Cauchy–Schwarz. -/
theorem src_cross_le {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {N : ℝ} (hN : 0 < N) (m : ℕ) (R : ℝ) (i j : Fin 3) :
    marked L b 2 (fun σ _ u w => if stretch σ (u j) w m R then
        (pivotalDist σ (u i) w : ℝ≥0∞) else 0) ≤
      ENNReal.ofReal N * (eSqrt (marked L b 2 (fun ω A u w =>
          stretchMark m R j ω A u w * shiftedMark N 1 j ω A u w)) *
        eSqrt (marked L b 2 (markPower N 2 i))) := by
  have h := marked_indicator_mul (L := L) (β := b) hb (m := m) (R := R) j
    (fun σ _ u w => (pivotalDist σ (u i) w : ℝ≥0∞)) (measurable_pdist i)
  have heq : (fun σ (_ : Set Site) (u : Fin (2 + 1) → Site) w =>
      if stretch σ (u j) w m R then (pivotalDist σ (u i) w : ℝ≥0∞) else 0) =
      fun ω A u w => stretchMark m R j ω A u w * (pivotalDist ω (u i) w : ℝ≥0∞) := by
    funext σ A u w
    by_cases hs : stretch σ (u j) w m R <;> simp [stretchMark, hs]
  rw [heq]
  refine h.trans ?_
  have hsq : marked L b 2 (fun ω A u w => (pivotalDist ω (u i) w : ℝ≥0∞) ^ 2) =
      ENNReal.ofReal (N ^ 2) * marked L b 2 (markPower N 2 i) := by
    rw [← marked_scale _ ENNReal.ofReal_ne_top]
    congr 1
    funext ω A u w
    exact pdist_sq_eq hN _
  rw [hsq, eSqrt_mul]
  have hN2 : eSqrt (ENNReal.ofReal (N ^ 2)) = ENNReal.ofReal N := by
    rw [ENNReal.ofReal_pow hN.le, eSqrt_pow_two]
  rw [hN2]
  calc eSqrt (marked L b 2 (stretchMark m R j)) *
        (ENNReal.ofReal N * eSqrt (marked L b 2 (markPower N 2 i)))
      ≤ eSqrt (marked L b 2 (fun ω A u w =>
          stretchMark m R j ω A u w * shiftedMark N 1 j ω A u w)) *
        (ENNReal.ofReal N * eSqrt (marked L b 2 (markPower N 2 i))) := by
        gcongr
        exact eSqrt_mono (stretchMark_le hN m R j)
    _ = _ := by ring

theorem shortInput_ge {L : ℕ} {b : ℝ≥0} {N : ℝ} (m : ℕ) (R : ℝ) (i : Fin 3) :
    marked L b 2 (fun ω A u w =>
          stretchMark m R i ω A u w * shiftedMark N 1 i ω A u w) ≤
      marked L b 2 (fun ω _ u w => if stretch ω (u i) w m R then
        ENNReal.ofReal ((1 + (pivotalDist ω (u i) w : ℝ) / N) ^ 1) else 0) := by
  apply marked_mono
  intro C ω A u w
  dsimp only [stretchMark, shiftedMark]
  by_cases h : stretch (closeAt C ω) (u i) w m R <;> simp [h]

/-- The combined error estimate of the separated-triple transport. -/
theorem errors_le {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {N : ℝ} (hN : 0 < N) (mV m'' : ℕ) (RV RS e : ℝ) (A1 A2 SV SS : ℝ≥0∞)
    (hA1 : marked L b 2 (markPower N 1 0) ≤ A1)
    (hA2 : ∀ i : Fin 3, marked L b 2 (markPower N 2 i) ≤ A2)
    (hSV : marked L b 2 (fun ω _ u w => if stretch ω (u 0) w mV RV then
        ENNReal.ofReal ((1 + (pivotalDist ω (u 0) w : ℝ) / N) ^ 1) else 0) ≤ SV)
    (hSS : ∀ i : Fin 3, marked L b 2 (fun ω _ u w => if stretch ω (u i) w m'' RS then
        ENNReal.ofReal ((1 + (pivotalDist ω (u i) w : ℝ) / N) ^ 1) else 0) ≤ SS) :
    (2 * marked L b 2 (fun σ _ u w => (pivotalDist σ (u 0) w : ℝ≥0∞) *
        ((if stretch σ (u 0) w mV RV then 1 else 0) + ENNReal.ofReal e)) +
      6 * ∑ i ∈ ({0, 2} : Finset (Fin 3)), ∑ j ∈ ({0, 2} : Finset (Fin 3)),
        marked L b 2 (fun σ _ u w => if stretch σ (u j) w m'' RS then
          (pivotalDist σ (u i) w : ℝ≥0∞) else 0)) / ENNReal.ofReal N ≤
      2 * (SV + ENNReal.ofReal e * A1) + 6 * (2 * SS + 2 * (eSqrt SS * eSqrt A2)) := by
  apply ENNReal.div_le_of_le_mul
  have hS (i : Fin 3) := (shortInput_ge (L := L) (b := b) (N := N) m'' RS i).trans (hSS i)
  have hdiag (i : Fin 3) := (src_diag_le (L := L) (b := b) hN m'' RS i).trans
    (mul_le_mul_right (hS i) _)
  have hcross (i j : Fin 3) := (src_cross_le hb hN m'' RS i j).trans
    (mul_le_mul_right (mul_le_mul' (eSqrt_mono (hS j)) (eSqrt_mono (hA2 i))) _)
  have hvol := (vol_le hb hN mV RV e).trans (mul_le_mul_right (add_le_add
    ((shortInput_ge (L := L) (b := b) (N := N) mV RV 0).trans hSV)
    (mul_le_mul_right hA1 _)) _)
  rw [Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2), Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 3) ≠ 2)]
  calc _ ≤ 2 * (ENNReal.ofReal N * (SV + ENNReal.ofReal e * A1)) +
        6 * (ENNReal.ofReal N * SS + ENNReal.ofReal N * (eSqrt SS * eSqrt A2) +
          (ENNReal.ofReal N * (eSqrt SS * eSqrt A2) + ENNReal.ofReal N * SS)) := by
        gcongr
        · exact hdiag 0
        · exact hcross 0 2
        · exact hcross 2 0
        · exact hdiag 2
    _ = _ := by ring

theorem eSqrt_ofReal {x : ℝ} (hx : 0 ≤ x) : eSqrt (ENNReal.ofReal x) = ENNReal.ofReal (Real.sqrt x) := by
  rw [eSqrt, ENNReal.ofReal_rpow_of_nonneg hx (by norm_num), Real.sqrt_eq_rpow]

/-- Collecting the error bound into a real number. -/
theorem rhs_le (SV SS A1 A2 : ℝ≥0∞) {sv ss a1 a2 e X D : ℝ}
    (hsv0 : 0 ≤ sv) (hss0 : 0 ≤ ss) (ha10 : 0 ≤ a1) (ha20 : 0 ≤ a2) (he0 : 0 ≤ e)
    (hSV : SV ≤ ENNReal.ofReal sv) (hSS : SS ≤ ENNReal.ofReal ss)
    (hA1 : A1 ≤ ENNReal.ofReal a1) (hA2 : A2 ≤ ENNReal.ofReal a2)
    (hsv : sv ≤ X) (hss : ss ≤ X) (hea : e * a1 ≤ X) (hsa : Real.sqrt ss * Real.sqrt a2 ≤ X)
    (hX : 28 * X ≤ D) :
    2 * (SV + ENNReal.ofReal e * A1) + 6 * (2 * SS + 2 * (eSqrt SS * eSqrt A2)) ≤
      ENNReal.ofReal D := by
  have h1 : 2 * (SV + ENNReal.ofReal e * A1) + 6 * (2 * SS + 2 * (eSqrt SS * eSqrt A2)) ≤
      2 * (ENNReal.ofReal sv + ENNReal.ofReal e * ENNReal.ofReal a1) +
        6 * (2 * ENNReal.ofReal ss +
          2 * (eSqrt (ENNReal.ofReal ss) * eSqrt (ENNReal.ofReal a2))) := by
    gcongr
    · exact eSqrt_mono hSS
    · exact eSqrt_mono hA2
  refine h1.trans ?_
  rw [eSqrt_ofReal hss0, eSqrt_ofReal ha20, ← ENNReal.ofReal_mul he0,
    ← ENNReal.ofReal_mul (Real.sqrt_nonneg _), ← ENNReal.ofReal_add hsv0 (by positivity)]
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by simp
  have h6 : (6 : ℝ≥0∞) = ENNReal.ofReal 6 := by simp
  rw [h2, h6, ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  nlinarith [Real.sqrt_nonneg ss, Real.sqrt_nonneg a2]

end Auxiliary2366

end Z6
