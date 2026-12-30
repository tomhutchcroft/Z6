module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw
public import Z6.Bridge.Law
import PercLib.Percolation.Bond.BoundarySusceptibility

/-!
# First-edge bound

`μ ≤ χ⁻¹ δ₀ + β J * μ` pointwise, from PercLib's last-exit bound with the singleton set containing
0.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary17

open PercLib.Percolation.Bond

private theorem tau_eq_twoPoint (L : ℕ) (β : ℝ≥0) (y z : Fin 6 → ℤ) :
    tau (intensityProfile (Bridge.boxKernel L) β) y z = twoPoint L β (z - y) := by
  classical
  have h1 : tau (intensityProfile (Bridge.boxKernel L) β) y z =
      ∫⁻ ω, {A : Set (Fin 6 → ℤ) | z ∈ A}.indicator 1 (PercLib.Percolation.Bond.cluster ω y)
        ∂law (intensityProfile (Bridge.boxKernel L) β) := by
    show law _ {ω | z ∈ PercLib.Percolation.Bond.cluster ω y} = _
    rw [← lintegral_indicator_one (μ := law (intensityProfile (Bridge.boxKernel L) β))
      (s := {ω | z ∈ PercLib.Percolation.Bond.cluster ω y}) ?_]
    · refine lintegral_congr fun ω => ?_
      simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply]
    · exact (PercLib.Percolation.Bond.measurable_cluster y) (measurableSet_mem z)
  rw [h1, ← Bridge.lintegral_cluster_eq L β y (measurable_one.indicator (measurableSet_mem z))]
  have h2 := lintegral_cluster_add L β 0 y ({A : Set (Fin 6 → ℤ) | z ∈ A}.indicator 1)
  rw [zero_add] at h2
  rw [h2, twoPoint_eq_lintegral]
  refine lintegral_congr fun ω => ?_
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, Set.mem_image, Pi.one_apply]
  congr 1
  apply propext
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨z - y, h, by simp⟩

theorem twoPoint_le_firstEdge (L : ℕ) (β : ℝ≥0) {x : Fin 6 → ℤ} (hx : x ≠ 0) :
    twoPoint L β x ≤ ∑' y : Fin 6 → ℤ,
      ENNReal.ofReal ((β : ℝ) * interaction L y) * twoPoint L β (x - y) := by
  classical
  set q := intensityProfile (Bridge.boxKernel L) β with hq
  have h := tau_le_lastExit q ({0} : Set (Fin 6 → ℤ)) (u := 0) (w := x) rfl
    (by simpa using hx)
  have h' : tau q 0 x ≤ ∑' a : Fin 6 → ℤ, (law q) (localConn ({0} : Set (Fin 6 → ℤ))ᶜ x a) *
      ((unitInterval.toNNReal (q s(a, 0)) : ℝ≥0) : ℝ≥0∞) := by
    refine h.trans_eq (tsum_congr fun a => ?_)
    rw [tsum_eq_single (0 : Fin 6 → ℤ)]
    · simp [tau_self]
    · intro b hb
      simp [hb]
  rw [tau_eq_twoPoint, sub_zero] at h'
  refine h'.trans (tsum_le_tsum fun a => ?_)
  have h1 : (law q) (localConn ({0} : Set (Fin 6 → ℤ))ᶜ x a) ≤ twoPoint L β (x - a) := by
    refine (law_deleted_le_tau q {0} x a).trans ?_
    rw [tau_eq_twoPoint, ← neg_sub x a, twoPoint_neg]
  have h2 : ((unitInterval.toNNReal (q s(a, 0)) : ℝ≥0) : ℝ≥0∞) ≤
      ENNReal.ofReal ((β : ℝ) * interaction L a) := by
    have := intensityProfile_toNNReal_le (Bridge.boxKernel L) β s(a, 0)
    rw [← ENNReal.ofReal_coe_nnreal]
    refine ENNReal.ofReal_le_ofReal ?_
    have h3 := NNReal.coe_le_coe.2 this
    refine h3.trans_eq ?_
    rw [NNReal.coe_mul, Bridge.coe_boxKernel_mk, zero_sub, Bridge.interaction_neg]
  rw [mul_comm]
  exact mul_le_mul' h2 h1

theorem summable_interaction (L : ℕ) : Summable (interaction L) := by
  have hfin : (Set.pi Set.univ fun _ : Fin 6 => Set.Icc (-(L : ℤ)) L).Finite :=
    Set.Finite.pi (fun _ => Set.finite_Icc _ _)
  refine summable_of_ne_finset_zero (s := hfin.toFinset) fun y hy => ?_
  by_contra hne
  rw [Set.Finite.mem_toFinset] at hy
  apply hy
  simp only [interaction] at hne
  split_ifs at hne with hc
  · simp only [Set.mem_pi, Set.mem_univ, Set.mem_Icc, true_implies]
    intro i
    exact abs_le.1 (hc.2 i)
  · exact absurd rfl hne

end Auxiliary17

/-- **First-edge bound.** `μ ≤ χ⁻¹ δ₀ + β F` pointwise, with `F = J * μ`. -/
theorem first_edge_bound (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) :
    normalizedTwoPoint L β x ≤
      (if x = 0 then (chiReal L β)⁻¹ else 0) +
        (β : ℝ) * ∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y) := by
  have hχ : 0 ≤ chiReal L β := ENNReal.toReal_nonneg.trans_eq (chiReal_coe L β).symm
  have hS0 : 0 ≤ ∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y) :=
    tsum_nonneg fun y => mul_nonneg (Bridge.interaction_nonneg L y) (normalizedTwoPoint_nonneg L β _)
  have hβ0 : (0 : ℝ) ≤ β := β.coe_nonneg
  by_cases hx : x = 0
  · subst hx
    rw [ite_eq_left_iff.mpr (fun h => absurd rfl h), normalizedTwoPoint]
    have : (twoPoint L β 0).toReal ≤ 1 := by
      have := ENNReal.toReal_mono ENNReal.one_ne_top (twoPoint_le_one L β 0)
      simpa using this
    have h2 : (twoPoint L β 0).toReal / chiReal L β ≤ (chiReal L β)⁻¹ := by
      rw [← one_div]
      exact div_le_div_of_nonneg_right this hχ
    have := mul_nonneg hβ0 hS0
    linarith
  · rw [ite_eq_right_iff.mpr (fun h => absurd h hx), zero_add]
    rcases hχ.eq_or_lt with h0 | hpos
    · rw [normalizedTwoPoint, ← h0, div_zero]
      exact mul_nonneg hβ0 hS0
    · have hsum : Summable fun y : Fin 6 → ℤ => interaction L y * (twoPoint L β (x - y)).toReal := by
        refine Summable.of_nonneg_of_le (fun y => mul_nonneg (Bridge.interaction_nonneg L y)
          ENNReal.toReal_nonneg) (fun y => ?_) (Auxiliary17.summable_interaction L)
        have := ENNReal.toReal_mono ENNReal.one_ne_top (twoPoint_le_one L β (x - y))
        simp only [ENNReal.toReal_one] at this
        exact mul_le_of_le_one_right (Bridge.interaction_nonneg L y) this
      have hE := Auxiliary17.twoPoint_le_firstEdge L β hx
      have hterm : ∀ y : Fin 6 → ℤ, ENNReal.ofReal ((β : ℝ) * interaction L y) *
          twoPoint L β (x - y) =
          ENNReal.ofReal ((β : ℝ) * (interaction L y * (twoPoint L β (x - y)).toReal)) := by
        intro y
        rw [← mul_assoc, ENNReal.ofReal_mul (mul_nonneg hβ0 (Bridge.interaction_nonneg L y)),
          ENNReal.ofReal_toReal (twoPoint_ne_top L β _)]
      have hE' : twoPoint L β x ≤ ENNReal.ofReal ((β : ℝ) *
          ∑' y : Fin 6 → ℤ, interaction L y * (twoPoint L β (x - y)).toReal) := by
        refine hE.trans_eq ?_
        simp_rw [hterm]
        have hnn : ∀ y : Fin 6 → ℤ, 0 ≤ interaction L y * (twoPoint L β (x - y)).toReal :=
          fun y => mul_nonneg (Bridge.interaction_nonneg L y) ENNReal.toReal_nonneg
        rw [← tsum_mul_left, ENNReal.ofReal_tsum_of_nonneg
          (fun y => mul_nonneg hβ0 (hnn y)) (hsum.mul_left (β : ℝ))]
      have h3 := (ENNReal.le_ofReal_iff_toReal_le (twoPoint_ne_top L β x)
        (mul_nonneg hβ0 (tsum_nonneg fun y => mul_nonneg (Bridge.interaction_nonneg L y)
          ENNReal.toReal_nonneg))).1 hE'
      have h4 : ∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y) =
          (∑' y : Fin 6 → ℤ, interaction L y * (twoPoint L β (x - y)).toReal) / chiReal L β := by
        rw [← tsum_div_const]
        refine tsum_congr fun y => ?_
        rw [normalizedTwoPoint, mul_div_assoc]
      rw [h4, ← mul_div_assoc, normalizedTwoPoint]
      exact div_le_div_of_nonneg_right h3 hχ

end Z6

end
