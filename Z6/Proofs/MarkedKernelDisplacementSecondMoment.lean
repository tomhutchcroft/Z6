module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.MarkedKernelLeTwoPointConvolution

/-!
# Displacement second moment of the volume-marked kernel

The three-point tree bound controls the marked kernel by a two-step convolution.
-/

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

private abbrev Site := Fin 6 → ℤ

private theorem lattice_norm_sq (z : Site) : ‖latticeEuclid z‖ ^ 2 = ∑ i, (z i : ℝ) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq]
  rfl

/-- The normalized two-point kernel has second moment ξ². -/
private theorem normalized_second_moment {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    HasSum (fun z : Site => ‖latticeEuclid z‖ ^ 2 * normalizedTwoPoint L β z) (xiSqReal L β) := by
  let w (z : Site) : ℝ≥0∞ := ENNReal.ofReal (‖latticeEuclid z‖ ^ 2)
  have hmoment : spatialSecondMoment L β = ∑' z, w z * twoPoint L β z := by
    simp only [spatialSecondMoment, ← lattice_norm_sq]
    have hsum (ω : Bond → Bool) :
        (∑' z : cluster ω 0, w z) =
          ∑' z : Site, {η : Bond → Bool | z ∈ cluster η 0}.indicator (fun _ => w z) ω := by
      rw [tsum_subtype]
      rfl
    change (∫⁻ ω, ∑' z : cluster ω 0, w z ∂percolationMeasure L β) = _
    simp_rw [hsum]
    rw [lintegral_tsum fun z =>
      (measurable_const.indicator (measurableSet_mem_cluster z)).aemeasurable]
    exact tsum_congr fun z => lintegral_indicator_const (measurableSet_mem_cluster z) _
  have hfinite : (∑' z, w z * twoPoint L β z) ≠ ⊤ :=
    hmoment ▸ (spatialSecondMoment_lt_top hβ).ne
  have hsum : HasSum (fun z => (w z * twoPoint L β z).toReal) (spatialSecondMoment L β).toReal := by
    rw [hmoment, ENNReal.tsum_toReal_eq (fun z =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (twoPoint_ne_top L β z))]
    exact (ENNReal.summable_toReal hfinite).hasSum
  simpa only [w, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), normalizedTwoPoint,
    xiSqReal, Real.toNNReal_coe, mul_div_assoc] using hsum.div_const (chiReal L β)

private theorem lattice_add_norm_sq_le (y z : Site) :
    ‖latticeEuclid (y + z)‖ ^ 2 ≤ 2 * (‖latticeEuclid y‖ ^ 2 + ‖latticeEuclid z‖ ^ 2) := by
  simp only [lattice_norm_sq, Pi.add_apply, Int.cast_add, ← Finset.sum_add_distrib, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ => by nlinarith only [sq_nonneg ((y i : ℝ) - z i)]

/-- Bound the second moment by reindexing the convolution as a sum over its two increments. -/
private theorem marked_second_moment {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Summable (fun z : Site => ‖latticeEuclid z‖ ^ 2 * markedKernel L β z) ∧
      (∑' z : Site, ‖latticeEuclid z‖ ^ 2 * markedKernel L β z) ≤ 4 * xiSqReal L β / flowV L β := by
  let μ := normalizedTwoPoint L β
  let w (z : Site) := ‖latticeEuclid z‖ ^ 2
  let m (z : Site) := w z * μ z
  have hμ : 0 ≤ μ := normalizedTwoPoint_nonneg L β
  have hm : 0 ≤ m := fun z => mul_nonneg (sq_nonneg _) (hμ z)
  have hsμ : Summable μ := summable_normalizedTwoPoint hβ
  have hsm : HasSum m (xiSqReal L β) := normalized_second_moment hβ
  let A (p : Site × Site) := m p.1 * μ p.2
  let B (p : Site × Site) := μ p.1 * m p.2
  let W (p : Site × Site) := (A p + B p) * 2
  have hA : Summable A := hsm.summable.mul_of_nonneg hsμ hm hμ
  have hB : Summable B := hsμ.mul_of_nonneg hsm.summable hμ hm
  have hW : Summable W := (hA.add hB).mul_right 2
  have hWsum : ∑' p, W p = 4 * xiSqReal L β := by
    simp only [W, tsum_mul_right, hA.tsum_add hB]
    have hAsum : ∑' p, A p = xiSqReal L β := by
      rw [hA.tsum_prod']
      · simp only [A, tsum_mul_left, show ∑' z, μ z = 1 from tsum_normalizedTwoPoint hβ,
          mul_one, hsm.tsum_eq]
      · exact hA.prod_factor
    have hBsum : ∑' p, B p = xiSqReal L β := by
      rw [hB.tsum_prod']
      · simp only [B, tsum_mul_left, hsm.tsum_eq, tsum_mul_right,
          show ∑' z, μ z = 1 from tsum_normalizedTwoPoint hβ, one_mul]
      · exact hB.prod_factor
    rw [hAsum, hBsum]
    ring
  let F (p : Site × Site) := w p.1 * (μ p.2 * μ (p.1 - p.2))
  let e : Site × Site ≃ Site × Site :=
    ((Equiv.refl Site).prodShear (fun y => Equiv.addLeft y)).trans (Equiv.prodComm Site Site)
  have hF0 : 0 ≤ F := fun p => mul_nonneg (sq_nonneg _) (mul_nonneg (hμ _) (hμ _))
  have hFe (p : Site × Site) : F (e p) ≤ W p := by
    change w (p.1 + p.2) * (μ p.1 * μ (p.1 + p.2 - p.1)) ≤ W p
    rw [add_sub_cancel_left]
    calc
      _ ≤ (2 * (w p.1 + w p.2)) * (μ p.1 * μ p.2) :=
        mul_le_mul_of_nonneg_right (lattice_add_norm_sq_le p.1 p.2) (mul_nonneg (hμ _) (hμ _))
      _ = W p := by dsimp only [W, A, B, m]; ring
  have hFs : Summable (F ∘ e) :=
    Summable.of_nonneg_of_le (fun p => hF0 (e p)) hFe hW
  have hF : Summable F := e.summable_iff.mp hFs
  have hFsum : ∑' p, F p ≤ 4 * xiSqReal L β := by
    rw [← e.tsum_eq F, ← hWsum]
    exact hFs.tsum_le_tsum hFe hW
  let g (z : Site) := ∑' y : Site, F (z, y)
  have hg : Summable g := ((summable_prod_of_nonneg hF0).mp hF).2
  have hg_le : ∑' z, g z ≤ 4 * xiSqReal L β := by
    rw [show (∑' z, g z) = ∑' p, F p from (hF.tsum_prod' hF.prod_factor).symm]
    exact hFsum
  have hmark0 (z : Site) : 0 ≤ w z * markedKernel L β z :=
    mul_nonneg (sq_nonneg _) (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  have hV : 0 < flowV L β := flowV_pos (by simpa using hβ)
  have hpoint (z : Site) : w z * markedKernel L β z ≤ g z / flowV L β := by
    simp only [g, F, tsum_mul_left]
    calc
      _ ≤ w z * ((flowV L β)⁻¹ * ∑' y : Site, μ y * μ (z - y)) :=
        mul_le_mul_of_nonneg_left (marked_kernel_le_two_point_convolution L β hβ z).2 (sq_nonneg _)
      _ = _ := by ring
  have hmark := Summable.of_nonneg_of_le hmark0 hpoint (hg.div_const (flowV L β))
  refine ⟨hmark, (hmark.tsum_le_tsum hpoint (hg.div_const (flowV L β))).trans ?_⟩
  rw [tsum_div_const]
  exact div_le_div_of_nonneg_right hg_le hV.le

/-- The Fourier character defect is bounded by half the squared frequency times the squared displacement. -/
private theorem character_defect (θ : UnitAddTorus (Fin 6)) (z : Site) :
    0 ≤ 1 - (mFourier z θ).re ∧
      1 - (mFourier z θ).re ≤ torusFreqNorm θ ^ 2 / 2 * ‖latticeEuclid z‖ ^ 2 := by
  let a (i : Fin 6) : ℝ := AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)
  let k (i : Fin 6) : ℝ := 2 * Real.pi * a i
  have hcoe : (fun i => (a i : UnitAddCircle)) = θ := funext fun _ => AddCircle.coe_equivIoc
  have hphase : (mFourier z θ).re = Real.cos (∑ i, k i * (z i : ℝ)) := by
    rw [← hcoe]
    simp only [mFourier, ContinuousMap.coe_mk, fourier_coe_apply, Complex.ofReal_one, div_one]
    rw [← Complex.exp_sum, ← Complex.exp_ofReal_mul_I_re]
    congr 2
    push_cast
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [k]
    push_cast
    ring
  have hnorm (i : Fin 6) : ‖θ i‖ = |a i| := by
    rw [← congrFun hcoe i]
    apply (AddCircle.norm_coe_eq_abs_iff (1 : ℝ) one_ne_zero).2
    have ha := (AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).property
    rw [abs_one]
    exact abs_le.2 ⟨ha.1.le, by linarith only [ha.2]⟩
  have hk : ∑ i, k i ^ 2 = torusFreqNorm θ ^ 2 := by
    unfold torusFreqNorm
    rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg ‖θ i‖), Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by dsimp only [k]; rw [hnorm, sq_abs, mul_pow]
  rw [hphase]
  refine ⟨sub_nonneg.mpr (Real.cos_le_one _), ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ k (fun i => (z i : ℝ))
  rw [hk, ← lattice_norm_sq] at hcs
  linarith only [hcs, Real.one_sub_sq_div_two_le_cos (x := ∑ i, k i * (z i : ℝ))]

set_option linter.unusedVariables false in
theorem marked_kernel_displacement_second_moment {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let m z := ‖latticeEuclid z‖ ^ 2 * markedKernel L β z
    Summable m ∧ (∑' z, m z) ≤ 4 * xiSqReal L β / flowV L β ∧
    ∀ θ : UnitAddTorus (Fin 6), Summable (fun z => (markedKernel L β z : ℂ) • mFourier z θ) ∧
      0 ≤ 1 - (markedKernelHat L β θ).re ∧
      1 - (markedKernelHat L β θ).re ≤ 2 * torusFreqNorm θ ^ 2 * xiSqReal L β / flowV L β := by
  obtain ⟨hm, hmoment⟩ := marked_second_moment hβ
  refine ⟨hm, hmoment, fun θ => ?_⟩
  have hq := Auxiliary75.marked_mass hβ
  have hFourier := (Auxiliary75.marked_fourier hβ θ).1
  have hmass : HasSum (markedKernel L β) 1 := hq.2 ▸ hq.1.hasSum
  have hreal : HasSum (fun z => markedKernel L β z * (mFourier z θ).re)
      (markedKernelHat L β θ).re := by
    simpa only [markedKernelHat, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero] using
      Complex.hasSum_re hFourier.hasSum
  have hdefect : HasSum (fun z => markedKernel L β z * (1 - (mFourier z θ).re))
      (1 - (markedKernelHat L β θ).re) := by
    simpa only [mul_sub, mul_one] using hmass.sub hreal
  have hq0 (z : Site) : 0 ≤ markedKernel L β z :=
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  refine ⟨hFourier, ?_, ?_⟩
  · rw [← hdefect.tsum_eq]
    exact tsum_nonneg fun z => mul_nonneg (hq0 z) (character_defect θ z).1
  · have hbound := hasSum_le (fun z => calc
        _ ≤ markedKernel L β z * (torusFreqNorm θ ^ 2 / 2 * ‖latticeEuclid z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (character_defect θ z).2 (hq0 z)
        _ = _ := by ring) hdefect (hm.hasSum.mul_left (torusFreqNorm θ ^ 2 / 2))
    calc
      _ ≤ torusFreqNorm θ ^ 2 / 2 * (∑' z : Site, ‖latticeEuclid z‖ ^ 2 * markedKernel L β z) :=
        hbound
      _ ≤ torusFreqNorm θ ^ 2 / 2 * (4 * xiSqReal L β / flowV L β) :=
        mul_le_mul_of_nonneg_left hmoment (by positivity)
      _ = _ := by ring

end Z6

end
