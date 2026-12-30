module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint
public import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.FlowVariables
import Z6.Model.Monotonicity

/-!
# Taylor expansions of the transforms of the two-point and joining-pair laws

`phi = 1 - |k|² M₂/12 + O(|k|⁴ M₄)` and the same for the transform of the joining-pair law, with
the weights written through `twoPointMoment` and `sigmaMoment`.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary383

theorem latticeEuclid_sq (z : Fin 6 → ℤ) : ‖latticeEuclid z‖ ^ 2 = ∑ i, (z i : ℝ) ^ 2 := by
  unfold latticeEuclid
  rw [EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

theorem latticeEuclid_pow4 (z : Fin 6 → ℤ) :
    ‖latticeEuclid z‖ ^ 4 = (∑ i, (z i : ℝ) ^ 2) ^ 2 := by
  rw [← latticeEuclid_sq, ← pow_mul]

theorem sigmaLaw_nonneg' (L : ℕ) (t : ℝ≥0) (hG : 0 ≤ flowG L t) (z : Fin 6 → ℤ) :
    0 ≤ sigmaLaw L t z := by
  have hm : Monotone (fun β : ℝ => (twoPoint L β.toNNReal z).toReal) := by
    intro x y hxy
    apply ENNReal.toReal_mono (twoPoint_ne_top L _ z)
    rw [twoPoint_eq_lintegral, twoPoint_eq_lintegral]
    apply lintegral_cluster_mono L (Real.toNNReal_le_toNNReal hxy)
      (measurable_one.indicator (measurableSet_mem z))
    intro C C' hCC'
    by_cases hz : z ∈ C
    · simp [hz, hCC' hz]
    · simp [hz]
  exact div_nonneg (hm.monotoneOn _).derivWithin_nonneg (mul_nonneg hG (sq_nonneg _))

/-- Second-order expansion of `phi`. -/
theorem phi_taylor {L : ℕ} {y : ℝ≥0} (hy : (y : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6))
    (h2 : Summable fun z => ‖latticeEuclid z‖ ^ 2 * normalizedTwoPoint L y z)
    (h4 : Summable fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L y z) :
    |phi L y θ - 1 + torusFreqNorm θ ^ 2 * twoPointMoment L y 2 / 12| ≤
      3 * torusFreqNorm θ ^ 4 * twoPointMoment L y 4 := by
  have hphi : HasSum (fun x => normalizedTwoPoint L y x * (mFourier x θ).re) (phi L y θ) := by
    rw [Auxiliary23.phi_eq_tsum hy θ]
    simpa only [normalizedTwoPoint, div_mul_eq_mul_div] using
      (Auxiliary23.summable_twoPoint_mul_re hy θ).hasSum.div_const (chiReal L y)
  have h2' : Summable fun x : Fin 6 → ℤ => normalizedTwoPoint L y x * ∑ i, (x i : ℝ) ^ 2 := by
    refine h2.congr fun z => ?_
    rw [latticeEuclid_sq, mul_comm]
  have h4' : Summable fun x : Fin 6 → ℤ =>
      normalizedTwoPoint L y x * (∑ i, (x i : ℝ) ^ 2) ^ 2 := by
    refine h4.congr fun z => ?_
    rw [latticeEuclid_pow4, mul_comm]
  have key := taylor_cos (w := normalizedTwoPoint L y) (normalizedTwoPoint_nonneg L y)
    (normalizedTwoPoint_reflect L y) (normalizedTwoPoint_swap L y)
    (summable_normalizedTwoPoint hy) h2' h4' θ
  rw [hphi.tsum_eq, tsum_normalizedTwoPoint hy] at key
  have e2 : (∑' x : Fin 6 → ℤ, normalizedTwoPoint L y x * ∑ i, (x i : ℝ) ^ 2) =
      twoPointMoment L y 2 := by
    unfold twoPointMoment
    exact tsum_congr fun z => by rw [latticeEuclid_sq, mul_comm]
  have e4 : (∑' x : Fin 6 → ℤ, normalizedTwoPoint L y x * (∑ i, (x i : ℝ) ^ 2) ^ 2) =
      twoPointMoment L y 4 := by
    unfold twoPointMoment
    exact tsum_congr fun z => by rw [latticeEuclid_pow4, mul_comm]
  rw [e2, e4] at key
  exact key

/-- Second-order expansion of the transform of the joining-pair law. -/
theorem omega_taylor {L : ℕ} {y : ℝ≥0} (hy : (y : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6))
    (h0 : Summable fun z => ‖latticeEuclid z‖ ^ 0 * sigmaLaw L y z)
    (hsum : sigmaMoment L y 0 = 1)
    (h2 : Summable fun z => ‖latticeEuclid z‖ ^ 2 * sigmaLaw L y z)
    (h4 : Summable fun z => ‖latticeEuclid z‖ ^ 4 * sigmaLaw L y z) :
    |(∑' z, (sigmaLaw L y z : ℂ) • mFourier z θ).re - 1 +
        torusFreqNorm θ ^ 2 * sigmaMoment L y 2 / 12| ≤
      3 * torusFreqNorm θ ^ 4 * sigmaMoment L y 4 := by
  have hG : 0 ≤ flowG L y := flowG_nonneg (by simpa using hy)
  have hnn := sigmaLaw_nonneg' L y hG
  have hs0 : Summable fun z => sigmaLaw L y z := by simpa using h0
  have hs : Summable fun z => (sigmaLaw L y z : ℂ) • mFourier z θ := by
    refine Summable.of_norm_bounded hs0 fun x => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn x)]
    exact mul_le_of_le_one_right (hnn x) (Auxiliary23.norm_mFourier_apply_le θ x)
  have hre : (∑' z, (sigmaLaw L y z : ℂ) • mFourier z θ).re =
      ∑' z, sigmaLaw L y z * (mFourier z θ).re := by
    rw [Complex.re_tsum hs]
    exact tsum_congr fun z => by
      rw [smul_eq_mul, Complex.re_ofReal_mul]
  have h2' : Summable fun x : Fin 6 → ℤ => sigmaLaw L y x * ∑ i, (x i : ℝ) ^ 2 := by
    refine h2.congr fun z => ?_
    rw [latticeEuclid_sq, mul_comm]
  have h4' : Summable fun x : Fin 6 → ℤ => sigmaLaw L y x * (∑ i, (x i : ℝ) ^ 2) ^ 2 := by
    refine h4.congr fun z => ?_
    rw [latticeEuclid_pow4, mul_comm]
  have key := taylor_cos (w := sigmaLaw L y) hnn (sigmaLaw_reflect L y) (sigmaLaw_swap L y)
    hs0 h2' h4' θ
  have e0 : (∑' x, sigmaLaw L y x) = 1 := by
    have := hsum
    unfold sigmaMoment at this
    simpa using this
  have e2 : (∑' x : Fin 6 → ℤ, sigmaLaw L y x * ∑ i, (x i : ℝ) ^ 2) = sigmaMoment L y 2 := by
    unfold sigmaMoment
    exact tsum_congr fun z => by rw [latticeEuclid_sq, mul_comm]
  have e4 : (∑' x : Fin 6 → ℤ, sigmaLaw L y x * (∑ i, (x i : ℝ) ^ 2) ^ 2) =
      sigmaMoment L y 4 := by
    unfold sigmaMoment
    exact tsum_congr fun z => by rw [latticeEuclid_pow4, mul_comm]
  rw [e0, e2, e4] at key
  rw [hre]
  exact key

theorem twoPointMoment_nonneg' (L : ℕ) (β : ℝ≥0) (p : ℕ) : 0 ≤ twoPointMoment L β p :=
  tsum_nonneg fun z => mul_nonneg (by positivity) (normalizedTwoPoint_nonneg L β z)

theorem sigmaMoment_nonneg' {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    0 ≤ sigmaMoment L β p :=
  tsum_nonneg fun z => mul_nonneg (by positivity)
    (sigmaLaw_nonneg' L β (flowG_nonneg (by simpa using hβ)) z)

/-- The transform of the joining-pair law converges. -/
theorem summable_sigma_transform {L : ℕ} {y : ℝ≥0} (hy : (y : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6))
    (h0 : Summable fun z => ‖latticeEuclid z‖ ^ 0 * sigmaLaw L y z) :
    Summable fun z => (sigmaLaw L y z : ℂ) • mFourier z θ := by
  have hnn := sigmaLaw_nonneg' L y (flowG_nonneg (by simpa using hy))
  have hs0 : Summable fun z => sigmaLaw L y z := by simpa using h0
  refine Summable.of_norm_bounded hs0 fun x => ?_
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hnn x)]
  exact mul_le_of_le_one_right (hnn x) (Auxiliary23.norm_mFourier_apply_le θ x)

/-- Mass one of the joining-pair law, from the flow equation of the zeroth moment. -/
theorem sigmaMoment_zero {L : ℕ} {y : ℝ≥0} (hy0 : 0 < y)
    (hy : (y : ℝ≥0∞) < criticalIntensity L)
    (heq : timeDeriv L (fun b : ℝ => twoPointMoment L b.toNNReal 0) y +
      twoPointMoment L y 0 = sigmaMoment L y 0) : sigmaMoment L y 0 = 1 := by
  have hyr : (0 : ℝ) < y := NNReal.coe_pos.2 hy0
  have hopen : IsOpen {b : ℝ | ENNReal.ofReal b < criticalIntensity L} :=
    isOpen_lt ENNReal.continuous_ofReal continuous_const
  have hev : (fun b : ℝ => twoPointMoment L b.toNNReal 0) =ᶠ[𝓝 (y : ℝ)] fun _ => (1 : ℝ) := by
    filter_upwards [hopen.mem_nhds (by simpa using hy)] with b hb
    simp only [twoPointMoment, pow_zero, one_mul]
    exact tsum_normalizedTwoPoint hb
  have h1 : twoPointMoment L y 0 = 1 := by
    simp only [twoPointMoment, pow_zero, one_mul]
    exact tsum_normalizedTwoPoint hy
  have h0 : timeDeriv L (fun b : ℝ => twoPointMoment L b.toNNReal 0) y = 0 := by
    unfold timeDeriv
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hyr), hev.deriv_eq]
    simp
  rw [h0, h1] at heq
  linarith

end Auxiliary383
end Z6

end
