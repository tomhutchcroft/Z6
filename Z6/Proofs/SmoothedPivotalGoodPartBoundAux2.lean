module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.EntryParameters
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Auxiliary `ℓ²` lemmas for the smoothed good pivotal part

Parseval for the volume-marked kernel, `ξ⁶ ∑ q² ≤ I`, and the Young-type bound `∑ (J * q)² ≤ ∑ q²`
for the interaction `J` of total mass one.
-/

public section

open MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal ComplexConjugate

namespace Z6
namespace Auxiliary426

abbrev Site := Fin 6 → ℤ

lemma cs_two {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) {f g : Z → ℝ≥0∞}
    (hf : AEMeasurable f ν) (hg : AEMeasurable g ν) :
    (∫⁻ z, f z * g z ∂ν) ^ 2 ≤ (∫⁻ z, f z ^ 2 ∂ν) * ∫⁻ z, g z ^ 2 ∂ν := by
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at key
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc (∫⁻ z, f z * g z ∂ν) ^ 2
      ≤ ((∫⁻ z, f z ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ z, g z ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by rw [mul_pow, hsq, hsq]

/-- Cauchy–Schwarz for sums of extended reals over the lattice. -/
lemma tsum_cs {f g : Site → ℝ≥0∞} :
    (∑' z, f z * g z) ^ 2 ≤ (∑' z, f z ^ 2) * ∑' z, g z ^ 2 := by
  have h := cs_two (Measure.count : Measure Site) (f := f) (g := g)
    (measurable_of_countable f).aemeasurable (measurable_of_countable g).aemeasurable
  simpa only [lintegral_count] using h

lemma marked_neg (L : ℕ) (β : ℝ≥0) (x : Site) :
    markedKernel L β (-x) = markedKernel L β x := by
  classical
  have hi (y : Site) : volumeMarkedTwoPoint L β y =
      ∫⁻ ω, (if y ∈ cluster ω 0 then ((cluster ω 0).encard : ℝ≥0∞) else 0)
        ∂percolationMeasure L β := by
    rw [volumeMarkedTwoPoint, ← lintegral_indicator (measurableSet_mem_cluster y)]
    rfl
  have h := lintegral_cluster_add L β 0 x
    (fun A => if (0 : Site) ∈ A then (A.encard : ℝ≥0∞) else 0)
  rw [zero_add] at h
  unfold markedKernel
  rw [hi, hi]
  congr 2
  trans ∫⁻ ω, (if 0 ∈ cluster ω x then ((cluster ω x).encard : ℝ≥0∞) else 0)
      ∂percolationMeasure L β
  · rw [h]
    apply lintegral_congr
    intro ω
    simp only [(add_left_injective x).encard_image]
    simp only [Set.image_add_right, Set.mem_preimage, zero_add]
  · apply lintegral_congr
    intro ω
    by_cases hx : x ∈ cluster ω 0
    · rw [cluster_eq_of_mem hx]
      simp [hx, mem_cluster_self]
    · have hy : 0 ∉ cluster ω x := fun h => hx ((mem_cluster_comm ω x 0).mp h)
      simp [hx, hy]

/-- The transform of the marked kernel is real. -/
lemma marked_eq_re (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    markedKernelHat L β θ = ((markedKernelHat L β θ).re : ℂ) := by
  apply (Complex.conj_eq_iff_re.mp ?_).symm
  rw [markedKernelHat, Complex.conj_tsum]
  have h (x : Site) : conj ((markedKernel L β x : ℂ) • mFourier x θ) =
      (markedKernel L β (-x) : ℂ) • mFourier (-x) θ := by
    rw [smul_eq_mul, smul_eq_mul, map_mul, Complex.conj_ofReal, mFourier_neg, marked_neg]
  simp_rw [h]
  exact (Equiv.neg Site).tsum_eq fun x => (markedKernel L β x : ℂ) • mFourier x θ

lemma enorm_ofReal_sq (r : ℝ) : ‖((r : ℝ) : ℂ)‖ₑ ^ 2 = ENNReal.ofReal (r ^ 2) := by
  rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs, ← ENNReal.ofReal_pow (abs_nonneg _),
    sq_abs]

/-- Parseval for the marked kernel: `ξ⁶ ∑ q² ≤ I`. -/
theorem parseval_marked {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ENNReal.ofReal (corrLength L β ^ 6) * ∑' x, ENNReal.ofReal (markedKernel L β x ^ 2) ≤
      ENNReal.ofReal (markedSquareIntegral L β) := by
  obtain ⟨hs, _⟩ := Auxiliary75.marked_mass hβ
  have hq0 : ∀ x, 0 ≤ markedKernel L β x := fun x =>
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hc : Summable fun x => ‖((markedKernel L β x : ℝ) : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg (hq0 _)] using hs
  have h1 := Auxiliary214.hy_dual (fun x => ((markedKernel L β x : ℝ) : ℂ)) hc
  simp only [enorm_ofReal_sq] at h1
  have e2 : ∀ θ, ‖∑' x, ((markedKernel L β x : ℝ) : ℂ) • mFourier x θ‖ₑ ^ 2 =
      ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) := by
    intro θ
    have : (∑' x, ((markedKernel L β x : ℝ) : ℂ) • mFourier x θ) = markedKernelHat L β θ := rfl
    rw [this]
    conv_lhs => rw [marked_eq_re L β θ]
    exact enorm_ofReal_sq _
  simp only [e2] at h1
  have hint := (Auxiliary75.marked_fourier hβ 0).2
  have h2 : ENNReal.ofReal (markedSquareIntegral L β) =
      ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β := by
    unfold markedSquareIntegral
    exact ofReal_integral_eq_lintegral_ofReal hint
      (Filter.Eventually.of_forall fun θ => sq_nonneg _)
  rw [h2, nuMeasure, lintegral_smul_measure, smul_eq_mul]
  exact mul_le_mul_right h1 _

lemma marked_le_one {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Site) :
    markedKernel L β x ≤ 1 := by
  obtain ⟨hs, h1⟩ := Auxiliary75.marked_mass hβ
  have hq0 : ∀ x, 0 ≤ markedKernel L β x := fun x =>
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [← h1]
  exact hs.le_tsum x fun j _ => hq0 j

/-- Young's inequality for the interaction: `∑ (J * q)² ≤ ∑ q²`. -/
theorem conv_sq_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ∑' x, ENNReal.ofReal ((∑' y, interaction L y * markedKernel L β (x - y)) ^ 2) ≤
      ∑' x, ENNReal.ofReal (markedKernel L β x ^ 2) := by
  have hq0 : ∀ x, 0 ≤ markedKernel L β x := fun x =>
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hJ0 : ∀ y, 0 ≤ interaction L y := Bridge.interaction_nonneg L
  have hJs : Summable (interaction L) := Bridge.summable_interaction L
  have hJ1 : ∑' y, ENNReal.ofReal (interaction L y) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hJ0 hJs, Auxiliary269.tsum_interaction_eq_one hL,
      ENNReal.ofReal_one]
  have hsum : ∀ x, Summable fun y => interaction L y * markedKernel L β (x - y) := fun x =>
    Summable.of_nonneg_of_le (fun y => mul_nonneg (hJ0 y) (hq0 _))
      (fun y => mul_le_of_le_one_right (hJ0 y) (marked_le_one hβ _)) hJs
  have hpt : ∀ x, ENNReal.ofReal ((∑' y, interaction L y * markedKernel L β (x - y)) ^ 2) ≤
      ∑' y, ENNReal.ofReal (interaction L y) * ENNReal.ofReal (markedKernel L β (x - y) ^ 2) := by
    intro x
    have e1 : ENNReal.ofReal (∑' y, interaction L y * markedKernel L β (x - y)) =
        ∑' y, (ENNReal.ofReal (Real.sqrt (interaction L y))) *
          (ENNReal.ofReal (Real.sqrt (interaction L y)) *
            ENNReal.ofReal (markedKernel L β (x - y))) := by
      rw [ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (hJ0 y) (hq0 _)) (hsum x)]
      refine tsum_congr fun y => ?_
      rw [← mul_assoc, ← ENNReal.ofReal_mul (Real.sqrt_nonneg _),
        Real.mul_self_sqrt (hJ0 y), ENNReal.ofReal_mul (hJ0 y)]
    rw [ENNReal.ofReal_pow (tsum_nonneg fun y => mul_nonneg (hJ0 y) (hq0 _)), e1]
    refine tsum_cs.trans ?_
    have e2 : ∀ y, ENNReal.ofReal (Real.sqrt (interaction L y)) ^ 2 =
        ENNReal.ofReal (interaction L y) := fun y => by
      rw [← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt (hJ0 y)]
    have e3 : ∀ y, (ENNReal.ofReal (Real.sqrt (interaction L y)) *
        ENNReal.ofReal (markedKernel L β (x - y))) ^ 2 =
        ENNReal.ofReal (interaction L y) * ENNReal.ofReal (markedKernel L β (x - y) ^ 2) := fun y => by
      rw [mul_pow, e2, ENNReal.ofReal_pow (hq0 _)]
    simp only [e2, e3, hJ1, one_mul]
    exact le_rfl
  calc _ ≤ ∑' x, ∑' y, ENNReal.ofReal (interaction L y) *
        ENNReal.ofReal (markedKernel L β (x - y) ^ 2) := tsum_le_tsum hpt
    _ = ∑' y, ∑' x, ENNReal.ofReal (interaction L y) *
        ENNReal.ofReal (markedKernel L β (x - y) ^ 2) := tsum_comm
    _ = ∑' y, ENNReal.ofReal (interaction L y) * ∑' x, ENNReal.ofReal (markedKernel L β x ^ 2) := by
        refine tsum_congr fun y => ?_
        rw [ENNReal.tsum_mul_left]
        congr 1
        exact (Equiv.subRight y).tsum_eq fun x => ENNReal.ofReal (markedKernel L β x ^ 2)
    _ = _ := by rw [ENNReal.tsum_mul_right, hJ1, one_mul]

end Auxiliary426
end Z6
