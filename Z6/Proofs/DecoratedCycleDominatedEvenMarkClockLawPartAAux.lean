module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
import Z6.Evolution.PhiBounds
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.MarkedRowCrudeSquareBound

/-!
# Continuity and local integrability of the capped diagonal

The argument applies on any closed frequency ball.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- A cap bounded by one gives a continuous diagonal at every subcritical intensity. -/
private theorem aux30_continuous_dominated_diagonal {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ)
    (cap : Finset Site → (Fin m → Site) → ℝ≥0) (hcap : ∀ A v, cap A v ≤ 1) :
    Continuous (fun θ : UnitAddTorus (Fin 6) =>
      let u := normalizedMark L β θ
      let f := finLift fun A : Finset Site =>
        (∑ v : Fin m → A, (cap A (fun j => (v j).val) : ℝ)) / zetaReal L β ^ m
      (clusterInner L β u (fun A => (f A : ℂ) * u A)).re) := by
  let f := finLift fun A : Finset Site =>
    (∑ v : Fin m → A, (cap A (fun j => (v j).val) : ℝ)) / zetaReal L β ^ m
  -- The lower bound for phi is uniform in the torus frequency.
  let p := Real.exp (-(β : ℝ)) / chiReal L β
  have hφ θ := phi_bounds_of_inputs (fun _ _ hb => fourier_mark_norm hb) hL hβ θ
  have hp : 0 < p := (hφ 0).2.2.1
  let U := 1 / Real.sqrt p
  have hU (θ : UnitAddTorus (Fin 6)) (A : Set Site) : ‖normalizedMark L β θ A‖ ≤ U := by
    rw [normalizedMark, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg _)]
    exact (div_le_div_of_nonneg_right (Auxiliary265.norm_fourierMark_le θ A) (Real.sqrt_nonneg _)).trans
      (one_div_le_one_div_of_le (Real.sqrt_pos.2 hp) (Real.sqrt_le_sqrt (hφ θ).2.2.2))
  -- Each of the size(A)^m label assignments contributes at most one.
  let B := |zetaReal L β ^ m|⁻¹
  let size (A : Set Site) : ℝ := (A.encard : ℝ≥0∞).toReal
  have hf (A : Set Site) (hA : A.Finite) : ‖f A‖ ≤ B * size A ^ m := by
    rw [← hA.coe_toFinset]
    simp only [f, finLift_coe, norm_div, Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg
      fun _ _ => NNReal.coe_nonneg _), size, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast]
    rw [div_eq_inv_mul]
    apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (abs_nonneg _))
    calc
      _ ≤ ∑ _v : Fin m → hA.toFinset, (1 : ℝ) :=
        Finset.sum_le_sum fun v _ => by exact_mod_cast hcap hA.toFinset (fun j => (v j).val)
      _ = _ := by simp
  let G (θ : UnitAddTorus (Fin 6)) (A : Set Site) : ℂ :=
    (size A : ℂ) * (conj (normalizedMark L β θ A) * ((f A : ℂ) * normalizedMark L β θ A))
  -- Volume bias adds one power of the cluster size to the bound.
  have hmoment : Integrable (fun ω => size (cluster ω 0) ^ (m + 1))
      (percolationMeasure L β) := by
    simpa only [size, ENNReal.toReal_pow] using
      integrable_toReal_of_lintegral_ne_top (measurable_encard_cluster.pow_const (m + 1)).aemeasurable
        (volumeMoment_lt_top hβ (m + 1)).ne
  have hfinite : ∀ᵐ ω ∂percolationMeasure L β, (cluster ω 0).Finite :=
    (ae_encard_cluster_ne_top hβ).mono fun _ h =>
      Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp h)
  have hG : Continuous (fun θ => ∫ ω, G θ (cluster ω 0) ∂percolationMeasure L β) := by
    refine continuous_of_dominated (bound := fun ω => (B * U ^ 2) * size (cluster ω 0) ^ (m + 1))
      (fun θ => Auxiliary265.aestronglyMeasurable_comp_cluster hβ (G θ)) ?_
      (hmoment.const_mul _) ?_
    · intro θ
      filter_upwards [hfinite] with ω hω
      let A := cluster ω 0
      have hs : 0 ≤ size A := ENNReal.toReal_nonneg
      change ‖G θ A‖ ≤ _
      simp only [G, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg hs]
      calc
        _ ≤ size A * (U * ((B * size A ^ m) * U)) := by
          have huA := hU θ A
          have hfA : |f A| ≤ B * size A ^ m := hf A hω
          have hB : 0 ≤ B * size A ^ m := by dsimp [B]; positivity
          gcongr
        _ = _ := by change _ = (B * U ^ 2) * size A ^ (m + 1); rw [pow_succ]; ring
    · filter_upwards [hfinite] with ω hω
      have hX : Continuous (fun θ => fourierMark θ (cluster ω 0)) := by
        rw [← hω.coe_toFinset]
        exact Auxiliary214.continuous_X _
      have hu : Continuous (fun θ => normalizedMark L β θ (cluster ω 0)) :=
        hX.div (Complex.continuous_ofReal.comp ((Auxiliary214.continuous_phi hβ).sqrt)) fun θ =>
          Complex.ofReal_ne_zero.mpr ((Real.sqrt_pos.2 (hp.trans_le (hφ θ).2.2.2)).ne')
      exact continuous_const.mul ((Complex.continuous_conj.comp hu).mul (continuous_const.mul hu))
  exact Complex.continuous_re.comp (hG.div_const _)

private theorem aux30_continuous_clock_weight (a : Fin 3) : Continuous (clockMarkWeight a) := by
  fin_cases a
  · exact continuous_const
  · exact continuous_id
  · exact continuous_id.add (continuous_const.mul (continuous_id.pow 2))

/-- A bounded cap, polynomial mark weights and nonnegative clock parameters give
an integrable model on each closed frequency ball. -/
theorem aux30_integrable_clock_model {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ)
    (cap : Finset Site → (Fin m → Site) → ℝ≥0) (hcap : ∀ A v, cap A v ≤ 1)
    (p : ℕ) {N : ℕ} (s : Finset (Fin N)) (a : Fin N → Fin 3)
    {d : ℕ} (z : Fin d → ℝ) (hz : ∀ i, 0 ≤ z i) (R : ℝ) :
    let diagonal (w : EuclideanSpace ℝ (Fin 6)) :=
      let θ : UnitAddTorus (Fin 6) :=
        fun i => ((w i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
      let u := normalizedMark L β θ
      let f := finLift fun A : Finset Site =>
        (∑ v : Fin m → A, (cap A (fun j => (v j).val) : ℝ)) / zetaReal L β ^ m
      (clusterInner L β u (fun A => (f A : ℂ) * u A)).re
    Integrable (fun w => profilePsi w ^ p * diagonal w *
      (∏ i ∈ s, clockMarkWeight (a i) (profilePsi w)) *
      ∏ i, clockRadialKernel (z i) (profilePsi w))
      (omegaMeasure.restrict {w | ‖w‖ ≤ R}) := by
  let S := EuclideanSpace ℝ (Fin 6)
  have hθ : Continuous (fun w : S => (fun i =>
      ((w i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)) : S → UnitAddTorus (Fin 6)) :=
    continuous_pi fun i =>
      continuous_quotient_mk'.comp ((PiLp.continuous_apply 2 (fun _ : Fin 6 => ℝ) i).div_const _)
  have hψ : Continuous profilePsi := by
    unfold profilePsi
    exact continuous_const.div (continuous_const.add ((continuous_norm.pow 2).div_const 12))
      (fun w => by positivity)
  have hclock (i : Fin d) : Continuous (fun w => clockRadialKernel (z i) (profilePsi w)) := by
    unfold clockRadialKernel
    simp only [RCLike.ofReal_real_eq_id, id_eq]
    have hz₀ : 0 ≤ z i := hz i
    exact (continuous_const.add (hψ.const_mul _)).inv₀ (fun w => by
      have hψ₀ : 0 ≤ profilePsi w := by unfold profilePsi; positivity
      change 1 + z i * profilePsi w ≠ 0
      exact (add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hz₀ hψ₀)).ne')
  have : IsLocallyFiniteMeasure omegaMeasure := by
    unfold omegaMeasure
    exact Measure.isLocallyFiniteMeasure_smul _ ENNReal.ofReal_ne_top
  have hcompact : IsCompact {w : S | ‖w‖ ≤ R} := by
    simpa only [Metric.closedBall, dist_zero_right] using
      isCompact_closedBall (0 : S) R
  apply ContinuousOn.integrableOn_compact hcompact
  exact (((hψ.pow _).mul ((aux30_continuous_dominated_diagonal hL hβ m cap hcap).comp hθ)).mul
    (continuous_finsetProd _ fun i _ => (aux30_continuous_clock_weight (a i)).comp hψ)).mul
      (continuous_finsetProd _ fun i _ => hclock i) |>.continuousOn

end Z6
