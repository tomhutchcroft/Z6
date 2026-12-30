module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.CommonBoundaryDyadicShellSum
public import Z6.Assembly.CommonBoundaryMiddleClusterMarginal
public import Z6.Assembly.CommonBoundarySmallRateOverlap
public import Z6.Assembly.CommonBoundaryShellContactRateComparison
public import Z6.Proofs.CommonBoundaryShellFutureVolumeMomentAlt
public import Z6.Assembly.ScaleExponentLowerBound
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the common-boundary dyadic shell sum -/

public section

open MeasureTheory UnitAddTorus Filter Set
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The sum covers the geometric shells above `r_*`. The displayed total bound includes the
contributions from both extremes. The comparison with `λ^(3/5)` is stated with its own absolute
multiplicative constant. -/
theorem common_boundary_dyadic_shell_sum
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ C₂ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let d := flowLambda L β
        let μ := boundaryMeasure L β
        let p₂ := lossP L β / ENNReal.ofReal (G ^ 2 * x ^ 3)
        let P (q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
          ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
            (mergeRate L q.1 (q.2.1 ∩ q.2.2)).toReal)))
        let R (r : ℝ) := (G * x * r) ^ 2
        let rstar := d ^ (3 / 5 : ℝ)
        let r (j : ℕ) := (2 : ℝ)⁻¹ ^ j / 8
        let shellMass (ρ : ℝ) :=
          ∫⁻ q in {q | R ρ / 4 < (q.1.card : ℝ) ∧ (q.1.card : ℝ) ≤ R ρ}, P q ∂μ
        let ℓ₀ (ρ : ℝ) := G ^ (1 / 3 : ℝ) * ρ ^ (5 / 3 : ℝ)
        let logd := Real.log (1 / d)
        let tail := G ^ (-(2 / 3) : ℝ) * rstar ^ (-(1 / 3) : ℝ) *
          (d * logd ^ 2) ^ (399 / 400 : ℝ) * logd ^ 2
        let shellBound := ENNReal.ofReal C₁ * (eta1 L β * ENNReal.ofReal logd + ENNReal.ofReal tail)
        let totalBound := ENNReal.ofReal C₁ *
          (ENNReal.ofReal (rstar + d / G) + eta1 L β * ENNReal.ofReal logd + ENNReal.ofReal tail)
        (∀ j : ℕ, rstar ≤ r j →
          0 < ℓ₀ (r j) ∧ ℓ₀ (r j) ≤ r j ∧
          ∀ ℓ : ℝ, 0 < ℓ → ℓ ≤ r j →
            shellMass (r j) ≤ ENNReal.ofReal C₁ *
              (ENNReal.ofReal ((r j / ℓ) ^ 2 * r j *
                (d * Real.log (2 / r j) ^ 2) ^ (399 / 400 : ℝ)) +
                  eta1 L β + ENNReal.ofReal (ℓ / (G * r j ^ 2)) * p₂)) ∧
        (∑' j : ℕ, if rstar ≤ r j then shellMass (r j) else 0) ≤ shellBound ∧
        boundaryMass L β ≤ totalBound ∧
        shellBound ≤ ENNReal.ofReal (C₂ * d ^ (3 / 5 : ℝ)) ∧
        totalBound ≤ ENNReal.ofReal (C₂ * d ^ (3 / 5 : ℝ)) ∧
        (3 / 5 : ℝ) < 399 / 400 - 1 / 5 - (2 / 3) * (2 / 7 + 8 * δ) := by
  exact common_boundary_dyadic_shell_sum_of_inputs
    (fun δ M c₀ K K' hδ hc₀ hc₀₁ => common_boundary_middle_cluster_marginal δ M c₀ K K' hδ hc₀ hc₀₁)
    (fun δ M c₀ K K' hδ hc₀ hc₀₁ => common_boundary_small_rate_overlap δ M c₀ K K' hδ hc₀ hc₀₁)
    (fun δ M c₀ K K' hδ hc₀ hc₀₁ =>
      common_boundary_shell_contact_rate_comparison δ M c₀ K K' hδ hc₀ hc₀₁)
    (fun δ M c₀ K K' hδ hc₀ hc₀₁ =>
      common_boundary_shell_future_volume_moment δ M c₀ K K' hδ hc₀ hc₀₁)
    (fun δ M c₀ K K' hc₀ hc₀1 hδ => scale_exponent_lower_bound δ M c₀ K K' hc₀ hc₀1 hδ)
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 => stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
