module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.PhasedCycleHighDerivativeMomentBounds
public import Z6.Assembly.TwoSeededCycleSwitching
public import Z6.Assembly.UniformSpatialMoments
public import Z6.Assembly.PivotalVolumeMomentBound
public import Z6.Assembly.JoiningPairMomentsAndPowerTails
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.ScalarFourierProfileComparison
public import Z6.Assembly.SigmaTransformEqRayleigh

/-! # Assembly of the phased cycle high derivative moment bounds -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

/-- Take directional derivatives in physical frequency. The function differentiated for the error is
the remainder of the phased generator equation. -/
theorem phased_cycle_high_derivative_moment_bounds (R j : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ Cj > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r)
            (w : EuclideanSpace ℝ (Fin 6)) => phasedCycleSum L b.toNNReal r i w
        let rs := fun (w : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          (2 * G * χ : ℝ) * rs w * phase β r i w +
            ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
            ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
        let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
        let derivative := fun (g : EuclideanSpace ℝ (Fin 6) → ℂ)
            (e : Fin 6) (w : EuclideanSpace ℝ (Fin 6)) =>
          iteratedDeriv (2 * j) (fun u : ℝ => g (w + u • EuclideanSpace.single e (1 : ℝ))) 0
        ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ * ξ ≤ 1 →
          DifferentiableWithinAt ℝ (fun b => phase b r i w) (Ici 0) (β : ℝ) ∧
          ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (err r i) w ∧
          ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (phase β r i) w ∧
          ∀ e : Fin 6,
            ‖derivative (err r i) e w‖ / (G * χ) + ‖derivative (phase β r i) e w‖ ≤
              Cj * ξ ^ (2 * j) * cycleUnitU L β r * lam ^ (-2 : ℝ) := by
  exact phased_cycle_high_derivative_moment_bounds_of_inputs
    two_seeded_cycle_switching
    uniform_spatial_moments
    pivotal_volume_moment_bound
    joining_pair_moments_and_power_tails
    (fun W a hW ha => stopped_scale_window W a hW ha)
    scalar_fourier_profile_comparison
    (fun L β hβ θ => sigma_transform_eq_rayleigh hβ θ)
    R j δ M c₀ K K' hc₀ hc₀1

end Z6
