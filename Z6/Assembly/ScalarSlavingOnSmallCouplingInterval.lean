module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.ScalarSlavingOnSmallCouplingInterval
import Z6.Assembly.ScalarEvolution

/-! # Assembly of scalar slaving on a small coupling interval -/

public section

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

private theorem scalar_evolution_adapter
    (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
    let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
    ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (vRate L) (Set.Ici 0) β ∧
      timeDeriv L (vRate L) β + (1 + gRate L β + vRate L β / 3) * vRate L β =
        (derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
            2 / 3 * vRate L β ^ 2) - 3 * gRate L β) ∧
    ((∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
      DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ (uRate L) (Set.Ici 0) β ∧
      timeDeriv L (uRate L) β + (1 + gRate L β + uRate L β) * uRate L β =
        (derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
              (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β) -
          2 * gRate L β) ∧
    (DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
      timeDeriv L (flowLambda L) β = (2 * vRate L β - 3 * uRate L β) * flowLambda L β) := by
  exact @scalar_evolution L _hL β _hβ0 _hβ

/-- C and C' are fixed before the threshold on the entry coupling. The deterministic lemma is stated
in log-time. -/
theorem scalar_slaving_on_small_coupling_interval
    (C C' : ℝ) (hC : 0 < C) (hC' : 0 < C') :
    ∃ lam₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ),
    ∀ (s₀ T ε ε₀ : ℝ), s₀ ≤ T → 0 < ε → 0 < ε₀ →
    ∀ (g v u lam F_V F_S : ℝ → ℝ),
      lam s₀ ≤ lam₀ →
      (∀ t ∈ Set.Icc s₀ T,
        0 < lam t ∧ lam t ≤ C' * lam s₀ ∧
        HasDerivAt lam ((2 * v t - 3 * u t) * lam t) t ∧
        HasDerivAt v (F_V t - 3 * g t - (1 + g t + v t / 3) * v t) t ∧
        HasDerivAt u (F_S t - 2 * g t - (1 + g t + u t) * u t) t ∧
        |g t| + |v t| + |u t| ≤ C * lam t ∧
        |(2 * v t - 3 * u t) * lam t| ≤ C * lam t ^ 2 ∧
        |g t + 3 * lam t| ≤ ε * lam t ∧ |F_V t + 15 * lam t| ≤ ε * lam t ∧
        |F_S t + (13 / 2) * lam t| ≤ ε * lam t) →
      |v s₀ + 6 * lam s₀| + |u s₀ + lam s₀ / 2| ≤ ε₀ * lam s₀ →
      ∀ t ∈ Set.Icc s₀ T,
        |v t + 6 * lam t| + |u t + lam t / 2| ≤
          C₁ * (ε + lam s₀) * lam t + 2 * ε₀ * Real.exp (-(t - s₀) / 2) * lam t := by
  exact scalar_slaving_on_small_coupling_interval_of_inputs
    scalar_evolution_adapter C C' hC hC'

end Z6
