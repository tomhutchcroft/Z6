module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Proofs.EntryEarlyWindowPositiveVariationOfInputs
public import Z6.Assembly.DeletedTwoPointIntensityDerivative
public import Z6.Assembly.SigmaOffEqPivotalWeight

/-! # Early-window positive variation -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- χ is a continuous increasing chart on the history (dχ/dβ = Gχ² > 0, see `Z6.flow_variables`),
σ^U = d_χ τ^U (ana:section#deleted-sigma-h-derivative), so with b = σ - aτ/y the linear equation
dτ/dy = aτ/y + b gives the variation-of-constants identity. With the constant clip a ≤ H⁻², H =
log(1/j), on [j^W χ, χ]: log E ≤ W H / H² = W/H ≤ log 2 for L large.
The lookback window is the one in the statement. -/
theorem entry_early_window_positive_variation (W Klook : ℝ) (hW : 0 < W) (hKlook : 0 ≤ Klook) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let x := chiReal L β
      let v₀ := entryJ L ^ W
      let x₀ := v₀ * x
      ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
        (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y) ∧
        let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
          (twoPointOff L (B y) U u v).toReal
        let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
        let H := Real.log (1 / entryJ L)
        let a := fun U u v y => if τ U u v y = 0 then 0
          else min ((H ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
        let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
        let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
        ((∀ (U : Finset (Fin 6 → ℤ)) u v,
          IntervalIntegrable (fun y => a U u v y / y) volume x₀ x ∧
          IntervalIntegrable (fun y => E U u v y * b U u v y) volume x₀ x ∧
          τ U u v x = E U u v x₀ * τ U u v x₀ + ∫ y in x₀..x, E U u v y * b U u v y) ∧
        (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x → 1 ≤ E U u v y ∧ E U u v y ≤ 2)) := by
  exact entry_early_window_positive_variation_of_inputs
    (fun L hL β hβ0 hβ U u v =>
      deleted_two_point_intensity_derivative hL hβ0 hβ U u v)
    (fun L hL β hβ0 hβ U u v =>
      sigmaOff_eq_pivotal_weight hL hβ0 hβ U u v)
    W Klook hW hKlook

end Z6
