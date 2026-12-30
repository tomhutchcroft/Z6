module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.PivotalTruncatedExponentialBoundAlt
public import Z6.Assembly.SigmaOffEqPivotalWeight
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Proofs.GlobalPivotalExponentialAndCut

/-! # Assembly of the global pivotal exponential bound and cut -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The exceptional derivative is the positive Russo integral restricted to the indicated event. The
shell constant c is absolute. -/
theorem global_pivotal_exponential_and_cut :
    ∃ c > (0 : ℝ), ∃ C₁ > (0 : ℝ),
    ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C₂ > (0 : ℝ), ∀ P > (0 : ℝ), ∃ cut > (0 : ℝ), ∃ C₃ > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
    ∀ (U : Finset (Fin 6 → ℤ)) (u : (Fin 6 → ℤ)),
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
      (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
        Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
    (susceptibility L β)⁻¹ *
        (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal (Real.exp (c * pv U u v ω))
          ∂percolationMeasure L β) ≤ ENNReal.ofReal (C₁ * (1 + Real.log (zetaReal L β))) ∧
    C₁ * (1 + Real.log (zetaReal L β)) ≤ C₂ / flowLambda L β ∧
    (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
        ∫⁻ ω in {ω | v ∈ clusterOff U ω u ∧ cut * Real.log (1 / flowLambda L β) < pv U u v ω},
          ENNReal.ofReal (Real.sqrt (((clusterOff U ω u).encard : ℝ≥0∞).toReal /
            zetaReal L β) * pv U u v ω) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (C₃ * flowLambda L β ^ P) := by
  exact global_pivotal_exponential_and_cut_of_inputs
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 => stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    (fun L hL β hβ0 hβ U u v => sigmaOff_eq_pivotal_weight hL hβ0 hβ U u v)
    (fun L hL β hβ0 U u R hR => pivotal_truncated_exponential_bound L hL β hβ0 U u R hR)

end Z6
