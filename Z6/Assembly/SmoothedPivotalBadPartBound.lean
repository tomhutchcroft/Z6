module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Proofs.SmoothedPivotalBadPartBound
public import Z6.Assembly.SigmaOffLeInteractionMuConvolution
public import Z6.Proofs.LatticeWeakConvolutionPowerBound
public import Z6.Assembly.GlobalPivotalExponentialAndCut
public import Z6.Assembly.ScaleExponentLowerBound

/-! # Assembly of the smoothed pivotal bad-part bound -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The bad part is the Russo weight strictly above the cutoff. The weak-norm bound for the current
smoothed kernel can be any past bound. -/
theorem smoothed_pivotal_bad_part_bound (P : ℝ) (hP : 0 < P) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ cut > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
    let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
    let pv := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) (ω : Bond → Bool) =>
      (β : ℝ) * a * pivotalDist (closeAt U ω) u v /
        Real.sqrt ((clusterOff U ω u).encard : ℝ≥0∞).toReal
    let bad := fun v : (Fin 6 → ℤ) => (ENNReal.ofReal (flowB L β / ((β : ℝ) * chiReal L β)) *
        ∫⁻ ω in {ω | v ∈ clusterOff (∅ : Finset (Fin 6 → ℤ)) ω 0 ∧ cut * Real.log (1 / flowLambda L β) < pv (∅ : Finset (Fin 6 → ℤ)) 0 v ω},
          ENNReal.ofReal (Real.sqrt (((clusterOff (∅ : Finset (Fin 6 → ℤ)) ω 0).encard : ℝ≥0∞).toReal /
            zetaReal L β) * pv (∅ : Finset (Fin 6 → ℤ)) 0 v ω) ∂percolationMeasure L β).toReal
    let F := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y))
    let Jbad := fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * bad (x - y))
    Summable bad ∧
    (∀ x, Jbad x ≤ (flowG L β)⁻¹ * (∑' y : Fin 6 → ℤ, F y * F (x - y))) ∧
    ∀ A : ℝ≥0∞, latticeWeakNorm L β (3 / 2) F ≤ A →
      scaledNorm L β 2 Jbad ≤ ENNReal.ofReal (C / flowG L β) * A ^ (3 / 2 : ℝ) ∧
      scaledNorm L β (ENNReal.ofReal (12 / 7)) Jbad ≤
        ENNReal.ofReal (C * flowLambda L β ^ P) * A ^ (5 / 4 : ℝ) := by
  exact smoothed_pivotal_bad_part_bound_of_inputs sigmaOff_le_interaction_mu_convolution
    lattice_weak_convolution_power_bound global_pivotal_exponential_and_cut
    scale_exponent_lower_bound P hP δ M c₀ K K' hc₀ hc₀1

end Z6
