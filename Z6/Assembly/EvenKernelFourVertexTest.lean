module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.EvenKernelFourVertexTest
public import Z6.Concentration.TreeConsumers
public import Z6.Assembly.StoppedNormalizedVolumeMoments

/-! # Assembly of the four-vertex test for even kernels -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

theorem even_kernel_four_vertex_test (p : ℝ) (hp : 3 < p) (hp4 : p ≤ 4)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ g : (Fin 6 → ℤ) → ℝ, (∀ x, g (-x) = g x) → Summable (fun x => g x ^ 2) →
      volumeBiased L β (fun A => ENNReal.ofReal
        ((corrLength L β ^ 6 *
          (((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, g ((x : (Fin 6 → ℤ)) - y))) /
          zetaReal L β) ^ 2) ≤
        (ENNReal.ofReal (C * flowV L β ^ (-p / 4)) *
          (eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β)) ^ (p / 2) * scaledNorm L β 2 g) ^ 2 := by
  exact even_kernel_four_vertex_test_of_inputs
    (fun L β hβ g hg hg2 a ha gt hgt => Z6.four_point_tree_bound hβ g hg hg2 ha gt hgt)
    Z6.stopped_normalized_volume_moments p hp hp4 δ M c₀ K K' hc₀ hc₀1

end Z6
