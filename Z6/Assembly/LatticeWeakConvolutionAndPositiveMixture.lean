module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Proofs.LatticeWeakConvolutionAndPositiveMixture
public import Z6.Proofs.LatticeWeakConvolutionPowerBound
public import Z6.External.WeakLp

/-! # Assembly of the lattice weak convolution and positive mixture bound -/

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

/-- Convolution uses the lattice Haar measure. The mixture uses coordinatewise Lebesgue integrals and
the normed weak type quantity N_p. -/
theorem lattice_weak_convolution_and_positive_mixture :
    (∃ C > (0 : ℝ), ∀ (a : ℝ), 0 < a →
      let m : Measure (Fin 6 → ℤ) := ENNReal.ofReal a • Measure.count
      ∀ f : (Fin 6 → ℤ) → ℝ, MemLp f 1 m → weakK m (3 / 2) f < ⊤ →
        let M := eLpNorm f 1 m
        let K := weakK m (3 / 2) f
        let conv := fun g => convolution f g (ContinuousLinearMap.mul ℝ ℝ) m
        let pow := fun j : ℕ => (conv^[j - 1]) f
        eLpNorm (pow 2) 2 m ^ 2 + eLpNorm (pow 4) ⊤ m ≤ ENNReal.ofReal C * M * K ^ 3 ∧
        ∀ j : ℕ, 4 ≤ j →
          eLpNorm (pow j) ⊤ m ≤ ENNReal.ofReal C * M ^ (j - 3) * K ^ 3) ∧
    ∀ A > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x₀ x : ℝ, 0 < x₀ → x₀ ≤ x →
      ∀ (ξ : ℝ → ℝ) (F H : ℝ → (Fin 6 → ℤ) → ℝ) (K : ℝ≥0∞), K < ⊤ →
        let weak := fun y p (f : (Fin 6 → ℤ) → ℝ) =>
          weakN (ENNReal.ofReal ((ξ y ^ 6)⁻¹) • Measure.count) p (fun z => ξ y ^ 6 * f z)
        (∀ y ∈ Set.Icc x₀ x, 0 < ξ y ∧ ξ x / ξ y ≤ A * Real.sqrt (x / y)) →
        (∀ y ∈ Set.Icc x₀ x, (∀ z, 0 ≤ F y z ∧ 0 ≤ H y z) ∧
          (∑' z, ENNReal.ofReal (F y z)) = 1 ∧ (∑' z, ENNReal.ofReal (H y z)) = 1 ∧
          weak y (12 / 7) (H y) ≤ K) →
        (∀ z, IntervalIntegrable (fun y => H y z) volume x₀ x) →
        (∀ y ∈ Set.Icc x₀ x, ∀ z, F y z = (x₀ / y) * F x₀ z +
          y⁻¹ * ∫ v in x₀..y, H v z) →
        weak x (3 / 2) (F x) ≤
          ENNReal.ofReal C * weak x₀ (3 / 2) (F x₀) + ENNReal.ofReal C * K ^ (4 / 5 : ℝ) := by
  exact lattice_weak_convolution_and_positive_mixture_of_inputs.{0}
    lattice_weak_convolution_power_bound
    (fun X _ m _ p hp => weak_lp_normability m hp)

end Z6
