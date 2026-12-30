module

public import Mathlib.Topology.Algebra.InfiniteSum.DiscreteConvolution
public import Z6.Defs.Sec2

/-!
# Definitions of Section 8 (initialization of the flow)

The kernels and energies are nonnegative and take values in `ℝ≥0∞`, so their sums and expectations
are defined even when infinite. For the first marked kernel `h`, reuse `Z6.volumeMarkedTwoPoint`
from `Z6.Defs.Sec2`.
-/

@[expose] public section

open MeasureTheory
open scoped DiscreteConvolution NNReal ENNReal

namespace Z6

/-- The unnormalized energy `P_b(A) = |A| E_b(A)` sums over all ordered pairs of sites of `A`,
including the diagonal. -/
noncomputable def pairEnergySum (b : (Fin 6 → ℤ) → ℝ≥0∞) (A : Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ∑ x ∈ A, ∑ y ∈ A, b (y - x)

/-- The pair energy `E_b(A)` divides the ordered pair sum by `|A|` once.
The energy is used on nonempty clusters. On the empty finset the same formula gives zero by the
empty sum and `ENNReal.zero_div`. -/
noncomputable def pairEnergy (b : (Fin 6 → ℤ) → ℝ≥0∞) (A : Finset (Fin 6 → ℤ)) : ℝ≥0∞ :=
  pairEnergySum b A / (A.card : ℝ≥0∞)

/-- The contracted kernel `t_b = b * (τ * τ)` uses counting convolution of the unnormalized two-point
function. -/
noncomputable def contractedPairKernel (L : ℕ) (β : ℝ≥0) (b : (Fin 6 → ℤ) → ℝ≥0∞) :
    (Fin 6 → ℤ) → ℝ≥0∞ :=
  b ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β)

/-- The second marked kernel `h₂(x) = 𝔼[|K₀|² 1(x ∈ K₀)]` uses the ordinary percolation law and
carries no mass normalization. -/
noncomputable def volumeSquaredMarkedTwoPoint (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∫⁻ ω in {ω | x ∈ cluster ω 0}, ((cluster ω 0).encard : ℝ≥0∞) ^ 2 ∂percolationMeasure L β

noncomputable def interactionSquareDiagram (L : ℕ) (β : ℝ≥0) : ℝ≥0∞ :=
  let J := fun x => ENNReal.ofReal (interaction L x)
  let τ2 := twoPoint L β ⋆ᵣ₊ twoPoint L β
  ((J ⋆ᵣ₊ J) ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) 0

namespace F17

/-- The unnormalized pair sum is the pair energy multiplied by the cluster size. -/
theorem card_mul_pairEnergy (b : (Fin 6 → ℤ) → ℝ≥0∞) (A : Finset (Fin 6 → ℤ)) :
    (A.card : ℝ≥0∞) * pairEnergy b A = pairEnergySum b A := by
  by_cases hA : A.Nonempty
  · rw [pairEnergy, mul_comm, ENNReal.div_mul_cancel]
    · exact_mod_cast hA.card_ne_zero
    · exact ENNReal.natCast_ne_top _
  · simp [Finset.not_nonempty_iff_eq_empty.mp hA, pairEnergy, pairEnergySum]

end F17
end Z6
