module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.MarkedMiddleClusterCommonBoundary
import Z6.Assembly.ContactOperatorBoundaryForm
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.ContactOperatorSelfAdjoint

/-! # Assembly of the marked middle cluster common boundary -/

public section

open MeasureTheory UnitAddTorus Filter Set
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The identities are at actual lattice positions, before Fourier transformation. Both kernels have
the same two contact weights. -/
theorem marked_middle_cluster_common_boundary
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let μ := percolationMeasure L β
        let middle := fun (A C E : Finset (Fin 6 → ℤ)) =>
          μ {ω | (E : Set (Fin 6 → ℤ)) ∈ clustersOff (A ∪ C) ω}
        let individual := fun (A C E : Finset (Fin 6 → ℤ)) =>
          if Disjoint A E ∧ Disjoint C E then
            μ {ω | (E : Set (Fin 6 → ℤ)) ∈ clusters ω} *
              ENNReal.ofReal (Real.exp ((β : ℝ) * ((mergeRate L E A).toReal + (mergeRate L E C).toReal)))
          else 0
        let tilt := fun (A C E : Finset (Fin 6 → ℤ)) =>
          ENNReal.ofReal (Real.exp (-(β : ℝ) * (mergeRate L E (A ∩ C)).toReal))
        let R := fun (A C E : Finset (Fin 6 → ℤ)) =>
          individual A C E * (1 - tilt A C E) * mergeRate L A E * mergeRate L E C
        (∀ A C E, middle A C E = individual A C E * tilt A C E ∧
          (individual A C E - middle A C E) * mergeRate L A E * mergeRate L E C = R A C E) ∧
        (∀ A C, ∀ (b : ℝ≥0) (f : Finset (Fin 6 → ℤ) → ℂ),
          (∀ E, ‖f E‖ ≤ b) →
          Summable (fun E => ((R A C E).toReal : ℂ) * f E) ∧
          ‖∑' E, ((R A C E).toReal : ℂ) * f E‖ₑ ≤ b * ∑' E, R A C E) ∧
        (∫⁻ q, overlapFactor L β q ∂boundaryMeasure L β) = boundaryMass L β ∧
        volumeBiased L β (boundaryOverlapWeight L β) = boundaryMass L β := by
  exact marked_middle_cluster_common_boundary_of_inputs
    (fun L hL β hβ θ f hf hf₂ =>
      @contact_operator_boundary_form L hL β hβ θ f hf hf₂)
    (fun L β A x E hE => @cluster_conditioning_indep L β A x E hE)
    (fun L hL β hβ θ f g hf hg hf2 hg2 =>
      @contactOperator_self_adjoint L hL β hβ θ f g hf hg hf2 hg2)
    δ M c₀ K K' hc₀ hc₁

end Z6
