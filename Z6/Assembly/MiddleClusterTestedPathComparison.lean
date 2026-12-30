module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Proofs.MiddleClusterTestedPathComparisonOfInputs
public import Z6.Assembly.CommonBoundaryMassBound

/-! # Assembly of the tested middle-cluster path comparison -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The test reads the middle shape, its internal open bonds and the two contact labels in it. Both
endpoint volume labels are averaged in X.
δ ≤ 10⁻⁸, the Sec. 5 standing hypothesis, as its inputs carry it. -/
theorem middle_cluster_tested_path_comparison (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph := ContactGraph.path 2 false
        let a : Fin 3 → ℕ := ![1, 0, 1]
        ∀ (θ : UnitAddTorus (Fin 6))
          (f : Set (Fin 6 → ℤ) → Set Bond → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0),
          Measurable (fun s : Set (Fin 6 → ℤ) × Set Bond × (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
            f s.1 s.2.1 s.2.2.1 s.2.2.2) → (∀ E b x y, f E b x y ≤ 1) →
          let test := fun (η : Bond → Bool) (E : Set (Fin 6 → ℤ)) x y =>
            f E {e : Bond | η e = true ∧ ∀ v ∈ e.1, v ∈ E} x y
          let X := fourierMark θ
          let B := markedBlock L β (fun η E x y => (test η E x y : ℂ))
          let component := fun (part : ℂ → ℝ) =>
            exposureG L β graph (0 : Fin 3) a (fun η A ℓ v =>
              (test (η (1 : Fin 3)) (A (1 : Fin 3)) (ℓ (0 : Fin 2)).2 (ℓ (1 : Fin 2)).1 : ℝ≥0∞) *
                ENNReal.ofReal (part (mFourier (v (2 : Fin 3) ⟨0, by decide⟩ - v (0 : Fin 3) ⟨0, by decide⟩) θ)))
          let genuine := ((component Complex.re - component (fun z => -z.re) : ℝ) : ℂ) +
            Complex.I * ((component Complex.im - component (fun z => -z.im) : ℝ) : ℂ)
          let err := lossQ L β / (flowG L β ^ 2 * chiReal L β ^ 3) + (boundaryMass L β).toReal
          Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) *
            conj (X (cluster ω 0)) * B X (cluster ω 0)) (percolationMeasure L β) ∧
          ‖clusterInner L β X (B X) - genuine‖ ≤ err ∧ err ≤ C₀ * flowLambda L β ^ (3 / 5 : ℝ) := by
  exact middle_cluster_tested_path_comparison_of_inputs common_boundary_mass_bound
    δ M c₀ K K' hδ hc₀ hc₁

end Z6
