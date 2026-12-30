module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.PhasedPathRemainderTermDerivativeBounds
public import Z6.Assembly.PhasedPathGeneratorPositiveTermExpansion
public import Z6.Assembly.PathAndAttachmentSpatialMomentBounds
public import Z6.Assembly.PathChordAndDomainSpatialMomentBounds
public import Z6.Assembly.UniformSpatialMoments

/-! # Phased path remainder term derivative bounds -/

public section

open Classical Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology

namespace Z6

set_option linter.unusedVariables false in
/-- Derivatives are in each physical frequency coordinate. The five terms of the positive expansion
are differentiated before their signs are combined. At rank one the weight may read the outer
configuration, seed tuple and contact labels. It is fixed during the exterior operations. This
includes the internal weights of loss:path-errors and the weights of the spatial bounds and
interpolation. -/
theorem phased_path_remainder_term_derivative_bounds
    (n : ℕ) [NeZero n] (j : ℕ) (hj : 1 ≤ j)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let lam := flowLambda L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (w η A.val b c u.val v.val : ℂ) *
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
        let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
          X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
            Ch w (phased k) - DD w (phased k)
        let line := fun (k : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) (z : ℝ) =>
          k + z • EuclideanSpace.single e (1 : ℝ)

        let B := flowB L β
        let unit := G * χ * cycleUnitU L β (n + 1)
        ∀ w : LabelWeight, (∀ η A b c u v, w η A b c u v ≤ 1) →
          (∀ A b c u v, Measurable (fun η => w η A b c u v)) → (n ≠ 1 → w = one) →
          let terms : Fin 5 → EuclideanSpace ℝ (Fin 6) → ℂ := ![
            (fun k => X w (phased k)), (fun k => Y w (phased k)),
            (fun k => (2 * G * χ : ℝ) * r k * H w (phased k)),
            (fun k => Ch w (phased k)), (fun k => DD w (phased k))]
          ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ContDiffAt ℝ (2 * j : ℕ) r k ∧
            (∀ i, ContDiffAt ℝ (2 * j : ℕ) (terms i) k) ∧ ContDiffAt ℝ (2 * j : ℕ) (E w) k ∧
            ∀ e : Fin 6,
              (∀ l : ℕ, l ≤ 2 * j →
                ‖iteratedDeriv l (fun z => r (line k e z)) 0‖ ≤ C * ξ ^ l) ∧
              (∀ i, ‖iteratedDeriv (2 * j) (fun z => terms i (line k e z)) 0‖ ≤
                C * ξ ^ (2 * j) * χ ^ (n + 3) * G ^ (n - 1) * B ^ n) ∧
              ‖iteratedDeriv (2 * j) (fun z => E w (line k e z)) 0‖ ≤
                C * unit * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)) := by
  exact Z6.phased_path_remainder_term_derivative_bounds_of_inputs
    (fun L hL β hβ n _x_6 => Z6.phased_path_generator_positive_term_expansion L hL β hβ n)
    (fun n _x_2 j hj δ c₀ K K' hδ hc₀ hc₀₁ M => Z6.path_and_attachment_spatial_moment_bounds n j hj δ c₀ K K' hδ hc₀ hc₀₁ M)
    (fun n _x_2 j hj δ c₀ K K' hδ hc₀ hc₀₁ M => Z6.path_chord_and_domain_spatial_moment_bounds n j hj δ c₀ K K' hδ hc₀ hc₀₁ M)
    Z6.uniform_spatial_moments n j hj δ c₀ K K' hδ hc₀ hc₀₁

end Z6
