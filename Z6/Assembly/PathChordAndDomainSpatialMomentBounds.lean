module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.PathChordAndDomainSpatialMomentBounds
public import Z6.Assembly.SwitchingLemma
public import Z6.Assembly.PathSwitchingCollapseIdentity
public import Z6.Assembly.AdditiveWeightedExteriorDomainChange
public import Z6.Assembly.SpatialWeightAndResolvedContactPairMoments
public import Z6.Assembly.PhasedPathGeneratorPositiveTermExpansion

/-! # Path chord and domain spatial moment bounds -/

public section

open Classical MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology

namespace Z6

set_option linter.unusedVariables false in
/-- The additional chord is a rate between distinct path clusters; the domain term integrates the
nonnegative pointwise deletion difference. -/
theorem path_chord_and_domain_spatial_moment_bounds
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
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let weight := fun z : Site => (((1 + ‖latticeEuclid z‖ / ξ) ^ (2 * j) : ℝ) : ℂ)
        let B := flowB L β

        (Ch one weight).re ≤ C * χ ^ (n + 3) * G ^ ((n : ℝ) - 1 / 2) * B ^ (n - 1) ∧
        (DD one weight).re ≤ C * χ ^ (n + 3) * G ^ ((n : ℝ) + 1 / 2) * B ^ n ∧
        (n = 1 → (labelledDomainLoss L β weight (fun _ => 1)).re ≤
          C * χ ^ 4 * G ^ (3 / 2 : ℝ) * B) := by
  exact Z6.path_chord_and_domain_spatial_moment_bounds_of_inputs
    (fun _L hL _β hβ0 hβ => Z6.switching_lemma hL hβ0 hβ)
    (fun L hL β hβ₀ hβ n _inst => Z6.path_switching_collapse_identity L hL β hβ₀ hβ n)
    Z6.additive_weighted_exterior_domain_change Z6.spatial_weight_and_resolved_contact_pair_moments
    (fun L hL β hβ n _inst => Z6.phased_path_generator_positive_term_expansion L hL β hβ n)
    n j hj δ c₀ K K' hδ hc₀ hc₀₁

end Z6
