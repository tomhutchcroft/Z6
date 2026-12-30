module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Assembly.JoiningPairMomentsAndPowerTails
public import Z6.Assembly.ResolvedOneContactPolynomialMoments
public import Z6.Assembly.UniformSpatialMoments
public import Z6.Proofs.SpatialWeightAndResolvedContactPairMoments

/-! # Assembly of the spatial weight and resolved contact pair moments -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The resolved one-contact law keeps one uniform mark in each cluster. The first mark represents the
origin after rerooting. The two pivotal counts are computed in their respective clusters,
including the effective exterior cluster. -/
theorem spatial_weight_and_resolved_contact_pair_moments
    (j p : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let w := fun x : Site => (1 + ‖latticeEuclid x‖ / ξ) ^ (2 * j)
        let Q (f : (Bond → Bool) → Set Site → Set Site → Site → Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              ∑' (b : A) (x : A) (c : F.val) (y : F.val),
                ENNReal.ofReal (interaction L (c.val - x.val)) * f ω A F.val b x c y) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        (∀ x y, w (x + y) ≤ w x * w y) ∧
        (∀ x, 0 < interaction L x → w x ≤ (4 : ℝ) ^ j) ∧
        Summable (fun x => (twoPoint L β x).toReal * w x) ∧
        Summable (fun x => sigmaLaw L β x * w x) ∧
        (∑' x, (twoPoint L β x).toReal * w x) ≤ C * χ ∧
        (∑' x, sigmaLaw L β x * w x) ≤ C ∧
        Q (fun _ A F _ _ _ _ => Y A F ^ 2) ≤ ENNReal.ofReal C ∧
        Q (fun ω _ _ b x _ _ => ENNReal.ofReal (((pivotalDist ω b x : ℝ) / clockScale L β) ^ p)) +
          Q (fun ω _ _ _ _ c y => ENNReal.ofReal (((pivotalDist ω c y : ℝ) / clockScale L β) ^ p)) ≤
            ENNReal.ofReal (C / G) ∧
        Q (fun _ _ _ b x _ _ => ENNReal.ofReal (w (x - b))) +
          Q (fun _ _ _ _ _ c y => ENNReal.ofReal (w (y - c))) ≤ ENNReal.ofReal (C / G) := by
  exact (Z6.spatial_weight_and_resolved_contact_pair_moments_of_inputs
    Z6.uniform_spatial_moments
    Z6.joining_pair_moments_and_power_tails
    Z6.resolved_one_contact_polynomial_moments) j p hj δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
