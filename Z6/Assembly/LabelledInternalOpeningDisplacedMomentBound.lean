module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.LabelledInternalOpeningDisplacedMomentBound
public import Z6.Assembly.LabelledInternalOpeningDisplacedSwitchingBound
public import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt
public import Z6.Assembly.UniformSpatialMoments
public import Z6.Assembly.SpatialWeightAndResolvedContactPairMoments

/-! # Labelled internal opening displaced moment bound -/

public section

open MeasureTheory
open scoped NNReal ENNReal
open Z6.TreeWitnesses (Site)

namespace Z6

set_option linter.unusedVariables false in
/-- `w_j(v) = (1+|v|/ξ)^(2j)`. Apply the switching bound with `f = w_j` and `φ = e_z`, where `a_β⁻¹
Lip_d(e_z) ≤ z/(Gχ)`. Then replace the deficit by `τ(x'-x)τ(y'-y)`. The two exterior sums cost
`C_j χ² w_j(y-x)`, and the contact displacements cost a fixed constant. Resolve one contact of
`W²` in the pair law `ℚ` and apply Cauchy-Schwarz with `ℚY² ≤ C` and the fourth moments `ℚw_j(x₁)⁴
+ ℚw_j(y-c₁)⁴ ≤ C/G`. The total is `(z/(Gχ))·χ²·G²χ³·G^(-1/2) = z χ⁴ G^(1/2)`.
The bound is stated without `B`; the form with `B` follows since `B ≥ β ≥ 1/2`, and either form
gives the factor `λ⁻²`. The order is fixed before `L`, and `C` depends on `j` and the entry data. -/
theorem labelled_internal_opening_displaced_moment_bound
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∀ j : ℕ, 1 ≤ j → ∀ M : ℝ, ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let ξ := corrLength L β
        let w (v : Site) : ℝ≥0 := Real.toNNReal ((1 + ‖latticeEuclid v‖ / ξ) ^ (2 * j))
        let g (U : Finset Site) (b c : Site) : ℝ≥0∞ :=
          ∑' x : {v : Site // v ∉ U}, ∑' y : {v : Site // v ∉ U},
            ENNReal.ofReal (interaction L ((x : Site) - b)) *
              ENNReal.ofReal (interaction L ((y : Site) - c)) *
              ∑' x' : Site, ∑' y' : Site,
                (w (y' - x') : ℝ≥0∞) * ‖vertexDeficit L β U x x' y y'‖ₑ
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2),
          let test := clockTest (clockScale L β) (z : ℂ)
          rootBracket L β (fun ω => finLift fun F =>
            ∑ b ∈ F, ∑ c ∈ F,
              (∑' e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F},
                ENNReal.ofReal (bondRate L e) *
                  ‖test (pivotalDist (Function.update ω e true) b c) -
                    test (pivotalDist ω b c)‖ₑ) *
                g F b c) ≤
            ENNReal.ofReal (C * chiReal L β ^ 4 * flowG L β ^ (1 / 2 : ℝ)) := by
  exact Z6.labelled_internal_opening_displaced_moment_bound_of_inputs
    (fun _L hL _β hβ0 hβ f φ => Z6.labelled_internal_opening_displaced_switching_bound hL hβ0 hβ f φ)
    Z6.exterior_deficits_nonneg_and_domain_order Z6.uniform_spatial_moments
    Z6.spatial_weight_and_resolved_contact_pair_moments δ c₀ K K' hδ hc₀ hc₀₁

end Z6
