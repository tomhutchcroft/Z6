module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Assembly.AttachmentRowMarginalAndLossBounds
public import Z6.Assembly.DeficitPathSwitchingWeightBelowPivotalCap
public import Z6.Assembly.ResolvedOneContactPolynomialMoments
public import Z6.Assembly.ResolvedTwoContactMassAndMarginal
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Proofs.DeficitPathExteriorRootPivotalTail
public import Z6.Proofs.ExteriorDeficitsNonnegAndDomainOrderAlt
public import Z6.Proofs.OneContactWeightedPolynomialThreshold
public import Z6.Proofs.PolynomialTestsOfOneAndTwoContacts
public import Z6.Proofs.TwoContactPolynomialReductionToOne
public import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAlt

/-! # Plain assembly of the exterior-root pivotal tail -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The pivotal cutoff is taken on the collapsed cluster. The rerooted measure keeps the inverse
normalized volume of that cluster. The squared exterior root uses the third common-cluster moment
as well as ζ times the second moment. The freely chosen integer s supplies any fixed tail power. -/
theorem deficit_path_exterior_root_pivotal_tail (n : ℕ) [NeZero n] (α : ℝ) (hα : 0 < α) (s : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let ζ := zetaReal L β
        let μ := percolationMeasure L β
        let N := G ^ (n + 2) * χ ^ (n + 3)
        let tail (test : Finset Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β (fun ω => finLift fun F =>
            ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
              ∑ b ∈ F, ∑ c ∈ F,
                if lam ^ (-α) * clockScale L β < (pivotalDist ω b c : ℝ) then
                  ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * test F b c else 0)
        let h (m : ℕ) (F : Finset Site) (b c : Site) :=
          ∫⁻ ω, ∑' B : clustersOff F ω, (B.val.encard : ℝ≥0∞) ^ m *
            (∑' x : B.val, ENNReal.ofReal (interaction L (b - x.val))) *
            (∑' y : B.val, ENNReal.ofReal (interaction L (c - y.val))) ∂μ
        let Space := EuclideanSpace ℝ (Fin 6)
        let θ (k : Space) : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
        let phased (k : Space) (F : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B =>
            let del := (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B F x (-k)) /
              (G * χ * B.card : ℝ)
            ‖(B.card : ℂ) * (markResidual L β (θ (-k)) B - del) *
              phasedDeletionIncrement L β F B v k‖) (clusterOff F ω u)
        let H (k : Space) (F : Finset Site) (b c : Site) :=
          G * χ * F18.contactSum L F b c (fun u v =>
            ∫ ω, phased k F u v ω + phased (-k) F v u ω ∂μ)
        let K (F : Finset Site) (b c : Site) :=
          G * χ * F18.rootErrors L β F b c
            (fun B y => |(B.card : ℝ) * contactResidual L β 1 B F *
              momentDeletionIncrement L β F B 2 y|)
            (fun B x => |2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B F *
              momentDeletionIncrement L β F B 1 x| +
              |ζ * B.card * contactResidual L β 2 B F * momentDeletionIncrement L β F B 1 x|)
        let bound := C * N * G⁻¹ * lam ^ ((s + 2 : ℕ) * α + (1 / 2 : ℝ))
        (∀ (ω : Bond → Bool) (b : Site) (c : cluster ω b),
          let Z := normalizedVolume L β (cluster ω b)
          let ratio := (pivotalDist ω b c : ℝ) / clockScale L β
          (lam ^ (-α) < ratio → Z⁻¹ ≤ lam ^ (2 * α) * scaledPivotalRatio L β ω b c ^ 2) ∧
          (if lam ^ (-α) < ratio then (1 : ℝ) else 0) ≤ lam ^ ((s : ℝ) * α) * ratio ^ s) ∧
        (∀ (F : Finset Site) (b c : Site), b ∈ F → c ∈ F →
          ENNReal.ofReal (K F b c) ≤ ENNReal.ofReal (C * χ) *
              (h 3 F b c + ENNReal.ofReal ζ * h 2 F b c) ∧
          ∀ k : Space, ‖k‖ * corrLength L β ≤ 1 → ENNReal.ofReal (H k F b c) ≤
            ENNReal.ofReal (C * χ) * h 2 F b c) ∧
        tail (fun F b c => ENNReal.ofReal (K F b c)) ≤ ENNReal.ofReal (bound * ζ) ∧
        tail (fun F b c => ENNReal.ofReal ((F.card : ℝ) * H 0 F b c)) ≤ ENNReal.ofReal (bound * ζ) ∧
        ∀ k : Space, ‖k‖ * corrLength L β ≤ 1 →
          tail (fun F b c => ENNReal.ofReal (H k F b c)) ≤ ENNReal.ofReal bound := by
  exact Z6.deficit_path_exterior_root_pivotal_tail_of_inputs
    Z6.exterior_deficits_nonneg_and_domain_order
    Z6.two_contact_rerooting_with_inverse_collapsed_volume
    (Z6.polynomial_tests_of_one_and_two_contacts_of_inputs
      (Z6.Auxiliary531.one_contact_weighted_polynomial_threshold_of_inputs
        Z6.resolved_one_contact_polynomial_moments)
      (Z6.two_contact_polynomial_reduction_to_one_of_inputs
        (Z6.Auxiliary531.one_contact_weighted_polynomial_threshold_of_inputs
          Z6.resolved_one_contact_polynomial_moments)
        Z6.resolved_two_contact_mass_and_marginal))
    Z6.deficit_path_switching_weight_below_pivotal_cap
    Z6.attachment_row_marginal_and_loss_bounds
    Z6.stopped_scale_window n α hα s δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
