module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Assembly.AdditiveWeightedExteriorDomainChange
import Z6.Assembly.DeficitPathSwitchingWeightBelowPivotalCap
import Z6.Assembly.PolynomialTestsOfOneAndTwoContacts
import Z6.Assembly.StoppedScaleWindow
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.CollapsedPathDomainChangeTailBounds

/-! # `collapsed_path_domain_change_tail_bounds` -/

public section

namespace Z6

open Classical MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology

/-- Expose the cluster at the J_F-weighted vertex before eliminating the inverse volume. The collapsed
pivotal-tail weight keeps the exact binomial and switching factor. The A bound uses |F| for the
additional mark after collapse. -/
theorem collapsed_path_domain_change_tail_bounds
    (n : ℕ) [NeZero n] (α : ℝ) (hα : 0 < α) (s : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        let norm := G ^ (n + 2) * χ ^ (n + 3)
        let row (F : Finset Site) (f : Finset Site → ℝ≥0∞) :=
          ∫⁻ ω, ∑' C : clustersOff F ω, mergeRate L F C.val * finLift f C.val ∂percolationMeasure L β
        let l (F C : Finset Site) (b : Site) :=
          ∑' v, ENNReal.ofReal (interaction L (v - b) * momentDeletionIncrement L β F C 1 v)
        let W (b : Site) (C : Finset Site) := ∑ v ∈ C, ENNReal.ofReal (interaction L (v - b))
        let D (p : ℕ+) (F : Finset Site) (b c : Site) :=
          row F fun C => ENNReal.ofReal |clockDeficit L β F 1 p b c -
            clockDeficit L β (F ∪ C) 1 p b c|
        let tail (f : Finset Site → Site → Site → ℝ≥0∞) :=
          rootBracket L β fun ω => finLift fun F =>
            ∑ b ∈ F, ∑ c ∈ F,
              if lam ^ (-α) * clockScale L β < (pivotalDist ω b c : ℝ) then
                ENNReal.ofReal (switchingFactor L β ^ (n - 1)) *
                  ((pivotalDist ω b c).choose (n - 1) : ℝ≥0∞) * f F b c
              else 0
        (∀ F : Finset Site, ∀ b ∈ F, ∀ c ∈ F,
          (∀ A : Finset Site, l F A b ≤ ENNReal.ofReal χ) ∧
          row F (fun A => l F A b) = row F (fun A => W b A * A.card) ∧
          D 1 F b c ≤ ENNReal.ofReal (2 * χ) * row F (fun A => A.card * (W b A + W c A)) ∧
          D 2 F b c ≤ ENNReal.ofReal (2 * χ * ζ) *
            row F (fun A => A.card * ENNReal.ofReal (1 + normalizedVolume L β A) * (W b A + W c A))) ∧
        tail (D 1) ≤ ENNReal.ofReal (C * norm * G⁻¹ * lam ^ ((s : ℝ) * α + 1 / 2)) ∧
        tail (D 2) ≤ ENNReal.ofReal (C * norm * ζ * G⁻¹ * lam ^ ((s : ℝ) * α + 1 / 2)) ∧
        tail (fun F b c => F.card * D 1 F b c) ≤
          ENNReal.ofReal (C * norm * ζ * G⁻¹ * lam ^ ((s : ℝ) * α + 1 / 2)) := by
  exact
    have h_additive_weighted_exterior_domain_change := @Z6.additive_weighted_exterior_domain_change
    have h_polynomial_tests_of_one_and_two_contacts := @Z6.polynomial_tests_of_one_and_two_contacts
    have h_deficit_path_switching_weight_below_pivotal_cap := @Z6.deficit_path_switching_weight_below_pivotal_cap
    have h_cluster_conditioning_indep := @Z6.cluster_conditioning_indep
    have h_stopped_scale_window := @Z6.stopped_scale_window
    @Z6.collapsed_path_domain_change_tail_bounds_of_inputs
        (@h_additive_weighted_exterior_domain_change) (@h_polynomial_tests_of_one_and_two_contacts)
        (@h_deficit_path_switching_weight_below_pivotal_cap) (@h_cluster_conditioning_indep)
        (@h_stopped_scale_window) n _ α hα s δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
