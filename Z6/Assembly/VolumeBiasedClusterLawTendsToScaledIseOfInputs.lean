module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
public import Z6.Proofs.VolumeBiasedClusterLawTendsToScaledIse

/-! # The volume-biased cluster law tends to the Gaussian-square scaled ISE -/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open MeasureTheory ProbabilityTheory UnitAddTorus
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical
open scoped NNReal ENNReal Topology Classical

namespace Z6

theorem volume_biased_cluster_law_tends_to_scaled_ise_of_inputs
    (h_weak_subsequential_limits_of_biased_clusters_have_tree_moments :
      ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let E := EuclideanSpace ℝ (Fin 6)
      let B := {β : ℝ≥0 // (β : ℝ≥0∞) < criticalIntensity L ∧ 0 < corrLength L β}
      let t := fun b : B => flowTime L b.1
      let law : B → ProbabilityMeasure (FiniteMeasure E) := fun b =>
        ⟨biasedClusterLaw L b.1 b.2.2, isProbabilityMeasure_biasedClusterLaw b.2.1 b.2.2⟩
      let moment := fun (j : ℕ) (w : Fin j → E) (m : FiniteMeasure E) =>
        ∏ i, charFun (m : Measure E) (w i)
      (∀ j : ℕ, ∃ t₀ : ℝ, ∀ ε > (0 : ℝ), ∃ H > (0 : ℝ), ∀ b : B, t₀ ≤ t b →
        (∫⁻ m in {m : FiniteMeasure E | H < (m.mass : ℝ)},
          (m.mass : ℝ≥0∞) ^ j ∂(law b : Measure (FiniteMeasure E))) < ENNReal.ofReal ε) ∧
      (∀ b : ℕ → B, Tendsto (t ∘ b) atTop atTop →
        ∃ (subseq : ℕ → ℕ) (Q : ProbabilityMeasure (FiniteMeasure E)), StrictMono subseq ∧
          Tendsto (law ∘ b ∘ subseq) atTop (𝓝 Q)) ∧
      ∀ b : ℕ → B, Tendsto (t ∘ b) atTop atTop →
        ∀ Q : ProbabilityMeasure (FiniteMeasure E), Tendsto (law ∘ b) atTop (𝓝 Q) →
          ∀ (j : ℕ) (w : Fin j → E),
            let u := Fin.cons (-∑ i, w i) (Fin.snoc w 0)
            Integrable (moment j w) (Q : Measure (FiniteMeasure E)) ∧
            ∫ m, moment j w m ∂(Q : Measure (FiniteMeasure E)) =
              ((∑ T : ↥(trivalentTrees j), ∏ A : ↥T.1,
                profilePsi (trivalentEdgeFrequency u T A) : ℝ) : ℂ))
    (h_biased_cluster_subsequential_laws_unique_with_gaussian_square_mass :
      ∃ L₀ : ℕ, ∀ L ≥ L₀,
      let E := EuclideanSpace ℝ (Fin 6)
      let moment := fun (j : ℕ) (w : Fin j → E) (m : FiniteMeasure E) =>
        ∏ i, charFun (m : Measure E) (w i)
      let HasTree := fun Q : ProbabilityMeasure (FiniteMeasure E) =>
        ∀ (j : ℕ) (w : Fin j → E),
          let u := Fin.cons (-∑ i, w i) (Fin.snoc w 0)
          Integrable (moment j w) (Q : Measure (FiniteMeasure E)) ∧
          ∫ m, moment j w m ∂(Q : Measure (FiniteMeasure E)) =
            ((∑ T : ↥(trivalentTrees j), ∏ A : ↥T.1,
              profilePsi (trivalentEdgeFrequency u T A) : ℝ) : ℂ)
      (∀ Q, HasTree Q →
        (Q : Measure (FiniteMeasure E)).map (fun m => (m.mass : ℝ)) =
          (gaussianReal 0 1).map (fun g => g ^ 2)) ∧
      ∀ Q Q', HasTree Q → HasTree Q' → Q = Q') :
    ∃ L₀ : ℕ, ∀ L ≥ L₀,
      ∀ (P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)))), IsISELaw P →
        let E := EuclideanSpace ℝ (Fin 6)
        let B := {β : ℝ≥0 // (β : ℝ≥0∞) < criticalIntensity L ∧ 0 < corrLength L β}
        let law : B → ProbabilityMeasure (FiniteMeasure E) := fun b =>
          ⟨biasedClusterLaw L b.1 b.2.2, isProbabilityMeasure_biasedClusterLaw b.2.1 b.2.2⟩
        let limit := ((gaussianReal 0 1).prod P).map (fun p : ℝ × ProbabilityMeasure E =>
          (p.1 ^ 2).toNNReal • p.2.toFiniteMeasure.map (fun x => (p.1 ^ 2) ^ (1 / 4 : ℝ) • x))
        ∃ Q : ProbabilityMeasure (FiniteMeasure E), (Q : Measure (FiniteMeasure E)) = limit ∧
          Tendsto law (comap (fun b : B => flowTime L b.1) atTop) (𝓝 Q) := by
  exact Z6.volume_biased_cluster_law_tends_to_scaled_ise_alt_of_inputs h_weak_subsequential_limits_of_biased_clusters_have_tree_moments h_biased_cluster_subsequential_laws_unique_with_gaussian_square_mass

end Z6
