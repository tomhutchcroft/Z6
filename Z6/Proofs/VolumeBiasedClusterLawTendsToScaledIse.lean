module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
public import Z6.Defs.Sec9
public import Z6.Proofs.GaussianSquareScaledIseTreeMomentTransforms
import Z6.Combinatorics.ShapeCount
import TauCeti.MeasureTheory.Measure.Measurability

/-!
# The volume-biased cluster law tends to the Gaussian-square scaled ISE

Helper declarations are private or live in `Z6.VolumeBiasedClusterLawTendsToScaledIse`.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

namespace Z6

namespace VolumeBiasedClusterLawTendsToScaledIse

private theorem zeroth_moment_sum (w : Fin 0 → EuclideanSpace ℝ (Fin 6)) :
    ((∑ T : ↥(trivalentTrees 0), ∏ A : ↥T.1,
      profilePsi (trivalentEdgeFrequency (Fin.cons (-∑ i, w i) (Fin.snoc w 0) :
        Fin (0 + 2) → EuclideanSpace ℝ (Fin 6)) T A) : ℝ) : ℂ) = 1 := by
  have hcard : (trivalentTrees 0).card = 1 := by
    have := card_binaryHierarchies (k := 1) (by norm_num)
    simpa [trivalentTrees] using this
  have h1 : ∀ T : ↥(trivalentTrees 0), ∏ A : ↥T.1,
      profilePsi (trivalentEdgeFrequency (Fin.cons (-∑ i, w i) (Fin.snoc w 0) :
        Fin (0 + 2) → EuclideanSpace ℝ (Fin 6)) T A) = 1 := by
    intro T
    refine Finset.prod_eq_one fun A _ => ?_
    have : trivalentEdgeFrequency (Fin.cons (-∑ i, w i) (Fin.snoc w 0) :
        Fin (0 + 2) → EuclideanSpace ℝ (Fin 6)) T A = 0 := by
      unfold trivalentEdgeFrequency
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi : i = Fin.last 0 := Fin.ext (by omega)
      subst hi
      show (Fin.cons (-∑ i, w i) (Fin.snoc w 0) : Fin (0 + 2) → EuclideanSpace ℝ (Fin 6))
        (Fin.succ (Fin.last 0)) = 0
      rw [Fin.cons_succ]
      exact Fin.snoc_last (α := fun _ => EuclideanSpace ℝ (Fin 6)) 0 w
    rw [this]
    simp [profilePsi]
  simp only [h1, Finset.sum_const, Finset.card_univ, Fintype.card_coe, hcard]
  simp

private theorem measurable_mix :
    Measurable (fun p : ℝ × ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)) =>
      p.1.toNNReal • p.2.toFiniteMeasure.map (fun x => p.1 ^ (1 / 4 : ℝ) • x)) := by
  have hpm : Measurable fun p : ℝ × ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)) =>
      p.2.toFiniteMeasure :=
    (measurable_subtype_coe.comp measurable_snd).subtype_mk
  have hmap : Measurable fun p : ℝ × ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)) =>
      (p.2.toFiniteMeasure : Measure (EuclideanSpace ℝ (Fin 6))).map
        (fun x => p.1 ^ (1 / 4 : ℝ) • x) :=
    (TauCeti.MeasureTheory.measurable_map_finiteMeasure_of_measurable_uncurry
      (f := fun (c : ℝ) (x : EuclideanSpace ℝ (Fin 6)) => c ^ (1 / 4 : ℝ) • x)
      (by fun_prop)).comp (hpm.prodMk measurable_fst)
  have hcoe : Measurable fun p : ℝ × ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)) =>
      ((p.1.toNNReal • p.2.toFiniteMeasure.map (fun x => p.1 ^ (1 / 4 : ℝ) • x) :
        FiniteMeasure (EuclideanSpace ℝ (Fin 6))) : Measure (EuclideanSpace ℝ (Fin 6))) := by
    refine Measure.measurable_of_measurable_coe _ fun A hA => ?_
    have : ∀ p : ℝ × ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)),
        ((p.1.toNNReal • p.2.toFiniteMeasure.map (fun x => p.1 ^ (1 / 4 : ℝ) • x) :
          FiniteMeasure (EuclideanSpace ℝ (Fin 6))) : Measure (EuclideanSpace ℝ (Fin 6))) A =
        (p.1.toNNReal : ℝ≥0∞) *
          ((p.2.toFiniteMeasure : Measure (EuclideanSpace ℝ (Fin 6))).map
            (fun x => p.1 ^ (1 / 4 : ℝ) • x)) A := by
      intro p
      rw [FiniteMeasure.toMeasure_smul, smul_apply, ENNReal.smul_def, smul_eq_mul]
      rfl
    simp_rw [this]
    exact (measurable_fst.real_toNNReal.coe_nnreal_ennreal).mul
      ((Measure.measurable_coe hA).comp hmap)
  exact hcoe.subtype_mk

/-- The proposed limit is a probability measure with the tree moments. -/
private theorem proposed_limit
    (P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)))) (hP : IsISELaw P) :
    ∃ Q : ProbabilityMeasure (FiniteMeasure (EuclideanSpace ℝ (Fin 6))),
      (Q : Measure (FiniteMeasure (EuclideanSpace ℝ (Fin 6)))) =
        ((gaussianReal 0 1).prod P).map
          (fun p : ℝ × ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)) =>
            (p.1 ^ 2).toNNReal • p.2.toFiniteMeasure.map
              (fun x => (p.1 ^ 2) ^ (1 / 4 : ℝ) • x)) ∧
      ∀ (j : ℕ) (w : Fin j → EuclideanSpace ℝ (Fin 6)),
        let u := Fin.cons (-∑ i, w i) (Fin.snoc w 0)
        Integrable (fun m : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) =>
            ∏ i, charFun (m : Measure (EuclideanSpace ℝ (Fin 6))) (w i))
          (Q : Measure (FiniteMeasure (EuclideanSpace ℝ (Fin 6)))) ∧
        ∫ m, (∏ i, charFun (m : Measure (EuclideanSpace ℝ (Fin 6))) (w i))
            ∂(Q : Measure (FiniteMeasure (EuclideanSpace ℝ (Fin 6)))) =
          ((∑ T : ↥(trivalentTrees j), ∏ A : ↥T.1,
            profilePsi (trivalentEdgeFrequency u T A) : ℝ) : ℂ) := by
  have hP1 : IsProbabilityMeasure P := hP.1
  have hmeas : Measurable (fun p : ℝ × ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)) =>
      (p.1 ^ 2).toNNReal • p.2.toFiniteMeasure.map (fun x => (p.1 ^ 2) ^ (1 / 4 : ℝ) • x)) :=
    measurable_mix.comp ((measurable_fst.pow_const 2).prodMk measurable_snd)
  have hlim : ((gaussianReal 0 1).prod P).map
      (fun p : ℝ × ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)) =>
        (p.1 ^ 2).toNNReal • p.2.toFiniteMeasure.map
          (fun x => (p.1 ^ 2) ^ (1 / 4 : ℝ) • x)) =
      (((gaussianReal 0 1).map (fun g => g ^ 2)).prod P).map
        (fun p : ℝ × ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)) =>
          p.1.toNNReal • p.2.toFiniteMeasure.map (fun x => p.1 ^ (1 / 4 : ℝ) • x)) := by
    have h1 : ((gaussianReal 0 1).map (fun g : ℝ => g ^ 2)).prod P =
        ((gaussianReal 0 1).prod P).map
          (Prod.map (fun g : ℝ => g ^ 2) (id : ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)) → _)) := by
      conv_lhs => rw [← Measure.map_id (μ := P)]
      exact (Measure.map_prod_map (gaussianReal 0 1) P (by fun_prop : Measurable fun g : ℝ => g ^ 2) measurable_id)
    rw [h1, Measure.map_map measurable_mix (by fun_prop)]
    rfl
  have : IsProbabilityMeasure (((gaussianReal 0 1).prod P).map
      (fun p : ℝ × ProbabilityMeasure (EuclideanSpace ℝ (Fin 6)) =>
        (p.1 ^ 2).toNNReal • p.2.toFiniteMeasure.map
          (fun x => (p.1 ^ 2) ^ (1 / 4 : ℝ) • x))) := inferInstance
  refine ⟨⟨_, inferInstance⟩, rfl, ?_⟩
  intro j w u
  show Integrable _ ((((gaussianReal 0 1).prod P).map _)) ∧ ∫ m, _ ∂((((gaussianReal 0 1).prod P).map _)) = _
  rw [hlim]
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · refine ⟨by simp, ?_⟩
    simp only [Finset.univ_eq_empty, Finset.prod_empty, integral_const, probReal_univ, one_smul]
    exact (zeroth_moment_sum w).symm
  · exact (gaussian_square_scaled_ise_tree_moment_transforms P hP).2.2 j w hj

end VolumeBiasedClusterLawTendsToScaledIse

/-- The probability law is on the weak space of finite measures. The product of the standard Gaussian
law and the ISE law represents independence. The log-time filter runs over subcritical intensities
with positive correlation length. -/
theorem volume_biased_cluster_law_tends_to_scaled_ise_alt_of_inputs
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
  obtain ⟨L₁, h1⟩ := h_weak_subsequential_limits_of_biased_clusters_have_tree_moments
  obtain ⟨L₂, h2⟩ := h_biased_cluster_subsequential_laws_unique_with_gaussian_square_mass
  refine ⟨max L₁ L₂, fun L hL P hP => ?_⟩
  have h1' := h1 L (le_trans (le_max_left _ _) hL)
  have h2' := h2 L (le_trans (le_max_right _ _) hL)
  dsimp only at h1' h2' ⊢
  obtain ⟨-, hsub, hmom⟩ := h1'
  obtain ⟨-, huniq⟩ := h2'
  obtain ⟨Qs, hQs, hTree⟩ := VolumeBiasedClusterLawTendsToScaledIse.proposed_limit P hP
  refine ⟨Qs, hQs, Filter.tendsto_of_subseq_tendsto fun ns hns => ?_⟩
  rw [Filter.tendsto_comap_iff] at hns
  obtain ⟨sub, Q', hsm, hQ'⟩ := hsub ns hns
  have hns' := hns.comp hsm.tendsto_atTop
  have hT := hmom (ns ∘ sub) hns' Q' hQ'
  have hEq : Q' = Qs := huniq Q' Qs hT hTree
  subst hEq
  exact ⟨sub, hQ'⟩

end Z6
