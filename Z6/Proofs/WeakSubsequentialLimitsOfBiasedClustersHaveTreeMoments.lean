module

public import Mathlib
public import Z6.Combinatorics.ShapeCount
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import Z6.Proofs.WeakSubsequentialLimitsOfBiasedClustersHaveTreeMomentsAux

/-!
# Subsequential limits of the biased cluster laws have the tree moments

Conditional form: the tightness input and the tree-moment input are hypotheses. Uniform
integrability comes from the bounded volume-biased moments, existence of subsequences from
Prokhorov, and the moment transforms of subsequential limits from a weak-limit lemma for functions
dominated by a power of the mass.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

namespace Z6
namespace Auxiliary790

theorem ennreal_mass_finLift {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (A : Set (Fin 6 → ℤ)) :
    ((finLift (biasedClusterMeasure L β hξ) A).mass : ℝ≥0∞) =
      ENNReal.ofReal (normalizedVolume L β A) := by
  have hzeta : 1 ≤ zetaReal L β := one_le_zetaReal (by simpa using hβ)
  rw [FiniteMeasure.ennreal_mass]
  by_cases hfin : A.Finite
  · rw [← hfin.coe_toFinset, finLift_coe]
    change ((zetaReal L β)⁻¹.toNNReal : ℝ≥0∞) *
        (∑ x ∈ hfin.toFinset, Measure.dirac ((corrLength L β)⁻¹ • latticeEuclid x)) Set.univ = _
    simp only [FunLike.coe_sum, Finset.sum_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      Finset.sum_const, nsmul_eq_mul, mul_one, normalizedVolume, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast]
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
  · simp [finLift, hfin, normalizedVolume, Set.Infinite.encard_eq (Set.not_finite.mp hfin)]

theorem measurable_mass_pow (p : ℕ) :
    Measurable fun m : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) => (m.mass : ℝ≥0∞) ^ p := by
  have : Continuous fun m : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) => (m.mass : ℝ≥0∞) :=
    ENNReal.continuous_coe.comp FiniteMeasure.continuous_mass
  exact this.measurable.pow_const p

theorem moment_bound {L : ℕ}
    (hvol : ∀ j : ℕ, ∀ ε > (0 : ℝ), ∃ t₀ : ℝ,
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
        let M := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ j)
        M < ⊤ ∧ |M.toReal - ((2 * j - 1)‼ : ℝ)| < ε) (p : ℕ) :
    ∃ t₀ D : ℝ, 0 ≤ D ∧ ∀ (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (hξ : 0 < corrLength L β), t₀ ≤ flowTime L β →
        ∫⁻ m : FiniteMeasure (EuclideanSpace ℝ (Fin 6)), (m.mass : ℝ≥0∞) ^ p
          ∂(biasedClusterLaw L β hξ) ≤ ENNReal.ofReal D := by
  obtain ⟨t₀, ht⟩ := hvol p 1 one_pos
  refine ⟨t₀, ((2 * p - 1)‼ : ℝ) + 1, by positivity, fun β hβ hξ h => ?_⟩
  obtain ⟨hlt, habs⟩ := ht β hβ h
  rw [lintegral_biasedClusterLaw hβ hξ _ (measurable_mass_pow p)]
  simp only [ennreal_mass_finLift hβ hξ]
  rw [← ENNReal.ofReal_toReal hlt.ne]
  exact ENNReal.ofReal_le_ofReal (by linarith [(abs_lt.1 habs).2])

theorem continuous_charFun_finiteMeasure (w : EuclideanSpace ℝ (Fin 6)) :
    Continuous fun m : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) => charFun (m : Measure _) w := by
  have h : ∀ m : FiniteMeasure (EuclideanSpace ℝ (Fin 6)), charFun (m : Measure _) w =
      ∫ v, BoundedContinuousFunction.innerProbChar w v ∂(m : Measure _) := fun m =>
    charFun_eq_integral_innerProbChar
  simp_rw [h]
  refine continuous_iff_continuousAt.2 fun m => ?_
  exact (FiniteMeasure.tendsto_iff_forall_integral_rclike_tendsto ℂ).1 tendsto_id
    (BoundedContinuousFunction.innerProbChar w)

theorem norm_moment_le {j : ℕ} (w : Fin j → EuclideanSpace ℝ (Fin 6))
    (m : FiniteMeasure (EuclideanSpace ℝ (Fin 6))) :
    ‖∏ i, charFun (m : Measure _) (w i)‖ ≤ (m.mass : ℝ) ^ j := by
  have hm : (m.mass : ℝ) = (m : Measure (EuclideanSpace ℝ (Fin 6))).real Set.univ := by
    rw [Measure.real, ← FiniteMeasure.ennreal_mass, ENNReal.coe_toReal]
  rw [norm_prod]
  calc ∏ i, ‖charFun (m : Measure _) (w i)‖ ≤ ∏ _i : Fin j, (m.mass : ℝ) :=
        Finset.prod_le_prod₀ (fun i _ => norm_nonneg _) (fun i _ => hm ▸ norm_charFun_le (w i))
    _ = _ := by simp

/-- The rescaled torus frequency is additive. -/
noncomputable def rescaledHom (ξ : ℝ) : EuclideanSpace ℝ (Fin 6) →+ UnitAddTorus (Fin 6) where
  toFun := F19.rescaledTorusFrequency ξ
  map_zero' := by
    funext i
    simp [F19.rescaledTorusFrequency]
  map_add' v w := by
    funext i
    simp [F19.rescaledTorusFrequency, add_div]

theorem markedTransform_congr {L : ℕ} {β : ℝ≥0} {n : ℕ} {h₁ h₂ : Fin (n + 2) → UnitAddTorus (Fin 6)}
    (e : h₁ = h₂) (hh₁ : ∑ i, h₁ i = 0) (hh₂ : ∑ i, h₂ i = 0) :
    markedTransform L β h₁ hh₁ = markedTransform L β h₂ hh₂ := by
  subst e; rfl

theorem rescaled_cons_snoc (ξ : ℝ) {j : ℕ} (w : Fin j → EuclideanSpace ℝ (Fin 6)) :
    (fun i => F19.rescaledTorusFrequency ξ
        ((Fin.cons (-∑ i, w i) (Fin.snoc w 0 : Fin (j + 1) → EuclideanSpace ℝ (Fin 6)) :
          Fin (j + 2) → EuclideanSpace ℝ (Fin 6)) i)) =
      (Fin.cons (-∑ i, (Fin.snoc (fun i => F19.rescaledTorusFrequency ξ (w i)) 0 :
          Fin (j + 1) → UnitAddTorus (Fin 6)) i)
        (Fin.snoc (fun i => F19.rescaledTorusFrequency ξ (w i)) 0 :
          Fin (j + 1) → UnitAddTorus (Fin 6)) : Fin (j + 2) → UnitAddTorus (Fin 6)) := by
  funext i
  refine Fin.cases ?_ (fun k => ?_) i
  · simp only [Fin.cons_zero]
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.snoc_castSucc, Fin.snoc_last, add_zero]
    exact (map_neg (rescaledHom ξ) _).trans (by rw [map_sum]; rfl)
  · simp only [Fin.cons_succ]
    refine Fin.lastCases ?_ (fun k => ?_) k
    · simp only [Fin.snoc_last]
      exact (rescaledHom ξ).map_zero
    · simp only [Fin.snoc_castSucc]

theorem tendsto_moment_transform {L : ℕ}
    (hTree : ∀ n : ℕ, 1 ≤ n → ∀ R ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ t₀ : ℝ,
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          ∀ (w : Fin (n + 2) → EuclideanSpace ℝ (Fin 6)), (∑ i, w i = 0) →
          (∀ i, ‖w i‖ ≤ R) →
          let h := fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)
          ∃ hh : ∑ i, h i = 0,
            0 < corrLength L β ∧
            ‖markedTransform L β h hh -
              ((∑ T : ↥(trivalentTrees n), ∏ A : ↥T.1,
                profilePsi (trivalentEdgeFrequency w T A) : ℝ) : ℂ)‖ < ε)
    {j : ℕ} (hj : 1 ≤ j) (w : Fin j → EuclideanSpace ℝ (Fin 6)) (β : ℕ → ℝ≥0)
    (hβ : ∀ n, (β n : ℝ≥0∞) < criticalIntensity L) (hξ : ∀ n, 0 < corrLength L (β n))
    (ht : Tendsto (fun n => flowTime L (β n)) atTop atTop) :
    Tendsto (fun n => biasedClusterMomentTransform L (β n) (hξ n) w) atTop
      (𝓝 ((∑ T : ↥(trivalentTrees j), ∏ A : ↥T.1,
        profilePsi (trivalentEdgeFrequency
          (Fin.cons (-∑ i, w i) (Fin.snoc w 0) : Fin (j + 2) → EuclideanSpace ℝ (Fin 6)) T A) :
          ℝ) : ℂ)) := by
  set u : Fin (j + 2) → EuclideanSpace ℝ (Fin 6) := Fin.cons (-∑ i, w i) (Fin.snoc w 0) with hu
  have hsum : ∑ i, u i = 0 := by
    rw [hu, Fin.sum_univ_succ, Fin.cons_zero, Fin.sum_univ_castSucc]
    simp only [Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, add_zero]
    abel
  have hbd : ∀ i, ‖u i‖ ≤ ∑ i, ‖w i‖ := by
    intro i
    refine Fin.cases ?_ (fun k => ?_) i
    · rw [hu, Fin.cons_zero, norm_neg]
      exact norm_sum_le _ _
    · rw [hu, Fin.cons_succ]
      refine Fin.lastCases ?_ (fun k => ?_) k
      · simp only [Fin.snoc_last, norm_zero]
        exact Finset.sum_nonneg fun i _ => norm_nonneg _
      · simp only [Fin.snoc_castSucc]
        exact Finset.single_le_sum (f := fun i => ‖w i‖) (fun i _ => norm_nonneg _)
          (Finset.mem_univ k)
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t₀, ht₀⟩ := hTree j hj (∑ i, ‖w i‖) (Finset.sum_nonneg fun i _ => norm_nonneg _) ε hε
  filter_upwards [ht.eventually_ge_atTop t₀] with n hn
  obtain ⟨hh, -, hnorm⟩ := ht₀ (β n) (hβ n) hn u hsum hbd
  rw [dist_eq_norm]
  have e : markedTransform L (β n) (fun i => F19.rescaledTorusFrequency (corrLength L (β n)) (u i))
      hh = biasedClusterMomentTransform L (β n) (hξ n) w := by
    unfold biasedClusterMomentTransform
    exact markedTransform_congr (rescaled_cons_snoc _ w) _ _
  rw [← e]
  exact hnorm

theorem tree_sum_zero (w : Fin 0 → EuclideanSpace ℝ (Fin 6)) :
    (∑ T : ↥(trivalentTrees 0), ∏ A : ↥T.1,
      profilePsi (trivalentEdgeFrequency
        (Fin.cons (-∑ i, w i) (Fin.snoc w 0) : Fin (0 + 2) → EuclideanSpace ℝ (Fin 6)) T A) :
        ℝ) = 1 := by
  have hz : ∀ (T : ↥(trivalentTrees 0)) (A : ↥T.1), profilePsi (trivalentEdgeFrequency
      (Fin.cons (-∑ i, w i) (Fin.snoc w 0) : Fin (0 + 2) → EuclideanSpace ℝ (Fin 6)) T A) = 1 := by
    intro T A
    have h0 : trivalentEdgeFrequency
        (Fin.cons (-∑ i, w i) (Fin.snoc w 0) : Fin (0 + 2) → EuclideanSpace ℝ (Fin 6)) T A = 0 := by
      unfold trivalentEdgeFrequency
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Fin.cons_succ, show i = Fin.last 0 from Fin.ext (by omega), Fin.snoc_last]
    rw [h0]
    simp [profilePsi]
  rw [Finset.sum_congr rfl (fun T _ => Finset.prod_eq_one (fun A _ => hz T A))]
  have hc : Fintype.card ↥(trivalentTrees 0) = 1 := by
    rw [Fintype.card_coe]
    exact (card_binaryHierarchies (le_refl 1)).trans (by decide)
  rw [Finset.sum_const, Finset.card_univ, hc]
  simp

end Auxiliary790

/-- The free frequencies are followed by a zero-frequency leaf for the bias, and the negative sum is
the root frequency. Uniform integrability is a tail integral over the varying laws. Every weakly
converging subsequence has the specified moments, and every sequence tending to late time has such
a subsequence. -/
theorem weak_subsequential_limits_of_biased_clusters_have_tree_moments_of_inputs
    (h_volume_biased_cluster_laws_and_means_tight :
      ∃ L₀ : ℕ, ∀ L ≥ L₀,
        let E := EuclideanSpace ℝ (Fin 6)
        let B := {β : ℝ≥0 // (β : ℝ≥0∞) < criticalIntensity L ∧ 0 < corrLength L β}
        let t := fun b : B => flowTime L b.1
        let law := fun b : B => biasedClusterLaw L b.1 b.2.2
        let mean := fun b : B => (law b).bind (fun m : FiniteMeasure E => (m : Measure E))
        (∀ w : E, Tendsto (fun b => charFun (mean b) w) (comap t atTop)
          (𝓝 ((profilePsi w : ℂ) ^ 2))) ∧
        ∃ t₀ : ℝ,
          (∀ b : B, t₀ ≤ t b → IsFiniteMeasure (mean b)) ∧
          IsTightMeasureSet (mean '' {b : B | t₀ ≤ t b}) ∧
          IsTightMeasureSet (law '' {b : B | t₀ ≤ t b}))
    (h_marked_transform_tree_limit_and_volume_moments :
      ∃ L₀ : ℕ, ∀ L ≥ L₀,
        (∀ n : ℕ, 1 ≤ n → ∀ R ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ t₀ : ℝ,
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
            ∀ (w : Fin (n + 2) → EuclideanSpace ℝ (Fin 6)), (∑ i, w i = 0) →
            (∀ i, ‖w i‖ ≤ R) →
            let h := fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)
            ∃ hh : ∑ i, h i = 0,
              0 < corrLength L β ∧
              ‖markedTransform L β h hh -
                ((∑ T : ↥(trivalentTrees n), ∏ A : ↥T.1,
                  profilePsi (trivalentEdgeFrequency w T A) : ℝ) : ℂ)‖ < ε) ∧
        ∀ j : ℕ, ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0,
          (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
            let M := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ j)
            M < ⊤ ∧ |M.toReal - ((2 * j - 1)‼ : ℝ)| < ε) :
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
                profilePsi (trivalentEdgeFrequency u T A) : ℝ) : ℂ) := by
  obtain ⟨L₁, hT⟩ := h_volume_biased_cluster_laws_and_means_tight
  obtain ⟨L₂, hM⟩ := h_marked_transform_tree_limit_and_volume_moments
  refine ⟨max L₁ L₂, fun L hL => ?_⟩
  obtain ⟨-, t₁, -, -, htight⟩ := hT L (le_trans (le_max_left _ _) hL)
  obtain ⟨hTree, hvol⟩ := hM L (le_trans (le_max_right _ _) hL)
  intro E B t law moment
  refine ⟨?_, ?_, ?_⟩
  · intro j
    obtain ⟨t₀, D, hD0, hb⟩ := Auxiliary790.moment_bound hvol (j + 1)
    refine ⟨t₀, fun ε hε => ⟨2 * (D + 1) / ε, by positivity, fun b hb' => ?_⟩⟩
    have hH : 0 < 2 * (D + 1) / ε := by positivity
    set H : ℝ := 2 * (D + 1) / ε with hHdef
    have hmass : Continuous fun m : FiniteMeasure E => (m.mass : ℝ) :=
      NNReal.continuous_coe.comp FiniteMeasure.continuous_mass
    have hS : MeasurableSet {m : FiniteMeasure E | H < (m.mass : ℝ)} :=
      measurableSet_lt measurable_const hmass.measurable
    have key : ∫⁻ m in {m : FiniteMeasure E | H < (m.mass : ℝ)}, (m.mass : ℝ≥0∞) ^ j
        ∂(biasedClusterLaw L b.1 b.2.2) < ENNReal.ofReal ε := by
      have h1 : ENNReal.ofReal H * ∫⁻ m in {m : FiniteMeasure E | H < (m.mass : ℝ)},
          (m.mass : ℝ≥0∞) ^ j ∂(biasedClusterLaw L b.1 b.2.2) ≤ ENNReal.ofReal D := by
        rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
        calc ∫⁻ m in {m : FiniteMeasure E | H < (m.mass : ℝ)}, ENNReal.ofReal H *
              (m.mass : ℝ≥0∞) ^ j ∂(biasedClusterLaw L b.1 b.2.2)
            ≤ ∫⁻ m in {m : FiniteMeasure E | H < (m.mass : ℝ)}, (m.mass : ℝ≥0∞) ^ (j + 1)
                ∂(biasedClusterLaw L b.1 b.2.2) := by
              refine setLIntegral_mono' hS fun m hm => ?_
              have hm' : ENNReal.ofReal H ≤ (m.mass : ℝ≥0∞) := by
                rw [← ENNReal.ofReal_coe_nnreal]
                exact ENNReal.ofReal_le_ofReal (le_of_lt hm)
              calc ENNReal.ofReal H * (m.mass : ℝ≥0∞) ^ j ≤ (m.mass : ℝ≥0∞) * (m.mass : ℝ≥0∞) ^ j :=
                    by gcongr
                _ = _ := (pow_succ' _ _).symm
          _ ≤ ∫⁻ m, (m.mass : ℝ≥0∞) ^ (j + 1) ∂(biasedClusterLaw L b.1 b.2.2) :=
              setLIntegral_le_lintegral _ _
          _ ≤ ENNReal.ofReal D := hb b.1 b.2.1 b.2.2 hb'
      have h2 : ∫⁻ m in {m : FiniteMeasure E | H < (m.mass : ℝ)}, (m.mass : ℝ≥0∞) ^ j
          ∂(biasedClusterLaw L b.1 b.2.2) ≤ ENNReal.ofReal D / ENNReal.ofReal H := by
        rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 hH).ne')
          (Or.inl ENNReal.ofReal_ne_top), mul_comm]
        exact h1
      refine h2.trans_lt ?_
      rw [← ENNReal.ofReal_div_of_pos hH, ENNReal.ofReal_lt_ofReal_iff hε, div_lt_iff₀ hH, hHdef]
      have : ε * (2 * (D + 1) / ε) = 2 * (D + 1) := by field_simp
      rw [this]; linarith
    exact key
  · intro b hb
    obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (hb.eventually_ge_atTop t₁)
    have htight' : IsTightMeasureSet
        (Set.range fun n => ((law (b (n + n₀)) : ProbabilityMeasure (FiniteMeasure E)) :
          Measure (FiniteMeasure E))) := by
      refine htight.subset ?_
      rintro - ⟨n, rfl⟩
      exact ⟨b (n + n₀), hn₀ (n + n₀) (by omega), rfl⟩
    obtain ⟨sq, P, hsq, hlim⟩ := Prokhorov.exists_subseq_tendsto_finiteMeasure htight'
    refine ⟨fun k => sq k + n₀, P, fun a c h => ?_, hlim⟩
    have := hsq h
    simp only
    omega
  · intro b hb Q hQ j w
    obtain ⟨t₀, D, hD0, hbd⟩ := Auxiliary790.moment_bound hvol (j + 1)
    have hev : ∀ᶠ n in atTop, ∫⁻ m : FiniteMeasure E,
        ENNReal.ofReal ((m.mass : ℝ) ^ (j + 1)) ∂(law (b n) : Measure (FiniteMeasure E)) ≤
          ENNReal.ofReal D := by
      filter_upwards [hb.eventually_ge_atTop t₀] with n hn
      have e : ∀ m : FiniteMeasure E, ENNReal.ofReal ((m.mass : ℝ) ^ (j + 1)) =
          (m.mass : ℝ≥0∞) ^ (j + 1) := fun m => by
        rw [ENNReal.ofReal_pow NNReal.zero_le_coe, ENNReal.ofReal_coe_nnreal]
      simp_rw [e]
      exact hbd (b n).1 (b n).2.1 (b n).2.2 hn
    have hcont : Continuous fun m : FiniteMeasure E => ∏ i, charFun (m : Measure E) (w i) :=
      continuous_finsetProd _ fun i _ => Auxiliary790.continuous_charFun_finiteMeasure (w i)
    obtain ⟨hint, htend⟩ := Auxiliary790.tendsto_integral_of_bounded_moment (fun n => law (b n)) hQ hcont
      (a := fun m : FiniteMeasure E => (m.mass : ℝ))
      (NNReal.continuous_coe.comp FiniteMeasure.continuous_mass) (fun m => NNReal.zero_le_coe) j
      (Auxiliary790.norm_moment_le w) hD0 hev
    refine ⟨hint, ?_⟩
    obtain rfl | hj := Nat.eq_zero_or_pos j
    · rw [Auxiliary790.tree_sum_zero w]
      simp [moment]
    · have heq : ∀ n, ∫ m : FiniteMeasure E, ∏ i, charFun (m : Measure E) (w i)
          ∂(law (b n) : Measure (FiniteMeasure E)) =
          biasedClusterMomentTransform L (b n).1 (b n).2.2 w := fun n =>
        integral_charFun_biasedClusterLaw (b n).2.1 (b n).2.2 w
      simp only [heq] at htend
      exact tendsto_nhds_unique htend (Auxiliary790.tendsto_moment_transform hTree hj w
        (fun n => (b n).1) (fun n => (b n).2.1) (fun n => (b n).2.2) hb)

end Z6

end
