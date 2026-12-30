module

public import Mathlib
public import Z6.Combinatorics.ShapeCount
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import Z6.External.LevyContinuity
import Z6.Bridge.Moments
import Z6.Model.Monotonicity
import Z6.Evolution.ChiDivergence
import Z6.Evolution.FiniteVolumeTreeBound
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning
import Z6.Model.CriticalFinite

/-!
# Tightness of the volume-biased cluster laws and their mean measures

ise:biased-limit
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open MeasureTheory UnitAddTorus Filter Finset
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical
open scoped NNReal ENNReal Topology Nat ComplexConjugate

namespace Z6
namespace Auxiliary789

private def H0 : Finset (Finset (Fin 2)) := {{0}, {1}, Finset.univ}

private theorem trivalentTrees_one : trivalentTrees 1 = {H0} := by
  ext H
  simp only [trivalentTrees, binaryHierarchies, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_singleton]
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    have hsub : H0 ⊆ H := by
      intro A hA
      simp only [H0, Finset.mem_insert, Finset.mem_singleton] at hA
      rcases hA with rfl | rfl | rfl
      · exact h1 0
      · exact h1 1
      · exact h2
    exact (Finset.eq_of_subset_of_card_le hsub (by rw [h5]; decide)).symm
  · rintro rfl
    decide

private theorem sum_trivalentTrees_one (w : Fin 3 → EuclideanSpace ℝ (Fin 6))
    (f : EuclideanSpace ℝ (Fin 6) → ℝ) :
    (∑ T : ↥(trivalentTrees 1), ∏ A : ↥T.1, f (trivalentEdgeFrequency w T A)) =
      f (w 1) * f (w 2) * f (w 1 + w 2) := by
  let T0 : ↥(trivalentTrees 1) := ⟨H0, by rw [trivalentTrees_one]; exact Finset.mem_singleton_self _⟩
  have hu : (Finset.univ : Finset ↥(trivalentTrees 1)) = {T0} := by
    refine Finset.eq_singleton_iff_unique_mem.2 ⟨Finset.mem_univ _, fun T _ => ?_⟩
    exact Subtype.ext (Finset.mem_singleton.1 ((Finset.ext_iff.1 trivalentTrees_one T.1).1 T.2))
  rw [hu, Finset.sum_singleton]
  have : ∀ A : ↥T0.1, f (trivalentEdgeFrequency w T0 A) =
      f (∑ i ∈ (A : Finset (Fin 2)), w i.succ) := fun A => rfl
  simp_rw [this]
  rw [Finset.prod_coe_sort T0.1 (fun A => f (∑ i ∈ A, w i.succ))]
  have hT0 : T0.1 = H0 := rfl
  rw [hT0]
  simp [H0, Fin.sum_univ_two, mul_assoc]

abbrev E := EuclideanSpace ℝ (Fin 6)

/-- The identity kernel from finite measures to measures. -/
noncomputable def kern : ProbabilityTheory.Kernel (FiniteMeasure E) E :=
  ⟨fun m => (m : Measure E), measurable_subtype_coe⟩

private theorem measurable_mass : Measurable fun m : FiniteMeasure E => (m : Measure E) Set.univ :=
  (Measure.measurable_coe MeasurableSet.univ).comp measurable_subtype_coe

/-- The mean measure of a law of finite measures. -/
noncomputable def mean (law : Measure (FiniteMeasure E)) : Measure E :=
  law.bind (fun m : FiniteMeasure E => (m : Measure E))

theorem mean_univ (law : Measure (FiniteMeasure E)) :
    mean law Set.univ = ∫⁻ m, (m : Measure E) Set.univ ∂law := by
  exact Measure.bind_apply MeasurableSet.univ (measurable_subtype_coe (α := Measure E)).aemeasurable

theorem charFun_mean (law : Measure (FiniteMeasure E)) [IsFiniteMeasure (mean law)] (w : E) :
    charFun (mean law) w = ∫ m, charFun (m : Measure E) w ∂law := by
  have h1 : mean law = (kern ∘ₖ ProbabilityTheory.Kernel.const Unit law) () := by
    rw [ProbabilityTheory.Kernel.comp_apply, ProbabilityTheory.Kernel.const_apply]; rfl
  simp only [charFun_eq_integral_innerProbChar]
  rw [h1, ProbabilityTheory.Kernel.integral_comp (by rw [← h1]; exact (BoundedContinuousFunction.innerProbChar w).integrable _)]
  simp only [ProbabilityTheory.Kernel.const_apply]
  rfl

theorem volumeBiased_mono (L : ℕ) (β : ℝ≥0) {F G : Set (Fin 6 → ℤ) → ℝ≥0∞} (h : ∀ A, F A ≤ G A) :
    volumeBiased L β F ≤ volumeBiased L β G := by
  unfold volumeBiased
  gcongr with ω
  exact h _

theorem mass_finLift_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (A : Set (Fin 6 → ℤ)) :
    ((finLift (biasedClusterMeasure L β hξ) A : FiniteMeasure E) : Measure E) Set.univ ≤
      ENNReal.ofReal (normalizedVolume L β A) := by
  have hzeta : 0 < zetaReal L β :=
    zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  by_cases hfin : A.Finite
  · obtain ⟨F, rfl⟩ := hfin.exists_finset_coe
    rw [finLift_coe]
    change ((zetaReal L β)⁻¹.toNNReal : ℝ≥0∞) *
        (∑ x ∈ F, Measure.dirac ((corrLength L β)⁻¹ • latticeEuclid x)) Set.univ ≤ _
    simp only [FunLike.coe_sum, Finset.sum_apply, Measure.dirac_apply_of_mem (Set.mem_univ _),
      Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [normalizedVolume, Set.encard_coe_eq_coe_finsetCard,
      ENat.toENNReal_coe, ENNReal.toReal_natCast, div_eq_inv_mul, ENNReal.ofReal_mul
        (inv_nonneg.2 hzeta.le), ENNReal.ofReal_natCast, ← Real.coe_toNNReal _
        (inv_nonneg.2 hzeta.le), ENNReal.ofReal_coe_nnreal, Real.toNNReal_coe]
  · simp [finLift, hfin]

theorem mean_univ_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) :
    mean (biasedClusterLaw L β hξ) Set.univ ≤
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 1) := by
  rw [mean_univ, lintegral_biasedClusterLaw hβ hξ _ measurable_mass]
  exact volumeBiased_mono L β fun A => by
    simpa using mass_finLift_le hβ hξ A

private theorem rtf_neg (ξ : ℝ) (w : E) :
    F19.rescaledTorusFrequency ξ (-w) = -F19.rescaledTorusFrequency ξ w := by
  ext i
  simp [F19.rescaledTorusFrequency, neg_div]

private theorem rtf_zero (ξ : ℝ) : F19.rescaledTorusFrequency ξ 0 = 0 := by
  ext i
  simp [F19.rescaledTorusFrequency]

private theorem markedTransform_congr (L : ℕ) (β : ℝ≥0) {n : ℕ}
    {h h' : Fin (n + 2) → UnitAddTorus (Fin 6)} (e : h = h') (hh : ∑ i, h i = 0)
    (hh' : ∑ i, h' i = 0) : markedTransform L β h hh = markedTransform L β h' hh' := by
  subst e; rfl

theorem charFun_mean_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) [IsFiniteMeasure (mean (biasedClusterLaw L β hξ))] (w : E)
    (hh : ∑ i, F19.rescaledTorusFrequency (corrLength L β) (![-w, w, 0] i) = 0) :
    charFun (mean (biasedClusterLaw L β hξ)) w =
      markedTransform L β
        (fun i : Fin 3 => F19.rescaledTorusFrequency (corrLength L β) (![-w, w, 0] i)) hh := by
  rw [charFun_mean]
  have := integral_charFun_biasedClusterLaw hβ hξ (j := 1) (fun _ => w)
  simp only [Finset.univ_unique, Finset.prod_singleton] at this
  rw [this, biasedClusterMomentTransform]
  refine markedTransform_congr L β ?_ _ _
  funext i
  fin_cases i
  · simp [rtf_neg, Fin.snoc]
  · simp [Fin.snoc]
  · exact (rtf_zero _).symm ▸ (by rfl)

theorem isFiniteMeasure_mean {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β)
    (hM : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 1) < ⊤) :
    IsFiniteMeasure (mean (biasedClusterLaw L β hξ)) :=
  ⟨lt_of_le_of_lt (mean_univ_le hβ hξ) hM⟩

theorem tree_sum_one (w : E) :
    (∑ T : ↥(trivalentTrees 1), ∏ A : ↥T.1,
      profilePsi (trivalentEdgeFrequency (n := 1) ![-w, w, 0] T A)) = profilePsi w ^ 2 := by
  rw [sum_trivalentTrees_one]
  simp [profilePsi, sq]

/-- The mean charFun converges to the square of the profile. -/
theorem tendsto_charFun_mean (L : ℕ)
    (hA : ∀ n : ℕ, 1 ≤ n → ∀ R ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ t₀ : ℝ,
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          ∀ (w : Fin (n + 2) → EuclideanSpace ℝ (Fin 6)), (∑ i, w i = 0) →
          (∀ i, ‖w i‖ ≤ R) →
          let h := fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)
          ∃ hh : ∑ i, h i = 0,
            0 < corrLength L β ∧
            ‖markedTransform L β h hh -
              ((∑ T : ↥(trivalentTrees n), ∏ A : ↥T.1,
                profilePsi (trivalentEdgeFrequency w T A) : ℝ) : ℂ)‖ < ε)
    (hB : ∀ j : ℕ, ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0,
        (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          let M := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ j)
          M < ⊤ ∧ |M.toReal - ((2 * j - 1)‼ : ℝ)| < ε) (w : E) :
    Tendsto (fun b : {β : ℝ≥0 // (β : ℝ≥0∞) < criticalIntensity L ∧ 0 < corrLength L β} =>
        charFun (mean (biasedClusterLaw L b.1 b.2.2)) w)
      (comap (fun b => flowTime L b.1) atTop) (𝓝 ((profilePsi w : ℂ) ^ 2)) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨t₀, ht₀⟩ := hA 1 le_rfl ‖w‖ (norm_nonneg _) ε hε
  obtain ⟨t₁, ht₁⟩ := hB 1 1 one_pos
  rw [Filter.eventually_comap]
  filter_upwards [eventually_ge_atTop (max t₀ t₁)] with s hs b hb
  have h0 : t₀ ≤ flowTime L b.1 := by rw [hb]; exact (le_max_left _ _).trans hs
  have h1 : t₁ ≤ flowTime L b.1 := by rw [hb]; exact (le_max_right _ _).trans hs
  have := isFiniteMeasure_mean b.2.1 b.2.2 (ht₁ b.1 b.2.1 h1).1
  have hsum : ∑ i, (![-w, w, 0] : Fin (1 + 2) → E) i = 0 := by
    simp [Fin.sum_univ_succ]
  have hnorm : ∀ i, ‖(![-w, w, 0] : Fin (1 + 2) → E) i‖ ≤ ‖w‖ := by
    intro i; fin_cases i <;> simp
  obtain ⟨hh, -, hlt⟩ := ht₀ b.1 b.2.1 h0 ![-w, w, 0] hsum hnorm
  rw [charFun_mean_eq b.2.1 b.2.2 w hh, dist_eq_norm]
  have := tree_sum_one w
  simp only [Nat.reduceAdd] at hlt
  rw [this] at hlt
  simpa using hlt

theorem mean_apply (law : Measure (FiniteMeasure E)) {s : Set E} (hs : MeasurableSet s) :
    mean law s = ∫⁻ m, (m : Measure E) s ∂law :=
  Measure.bind_apply hs (measurable_subtype_coe (α := Measure E)).aemeasurable

/-- Markov for the mass. -/
private theorem law_mass_ge_le (law : Measure (FiniteMeasure E)) {c : ℝ≥0∞} (hc0 : c ≠ 0)
    (hct : c ≠ ⊤) :
    law {m : FiniteMeasure E | c ≤ (m : Measure E) Set.univ} ≤ mean law Set.univ / c := by
  rw [mean_univ]
  exact meas_ge_le_lintegral_div measurable_mass.aemeasurable hc0 hct

/-- Markov for the tail. -/
private theorem law_tail_ge_le (law : Measure (FiniteMeasure E)) {K : Set E} (hK : MeasurableSet K)
    {c : ℝ≥0∞} (hc0 : c ≠ 0) (hct : c ≠ ⊤) :
    law {m : FiniteMeasure E | c ≤ (m : Measure E) Kᶜ} ≤ mean law Kᶜ / c := by
  rw [mean_apply law hK.compl]
  exact meas_ge_le_lintegral_div
    ((Measure.measurable_coe hK.compl).comp measurable_subtype_coe).aemeasurable hc0 hct

theorem isTight_law (Λ : Set (Measure (FiniteMeasure E))) (C : ℝ≥0)
    (hC : ∀ ν ∈ Λ, mean ν Set.univ ≤ C) (ht : IsTightMeasureSet (mean '' Λ)) :
    IsTightMeasureSet Λ := by
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at ht ⊢
  intro ε hε
  by_cases hεt : ε = ⊤
  · exact ⟨∅, isCompact_empty, fun ν _ => by simp [hεt]⟩
  have hε0 : ε ≠ 0 := hε.ne'
  let u : ℕ → ℝ≥0 := fun j => ((j : ℝ≥0) + 1)⁻¹
  have hu0 : ∀ j, (u j : ℝ≥0∞) ≠ 0 := fun j => by simp [u]
  have hut : ∀ j, (u j : ℝ≥0∞) ≠ ⊤ := fun j => by simp
  have hK : ∀ j : ℕ, ∃ K : Set E, IsCompact K ∧ ∀ ν ∈ Λ,
      mean ν Kᶜ ≤ (u j : ℝ≥0∞) * (ε * (2⁻¹) ^ (j + 2)) := by
    intro j
    have h2 : ((2 : ℝ≥0∞)⁻¹) ^ (j + 2) ≠ 0 := by simp
    obtain ⟨K, hK, h⟩ := ht ((u j : ℝ≥0∞) * (ε * (2⁻¹) ^ (j + 2)))
      (pos_iff_ne_zero.2 (mul_ne_zero (hu0 j) (mul_ne_zero hε0 h2)))
    exact ⟨K, hK, fun ν hν => h _ ⟨ν, hν, rfl⟩⟩
  choose K hKc hKb using hK
  let c : ℝ≥0∞ := 4 * ((C : ℝ≥0∞) + 1) / ε
  have hc0 : c ≠ 0 := by
    simp only [c, ne_eq, ENNReal.div_eq_zero_iff, not_or]
    exact ⟨mul_ne_zero (by simp) (by simp), hεt⟩
  have hct : c ≠ ⊤ := by
    simp only [c]
    exact ENNReal.div_ne_top (ENNReal.mul_ne_top (by simp) (by simp)) hε0
  refine ⟨closure {μ : FiniteMeasure E | μ.mass ≤ c.toNNReal ∧
      ∀ j, (μ : Measure E) (K j)ᶜ ≤ (u j : ℝ≥0∞)}, ?_, fun ν hν => ?_⟩
  · exact Prokhorov.isCompact_closure_mass_le_compl_le c.toNNReal hKc (by
      simpa [u] using tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ≥0))
  · have hsub : (closure {μ : FiniteMeasure E | μ.mass ≤ c.toNNReal ∧
        ∀ j, (μ : Measure E) (K j)ᶜ ≤ (u j : ℝ≥0∞)})ᶜ ⊆
        {m : FiniteMeasure E | c ≤ (m : Measure E) Set.univ} ∪
          ⋃ j, {m : FiniteMeasure E | (u j : ℝ≥0∞) ≤ (m : Measure E) (K j)ᶜ} := by
      intro m hm
      have hm' : m ∉ {μ : FiniteMeasure E | μ.mass ≤ c.toNNReal ∧
          ∀ j, (μ : Measure E) (K j)ᶜ ≤ (u j : ℝ≥0∞)} := fun h => hm (subset_closure h)
      by_cases h1 : m.mass ≤ c.toNNReal
      · right
        have : ¬ ∀ j, (m : Measure E) (K j)ᶜ ≤ (u j : ℝ≥0∞) := fun h => hm' ⟨h1, h⟩
        obtain ⟨j, hj⟩ := not_forall.1 this
        have hj := not_le.1 hj
        exact Set.mem_iUnion.2 ⟨j, hj.le⟩
      · left
        have h : ¬ m.mass ≤ c.toNNReal := h1
        have : c.toNNReal < m.mass := not_le.1 h
        have h2 : ((c.toNNReal : ℝ≥0) : ℝ≥0∞) < (m.mass : ℝ≥0∞) := by exact_mod_cast this
        rw [ENNReal.coe_toNNReal hct, FiniteMeasure.ennreal_mass] at h2
        exact h2.le
    have hA : ν {m : FiniteMeasure E | c ≤ (m : Measure E) Set.univ} ≤ ε / 4 := by
      refine (law_mass_ge_le ν hc0 hct).trans ?_
      refine ENNReal.div_le_of_le_mul ?_
      refine (hC ν hν).trans ?_
      have h1 : c * ε = 4 * ((C : ℝ≥0∞) + 1) := ENNReal.div_mul_cancel hε0 hεt
      calc (C : ℝ≥0∞) ≤ (C + 1) := le_self_add
        _ = (4 * ((C : ℝ≥0∞) + 1)) * 4⁻¹ := by
            rw [mul_comm (4 * ((C : ℝ≥0∞) + 1)) 4⁻¹, ← mul_assoc, ENNReal.inv_mul_cancel (by simp) (by simp), one_mul]
        _ = c * (ε / 4) := by rw [← h1, div_eq_mul_inv, mul_assoc]
        _ = ε / 4 * c := mul_comm _ _
    have hB : ∀ j, ν {m : FiniteMeasure E | (u j : ℝ≥0∞) ≤ (m : Measure E) (K j)ᶜ} ≤
        ε * (2⁻¹) ^ (j + 2) := by
      intro j
      refine (law_tail_ge_le ν (hKc j).isClosed.measurableSet (hu0 j) (hut j)).trans ?_
      calc _ ≤ (u j : ℝ≥0∞) * (ε * (2⁻¹) ^ (j + 2)) / u j :=
            ENNReal.div_le_div_right (hKb j ν hν) _
        _ = _ := by rw [div_eq_mul_inv, mul_comm, ← mul_assoc, ENNReal.inv_mul_cancel (hu0 j) (hut j), one_mul]
    have hsum : ∑' j : ℕ, ε * (2⁻¹ : ℝ≥0∞) ^ (j + 2) = ε / 2 := by
      simp_rw [pow_add]
      rw [ENNReal.tsum_mul_left]
      simp_rw [ENNReal.tsum_mul_right]
      rw [ENNReal.tsum_geometric, ENNReal.one_sub_inv_two, inv_inv, ← mul_assoc]
      rw [pow_two, ← mul_assoc, mul_assoc ε 2,
        ENNReal.mul_inv_cancel (by simp) (by simp), mul_one, div_eq_mul_inv]
    calc ν _ ≤ ν ({m : FiniteMeasure E | c ≤ (m : Measure E) Set.univ} ∪
          ⋃ j, {m : FiniteMeasure E | (u j : ℝ≥0∞) ≤ (m : Measure E) (K j)ᶜ}) :=
          measure_mono hsub
      _ ≤ ν {m : FiniteMeasure E | c ≤ (m : Measure E) Set.univ} +
          ν (⋃ j, {m : FiniteMeasure E | (u j : ℝ≥0∞) ≤ (m : Measure E) (K j)ᶜ}) :=
          measure_union_le _ _
      _ ≤ ε / 4 + ∑' j, ε * (2⁻¹) ^ (j + 2) :=
          add_le_add hA ((measure_iUnion_le _).trans (tsum_le_tsum fun j => hB j))
      _ = ε / 4 + ε / 2 := by rw [hsum]
      _ ≤ ε / 2 + ε / 2 := add_le_add (ENNReal.div_le_div_left (by norm_num) _) le_rfl
      _ = ε := ENNReal.add_halves ε

theorem eventually_tight {B : Type*} (μ : B → Measure E) (t : B → ℝ) (t₁ : ℝ)
    (hfin : ∀ b, t₁ ≤ t b → IsFiniteMeasure (μ b)) {f : E → ℂ} (hf : ContinuousAt f 0)
    (h : ∀ w, Tendsto (fun b => charFun (μ b) w) (comap t atTop) (𝓝 (f w))) (ε : ℝ≥0∞)
    (hε : 0 < ε) : ∃ T : ℝ, ∃ K : Set E, IsCompact K ∧ ∀ b, T ≤ t b → μ b Kᶜ ≤ ε := by
  by_contra hcon
  push Not at hcon
  have hb : ∀ n : ℕ, ∃ b, max t₁ n ≤ t b ∧
      ε < μ b (Metric.closedBall (0 : E) n)ᶜ := fun n =>
    hcon (max t₁ n) _ (isCompact_closedBall 0 n)
  choose b hb1 hb2 using hb
  have hfin' : ∀ n, IsFiniteMeasure (μ (b n)) := fun n => hfin _ ((le_max_left _ _).trans (hb1 n))
  have ht : Tendsto (fun n => t (b n)) atTop atTop :=
    tendsto_atTop_mono (fun n => (le_max_right _ _).trans (hb1 n)) tendsto_natCast_atTop_atTop
  have hlim : ∀ w, Tendsto (fun n => charFun (μ (b n)) w) atTop (𝓝 (f w)) := fun w =>
    (h w).comp (tendsto_comap_iff.2 ht)
  have htight := isTightMeasureSet_of_tendsto_charFun_of_continuousAt hf hlim
  rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le] at htight
  obtain ⟨K, hK, hKb⟩ := htight ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : E)
  obtain ⟨m, hm⟩ := exists_nat_ge R
  have hsub : (Metric.closedBall (0 : E) m)ᶜ ⊆ Kᶜ := fun x hx hxK =>
    hx (Metric.closedBall_subset_closedBall hm (hR hxK))
  have h1 : μ (b m) Kᶜ ≤ ε := hKb _ ⟨m, rfl⟩
  exact absurd (hb2 m) (not_lt.2 ((measure_mono hsub).trans h1))

/-- The number of sites of `A` outside the Euclidean ball of radius `r`. -/
noncomputable def farCount (r : ℝ) (A : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
  ((A ∩ {z | r < ‖latticeEuclid z‖}).encard : ℝ≥0∞)

theorem measurable_farCount (r : ℝ) : Measurable (farCount r) := by
  unfold farCount
  exact Bridge.measurable_coe_encard.comp (measurable_id.inter measurable_const)

theorem farCount_anti {r r' : ℝ} (h : r ≤ r') (A : Set (Fin 6 → ℤ)) :
    farCount r' A ≤ farCount r A := by
  unfold farCount
  exact ENat.toENNReal_le.2 (Set.encard_le_encard fun z hz => ⟨hz.1, h.trans_lt hz.2⟩)

theorem farCount_mono (r : ℝ) : Monotone (farCount r) := fun A B h => by
  unfold farCount
  exact ENat.toENNReal_le.2 (Set.encard_le_encard fun z hz => ⟨h hz.1, hz.2⟩)

theorem farCount_le_encard (r : ℝ) (A : Set (Fin 6 → ℤ)) : farCount r A ≤ (A.encard : ℝ≥0∞) :=
  ENat.toENNReal_le.2 (Set.encard_le_encard Set.inter_subset_left)

theorem farCount_eventually_zero {A : Set (Fin 6 → ℤ)} (hA : A.Finite) :
    ∀ᶠ n : ℕ in atTop, farCount n A = 0 := by
  obtain ⟨R, hR⟩ := (hA.image fun z => ‖latticeEuclid z‖).bddAbove
  obtain ⟨N, hN⟩ := exists_nat_ge R
  filter_upwards [eventually_ge_atTop N] with n hn
  unfold farCount
  have : A ∩ {z | (n : ℝ) < ‖latticeEuclid z‖} = ∅ := by
    ext z
    simp only [Set.mem_inter_iff, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and,
      not_lt]
    intro hz
    exact (hR ⟨z, hz, rfl⟩).trans (hN.trans (by exact_mod_cast hn))
  simp [this]

theorem tail_small {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (ε : ℝ≥0∞)
    (hε : 0 < ε) : ∃ N : ℕ, ∀ r : ℝ, (N : ℝ) ≤ r →
      ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * farCount r (cluster ω 0) ∂percolationMeasure L β ≤ ε := by
  have hmeas : ∀ r : ℝ, Measurable fun ω : Bond → Bool =>
      ((cluster ω 0).encard : ℝ≥0∞) * farCount r (cluster ω 0) := fun r =>
    measurable_encard_cluster.mul ((measurable_farCount r).comp (Bridge.measurable_cluster 0))
  have hlim : Tendsto (fun n : ℕ => ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      farCount n (cluster ω 0) ∂percolationMeasure L β) atTop (𝓝 0) := by
    have := tendsto_lintegral_of_dominated_convergence
      (μ := percolationMeasure L β)
      (F := fun (n : ℕ) ω => ((cluster ω 0).encard : ℝ≥0∞) * farCount n (cluster ω 0))
      (f := fun _ => 0) (fun ω => ((cluster ω 0).encard : ℝ≥0∞) ^ 2)
      (fun n => hmeas n)
      (fun n => Filter.Eventually.of_forall fun ω => by
        show _ ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ 2
        rw [pow_two]; exact mul_le_mul_right (farCount_le_encard _ _) _)
      (by simpa using (lintegral_encard_pow_lt_top hβ 2).ne)
      ((ae_encard_cluster_ne_top hβ).mono fun ω h => by
        have hfin := Set.encard_ne_top_iff.1 (ENat.toENNReal_ne_top.1 h)
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [farCount_eventually_zero (A := cluster ω 0) hfin] with n hn
        simp [hn])
    simpa using this
  obtain ⟨N, hN⟩ := (hlim.eventually (gt_mem_nhds hε)).exists_forall_of_atTop
  refine ⟨N, fun r hr => ?_⟩
  refine le_trans (lintegral_mono fun ω => ?_) (hN N le_rfl).le
  exact mul_le_mul_right (farCount_anti hr _) _

theorem encard_le_sq_add_one (A : Set (Fin 6 → ℤ)) (h0 : (0 : Fin 6 → ℤ) ∈ A) :
    (A.encard : ℝ≥0∞) ≤ (∑' x : A, ENNReal.ofReal (∑ i, (((x : Fin 6 → ℤ) i : ℤ) : ℝ) ^ 2)) + 1 := by
  rw [← ENNReal.tsum_set_one]
  have h1 : ∀ x : A, (1 : ℝ≥0∞) ≤ ENNReal.ofReal (∑ i, (((x : Fin 6 → ℤ) i : ℤ) : ℝ) ^ 2) +
      (if (x : Fin 6 → ℤ) = 0 then 1 else 0) := by
    intro x
    by_cases hx : (x : Fin 6 → ℤ) = 0
    · simp [hx]
    · simp only [hx, ↓reduceIte, add_zero]
      rw [← ENNReal.ofReal_one]
      refine ENNReal.ofReal_le_ofReal ?_
      obtain ⟨i, hi⟩ : ∃ i, (x : Fin 6 → ℤ) i ≠ 0 := by
        by_contra hc
        push Not at hc
        exact hx (funext hc)
      have hi1 : (1 : ℝ) ≤ (((x : Fin 6 → ℤ) i : ℤ) : ℝ) ^ 2 := by
        have : (1 : ℤ) ≤ ((x : Fin 6 → ℤ) i) ^ 2 := by nlinarith [sq_pos_of_ne_zero hi]
        exact_mod_cast this
      exact hi1.trans (Finset.single_le_sum (f := fun i => (((x : Fin 6 → ℤ) i : ℤ) : ℝ) ^ 2)
        (fun j _ => sq_nonneg _) (Finset.mem_univ i))
  calc _ ≤ ∑' x : A, (ENNReal.ofReal (∑ i, (((x : Fin 6 → ℤ) i : ℤ) : ℝ) ^ 2) +
          (if (x : Fin 6 → ℤ) = 0 then 1 else 0)) := tsum_le_tsum h1
    _ = _ := by
      rw [tsum_add]
      congr 1
      rw [tsum_eq_single ⟨0, h0⟩]
      · simp
      · intro x hx
        have : (x : Fin 6 → ℤ) ≠ 0 := fun h => hx (Subtype.ext h)
        simp [this]

theorem susceptibility_le_spatial_add_one (L : ℕ) (β : ℝ≥0) :
    susceptibility L β ≤ spatialSecondMoment L β + 1 := by
  rw [← volumeMoment_one]
  unfold volumeMoment spatialSecondMoment
  calc ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ^ 1 ∂percolationMeasure L β
      ≤ ∫⁻ ω, (∑' x : cluster ω 0, ENNReal.ofReal (∑ i, (((x : Fin 6 → ℤ) i : ℤ) : ℝ) ^ 2) + 1)
          ∂percolationMeasure L β :=
        lintegral_mono fun ω => by
          rw [pow_one]; exact encard_le_sq_add_one _ (mem_cluster_self ω 0)
    _ = _ := by
        rw [lintegral_add_right _ measurable_const]
        simp

theorem corrLength_ge_half {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hχ : 2 ≤ chiReal L β) : 1 / 2 ≤ corrLength L β := by
  have hS := susceptibility_le_spatial_add_one L β
  have hfin : spatialSecondMoment L β ≠ ⊤ := (spatialSecondMoment_lt_top hβ).ne
  have h1 : chiReal L β ≤ (spatialSecondMoment L β).toReal + 1 := by
    rw [chiReal_coe]
    have := ENNReal.toReal_mono (by simpa using hfin) hS
    rwa [ENNReal.toReal_add hfin (by simp), ENNReal.toReal_one] at this
  have hxi : 1 / 2 ≤ xiSqReal L β := by
    unfold xiSqReal
    rw [Real.toNNReal_coe]
    have hpos : 0 < chiReal L β := by linarith
    rw [le_div_iff₀ hpos]
    linarith
  unfold corrLength
  exact Real.le_sqrt_of_sq_le (by nlinarith)

theorem biased_tail_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (hξ2 : 1 / 2 ≤ corrLength L β) {R : ℝ}
    (A : Set (Fin 6 → ℤ)) :
    ((finLift (biasedClusterMeasure L β hξ) A : FiniteMeasure E) : Measure E)
        (Metric.closedBall (0 : E) R)ᶜ ≤ farCount (R / 2) A := by
  have hzeta : 1 ≤ zetaReal L β := one_le_zetaReal (by simpa using hβ)
  by_cases hfin : A.Finite
  · obtain ⟨F, rfl⟩ := hfin.exists_finset_coe
    rw [finLift_coe]
    change ((zetaReal L β)⁻¹.toNNReal : ℝ≥0∞) *
        (∑ x ∈ F, Measure.dirac ((corrLength L β)⁻¹ • latticeEuclid x)) _ ≤ _
    have hscale : ((zetaReal L β)⁻¹.toNNReal : ℝ≥0∞) ≤ 1 := by
      rw [← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ (by positivity)]
      simpa using ENNReal.ofReal_le_ofReal (inv_le_one_of_one_le₀ hzeta)
    refine (mul_le_of_le_one_left zero_le hscale).trans ?_
    simp only [FunLike.coe_sum, Finset.sum_apply]
    have hm : MeasurableSet (Metric.closedBall (0 : E) R)ᶜ := measurableSet_closedBall.compl
    simp_rw [Measure.dirac_apply' _ hm]
    have hF : ((F : Set (Fin 6 → ℤ)) ∩ {z | R / 2 < ‖latticeEuclid z‖}) =
        ↑(F.filter fun z => R / 2 < ‖latticeEuclid z‖) := by
      ext z; simp
    unfold farCount
    rw [hF, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, Finset.card_filter]
    push_cast
    refine Finset.sum_le_sum fun x _ => ?_
    by_cases hx : R / 2 < ‖latticeEuclid x‖
    · simp only [hx, ↓reduceIte]
      exact Set.indicator_le (fun _ _ => le_refl _) _
    · have : (corrLength L β)⁻¹ • latticeEuclid x ∈ Metric.closedBall (0 : E) R := by
        rw [mem_closedBall_zero_iff, norm_smul, norm_inv, Real.norm_of_nonneg hξ.le]
        have h1 : ‖latticeEuclid x‖ ≤ R / 2 := not_lt.1 hx
        have h2 : (corrLength L β)⁻¹ ≤ 2 := by
          rw [inv_le_comm₀ hξ (by norm_num)]; linarith
        calc (corrLength L β)⁻¹ * ‖latticeEuclid x‖ ≤ 2 * (R / 2) :=
              mul_le_mul h2 h1 (norm_nonneg _) (by norm_num)
          _ = R := by ring
      simp [Set.indicator, this]
  · simp [finLift, hfin]

theorem chi_ge_two {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (h : Real.log 2 ≤ flowTime L β) : 2 ≤ chiReal L β := by
  rw [← exp_flowTime (by simpa using hβ)]
  calc (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
    _ ≤ _ := Real.exp_le_exp.2 h

private theorem chiDiv (L : ℕ) (hL : 1 ≤ L) : ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    (criticalIntensity L - β)⁻¹ ≤ susceptibility L β :=
  (chi_divergence_of_inputs
    (finite_volume_tree_bound_of_inputs
      (fun (_Λ : Type) _ _ J hJ f _ hb => merger_generator_deriv J hJ f hb)
      (fun L b A x _ hE => cluster_conditioning_indep L b A x hE)) hL).1

theorem exists_beta1 {L : ℕ} (hL : 1 ≤ L) (T : ℝ) :
    ∃ β₁ : ℝ≥0, (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β ≤ T → β ≤ β₁) ∧
      (0 < criticalIntensity L → (β₁ : ℝ≥0∞) < criticalIntensity L) := by
  have hct := criticalIntensity_lt_top L hL
  set c : ℝ≥0 := (criticalIntensity L).toNNReal with hc
  have hcc : (c : ℝ≥0∞) = criticalIntensity L := ENNReal.coe_toNNReal hct.ne
  set e : ℝ≥0 := (Real.exp T).toNNReal with he
  have he0 : 0 < e := Real.toNNReal_pos.2 (Real.exp_pos T)
  refine ⟨c - e⁻¹, fun β hβ hT => ?_, fun hpos => ?_⟩
  · have hχ := chiDiv L hL β hβ
    have hle : susceptibility L β ≤ (e : ℝ≥0∞) := by
      have h1 : (susceptibility L β).toReal ≤ Real.exp T := by
        rw [← chiReal_coe, ← exp_flowTime (by simpa using hβ)]
        exact Real.exp_le_exp.2 hT
      calc susceptibility L β = ENNReal.ofReal (susceptibility L β).toReal :=
            (ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne).symm
        _ ≤ ENNReal.ofReal (Real.exp T) := ENNReal.ofReal_le_ofReal h1
        _ = e := rfl
    rw [← hcc, ← ENNReal.coe_sub] at hχ
    have h2 : ((e : ℝ≥0∞))⁻¹ ≤ ((c - β : ℝ≥0) : ℝ≥0∞) :=
      ENNReal.inv_le_iff_inv_le.1 (hχ.trans hle)
    rw [← ENNReal.coe_inv he0.ne', ENNReal.coe_le_coe] at h2
    have hβc : β ≤ c := by
      have : (β : ℝ≥0∞) ≤ c := by rw [hcc]; exact hβ.le
      exact_mod_cast this
    exact le_tsub_of_add_le_right ((le_tsub_iff_left hβc).1 h2)
  · have hc0 : 0 < c := by
      rw [← ENNReal.coe_pos, hcc]; exact hpos
    rw [← hcc]
    exact_mod_cast tsub_lt_self hc0 (inv_pos.2 he0)

theorem window_tail {L : ℕ} (hL : 1 ≤ L) (T : ℝ) (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ R : ℝ, ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → ∀ hξ : 0 < corrLength L β,
      Real.log 2 ≤ flowTime L β → flowTime L β ≤ T →
        mean (biasedClusterLaw L β hξ) (Metric.closedBall (0 : E) R)ᶜ ≤ ε := by
  obtain ⟨β₁, hβ₁, hβ₁c⟩ := exists_beta1 hL T
  by_cases h0 : criticalIntensity L = 0
  · exact ⟨0, fun β hβ => absurd hβ (by simp [h0])⟩
  have hpos : 0 < criticalIntensity L := pos_iff_ne_zero.2 h0
  obtain ⟨N, hN⟩ := tail_small (hβ₁c hpos) ε hε
  refine ⟨2 * N, fun β hβ hξ hlo hhi => ?_⟩
  have hξ2 := corrLength_ge_half hβ (chi_ge_two hβ hlo)
  have hm : MeasurableSet (Metric.closedBall (0 : E) (2 * N))ᶜ := measurableSet_closedBall.compl
  have hΦm : Measurable fun A : Set (Fin 6 → ℤ) => (A.encard : ℝ≥0∞) * farCount ((2 * N) / 2) A :=
    Bridge.measurable_coe_encard.mul (measurable_farCount _)
  have hΦmono : Monotone fun A : Set (Fin 6 → ℤ) => (A.encard : ℝ≥0∞) * farCount ((2 * N) / 2) A :=
    fun A B h => mul_le_mul' (ENat.toENNReal_le.2 (Set.encard_le_encard h)) (farCount_mono _ h)
  calc mean (biasedClusterLaw L β hξ) (Metric.closedBall (0 : E) (2 * N))ᶜ
      = ∫⁻ m, (m : Measure E) (Metric.closedBall (0 : E) (2 * N))ᶜ ∂biasedClusterLaw L β hξ :=
        mean_apply _ hm
    _ = volumeBiased L β (fun A => ((finLift (biasedClusterMeasure L β hξ) A : FiniteMeasure E) :
          Measure E) (Metric.closedBall (0 : E) (2 * N))ᶜ) :=
        lintegral_biasedClusterLaw hβ hξ _
          ((Measure.measurable_coe hm).comp measurable_subtype_coe)
    _ ≤ volumeBiased L β (farCount ((2 * N) / 2)) :=
        volumeBiased_mono L β fun A => biased_tail_le hβ hξ hξ2 A
    _ ≤ ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * farCount ((2 * N) / 2) (cluster ω 0)
          ∂percolationMeasure L β := by
        unfold volumeBiased
        exact ENNReal.div_le_of_le_mul (le_mul_of_one_le_right zero_le (one_le_susceptibility L β))
    _ ≤ ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * farCount ((2 * N) / 2) (cluster ω 0)
          ∂percolationMeasure L β₁ :=
        lintegral_cluster_mono L (hβ₁ β hβ hhi) hΦm hΦmono
    _ ≤ ε := hN _ (by linarith)

theorem continuous_profilePsi : Continuous profilePsi := by
  unfold profilePsi
  refine continuous_const.div (by fun_prop) fun w => ?_
  positivity

/-- Uniform tightness of the mean measures at late times. -/
theorem mean_tight_late {L : ℕ} (hL : 1 ≤ L)
    (hA : ∀ n : ℕ, 1 ≤ n → ∀ R ≥ (0 : ℝ), ∀ ε > (0 : ℝ), ∃ t₀ : ℝ,
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          ∀ (w : Fin (n + 2) → EuclideanSpace ℝ (Fin 6)), (∑ i, w i = 0) →
          (∀ i, ‖w i‖ ≤ R) →
          let h := fun i => F19.rescaledTorusFrequency (corrLength L β) (w i)
          ∃ hh : ∑ i, h i = 0,
            0 < corrLength L β ∧
            ‖markedTransform L β h hh -
              ((∑ T : ↥(trivalentTrees n), ∏ A : ↥T.1,
                profilePsi (trivalentEdgeFrequency w T A) : ℝ) : ℂ)‖ < ε)
    (hB : ∀ j : ℕ, ∀ ε > (0 : ℝ), ∃ t₀ : ℝ, ∀ β : ℝ≥0,
        (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
          let M := volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ j)
          M < ⊤ ∧ |M.toReal - ((2 * j - 1)‼ : ℝ)| < ε) :
    ∃ t₀ : ℝ, ∀ ε : ℝ≥0∞, 0 < ε → ∃ K : Set E, IsCompact K ∧
      ∀ b : {β : ℝ≥0 // (β : ℝ≥0∞) < criticalIntensity L ∧ 0 < corrLength L β},
        t₀ ≤ flowTime L b.1 → mean (biasedClusterLaw L b.1 b.2.2) Kᶜ ≤ ε := by
  obtain ⟨t₁, ht₁⟩ := hB 1 1 one_pos
  refine ⟨max t₁ (Real.log 2), fun ε hε => ?_⟩
  obtain ⟨T, K₁, hK₁, hT⟩ := eventually_tight
    (fun b : {β : ℝ≥0 // (β : ℝ≥0∞) < criticalIntensity L ∧ 0 < corrLength L β} =>
      mean (biasedClusterLaw L b.1 b.2.2)) (fun b => flowTime L b.1) t₁
    (fun b hb => isFiniteMeasure_mean b.2.1 b.2.2 (ht₁ b.1 b.2.1 hb).1)
    (f := fun w => (profilePsi w : ℂ) ^ 2)
    ((Complex.continuous_ofReal.comp continuous_profilePsi).pow 2).continuousAt
    (tendsto_charFun_mean L hA hB) ε hε
  obtain ⟨R, hR⟩ := window_tail hL T ε hε
  refine ⟨K₁ ∪ Metric.closedBall (0 : E) R, hK₁.union (isCompact_closedBall 0 R), fun b hb => ?_⟩
  by_cases hTb : T ≤ flowTime L b.1
  · refine le_trans (measure_mono ?_) (hT b hTb)
    exact Set.compl_subset_compl.2 Set.subset_union_left
  · refine le_trans (measure_mono ?_) (hR b.1 b.2.1 b.2.2 ((le_max_right _ _).trans hb)
      (not_le.1 hTb).le)
    exact Set.compl_subset_compl.2 Set.subset_union_right

end Auxiliary789

theorem volume_biased_cluster_laws_and_means_tight_of_inputs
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
      let law := fun b : B => biasedClusterLaw L b.1 b.2.2
      let mean := fun b : B => (law b).bind (fun m : FiniteMeasure E => (m : Measure E))
      (∀ w : E, Tendsto (fun b => charFun (mean b) w) (comap t atTop)
        (𝓝 ((profilePsi w : ℂ) ^ 2))) ∧
      ∃ t₀ : ℝ,
        (∀ b : B, t₀ ≤ t b → IsFiniteMeasure (mean b)) ∧
        IsTightMeasureSet (mean '' {b : B | t₀ ≤ t b}) ∧
        IsTightMeasureSet (law '' {b : B | t₀ ≤ t b}) := by
  obtain ⟨L₀, hL₀⟩ := h_marked_transform_tree_limit_and_volume_moments
  refine ⟨max L₀ 1, fun L hL => ?_⟩
  obtain ⟨hA, hB⟩ := hL₀ L ((le_max_left _ _).trans hL)
  have hL1 : 1 ≤ L := (le_max_right _ _).trans hL
  intro E B t law mean
  refine ⟨fun w => Auxiliary789.tendsto_charFun_mean L hA hB w, ?_⟩
  obtain ⟨t₁, ht₁⟩ := hB 1 1 one_pos
  obtain ⟨t₂, ht₂⟩ := Auxiliary789.mean_tight_late hL1 hA hB
  refine ⟨max t₁ t₂, fun b hb => ?_, ?_, ?_⟩
  · exact Auxiliary789.isFiniteMeasure_mean b.2.1 b.2.2 (ht₁ b.1 b.2.1 ((le_max_left _ _).trans hb)).1
  · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
    intro ε hε
    obtain ⟨K, hK, hKb⟩ := ht₂ ε hε
    exact ⟨K, hK, fun ν ⟨b, hb, hν⟩ => hν ▸ hKb b ((le_max_right _ _).trans hb)⟩
  · refine Auxiliary789.isTight_law _ 2 ?_ ?_
    · rintro ν ⟨b, hb, rfl⟩
      obtain ⟨hfin, habs⟩ := ht₁ b.1 b.2.1 ((le_max_left _ _).trans hb)
      refine (Auxiliary789.mean_univ_le b.2.1 b.2.2).trans ?_
      rw [← ENNReal.ofReal_toReal hfin.ne]
      have : (volumeBiased L b.1 fun A => ENNReal.ofReal (normalizedVolume L b.1 A) ^ 1).toReal
          ≤ 2 := by
        have := (abs_lt.1 habs).2
        norm_num at this ⊢
        linarith
      calc _ ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal this
        _ = ((2 : ℝ≥0) : ℝ≥0∞) := by simp
    · rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε hε
      obtain ⟨K, hK, hKb⟩ := ht₂ ε hε
      refine ⟨K, hK, ?_⟩
      rintro _ ⟨ν, ⟨b, hb, rfl⟩, rfl⟩
      exact hKb b ((le_max_right _ _).trans hb)

end Z6
