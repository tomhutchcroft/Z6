module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Lattice
public import Z6.TwoPoint.Library
public import PercLib.Percolation.Bond.ProfileRegularity
public import PercLib.Percolation.Bond.SubcriticalAnalyticity
public import Z6.Proofs.TwoPointDerivPivotalAux
-- The analyticity of `χ`, `V`, `S` is proved there as private lemmas.
import all Z6.Common.FlowRatesContinuous

/-!
# Monotonicity, left continuity, decay and smoothness of the two-point function
-/

public section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Model

open PercLib.Percolation.Bond (intensityProfile law)

theorem tau_nonneg (L : ℕ) (β : ℝ≥0) (x : Pt) : 0 ≤ tau L β x := ENNReal.toReal_nonneg

theorem tau_le_one (L : ℕ) (β : ℝ≥0) (x : Pt) : tau L β x ≤ 1 :=
  ENNReal.toReal_le_of_le_ofReal zero_le_one (by simpa using twoPoint_le_one L β x)

theorem tau_mono (L : ℕ) (x : Pt) : Monotone (fun β : ℝ≥0 => tau L β x) := fun _ _ h =>
  ENNReal.toReal_mono (twoPoint_ne_top _ _ _) (twoPoint_mono_intensity L h x)

/-- The two-point function in PercLib's law. -/
theorem twoPoint_eq_law (L : ℕ) (β : ℝ≥0) (x : Pt) :
    twoPoint L β x = law (intensityProfile (Bridge.boxKernel L) β)
      {ω | x ∈ PercLib.Percolation.Bond.cluster ω 0} := by
  rw [twoPoint, Bridge.percolationMeasure_eq_map,
    Measure.map_apply Bridge.measurable_toBondConfig (measurableSet_mem_cluster x)]
  congr 1
  ext ω
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, Bridge.cluster_toBondConfig]

theorem twoPoint_left (L : ℕ) (x : Pt) (β : ℝ≥0) :
    Tendsto (fun b => twoPoint L b x) (𝓝[<] β) (𝓝 (twoPoint L β x)) := by
  have h := PercLib.Percolation.Bond.continuousWithinAt_tau_Iic
    (q := fun b : ℝ≥0 => intensityProfile (Bridge.boxKernel L) b)
    (fun _ _ h e => PercLib.Percolation.Bond.intensityProfile_mono _ h e)
    (fun e => (PercLib.Percolation.Bond.continuous_intensityProfile
      (Bridge.boxKernel L) e).subtype_mk _) (0 : Pt) x β
  have h' : ContinuousWithinAt (fun b => twoPoint L b x) (Iic β) β := by
    simp_rw [twoPoint_eq_law]
    exact h
  exact h'.tendsto.mono_left (nhdsWithin_mono _ Iio_subset_Iic_self)

theorem tau_left (L : ℕ) (x : Pt) (β : ℝ≥0) :
    Tendsto (fun b => tau L b x) (𝓝[<] β) (𝓝 (tau L β x)) :=
  (ENNReal.tendsto_toReal (twoPoint_ne_top L β x)).comp (twoPoint_left L x β)

theorem rad_le (x : Pt) : rad x ≤ 3 * ‖x‖ := by
  refine le_of_sq_le_sq ?_ (by positivity)
  rw [rad_sq]
  have h (i : Fin 6) : ((x i : ℤ) : ℝ) ^ 2 ≤ ‖x‖ ^ 2 := by
    have := norm_le_pi_norm x i
    rw [Int.norm_eq_abs] at this
    exact sq_le_sq' (by linarith [neg_abs_le ((x i : ℤ) : ℝ)]) ((le_abs_self _).trans this)
  calc _ ≤ ∑ _i : Fin 6, ‖x‖ ^ 2 := Finset.sum_le_sum fun i _ => h i
    _ ≤ (3 * ‖x‖) ^ 2 := by simp; nlinarith [sq_nonneg ‖x‖]

theorem tau_decay {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : Subcritical L b) :
    ∃ C c : ℝ, 0 < C ∧ 0 < c ∧ ∀ β ≤ b, ∀ x, tau L β x ≤ C * Real.exp (-c * rad x) := by
  obtain ⟨⟨c, hc, C, h⟩, -, -⟩ := subcritical_uniform_integrability hL hb
  refine ⟨(|C| + 1) * Real.exp c, c / 3, by positivity, by positivity, fun β hβ x => ?_⟩
  have h1 : twoPoint L β x ≤ ENNReal.ofReal ((|C| + 1) * Real.exp (-(c * ⌊‖x‖⌋₊))) := by
    have hsub : {ω : Config | x ∈ cluster ω 0} ⊆
        {ω | ∃ y ∈ cluster ω 0, ((⌊‖x‖⌋₊ : ℕ) : ℝ) ≤ ‖y‖} :=
      fun ω hω => ⟨x, hω, Nat.floor_le (norm_nonneg x)⟩
    refine (measure_mono hsub).trans
      (((h β hβ).2.2 ⌊‖x‖⌋₊).trans (ENNReal.ofReal_le_ofReal ?_))
    gcongr
    linarith [le_abs_self C]
  refine (ENNReal.toReal_le_of_le_ofReal (by positivity) h1).trans ?_
  rw [mul_assoc, ← Real.exp_add]
  gcongr
  have h2 := Nat.lt_floor_add_one ‖x‖
  have h3 := rad_le x
  nlinarith

theorem tau_analyticAt (L : ℕ) (x : Pt) {b : ℝ} (hb : 0 < b) (hs : Subcritical L b.toNNReal) :
    AnalyticAt ℝ (fun q : ℝ => tau L q.toNNReal x) b := by
  have hA := PercLib.Percolation.Bond.analyticOnNhd_integral_cluster_functional_of_transitive
    (Bridge.boxKernel L) (Bridge.boxKernel_transitive L) (Bridge.boxKernel_summable L) (0 : Pt)
    (fun A : Set Pt => if x ∈ A then (1 : ℝ) else 0) zero_le_one 0
    (fun A => by split_ifs <;> simp)
  have hmem : 0 < b ∧ (b.toNNReal : ℝ≥0∞) <
      PercLib.Percolation.Bond.rootCriticalIntensity (Bridge.boxKernel L) 0 :=
    ⟨hb, by rw [← Bridge.criticalIntensity_eq_rootCriticalIntensity]; exact hs⟩
  refine (hA b hmem).congr (Eventually.of_forall fun q => ?_)
  have hm : MeasurableSet {ω : PercLib.Percolation.Bond.Config Pt |
      x ∈ PercLib.Percolation.Bond.cluster ω 0} :=
    (PercLib.Percolation.Bond.measurable_cluster 0) (measurableSet_mem x)
  change (∫ ω, (if x ∈ PercLib.Percolation.Bond.cluster ω 0 then (1 : ℝ) else 0) ∂_) = _
  change _ = (twoPoint L q.toNNReal x).toReal
  rw [twoPoint_eq_law, ← measureReal_def, ← integral_indicator_one hm]
  exact integral_congr_ae (Eventually.of_forall fun ω => by
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, Pi.one_apply])

/-- Source: `tp:limits`. All moments are in fact real analytic below criticality. -/
theorem flow_analyticAt (L : ℕ) {b : ℝ} (hb : 0 < b) (hs : Subcritical L b.toNNReal) :
    AnalyticAt ℝ (chiReal L) b ∧ AnalyticAt ℝ (flowS L) b ∧ AnalyticAt ℝ (flowV L) b :=
  ⟨Auxiliary929.analytic_chi L b ⟨hb, hs⟩, Auxiliary929.analytic_flowS L b ⟨hb, hs⟩,
    Auxiliary929.analytic_flowV L b ⟨hb, hs⟩⟩

end Z6.TwoPoint.Model
end
