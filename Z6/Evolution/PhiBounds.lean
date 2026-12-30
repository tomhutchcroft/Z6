module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
import PercLib.Percolation.Bond.ConnectionKernelSingleton

/-!
# Bounds on the normalized Fourier transform

The squared Fourier mark is bounded by one on finite clusters and equals one on the singleton at
the origin. Its volume-biased expectation therefore lies between the singleton probability divided
by susceptibility and one.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem singleton_prob_lower {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) :
    Real.exp (-(β : ℝ)) ≤ (percolationMeasure L β).real {ω | cluster ω 0 = {0}} := by
  let q := PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) β
  let J := fun e => (Bridge.boxKernel L e : ℝ)
  have hs := Bridge.boxKernel_summable L 0
  have hs' : Summable fun y : {y : Fin 6 → ℤ // y ≠ 0} => J s(0, y.1) :=
    hs.subtype _
  have hrow : ∑' y : {y : Fin 6 → ℤ // y ≠ 0}, J s(0, y.1) ≤ 1 := by
    calc
      _ ≤ ∑' y : Fin 6 → ℤ, J s(0, y) :=
        hs'.tsum_le_tsum_of_inj Subtype.val Subtype.val_injective
          (fun _ _ => NNReal.coe_nonneg _) (fun _ => le_rfl) hs
      _ = 1 := by
        simp only [J, Bridge.coe_boxKernel_mk, sub_zero, Bridge.interaction_eq_boxStep]
        exact PercLib.Analysis.tsum_boxStep (by decide) hL
  have h := PercLib.Percolation.Bond.exp_neg_mul_le_law_cluster_eq_singleton q β.coe_nonneg
    J (fun _ => NNReal.coe_nonneg _) (fun _ _ _ => by simp [q, J,
      PercLib.Percolation.Bond.intensityProfile, neg_mul]) 0 hs' hrow
  rw [measureReal_def, Bridge.percolationMeasure_eq_map, Measure.map_apply
    Bridge.measurable_toBondConfig (measurableSet_cluster_eq 0 _)]
  simpa only [mul_one, Set.preimage_ofPred_eq, Bridge.cluster_toBondConfig, q] using h

private theorem norm_mark_le_one (θ : UnitAddTorus (Fin 6)) {A : Set (Fin 6 → ℤ)}
    (hA : A.Finite) (hne : A.Nonempty) :
    ‖(((A.encard : ℝ≥0∞).toReal : ℂ))⁻¹ * ∑' x : A, mFourier (x : Fin 6 → ℤ) θ‖ ≤ 1 := by
  obtain ⟨s, rfl⟩ := hA.exists_finset_coe
  have hpos : 0 < (s.card : ℝ) := by exact_mod_cast (Finset.coe_nonempty.mp hne).card_pos
  rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    Finset.tsum_subtype' s (fun x => mFourier x θ), norm_mul, norm_inv,
    Complex.norm_real, Real.norm_natCast, inv_mul_le_iff₀ hpos, mul_one]
  calc
    ‖∑ x ∈ s, mFourier x θ‖ ≤ ∑ x ∈ s, ‖mFourier x θ‖ := norm_sum_le _ _
    _ ≤ ∑ _x ∈ s, (1 : ℝ) := Finset.sum_le_sum fun x _ => by
      simpa only [mFourier_norm] using ContinuousMap.norm_coe_le_norm (mFourier x) θ
    _ = _ := by simp

/-- Bounds on the normalized Fourier transform below the critical intensity, conditional on the
mass-transport identity for the Fourier mark. -/
theorem phi_bounds_of_inputs
    (h_fourier_mark_norm : ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (θ : UnitAddTorus (Fin 6)),
      volumeBiasedReal L β (fun A =>
        ‖(((A.encard : ℝ≥0∞).toReal : ℂ))⁻¹ * ∑' x : A, mFourier (x : Fin 6 → ℤ) θ‖ ^ 2) =
      phi L β θ)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    0 ≤ phi L β θ ∧ phi L β θ ≤ 1 ∧ 0 < Real.exp (-(β : ℝ)) / chiReal L β ∧
      Real.exp (-(β : ℝ)) / chiReal L β ≤ phi L β θ := by
  classical
  let F := fun A : Set (Fin 6 → ℤ) => (A.encard : ℝ≥0∞).toReal *
    ‖(((A.encard : ℝ≥0∞).toReal : ℂ))⁻¹ * ∑' x : A, mFourier (x : Fin 6 → ℤ) θ‖ ^ 2
  have hF₀ (A) : 0 ≤ F A := mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hF₁ : F {0} = 1 := by simp [F, mFourier_zero]
  let μ := percolationMeasure L β
  let E := {ω : Bond → Bool | cluster ω 0 = {0}}
  have hE : MeasurableSet E := measurableSet_cluster_eq 0 _
  have hdom : ∀ᵐ ω ∂μ, F (cluster ω 0) ≤ ((cluster ω 0).encard : ℝ≥0∞).toReal := by
    filter_upwards [ae_encard_cluster_ne_top hβ] with ω hω
    have hf := Set.encard_ne_top_iff.mp (ENat.toENNReal_ne_top.mp hω)
    have hn := norm_mark_le_one θ hf ⟨0, mem_cluster_self ω 0⟩
    exact mul_le_of_le_one_right ENNReal.toReal_nonneg (pow_le_one₀ (norm_nonneg _) hn)
  have hm := (aemeasurable_comp_cluster' hβ (fun A => ENNReal.ofReal (F A))).ennreal_toReal
  simp only [ENNReal.toReal_ofReal (hF₀ _)] at hm
  have hχfin : ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ∂μ ≠ ⊤ :=
    (susceptibility_lt_top hβ).ne
  have hcard := integrable_toReal_of_lintegral_ne_top measurable_encard_cluster.aemeasurable hχfin
  have hFi : Integrable (fun ω => F (cluster ω 0)) μ := by
    apply hcard.mono' hm.aestronglyMeasurable
    simpa only [Real.norm_eq_abs, abs_of_nonneg (hF₀ _)] using hdom
  have hupper : (∫ ω, F (cluster ω 0) ∂μ) ≤ chiReal L β := by
    rw [chiReal_coe]
    exact (integral_mono_ae hFi hcard hdom).trans_eq
      (integral_toReal measurable_encard_cluster.aemeasurable
        (ae_lt_top' measurable_encard_cluster.aemeasurable hχfin))
  have hlower : Real.exp (-(β : ℝ)) ≤ ∫ ω, F (cluster ω 0) ∂μ := by
    refine (singleton_prob_lower hL β).trans ?_
    change μ.real E ≤ _
    rw [← integral_indicator_one hE]
    refine integral_mono ((integrable_const (1 : ℝ)).indicator hE) hFi fun ω => ?_
    by_cases h : ω ∈ E
    · rw [Set.indicator_of_mem h, show cluster ω 0 = {0} from h, hF₁]
      exact le_rfl
    · rw [Set.indicator_of_notMem h]
      exact hF₀ _
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa only [ENNReal.ofReal_coe_nnreal] using hβ)
  have hpos := div_pos (Real.exp_pos (-(β : ℝ))) hχ
  rw [← h_fourier_mark_norm L β hβ θ, volumeBiasedReal]
  exact ⟨hpos.le.trans (div_le_div_of_nonneg_right hlower hχ.le),
    (div_le_one hχ).2 hupper, hpos, div_le_div_of_nonneg_right hlower hχ.le⟩

end Z6

end
