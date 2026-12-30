module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec2
public import Z6.External.Prokhorov
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Statements.IsISELaw
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Map

/-!
# Removing the volume bias: exact representation of the window functional

main:ise
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary794

private theorem emp_eq (r : ℝ) (L : ℕ) (β : ℝ≥0) (hξ' : 0 < corrLength L β) (hζ : 0 < zetaReal L β) (n : ℕ) (hn : 0 < n)
    (A : Finset (Fin 6 → ℤ)) :
    (((zetaReal L β / n).toNNReal) • ((biasedClusterMeasure L β hξ' A).map
        (fun x => (corrLength L β / r) • x)) : FiniteMeasure (EuclideanSpace ℝ (Fin 6))) =
      ((n : ℝ)⁻¹).toNNReal • (∑ x ∈ A,
        show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
          ⟨Measure.dirac (r⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
          FiniteMeasure (EuclideanSpace ℝ (Fin 6))) := by
  apply FiniteMeasure.toMeasure_injective
  have hs : (((∑ x ∈ A,
        show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
          ⟨Measure.dirac (r⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
          FiniteMeasure (EuclideanSpace ℝ (Fin 6))) : FiniteMeasure (EuclideanSpace ℝ (Fin 6))) :
        Measure (EuclideanSpace ℝ (Fin 6))) = ∑ x ∈ A,
          Measure.dirac (r⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))) :=
    map_sum FiniteMeasure.toMeasureAddMonoidHom _ A
  have hm : Measurable fun x : EuclideanSpace ℝ (Fin 6) => (corrLength L β / r) • x := by fun_prop
  rw [FiniteMeasure.toMeasure_smul, FiniteMeasure.toMeasure_map, FiniteMeasure.toMeasure_smul, hs]
  change _ • Measure.map _ ((zetaReal L β)⁻¹.toNNReal • ∑ x ∈ A,
    Measure.dirac ((corrLength L β)⁻¹ • latticeEuclid x)) = _
  rw [Measure.map_smul _ hm.aemeasurable, Measure.map_finset_sum hm.aemeasurable, smul_smul]
  have hc : (zetaReal L β / n).toNNReal * (zetaReal L β)⁻¹.toNNReal = ((n : ℝ)⁻¹).toNNReal := by
    rw [← Real.toNNReal_mul (by positivity)]
    congr 1
    field_simp
  rw [hc]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  refine (Measure.map_dirac' hm _).trans ?_
  congr 1
  unfold latticeEuclid
  rw [smul_smul]
  congr 1
  field_simp

abbrev E := EuclideanSpace ℝ (Fin 6)
abbrev M := FiniteMeasure E

private lemma mass_dilate (a : ℝ) (m : M) :
    (m.map (fun x => a • x)).mass = m.mass := by
  apply ENNReal.coe_injective
  rw [FiniteMeasure.ennreal_mass, FiniteMeasure.ennreal_mass, FiniteMeasure.toMeasure_map,
    Measure.map_apply (by fun_prop) MeasurableSet.univ, Set.preimage_univ]

private lemma continuous_dilate :
    Continuous fun p : ℝ × M => p.2.map (fun x => p.1 • x) := by
  refine continuous_iff_continuousAt.mpr fun p => ?_
  by_cases h : p.2 = 0
  · have hz : (p.2.map (fun x => p.1 • x)) = 0 := by
      rw [← FiniteMeasure.mass_zero_iff, mass_dilate, h, FiniteMeasure.zero_mass]
    rw [ContinuousAt, hz]
    apply FiniteMeasure.tendsto_zero_of_tendsto_zero_mass
    simp only [mass_dilate]
    have hm : Tendsto (fun i : ℝ × M => i.2.mass) (𝓝 p) (𝓝 p.2.mass) :=
      (FiniteMeasure.continuous_mass.comp continuous_snd).tendsto p
    rw [h, FiniteMeasure.zero_mass] at hm
    exact hm
  have he (v : ℝ × M) : v.2.map (fun x => v.1 • x) =
      v.2.mass • (v.2.normalize.map (fun x => v.1 • x)).toFiniteMeasure := by
    conv => lhs; arg 1; rw [v.2.self_eq_mass_smul_normalize]
    rw [FiniteMeasure.map_smul _ (by fun_prop)]
    rfl
  simp_rw [he]
  have hn := FiniteMeasure.tendsto_normalize_of_tendsto (continuous_snd.tendsto p) h
  have ht := (ProbabilityMeasure.continuous_map_of_continuous_uncurry
    (f := fun (a : ℝ) (x : E) => a • x) (by unfold Function.uncurry; fun_prop)).tendsto
    (p.1, p.2.normalize) |>.comp ((continuous_fst.tendsto p).prodMk_nhds hn)
  exact ((FiniteMeasure.continuous_mass.comp continuous_snd).tendsto p).smul
    ((ProbabilityMeasure.tendsto_nhds_iff_toFiniteMeasure_tendsto_nhds _).mp ht)

private lemma continuous_mass : Continuous fun m : M => (m.mass : ℝ) :=
  NNReal.continuous_coe.comp FiniteMeasure.continuous_mass

private lemma test_meas (F : M →ᵇ ℝ) (c a : ℝ) :
    Measurable fun m : M => ((m.mass : ℝ)⁻¹) * F (c.toNNReal • m.map (fun x => a • x)) := by
  have hd : Continuous fun m : M => m.map (fun x => a • x) :=
    continuous_dilate.comp (continuous_const.prodMk continuous_id)
  exact continuous_mass.measurable.inv.mul (F.continuous.comp
    ((continuous_const (y := c.toNNReal)).smul hd)).measurable

private theorem mass_bc (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < corrLength L β) (A : Finset (Fin 6 → ℤ)) :
    ((biasedClusterMeasure L β hξ A).mass : ℝ) = (A.card : ℝ) / zetaReal L β := by
  have h := FiniteMeasure.ennreal_mass (μ := biasedClusterMeasure L β hξ A)
  have h2 : ((biasedClusterMeasure L β hξ A : FiniteMeasure E) : Measure E) Set.univ =
      ((zetaReal L β)⁻¹.toNNReal : ℝ≥0∞) * (A.card : ℝ≥0∞) := by
    change ((zetaReal L β)⁻¹.toNNReal • ∑ x ∈ A,
      Measure.dirac ((corrLength L β)⁻¹ • latticeEuclid x)) Set.univ = _
    simp
    rw [ENNReal.smul_def, smul_eq_mul]
  rw [h2] at h
  have h3 := congrArg ENNReal.toReal h
  simp only [ENNReal.coe_toReal, ENNReal.toReal_mul, ENNReal.toReal_natCast] at h3
  rw [h3]
  have hζ : 0 < zetaReal L β :=
    zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr hζ.le)]
  ring

private theorem key (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 < s) (r : ℝ)
    (F : FiniteMeasure E →ᵇ ℝ) (K : Set (Fin 6 → ℤ)) :
    ((K.encard : ℝ≥0∞).toReal) *
      ({m : FiniteMeasure E | s * n / zetaReal L β ≤ (m.mass : ℝ)}.indicator
        (fun m : FiniteMeasure E => ((m.mass : ℝ)⁻¹) * F ((zetaReal L β / n).toNNReal •
          m.map (fun x => (corrLength L β / r) • x)))
        (finLift (biasedClusterMeasure L β hξ) K)) =
    zetaReal L β * (if K.Finite ∧ s * n ≤ (K.ncard : ℝ) then
      (if h : K.Finite then F (((n : ℝ)⁻¹).toNNReal • (∑ x ∈ h.toFinset,
        show FiniteMeasure E from
          ⟨Measure.dirac (r⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
          FiniteMeasure E)) else 0) else 0) := by
  have hζ : 0 < zetaReal L β :=
    zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < s * n := mul_pos hs hnr
  by_cases hK : K.Finite
  · have hfl : finLift (biasedClusterMeasure L β hξ) K =
        biasedClusterMeasure L β hξ hK.toFinset := by simp [finLift, hK]
    have hen : (K.encard : ℝ≥0∞).toReal = (hK.toFinset.card : ℝ) := by
      rw [hK.encard_eq_coe_toFinset_card]; simp
    have hnc : (K.ncard : ℝ) = (hK.toFinset.card : ℝ) := by
      rw [Set.ncard_eq_toFinset_card K hK]
    rw [hfl, hen, dite_eq_left_of_eq_true (eq_true hK)]
    by_cases hc : s * n ≤ (hK.toFinset.card : ℝ)
    · have hcond : K.Finite ∧ s * n ≤ (K.ncard : ℝ) := ⟨hK, by rw [hnc]; exact hc⟩
      rw [ite_eq_left_of_eq_true _ _ (eq_true hcond), Set.indicator_of_mem]
      · have hcard : (0 : ℝ) < hK.toFinset.card := lt_of_lt_of_le hsn hc
        simp only
        rw [emp_eq r L β hξ hζ n hn, mass_bc L β hβ hξ]
        field_simp
      · show _ ≤ _
        rw [mass_bc L β hβ hξ]
        exact div_le_div_of_nonneg_right hc hζ.le
    · have hcond : ¬ (K.Finite ∧ s * n ≤ (K.ncard : ℝ)) := fun h => hc (by rw [← hnc]; exact h.2)
      rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), Set.indicator_of_notMem]
      · simp
      · show ¬ (_ ≤ _)
        rw [mass_bc L β hβ hξ]
        exact fun h => hc (by
          have := (div_le_div_iff_of_pos_right hζ).mp h
          exact this)
  · have hfl : finLift (biasedClusterMeasure L β hξ) K = 0 := by simp [finLift, hK]
    have hcond : ¬ (K.Finite ∧ s * n ≤ (K.ncard : ℝ)) := fun h => hK h.1
    rw [ite_eq_right_of_eq_false _ _ (eq_false hcond), hfl, Set.indicator_of_notMem]
    · simp
    · show ¬ (_ ≤ _)
      simp only [FiniteMeasure.zero_mass, NNReal.coe_zero, not_le]
      exact div_pos hsn hζ

private theorem measurableSet_big (_L : ℕ) (_β : ℝ≥0) (c : ℝ) :
    MeasurableSet {ω : Bond → Bool | (cluster ω 0).Finite ∧ c ≤ ((cluster ω 0).ncard : ℝ)} := by
  have hT : MeasurableSet {e : ℝ≥0∞ | e ≠ ⊤ ∧ c ≤ e.toReal} :=
    (measurableSet_singleton ⊤).compl.inter (measurableSet_le measurable_const
      ENNReal.measurable_toReal)
  have h := measurable_encard_cluster hT
  convert h using 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  by_cases hK : (cluster ω 0).Finite
  · rw [hK.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card _ hK]
    simp [hK]
  · simp [hK, Set.Infinite.encard_eq hK]

private theorem aux (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (n : ℕ) (hn : 0 < n) (s : ℝ) (hs : 0 < s) (r η : ℝ)
    (F : FiniteMeasure E →ᵇ ℝ) :
    let emp := fun (S : Set (Fin 6 → ℤ)) (hS : S.Finite) =>
      ((n : ℝ)⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
        show FiniteMeasure E from
          ⟨Measure.dirac (r⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
          FiniteMeasure E)
    let test := fun m : FiniteMeasure E =>
      ((m.mass : ℝ)⁻¹) * F ((zetaReal L β / n).toNNReal •
        m.map (fun x => (corrLength L β / r) • x))
    let event := {m : FiniteMeasure E | s * n / zetaReal L β ≤ (m.mass : ℝ)}
    IntegrableOn test event (biasedClusterLaw L β hξ) ∧
    η⁻¹ * (∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ (cluster ω 0).ncard},
      (if h : (cluster ω 0).Finite then F (emp (cluster ω 0) h) else 0)
        ∂percolationMeasure L β) =
      chiReal L β / (zetaReal L β * η) *
        ∫ m in event, test m ∂biasedClusterLaw L β hξ := by
  intro emp test event
  have hζ : 0 < zetaReal L β :=
    zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hsn : 0 < s * n := mul_pos hs hnr
  have hP := isProbabilityMeasure_biasedClusterLaw hβ hξ
  have htm : Measurable test := test_meas F _ _
  have hev : MeasurableSet event :=
    measurableSet_le measurable_const continuous_mass.measurable
  have hbd : ∀ m ∈ event, ‖test m‖ ≤ zetaReal L β / (s * n) * ‖F‖ := by
    intro m hm
    have hm' : s * n / zetaReal L β ≤ (m.mass : ℝ) := hm
    have hpos : 0 < s * n / zetaReal L β := div_pos hsn hζ
    show ‖((m.mass : ℝ)⁻¹) * F _‖ ≤ _
    rw [norm_mul, norm_inv, Real.norm_of_nonneg m.mass.coe_nonneg]
    refine mul_le_mul ?_ (F.norm_coe_le_norm _) (norm_nonneg _) (by positivity)
    calc (m.mass : ℝ)⁻¹ ≤ (s * n / zetaReal L β)⁻¹ := inv_anti₀ hpos hm'
      _ = zetaReal L β / (s * n) := by rw [inv_div]
  have hint : Integrable (event.indicator test) (biasedClusterLaw L β hξ) := by
    refine Integrable.of_bound (htm.indicator hev).aestronglyMeasurable
      (zetaReal L β / (s * n) * ‖F‖) (Eventually.of_forall fun m => ?_)
    by_cases hm : m ∈ event
    · rw [Set.indicator_of_mem hm]; exact hbd m hm
    · rw [Set.indicator_of_notMem hm, norm_zero]; positivity
  have hI : IntegrableOn test event (biasedClusterLaw L β hξ) :=
    (integrable_indicator_iff hev).mp hint
  refine ⟨hI, ?_⟩
  -- the biased law as a volume-biased expectation
  have hc := integral_biasedClusterLaw hβ hξ (fun m => ((event.indicator test m : ℝ) : ℂ))
    (Complex.measurable_ofReal.comp (htm.indicator hev))
  rw [integral_complex_ofReal] at hc
  have hvb := volumeBiasedComplex_ofReal L β
    (fun K => event.indicator test (finLift (biasedClusterMeasure L β hξ) K))
  have hc' : ∫ m, event.indicator test m ∂biasedClusterLaw L β hξ =
      volumeBiasedReal L β
        (fun K => event.indicator test (finLift (biasedClusterMeasure L β hξ) K)) := by
    apply Complex.ofReal_injective
    rw [hc, ← hvb]
  rw [← integral_indicator hev, hc', volumeBiasedReal]
  have hk : ∀ ω : Bond → Bool,
      ((cluster ω 0).encard : ℝ≥0∞).toReal *
        event.indicator test (finLift (biasedClusterMeasure L β hξ) (cluster ω 0)) =
      zetaReal L β * ({ω | (cluster ω 0).Finite ∧ s * n ≤ ((cluster ω 0).ncard : ℝ)}.indicator
        (fun ω => if h : (cluster ω 0).Finite then F (emp (cluster ω 0) h) else 0) ω) :=
    fun ω => by
      refine (key L β hβ hξ n hn s hs r F (cluster ω 0)).trans ?_
      rw [Set.indicator_apply]
      rfl
  simp_rw [hk]
  rw [integral_const_mul, integral_indicator (measurableSet_big L β _)]
  field_simp

end Auxiliary794

/-- Conditional on `chi_bijection`, which the proof does not need. -/
theorem critical_window_test_eq_volume_unbiased_integral_of_inputs
    (_h_chi_bijection : ∀ (L : ℕ) (_hL : 1 ≤ L),
      let I : Set ℝ := {b | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L}
      StrictMonoOn (chiReal L) I ∧ chiReal L '' I = Set.Ici 1 ∧ flowTime L '' I = Set.Ici 0)
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (n : ℕ) (hn : 2 ≤ n)
    (cV cS : ℝ) (_hcV : 0 < cV) (_hcS : 0 < cS) (s : ℝ) (hs : 0 < s)
    (F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ) :
    let E := EuclideanSpace ℝ (Fin 6)
    let r := (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) *
      (Real.log n / 2) ^ (5 / 42 : ℝ)
    let η := (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * n)
    let emp := fun (S : Set (Fin 6 → ℤ)) (hS : S.Finite) =>
      ((n : ℝ)⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
        show FiniteMeasure E from
          ⟨Measure.dirac (r⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
          FiniteMeasure E)
    let test := fun m : FiniteMeasure E =>
      ((m.mass : ℝ)⁻¹) * F ((zetaReal L β / n).toNNReal •
        m.map (fun x => (corrLength L β / r) • x))
    let event := {m : FiniteMeasure E | s * n / zetaReal L β ≤ (m.mass : ℝ)}
    IntegrableOn test event (biasedClusterLaw L β hξ) ∧
    η⁻¹ * (∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ (cluster ω 0).ncard},
      (if h : (cluster ω 0).Finite then F (emp (cluster ω 0) h) else 0)
        ∂percolationMeasure L β) =
      chiReal L β / (zetaReal L β * η) *
        ∫ m in event, test m ∂biasedClusterLaw L β hξ := by
  intro E r η emp test event
  exact Auxiliary794.aux L β hβ hξ n (by omega) s hs r η F

end Z6
