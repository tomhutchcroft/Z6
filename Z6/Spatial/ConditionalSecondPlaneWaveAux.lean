module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.RootedLaw
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Proofs.CommonBoundaryWeightForm

/-!
# Rooted-law estimates for plane-wave transport

The integral bound uses finite sums of complex-valued cluster shape indicators, indexed by the
finite shapes in the support of the rooted law.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary90

abbrev Site := Fin 6 → ℤ
abbrev RootedShape := Set Site × Site

private theorem rooted_square {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (f : Set Site → ℂ) :
    eLpNorm (fun q : RootedShape => f q.1) 2 (rootedLaw L b) ^ (2 : ℕ) =
      volumeBiased L b (fun A => ‖f A‖ₑ ^ (2 : ℕ)) := by
  have hm := (Auxiliary257.aemeasurable_rootedLaw L b (fun q : RootedShape => f q.1)).aestronglyMeasurable
  rw [← Auxiliary257.lintegral_fst_rootedLaw hb]
  have h := eLpNorm_nnreal_pow_eq_lintegral (p := (2 : ℝ≥0)) (by norm_num) hm
  rw [show ((2 : ℝ≥0) : ℝ) = ((2 : ℕ) : ℝ) by norm_num] at h
  simpa only [ENNReal.coe_ofNat, ENNReal.rpow_natCast] using h

theorem residual_memLp {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) {d : ℝ} (hd : 0 ≤ d)
    (hres : markVariance L b θ ≤ ENNReal.ofReal d) :
    MemLp (fun q : RootedShape => markResidual L b θ q.1) 2 (rootedLaw L b) ∧
      eLpNorm (fun q : RootedShape => markResidual L b θ q.1) 2 (rootedLaw L b) ≤
        ENNReal.ofReal (Real.sqrt d) := by
  have hsq := rooted_square hb (markResidual L b θ)
  have hnorm : eLpNorm (fun q : RootedShape => markResidual L b θ q.1) 2 (rootedLaw L b) ≤
      ENNReal.ofReal (Real.sqrt d) := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : 0 < (2 : ℝ))).mp
    simp only [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, ENNReal.rpow_natCast, hsq,
      ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hd]
    exact hres
  exact ⟨hnorm.trans_lt ENNReal.ofReal_lt_top, hnorm⟩

theorem rooted_support (L : ℕ) (b : ℝ≥0) :
    ∀ᵐ q ∂rootedLaw L b, ∃ A : {A : Finset Site // A.Nonempty}, (A.val : Set Site) = q.1 := by
  rw [rootedLaw, Measure.ae_sum_iff]
  rintro ⟨A, x⟩
  by_cases h : A.Nonempty
  · apply Measure.ae_smul_measure
    rw [ae_dirac_eq]
    exact ⟨⟨A, h⟩, rfl⟩
  · rw [measure_cluster_eq_and_mem, Set.indicator_of_notMem
      (show x ∉ (A : Set Site) from fun hx => h ⟨x, hx⟩)]
    simp

/-- Minkowski's integral inequality on the countable support of the rooted law.
Finite sums of shape indicators are Bochner integrable as L²-valued functions. -/
theorem rooted_integral_bound {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {ν : Measure ℝ}
    (f : ℝ → Finset Site → ℂ) (g : Finset Site → ℂ) (j : ℝ → ℝ) (hj : Integrable j ν)
    (hfj : ∀ᵐ t ∂ν, eLpNorm (fun q : RootedShape => finLift (f t) q.1) 2 (rootedLaw L b)
      ≤ ENNReal.ofReal (j t) ∧ 0 ≤ j t)
    (hfg : ∀ A : Finset Site, A.Nonempty → Integrable (fun t => f t A) ν ∧
      g A = ∫ t, f t A ∂ν) :
    eLpNorm (fun q : RootedShape => finLift g q.1) 2 (rootedLaw L b) ≤
      ENNReal.ofReal (∫ t, j t ∂ν) := by
  classical
  let μ := rootedLaw L b
  let _ : IsProbabilityMeasure μ := isProbabilityMeasure_rootedLaw hb
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨by norm_num⟩
  let I := {A : Finset Site // A.Nonempty}
  have hs := rooted_support L b
  let S (A : I) := {q : RootedShape | q.1 = (A.val : Set Site)}
  have hS (A : I) : MeasurableSet (S A) := measurable_fst (measurableSet_singleton _)
  let v (A : I) := indicatorConstLp (μ := μ) 2 (hS A) (measure_ne_top _ _) (1 : ℂ)
  let u (D : Finset I) (c : Finset Site → ℂ) : Lp ℂ 2 μ := ∑ A ∈ D, c A.val • v A
  have hu (D : Finset I) (c : Finset Site → ℂ) :
      ∀ᵐ q ∂μ, ∀ A : I, (A.val : Set Site) = q.1 →
        u D c q = if A ∈ D then c A.val else 0 := by
    have hv (i : I) : (⇑(c i.val • v i) : RootedShape → ℂ) =ᵐ[μ]
        fun q => if q.1 = (i.val : Set Site) then c i.val else 0 := by
      filter_upwards [Lp.coeFn_smul (c i.val) (v i),
        indicatorConstLp_coeFn (p := 2) (μ := μ) (hs := hS i)
          (hμs := measure_ne_top _ _) (c := (1 : ℂ))] with q hq hi
      rw [hq]
      change c i.val * v i q = _
      change v i q = _ at hi
      rw [hi]
      by_cases h : q.1 = (i.val : Set Site) <;> simp [S, Set.indicator, h]
    filter_upwards [Lp.coeFn_finsetSum D (fun i => c i.val • v i), ae_all_iff.2 hv] with q hq hi
    intro A hA
    change (∑ i ∈ D, c i.val • v i) q = _
    rw [hq]
    simp only [Finset.sum_apply, hi, ← hA, Finset.coe_inj, ← Subtype.ext_iff, Finset.sum_ite_eq]
  have hlim : ∀ᵐ q ∂μ, Tendsto (fun D : Finset I => u D g q) atTop (𝓝 (finLift g q.1)) := by
    filter_upwards [hs, ae_all_iff.2 (fun D : Finset I => hu D g)] with q hq huq
    obtain ⟨A, hA⟩ := hq
    apply tendsto_nhds_of_eventually_eq
    filter_upwards [eventually_finset_mem_atTop A] with D hD
    change A ∈ D at hD
    rw [huq D A hA, ite_eq_left hD, ← hA, finLift_coe]
  apply Lp.eLpNorm_le_of_ae_tendsto (u := (atTop : Filter (Finset I))) _
    (fun D => Lp.aestronglyMeasurable (u D g))
    ((Auxiliary52.meas_finLift g).comp measurable_fst).aestronglyMeasurable hlim
  apply Eventually.of_forall
  intro D
  have hsum : u D g = ∫ t, u D (f t) ∂ν := by
    simp only [u]
    rw [integral_finsetSum D (fun i _ => (hfg i.val i.property).1.smul_const (v i))]
    exact Finset.sum_congr rfl fun i _ => by rw [integral_smul_const, (hfg i.val i.property).2]
  rw [← Lp.eNorm_def, hsum, ← ofReal_norm]
  apply ENNReal.ofReal_le_ofReal
  apply norm_integral_le_of_norm_le hj
  filter_upwards [hfj] with t ht
  apply (ENNReal.ofReal_le_ofReal_iff ht.2).mp
  rw [ofReal_norm, Lp.eNorm_def]
  refine le_trans ?_ ht.1
  apply eLpNorm_mono_ae (Lp.aestronglyMeasurable (u D (f t)))
  filter_upwards [hs, hu D (f t)] with q hq he
  obtain ⟨A, hA⟩ := hq
  rw [he A hA, ← hA, finLift_coe]
  split_ifs <;> simp

theorem scale_finLift_norm (L : ℕ) (s : ℝ≥0) (c : ℝ)
    (u : Finset Site → ℂ) :
    eLpNorm (fun q : RootedShape => finLift (fun A => c • u A) q.1) 2 (rootedLaw L s) =
      ‖c‖ₑ * eLpNorm (fun q : RootedShape => finLift u q.1) 2 (rootedLaw L s) := by
  rw [← eLpNorm_const_smul]
  congr 1
  funext q
  classical
  by_cases h : q.1.Finite <;> simp [finLift, h]

theorem volumeBiased_finLift_square {L : ℕ} {s : ℝ≥0}
    (hs : (s : ℝ≥0∞) < criticalIntensity L) (F : Finset Site → ℂ) :
    volumeBiased L s (finLift fun A => ‖F A‖ₑ ^ (2 : ℕ)) =
      eLpNorm (fun q : RootedShape => finLift F q.1) 2 (rootedLaw L s) ^ (2 : ℕ) := by
  rw [rooted_square hs]
  congr 1
  funext A
  classical
  by_cases h : A.Finite <;> simp [finLift, h]

end Z6.Auxiliary90

end
