module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import Z6.Bridge.Law
import Z6.Model.Monotonicity

/-!
# Auxiliary lemmas for the zero critical window integral limit

Splitting a finite-cluster test into the size band and the upper tail.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

namespace Z6
namespace Auxiliary799

private theorem lift_meas {E : Type*} [Zero E] [MeasurableSpace E]
    (f : Finset (Fin 6 → ℤ) → E) : Measurable (finLift f) := by
  apply (measurable_const (a := (0 : E))).measurable_of_countable_ne
  apply Set.Countable.ofPred_finite.mono
  intro s hs
  by_contra h
  exact hs (by simp [finLift, show ¬ s.Finite from h])

theorem measurable_lift_cluster (f : Finset (Fin 6 → ℤ) → ℝ) :
    Measurable fun ω : Bond → Bool => finLift f (cluster ω 0) :=
  (lift_meas f).comp (Bridge.measurable_cluster 0)

theorem finLift_bound (G : Finset (Fin 6 → ℤ) → ℝ) (M : ℝ) (hM : ∀ S, |G S| ≤ M)
    (K : Set (Fin 6 → ℤ)) : |finLift G K| ≤ M := by
  unfold finLift
  split_ifs with h
  · exact hM _
  · simpa using (abs_nonneg (G ∅)).trans (hM ∅)

theorem measurableSet_band (a : ℝ) :
    MeasurableSet {ω : Bond → Bool | (cluster ω 0).Finite ∧ a ≤ ((cluster ω 0).ncard : ℝ)} := by
  have hA : MeasurableSet {K : Set (Fin 6 → ℤ) | K.encard ≠ ⊤ ∧ ⌈a⌉₊ ≤ K.encard} :=
    measurable_encard (MeasurableSet.of_discrete : MeasurableSet {x : ℕ∞ | x ≠ ⊤ ∧ ⌈a⌉₊ ≤ x})
  have := Bridge.measurable_cluster 0 hA
  convert this using 1
  ext ω
  simp only [Set.mem_ofPred_eq, Set.mem_preimage]
  constructor
  · rintro ⟨hf, h⟩
    refine ⟨hf.encard_lt_top.ne, ?_⟩
    rw [← Set.Finite.cast_ncard_eq hf]
    exact_mod_cast Nat.ceil_le.2 h
  · rintro ⟨hf, h⟩
    have hf' : (cluster ω 0).Finite := Set.encard_ne_top_iff.1 hf
    refine ⟨hf', ?_⟩
    rw [← Set.Finite.cast_ncard_eq hf'] at h
    exact Nat.ceil_le.1 (by exact_mod_cast h)

theorem split_band_tail (μ : Measure (Bond → Bool)) [IsProbabilityMeasure μ]
    (G : Finset (Fin 6 → ℤ) → ℝ) (M M' s A n : ℝ) (hM : ∀ S, |G S| ≤ M) (hM' : 0 < M')
    (hAn : 0 ≤ A * n) :
    |(∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ ((cluster ω 0).ncard : ℝ)},
        finLift G (cluster ω 0) ∂μ) -
      M' * ∫ ω, finLift (fun S => if s * n ≤ (S.card : ℝ) ∧ (S.card : ℝ) ≤ A * n
        then G S / M' else 0) (cluster ω 0) ∂μ| ≤
      M * (μ {ω | ((⌊A * n⌋₊ + 1 : ℕ) : ℕ∞) ≤ (cluster ω 0).encard}).toReal := by
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hM ∅)
  set E := {ω : Bond → Bool | (cluster ω 0).Finite ∧ s * n ≤ ((cluster ω 0).ncard : ℝ)} with hE
  have hEm : MeasurableSet E := measurableSet_band _
  set T := {ω : Bond → Bool | ((⌊A * n⌋₊ + 1 : ℕ) : ℕ∞) ≤ (cluster ω 0).encard} with hT
  have hTm : MeasurableSet T :=
    Bridge.measurable_cluster 0 (measurable_encard
      (MeasurableSet.of_discrete : MeasurableSet (Set.Ici (((⌊A * n⌋₊ + 1 : ℕ) : ℕ∞)))))
  set Y := fun ω : Bond → Bool => finLift (fun S => if s * n ≤ (S.card : ℝ) ∧
    (S.card : ℝ) ≤ A * n then G S / M' else 0) (cluster ω 0) with hY
  have hg : Measurable fun ω : Bond → Bool => finLift G (cluster ω 0) :=
    measurable_lift_cluster G
  have hYm : Measurable Y := measurable_lift_cluster _
  have hgi : Integrable (fun ω : Bond → Bool => finLift G (cluster ω 0)) μ :=
    Integrable.of_bound hg.aestronglyMeasurable M
      (Filter.Eventually.of_forall fun ω => by
        rw [Real.norm_eq_abs]; exact finLift_bound G M hM _)
  have hYi : Integrable Y μ :=
    Integrable.of_bound hYm.aestronglyMeasurable (M / M') (Filter.Eventually.of_forall fun ω => by
      rw [Real.norm_eq_abs]
      refine finLift_bound _ _ (fun S => ?_) _
      split_ifs
      · rw [abs_div, abs_of_pos hM']
        exact div_le_div_of_nonneg_right (hM S) hM'.le
      · simpa using div_nonneg hM0 hM'.le)
  rw [← integral_indicator hEm, ← integral_const_mul, ← integral_sub (hgi.indicator hEm) (hYi.const_mul M')]
  have hpt : ∀ ω, |E.indicator (fun ω => finLift G (cluster ω 0)) ω - M' * Y ω| ≤
      M * T.indicator (fun _ => (1 : ℝ)) ω := by
    intro ω
    by_cases hf : (cluster ω 0).Finite
    · have hc : ((cluster ω 0).ncard : ℝ) = ((hf.toFinset.card : ℕ) : ℝ) := by
        rw [Set.ncard_eq_toFinset_card _ hf]
      have hY1 : Y ω = if s * n ≤ ((cluster ω 0).ncard : ℝ) ∧
          ((cluster ω 0).ncard : ℝ) ≤ A * n then G hf.toFinset / M' else 0 := by
        simp only [hY, finLift, hf, ↓reduceDIte]
        rw [hc]
      have hG1 : finLift G (cluster ω 0) = G hf.toFinset := by simp only [finLift, hf, ↓reduceDIte]
      have hEm' : ω ∈ E ↔ s * n ≤ ((cluster ω 0).ncard : ℝ) := by
        simp only [hE, Set.mem_ofPred_eq]; exact ⟨fun h => h.2, fun h => ⟨hf, h⟩⟩
      have hTm' : ω ∈ T ↔ ⌊A * n⌋₊ + 1 ≤ (cluster ω 0).ncard := by
        simp only [hT, Set.mem_ofPred_eq]
        rw [← Set.Finite.cast_ncard_eq hf]
        exact_mod_cast Iff.rfl
      rw [hY1]
      by_cases h1 : s * n ≤ ((cluster ω 0).ncard : ℝ)
      · by_cases h2 : ((cluster ω 0).ncard : ℝ) ≤ A * n
        · simp only [h1, h2, and_self, ↓reduceIte]
          rw [Set.indicator_of_mem (hEm'.2 h1), hG1]
          rw [mul_div_cancel₀ _ hM'.ne']
          simp only [sub_self, abs_zero]
          exact mul_nonneg hM0 (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        · have hT' : ω ∈ T := by
            rw [hTm']
            have : A * n < ((cluster ω 0).ncard : ℝ) := not_le.1 h2
            have := (Nat.floor_lt hAn).2 this
            omega
          simp only [h1, h2, and_false, ↓reduceIte]
          rw [Set.indicator_of_mem (hEm'.2 h1), hG1,
            Set.indicator_of_mem hT', mul_zero, sub_zero, mul_one]
          exact hM _
      · simp only [h1, false_and, ↓reduceIte]
        rw [Set.indicator_of_notMem (fun h => h1 (hEm'.1 h))]
        simp only [mul_zero, sub_self, abs_zero]
        exact mul_nonneg hM0 (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
    · have hnE : ω ∉ E := fun h => hf h.1
      have hY0 : Y ω = 0 := by simp only [hY, finLift, hf, ↓reduceDIte]
      rw [Set.indicator_of_notMem hnE, hY0]
      simp only [mul_zero, sub_self, abs_zero]
      exact mul_nonneg hM0 (Set.indicator_nonneg (fun _ _ => zero_le_one) _)
  calc |∫ ω, (E.indicator (fun ω => finLift G (cluster ω 0)) ω - M' * Y ω) ∂μ|
      ≤ ∫ ω, |E.indicator (fun ω => finLift G (cluster ω 0)) ω - M' * Y ω| ∂μ := by
        simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm
          (μ := μ) (fun ω => E.indicator (fun ω => finLift G (cluster ω 0)) ω - M' * Y ω)
    _ ≤ ∫ ω, M * T.indicator (fun _ => (1 : ℝ)) ω ∂μ := by
        refine integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => abs_nonneg _) ?_
          (Filter.Eventually.of_forall hpt)
        exact ((integrable_const (1:ℝ)).indicator hTm).const_mul M
    _ = M * (μ T).toReal := by
        rw [integral_const_mul, integral_indicator hTm]
        simp [Measure.real]

theorem eta_tail_bound (cV C M A T : ℝ) (n : ℕ) (hV : 0 < cV) (hC : 0 < C) (hM : 0 ≤ M)
    (hA : 1 ≤ A) (hn : 2 * A ≤ n) (hn2 : 2 ≤ n)
    (hT : T ≤ C * (Real.log ((⌊A * n⌋₊ + 1 : ℕ) : ℝ) / 2) ^ (2 / 7 : ℝ) /
      Real.sqrt ((⌊A * n⌋₊ + 1 : ℕ) : ℝ)) :
    ((Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * n))⁻¹ * (M * T) ≤
      2 * M * C * Real.sqrt cV / Real.sqrt A := by
  have hn0 : (0 : ℝ) < n := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith
  have hAn : 0 ≤ A * n := by positivity
  have hlogn : 0 < Real.log n := Real.log_pos (by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn2
    linarith)
  set ℓ := (Real.log n / 2) ^ (2 / 7 : ℝ) with hℓ
  have hℓpos : 0 < ℓ := Real.rpow_pos_of_pos (by positivity) _
  set m : ℝ := ((⌊A * n⌋₊ + 1 : ℕ) : ℝ) with hm
  have hm1 : A * n ≤ m := by
    rw [hm]; push_cast; exact (Nat.lt_floor_add_one _).le
  have hm2 : m ≤ A * n + 1 := by
    rw [hm]; push_cast; linarith [Nat.floor_le hAn]
  have hmpos : 1 ≤ m := by rw [hm]; push_cast; linarith [Nat.cast_nonneg (α := ℝ) ⌊A * n⌋₊]
  have hm3 : m ≤ (n : ℝ) ^ 2 := by
    have h1 : (1 : ℝ) ≤ A * n := by nlinarith
    nlinarith
  have hlogm : Real.log m ≤ 2 * Real.log n := by
    calc Real.log m ≤ Real.log ((n : ℝ) ^ 2) := Real.log_le_log (by linarith) hm3
      _ = 2 * Real.log n := by rw [Real.log_pow]; norm_num
  have hℓm : (Real.log m / 2) ^ (2 / 7 : ℝ) ≤ 2 * ℓ := by
    have h1 : (Real.log m / 2) ^ (2 / 7 : ℝ) ≤ (2 * (Real.log n / 2)) ^ (2 / 7 : ℝ) :=
      Real.rpow_le_rpow (div_nonneg (Real.log_nonneg hmpos) (by norm_num)) (by linarith)
        (by norm_num)
    rw [Real.mul_rpow (by norm_num) (by positivity)] at h1
    have h2 : (2 : ℝ) ^ (2 / 7 : ℝ) ≤ 2 := by
      calc (2 : ℝ) ^ (2 / 7 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ = 2 := Real.rpow_one 2
    nlinarith
  have hsq : Real.sqrt (A * n) ≤ Real.sqrt m := Real.sqrt_le_sqrt hm1
  have hAnpos : 0 < A * n := by nlinarith
  have hsqpos : 0 < Real.sqrt (A * n) := Real.sqrt_pos.2 hAnpos
  have hT2 : T ≤ C * (2 * ℓ) / Real.sqrt (A * n) := by
    refine hT.trans ?_
    calc C * (Real.log m / 2) ^ (2 / 7 : ℝ) / Real.sqrt m
        ≤ C * (2 * ℓ) / Real.sqrt m :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hℓm hC.le) (Real.sqrt_nonneg _)
      _ ≤ C * (2 * ℓ) / Real.sqrt (A * n) :=
          div_le_div_of_nonneg_left (by positivity) hsqpos hsq
  rw [inv_div]
  have hA0 : 0 < A := by linarith
  calc Real.sqrt (cV * n) / ℓ * (M * T)
      ≤ Real.sqrt (cV * n) / ℓ * (M * (C * (2 * ℓ) / Real.sqrt (A * n))) := by
        gcongr
    _ = 2 * M * C * Real.sqrt cV / Real.sqrt A := by
        rw [Real.sqrt_mul hV.le, Real.sqrt_mul hA0.le]
        have : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn0
        have : 0 < Real.sqrt A := Real.sqrt_pos.2 hA0
        field_simp

theorem density_limit (Φ : ℝ → ℝ) (M s : ℝ) (hs : 0 < s) (hΦ : ∀ u, |Φ u| ≤ M)
    (h1 : IntegrableOn (fun u : ℝ => Real.exp (-(1 * u / 2)) /
      (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ)) * Φ u) (Set.Ioi s)) :
    IntegrableOn (fun u : ℝ => (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ * Φ u)
        (Set.Ioi s) ∧
      Tendsto (fun w : ℝ => ∫ u in Set.Ioi s, Real.exp (-(w * u / 2)) /
        (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ)) * Φ u) (𝓝[>] 0)
        (𝓝 (∫ u in Set.Ioi s, (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ * Φ u)) := by
  set g : ℝ → ℝ := fun u => (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ * Φ u with hg
  have hM0 : 0 ≤ M := (abs_nonneg _).trans (hΦ 0)
  have hgm : AEStronglyMeasurable g (volume.restrict (Set.Ioi s)) := by
    have h2 := h1.aestronglyMeasurable.mul
      ((Real.continuous_exp.comp (continuous_id.div_const 2)).aestronglyMeasurable
        (μ := volume.restrict (Set.Ioi s)))
    refine h2.congr ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hs.trans hu
    simp only [Pi.mul_apply, Function.comp, id, hg]
    have he : Real.exp (-(1 * u / 2)) * Real.exp (u / 2) = 1 := by
      rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
    have he2 : Real.exp (-(1 * u / 2)) / (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ)) * Φ u *
        Real.exp (u / 2) = (Real.exp (-(1 * u / 2)) * Real.exp (u / 2)) *
        ((Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ * Φ u) := by ring
    rw [he2, he, one_mul]
  have hK : IntegrableOn (fun u : ℝ => u ^ (-(3 / 2) : ℝ)) (Set.Ioi s) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hs
  have hgb : ∀ u ∈ Set.Ioi s, ‖g u‖ ≤ (Real.sqrt (2 * Real.pi))⁻¹ * M * u ^ (-(3 / 2) : ℝ) := by
    intro u hu
    have hu0 : 0 < u := hs.trans hu
    have hc : 0 < Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ) := by positivity
    rw [Real.norm_eq_abs, hg]
    show |(Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ * Φ u| ≤ _
    rw [abs_mul, abs_of_pos (inv_pos.2 hc)]
    calc (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ * |Φ u|
        ≤ (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ * M :=
          mul_le_mul_of_nonneg_left (hΦ u) (inv_nonneg.2 hc.le)
      _ = (Real.sqrt (2 * Real.pi))⁻¹ * M * u ^ (-(3 / 2) : ℝ) := by
          rw [Real.rpow_neg hu0.le, mul_inv]; ring
  have hgi : IntegrableOn g (Set.Ioi s) := by
    refine Integrable.mono' (hK.const_mul ((Real.sqrt (2 * Real.pi))⁻¹ * M)) hgm ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    simpa [mul_assoc] using hgb u hu
  refine ⟨hgi, ?_⟩
  have hD : ∀ w u : ℝ, Real.exp (-(w * u / 2)) /
      (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ)) * Φ u = Real.exp (-(w * u / 2)) * g u := by
    intro w u
    simp only [hg, div_eq_mul_inv]
    ring
  simp_rw [hD]
  refine tendsto_integral_filter_of_dominated_convergence (fun u => ‖g u‖) ?_ ?_ hgi.norm ?_
  · exact Filter.Eventually.of_forall fun w =>
      ((Real.continuous_exp.comp (by fun_prop)).aestronglyMeasurable).mul hgm
  · filter_upwards [self_mem_nhdsWithin] with w hw
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu0 : 0 < u := hs.trans hu
    have hw0 : 0 < w := hw
    have he0 : 0 < Real.exp (-(w * u / 2)) := Real.exp_pos _
    have he1 : Real.exp (-(w * u / 2)) ≤ 1 := by
      rw [Real.exp_le_one_iff]; have : 0 ≤ w * u := by positivity
      linarith
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos he0]
    exact mul_le_of_le_one_left (norm_nonneg _) he1
  · refine Filter.Eventually.of_forall fun u => ?_
    have : Tendsto (fun w : ℝ => Real.exp (-(w * u / 2)) * g u) (𝓝 0) (𝓝 (Real.exp (-(0 * u / 2)) * g u)) :=
      ((Real.continuous_exp.comp (by fun_prop)).mul continuous_const).tendsto 0
    have h := this.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa only [zero_mul, zero_div, neg_zero, Real.exp_zero, one_mul] using h

theorem tendsto_of_approx (a : ℕ → ℝ) (I0 : ℝ)
    (h : ∀ δ > (0 : ℝ), ∃ J : ℝ, |J - I0| ≤ δ ∧ ∀ᶠ n : ℕ in atTop, |a n - J| ≤ δ) :
    Tendsto a atTop (𝓝 I0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨J, hJ, hn⟩ := h (ε / 3) (by positivity)
  filter_upwards [hn] with n hn
  rw [Real.dist_eq]
  calc |a n - I0| = |(a n - J) + (J - I0)| := by ring_nf
    _ ≤ |a n - J| + |J - I0| := abs_add_le _ _
    _ < ε := by linarith

theorem exists_window_seq (βc : ℝ≥0) (hβ : 0 < βc) (cG cV w : ℝ) (hG : 0 < cG) (hV : 0 < cV)
    (hw : 0 < w) :
    ∃ b : ℕ → ℝ≥0, (∀ n, b n ≤ βc) ∧
      Tendsto (fun n : ℕ => (n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV) atTop (𝓝 w) := by
  set t : ℕ → ℝ := fun n => Real.sqrt (w * cV / n) / cG with ht
  refine ⟨fun n => ((βc : ℝ) - t n).toNNReal, fun n => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, Real.coe_toNNReal' ]
    have : 0 ≤ t n := by positivity
    exact max_le (by linarith) (by positivity)
  · have h0 : Tendsto t atTop (𝓝 0) := by
      have h1 := (tendsto_const_div_atTop_nhds_zero_nat (w * cV))
      have h2 := ((Real.continuous_sqrt.tendsto 0).comp h1).div_const cG
      simpa [ht] using h2
    have hev : ∀ᶠ n : ℕ in atTop, t n < (βc : ℝ) :=
      h0.eventually (gt_mem_nhds (by exact_mod_cast hβ))
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hev, eventually_ge_atTop 1] with n hn hn1
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hn1
    have : 0 ≤ t n := by positivity
    rw [Real.coe_toNNReal _ (by linarith)]
    simp only [sub_sub_cancel, ht]
    rw [div_pow, Real.sq_sqrt (by positivity)]
    field_simp

theorem combine_errors (e M' Yb Yc Yb' ab ab' K' D1 D2 : ℝ) (he : 0 < e) (hM : 0 < M')
    (s1 : |ab - e⁻¹ * (M' * Yb)| ≤ K') (s2 : |ab' - e⁻¹ * (M' * Yb')| ≤ K')
    (c1 : e⁻¹ * |Yb - Yc| ≤ D1) (c2 : e⁻¹ * |Yb' - Yc| ≤ D2) :
    |ab - ab'| ≤ 2 * K' + M' * (D1 + D2) := by
  have hi : 0 < e⁻¹ := inv_pos.2 he
  have e1 : |e⁻¹ * (M' * Yb) - e⁻¹ * (M' * Yc)| ≤ M' * D1 := by
    have : e⁻¹ * (M' * Yb) - e⁻¹ * (M' * Yc) = M' * (e⁻¹ * (Yb - Yc)) := by ring
    rw [this, abs_mul, abs_of_pos hM, abs_mul, abs_of_pos hi]
    exact mul_le_mul_of_nonneg_left c1 hM.le
  have e2 : |e⁻¹ * (M' * Yb') - e⁻¹ * (M' * Yc)| ≤ M' * D2 := by
    have : e⁻¹ * (M' * Yb') - e⁻¹ * (M' * Yc) = M' * (e⁻¹ * (Yb' - Yc)) := by ring
    rw [this, abs_mul, abs_of_pos hM, abs_mul, abs_of_pos hi]
    exact mul_le_mul_of_nonneg_left c2 hM.le
  have : ab - ab' = (ab - e⁻¹ * (M' * Yb)) - (ab' - e⁻¹ * (M' * Yb')) +
      ((e⁻¹ * (M' * Yb) - e⁻¹ * (M' * Yc)) - (e⁻¹ * (M' * Yb') - e⁻¹ * (M' * Yc))) := by ring
  rw [this]
  have h1 := abs_sub (ab - e⁻¹ * (M' * Yb)) (ab' - e⁻¹ * (M' * Yb'))
  have h2 := abs_sub (e⁻¹ * (M' * Yb) - e⁻¹ * (M' * Yc)) (e⁻¹ * (M' * Yb') - e⁻¹ * (M' * Yc))
  have h3 := abs_add_le ((ab - e⁻¹ * (M' * Yb)) - (ab' - e⁻¹ * (M' * Yb')))
    ((e⁻¹ * (M' * Yb) - e⁻¹ * (M' * Yc)) - (e⁻¹ * (M' * Yb') - e⁻¹ * (M' * Yc)))
  nlinarith [abs_nonneg (ab - e⁻¹ * (M' * Yb))]

end Auxiliary799
end Z6
