module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import Z6.Proofs.CriticalClusterConditionallyConvergesToIseAux
import Z6.Proofs.CriticalOriginClusterIsAlmostSurelyFinite

/-!
# Conditional convergence of the critical cluster to the ISE

The zero-window law is tested after normalizing by the observed mass and its associated radius.
Continuous cutoffs in the mass control the unrestricted tail.
-/

public section

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

namespace Z6

namespace Auxiliary801

/-- The radius profile ratio is locally uniformly `u ^ (1/4)`. -/
theorem radius_ratio_locally_uniform (c : ℝ) (hc : c ≠ 0) (a A : ℝ) (ha : 0 < a) (haA : a ≤ A)
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Set.Icc a A,
      |(c * (⌊u * n⌋₊ : ℝ) ^ (1 / 4 : ℝ) * (Real.log (⌊u * n⌋₊ : ℝ) / 2) ^ (5 / 42 : ℝ)) /
          (c * (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log n / 2) ^ (5 / 42 : ℝ)) - u ^ (1 / 4 : ℝ)| < ε := by
  have hK1 : IsCompact (Set.Icc (a / 2) A) := isCompact_Icc
  have hK2 : IsCompact (Set.Icc (1 / 2 : ℝ) 2) := isCompact_Icc
  have hu1 : UniformContinuousOn (fun t : ℝ => t ^ (1 / 4 : ℝ)) (Set.Icc (a / 2) A) :=
    hK1.uniformContinuousOn_of_continuous (by
      refine ContinuousOn.rpow_const continuousOn_id ?_
      intro x _; right; norm_num)
  have hu2 : UniformContinuousOn (fun t : ℝ => t ^ (5 / 42 : ℝ)) (Set.Icc (1 / 2 : ℝ) 2) :=
    hK2.uniformContinuousOn_of_continuous (by
      refine ContinuousOn.rpow_const continuousOn_id ?_
      intro x _; right; norm_num)
  obtain ⟨δ₁, hδ₁, h1⟩ := Metric.uniformContinuousOn_iff.1 hu1 (ε / 8) (by positivity)
  obtain ⟨δ₂, hδ₂, h2⟩ := Metric.uniformContinuousOn_iff.1 hu2 (ε / (4 * (A + 1)))
    (by have : 0 < A := lt_of_lt_of_le ha haA
        positivity)
  have hA : 0 < A := lt_of_lt_of_le ha haA
  set B : ℝ := |Real.log (a / 2)| + |Real.log A| with hB
  have hB0 : 0 ≤ B := by positivity
  -- Make the relative floor error and the logarithmic error small.
  have e1 : ∀ᶠ n : ℕ in atTop, (2 / a + 1 : ℝ) ≤ n := by
    filter_upwards [eventually_ge_atTop ⌈2 / a + 1⌉₊] with n hn
    exact (Nat.le_ceil _).trans (by exact_mod_cast hn)
  have e2 : ∀ᶠ n : ℕ in atTop, 1 / (n : ℝ) < δ₁ := by
    filter_upwards [eventually_gt_atTop ⌈1 / δ₁⌉₊] with n hn
    have : (1 / δ₁ : ℝ) < n := (Nat.le_ceil _).trans_lt (by exact_mod_cast hn)
    have hn0 : (0 : ℝ) < n := lt_trans (by positivity) this
    rw [div_lt_iff₀ hn0]
    rw [div_lt_iff₀ hδ₁] at this
    linarith
  have e3 : ∀ᶠ n : ℕ in atTop, B / Real.log n < min δ₂ (1 / 2) := by
    have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    have := (tendsto_const_nhds (x := B)).div_atTop hlog
    exact this.eventually (gt_mem_nhds (lt_min hδ₂ (by norm_num)))
  have e4 : ∀ᶠ n : ℕ in atTop, (1 : ℝ) < Real.log n := by
    have hlog : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    exact hlog.eventually_gt_atTop 1
  filter_upwards [e1, e2, e3, e4, eventually_ge_atTop 1] with n hn1 hn2 hn3 hn4 hn5
  intro u hu
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn5
  have hnR : (1 : ℝ) ≤ n := by exact_mod_cast hn5
  set k : ℕ := ⌊u * n⌋₊ with hk
  have hun : 0 ≤ u * n := by nlinarith [hu.1]
  have hk1 : (k : ℝ) ≤ u * n := Nat.floor_le hun
  have hk2 : u * n - 1 < k := Nat.sub_one_lt_floor _
  have hun2 : 2 ≤ a * n := by
    have : (2 / a + 1) * a ≤ n * a := mul_le_mul_of_nonneg_right hn1 ha.le
    rw [add_mul, div_mul_cancel₀ _ ha.ne'] at this
    nlinarith
  have hkpos : (a / 2 * n : ℝ) ≤ k := by nlinarith [hu.1]
  have hkpos' : (1 : ℝ) ≤ k := by nlinarith
  set t : ℝ := (k : ℝ) / n with ht
  have ht1 : t ≤ u := by rw [ht, div_le_iff₀ hn0]; exact hk1
  have ht2 : u - 1 / n < t := by
    rw [ht, lt_div_iff₀ hn0]
    have : (u - 1 / n) * n = u * n - 1 := by field_simp
    linarith
  have htmem : t ∈ Set.Icc (a / 2) A := by
    refine ⟨?_, ht1.trans hu.2⟩
    rw [ht, le_div_iff₀ hn0]; exact hkpos
  have humem : u ∈ Set.Icc (a / 2) A := ⟨by linarith [hu.1], hu.2⟩
  have hdist1 : dist t u < δ₁ := by
    rw [Real.dist_eq, abs_lt]; constructor <;> linarith
  have hT := h1 t htmem u humem hdist1
  rw [Real.dist_eq] at hT
  -- Bound the logarithmic ratio uniformly over the interval.
  set y : ℝ := Real.log k / Real.log n with hy
  have hlogn : 0 < Real.log n := by linarith
  have hlogk : Real.log k = Real.log t + Real.log n := by
    have : (k : ℝ) = t * n := by rw [ht]; field_simp
    rw [this, Real.log_mul (by have : 0 < t := lt_of_lt_of_le (by positivity) htmem.1
                               exact this.ne') hn0.ne']
  have ht0 : 0 < t := lt_of_lt_of_le (by positivity) htmem.1
  have hlogt : |Real.log t| ≤ B := by
    have hmono1 : Real.log (a / 2) ≤ Real.log t := Real.log_le_log (by positivity) htmem.1
    have hmono2 : Real.log t ≤ Real.log A := Real.log_le_log ht0 htmem.2
    rw [hB]
    have := le_abs_self (Real.log (a / 2)); have := neg_abs_le (Real.log (a / 2))
    have := le_abs_self (Real.log A); have := neg_abs_le (Real.log A)
    rw [abs_le]; constructor <;> nlinarith [abs_nonneg (Real.log (a / 2)), abs_nonneg (Real.log A)]
  have hy1 : |y - 1| < min δ₂ (1 / 2) := by
    have : y - 1 = Real.log t / Real.log n := by
      rw [hy, hlogk]; field_simp; ring
    rw [this, abs_div, abs_of_pos hlogn]
    calc |Real.log t| / Real.log n ≤ B / Real.log n :=
          div_le_div_of_nonneg_right hlogt hlogn.le
      _ < _ := hn3
  have hymem : y ∈ Set.Icc (1 / 2 : ℝ) 2 := by
    have := lt_of_lt_of_le hy1 (min_le_right _ _)
    rw [abs_lt] at this
    constructor <;> linarith [this.1, this.2]
  have hone : (1 : ℝ) ∈ Set.Icc (1 / 2 : ℝ) 2 := by constructor <;> norm_num
  have hdist2 : dist y 1 < δ₂ := by
    rw [Real.dist_eq]; exact lt_of_lt_of_le hy1 (min_le_left _ _)
  have hY := h2 y hymem 1 hone hdist2
  rw [Real.dist_eq, Real.one_rpow] at hY
  -- Factor the radius ratio into its power and logarithmic terms.
  have hratio : (c * (k : ℝ) ^ (1 / 4 : ℝ) * (Real.log (k : ℝ) / 2) ^ (5 / 42 : ℝ)) /
      (c * (n : ℝ) ^ (1 / 4 : ℝ) * (Real.log n / 2) ^ (5 / 42 : ℝ)) =
      t ^ (1 / 4 : ℝ) * y ^ (5 / 42 : ℝ) := by
    have hk0 : (0 : ℝ) ≤ k := by positivity
    have hLk : 0 ≤ Real.log k := Real.log_nonneg hkpos'
    have e1 : (k : ℝ) ^ (1 / 4 : ℝ) / (n : ℝ) ^ (1 / 4 : ℝ) = t ^ (1 / 4 : ℝ) := by
      rw [ht, Real.div_rpow hk0 hn0.le]
    have e2 : (Real.log k / 2) ^ (5 / 42 : ℝ) / (Real.log n / 2) ^ (5 / 42 : ℝ) =
        y ^ (5 / 42 : ℝ) := by
      rw [hy, ← Real.div_rpow (by positivity) (by positivity)]
      congr 1; field_simp
    have hn1' : (n : ℝ) ^ (1 / 4 : ℝ) ≠ 0 := (Real.rpow_pos_of_pos hn0 _).ne'
    have hn2' : (Real.log n / 2) ^ (5 / 42 : ℝ) ≠ 0 :=
      (Real.rpow_pos_of_pos (by positivity) _).ne'
    rw [← e1, ← e2]
    field_simp
  rw [hratio]
  have hyb : y ^ (5 / 42 : ℝ) ≤ 2 := by
    have : y ^ (5 / 42 : ℝ) ≤ 2 ^ (5 / 42 : ℝ) :=
      Real.rpow_le_rpow (by linarith [hymem.1]) hymem.2 (by norm_num)
    have h2 : (2 : ℝ) ^ (5 / 42 : ℝ) ≤ 2 ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
    rw [Real.rpow_one] at h2
    linarith
  have hyn : 0 ≤ y ^ (5 / 42 : ℝ) := Real.rpow_nonneg (by linarith [hymem.1]) _
  have hub : u ^ (1 / 4 : ℝ) ≤ A + 1 := by
    have : u ^ (1 / 4 : ℝ) ≤ A ^ (1 / 4 : ℝ) :=
      Real.rpow_le_rpow (by linarith [hu.1]) hu.2 (by norm_num)
    have h3 : A ^ (1 / 4 : ℝ) ≤ max 1 A := by
      rcases le_total 1 A with h | h
      · calc A ^ (1 / 4 : ℝ) ≤ A ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le h (by norm_num)
          _ ≤ _ := by rw [Real.rpow_one]; exact le_max_right _ _
      · calc A ^ (1 / 4 : ℝ) ≤ 1 := Real.rpow_le_one hA.le h (by norm_num)
          _ ≤ _ := le_max_left _ _
    have h4 : max 1 A ≤ A + 1 := max_le (by linarith) (by linarith)
    linarith
  have hun0 : 0 ≤ u ^ (1 / 4 : ℝ) := Real.rpow_nonneg (by linarith [hu.1]) _
  have hA1 : 0 < A + 1 := by linarith
  calc |t ^ (1 / 4 : ℝ) * y ^ (5 / 42 : ℝ) - u ^ (1 / 4 : ℝ)|
      = |(t ^ (1 / 4 : ℝ) - u ^ (1 / 4 : ℝ)) * y ^ (5 / 42 : ℝ) +
          u ^ (1 / 4 : ℝ) * (y ^ (5 / 42 : ℝ) - 1)| := by ring_nf
    _ ≤ |(t ^ (1 / 4 : ℝ) - u ^ (1 / 4 : ℝ)) * y ^ (5 / 42 : ℝ)| +
          |u ^ (1 / 4 : ℝ) * (y ^ (5 / 42 : ℝ) - 1)| := abs_add_le _ _
    _ = |t ^ (1 / 4 : ℝ) - u ^ (1 / 4 : ℝ)| * y ^ (5 / 42 : ℝ) +
          u ^ (1 / 4 : ℝ) * |y ^ (5 / 42 : ℝ) - 1| := by
        rw [abs_mul, abs_mul, abs_of_nonneg hyn, abs_of_nonneg hun0]
    _ ≤ (ε / 8) * 2 + (A + 1) * (ε / (4 * (A + 1))) := by
        gcongr
    _ < ε := by
        have : (A + 1) * (ε / (4 * (A + 1))) = ε / 4 := by field_simp
        rw [this]; linarith

/-- Positivity of the tail from the tail equivalent. -/
theorem tail_pos_of_equivalent (cV : ℝ) (hcV : 0 < cV) {α : Type*} [MeasurableSpace α] (μ : ℕ → Measure α)
    [∀ n, IsFiniteMeasure (μ n)] (S : ℕ → Set α)
    (h : (fun n : ℕ => (μ n (S n)).toReal) ~[atTop]
      (fun n : ℕ => Real.sqrt (2 / (Real.pi * cV)) *
        (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt n)) :
    ∀ᶠ n : ℕ in atTop, 0 < μ n (S n) := by
  have hg : ∀ᶠ n : ℕ in atTop, 0 < Real.sqrt (2 / (Real.pi * cV)) *
        (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt n := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hl : 0 < Real.log n := Real.log_pos (by linarith)
    have : 0 < Real.sqrt (2 / (Real.pi * cV)) := Real.sqrt_pos.2 (by positivity)
    have : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 (by linarith)
    positivity
  filter_upwards [h.eventually_pos hg] with n hn
  exact (ENNReal.toReal_pos_iff.1 hn).1

private abbrev Space := EuclideanSpace ℝ (Fin 6)
private abbrev Cloud := FiniteMeasure Space

private lemma reciprocal_radius_close (r : ℝ → ℝ)
    (hr : ∀ a A : ℝ, 0 < a → a ≤ A → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
      ∀ u ∈ Set.Icc a A, |r ⌊u * n⌋₊ / r n - u ^ (1 / 4 : ℝ)| < ε)
    (B δ : ℝ) (hB : 0 ≤ B) (hδ : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ u ∈ Set.Icc 1 (B + 1),
      r n / r ⌊u * n⌋₊ ∈ Set.Icc 0 2 ∧
      (u ^ (1 / 4 : ℝ))⁻¹ ∈ Set.Icc 0 2 ∧
      |r n / r ⌊u * n⌋₊ - (u ^ (1 / 4 : ℝ))⁻¹| ≤ δ := by
  filter_upwards [hr 1 (B + 1) zero_lt_one (by linarith) (min (1 / 2) (δ / 2))
    (lt_min (by norm_num) (half_pos hδ))] with n hn
  intro u hu
  let x := r ⌊u * n⌋₊ / r n
  let y := u ^ (1 / 4 : ℝ)
  have hy : 1 ≤ y := Real.one_le_rpow hu.1 (by norm_num)
  have hxy := hn u hu
  change |x - y| < min (1 / 2) (δ / 2) at hxy
  have hx : 1 / 2 < x := by
    have h := (abs_lt.mp (hxy.trans_le (min_le_left _ _))).1
    linarith
  have hx0 : 0 < x := by linarith
  have hy0 : 0 < y := zero_lt_one.trans_le hy
  change _ ∈ Set.Icc 0 2 ∧ y⁻¹ ∈ Set.Icc 0 2 ∧ |r n / r ⌊u * n⌋₊ - y⁻¹| ≤ δ
  rw [← inv_div]
  change x⁻¹ ∈ Set.Icc 0 2 ∧ y⁻¹ ∈ Set.Icc 0 2 ∧ |x⁻¹ - y⁻¹| ≤ δ
  refine ⟨⟨inv_nonneg.mpr hx0.le, ?_⟩, ⟨inv_nonneg.mpr hy0.le, ?_⟩, ?_⟩
  · rw [inv_le_iff_one_le_mul₀ hx0]
    linarith
  · rw [inv_le_iff_one_le_mul₀ hy0]
    linarith
  · rw [inv_sub_inv hx0.ne' hy0.ne', abs_div, abs_of_pos (mul_pos hx0 hy0),
      div_le_iff₀ (mul_pos hx0 hy0), abs_sub_comm]
    refine (hxy.trans_le (min_le_right _ _)).le.trans ?_
    have hprod : (1 / 2 : ℝ) ≤ x * y := hx.le.trans (le_mul_of_one_le_right hx0.le hy)
    nlinarith [mul_le_mul_of_nonneg_left hprod hδ.le]

private lemma mix_cancel {u : ℝ} (hu : 1 ≤ u) (m : ProbabilityMeasure Space) :
    let q := u ^ (1 / 4 : ℝ)
    let ν : Cloud := u.toNNReal • m.toFiniteMeasure.map (fun x => q • x)
    (ν.mass : ℝ) = u ∧ dil q⁻¹ ν = m.toFiniteMeasure := by
  intro q ν
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  have hq : 0 < q := Real.rpow_pos_of_pos hu0 _
  have hm : ν.mass = u.toNNReal := by
    change (u.toNNReal • m.toFiniteMeasure.map (fun x => q • x)).mass = _
    rw [mass_smul_eq, mass_map_eq (by fun_prop), ProbabilityMeasure.mass_toFiniteMeasure, mul_one]
  have hm' : (ν.mass : ℝ) = u := by rw [hm, Real.coe_toNNReal _ hu0.le]
  refine ⟨hm', ?_⟩
  have hm1 : 1 ≤ ν.mass := by exact_mod_cast (hm'.symm ▸ hu)
  rw [dil_of_one_le_mass _ hm1, hm]
  change u.toNNReal⁻¹ •
    (u.toNNReal • m.toFiniteMeasure.map (fun x => q • x)).map (fun x => q⁻¹ • x) = _
  have hmap : Measurable (fun x : Space => q⁻¹ • x) := by fun_prop
  rw [FiniteMeasure.map_smul _ hmap.aemeasurable, smul_smul, inv_mul_cancel₀
    (Real.toNNReal_pos.mpr hu0).ne', one_smul]
  apply FiniteMeasure.toMeasure_injective
  simp only [FiniteMeasure.toMeasure_map]
  rw [Measure.map_map hmap (by fun_prop)]
  have he : (fun x : Space => q⁻¹ • x) ∘ (fun x : Space => q • x) = id := by
    funext x
    simp [smul_smul, hq.ne']
  rw [he, Measure.map_id]

private lemma density_weight_integral_pos :
    0 < ∫ u in Set.Ioi (1 : ℝ), (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ := by
  have he' (u : ℝ) (hu : u ∈ Set.Ioi (1 : ℝ)) :
      (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ =
        (Real.sqrt (2 * Real.pi))⁻¹ * u ^ (-(3 / 2) : ℝ) := by
    rw [mul_inv, Real.rpow_neg (zero_le_one.trans hu.le)]
  rw [setIntegral_congr_fun measurableSet_Ioi he', integral_const_mul,
    integral_Ioi_rpow_of_lt (by norm_num) zero_lt_one, Real.one_rpow]
  positivity

private lemma scaled_push_integral {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
    (μ : Measure Ω) (S : Set Ω) {f : Ω → X} (hf : Measurable f)
    (k : ℝ) (hk : 0 ≤ k) {g : X → ℝ} (hg : Measurable g) :
    (∫ x, g x ∂ENNReal.ofReal k • (μ.restrict S).map f) = k * ∫ ω in S, g (f ω) ∂μ := by
  rw [integral_smul_measure, ENNReal.toReal_ofReal hk,
    integral_map hf.aemeasurable hg.aestronglyMeasurable, smul_eq_mul]

end Auxiliary801

/-- The locally uniform radius ratio uses the actual integer mass. -/
theorem critical_cluster_conditionally_converges_to_ise_of_inputs
    (h_zero_critical_window_integral_limit :
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
        ∀ cG cV cS : ℝ, 0 < cG → 0 < cV → 0 < cS →
        ((fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
          (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β)))) →
        ((fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
          (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2))) →
        ((fun β : ℝ≥0 =>
            Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)) ~[𝓝[<] βc]
          (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
            |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ))) →
        ∀ P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6))), IsISELaw P →
        ∀ b : ℕ → ℝ≥0, (∀ n, b n ≤ βc) →
        Tendsto (fun n : ℕ => (n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV) atTop (𝓝 0) →
        ∀ s > (0 : ℝ), ∀ F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ,
          let r : ℝ → ℝ := fun x =>
            (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * (Real.log x / 2) ^ (5 / 42 : ℝ)
          let η : ℝ → ℝ := fun x => (Real.log x / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * x)
          let emp : ℝ → ℝ → (S : Set (Fin 6 → ℤ)) → S.Finite →
              FiniteMeasure (EuclideanSpace ℝ (Fin 6)) := fun c a S hS =>
            (c⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
              show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
                ⟨Measure.dirac (a⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
                FiniteMeasure (EuclideanSpace ℝ (Fin 6)))
          let densityTest := fun u : ℝ =>
            (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹ *
              ∫ m, F (u.toNNReal • (m.toFiniteMeasure.map fun x => u ^ (1 / 4 : ℝ) • x)) ∂P
          IntegrableOn densityTest (Set.Ioi s) ∧
          Tendsto (fun n : ℕ => (η n)⁻¹ *
            ∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ (cluster ω 0).ncard},
              (if h : (cluster ω 0).Finite then F (emp n (r n) (cluster ω 0) h) else 0)
              ∂percolationMeasure L (b n)) atTop (𝓝 (∫ u in Set.Ioi s, densityTest u)))
    (h_critical_cluster_size_tail_equivalent :
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
        ∀ cG cV : ℝ, 0 < cG → 0 < cV →
        ((fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
          (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β)))) →
        ((fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
          (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2))) →
        (fun n : ℕ =>
          (percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}).toReal)
          ~[atTop] (fun n => Real.sqrt (2 / (Real.pi * cV)) *
            (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt n))
    (h_critical_truncated_cluster_mean_and_tail_upper_bounds :
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
        ∃ C > (0 : ℝ), ∃ m₀ : ℕ, 2 ≤ m₀ ∧ ∀ m ≥ m₀,
          let ell := (Real.log m / 2) ^ (2 / 7 : ℝ)
          (∫ ω, ((min (cluster ω 0).encard (m : ℕ∞)).toNat : ℝ)
              ∂percolationMeasure L βc) ≤ C * Real.sqrt m * ell ∧
          percolationMeasure L βc {ω | (m : ℕ∞) ≤ (cluster ω 0).encard} ≤
            ENNReal.ofReal (C * ell / Real.sqrt m)) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ βc : ℝ≥0, criticalIntensity L = βc → 0 < βc →
      ∀ cG cV cS : ℝ, 0 < cG → 0 < cV → 0 < cS →
      ((fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β)))) →
      ((fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
        (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2))) →
      ((fun β : ℝ≥0 =>
          Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)) ~[𝓝[<] βc]
        (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
          |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ))) →
      ∀ P : Measure (ProbabilityMeasure (EuclideanSpace ℝ (Fin 6))), IsISELaw P →
        let r : ℝ → ℝ := fun x =>
          (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * (Real.log x / 2) ^ (5 / 42 : ℝ)
        let emp : ℝ → ℝ → (S : Set (Fin 6 → ℤ)) → S.Finite →
            FiniteMeasure (EuclideanSpace ℝ (Fin 6)) := fun c a S hS =>
          (c⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
            show FiniteMeasure (EuclideanSpace ℝ (Fin 6)) from
              ⟨Measure.dirac (a⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
              FiniteMeasure (EuclideanSpace ℝ (Fin 6)))
        (∀ a A : ℝ, 0 < a → a ≤ A → ∀ ε > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
          ∀ u ∈ Set.Icc a A, |r ⌊u * n⌋₊ / r n - u ^ (1 / 4 : ℝ)| < ε) ∧
        (∀ᶠ n : ℕ in atTop, 0 <
          percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}) ∧
        ∀ F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ,
          Tendsto (fun n : ℕ =>
            (∫ ω in {ω | (cluster ω 0).Finite ∧ n ≤ (cluster ω 0).ncard},
              (if h : (cluster ω 0).Finite then
                F (emp (cluster ω 0).ncard (r (cluster ω 0).ncard) (cluster ω 0) h) else 0)
              ∂percolationMeasure L βc) /
              (percolationMeasure L βc {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}).toReal)
            atTop (𝓝 (∫ m, F m.toFiniteMeasure ∂P)) := by
  obtain ⟨Lw, hw⟩ := h_zero_critical_window_integral_limit
  obtain ⟨Lt, ht⟩ := h_critical_cluster_size_tail_equivalent
  obtain ⟨Lb, hb⟩ := critical_origin_cluster_is_almost_surely_finite_of_inputs
    h_critical_truncated_cluster_mean_and_tail_upper_bounds
  refine ⟨max Lw (max Lt Lb), ?_⟩
  intro L hL βc hβ hβpos cG cV cS hcG hcV hcS hG hV hS P hP r emp
  have hLw := (le_max_left Lw (max Lt Lb)).trans hL
  have hLt := ((le_max_left Lt Lb).trans (le_max_right Lw (max Lt Lb))).trans hL
  have hLb := ((le_max_right Lt Lb).trans (le_max_right Lw (max Lt Lb))).trans hL
  have hconstant : 0 < (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) :=
    Real.rpow_pos_of_pos (div_pos hcS (Real.sqrt_pos.2 hcV)) _
  have hrad (k : ℕ) (hk : 2 ≤ k) : 0 < r k := by
    have hk' : (2 : ℝ) ≤ k := by exact_mod_cast hk
    have hlog : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    dsimp [r]
    positivity
  have hratio : ∀ a A : ℝ, 0 < a → a ≤ A → ∀ ε > (0 : ℝ),
      ∀ᶠ n : ℕ in atTop, ∀ u ∈ Set.Icc a A, |r ⌊u * n⌋₊ / r n - u ^ (1 / 4 : ℝ)| < ε := by
    intro a A ha haA ε hε
    exact Auxiliary801.radius_ratio_locally_uniform _ hconstant.ne' a A ha haA ε hε
  let μ := percolationMeasure L βc
  let S : ℕ → Set (Bond → Bool) :=
    fun n => {ω | (cluster ω 0).Finite ∧ n ≤ (cluster ω 0).ncard}
  let T : ℕ → Set (Bond → Bool) := fun n => {ω | (n : ℕ∞) ≤ (cluster ω 0).encard}
  have htail := ht L hLt βc hβ hβpos cG cV hcG hcV hG hV
  refine ⟨hratio, Auxiliary801.tail_pos_of_equivalent cV hcV (fun _ => μ) T htail, ?_⟩
  obtain ⟨βc', hβ', _, hnull⟩ := hb L hLb
  have hβeq : βc' = βc := ENNReal.coe_injective (hβ'.symm.trans hβ)
  subst βc'
  have hfinite : ∀ᵐ ω ∂μ, (cluster ω 0).Finite := by
    rw [ae_iff]
    simpa only [← Set.encard_ne_top_iff, ne_eq, not_not] using hnull
  have hST (n : ℕ) : μ (S n) = μ (T n) := by
    apply measure_congr
    filter_upwards [hfinite] with ω hω
    change ((cluster ω 0).Finite ∧ n ≤ (cluster ω 0).ncard) ↔
      (n : ℕ∞) ≤ (cluster ω 0).encard
    rw [hω.encard_eq_coe_toFinset_card, Set.ncard_eq_toFinset_card _ hω]
    simp [hω]
  let η : ℕ → ℝ := fun n => (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * n)
  have hη (n : ℕ) : 0 ≤ η n := by
    have hlog := Real.log_natCast_nonneg n
    dsimp [η]
    positivity
  have hηpos (n : ℕ) (hn : 2 ≤ n) : 0 < η n := by
    have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by linarith)
    dsimp [η]
    positivity
  have : IsProbabilityMeasure P := hP.1
  let Φ : ℕ → (Bond → Bool) → Auxiliary801.Cloud := fun n ω =>
    if h : (cluster ω 0).Finite then emp n (r n) (cluster ω 0) h else 0
  have hΦ (n : ℕ) : Measurable (Φ n) := Auxiliary801.measurable_dite_cluster _ _
  let ν : ℕ → Measure Auxiliary801.Cloud :=
    fun n => ENNReal.ofReal (η n)⁻¹ • (μ.restrict (S n)).map (Φ n)
  have (n : ℕ) : IsFiniteMeasure (ν n) := by
    have : IsFiniteMeasure ((μ.restrict (S n)).map (Φ n)) :=
      (μ.restrict (S n)).isFiniteMeasure_map (Φ n)
    exact ((μ.restrict (S n)).map (Φ n)).smul_finite ENNReal.ofReal_ne_top
  let Ψ : ℝ → ProbabilityMeasure Auxiliary801.Space → Auxiliary801.Cloud := fun u m =>
    u.toNNReal • m.toFiniteMeasure.map (fun x => u ^ (1 / 4 : ℝ) • x)
  let w : ℝ → ℝ := fun u => (Real.sqrt (2 * Real.pi) * u ^ (3 / 2 : ℝ))⁻¹
  let density : (Auxiliary801.Cloud →ᵇ ℝ) → ℝ → ℝ :=
    fun F u => w u * ∫ m, F (Ψ u m) ∂P
  let Λ : (Auxiliary801.Cloud →ᵇ ℝ) → ℝ := fun F => ∫ u in Set.Ioi 1, density F u
  have hΨ (u : ℝ) : Continuous (Ψ u) := by
    have hmap : Continuous (fun x : Auxiliary801.Space => u ^ (1 / 4 : ℝ) • x) := by fun_prop
    exact (continuous_const (y := u.toNNReal)).smul ((FiniteMeasure.continuous_map hmap).comp
      ProbabilityMeasure.toFiniteMeasure_continuous)
  have hWindow (F : Auxiliary801.Cloud →ᵇ ℝ) :=
    hw L hLw βc hβ hβpos cG cV cS hcG hcV hcS hG hV hS P hP (fun _ => βc) (fun _ => le_rfl)
      (by simpa only [sub_self, zero_pow (by decide : 2 ≠ 0), mul_zero, zero_mul, zero_div]
        using (tendsto_const_nhds : Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 0)))
      1 zero_lt_one F
  have hIntegrable (F : Auxiliary801.Cloud →ᵇ ℝ) : IntegrableOn (density F) (Set.Ioi 1) := (hWindow F).1
  have hWindowLimit (F : Auxiliary801.Cloud →ᵇ ℝ) : Tendsto
      (fun n => (η n)⁻¹ * ∫ ω in S n, F (Φ n ω) ∂μ) atTop (𝓝 (Λ F)) := by
    refine ((hWindow F).2).congr fun n => ?_
    have hset : {ω | (cluster ω 0).Finite ∧ (1 : ℝ) * n ≤ (cluster ω 0).ncard} = S n := by
      ext ω
      simp [S]
    rw [hset]
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae (s := S n) hfinite] with ω h
    simp only [Φ, h, dite_true, emp, r]
  have hΛ (F : Auxiliary801.Cloud →ᵇ ℝ) :
      Tendsto (fun n => ∫ x, F x ∂ν n) atTop (𝓝 (Λ F)) :=
    (hWindowLimit F).congr fun n =>
      (Auxiliary801.scaled_push_integral μ (S n) (hΦ n) _ (inv_nonneg.mpr (hη n)) F.continuous.measurable).symm
  have hdensityOne : density (1 : Auxiliary801.Cloud →ᵇ ℝ) = w := by
    funext u
    simp [density]
  have hwInt : IntegrableOn w (Set.Ioi 1) := hdensityOne ▸ hIntegrable 1
  have hWpos : 0 < ∫ u in Set.Ioi (1 : ℝ), w u := Auxiliary801.density_weight_integral_pos
  have hΛ0 (H : ℕ → Auxiliary801.Cloud →ᵇ ℝ) (C : ℝ)
      (hC : ∀ k m, |H k m| ≤ C) (hlim : ∀ m, Tendsto (fun k => H k m) atTop (𝓝 0)) :
      Tendsto (fun k => Λ (H k)) atTop (𝓝 0) := by
    exact Auxiliary801.lim_dens_zero P Ψ hΨ w hwInt (fun u hu => by
      have hu' : 0 < u := zero_lt_one.trans hu
      dsimp [w]
      positivity) density (fun _ _ => rfl) hIntegrable H C hC hlim
  have hDen : Tendsto (fun n => (η n)⁻¹ * (μ (T n)).toReal)
      atTop (𝓝 (∫ u in Set.Ioi (1 : ℝ), w u)) := by
    have h := hWindowLimit (1 : Auxiliary801.Cloud →ᵇ ℝ)
    change Tendsto _ _ (𝓝 (∫ u in Set.Ioi 1, density 1 u)) at h
    rw [hdensityOne] at h
    refine h.congr fun n => ?_
    change (η n)⁻¹ * (∫ _ in S n, (1 : ℝ) ∂μ) = _
    rw [setIntegral_const, smul_eq_mul, mul_one, measureReal_def, hST]
  intro F
  let m : Auxiliary801.Cloud → ℝ := fun x => (x.mass : ℝ)
  have hm : Continuous m := NNReal.continuous_coe.comp FiniteMeasure.continuous_mass
  let u : Auxiliary801.Cloud → ℝ := fun x => max 1 (m x)
  have hu : Continuous u := continuous_const.max hm
  let τ : Auxiliary801.Cloud → ℝ := fun x => (u x ^ (1 / 4 : ℝ))⁻¹
  let t : ℕ → Auxiliary801.Cloud → ℝ := fun n x => r n / r ⌊u x * n⌋₊
  have hτ : Continuous τ := (hu.rpow_const (fun _ => Or.inr (by norm_num))).inv₀
    fun x => (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left 1 (m x))) _).ne'
  have hD : Continuous fun p : ℝ × Auxiliary801.Cloud => Auxiliary801.dil p.1 p.2 := Auxiliary801.continuous_dil
  have hGcont : Continuous (fun x => F (Auxiliary801.dil (τ x) x)) :=
    F.continuous.comp (hD.comp (hτ.prodMk continuous_id))
  let G : Auxiliary801.Cloud →ᵇ ℝ := BoundedContinuousFunction.ofNormedAddCommGroup
    _ hGcont ‖F‖ (fun x => F.norm_coe_le_norm (Auxiliary801.dil (τ x) x))
  have htmeas (n : ℕ) : Measurable (t n) := by
    change Measurable (fun x => r n / r (Nat.floor (u x * n) : ℝ))
    have hk : Measurable (fun x => Nat.floor (u x * n)) :=
      Nat.measurable_floor.comp (hu.measurable.mul_const _)
    exact measurable_const.div
      ((Measurable.of_discrete : Measurable (fun k : ℕ => r k)).comp hk)
  have htest (n : ℕ) : Measurable (fun x => F (Auxiliary801.dil (t n x) x)) :=
    F.continuous.measurable.comp (hD.measurable.comp ((htmeas n).prodMk measurable_id))
  have hGlimit := Auxiliary801.core ν Λ hΛ hΛ0 Auxiliary801.dil hD m hm F τ G (fun _ => rfl) t htest
    (fun B δ hB hδ _ => eventually_atTop.1 (by
      filter_upwards [Auxiliary801.reciprocal_radius_close r hratio B δ hB hδ] with n hn
      intro x hx
      exact hn (u x) ⟨le_max_left _ _, max_le (by linarith) hx⟩))
  have hΛG : Λ G = (∫ u in Set.Ioi (1 : ℝ), w u) * (∫ p, F p.toFiniteMeasure ∂P) := by
    change (∫ v in Set.Ioi 1, density G v) = _
    rw [← integral_mul_const]
    apply setIntegral_congr_fun measurableSet_Ioi
    intro v hv
    have hv' : 1 ≤ v := hv.le
    have hmix (p : ProbabilityMeasure Auxiliary801.Space) :
        Auxiliary801.dil (τ (Ψ v p)) (Ψ v p) = p.toFiniteMeasure := by
      obtain ⟨hmixMass, hmixDil⟩ := Auxiliary801.mix_cancel hv' p
      change (m (Ψ v p) = v) at hmixMass
      simpa only [τ, u, hmixMass, max_eq_right hv'] using hmixDil
    change w v * (∫ p, F (Auxiliary801.dil (τ (Ψ v p)) (Ψ v p)) ∂P) = _
    simp only [hmix]
  rw [hΛG] at hGlimit
  have hNum : Tendsto (fun n : ℕ => (η n)⁻¹ *
      ∫ ω in S n, (if h : (cluster ω 0).Finite then
        F (emp (cluster ω 0).ncard (r (cluster ω 0).ncard) (cluster ω 0) h) else 0) ∂μ)
    atTop (𝓝 ((∫ u in Set.Ioi (1 : ℝ), w u) * (∫ p, F p.toFiniteMeasure ∂P))) := by
    refine hGlimit.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    rw [Auxiliary801.scaled_push_integral μ (S n) (hΦ n) _ (inv_nonneg.mpr (hη n)) (htest n)]
    congr 1
    refine setIntegral_congr_fun ?_ ?_
    · have hsize : Measurable (fun ω : Bond → Bool => (cluster ω 0).ncard) := by
        exact Measurable.of_discrete.comp
          ((measurable_encard.comp (Bridge.measurable_cluster 0)) :
            Measurable (fun ω : Bond → Bool => (cluster ω 0).encard))
      exact Auxiliary801.measurableSet_cluster_finite.inter (measurableSet_le measurable_const hsize)
    intro ω hω
    obtain ⟨hf, hk⟩ := hω
    let k := (cluster ω 0).ncard
    have hn0 : (0 : ℝ) < n := by exact_mod_cast (zero_lt_two.trans_le hn)
    have hnk : (n : ℝ) ≤ k := by exact_mod_cast hk
    have hcard : (hf.toFinset.card : ℝ) = k := by
      rw [← Set.ncard_eq_toFinset_card _ hf]
    have hmass : m (emp n (r n) (cluster ω 0) hf) = (k : ℝ) / n := by
      dsimp only [m, emp]
      rw [Auxiliary801.mass_smul_eq, Auxiliary801.mass_cloud, NNReal.coe_mul, NNReal.coe_natCast,
        hcard, Real.coe_toNNReal _ (inv_nonneg.mpr hn0.le), div_eq_inv_mul]
    have hfloor : ⌊u (emp n (r n) (cluster ω 0) hf) * (n : ℝ)⌋₊ = k := by
      dsimp only [u]
      rw [hmass, max_eq_right ((le_div_iff₀ hn0).2 (by simpa)), div_mul_cancel₀ _ hn0.ne',
        Nat.floor_natCast]
    simp only [Φ, hf, dite_true, t, hfloor]
    exact congrArg (fun x => F x) (Auxiliary801.emp_dil n k (r n) (r k) hn0 hnk (hrad n hn).ne'
      (hrad k (hn.trans hk)).ne' (cluster ω 0) hf hcard).symm
  have hQuot := hNum.div hDen hWpos.ne'
  rw [mul_div_cancel_left₀ _ hWpos.ne'] at hQuot
  refine hQuot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact mul_div_mul_left _ _ (inv_ne_zero (hηpos n hn).ne')

end Z6
