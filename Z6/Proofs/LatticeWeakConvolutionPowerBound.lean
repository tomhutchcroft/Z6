module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
import Z6.External.YoungConvolution
import Z6.External.WeakLp

/-! # Weak convolution power bound on the lattice -/

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

namespace Auxiliary220

variable {G : Type*} [MeasurableSpace G] [MeasurableSingletonClass G] [Countable G]
  [AddCommGroup G] 

/-- The convolution for the measure `a • count` is `a` times the series. -/
lemma convolution_eq_tsum {a : ℝ} (ha : 0 ≤ a) (f g : G → ℝ) (x : G) :
    convolution f g (ContinuousLinearMap.mul ℝ ℝ) (ENNReal.ofReal a • Measure.count) x =
      a * ∑' y, f y * g (x - y) := by
  rw [convolution_def, integral_smul_measure, ENNReal.toReal_ofReal ha, smul_eq_mul]
  congr 1
  simp only [ContinuousLinearMap.mul_apply']
  by_cases hs : Integrable (fun y => f y * g (x - y)) Measure.count
  · rw [integral_countable hs]
    simp
  · rw [integral_undef hs, tsum_eq_zero_of_not_summable]
    rw [integrable_count_iff] at hs
    intro hsum
    exact hs hsum.norm

/-- Young's inequality for the measure `a • count` (constant one). -/
lemma young_m {a : ℝ} (ha : 0 < a) {p q r : ℝ≥0∞} (hp : 1 ≤ p) (hq : 1 ≤ q) (hr : 1 ≤ r)
    (h : 1 + r⁻¹ = p⁻¹ + q⁻¹) (f g : G → ℝ) :
    eLpNorm (fun x => convolution f g (ContinuousLinearMap.mul ℝ ℝ)
        (ENNReal.ofReal a • Measure.count) x) r (ENNReal.ofReal a • Measure.count) ≤
      eLpNorm f p (ENNReal.ofReal a • Measure.count) *
        eLpNorm g q (ENNReal.ofReal a • Measure.count) := by
  have hc0 : ENNReal.ofReal a ≠ 0 := by simpa using ha
  have hp0 : p ≠ 0 := (zero_lt_one.trans_le hp).ne'
  have hq0 : q ≠ 0 := (zero_lt_one.trans_le hq).ne'
  have hr0 : r ≠ 0 := (zero_lt_one.trans_le hr).ne'
  have hreal : 1 + (r⁻¹).toReal = (p⁻¹).toReal + (q⁻¹).toReal := by
    have := congrArg ENNReal.toReal h
    rwa [ENNReal.toReal_add ENNReal.one_ne_top (ENNReal.inv_ne_top.2 hr0),
      ENNReal.toReal_add (ENNReal.inv_ne_top.2 hp0) (ENNReal.inv_ne_top.2 hq0),
      ENNReal.toReal_one] at this
  have hfun : (fun x => convolution f g (ContinuousLinearMap.mul ℝ ℝ)
        (ENNReal.ofReal a • Measure.count) x) = a • fun x => ∑' y, f y * g (x - y) := by
    funext x
    rw [convolution_eq_tsum ha.le]
    rfl
  have hy := Z6.eLpNorm_convolution_le hp hq hr h f g
  rw [hfun, eLpNorm_const_smul, eLpNorm_smul_measure_of_ne_zero hc0,
    eLpNorm_smul_measure_of_ne_zero hc0, eLpNorm_smul_measure_of_ne_zero hc0]
  simp only [one_div, smul_eq_mul]
  have hnorm : ‖a‖ₑ = ENNReal.ofReal a := by
    rw [Real.eNorm_eq_ofReal_abs, abs_of_pos ha]
  have hexp : ENNReal.ofReal a * ENNReal.ofReal a ^ (r⁻¹).toReal =
      ENNReal.ofReal a ^ (p⁻¹).toReal * ENNReal.ofReal a ^ (q⁻¹).toReal := by
    rw [← ENNReal.rpow_add _ _ hc0 ENNReal.ofReal_ne_top, ← hreal, ENNReal.rpow_add _ _ hc0
      ENNReal.ofReal_ne_top, ENNReal.rpow_one]
  calc ‖a‖ₑ * (ENNReal.ofReal a ^ (r⁻¹).toReal *
        eLpNorm (fun x => ∑' y, f y * g (x - y)) r Measure.count)
      ≤ ‖a‖ₑ * (ENNReal.ofReal a ^ (r⁻¹).toReal *
        (eLpNorm f p Measure.count * eLpNorm g q Measure.count)) := by gcongr
    _ = (ENNReal.ofReal a * ENNReal.ofReal a ^ (r⁻¹).toReal) *
        (eLpNorm f p Measure.count * eLpNorm g q Measure.count) := by rw [hnorm]; ring
    _ = _ := by rw [hexp]; ring

section LayerCake

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

/-- Markov: the measure of the set where t is below the absolute value is at most M over t. -/
lemma meas_lt_le_markov {f : X → ℝ} (hf : Measurable f) (hM : eLpNorm f 1 m ≠ ⊤) {t : ℝ}
    (ht : 0 < t) :
    m {x | t < |f x|} ≤ ENNReal.ofReal ((eLpNorm f 1 m).toReal / t) := by
  have h1 := mul_meas_ge_le_lintegral₀ (μ := m) (f := fun x => ‖f x‖ₑ) (by fun_prop)
    (ENNReal.ofReal t)
  have h2 : ENNReal.ofReal t * m {x | t < |f x|} ≤ eLpNorm f 1 m := by
    rw [eLpNorm_one_eq_lintegral_eNorm hf.aestronglyMeasurable]
    refine le_trans ?_ h1
    gcongr
    rename_i x
    intro hx
    rw [Real.eNorm_eq_ofReal_abs]
    exact ENNReal.ofReal_le_ofReal hx.le
  rw [ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_toReal hM,
    ENNReal.le_div_iff_mul_le (Or.inl (by simpa using ht)) (Or.inl ENNReal.ofReal_ne_top),
    mul_comm]
  exact h2

lemma lintegral_head {M0 s : ℝ} (hs : 0 < s) (hM0 : 0 ≤ M0) :
    ∫⁻ t in Set.Ioc (0 : ℝ) s, ENNReal.ofReal (M0 * t ^ (-2 / 3 : ℝ)) =
      ENNReal.ofReal (M0 * (3 * s ^ (1 / 3 : ℝ))) := by
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-2 / 3 : ℝ)) (Set.Ioc 0 s) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul M0)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
      have := ht.1
      simp only [Pi.zero_apply]
      positivity)]
  congr 1
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hs.le, integral_rpow (Or.inl (by norm_num))]
  rw [Real.zero_rpow (by norm_num)]
  congr 1
  norm_num
  ring

lemma lintegral_tail {k s : ℝ} (hs : 0 < s) (hk : 0 ≤ k) :
    ∫⁻ t in Set.Ioi s, ENNReal.ofReal (k * t ^ (-7 / 6 : ℝ)) =
      ENNReal.ofReal (k * (6 * s ^ (-1 / 6 : ℝ))) := by
  have hint : MeasureTheory.IntegrableOn (fun t : ℝ => t ^ (-7 / 6 : ℝ)) (Set.Ioi s) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) hs
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul k)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
      have : 0 < t := hs.trans ht
      simp only [Pi.zero_apply]
      positivity)]
  congr 1
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) hs]
  congr 1
  norm_num
  ring

lemma lintegral_rpow_le {f : X → ℝ} (hf : Measurable f) (hM : eLpNorm f 1 m ≠ ⊤)
    (hK : weakK m (3 / 2) f ≠ ⊤) {σ : ℝ} (hσ : 0 < σ) :
    ∫⁻ x, ENNReal.ofReal (|f x| ^ (4 / 3 : ℝ)) ∂m ≤
      ENNReal.ofReal (4 * (eLpNorm f 1 m).toReal * σ ^ 2 +
        8 * (weakK m (3 / 2) f).toReal ^ (3 / 2 : ℝ) / σ) := by
  set M0 := (eLpNorm f 1 m).toReal with hM0
  set k := (weakK m (3 / 2) f).toReal with hk
  have hM0n : 0 ≤ M0 := ENNReal.toReal_nonneg
  have hkn : 0 ≤ k := ENNReal.toReal_nonneg
  have hs : 0 < σ ^ 6 := by positivity
  set s := σ ^ 6 with hs_def
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul m (Filter.Eventually.of_forall fun x => abs_nonneg _)
    hf.abs.aemeasurable (by norm_num : (0 : ℝ) < 4 / 3)]
  have hφ1 : ∀ t ∈ Set.Ioc (0 : ℝ) s, m {x | t < |f x|} * ENNReal.ofReal (t ^ (4 / 3 - 1 : ℝ))
      ≤ ENNReal.ofReal (M0 * t ^ (-2 / 3 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    calc _ ≤ ENNReal.ofReal (M0 / t) * ENNReal.ofReal (t ^ (4 / 3 - 1 : ℝ)) := by
          gcongr
          exact meas_lt_le_markov hf hM ht0
      _ = ENNReal.ofReal (M0 / t * t ^ (4 / 3 - 1 : ℝ)) := by
          rw [ENNReal.ofReal_mul (by positivity)]
      _ = _ := by
          congr 1
          have e : t ^ (-2 / 3 : ℝ) = t ^ (4 / 3 - 1 : ℝ) / t := by
            rw [← Real.rpow_sub_one ht0.ne']
            norm_num
          rw [e]
          field_simp
  have hφ2 : ∀ t ∈ Set.Ioi s, m {x | t < |f x|} * ENNReal.ofReal (t ^ (4 / 3 - 1 : ℝ))
      ≤ ENNReal.ofReal (k ^ (3 / 2 : ℝ) * t ^ (-7 / 6 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := hs.trans ht
    calc _ ≤ ENNReal.ofReal (k ^ (3 / 2 : ℝ) * t ^ (-(3 / 2) : ℝ)) *
          ENNReal.ofReal (t ^ (4 / 3 - 1 : ℝ)) := by
          gcongr
          exact Auxiliary24.meas_lt_le_of_weakK (by norm_num) hK ht0
      _ = ENNReal.ofReal (k ^ (3 / 2 : ℝ) * t ^ (-(3 / 2) : ℝ) * t ^ (4 / 3 - 1 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = _ := by
          congr 1
          rw [mul_assoc, ← Real.rpow_add ht0]
          norm_num
  have h13 : s ^ (1 / 3 : ℝ) = σ ^ 2 := by
    rw [hs_def, ← Real.rpow_natCast σ 6, ← Real.rpow_mul hσ.le]
    norm_num
  have h16 : s ^ (-1 / 6 : ℝ) = σ⁻¹ := by
    rw [hs_def, ← Real.rpow_natCast σ 6, ← Real.rpow_mul hσ.le, ← Real.rpow_neg_one]
    norm_num
  calc ENNReal.ofReal (4 / 3) * ∫⁻ t in Set.Ioi (0 : ℝ),
        m {x | t < |f x|} * ENNReal.ofReal (t ^ (4 / 3 - 1 : ℝ))
      ≤ ENNReal.ofReal (4 / 3) * ((∫⁻ t in Set.Ioc (0 : ℝ) s,
        ENNReal.ofReal (M0 * t ^ (-2 / 3 : ℝ))) +
        ∫⁻ t in Set.Ioi s, ENNReal.ofReal (k ^ (3 / 2 : ℝ) * t ^ (-7 / 6 : ℝ))) := by
        gcongr
        calc _ ≤ (∫⁻ t in Set.Ioc (0 : ℝ) s, m {x | t < |f x|} *
              ENNReal.ofReal (t ^ (4 / 3 - 1 : ℝ))) +
              ∫⁻ t in Set.Ioi s, m {x | t < |f x|} * ENNReal.ofReal (t ^ (4 / 3 - 1 : ℝ)) := by
              rw [← Set.Ioc_union_Ioi_eq_Ioi hs.le]
              exact lintegral_union_le _ _ _
          _ ≤ _ := add_le_add (setLIntegral_mono' measurableSet_Ioc hφ1)
              (setLIntegral_mono' measurableSet_Ioi hφ2)
    _ = ENNReal.ofReal (4 / 3) * (ENNReal.ofReal (M0 * (3 * s ^ (1 / 3 : ℝ))) +
        ENNReal.ofReal (k ^ (3 / 2 : ℝ) * (6 * s ^ (-1 / 6 : ℝ)))) := by
        rw [lintegral_head hs hM0n, lintegral_tail hs (by positivity)]
    _ = ENNReal.ofReal (4 * M0 * σ ^ 2 + 8 * k ^ (3 / 2 : ℝ) / σ) := by
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by norm_num), h13, h16]
        congr 1
        field_simp
        ring

lemma ae_zero_of_weakK_eq_zero {f : X → ℝ} (hK : weakK m (3 / 2) f = 0) : f =ᵐ[m] 0 := by
  have hn : ∀ n : ℕ, m {x | 1 / ((n : ℝ) + 1) < |f x|} = 0 := by
    intro n
    have h1 := Auxiliary24.le_weakK (m := m) (p := (3 / 2 : ℝ)) (f := f)
      (h := 1 / ((n : ℝ) + 1)) (by positivity)
    rw [hK, nonpos_iff_eq_zero, mul_eq_zero] at h1
    rcases h1 with h1 | h1
    · exfalso
      have : 0 < 1 / ((n : ℝ) + 1) := by positivity
      rw [ENNReal.ofReal_eq_zero] at h1
      linarith
    · rwa [ENNReal.rpow_eq_zero_iff_of_pos (by norm_num)] at h1
  have hae : ∀ᵐ x ∂m, ∀ n : ℕ, ¬ (1 / ((n : ℝ) + 1) < |f x|) := by
    rw [ae_all_iff]
    intro n
    exact measure_eq_zero_iff_ae_notMem.1 (hn n)
  filter_upwards [hae] with x hx
  by_contra hne
  obtain ⟨n, hn'⟩ := exists_nat_one_div_lt (abs_pos.2 hne)
  exact hx n hn'

lemma eLpNorm_four_thirds_pow_le {f : X → ℝ} (hf : Measurable f) (hM : eLpNorm f 1 m ≠ ⊤)
    (hK : weakK m (3 / 2) f ≠ ⊤) :
    eLpNorm f (ENNReal.ofReal (4 / 3)) m ^ 4 ≤
      ENNReal.ofReal 1728 * eLpNorm f 1 m * weakK m (3 / 2) f ^ 3 := by
  have hp0 : ENNReal.ofReal (4 / 3) ≠ 0 := by simp
  have hpt : ENNReal.ofReal (4 / 3) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hN4 : eLpNorm f (ENNReal.ofReal (4 / 3)) m ^ 4 =
      (∫⁻ x, ENNReal.ofReal (|f x| ^ (4 / 3 : ℝ)) ∂m) ^ 3 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt hf.aestronglyMeasurable,
      ENNReal.toReal_ofReal (by norm_num)]
    have : ∀ x, ‖f x‖ₑ ^ (4 / 3 : ℝ) = ENNReal.ofReal (|f x| ^ (4 / 3 : ℝ)) := fun x => by
      rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
    simp_rw [this]
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    have h34 : (1 / (4 / 3 : ℝ) * ((4 : ℕ) : ℝ)) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h34, ENNReal.rpow_natCast]
  rw [hN4]
  set M0 := (eLpNorm f 1 m).toReal with hM0
  set k := (weakK m (3 / 2) f).toReal with hk
  have hM0n : 0 ≤ M0 := ENNReal.toReal_nonneg
  have hkn : 0 ≤ k := ENNReal.toReal_nonneg
  rcases hM0n.eq_or_lt with hM00 | hM0p
  · have h0 : eLpNorm f 1 m = 0 := by
      rcases ENNReal.toReal_eq_zero_iff _ |>.1 hM00.symm with h | h
      · exact h
      · exact absurd h hM
    have hae : f =ᵐ[m] 0 := (eLpNorm_eq_zero_iff one_ne_zero).1 h0
    have : ∫⁻ x, ENNReal.ofReal (|f x| ^ (4 / 3 : ℝ)) ∂m = 0 := by
      refine lintegral_eq_zero_iff'  (by fun_prop) |>.2 ?_
      filter_upwards [hae] with x hx
      simp [hx]
    rw [this]; simp
  rcases hkn.eq_or_lt with hk0 | hkp
  · have h0 : weakK m (3 / 2) f = 0 := by
      rcases ENNReal.toReal_eq_zero_iff _ |>.1 hk0.symm with h | h
      · exact h
      · exact absurd h hK
    have hae : f =ᵐ[m] 0 := ae_zero_of_weakK_eq_zero h0
    have : ∫⁻ x, ENNReal.ofReal (|f x| ^ (4 / 3 : ℝ)) ∂m = 0 := by
      refine lintegral_eq_zero_iff'  (by fun_prop) |>.2 ?_
      filter_upwards [hae] with x hx
      simp [hx]
    rw [this]; simp
  set u := M0 ^ (1 / 3 : ℝ) with hu
  set v := k ^ (1 / 2 : ℝ) with hv
  have hup : 0 < u := by positivity
  have hvp : 0 < v := by positivity
  have hu3 : u ^ 3 = M0 := by
    rw [hu, ← Real.rpow_natCast, ← Real.rpow_mul hM0n]; norm_num
  have hv2 : v ^ 2 = k := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hkn]; norm_num
  have hv3 : v ^ 3 = k ^ (3 / 2 : ℝ) := by
    rw [hv, ← Real.rpow_natCast, ← Real.rpow_mul hkn]; norm_num
  have hI := lintegral_rpow_le hf hM hK (div_pos hvp hup)
  have hexp : 4 * (eLpNorm f 1 m).toReal * (v / u) ^ 2 +
      8 * (weakK m (3 / 2) f).toReal ^ (3 / 2 : ℝ) / (v / u) = 12 * u * v ^ 2 := by
    rw [← hM0, ← hk, ← hu3, ← hv3]
    field_simp
    ring
  rw [hexp] at hI
  calc _ ≤ ENNReal.ofReal (12 * u * v ^ 2) ^ 3 := by gcongr
    _ = ENNReal.ofReal 1728 * ENNReal.ofReal M0 * ENNReal.ofReal k ^ 3 := by
        rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow hkn,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [← hu3, ← hv2]
        ring
    _ = _ := by
        rw [hM0, hk, ENNReal.ofReal_toReal hM, ENNReal.ofReal_toReal hK]

end LayerCake

lemma hmix {p q r : ℝ} (hp : 0 < p) (hq : 0 < q) (hr : 0 < r) (h : 1 / p + 1 / q = 1 + 1 / r) :
    1 + (ENNReal.ofReal r)⁻¹ = (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal q)⁻¹ := by
  rw [← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_inv_of_pos hr, ← ENNReal.ofReal_one, ← ENNReal.ofReal_add (by positivity)
    (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  simpa [one_div] using h.symm

lemma hmix_top {p q : ℝ} (hp : 0 < p) (hq : 0 < q) (h : 1 / p + 1 / q = 1) :
    1 + (⊤ : ℝ≥0∞)⁻¹ = (ENNReal.ofReal p)⁻¹ + (ENNReal.ofReal q)⁻¹ := by
  rw [ENNReal.inv_top, add_zero, ← ENNReal.ofReal_inv_of_pos hp, ← ENNReal.ofReal_inv_of_pos hq,
    ← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_one]
  congr 1
  simpa [one_div] using h.symm

end Auxiliary220

/-- The finite norms are expressed in extended nonnegative reals. -/
theorem lattice_weak_convolution_power_bound :
    ∃ C > (0 : ℝ), ∀ (a : ℝ), 0 < a →
      let m : Measure (Fin 6 → ℤ) := ENNReal.ofReal a • Measure.count
      ∀ f : (Fin 6 → ℤ) → ℝ, MemLp f 1 m → weakK m (3 / 2) f < ⊤ →
        let M := eLpNorm f 1 m
        let K := weakK m (3 / 2) f
        let conv := fun g => convolution f g (ContinuousLinearMap.mul ℝ ℝ) m
        let pow := fun j : ℕ => (conv^[j - 1]) f
        eLpNorm (pow 2) 2 m ^ 2 + eLpNorm (pow 4) ⊤ m ≤ ENNReal.ofReal C * M * K ^ 3 ∧
        ∀ j : ℕ, 4 ≤ j →
          eLpNorm (pow j) ⊤ m ≤ ENNReal.ofReal C * M ^ (j - 3) * K ^ 3 := by
  refine ⟨3456, by norm_num, ?_⟩
  intro a ha m f hf hK M K conv pow
  have hfm : Measurable f := Measurable.of_discrete
  have hM : M ≠ ⊤ := hf.eLpNorm_lt_top.ne
  have hKt : K ≠ ⊤ := hK.ne
  set N := eLpNorm f (ENNReal.ofReal (4 / 3)) m with hN
  have hN4 : N ^ 4 ≤ ENNReal.ofReal 1728 * M * K ^ 3 :=
    Auxiliary220.eLpNorm_four_thirds_pow_le hfm hM hKt
  have hP1 : 1 ≤ ENNReal.ofReal (4 / 3) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := (ENNReal.ofReal_ofNat 2).symm
  have h4 : (4 : ℝ≥0∞) = ENNReal.ofReal 4 := (ENNReal.ofReal_ofNat 4).symm
  have hsucc : ∀ i : ℕ, pow (i + 2) = conv (pow (i + 1)) := by
    intro i
    show (conv^[i + 2 - 1]) f = conv ((conv^[i + 1 - 1]) f)
    rw [show i + 2 - 1 = (i + 1 - 1) + 1 by omega, Function.iterate_succ_apply']
  have hpow1 : pow 1 = f := rfl
  have y2 : eLpNorm (pow 2) 2 m ≤ N * N := by
    have := Auxiliary220.young_m ha (p := ENNReal.ofReal (4 / 3)) (q := ENNReal.ofReal (4 / 3))
      (r := ENNReal.ofReal 2) hP1 hP1 (by rw [← h2]; norm_num)
      (Auxiliary220.hmix (by norm_num) (by norm_num) (by norm_num) (by norm_num)) f f
    rw [← h2] at this
    have e : pow 2 = fun x => convolution f f (ContinuousLinearMap.mul ℝ ℝ) m x := by
      have := hsucc 0
      simpa [hpow1] using this
    rw [e]; exact this
  have y3 : eLpNorm (pow 3) 4 m ≤ N * eLpNorm (pow 2) 2 m := by
    have := Auxiliary220.young_m ha (p := ENNReal.ofReal (4 / 3)) (q := ENNReal.ofReal 2)
      (r := ENNReal.ofReal 4) hP1 (by rw [← h2]; norm_num) (by rw [← h4]; norm_num)
      (Auxiliary220.hmix (by norm_num) (by norm_num) (by norm_num) (by norm_num)) f (pow 2)
    rw [← h2, ← h4] at this
    rw [hsucc 1]; exact this
  have y4 : eLpNorm (pow 4) ⊤ m ≤ N * eLpNorm (pow 3) 4 m := by
    have := Auxiliary220.young_m ha (p := ENNReal.ofReal (4 / 3)) (q := ENNReal.ofReal 4)
      (r := ⊤) hP1 (by rw [← h4]; norm_num) le_top
      (Auxiliary220.hmix_top (by norm_num) (by norm_num) (by norm_num)) f (pow 3)
    rw [← h4] at this
    rw [hsucc 2]; exact this
  have hsup : ∀ g, eLpNorm (conv g) ⊤ m ≤ M * eLpNorm g ⊤ m := fun g =>
    Auxiliary220.young_m ha (p := 1) (q := ⊤) (r := ⊤) le_rfl le_top le_top (by simp) f g
  have hN2 : eLpNorm (pow 2) 2 m ^ 2 ≤ N ^ 4 := by
    calc _ ≤ (N * N) ^ 2 := by gcongr
      _ = N ^ 4 := by ring
  have hN4' : eLpNorm (pow 4) ⊤ m ≤ N ^ 4 := by
    calc _ ≤ N * (N * (N * N)) := y4.trans (by gcongr; exact y3.trans (by gcongr))
      _ = N ^ 4 := by ring
  have hC : ENNReal.ofReal 1728 ≤ ENNReal.ofReal 3456 := ENNReal.ofReal_le_ofReal (by norm_num)
  have hj : ∀ i : ℕ, eLpNorm (pow (i + 4)) ⊤ m ≤ M ^ i * N ^ 4 := by
    intro i
    induction i with
    | zero => simpa using hN4'
    | succ i ih =>
      rw [show i + 1 + 4 = (i + 4) + 1 by ring, show i + 4 + 1 = (i + 3) + 2 by ring, hsucc]
      calc _ ≤ M * eLpNorm (pow (i + 3 + 1)) ⊤ m := hsup _
        _ ≤ M * (M ^ i * N ^ 4) := by gcongr
        _ = _ := by ring
  have hfin : ∀ i : ℕ, M ^ i * N ^ 4 ≤ ENNReal.ofReal 3456 * M ^ (i + 1) * K ^ 3 := by
    intro i
    calc _ ≤ M ^ i * (ENNReal.ofReal 1728 * M * K ^ 3) := by gcongr
      _ ≤ M ^ i * (ENNReal.ofReal 3456 * M * K ^ 3) := by gcongr
      _ = _ := by ring
  refine ⟨?_, fun j hj4 => ?_⟩
  · calc _ ≤ N ^ 4 + N ^ 4 := add_le_add hN2 hN4'
      _ = 2 * N ^ 4 := by ring
      _ ≤ 2 * (ENNReal.ofReal 1728 * M * K ^ 3) := by gcongr
      _ = ENNReal.ofReal 3456 * M * K ^ 3 := by
        rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp, ← mul_assoc, ← mul_assoc,
          ← ENNReal.ofReal_mul (by norm_num)]
        norm_num
  · obtain ⟨i, rfl⟩ : ∃ i, j = i + 4 := ⟨j - 4, by omega⟩
    rw [show i + 4 - 3 = i + 1 by omega]
    exact (hj i).trans (hfin i)

end Z6
