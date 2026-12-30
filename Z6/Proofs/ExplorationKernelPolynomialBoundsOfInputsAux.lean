module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint
import Z6.External.WeakLp
import Z6.External.YoungConvolution
import Z6.Proofs.LatticeWeakConvolutionPowerBound
import Z6.Proofs.EvenKernelFourVertexTest

public section

open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary2099

section LayerCake

variable {X : Type*} [MeasurableSpace X] {m : Measure X}

lemma lintegral_head_half {M0 : ℝ} (hM0 : 0 ≤ M0) :
    ∫⁻ t in Set.Ioc (0 : ℝ) 1, ENNReal.ofReal (M0 * t ^ (-1 / 2 : ℝ)) =
      ENNReal.ofReal (2 * M0) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (-1 / 2 : ℝ)) (Set.Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).1
      (intervalIntegral.intervalIntegrable_rpow' (by norm_num))
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul M0)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
      have := ht.1
      simp only [Pi.zero_apply]
      positivity)]
  congr 1
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by norm_num))]
  rw [Real.zero_rpow (by norm_num), Real.one_rpow]
  norm_num
  ring

lemma lintegral_mid_inv {k b : ℝ} (hk : 0 ≤ k) (hb : 1 ≤ b) :
    ∫⁻ t in Set.Ioc (1 : ℝ) b, ENNReal.ofReal (k * t⁻¹) =
      ENNReal.ofReal (k * Real.log b) := by
  have hint : IntegrableOn (fun t : ℝ => t⁻¹) (Set.Ioc 1 b) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb).1
      (intervalIntegral.intervalIntegrable_inv (fun x hx => by
        have : (1 : ℝ) ≤ x := by
          rcases Set.mem_uIcc.1 hx with h | h
          · exact h.1
          · linarith [h.1]
        positivity) (continuousOn_id))
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul k)
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht => by
      have : 0 < t := zero_lt_one.trans ht.1
      simp only [Pi.zero_apply]
      positivity)]
  congr 1
  rw [integral_const_mul, ← intervalIntegral.integral_of_le hb,
    integral_inv_of_pos zero_lt_one (zero_lt_one.trans_le hb), div_one]

/-- Layer cake for the `3/2` power: a mass bound `M0`, a weak bound `k` and a sup bound `b ≥ 1`
give `∫ |f|^(3/2) ≤ 3 M0 + (3/2) k^(3/2) log b`. -/
lemma lintegral_rpow_three_halves_le {f : X → ℝ} (hf : Measurable f) {M0 k b : ℝ}
    (hM0 : 0 ≤ M0) (hk : 0 ≤ k) (hb : 1 ≤ b)
    (hM : eLpNorm f 1 m ≤ ENNReal.ofReal M0) (hK : weakK m (3 / 2) f ≤ ENNReal.ofReal k)
    (hfb : ∀ x, |f x| ≤ b) :
    ∫⁻ x, ENNReal.ofReal (|f x| ^ (3 / 2 : ℝ)) ∂m ≤
      ENNReal.ofReal (3 * M0 + 3 / 2 * (k ^ (3 / 2 : ℝ) * Real.log b)) := by
  have hMt : eLpNorm f 1 m ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hM
  have hKt : weakK m (3 / 2) f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK
  have hMr : (eLpNorm f 1 m).toReal ≤ M0 := ENNReal.toReal_le_of_le_ofReal hM0 hM
  have hKr : (weakK m (3 / 2) f).toReal ≤ k := ENNReal.toReal_le_of_le_ofReal hk hK
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul m (Filter.Eventually.of_forall fun x => abs_nonneg _)
    hf.abs.aemeasurable (by norm_num : (0 : ℝ) < 3 / 2)]
  have hφ1 : ∀ t ∈ Set.Ioc (0 : ℝ) 1, m {x | t < |f x|} * ENNReal.ofReal (t ^ (3 / 2 - 1 : ℝ))
      ≤ ENNReal.ofReal (M0 * t ^ (-1 / 2 : ℝ)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    calc _ ≤ ENNReal.ofReal (M0 / t) * ENNReal.ofReal (t ^ (3 / 2 - 1 : ℝ)) := by
          gcongr
          refine (Auxiliary220.meas_lt_le_markov hf hMt ht0).trans (ENNReal.ofReal_le_ofReal ?_)
          gcongr
      _ = ENNReal.ofReal (M0 / t * t ^ (3 / 2 - 1 : ℝ)) := by
          rw [ENNReal.ofReal_mul (by positivity)]
      _ = _ := by
          congr 1
          have e : t ^ (-1 / 2 : ℝ) = t ^ (3 / 2 - 1 : ℝ) / t := by
            rw [← Real.rpow_sub_one ht0.ne']
            norm_num
          rw [e]
          field_simp
  have hφ2 : ∀ t ∈ Set.Ioc (1 : ℝ) b, m {x | t < |f x|} * ENNReal.ofReal (t ^ (3 / 2 - 1 : ℝ))
      ≤ ENNReal.ofReal (k ^ (3 / 2 : ℝ) * t⁻¹) := by
    intro t ht
    have ht0 : 0 < t := zero_lt_one.trans ht.1
    calc _ ≤ ENNReal.ofReal ((weakK m (3 / 2) f).toReal ^ (3 / 2 : ℝ) * t ^ (-(3 / 2) : ℝ)) *
          ENNReal.ofReal (t ^ (3 / 2 - 1 : ℝ)) := by
          gcongr
          exact Auxiliary24.meas_lt_le_of_weakK (by norm_num) hKt ht0
      _ ≤ ENNReal.ofReal (k ^ (3 / 2 : ℝ) * t ^ (-(3 / 2) : ℝ)) *
          ENNReal.ofReal (t ^ (3 / 2 - 1 : ℝ)) := by
          gcongr
      _ = ENNReal.ofReal (k ^ (3 / 2 : ℝ) * t ^ (-(3 / 2) : ℝ) * t ^ (3 / 2 - 1 : ℝ)) := by
          rw [← ENNReal.ofReal_mul (by positivity)]
      _ = _ := by
          congr 1
          rw [mul_assoc, ← Real.rpow_add ht0, ← Real.rpow_neg_one]
          norm_num
  have hφ3 : ∀ t ∈ Set.Ioi b, m {x | t < |f x|} * ENNReal.ofReal (t ^ (3 / 2 - 1 : ℝ)) = 0 := by
    intro t ht
    have : {x | t < |f x|} = ∅ := by
      ext x
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_lt]
      exact (hfb x).trans (le_of_lt ht)
    rw [this, measure_empty, zero_mul]
  have hsplit : Set.Ioi (0 : ℝ) = Set.Ioc 0 1 ∪ (Set.Ioc 1 b ∪ Set.Ioi b) := by
    rw [Set.Ioc_union_Ioi_eq_Ioi hb, Set.Ioc_union_Ioi_eq_Ioi zero_le_one]
  calc ENNReal.ofReal (3 / 2) * ∫⁻ t in Set.Ioi (0 : ℝ),
        m {x | t < |f x|} * ENNReal.ofReal (t ^ (3 / 2 - 1 : ℝ))
      ≤ ENNReal.ofReal (3 / 2) * ((∫⁻ t in Set.Ioc (0 : ℝ) 1,
          ENNReal.ofReal (M0 * t ^ (-1 / 2 : ℝ))) +
        ((∫⁻ t in Set.Ioc (1 : ℝ) b, ENNReal.ofReal (k ^ (3 / 2 : ℝ) * t⁻¹)) + 0)) := by
        gcongr
        rw [hsplit]
        refine (lintegral_union_le _ _ _).trans (add_le_add
          (setLIntegral_mono' measurableSet_Ioc hφ1) ?_)
        refine (lintegral_union_le _ _ _).trans (add_le_add
          (setLIntegral_mono' measurableSet_Ioc hφ2) ?_)
        rw [setLIntegral_congr_fun measurableSet_Ioi hφ3, lintegral_zero]
    _ = ENNReal.ofReal (3 / 2) * (ENNReal.ofReal (2 * M0) +
          ENNReal.ofReal (k ^ (3 / 2 : ℝ) * Real.log b)) := by
        rw [lintegral_head_half hM0, lintegral_mid_inv (by positivity) hb, add_zero]
    _ = _ := by
        have hl : 0 ≤ Real.log b := Real.log_nonneg hb
        rw [← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by norm_num)]
        congr 1
        ring

end LayerCake

section Scaled

/-- The `ℓ¹` norm of a nonnegative summable function under counting measure. -/
lemma eLpNorm_one_count_of_nonneg {F : (Fin 6 → ℤ) → ℝ} (hF0 : ∀ x, 0 ≤ F x)
    (hFs : Summable F) : eLpNorm F 1 Measure.count = ENNReal.ofReal (∑' x, F x) := by
  rw [eLpNorm_one_eq_lintegral_eNorm .of_discrete, lintegral_count, ENNReal.ofReal_tsum_of_nonneg hF0 hFs]
  refine tsum_congr fun x => ?_
  rw [Real.eNorm_eq_ofReal (hF0 x)]

/-- The vertex-mass measure of the scaled norms. -/
noncomputable abbrev vm (ξ : ℝ) : Measure (Fin 6 → ℤ) := ENNReal.ofReal ((ξ ^ 6)⁻¹) • Measure.count

instance sigmaFinite_vm (ξ : ℝ) : SigmaFinite (vm ξ) := by
  have h : SigmaFinite (((ξ ^ 6)⁻¹).toNNReal • (Measure.count : Measure (Fin 6 → ℤ))) :=
    inferInstance
  exact h

lemma scaled_cube_eq {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β) (F : (Fin 6 → ℤ) → ℝ) :
    scaledNorm L β (ENNReal.ofReal (3 / 2)) F ^ 3 =
      (∫⁻ x, ENNReal.ofReal (|corrLength L β ^ 6 * F x| ^ (3 / 2 : ℝ))
        ∂(vm (corrLength L β))) ^ 2 := by
  set ξ := corrLength L β with hξd
  set S := ∑' x, ENNReal.ofReal (|F x| ^ (3 / 2 : ℝ)) with hS
  have hp0 : ENNReal.ofReal (3 / 2) ≠ 0 := by simp
  have hpt : ENNReal.ofReal (3 / 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  have hpr : (ENNReal.ofReal (3 / 2)).toReal = 3 / 2 := ENNReal.toReal_ofReal (by norm_num)
  have hL : eLpNorm F (ENNReal.ofReal (3 / 2)) Measure.count = S ^ (1 / (3 / 2 : ℝ)) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 hpt .of_discrete, lintegral_count, hpr]
    congr 1
    refine tsum_congr fun x => ?_
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num)]
  have hR : ∫⁻ x, ENNReal.ofReal (|ξ ^ 6 * F x| ^ (3 / 2 : ℝ)) ∂(vm ξ) =
      ENNReal.ofReal (ξ ^ 3) * S := by
    rw [vm, lintegral_smul_measure, lintegral_count, smul_eq_mul]
    have h9 : ∀ x, ENNReal.ofReal (|ξ ^ 6 * F x| ^ (3 / 2 : ℝ)) =
        ENNReal.ofReal (ξ ^ 9) * ENNReal.ofReal (|F x| ^ (3 / 2 : ℝ)) := fun x => by
      rw [← ENNReal.ofReal_mul (by positivity), abs_mul, abs_of_pos (by positivity),
        Real.mul_rpow (by positivity) (abs_nonneg _)]
      congr 2
      rw [← Real.rpow_natCast, ← Real.rpow_mul hξ.le, ← Real.rpow_natCast]
      norm_num
    simp_rw [h9]
    rw [ENNReal.tsum_mul_left, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    field_simp
  rw [hR, scaledNorm, hL, hpr, mul_pow, mul_pow, ← ENNReal.rpow_natCast (S ^ _),
    ← ENNReal.rpow_mul, ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_pow (by positivity)]
  have h2 : (6 * (1 - (3 / 2 : ℝ)⁻¹)) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, Real.rpow_natCast]
  have h3 : (1 / (3 / 2 : ℝ) * ((3 : ℕ) : ℝ)) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h3, ENNReal.rpow_natCast]
  congr 2
  ring

/-- The first crude bound: from `F ≥ 0`, `∑ F ≤ 1`, `F ≤ j`, `ξ⁶ j ≥ 1` and a weak bound `k`,
`‖F‖_(3/2)³ ≤ (3 + (3/2) k^(3/2) log(ξ⁶ j))²`. -/
lemma scaled_cube_le {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β) {F : (Fin 6 → ℤ) → ℝ}
    (hF0 : ∀ x, 0 ≤ F x) (hFs : Summable F) (hF1 : ∑' x, F x ≤ 1) {j : ℝ}
    (hFj : ∀ x, F x ≤ j) (hj : 1 ≤ corrLength L β ^ 6 * j) {k : ℝ} (hk : 0 ≤ k)
    (hK : latticeWeakNorm L β (3 / 2) F ≤ ENNReal.ofReal k) :
    scaledNorm L β (ENNReal.ofReal (3 / 2)) F ^ 3 ≤
      ENNReal.ofReal ((3 + 3 / 2 * (k ^ (3 / 2 : ℝ) * Real.log (corrLength L β ^ 6 * j))) ^ 2) := by
  set ξ := corrLength L β with hξd
  rw [scaled_cube_eq hξ]
  have hξ6 : 0 < ξ ^ 6 := by positivity
  have hmeas : Measurable fun x : Fin 6 → ℤ => ξ ^ 6 * F x := measurable_of_countable _
  have hM : eLpNorm (fun x => ξ ^ 6 * F x) 1 (vm ξ) ≤ ENNReal.ofReal 1 := by
    rw [vm, eLpNorm_smul_measure_of_ne_zero (by simp [hξ6]), smul_eq_mul]
    have : (fun x => ξ ^ 6 * F x) = ξ ^ 6 • F := rfl
    rw [this, eLpNorm_const_smul, eLpNorm_one_count_of_nonneg hF0 hFs, div_one,
      ENNReal.toReal_one, ENNReal.rpow_one]
    rw [Real.eNorm_eq_ofReal hξ6.le, ← mul_assoc, ← ENNReal.ofReal_mul (by positivity),
      inv_mul_cancel₀ hξ6.ne', ENNReal.ofReal_one, one_mul]
    exact ENNReal.ofReal_le_one.2 hF1
  have hK' : weakK (vm ξ) (3 / 2) (fun x => ξ ^ 6 * F x) ≤ ENNReal.ofReal k :=
    (Auxiliary24.weakK_le_weakN (by norm_num) hmeas).trans hK
  have hb : ∀ x, |ξ ^ 6 * F x| ≤ ξ ^ 6 * j := fun x => by
    rw [abs_of_nonneg (mul_nonneg hξ6.le (hF0 x))]
    exact mul_le_mul_of_nonneg_left (hFj x) hξ6.le
  have hI := lintegral_rpow_three_halves_le hmeas zero_le_one hk hj hM hK' hb
  calc _ ≤ ENNReal.ofReal (3 * 1 + 3 / 2 * (k ^ (3 / 2 : ℝ) * Real.log (ξ ^ 6 * j))) ^ 2 := by
        gcongr
    _ = _ := by
        rw [← ENNReal.ofReal_pow (by
          have := Real.log_nonneg hj
          positivity), mul_one]

end Scaled

section Conv

/-- Mass and sup bounds for the convolution of nonnegative summable kernels. -/

lemma conv_facts {a b : (Fin 6 → ℤ) → ℝ} (ha0 : ∀ x, 0 ≤ a x) (hb0 : ∀ x, 0 ≤ b x)
    (ha : Summable a) (hb : Summable b) :
    (∀ x, 0 ≤ ∑' y, a y * b (x - y)) ∧ Summable (fun x => ∑' y, a y * b (x - y)) ∧
    (∑' x, ∑' y, a y * b (x - y)) = (∑' y, a y) * ∑' z, b z ∧
    (∀ {Ma : ℝ}, (∀ y, a y ≤ Ma) → ∀ x, ∑' y, a y * b (x - y) ≤ Ma * ∑' z, b z) := by
  set f : (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ := fun q => a q.1 * b (q.2 - q.1) with hf
  have hshift : ∀ y, Summable fun x => b (x - y) := fun y =>
    (Equiv.subRight y).summable_iff.mpr hb
  have hshift' : ∀ x, Summable fun y => b (x - y) := fun x =>
    (Equiv.subLeft x).summable_iff.mpr hb
  have hsumsh : ∀ y, ∑' x, b (x - y) = ∑' z, b z := fun y => by
    have h := (Equiv.subRight y).tsum_eq b
    simpa only [Equiv.subRight_apply] using h
  have hsumsh' : ∀ x, ∑' y, b (x - y) = ∑' z, b z := fun x => by
    have h := (Equiv.subLeft x).tsum_eq b
    simpa only [Equiv.subLeft_apply] using h
  have hrow : ∀ y, Summable fun x => f (y, x) := fun y => by
    simp only [hf]
    exact (hshift y).mul_left _
  have hrows : ∀ y, ∑' x, f (y, x) = a y * ∑' z, b z := fun y => by
    simp only [hf]
    rw [tsum_mul_left, hsumsh]
  have hf0 : ∀ q, 0 ≤ f q := fun q => mul_nonneg (ha0 _) (hb0 _)
  have hsum : Summable f := by
    rw [summable_prod_of_nonneg hf0]
    exact ⟨hrow, by simpa [hrows] using ha.mul_right (∑' z, b z)⟩
  have hcol : ∀ x, Summable fun y => f (y, x) := fun x => hsum.prod_symm.prod_factor x
  have hsum' : Summable (Function.uncurry fun b c => f (b, c)) := hsum
  have hcomm := hsum'.tsum_comm' (fun y => hrow y) hcol
  refine ⟨fun x => tsum_nonneg fun y => hf0 (y, x), hsum.prod_symm.prod, ?_, ?_⟩
  · change ∑' x, ∑' y, f (y, x) = _
    rw [hcomm]
    simp_rw [hrows]
    rw [tsum_mul_right]
  · intro Ma hMa x
    calc ∑' y, a y * b (x - y) ≤ ∑' y, Ma * b (x - y) :=
          (hcol x).tsum_le_tsum (fun y => mul_le_mul_of_nonneg_right (hMa y) (hb0 _))
            ((hshift' x).mul_left Ma)
      _ = Ma * ∑' z, b z := by rw [tsum_mul_left, hsumsh']

/-- `ℓ¹`, `ℓ²` and the pairing with a kernel bounded by one, for a test dominated by a kernel of
mass and sup at most one. -/
lemma kernel_test_le_three {g h μ : (Fin 6 → ℤ) → ℝ} (hg0 : ∀ x, 0 ≤ g x) (hgh : ∀ x, g x ≤ h x)
    (hh1 : ∀ x, h x ≤ 1) (hhs : Summable h) (hsum : ∑' x, h x ≤ 1)
    (hμ1 : ∀ x, μ x ≤ 1) :
    eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
      (∑' v, ENNReal.ofReal (μ v * g v)) ≤ 3 := by
  have hh0 : ∀ x, 0 ≤ h x := fun x => (hg0 x).trans (hgh x)
  have hH : ∑' x, ENNReal.ofReal (h x) ≤ 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg hh0 hhs]
    exact ENNReal.ofReal_le_one.2 hsum
  have hG : ∑' x, ‖g x‖ₑ ≤ 1 := by
    refine le_trans (CompleteLattice.summable.tsum_le_tsum (fun x => ?_) CompleteLattice.summable) hH
    rw [Real.eNorm_eq_ofReal (hg0 x)]
    exact ENNReal.ofReal_le_ofReal (hgh x)
  have h1 : eLpNorm g 1 Measure.count ≤ 1 := by
    rw [eLpNorm_one_eq_lintegral_eNorm .of_discrete, lintegral_count]
    exact hG
  have h2 : eLpNorm g 2 Measure.count ≤ 1 := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) .of_discrete,
      lintegral_count]
    refine ENNReal.rpow_le_one (le_trans (CompleteLattice.summable.tsum_le_tsum (fun x => ?_) CompleteLattice.summable) hG) (by norm_num)
    have hle : ‖g x‖ₑ ≤ 1 := by
      rw [Real.eNorm_eq_ofReal (hg0 x)]
      exact ENNReal.ofReal_le_one.2 ((hgh x).trans (hh1 x))
    calc ‖g x‖ₑ ^ (2 : ℝ≥0∞).toReal = ‖g x‖ₑ ^ (2 : ℝ) := by norm_num
      _ ≤ ‖g x‖ₑ ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_ge hle (by norm_num)
      _ = ‖g x‖ₑ := ENNReal.rpow_one _
  have h3 : ∑' v, ENNReal.ofReal (μ v * g v) ≤ 1 := by
    refine le_trans (CompleteLattice.summable.tsum_le_tsum (fun x => ?_) CompleteLattice.summable) hH
    refine ENNReal.ofReal_le_ofReal ?_
    calc μ x * g x ≤ 1 * h x :=
          mul_le_mul (hμ1 x) (hgh x) (hg0 x) zero_le_one
      _ = h x := one_mul _
  calc _ ≤ (1 : ℝ≥0∞) + 1 + 1 := by gcongr
    _ = 3 := by norm_num

lemma ennreal_add_cube_le (a b : ℝ≥0∞) : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
  rcases eq_or_ne a ⊤ with rfl | ha
  · simp
  rcases eq_or_ne b ⊤ with rfl | hb
  · simp
  lift a to ℝ≥0 using ha
  lift b to ℝ≥0 using hb
  have key : ((a : ℝ) + b) ^ 3 ≤ 4 * ((a : ℝ) ^ 3 + (b : ℝ) ^ 3) := by
    have e : 4 * ((a : ℝ) ^ 3 + (b : ℝ) ^ 3) - ((a : ℝ) + b) ^ 3 =
        3 * (((a : ℝ) + b) * ((a : ℝ) - b) ^ 2) := by ring
    rw [← sub_nonneg, e]
    positivity
  have key' : (a + b) ^ 3 ≤ 4 * (a ^ 3 + b ^ 3) := by
    rw [← NNReal.coe_le_coe]
    push_cast
    exact key
  exact_mod_cast key'

end Conv

section Fourier

lemma scaled_coef (L : ℕ) (β : ℝ≥0) :
    ENNReal.ofReal (corrLength L β ^ (6 * (1 - (ENNReal.ofReal (3 / 2)).toReal⁻¹))) =
      ENNReal.ofReal (corrLength L β ^ 2) := by
  rw [ENNReal.toReal_ofReal (by norm_num)]
  have h2 : (6 * (1 - (3 / 2 : ℝ)⁻¹)) = ((2 : ℕ) : ℝ) := by norm_num
  rw [h2, Real.rpow_natCast]

/-- Minkowski for the first-edge bound `μ ≤ c δ₀ + b F` in the scaled `(3/2)` norm. -/
lemma scaled_first_edge_le (L : ℕ) (β : ℝ≥0) {F μ : (Fin 6 → ℤ) → ℝ} {c b : ℝ} (hc : 0 ≤ c)
    (hb : 0 ≤ b) (hμ0 : ∀ x, 0 ≤ μ x)
    (hle : ∀ x, μ x ≤ (if x = 0 then c else 0) + b * F x) :
    scaledNorm L β (ENNReal.ofReal (3 / 2)) μ ≤
      ENNReal.ofReal (corrLength L β ^ 2 * c) +
        ENNReal.ofReal b * scaledNorm L β (ENNReal.ofReal (3 / 2)) F := by
  have hp1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (3 / 2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hp0 : ENNReal.ofReal (3 / 2) ≠ 0 := by simp
  set δ : (Fin 6 → ℤ) → ℝ := fun x => if x = 0 then c else 0 with hδ
  have hδi : δ = ({0} : Set (Fin 6 → ℤ)).indicator (fun _ => c) := by
    ext x
    simp [hδ, Set.indicator]
  have hδn : eLpNorm δ (ENNReal.ofReal (3 / 2)) Measure.count = ENNReal.ofReal c := by
    rw [hδi, eLpNorm_indicator_const (MeasurableSet.singleton _).nullMeasurableSet hp0
      ENNReal.ofReal_ne_top, Measure.count_singleton, ENNReal.one_rpow, mul_one,
      Real.eNorm_eq_ofReal hc]
  have hmono : eLpNorm μ (ENNReal.ofReal (3 / 2)) Measure.count ≤
      eLpNorm (δ + b • F) (ENNReal.ofReal (3 / 2)) Measure.count :=
    eLpNorm_mono_real .of_discrete fun x => by
      rw [Real.norm_of_nonneg (hμ0 x)]
      exact hle x
  have hadd := eLpNorm_add_le (f := δ) (g := b • F) (μ := Measure.count) hp1
  rw [eLpNorm_const_smul, hδn, Real.eNorm_eq_ofReal hb] at hadd
  rw [scaledNorm, scaledNorm, scaled_coef]
  calc _ ≤ ENNReal.ofReal (corrLength L β ^ 2) * (ENNReal.ofReal c +
        ENNReal.ofReal b * eLpNorm F (ENNReal.ofReal (3 / 2)) Measure.count) := by
        gcongr
        exact hmono.trans hadd
    _ = _ := by
        rw [mul_add, ← ENNReal.ofReal_mul (by positivity)]
        ring

instance holder_three_halves : (ENNReal.ofReal (3 / 2)).HolderConjugate 3 := by
  rw [ENNReal.holderConjugate_iff, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    show (3 : ℝ≥0∞) = ENNReal.ofReal 3 by simp, ← ENNReal.ofReal_inv_of_pos (by norm_num),
    ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
  norm_num

/-- Hausdorff–Young under `ν`: `∫ φ³ dν ≤ ‖μ‖_(3/2)³`, and `φ³` is `ν`-integrable. -/
lemma phi_cube {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Integrable (fun θ => phi L β θ ^ 3) (nuMeasure L β) ∧
    ENNReal.ofReal (∫ θ, phi L β θ ^ 3 ∂nuMeasure L β) ≤
      scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ^ 3 := by
  have hc := Auxiliary215.continuous_phi hβ
  have hint : ∀ n : ℕ, Integrable (fun θ => |phi L β θ| ^ n) (nuMeasure L β) := fun n =>
    (hc.abs.pow n).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨(hc.pow 3).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  have hsum : Summable fun x => ‖(normalizedTwoPoint L β x : ℂ)‖ := by
    simpa [Complex.norm_real, Real.norm_of_nonneg (normalizedTwoPoint_nonneg L β _)]
      using summable_normalizedTwoPoint hβ
  have hHY := eLpNorm_tsum_smul_mFourier_nuMeasure_le L β hsum (p := ENNReal.ofReal (3 / 2))
    (q := 3) (by rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
                 exact ENNReal.ofReal_le_ofReal (by norm_num))
  have hsc : scaledNorm L β (ENNReal.ofReal (3 / 2)) (fun x => (normalizedTwoPoint L β x : ℂ)) =
      scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) := by
    rw [scaledNorm, scaledNorm]
    congr 1
    exact eLpNorm_congr_norm_ae .of_discrete .of_discrete (Eventually.of_forall fun x => by simp [Complex.norm_real])
  rw [hsc] at hHY
  have hphi : (fun θ => ∑' x, (normalizedTwoPoint L β x : ℂ) • mFourier x θ) = phiHat L β := rfl
  rw [hphi, eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
    (Continuous.aestronglyMeasurable (by
      have : Continuous fun θ => ∑' x, (normalizedTwoPoint L β x : ℂ) • mFourier x θ :=
        Auxiliary215.continuous_fourier_series hsum
      exact this))] at hHY
  have hlin : ∫⁻ θ, ‖phiHat L β θ‖ₑ ^ 3 ∂nuMeasure L β ≤
      scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ^ 3 := by
    have h3 := ENNReal.rpow_le_rpow hHY (by norm_num : (0 : ℝ) ≤ 3)
    rw [← ENNReal.rpow_mul] at h3
    norm_num at h3
    exact h3
  calc ENNReal.ofReal (∫ θ, phi L β θ ^ 3 ∂nuMeasure L β)
      ≤ ENNReal.ofReal (∫ θ, |phi L β θ| ^ 3 ∂nuMeasure L β) := by
        refine ENNReal.ofReal_le_ofReal (integral_mono
          ((hc.pow 3).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
          (hint 3) fun θ => ?_)
        calc phi L β θ ^ 3 ≤ |phi L β θ ^ 3| := le_abs_self _
          _ = |phi L β θ| ^ 3 := abs_pow _ _
    _ = ∫⁻ θ, ENNReal.ofReal (|phi L β θ| ^ 3) ∂nuMeasure L β :=
        ofReal_integral_eq_lintegral_ofReal (hint 3) (Eventually.of_forall fun θ => by
          simp only [Pi.zero_apply]; positivity)
    _ ≤ ∫⁻ θ, ‖phiHat L β θ‖ₑ ^ 3 ∂nuMeasure L β := by
        refine lintegral_mono fun θ => ?_
        rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
        refine ENNReal.ofReal_le_ofReal ?_
        exact pow_le_pow_left₀ (abs_nonneg _) (Complex.abs_re_le_norm _) 3
    _ ≤ _ := hlin

end Fourier

end Auxiliary2099
end Z6
