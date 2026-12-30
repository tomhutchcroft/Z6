module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.RootedLaw
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Model.CriticalFinite
import Z6.External.WeakLp
import Z6.External.YoungConvolution
import Z6.Proofs.LatticeWeakConvolutionPowerBound
import Z6.Proofs.EvenKernelFourVertexTest

/-! A layer-cake bound for the `3/2` power from a weak `3/2` bound, a mass bound and a sup bound (the
logarithm of the sup bound appears), elementary convolution facts, and the first-edge Minkowski
bound in the scaled `(3/2)` norm. -/

public section

open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary2630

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

end Fourier

section Helpers

/-- Source rows are linear in the row kernel and in the test. -/
theorem row_smul (L : ℕ) (β : ℝ≥0)
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) (g : (Fin 6 → ℤ) → ℝ≥0∞)
    (a b : ℝ≥0∞) (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    sourceRowRate L β (fun A x y => a * ρ A x y) (fun x => b * g x) C w =
      a * b * sourceRowRate L β ρ g C w := by
  unfold sourceRowRate finLift
  split_ifs with h
  · have e : ∀ a' x, ENNReal.ofReal (attachWeight L h.toFinset a') * (a * ρ h.toFinset a' x) *
        (b * g (x - w)) = a * b * (ENNReal.ofReal (attachWeight L h.toFinset a') *
          ρ h.toFinset a' x * g (x - w)) := fun a' x => by ring
    simp only [e, ENNReal.tsum_mul_left]
    ring
  · simp

/-- The `L^100` size of a three-arm row scales by `κ³` when every arm scales by `κ`. -/
theorem size_smul (L : ℕ) (β : ℝ≥0)
    (arm arm' : Fin 3 → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) (κ : ℝ≥0∞)
    (hκ : κ ≠ ⊤) (h : ∀ t A x y, arm t A x y = κ * arm' t A x y) (q : (Fin 6 → ℤ) → ℝ)
    (t i j : Fin 3) :
    (∫⁻ p, (sourceRowRate L β (arm t) (fun x => ENNReal.ofReal (corrLength L β ^ 6) *
        (∑' z, ENNReal.ofReal (interaction L z) * arm i ∅ 0 (x - z)) *
        ∑' z, (∑' w, ENNReal.ofReal (interaction L w) * arm j ∅ 0 (z - w)) *
          ENNReal.ofReal (q (x - z))) p.1 p.2) ^ (100 : ℕ) ∂rootedLaw L β) ^ (1 / 100 : ℝ) =
    κ ^ 3 * (∫⁻ p, (sourceRowRate L β (arm' t) (fun x => ENNReal.ofReal (corrLength L β ^ 6) *
        (∑' z, ENNReal.ofReal (interaction L z) * arm' i ∅ 0 (x - z)) *
        ∑' z, (∑' w, ENNReal.ofReal (interaction L w) * arm' j ∅ 0 (z - w)) *
          ENNReal.ofReal (q (x - z))) p.1 p.2) ^ (100 : ℕ) ∂rootedLaw L β) ^ (1 / 100 : ℝ) := by
  have ht : arm t = fun A x y => κ * arm' t A x y := by
    funext A x y; exact h t A x y
  have hΦ : ∀ x, ENNReal.ofReal (corrLength L β ^ 6) *
        (∑' z, ENNReal.ofReal (interaction L z) * arm i ∅ 0 (x - z)) *
        ∑' z, (∑' w, ENNReal.ofReal (interaction L w) * arm j ∅ 0 (z - w)) *
          ENNReal.ofReal (q (x - z)) =
      κ ^ 2 * (ENNReal.ofReal (corrLength L β ^ 6) *
        (∑' z, ENNReal.ofReal (interaction L z) * arm' i ∅ 0 (x - z)) *
        ∑' z, (∑' w, ENNReal.ofReal (interaction L w) * arm' j ∅ 0 (z - w)) *
          ENNReal.ofReal (q (x - z))) := by
    intro x
    have e1 : ∀ z, ENNReal.ofReal (interaction L z) * arm i ∅ 0 (x - z) =
        κ * (ENNReal.ofReal (interaction L z) * arm' i ∅ 0 (x - z)) := fun z => by
      rw [h]; ring
    have e2 : ∀ z w, ENNReal.ofReal (interaction L w) * arm j ∅ 0 (z - w) =
        κ * (ENNReal.ofReal (interaction L w) * arm' j ∅ 0 (z - w)) := fun z w => by
      rw [h]; ring
    simp only [e1, e2, ENNReal.tsum_mul_left]
    have e3 : ∀ z, κ * (∑' w, ENNReal.ofReal (interaction L w) * arm' j ∅ 0 (z - w)) *
        ENNReal.ofReal (q (x - z)) = κ * ((∑' w, ENNReal.ofReal (interaction L w) *
          arm' j ∅ 0 (z - w)) * ENNReal.ofReal (q (x - z))) := fun z => by ring
    simp only [e3, ENNReal.tsum_mul_left]
    ring
  rw [ht]
  simp only [hΦ, row_smul]
  have e4 : ∀ p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ), (κ * κ ^ 2 * sourceRowRate L β (arm' t)
      (fun x => ENNReal.ofReal (corrLength L β ^ 6) *
        (∑' z, ENNReal.ofReal (interaction L z) * arm' i ∅ 0 (x - z)) *
        ∑' z, (∑' w, ENNReal.ofReal (interaction L w) * arm' j ∅ 0 (z - w)) *
          ENNReal.ofReal (q (x - z))) p.1 p.2) ^ (100 : ℕ) =
      (κ ^ 3) ^ (100 : ℕ) * (sourceRowRate L β (arm' t)
      (fun x => ENNReal.ofReal (corrLength L β ^ 6) *
        (∑' z, ENNReal.ofReal (interaction L z) * arm' i ∅ 0 (x - z)) *
        ∑' z, (∑' w, ENNReal.ofReal (interaction L w) * arm' j ∅ 0 (z - w)) *
          ENNReal.ofReal (q (x - z))) p.1 p.2) ^ (100 : ℕ) := fun p => by
    rw [← mul_pow]; ring
  simp only [e4]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top (ENNReal.pow_ne_top hκ)),
    ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast (κ ^ 3),
    ← ENNReal.rpow_mul]
  norm_num

/-- The window `[x₀, χ]` is covered by the dyadic blocks `[max(x₀, z_k/2), z_k]`,
`z_k = max(x₀, χ/2^k)`, `k ≤ N`, when `χ ≤ 2^N x₀`. -/
theorem lintegral_Icc_le_blocks {x₀ χ : ℝ} (hx₀ : 0 < x₀) (N : ℕ) (hN : χ ≤ 2 ^ N * x₀)
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ s in Set.Icc x₀ χ, f s ≤ ∑ k : Fin (N + 1),
      ∫⁻ s in Set.Icc (max x₀ (max x₀ (χ / 2 ^ (k : ℕ)) / 2)) (max x₀ (χ / 2 ^ (k : ℕ))), f s := by
  classical
  have hsub : Set.Icc x₀ χ ⊆ ⋃ k : Fin (N + 1),
      Set.Icc (max x₀ (max x₀ (χ / 2 ^ (k : ℕ)) / 2)) (max x₀ (χ / 2 ^ (k : ℕ))) := by
    intro s hs
    have hs0 : 0 < s := hx₀.trans_le hs.1
    have hN' : χ / 2 ^ (N + 1) < s := by
      have h2 : (0 : ℝ) < 2 ^ (N + 1) := by positivity
      have h2N : (0 : ℝ) < 2 ^ N := by positivity
      rw [div_lt_iff₀ h2, pow_succ]
      nlinarith [hs.1]
    have hex : ∃ k : ℕ, χ / 2 ^ (k + 1) < s := ⟨N, hN'⟩
    have hkN : Nat.find hex ≤ N := Nat.find_min' hex hN'
    have hlt : χ / 2 ^ (Nat.find hex + 1) < s := Nat.find_spec hex
    have hle : s ≤ χ / 2 ^ (Nat.find hex) := by
      rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
      · rw [h0, pow_zero, div_one]; exact hs.2
      · obtain ⟨k', hk'⟩ : ∃ k', Nat.find hex = k' + 1 := ⟨Nat.find hex - 1, by omega⟩
        have hm := Nat.find_min hex (show k' < Nat.find hex by omega)
        rw [hk']
        exact not_lt.1 hm
    generalize Nat.find hex = k at hkN hlt hle
    refine Set.mem_iUnion.2 ⟨⟨k, by omega⟩, ?_, ?_⟩
    · refine max_le hs.1 ?_
      rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
      refine max_le (by linarith [hs.1]) ?_
      have : χ / 2 ^ k = χ / 2 ^ (k + 1) * 2 := by
        rw [pow_succ]; field_simp
      simp only
      rw [this]
      linarith
    · exact le_max_of_le_right hle
  calc ∫⁻ s in Set.Icc x₀ χ, f s
      ≤ ∫⁻ s in ⋃ k : Fin (N + 1),
          Set.Icc (max x₀ (max x₀ (χ / 2 ^ (k : ℕ)) / 2)) (max x₀ (χ / 2 ^ (k : ℕ))), f s :=
        lintegral_mono_set hsub
    _ ≤ ∑' k : Fin (N + 1),
          ∫⁻ s in Set.Icc (max x₀ (max x₀ (χ / 2 ^ (k : ℕ)) / 2)) (max x₀ (χ / 2 ^ (k : ℕ))),
            f s := lintegral_iUnion_le _ _
    _ = _ := tsum_fintype _

/-- The integrating factor `exp ∫_s^χ a(r)/r dr` with `0 ≤ a ≤ H⁻²` lies in `[1, 2]` when
`log(χ/x₀) ≤ (log 2) H²`. -/
theorem factor_bounds {x₀ χ H : ℝ} (hx₀ : 0 < x₀) (hH : 0 < H)
    (hlog : Real.log (χ / x₀) ≤ Real.log 2 * H ^ 2) {a : ℝ → ℝ} {s : ℝ}
    (hs : s ∈ Set.Icc x₀ χ) (ha0 : ∀ r ∈ Set.Icc s χ, 0 ≤ a r)
    (ha1 : ∀ r ∈ Set.Icc s χ, a r ≤ (H ^ 2)⁻¹)
    (hint : IntervalIntegrable (fun r => a r / r) volume s χ) :
    1 ≤ Real.exp (∫ r in s..χ, a r / r) ∧ Real.exp (∫ r in s..χ, a r / r) ≤ 2 := by
  have hs0 : 0 < s := hx₀.trans_le hs.1
  have hsχ : s ≤ χ := hs.2
  have hχ0 : 0 < χ := hs0.trans_le hsχ
  have h0 : 0 ≤ ∫ r in s..χ, a r / r :=
    intervalIntegral.integral_nonneg hsχ fun r hr =>
      div_nonneg (ha0 r hr) (hs0.trans_le hr.1).le
  have hinv : IntervalIntegrable (fun r : ℝ => (H ^ 2)⁻¹ * r⁻¹) volume s χ := by
    refine IntervalIntegrable.const_mul ?_ _
    refine intervalIntegral.intervalIntegrable_inv (f := fun r : ℝ => r) (fun r hr => ?_)
      continuousOn_id
    rw [Set.uIcc_of_le hsχ] at hr
    exact (hs0.trans_le hr.1).ne'
  have hle : ∫ r in s..χ, a r / r ≤ ∫ r in s..χ, (H ^ 2)⁻¹ * r⁻¹ :=
    intervalIntegral.integral_mono_on hsχ hint hinv fun r hr => by
      rw [div_eq_mul_inv]
      exact mul_le_mul_of_nonneg_right (ha1 r hr) (inv_nonneg.2 (hs0.trans_le hr.1).le)
  have hcomp : ∫ r in s..χ, (H ^ 2)⁻¹ * r⁻¹ = (H ^ 2)⁻¹ * Real.log (χ / s) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hs0 hχ0]
  have hlogs : Real.log (χ / s) ≤ Real.log (χ / x₀) :=
    Real.log_le_log (div_pos hχ0 hs0) (div_le_div_of_nonneg_left hχ0.le hx₀ hs.1)
  have hH2 : 0 < H ^ 2 := by positivity
  have hfin : ∫ r in s..χ, a r / r ≤ Real.log 2 := by
    rw [hcomp] at hle
    refine hle.trans ?_
    rw [inv_mul_le_iff₀ hH2]
    nlinarith
  refine ⟨Real.one_le_exp h0, ?_⟩
  calc Real.exp (∫ r in s..χ, a r / r) ≤ Real.exp (Real.log 2) := Real.exp_le_exp.2 hfin
    _ = 2 := Real.exp_log (by norm_num)

/-- The scale `ξ²/χ = S ≤ max(1, C₄/c)/d` from `λ = C₄ V²/S³ ≥ c d` and `V ≤ 1`. -/
theorem xi_sq_div_chi_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hxi : 0 < xiSqReal L β) (hχ : 0 < chiReal L β) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hd1 : d ≤ 1) (hlam : c * d ≤ flowLambda L β) :
    corrLength L β ^ 2 / chiReal L β ≤ max 1 (continuumC4 / c) / d := by
  have hξ2 : corrLength L β ^ 2 = xiSqReal L β := Real.sq_sqrt hxi.le
  rw [hξ2]
  have hS0 : 0 < xiSqReal L β / chiReal L β := div_pos hxi hχ
  have hV1 : flowV L β ≤ 1 := Auxiliary521.flowV_le_one hβ
  have hV0 : 0 ≤ flowV L β := by
    unfold flowV zetaReal
    exact div_nonneg (div_nonneg ENNReal.toReal_nonneg hχ.le) (sq_nonneg _)
  have hlamdef : flowLambda L β =
      continuumC4 * (flowV L β ^ 2 / (xiSqReal L β / chiReal L β) ^ 3) := rfl
  set S := xiSqReal L β / chiReal L β with hS
  have hS3 : c * d * S ^ 3 ≤ continuumC4 := by
    have h1 : c * d ≤ continuumC4 * (flowV L β ^ 2 / S ^ 3) := hlamdef ▸ hlam
    have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
    have hV2 : flowV L β ^ 2 ≤ 1 := by nlinarith
    calc c * d * S ^ 3 ≤ continuumC4 * (flowV L β ^ 2 / S ^ 3) * S ^ 3 :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = continuumC4 * flowV L β ^ 2 := by field_simp
      _ ≤ continuumC4 := by nlinarith
  rcases le_or_gt S 1 with h | h
  · calc S ≤ 1 := h
      _ ≤ 1 / d := by rw [le_div_iff₀ hd]; linarith
      _ ≤ max 1 (continuumC4 / c) / d := div_le_div_of_nonneg_right (le_max_left _ _) hd.le
  · have hSS : S ≤ S ^ 3 := by nlinarith [mul_pos hS0 hS0, mul_lt_mul_of_pos_left h (mul_pos hS0 hS0)]
    calc S ≤ S ^ 3 := hSS
      _ ≤ continuumC4 / c / d := by
          rw [le_div_iff₀ hd, le_div_iff₀ hc]; nlinarith
      _ ≤ _ := div_le_div_of_nonneg_right (le_max_right _ _) hd.le

/-- The entry arm `2 c μ_b` has scaled mass `2 c`. -/
theorem scaledNorm_one_entry {L : ℕ} (β : ℝ≥0) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {c : ℝ} (hc : 0 ≤ c) :
    scaledNorm L β 1 (fun z => 2 * c * normalizedTwoPoint L b z) ≤ ENNReal.ofReal (2 * c) := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hμ0 : ∀ z, 0 ≤ normalizedTwoPoint L b z := fun z =>
    div_nonneg ENNReal.toReal_nonneg (chiReal_pos hb').le
  have hsum := summable_normalizedTwoPoint hb
  have hnn : ∀ z, 0 ≤ 2 * c * normalizedTwoPoint L b z := fun z =>
    mul_nonneg (by positivity) (hμ0 z)
  unfold scaledNorm
  rw [eLpNorm_one_eq_lintegral_eNorm, lintegral_count]
  simp only [ENNReal.toReal_one, inv_one, sub_self, mul_zero, Real.rpow_zero,
    ENNReal.ofReal_one, one_mul]
  have he : ∀ z, ‖2 * c * normalizedTwoPoint L b z‖ₑ =
      ENNReal.ofReal (2 * c * normalizedTwoPoint L b z) := fun z =>
    (Real.eNorm_of_nonneg (hnn z))
  simp only [he]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn (hsum.mul_left (2 * c)), tsum_mul_left,
    tsum_normalizedTwoPoint hb, mul_one]
  exact (measurable_of_countable _).aestronglyMeasurable

end Helpers

end Auxiliary2630
end Z6
