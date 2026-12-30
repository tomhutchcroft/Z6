module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.External.WeakLp
public import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux2
import Z6.Bridge.Law
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux3
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux5
import Z6.Proofs.DyadicSpatialRowRateOfInputsAux

/-!
# Early-window entry and exceptional rows: norms of the smoothed kernels

On the early window the strong `L^(3/2)` norm of `μ` used by the `λ` rows (the crude critical norm
of the exploration lemma) is not available. Here every kernel is tested after one convolution with
`J` on both sides, and the `L^(4/3)` norm of `J * μ` is bounded from its smoothed weak `L^(3/2)`
norm and its mass by the layer-cake formula (no logarithmic loss below the critical exponent). The
rows then follow with the exponents `(4/3, 4/3)` in Young's inequality in place of `(6/5, 3/2)`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2618

/-- `∫₀¹ I t^(-2/3) dt = 3 I`. -/
theorem lintegral_Ioc_rpow {I : ℝ} (hI : 0 ≤ I) :
    ∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (I * t ^ (-(2 / 3 : ℝ))) = ENNReal.ofReal (3 * I) := by
  have hii : IntervalIntegrable (fun t : ℝ => t ^ (-(2 / 3 : ℝ))) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' (by norm_num)
  have hint : IntegrableOn (fun t : ℝ => I * t ^ (-(2 / 3 : ℝ))) (Ioc 0 1) :=
    ((intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hii).const_mul I
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioc fun t ht =>
      mul_nonneg hI (Real.rpow_nonneg ht.1.le _))]
  congr 1
  rw [integral_const_mul, ← intervalIntegral.integral_of_le zero_le_one,
    integral_rpow (Or.inl (by norm_num))]
  norm_num [Real.zero_rpow]
  ring

/-- `∫₁^∞ K t^(-7/6) dt = 6 K`. -/
theorem lintegral_Ioi_rpow {K : ℝ} (hK : 0 ≤ K) :
    ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (K * t ^ (-(7 / 6 : ℝ))) = ENNReal.ofReal (6 * K) := by
  have hint : IntegrableOn (fun t : ℝ => K * t ^ (-(7 / 6 : ℝ))) (Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos).const_mul K
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht =>
      mul_nonneg hK (Real.rpow_nonneg (zero_le_one.trans ht.le) _))]
  congr 1
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num
  ring

/-- The `L^(4/3)` mass of a nonnegative function from its mass and its weak `L^(3/2)` quantity
(layer cake, split at `t = 1`). -/
theorem lintegral_rpow43_le {X : Type*} [MeasurableSpace X] {m : Measure X} {f : X → ℝ}
    (hf : Measurable f) (hf0 : ∀ x, 0 ≤ f x) {I K : ℝ} (hI0 : 0 ≤ I) (hK0 : 0 ≤ K)
    (hI : ∫⁻ x, ENNReal.ofReal (f x) ∂m ≤ ENNReal.ofReal I)
    (hK : weakK m (3 / 2) f ≤ ENNReal.ofReal K) :
    ∫⁻ x, ENNReal.ofReal (f x ^ (4 / 3 : ℝ)) ∂m ≤
      ENNReal.ofReal (4 / 3 * (3 * I + 6 * K ^ (3 / 2 : ℝ))) := by
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul m (ae_of_all _ hf0) hf.aemeasurable
    (by norm_num)]
  have hKt : weakK m (3 / 2) f ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hK
  have hKr : (weakK m (3 / 2) f).toReal ≤ K := by
    have := ENNReal.toReal_mono ENNReal.ofReal_ne_top hK
    rwa [ENNReal.toReal_ofReal hK0] at this
  have h1 : ∀ t ∈ Ioc (0 : ℝ) 1, m {a | t < f a} * ENNReal.ofReal (t ^ ((4 / 3 : ℝ) - 1)) ≤
      ENNReal.ofReal (I * t ^ (-(2 / 3 : ℝ))) := by
    intro t ht
    have hm : m {a | t < f a} ≤ ENNReal.ofReal I / ENNReal.ofReal t := by
      refine (measure_mono ?_).trans ((meas_ge_le_lintegral_div hf.ennreal_ofReal.aemeasurable
        (ε := ENNReal.ofReal t) ?_ ENNReal.ofReal_ne_top).trans ?_)
      · intro a ha
        exact ENNReal.ofReal_le_ofReal (le_of_lt ha)
      · simpa using ht.1
      · exact ENNReal.div_le_div_right hI _
    calc m {a | t < f a} * ENNReal.ofReal (t ^ ((4 / 3 : ℝ) - 1))
        ≤ ENNReal.ofReal I / ENNReal.ofReal t * ENNReal.ofReal (t ^ ((4 / 3 : ℝ) - 1)) :=
          mul_le_mul' hm le_rfl
      _ = ENNReal.ofReal (I * t ^ (-(2 / 3 : ℝ))) := by
          rw [← ENNReal.ofReal_div_of_pos ht.1, ← ENNReal.ofReal_mul (div_nonneg hI0 ht.1.le)]
          congr 1
          rw [show (4 / 3 : ℝ) - 1 = 1 / 3 by norm_num,
            show -(2 / 3 : ℝ) = 1 / 3 - 1 by norm_num, Real.rpow_sub ht.1, Real.rpow_one]
          ring
  have h2 : ∀ t ∈ Ioi (1 : ℝ), m {a | t < f a} * ENNReal.ofReal (t ^ ((4 / 3 : ℝ) - 1)) ≤
      ENNReal.ofReal (K ^ (3 / 2 : ℝ) * t ^ (-(7 / 6 : ℝ))) := by
    intro t ht
    have ht0 : 0 < t := lt_trans one_pos ht
    have hm := Auxiliary24.meas_lt_le_of_weakK (m := m) (p := 3 / 2) (by norm_num) hKt ht0
    have hset : {a | t < f a} = {a | t < |f a|} := by
      ext a
      simp [abs_of_nonneg (hf0 a)]
    rw [hset]
    calc m {a | t < |f a|} * ENNReal.ofReal (t ^ ((4 / 3 : ℝ) - 1))
        ≤ ENNReal.ofReal ((weakK m (3 / 2) f).toReal ^ (3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) *
            ENNReal.ofReal (t ^ ((4 / 3 : ℝ) - 1)) := mul_le_mul' hm le_rfl
      _ ≤ ENNReal.ofReal (K ^ (3 / 2 : ℝ) * t ^ (-(3 / 2 : ℝ))) *
            ENNReal.ofReal (t ^ ((4 / 3 : ℝ) - 1)) := by
          gcongr
      _ = ENNReal.ofReal (K ^ (3 / 2 : ℝ) * t ^ (-(7 / 6 : ℝ))) := by
          rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add ht0]
          norm_num
  calc ENNReal.ofReal (4 / 3) *
        ∫⁻ t in Ioi 0, m {a | t < f a} * ENNReal.ofReal (t ^ ((4 / 3 : ℝ) - 1))
      ≤ ENNReal.ofReal (4 / 3) *
        ((∫⁻ t in Ioc 0 1, m {a | t < f a} * ENNReal.ofReal (t ^ ((4 / 3 : ℝ) - 1))) +
          ∫⁻ t in Ioi 1, m {a | t < f a} * ENNReal.ofReal (t ^ ((4 / 3 : ℝ) - 1))) := by
        rw [← Ioc_union_Ioi_eq_Ioi zero_le_one]
        exact mul_le_mul' le_rfl (lintegral_union_le _ _ _)
    _ ≤ ENNReal.ofReal (4 / 3) *
        ((∫⁻ t in Ioc (0 : ℝ) 1, ENNReal.ofReal (I * t ^ (-(2 / 3 : ℝ)))) +
          ∫⁻ t in Ioi (1 : ℝ), ENNReal.ofReal (K ^ (3 / 2 : ℝ) * t ^ (-(7 / 6 : ℝ)))) := by
        exact mul_le_mul' le_rfl (add_le_add (setLIntegral_mono' measurableSet_Ioc h1)
          (setLIntegral_mono' measurableSet_Ioi h2))
    _ = ENNReal.ofReal (4 / 3 * (3 * I + 6 * K ^ (3 / 2 : ℝ))) := by
        rw [lintegral_Ioc_rpow hI0, lintegral_Ioi_rpow (by positivity),
          ← ENNReal.ofReal_add (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by norm_num)]

/-- The `L^(4/3)` norm of `J * μ_b` from its smoothed weak `L^(3/2)` norm: `‖J * μ_b‖_(4/3) ≤ (4/3 (3
+ 6 N^(3/2)))^(3/4) ξ_b^(-3/2)`. -/
theorem colTest_norm43 {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L b) {N : ℝ} (hN0 : 0 ≤ N)
    (hN : latticeWeakNorm L b (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L b (x - y)) ≤ ENNReal.ofReal N) :
    (∑' z, Auxiliary2525.colTest L (fun z => twoPoint L b z / ENNReal.ofReal (chiReal L b)) z ^
        (4 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) ≤
      ENNReal.ofReal ((4 / 3 * (3 + 6 * N ^ (3 / 2 : ℝ))) ^ (3 / 4 : ℝ) /
        corrLength L b ^ (3 / 2 : ℝ)) := by
  set ξ := corrLength L b with hξdef
  set f : (Fin 6 → ℤ) → ℝ := fun x => ∑' y, interaction L y * normalizedTwoPoint L b (x - y)
    with hfdef
  have hf0 : ∀ x, 0 ≤ f x := fun x => tsum_nonneg fun y =>
    mul_nonneg (Bridge.interaction_nonneg L y) (normalizedTwoPoint_nonneg L b _)
  have hcol : ∀ z, Auxiliary2525.colTest L (fun z => twoPoint L b z / ENNReal.ofReal (chiReal L b)) z =
      ENNReal.ofReal (f z) := by
    intro z
    rw [Auxiliary2525.colTest_apply, hfdef]
    dsimp only
    rw [ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg (Bridge.interaction_nonneg L y)
      (normalizedTwoPoint_nonneg L b _)) (Auxiliary2102.summable_interaction_mul L _)]
    refine tsum_congr fun y => ?_
    rw [ENNReal.ofReal_mul (Bridge.interaction_nonneg L y), Auxiliary2525.ofReal_normalizedTwoPoint hb]
  set m : Measure (Fin 6 → ℤ) := ENNReal.ofReal ((ξ ^ 6)⁻¹) • Measure.count with hm
  set F : (Fin 6 → ℤ) → ℝ := fun x => ξ ^ 6 * f x with hF
  have hF0 : ∀ x, 0 ≤ F x := fun x => mul_nonneg (by positivity) (hf0 x)
  have hFm : Measurable F := measurable_of_countable F
  have hmass : ∑' z, ENNReal.ofReal (f z) ≤ 1 := by
    have h := Auxiliary2525.colTest_norm L (Auxiliary2525.tsum_ofReal_interaction_le hL)
      (fun z => twoPoint L b z / ENNReal.ofReal (chiReal L b)) (q := 1) le_rfl
    simp only [ENNReal.rpow_one, div_one, hcol] at h
    refine h.trans (le_of_eq ?_)
    rw [Auxiliary2525.tsum_twoPoint_div hb (Auxiliary2525.chiReal_pos' hb), div_self (Auxiliary2525.chiReal_pos' hb).ne',
      ENNReal.ofReal_one]
  have hlint : ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
      ∫⁻ x, g x ∂m = ENNReal.ofReal ((ξ ^ 6)⁻¹) * ∑' x, g x := by
    intro g
    rw [hm, lintegral_smul_measure, lintegral_count, smul_eq_mul]
  have hI : ∫⁻ x, ENNReal.ofReal (F x) ∂m ≤ ENNReal.ofReal 1 := by
    rw [hlint, ENNReal.ofReal_one]
    calc ENNReal.ofReal ((ξ ^ 6)⁻¹) * ∑' x, ENNReal.ofReal (F x)
        = ∑' x, ENNReal.ofReal (f x) := by
          rw [← ENNReal.tsum_mul_left]
          refine tsum_congr fun x => ?_
          rw [← ENNReal.ofReal_mul (by positivity), hF]
          congr 1
          field_simp
      _ ≤ 1 := hmass
  have hσ : SigmaFinite m := by
    rw [Measure.sigmaFinite_iff_measure_singleton_lt_top]
    intro a
    rw [hm, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one]
    exact ENNReal.ofReal_lt_top
  have hK : weakK m (3 / 2) F ≤ ENNReal.ofReal N :=
    (Auxiliary24.weakK_le_weakN (by norm_num) hFm).trans hN
  have hmain := lintegral_rpow43_le hFm hF0 zero_le_one hN0 hI hK
  have hlhs : ∫⁻ x, ENNReal.ofReal (F x ^ (4 / 3 : ℝ)) ∂m =
      ENNReal.ofReal (ξ ^ 2) * ∑' z,
        Auxiliary2525.colTest L (fun z => twoPoint L b z / ENNReal.ofReal (chiReal L b)) z ^
          (4 / 3 : ℝ) := by
    rw [hlint, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun x => ?_
    rw [hcol, ENNReal.ofReal_rpow_of_nonneg (hf0 x) (by norm_num),
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (by positivity) : (0 : ℝ) ≤ (ξ ^ 6)⁻¹),
      ← ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ ξ ^ 2)]
    congr 1
    have h8 : (ξ ^ 6) ^ (4 / 3 : ℝ) = ξ ^ 8 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hξ.le, ← Real.rpow_natCast]
      norm_num
    rw [hF]
    dsimp only
    rw [Real.mul_rpow (by positivity) (hf0 x), h8]
    field_simp
  rw [hlhs, mul_one] at hmain
  have h1 := Auxiliary2525.le_ofReal_div_of_mul_le (by positivity) hmain
  refine (ENNReal.rpow_le_rpow h1 (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  congr 1
  rw [Real.div_rpow (by positivity) (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hξ.le]
  norm_num

open Auxiliary2525 in
/-- The test of a row with a translation-invariant kernel: `J ⋆ (K_r ⋆ (J * K_c))` is the
correlation of `J * K_r` and `J * K_c`. -/
theorem rowTest_eq_corr (L : ℕ) (Kr Kc : (Fin 6 → ℤ) → ℝ≥0∞) (z : Fin 6 → ℤ) :
    rowTest L (fun y => ∑' u, Kr u * colTest L Kc (u + y)) z =
      ∑' v, colTest L Kr v * colTest L Kc (v + z) := by
  rw [rowTest_apply]
  simp_rw [colTest_apply L Kr, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  conv_rhs => rw [tsum_comm]
  refine tsum_congr fun a => ?_
  symm
  rw [← (Equiv.addRight a).tsum_eq]
  refine tsum_congr fun u => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right]
  rw [mul_assoc]
  congr 3
  abel

open Auxiliary2525 in
/-- A row with a translation-invariant kernel, both kernels smoothed by `J`. -/
theorem termR1J {L : ℕ} {β : ℝ≥0} {m : ℕ} (hm : 1 ≤ m) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) {cT X : ℝ}
    (hκdef : κ = ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2)
    (tree : ∀ G : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, G x < ⊤) →
      κ * (∫⁻ p, testedSum G p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
        ENNReal.ofReal cT * (∑' z, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) (c Kr Kc : (Fin 6 → ℤ) → ℝ≥0∞)
    (hr : ∀ C a x, ρ C a x ≤ Kr (x - a)) (hc : ∀ y, c y ≤ Kc y)
    {p q : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q) (hpq : 1 / p + 1 / q = 1 + 1 / 2)
    (hX : (∑' u, colTest L Kr u ^ p) ^ (1 / p) * (∑' u, colTest L Kc u ^ q) ^ (1 / q) ≤
      ENNReal.ofReal X) :
    (∫⁻ p, sourceRowRate L β ρ (colTest L c) p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
      ENNReal.ofReal cT * ENNReal.ofReal X := by
  set F : (Fin 6 → ℤ) → ℝ≥0∞ := fun y => ∑' u, Kr u * colTest L Kc (u + y) with hFdef
  refine term_le hm hκ tree _ (rowTest L F) (fun pt => ?_) ?_
  · rw [hκdef]
    refine sourceRowRate_le_testedSum L β ρ _ F (fun C a w => ?_) pt.1 pt.2
    calc ∑' x, ρ C a x * colTest L c (x - w)
        ≤ ∑' x, Kr (x - a) * colTest L Kc (x - w) :=
          tsum_le_tsum fun x => mul_le_mul' (hr C a x) (colTest_mono L hc _)
      _ = F (a - w) := by
          rw [hFdef, ← (Equiv.addRight a).tsum_eq]
          refine tsum_congr fun u => ?_
          simp only [Equiv.coe_addRight, add_sub_cancel_right]
          congr 2
          abel
  · have hrow : rowTest L F = fun z => ∑' v, colTest L Kr v * colTest L Kc (v + z) :=
      funext fun z => rowTest_eq_corr L Kr Kc z
    rw [hrow]
    exact (corr_young (colTest L Kr) (colTest L Kc) hp hq (r := 2) (by norm_num) hpq).trans hX

open Auxiliary2525 in
/-- An error row, with the exterior kernel smoothed by `J`. -/
theorem termR2J {L : ℕ} {β : ℝ≥0} {m : ℕ} (hm : 1 ≤ m) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) {cT X e : ℝ}
    (hκdef : κ = ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2)
    (tree : ∀ G : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, G x < ⊤) →
      κ * (∫⁻ p, testedSum G p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
        ENNReal.ofReal cT * (∑' z, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    (hJ : ∑' x, ENNReal.ofReal (interaction L x) ≤ 1)
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) (c K : (Fin 6 → ℤ) → ℝ≥0∞)
    (E : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (hr : ∀ C a x, ρ C a x ≤ K (x - a)) (hrE : ∀ C a x, ρ C a x ≤ E C a x)
    (hE : ∀ C a, (∑' x, E C a x ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal e)
    (hc : ∀ y, c y ≤ K y) (hK1 : ∑' u, K u ≤ 1)
    (hX : ENNReal.ofReal e ^ (1 / 2 : ℝ) * (∑' u, colTest L K u ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤
      ENNReal.ofReal X) :
    (∫⁻ p, sourceRowRate L β ρ (colTest L c) p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
      ENNReal.ofReal cT * ENNReal.ofReal X := by
  set g := colTest L K with hg
  set F : (Fin 6 → ℤ) → ℝ≥0∞ := fun y => ENNReal.ofReal e ^ (1 / 2 : ℝ) *
    (∑' u, K u ^ (2 / 3 : ℝ) * g (u + y) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) with hFdef
  refine term_le hm hκ tree _ (rowTest L F) (fun pt => ?_) ?_
  · rw [hκdef]
    refine sourceRowRate_le_testedSum L β ρ _ F (fun C a w => ?_) pt.1 pt.2
    have hpt : ∀ x, ρ C a x ≤ K (x - a) ^ (1 / 2 : ℝ) * E C a x ^ (1 / 2 : ℝ) := by
      intro x
      rw [← ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
      have h := ENNReal.rpow_le_rpow (mul_le_mul' (hr C a x) (hrE C a x))
        (by norm_num : (0 : ℝ) ≤ 1 / 2)
      refine le_trans (le_of_eq ?_) h
      rw [← sq, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      norm_num
    have hE4 : (∑' x, E C a x ^ (2 : ℝ)) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal e ^ (1 / 2 : ℝ) := by
      have := ENNReal.rpow_le_rpow (hE C a) (by norm_num : (0 : ℝ) ≤ 1 / 2)
      rwa [← ENNReal.rpow_mul, show (1 / 2 : ℝ) * (1 / 2) = 1 / 4 by norm_num] at this
    calc ∑' x, ρ C a x * colTest L c (x - w)
        ≤ ∑' x, K (x - a) ^ (1 / 2 : ℝ) * E C a x ^ (1 / 2 : ℝ) * g (x - w) :=
          tsum_le_tsum fun x => mul_le_mul' (hpt x) (colTest_mono L hc _)
      _ ≤ (∑' x, E C a x ^ (2 : ℝ)) ^ (1 / 4 : ℝ) *
            (∑' x, K (x - a) ^ (2 / 3 : ℝ) * g (x - w) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
          have := tsum_sqrt_holder (fun x => K (x - a)) (E C a) (fun x => g (x - w))
          simpa only using this
      _ ≤ F (a - w) := by
          rw [hFdef]
          refine mul_le_mul' hE4 (le_of_eq ?_)
          congr 1
          rw [← (Equiv.addRight a).tsum_eq]
          refine tsum_congr fun u => ?_
          simp only [Equiv.coe_addRight, add_sub_cancel_right]
          congr 3
          abel
  · refine (rowTest_norm L hJ F).trans ?_
    refine le_trans ?_ hX
    have hc' : ∑' y, F y ^ (2 : ℝ) = (ENNReal.ofReal e ^ (1 / 2 : ℝ)) ^ (2 : ℝ) *
        ∑' y, ((∑' u, K u ^ (2 / 3 : ℝ) * g (u + y) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)) ^ (2 : ℝ) := by
      rw [← ENNReal.tsum_mul_left]
      exact tsum_congr fun y => ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)
    rw [hc', ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, ENNReal.rpow_one]
    refine mul_le_mul' le_rfl ((err_test_norm K g).trans ?_)
    calc (∑' u, K u) ^ (1 / 2 : ℝ) * (∑' u, g u ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)
        ≤ 1 * (∑' u, g u ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
          refine mul_le_mul' ?_ le_rfl
          simpa using ENNReal.rpow_le_rpow hK1 (by norm_num : (0 : ℝ) ≤ 1 / 2)
      _ = _ := one_mul _

open Auxiliary2525 in
/-- The eight tested rows other than bulk-bulk, from kernel bounds on the three arms, with the
`L^(4/3)` norms of the smoothed kernels `J * K₀`, `J * K₁`. -/
theorem rows_sum43 {L : ℕ} {β : ℝ≥0} {m : ℕ} (hm : 1 ≤ m) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤)
    {cT a b e : ℝ} (hcT : 0 ≤ cT) (ha : 0 ≤ a) (hb : 0 ≤ b) (he : 0 ≤ e)
    (hκdef : κ = ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2)
    (tree : ∀ G : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, G x < ⊤) →
      κ * (∫⁻ p, testedSum G p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
        ENNReal.ofReal cT * (∑' z, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ))
    (hJ : ∑' x, ENNReal.ofReal (interaction L x) ≤ 1)
    (arm : Fin 3 → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (K₀ K₁ : (Fin 6 → ℤ) → ℝ≥0∞)
    (E : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (h0 : ∀ A x y, arm 0 A x y ≤ K₀ (y - x)) (h1 : ∀ i A x y, arm i A x y ≤ K₁ (y - x))
    (h2 : ∀ A x y, arm 2 A x y ≤ E A x y)
    (n1K1 : ∑' y, K₁ y ≤ 1)
    (nc0 : (∑' y, colTest L K₀ y ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) ≤ ENNReal.ofReal a)
    (nc1 : (∑' y, colTest L K₁ y ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) ≤ ENNReal.ofReal b)
    (nE : ∀ A x, (∑' y, E A x y ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal e) :
    (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else
      (∫⁻ p, sourceRowRate L β (arm i)
        (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm j ∅ 0 (z - x)) p.1 p.2 ^ m
          ∂rootedLaw L β) ^ (1 / (m : ℝ))) ≤
      ENNReal.ofReal (cT * (3 * (a * b) + 2 * e + 3 * (e ^ (1 / 2 : ℝ) * b))) := by
  have hcol : ∀ j : Fin 3, (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm j ∅ 0 (z - x))
      = colTest L (arm j ∅ 0) := fun j => funext fun z => (colTest_apply L _ z).symm
  simp only [hcol]
  set A := a * b
  set B := e ^ (1 / 2 : ℝ) * b
  have hc1 : ∀ j y, arm j ∅ 0 y ≤ K₁ y := fun j y => by simpa using h1 j ∅ 0 y
  have hc2 : ∀ y, arm 2 ∅ 0 y ≤ E ∅ 0 y := fun y => h2 ∅ 0 y
  have hc0 : ∀ y, arm 0 ∅ 0 y ≤ K₀ y := fun y => by simpa using h0 ∅ 0 y
  have e43 : (1 : ℝ) / (4 / 3) = 3 / 4 := by norm_num
  have hA1 : (∑' u, colTest L K₀ u ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) *
      (∑' u, colTest L K₁ u ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) ≤ ENNReal.ofReal A := by
    rw [ENNReal.ofReal_mul ha]
    exact mul_le_mul' nc0 nc1
  have hA2 : (∑' u, colTest L K₁ u ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) *
      (∑' u, colTest L K₀ u ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) ≤ ENNReal.ofReal A := by
    rw [mul_comm]; exact hA1
  have hE1 : ∀ i : Fin 3, (∑' u, K₁ u ^ (1 : ℝ)) ^ (1 / 1 : ℝ) *
      (∑' u, E ∅ 0 u ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal e := by
    intro _
    simp only [ENNReal.rpow_one, div_one]
    calc (∑' u, K₁ u) * (∑' u, E ∅ 0 u ^ (2 : ℝ)) ^ (1 / 2 : ℝ)
        ≤ 1 * ENNReal.ofReal e := mul_le_mul' n1K1 (nE ∅ 0)
      _ = _ := one_mul _
  have hB : ENNReal.ofReal e ^ (1 / 2 : ℝ) * (∑' u, colTest L K₁ u ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) ≤
      ENNReal.ofReal B := by
    rw [ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_rpow_of_nonneg he (by norm_num)]
    refine mul_le_mul' le_rfl ?_
    rw [e43] at nc1
    exact nc1
  have t00 := termR1J hm hκ hκdef tree (arm 0) (arm 0 ∅ 0) K₀ K₁ h0 (hc1 0)
    (p := 4 / 3) (q := 4 / 3) (by norm_num) (by norm_num) (by norm_num) hA1
  have t01 := termR1J hm hκ hκdef tree (arm 0) (arm 1 ∅ 0) K₀ K₁ h0 (hc1 1)
    (p := 4 / 3) (q := 4 / 3) (by norm_num) (by norm_num) (by norm_num) hA1
  have t10 := termR1J hm hκ hκdef tree (arm 1) (arm 0 ∅ 0) K₁ K₀ (h1 1) hc0
    (p := 4 / 3) (q := 4 / 3) (by norm_num) (by norm_num) (by norm_num) hA2
  have t02 := termR1 hm hκ hκdef tree hJ (arm 0) (arm 2 ∅ 0) K₁ (E ∅ 0) (h1 0) hc2
    (p := 1) (q := 2) le_rfl (by norm_num) (by norm_num) (hE1 0)
  have t12 := termR1 hm hκ hκdef tree hJ (arm 1) (arm 2 ∅ 0) K₁ (E ∅ 0) (h1 1) hc2
    (p := 1) (q := 2) le_rfl (by norm_num) (by norm_num) (hE1 1)
  have t2 : ∀ j : Fin 3, _ := fun j => termR2J hm hκ hκdef tree hJ (arm 2) (arm j ∅ 0) K₁ E
    (h1 2) h2 nE (hc1 j) n1K1 hB
  have hA : 0 ≤ A := by positivity
  have hB0 : 0 ≤ B := by positivity
  have p1 : 0 ≤ cT * A := mul_nonneg hcT hA
  have p2 : 0 ≤ cT * e := mul_nonneg hcT he
  have p3 : 0 ≤ cT * B := mul_nonneg hcT hB0
  have key : ENNReal.ofReal (cT * A) + ENNReal.ofReal (cT * A) + ENNReal.ofReal (cT * e) +
      (ENNReal.ofReal (cT * A) + 0 + ENNReal.ofReal (cT * e)) + (ENNReal.ofReal (cT * B) +
        ENNReal.ofReal (cT * B) + ENNReal.ofReal (cT * B)) =
      ENNReal.ofReal (cT * (3 * A + 2 * e + 3 * B)) := by
    rw [add_zero, ← ENNReal.ofReal_add p1 p1, ← ENNReal.ofReal_add (add_nonneg p1 p1) p2,
      ← ENNReal.ofReal_add p1 p2, ← ENNReal.ofReal_add p3 p3,
      ← ENNReal.ofReal_add (add_nonneg p3 p3) p3,
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg p1 p1) p2) (add_nonneg p1 p2),
      ← ENNReal.ofReal_add (add_nonneg (add_nonneg (add_nonneg p1 p1) p2) (add_nonneg p1 p2))
        (add_nonneg (add_nonneg p3 p3) p3)]
    congr 1
    ring
  have hsum : ∀ f : Fin 3 → Fin 3 → ℝ≥0∞,
      (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else f i j) =
        f 0 0 + f 0 1 + f 0 2 + (f 1 0 + 0 + f 1 2) + (f 2 0 + f 2 1 + f 2 2) := by
    intro f
    simp only [Fin.sum_univ_three]
    rfl
  refine le_trans (le_of_eq (hsum (fun i j => (∫⁻ p, sourceRowRate L β (arm i)
    (colTest L (arm j ∅ 0)) p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ))))) ?_
  rw [← key]
  simp only [ENNReal.ofReal_mul hcT]
  gcongr
  all_goals first | exact t2 0 | exact t2 1 | exact t2 2

end Auxiliary2618
end Z6
