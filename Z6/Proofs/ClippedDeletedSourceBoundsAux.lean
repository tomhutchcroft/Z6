module

public import Mathlib
public import Z6.Defs.Sec5
import Z6.Concentration.FirstEdge
import Z6.External.YoungConvolution
import Z6.External.WeakLp
import Z6.Proofs.SmoothedPivotalGoodPartBound
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.LatticeWeakConvolutionPowerBound

/-!
# Norm estimates for the exceptional source

We allow polynomial losses in the coupling before interpolation.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary430

abbrev Site := Fin 6 → ℤ

private lemma lp_one (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x) :
    eLpNorm f 1 Measure.count = ∑' x, ENNReal.ofReal (f x) := by
  rw [eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable f).aestronglyMeasurable,
    lintegral_count]
  exact tsum_congr fun x => by rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hf x)]

private lemma mass_one (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x) (hs : Summable f)
    (he : ∑' x, f x = 1) : eLpNorm f 1 Measure.count = 1 := by
  rw [lp_one f hf, ← ENNReal.ofReal_tsum_of_nonneg hf hs, he, ENNReal.ofReal_one]

private lemma scaled_lp {s : ℝ} (hs : 0 < s) (p : ℝ≥0∞) (f : Site → ℝ) :
    eLpNorm (s • f) p (ENNReal.ofReal s⁻¹ • Measure.count) =
      ENNReal.ofReal (s ^ (1 - p.toReal⁻¹)) * eLpNorm f p Measure.count := by
  rw [eLpNorm_const_smul, eLpNorm_smul_measure_of_ne_zero (by positivity),
    Real.eNorm_eq_ofReal_abs, abs_of_pos hs, smul_eq_mul, ← mul_assoc, one_div,
    ENNReal.toReal_inv, ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
    ← ENNReal.ofReal_mul hs.le, Real.inv_rpow hs.le, Real.rpow_sub hs, Real.rpow_one, div_eq_mul_inv]

-- Layer cake as in Z6.Proofs.LatticeWeakConvolutionPowerBound, with exponent 10/7.
private lemma tail (k : ℝ) (hk : 0 ≤ k) :
    ∫⁻ t in Set.Ioi (1 : ℝ), ENNReal.ofReal (k * t ^ (-15 / 14 : ℝ)) =
      ENNReal.ofReal (k * 14) := by
  have hint : IntegrableOn (fun t : ℝ => t ^ (-15 / 14 : ℝ)) (Set.Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by norm_num) one_pos
  rw [← ofReal_integral_eq_lintegral_ofReal (hint.const_mul k)
    (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => by
      have : 0 < t := zero_lt_one.trans ht
      simp only [Pi.zero_apply]
      positivity)]
  rw [integral_const_mul, integral_Ioi_rpow_of_lt (by norm_num) one_pos]
  norm_num

private lemma strong (m : Measure Site) [SigmaFinite m] (f : Site → ℝ)
    {A : ℝ} (ha : 1 ≤ A) (hm : eLpNorm f 1 m ≤ 1)
    (hw : weakN m (3 / 2) f ^ 3 ≤ ENNReal.ofReal A) :
    eLpNorm f (ENNReal.ofReal (10 / 7)) m ≤ ENNReal.ofReal (30 * A) := by
  have hf := measurable_of_countable f
  have ha0 : 0 < A := zero_lt_one.trans_le ha
  have hm' := (hm.trans_lt ENNReal.one_lt_top).ne
  have hk : weakK m (3 / 2) f ^ 3 ≤ ENNReal.ofReal A :=
    (ENNReal.pow_le_pow_left (Auxiliary24.weakK_le_weakN (by norm_num) hf)).trans hw
  have hk' : weakK m (3 / 2) f ≠ ⊤ := by
    intro e
    rw [e, ENNReal.top_pow (by decide)] at hk
    exact ENNReal.ofReal_ne_top (top_unique hk)
  have hkA : (weakK m (3 / 2) f).toReal ^ (3 / 2 : ℝ) ≤ A := by
    have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hk
    rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal ha0.le] at h
    apply (pow_le_pow_iff_left₀ (by positivity) ha0.le (by decide : 2 ≠ 0)).mp
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_mul ENNReal.toReal_nonneg,
      show 3 / 2 * ((2 : ℕ) : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
    exact h.trans (by nlinarith)
  have h1 : (∫⁻ t in Set.Ioc (0 : ℝ) 1, m {x | t < |f x|} *
      ENNReal.ofReal (t ^ (10 / 7 - 1 : ℝ))) ≤ ENNReal.ofReal (1 * (3 * 1 ^ (1 / 3 : ℝ))) := by
    rw [← Auxiliary220.lintegral_head one_pos zero_le_one]
    refine setLIntegral_mono' measurableSet_Ioc fun t ht => ?_
    have ht0 := ht.1
    refine (mul_le_mul' (Auxiliary220.meas_lt_le_markov hf hm' ht0) le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    rw [div_mul_eq_mul_div, mul_div_assoc, ← Real.rpow_sub_one ht0.ne']
    exact mul_le_mul (by simpa using ENNReal.toReal_mono ENNReal.one_ne_top hm)
      (Real.rpow_le_rpow_of_exponent_ge ht0 ht.2 (by norm_num)) (by positivity) zero_le_one
  have h2 : (∫⁻ t in Set.Ioi (1 : ℝ), m {x | t < |f x|} *
      ENNReal.ofReal (t ^ (10 / 7 - 1 : ℝ))) ≤ ENNReal.ofReal (A * 14) := by
    rw [← tail A ha0.le]
    refine setLIntegral_mono' measurableSet_Ioi fun t ht => ?_
    have ht0 := zero_lt_one.trans (show 1 < t from ht)
    refine (mul_le_mul' (Auxiliary24.meas_lt_le_of_weakK (by norm_num) hk' ht0) le_rfl).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add ht0,
      show -(3 / 2 : ℝ) + (10 / 7 - 1) = -15 / 14 by norm_num]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hkA (by positivity))
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    ENNReal.toReal_ofReal (by norm_num)]
  simp_rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num : (0:ℝ) ≤ 10/7)]
  rw [lintegral_rpow_eq_lintegral_meas_lt_mul m (Eventually.of_forall fun x => abs_nonneg _)
    hf.abs.aemeasurable (by norm_num : (0 : ℝ) < 10 / 7),
    ← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0:ℝ) ≤ 1)]
  refine (ENNReal.rpow_le_rpow (mul_le_mul' le_rfl
    ((lintegral_union_le _ _ _).trans (add_le_add h1 h2))) (by norm_num)).trans ?_
  rw [← ENNReal.ofReal_add (by positivity) (by positivity), ← ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), Real.one_rpow]
  apply ENNReal.ofReal_le_ofReal
  exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num : (1:ℝ)/(10/7) ≤ 1)).trans
    (by rw [Real.rpow_one]; linarith)

private lemma interpolate (m : Measure Site) (f : Site → ℝ) :
    eLpNorm f 2 m ≤ eLpNorm f 1 m ^ (1 / 6 : ℝ) *
      eLpNorm f (ENNReal.ofReal (5 / 2)) m ^ (5 / 6 : ℝ) := by
  have hf := (measurable_of_countable f).aestronglyMeasurable (μ := m)
  have h := ENNReal.lintegral_mul_le_Lp_mul_Lq m
    (show (3 : ℝ).HolderConjugate (3 / 2) by rw [Real.holderConjugate_iff]; norm_num)
    (measurable_of_countable (fun x => ‖f x‖ₑ ^ (1/3 : ℝ))).aemeasurable
    (measurable_of_countable (fun x => ‖f x‖ₑ ^ (5/3 : ℝ))).aemeasurable
  simp only [Pi.mul_apply, ← ENNReal.rpow_add_of_nonneg _ _ (by norm_num : (0:ℝ) ≤ 1/3)
    (by norm_num : (0:ℝ) ≤ 5/3), ← ENNReal.rpow_mul,
    show (1:ℝ)/3 + 5/3 = 2 by norm_num, show (1:ℝ)/3 * 3 = 1 by norm_num,
    show (5:ℝ)/3 * (3/2) = 5/2 by norm_num, ENNReal.rpow_one] at h
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num) hf,
    eLpNorm_one_eq_lintegral_eNorm hf,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simp) ENNReal.ofReal_ne_top hf,
    ENNReal.toReal_ofReal (by norm_num), ENNReal.toReal_ofNat]
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num)]
  simp only [← ENNReal.rpow_mul]
  norm_num

private lemma translate (f : Site → ℝ) (p : ℝ≥0∞) (hp : p ≠ 0) (ht : p ≠ ⊤) (u : Site) :
    eLpNorm (fun x => f (x + u)) p Measure.count = eLpNorm f p Measure.count := by
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp ht (measurable_of_countable _).aestronglyMeasurable,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal hp ht (measurable_of_countable _).aestronglyMeasurable,
    lintegral_count, lintegral_count]
  exact congrArg (· ^ (1 / p.toReal)) ((Equiv.addRight u).tsum_eq fun x => ‖f x‖ₑ ^ p.toReal)

private lemma atom {s χ A : ℝ} (hs : 0 < s) (hχ : 1 ≤ χ) (ha : 1 ≤ A)
    (hb : s ≤ A * χ ^ 3) :
    eLpNorm (s • ({0} : Set Site).indicator (fun _ => χ⁻¹)) (ENNReal.ofReal (10/7))
      (ENNReal.ofReal s⁻¹ • Measure.count) ≤ ENNReal.ofReal A := by
  have hχ0 : 0 < χ := zero_lt_one.trans_le hχ
  have ha0 : 0 < A := zero_lt_one.trans_le ha
  rw [scaled_lp hs, eLpNorm_indicator_const (measurableSet_singleton _).nullMeasurableSet
    (by simp) ENNReal.ofReal_ne_top, Measure.count_singleton, ENNReal.one_rpow, mul_one,
    Real.eNorm_eq_ofReal_abs, abs_of_pos (by positivity), ENNReal.toReal_ofReal (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [← div_eq_mul_inv, div_le_iff₀ hχ0]
  calc
    _ ≤ (A * χ ^ 3) ^ (1 - (10 / 7 : ℝ)⁻¹) := Real.rpow_le_rpow hs.le hb (by norm_num)
    _ = A ^ (1 - (10 / 7 : ℝ)⁻¹) * χ ^ (9 / 10 : ℝ) := by
      rw [Real.mul_rpow ha0.le (by positivity), ← Real.rpow_natCast χ 3, ← Real.rpow_mul hχ0.le]
      norm_num
    _ ≤ A * χ := mul_le_mul
      ((Real.rpow_le_rpow_of_exponent_le ha (by norm_num : 1 - (10 / 7 : ℝ)⁻¹ ≤ 1)).trans_eq
        (Real.rpow_one _))
      ((Real.rpow_le_rpow_of_exponent_le hχ (by norm_num : (9 / 10 : ℝ) ≤ 1)).trans_eq
        (Real.rpow_one _)) (by positivity) ha0.le

private lemma mu_lp {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ) ≤ 2)
    (hχ : 1 ≤ chiReal L β) {s A : ℝ} (hs : 0 < s) (ha : 1 ≤ A)
    (hatom : s ≤ A * chiReal L β ^ 3)
    (hF : eLpNorm (s • (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)))
      (ENNReal.ofReal (10/7)) (ENNReal.ofReal s⁻¹ • Measure.count) ≤ ENNReal.ofReal (30*A)) :
    eLpNorm (s • normalizedTwoPoint L β) (ENNReal.ofReal (10/7))
      (ENNReal.ofReal s⁻¹ • Measure.count) ≤ ENNReal.ofReal (61*A) := by
  let F := fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)
  let d := ({0} : Set Site).indicator (fun _ => (chiReal L β)⁻¹)
  have hA : 0 < A := zero_lt_one.trans_le ha
  have h1 : 1 ≤ ENNReal.ofReal (10/7) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hle : ∀ x, ‖(s • normalizedTwoPoint L β) x‖ ≤ (s • d + (2:ℝ) • (s • F)) x := by
    intro x
    have hf : 0 ≤ F x := tsum_nonneg fun y =>
      mul_nonneg (Bridge.interaction_nonneg L y) (normalizedTwoPoint_nonneg L β _)
    have h := first_edge_bound L β x
    rw [show (if x = 0 then (chiReal L β)⁻¹ else 0) = d x by
      by_cases hx : x = 0 <;> simp [d, hx]] at h
    change normalizedTwoPoint L β x ≤ d x + (β:ℝ) * F x at h
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, Pi.add_apply,
      abs_of_nonneg (mul_nonneg hs.le (normalizedTwoPoint_nonneg L β x))]
    rw [mul_left_comm (2 : ℝ), ← mul_add]
    exact mul_le_mul_of_nonneg_left (h.trans (by gcongr)) hs.le
  refine (eLpNorm_mono_real (measurable_of_countable _).aestronglyMeasurable hle).trans
    ((eLpNorm_add_le h1).trans ?_)
  rw [eLpNorm_const_smul (2:ℝ), Real.eNorm_eq_ofReal_abs, abs_of_pos (by norm_num)]
  refine (add_le_add (atom hs hχ ha hatom) (mul_le_mul' le_rfl hF)).trans_eq ?_
  rw [← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_add hA.le (by positivity)]
  congr 1
  ring

private lemma young {s A G : ℝ} (hs : 0 < s) (ha : 0 < A) (hg : 0 < G)
    (F μ f : Site → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hle : ∀ x, f x ≤ G⁻¹ * ∑' y, F y * μ (x - y))
    (hF : eLpNorm (s • F) (ENNReal.ofReal (10/7)) (ENNReal.ofReal s⁻¹ • Measure.count) ≤
      ENNReal.ofReal (30*A))
    (hμ : eLpNorm (s • μ) (ENNReal.ofReal (10/7)) (ENNReal.ofReal s⁻¹ • Measure.count) ≤
      ENNReal.ofReal (61*A)) :
    eLpNorm (s • f) (ENNReal.ofReal (5/2)) (ENNReal.ofReal s⁻¹ • Measure.count) ≤
      ENNReal.ofReal (G⁻¹ * (30*A * (61*A))) := by
  let m : Measure Site := ENNReal.ofReal s⁻¹ • Measure.count
  let g := convolution (s • F) (s • μ) (ContinuousLinearMap.mul ℝ ℝ) m
  have h1 : 1 ≤ ENNReal.ofReal (10/7) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have h2 : 1 ≤ ENNReal.ofReal (5/2) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by norm_num)
  have hy := Auxiliary220.young_m (inv_pos.mpr hs) h1 h1 h2
    (Auxiliary220.hmix (by norm_num) (by norm_num) (by norm_num) (by norm_num)) (s • F) (s • μ)
  have h : ∀ x, ‖(s • f) x‖ ≤ (G⁻¹ • g) x := by
    intro x
    simp only [Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hs.le (hf x))]
    have he : g x = s * ∑' y, F y * μ (x-y) := by
      unfold g m
      rw [Auxiliary220.convolution_eq_tsum (by positivity)]
      simp only [Pi.smul_apply, smul_eq_mul, mul_mul_mul_comm s (F _) s, tsum_mul_left]
      field_simp
    rw [he, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (hle x) hs.le
  refine (eLpNorm_mono_real (measurable_of_countable _).aestronglyMeasurable h).trans ?_
  rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal_abs, abs_of_pos (by positivity),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity : 0 ≤ 30*A)]
  exact mul_le_mul' le_rfl (hy.trans (mul_le_mul' hF hμ))

private lemma space_scale {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : 0 < (β : ℝ)) {D : ℝ} (hd : continuumC4 ≤ D)
    (hd₁ : flowLambda L β ≤ 1) :
    0 < corrLength L β ^ 6 ∧ corrLength L β ^ 6 ≤
      D * flowLambda L β ^ (-4:ℝ) * chiReal L β ^ 3 := by
  have hβ' : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hS := flowS_pos hL hb hβ'
  have hd₀ := flowLambda_pos hL hb hβ'
  have hv := Auxiliary521.flowV_le_one hβ
  have hv₀ := flowV_pos hβ'
  have hC : 0 < continuumC4 := by unfold continuumC4; have := Real.pi_pos; positivity
  have he : corrLength L β ^ 6 = flowS L β ^ 3 * chiReal L β ^ 3 := by
    rw [show 6 = 2 * 3 by decide, pow_mul, corrLength_sq, ← mul_pow, flowS,
      div_mul_cancel₀ _ hχ.ne']
  rw [he]
  refine ⟨by positivity, mul_le_mul_of_nonneg_right ?_ (by positivity)⟩
  calc flowS L β ^ 3 ≤ continuumC4 / flowLambda L β := by
          rw [le_div_iff₀ hd₀, flowLambda]
          have h : flowV L β ^ 2 ≤ 1 := by nlinarith
          convert mul_le_mul_of_nonneg_left h hC.le using 1
          · field_simp
          · ring
    _ ≤ D * flowLambda L β ^ (-4:ℝ) := by
          rw [div_eq_mul_inv, ← Real.rpow_neg_one]
          exact mul_le_mul hd (Real.rpow_le_rpow_of_exponent_ge hd₀ hd₁ (by norm_num))
            (by positivity) (hC.le.trans hd)

private lemma combine {C₃ d c G D P : ℝ} (hC : 0 < C₃) (hd : 0 < d) (hd1 : d ≤ 1)
    (hc : 0 < c) (hD : 0 < D) (hG : c * d ^ (0.287 : ℝ) ≤ G) :
    let A := D * d ^ (-4:ℝ)
    ENNReal.ofReal (C₃ * d ^ (6*P+45)) ^ (1/6 : ℝ) *
      ENNReal.ofReal (G⁻¹ * (30*A * (61*A))) ^ (5/6 : ℝ) ≤
      ENNReal.ofReal (C₃ ^ (1/6 : ℝ) * (c⁻¹ * (30*D * (61*D))) ^ (5/6 : ℝ) * d ^ P) := by
  intro A
  have hg : c * d ≤ G := by
    apply le_trans _ hG
    exact mul_le_mul_of_nonneg_left ((Real.rpow_one d).symm.le.trans
      (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num))) hc.le
  have h : G⁻¹ * (30*A * (61*A)) ≤ c⁻¹ * (30*D * (61*D)) * d ^ (-9:ℝ) := by
    refine (mul_le_mul_of_nonneg_right (inv_anti₀ (by positivity) hg) (by unfold A; positivity)).trans_eq ?_
    rw [mul_inv, ← Real.rpow_neg_one d, show (-9:ℝ) = -1 + (-4) + (-4) by norm_num,
      Real.rpow_add hd, Real.rpow_add hd]
    unfold A
    ring
  refine (mul_le_mul' le_rfl (ENNReal.rpow_le_rpow (ENNReal.ofReal_le_ofReal h)
    (by norm_num : (0:ℝ) ≤ 5/6))).trans_eq ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num), ← ENNReal.ofReal_mul (by positivity),
    Real.mul_rpow hC.le (by positivity), Real.mul_rpow (by positivity : 0 ≤ c⁻¹ * (30*D * (61*D)))
      (by positivity), ← Real.rpow_mul hd.le, ← Real.rpow_mul hd.le, mul_mul_mul_comm,
    ← Real.rpow_add hd, show (6*P+45)*(1/6) + -9*(5/6) = P by ring]

/-- The exceptional mass and pointwise tree bound give the scaled error estimate. -/
theorem error_norm {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : 0 < (β : ℝ)) (hb2 : (β : ℝ) ≤ 2)
    {C₃ D c P : ℝ} (hC : 0 < C₃) (hc : 0 < c) (hD : 1 ≤ D) (hDc : continuumC4 ≤ D)
    (hd1 : flowLambda L β ≤ 1) (hG : c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β)
    (hw : latticeWeakNorm L β (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)) ^ 3 ≤
        ENNReal.ofReal (D * flowLambda L β ^ (-4:ℝ)))
    (u : Site) (f : Site → ℝ) (hf : ∀ x, 0 ≤ f x)
    (hm : ∑' x, ENNReal.ofReal (f x) ≤ ENNReal.ofReal (C₃ * flowLambda L β ^ (6*P+45)))
    (hle : ∀ v, f v ≤ (flowG L β)⁻¹ * (∑' x : Site,
      (∑' y, interaction L y * normalizedTwoPoint L β (x-y)) * normalizedTwoPoint L β (v-u-x))) :
    scaledNorm L β 2 f ≤ ENNReal.ofReal
      (C₃ ^ (1/6 : ℝ) * (c⁻¹ * (30*D * (61*D))) ^ (5/6 : ℝ) * flowLambda L β ^ P) := by
  have hβ' : ENNReal.ofReal (β:ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hd := flowLambda_pos hL hb hβ'
  have hg := (mul_pos hc (Real.rpow_pos_of_pos hd _)).trans_le hG
  let s := corrLength L β ^ 6
  let A := D * flowLambda L β ^ (-4:ℝ)
  let m : Measure Site := ENNReal.ofReal s⁻¹ • Measure.count
  let F := fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)
  let : SigmaFinite m := Auxiliary426.sigmaFinite_scaled _ ENNReal.ofReal_ne_top
  have ha : 1 ≤ A := one_le_mul_of_one_le_of_one_le hD
    (by simpa using Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num : (-4:ℝ) ≤ 0))
  obtain ⟨hs, ht⟩ := space_scale hL hβ hb hDc hd1
  have hF1 : eLpNorm (s • F) 1 m ≤ 1 := by
    have hy := eLpNorm_convolution_le (p := 1) (q := 1) (r := 1) le_rfl le_rfl le_rfl
      (by simp) (interaction L) (normalizedTwoPoint L β)
    rw [mass_one _ (Bridge.interaction_nonneg L) (Bridge.summable_interaction L)
      (Auxiliary269.tsum_interaction_eq_one hL), mass_one _ (normalizedTwoPoint_nonneg L β)
      (summable_normalizedTwoPoint hβ) (tsum_normalizedTwoPoint hβ), one_mul] at hy
    unfold m
    rw [scaled_lp hs]
    simpa using hy
  have hF := strong m (s • F) ha hF1 hw
  have hμ := mu_lp hb2 (one_le_chiReal hβ') hs ha ht hF
  let g := fun x => f (x + u)
  have hhi := young hs (zero_lt_one.trans_le ha) hg F (normalizedTwoPoint L β) g
    (fun x => hf _) (fun x => by simpa only [add_sub_cancel_right] using hle (x+u)) hF hμ
  have hlo : eLpNorm (s • g) 1 m ≤ ENNReal.ofReal (C₃ * flowLambda L β ^ (6*P+45)) := by
    unfold m g
    rw [scaled_lp hs, translate f _ one_ne_zero ENNReal.one_ne_top u, lp_one f hf]
    simpa using hm
  have he : scaledNorm L β 2 f = eLpNorm (s • g) 2 m := by
    unfold m g scaledNorm
    rw [scaled_lp hs, translate f _ (by norm_num) (by norm_num) u,
      ← Real.rpow_natCast_mul (corrLength_nonneg L β) 6]
    norm_num
  rw [he]
  exact (interpolate m (s • g)).trans ((mul_le_mul' (ENNReal.rpow_le_rpow hlo (by norm_num))
    (ENNReal.rpow_le_rpow hhi (by norm_num))).trans
      (combine hC hd hd1 hc (zero_lt_one.trans_le hD) hG))

end Z6.Auxiliary430
