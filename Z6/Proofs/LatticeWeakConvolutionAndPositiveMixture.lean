module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw

/-!
# Lattice weak convolution and positive mixtures

The convolution part is the weak convolution power bound; the mixture part is proved directly from
the definition of the weak norm `N_p` as a supremum over finite sets, splitting the time integral
at `y = u x`.
-/

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

namespace Auxiliary221

lemma mix_bound {x₀ x B : ℝ} {φ : ℝ → ℝ} (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hB : 0 ≤ B)
    (hφ : IntervalIntegrable φ MeasureTheory.volume x₀ x)
    (h1 : ∀ v ∈ Set.Icc x₀ x, φ v ≤ 1)
    (h2 : ∀ v ∈ Set.Icc x₀ x, φ v ≤ B * (x / v) ^ (5 / 4 : ℝ)) :
    x⁻¹ * ∫ v in x₀..x, φ v ≤ 5 * B ^ (4 / 5 : ℝ) := by
  have hxpos : 0 < x := lt_of_lt_of_le hx₀ hx
  have key : ∀ u : ℝ, 0 < u → u ≤ 1 →
      x⁻¹ * ∫ v in x₀..x, φ v ≤ u + 4 * B * u ^ (-(1 / 4 : ℝ)) := by
    intro u hu0 hu1
    set c := max x₀ (u * x) with hc
    have hxc : x₀ ≤ c := le_max_left _ _
    have hcx : c ≤ x := max_le hx (by nlinarith)
    have hcpos : 0 < c := lt_of_lt_of_le hx₀ hxc
    have hux : u * x ≤ c := le_max_right _ _
    have hcle : c ≤ x₀ + u * x := max_le (by nlinarith) (by nlinarith)
    have hi1 : IntervalIntegrable φ MeasureTheory.volume x₀ c :=
      hφ.mono_set (by
        rw [Set.uIcc_of_le hxc, Set.uIcc_of_le hx]; exact Set.Icc_subset_Icc le_rfl hcx)
    have hi2 : IntervalIntegrable φ MeasureTheory.volume c x :=
      hφ.mono_set (by
        rw [Set.uIcc_of_le hcx, Set.uIcc_of_le hx]; exact Set.Icc_subset_Icc hxc le_rfl)
    have hsplit : ∫ v in x₀..x, φ v = (∫ v in x₀..c, φ v) + ∫ v in c..x, φ v :=
      (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    have hA : ∫ v in x₀..c, φ v ≤ u * x := by
      have : ∫ v in x₀..c, φ v ≤ ∫ v in x₀..c, (1 : ℝ) :=
        intervalIntegral.integral_mono_on hxc hi1 intervalIntegrable_const
          (fun v hv => h1 v ⟨hv.1, hv.2.trans hcx⟩)
      simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
      linarith
    have hnz : (0 : ℝ) ∉ Set.uIcc c x := by
      rw [Set.uIcc_of_le hcx]; intro h; exact absurd h.1 (not_le.mpr hcpos)
    have hrint : IntervalIntegrable (fun v : ℝ => v ^ (-(5 / 4 : ℝ))) MeasureTheory.volume c x :=
      intervalIntegral.intervalIntegrable_rpow (Or.inr hnz)
    have hBint : ∫ v in c..x, φ v ≤ ∫ v in c..x, B * x ^ (5 / 4 : ℝ) * v ^ (-(5 / 4 : ℝ)) := by
      refine intervalIntegral.integral_mono_on hcx hi2 ((hrint.const_mul _)) ?_
      intro v hv
      have hv0 : 0 < v := lt_of_lt_of_le hcpos hv.1
      have := h2 v ⟨hxc.trans hv.1, hv.2⟩
      rw [Real.div_rpow hxpos.le hv0.le, div_eq_mul_inv, ← Real.rpow_neg hv0.le] at this
      linarith
    have hint : ∫ v in c..x, B * x ^ (5 / 4 : ℝ) * v ^ (-(5 / 4 : ℝ))
        = B * x ^ (5 / 4 : ℝ) * (4 * (c ^ (-(1 / 4 : ℝ)) - x ^ (-(1 / 4 : ℝ)))) := by
      rw [intervalIntegral.integral_const_mul,
        integral_rpow (Or.inr ⟨by norm_num, hnz⟩)]
      congr 1
      norm_num
      ring
    have hcu : c ^ (-(1 / 4 : ℝ)) ≤ (u * x) ^ (-(1 / 4 : ℝ)) :=
      Real.rpow_le_rpow_of_nonpos (by positivity) hux (by norm_num)
    have hxx : 0 < x ^ (-(1 / 4 : ℝ)) := Real.rpow_pos_of_pos hxpos _
    have hxm : x ^ (5 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ)) = x := by
      rw [← Real.rpow_add hxpos]; norm_num
    have hmul : (u * x) ^ (-(1 / 4 : ℝ)) = u ^ (-(1 / 4 : ℝ)) * x ^ (-(1 / 4 : ℝ)) :=
      Real.mul_rpow hu0.le hxpos.le
    have hxp54 : 0 ≤ x ^ (5 / 4 : ℝ) := by positivity
    have hBx : B * x ^ (5 / 4 : ℝ) * (4 * (c ^ (-(1 / 4 : ℝ)) - x ^ (-(1 / 4 : ℝ))))
        ≤ 4 * B * u ^ (-(1 / 4 : ℝ)) * x := by
      have h3 : B * x ^ (5 / 4 : ℝ) * (4 * (c ^ (-(1 / 4 : ℝ)) - x ^ (-(1 / 4 : ℝ))))
          ≤ B * x ^ (5 / 4 : ℝ) * (4 * (u ^ (-(1 / 4 : ℝ)) * x ^ (-(1 / 4 : ℝ)))) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        rw [hmul] at hcu
        nlinarith
      calc _ ≤ _ := h3
        _ = 4 * B * u ^ (-(1 / 4 : ℝ)) * (x ^ (5 / 4 : ℝ) * x ^ (-(1 / 4 : ℝ))) := by ring
        _ = _ := by rw [hxm]
    rw [hsplit]
    have hfin : (∫ v in x₀..c, φ v) + ∫ v in c..x, φ v ≤ u * x + 4 * B * u ^ (-(1 / 4 : ℝ)) * x := by
      linarith
    calc x⁻¹ * _ ≤ x⁻¹ * (u * x + 4 * B * u ^ (-(1 / 4 : ℝ)) * x) :=
          mul_le_mul_of_nonneg_left hfin (by positivity)
      _ = _ := by field_simp
  have hall : x⁻¹ * ∫ v in x₀..x, φ v ≤ 1 := by
    have : ∫ v in x₀..x, φ v ≤ ∫ v in x₀..x, (1 : ℝ) :=
      intervalIntegral.integral_mono_on hx hφ intervalIntegrable_const h1
    simp only [intervalIntegral.integral_const, smul_eq_mul, mul_one] at this
    calc x⁻¹ * _ ≤ x⁻¹ * (x - x₀) := mul_le_mul_of_nonneg_left this (by positivity)
      _ ≤ 1 := by rw [inv_mul_le_iff₀ hxpos]; linarith
  rcases hB.eq_or_lt with hB0 | hBpos
  · subst hB0
    refine le_of_forall_pos_le_add fun ε hε => ?_
    have := key (min ε 1) (lt_min hε one_pos) (min_le_right _ _)
    simp only [mul_zero, zero_mul, add_zero, Real.zero_rpow (by norm_num : (4/5:ℝ) ≠ 0)] at this ⊢
    linarith [min_le_left ε 1]
  · by_cases hle : B ^ (4 / 5 : ℝ) ≤ 1
    · have hu0 : 0 < B ^ (4 / 5 : ℝ) := Real.rpow_pos_of_pos hBpos _
      have := key _ hu0 hle
      have e : (B ^ (4 / 5 : ℝ)) ^ (-(1 / 4 : ℝ)) = B ^ (-(1 / 5 : ℝ)) := by
        rw [← Real.rpow_mul hBpos.le]; norm_num
      have e2 : B * B ^ (-(1 / 5 : ℝ)) = B ^ (4 / 5 : ℝ) := by
        have := Real.rpow_add hBpos 1 (-(1 / 5 : ℝ))
        rw [Real.rpow_one] at this
        rw [← this]; norm_num
      rw [e, mul_assoc, e2] at this
      linarith
    · have hle' := not_le.mp hle
      linarith

lemma scale_rpow {A sx sv : ℝ} (hA : 0 < A) (hsx : 0 < sx) (hsv : 0 < sv) {q : ℝ} (hq : 0 ≤ q)
    (h : sx / sv ≤ A * q) :
    sv ^ (-(5 / 2 : ℝ)) ≤ A ^ (5 / 2 : ℝ) * q ^ (5 / 2 : ℝ) * sx ^ (-(5 / 2 : ℝ)) := by
  have h0 : 0 ≤ sx / sv := by positivity
  have h1 := Real.rpow_le_rpow h0 h (by norm_num : (0 : ℝ) ≤ 5 / 2)
  rw [Real.mul_rpow hA.le hq, Real.div_rpow hsx.le hsv.le] at h1
  have e1 : sx ^ (5 / 2 : ℝ) * sx ^ (-(5 / 2 : ℝ)) = 1 := by
    rw [← Real.rpow_add hsx]; simp
  have e2 : sv ^ (-(5 / 2 : ℝ)) = (sv ^ (5 / 2 : ℝ))⁻¹ := Real.rpow_neg hsv.le _
  have hp : 0 < sv ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hsv _
  have hq' : 0 < sx ^ (-(5 / 2 : ℝ)) := Real.rpow_pos_of_pos hsx _
  rw [e2]
  have h2 : sx ^ (5 / 2 : ℝ) / sv ^ (5 / 2 : ℝ) * sx ^ (-(5 / 2 : ℝ)) ≤
      A ^ (5 / 2 : ℝ) * q ^ (5 / 2 : ℝ) * sx ^ (-(5 / 2 : ℝ)) :=
    mul_le_mul_of_nonneg_right h1 hq'.le
  calc (sv ^ (5 / 2 : ℝ))⁻¹ = sx ^ (5 / 2 : ℝ) / sv ^ (5 / 2 : ℝ) * sx ^ (-(5 / 2 : ℝ)) := by
        field_simp
        linarith [e1]
    _ ≤ _ := h2

lemma core {X : Type*} {A x₀ x k w : ℝ} {s : ℝ → ℝ} {F H : ℝ → X → ℝ} {E : Finset X}
    (hA : 0 < A) (hx₀ : 0 < x₀) (hx : x₀ ≤ x) (hk : 0 ≤ k) (hE : E.Nonempty)
    (hs : ∀ y ∈ Set.Icc x₀ x, 0 < s y ∧ s x / s y ≤ A * Real.sqrt (x / y))
    (hFnn : ∀ z, 0 ≤ F x₀ z)
    (hHmass : ∀ y ∈ Set.Icc x₀ x, ∑ z ∈ E, H y z ≤ 1)
    (hHw : ∀ y ∈ Set.Icc x₀ x,
      ∑ z ∈ E, H y z ≤ k * s y ^ (-(5 / 2 : ℝ)) * (E.card : ℝ) ^ (5 / 12 : ℝ))
    (hF0 : s x₀ ^ 2 * (E.card : ℝ) ^ (-(1 / 3 : ℝ)) * ∑ z ∈ E, F x₀ z ≤ w)
    (hint : ∀ z, IntervalIntegrable (fun y => H y z) MeasureTheory.volume x₀ x)
    (hF : ∀ y ∈ Set.Icc x₀ x, ∀ z, F y z = (x₀ / y) * F x₀ z +
      y⁻¹ * ∫ v in x₀..y, H v z) :
    s x ^ 2 * (E.card : ℝ) ^ (-(1 / 3 : ℝ)) * ∑ z ∈ E, F x z ≤ 5 * A ^ 2 * (w + k ^ (4 / 5 : ℝ)) := by
  have hxpos : 0 < x := lt_of_lt_of_le hx₀ hx
  have hxI : x ∈ Set.Icc x₀ x := ⟨hx, le_rfl⟩
  have hx₀I : x₀ ∈ Set.Icc x₀ x := ⟨le_rfl, hx⟩
  obtain ⟨hsx, -⟩ := hs x hxI
  obtain ⟨hs₀, hs₀'⟩ := hs x₀ hx₀I
  obtain ⟨n, hn⟩ : ∃ n : ℝ, n = (E.card : ℝ) := ⟨_, rfl⟩
  have hnpos : 0 < n := by rw [hn]; exact_mod_cast hE.card_pos
  rw [← hn] at hHw hF0 ⊢
  obtain ⟨φ, hφ⟩ : ∃ φ : ℝ → ℝ, φ = fun v => ∑ z ∈ E, H v z := ⟨_, rfl⟩
  have hφint : IntervalIntegrable φ MeasureTheory.volume x₀ x := by
    have := IntervalIntegrable.sum E (fun z _ => hint z)
    rw [hφ]
    convert this using 1
    ext v; simp
  have hT : ∑ z ∈ E, F x z = (x₀ / x) * ∑ z ∈ E, F x₀ z + x⁻¹ * ∫ v in x₀..x, φ v := by
    have : ∫ v in x₀..x, φ v = ∑ z ∈ E, ∫ v in x₀..x, H v z :=
      by
        rw [hφ]
        simp only [intervalIntegral.integral_of_le hx]
        exact MeasureTheory.integral_finsetSum E (fun z _ => (hint z).1)
    rw [this, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl (fun z _ => hF x hxI z)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = k * A ^ (5 / 2 : ℝ) * s x ^ (-(5 / 2 : ℝ)) * n ^ (5 / 12 : ℝ) := ⟨_, rfl⟩
  have hBnn : 0 ≤ B := by rw [hB]; positivity
  have hI : x⁻¹ * ∫ v in x₀..x, φ v ≤ 5 * B ^ (4 / 5 : ℝ) := by
    refine mix_bound hx₀ hx hBnn hφint (fun v hv => by rw [hφ]; exact hHmass v hv) (fun v hv => ?_)
    obtain ⟨hsv, hsv'⟩ := hs v hv
    have hv0 : 0 < v := lt_of_lt_of_le hx₀ hv.1
    have hq : 0 ≤ Real.sqrt (x / v) := Real.sqrt_nonneg _
    have h1 := scale_rpow hA hsx hsv hq hsv'
    have e : Real.sqrt (x / v) ^ (5 / 2 : ℝ) = (x / v) ^ (5 / 4 : ℝ) := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_mul (by positivity)]; norm_num
    rw [e] at h1
    have hφv : φ v = ∑ z ∈ E, H v z := by rw [hφ]
    rw [hφv]
    calc ∑ z ∈ E, H v z ≤ k * s v ^ (-(5 / 2 : ℝ)) * n ^ (5 / 12 : ℝ) := hHw v hv
      _ ≤ k * (A ^ (5 / 2 : ℝ) * (x / v) ^ (5 / 4 : ℝ) * s x ^ (-(5 / 2 : ℝ))) * n ^ (5 / 12 : ℝ) := by
        gcongr
      _ = B * (x / v) ^ (5 / 4 : ℝ) := by rw [hB]; ring
  have hB45 : B ^ (4 / 5 : ℝ) = k ^ (4 / 5 : ℝ) * A ^ (2 : ℝ) * s x ^ (-(2 : ℝ)) * n ^ (1 / 3 : ℝ) := by
    rw [hB, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hA.le, ← Real.rpow_mul hsx.le, ← Real.rpow_mul hnpos.le]
    norm_num
  -- scaling of the entry term
  have hsc : s x ^ 2 * (x₀ / x) ≤ A ^ 2 * s x₀ ^ 2 := by
    have h0 : 0 ≤ s x / s x₀ := by positivity
    have h1 : (s x / s x₀) ^ 2 ≤ (A * Real.sqrt (x / x₀)) ^ 2 := pow_le_pow_left₀ h0 hs₀' 2
    rw [mul_pow, Real.sq_sqrt (by positivity), div_pow] at h1
    rw [div_le_iff₀ (by positivity)] at h1
    have : s x ^ 2 * x₀ ≤ A ^ 2 * (x / x₀) * s x₀ ^ 2 * x₀ := by nlinarith
    have h3 : s x ^ 2 * (x₀ / x) * x ≤ A ^ 2 * s x₀ ^ 2 * x := by
      have : A ^ 2 * (x / x₀) * s x₀ ^ 2 * x₀ = A ^ 2 * s x₀ ^ 2 * x := by field_simp
      calc s x ^ 2 * (x₀ / x) * x = s x ^ 2 * x₀ := by field_simp
        _ ≤ _ := by linarith
    exact le_of_mul_le_mul_right h3 hxpos
  have hnn : 0 ≤ n ^ (-(1 / 3 : ℝ)) * ∑ z ∈ E, F x₀ z :=
    mul_nonneg (by positivity) (Finset.sum_nonneg (fun z _ => hFnn z))
  have hw : 0 ≤ w := le_trans (by
    have : 0 ≤ s x₀ ^ 2 * (n ^ (-(1 / 3 : ℝ)) * ∑ z ∈ E, F x₀ z) := mul_nonneg (by positivity) hnn
    linarith [mul_assoc (s x₀ ^ 2) (n ^ (-(1 / 3 : ℝ))) (∑ z ∈ E, F x₀ z)]) hF0
  have hnn3 : 0 ≤ n ^ (-(1 / 3 : ℝ)) := by positivity
  have e3 : s x ^ 2 * n ^ (-(1 / 3 : ℝ)) * B ^ (4 / 5 : ℝ) = A ^ 2 * k ^ (4 / 5 : ℝ) := by
    rw [hB45]
    have a1 : s x ^ 2 * s x ^ (-(2 : ℝ)) = 1 := by
      rw [← Real.rpow_two, ← Real.rpow_add hsx]; simp
    have a2 : n ^ (-(1 / 3 : ℝ)) * n ^ (1 / 3 : ℝ) = 1 := by
      rw [← Real.rpow_add hnpos]; simp
    have a3 : A ^ (2 : ℝ) = A ^ 2 := Real.rpow_two A
    rw [a3]
    calc _ = (s x ^ 2 * s x ^ (-(2 : ℝ))) * (n ^ (-(1 / 3 : ℝ)) * n ^ (1 / 3 : ℝ)) * (A ^ 2 * k ^ (4 / 5 : ℝ)) := by ring
      _ = _ := by rw [a1, a2]; ring
  rw [hT]
  have hk45 : 0 ≤ k ^ (4 / 5 : ℝ) := by positivity
  calc s x ^ 2 * n ^ (-(1 / 3 : ℝ)) * ((x₀ / x) * ∑ z ∈ E, F x₀ z + x⁻¹ * ∫ v in x₀..x, φ v)
      = (s x ^ 2 * (x₀ / x)) * (n ^ (-(1 / 3 : ℝ)) * ∑ z ∈ E, F x₀ z)
        + s x ^ 2 * n ^ (-(1 / 3 : ℝ)) * (x⁻¹ * ∫ v in x₀..x, φ v) := by ring
    _ ≤ (A ^ 2 * s x₀ ^ 2) * (n ^ (-(1 / 3 : ℝ)) * ∑ z ∈ E, F x₀ z)
        + s x ^ 2 * n ^ (-(1 / 3 : ℝ)) * (5 * B ^ (4 / 5 : ℝ)) := by
      gcongr
    _ = A ^ 2 * (s x₀ ^ 2 * n ^ (-(1 / 3 : ℝ)) * ∑ z ∈ E, F x₀ z)
        + 5 * (s x ^ 2 * n ^ (-(1 / 3 : ℝ)) * B ^ (4 / 5 : ℝ)) := by ring
    _ ≤ A ^ 2 * w + 5 * (A ^ 2 * k ^ (4 / 5 : ℝ)) := by
      rw [e3]; gcongr
    _ ≤ _ := by
      have : 0 ≤ A ^ 2 * w := by positivity
      nlinarith [sq_nonneg A, mul_nonneg (sq_nonneg A) hk45]

lemma term_eq {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {s : ℝ} (hs : 0 < s)
    (q : ℝ) {f : X → ℝ} (hf : ∀ z, 0 ≤ f z) (E : Finset X) (hE : E.Nonempty) :
    ((ENNReal.ofReal ((s ^ 6)⁻¹) • (Measure.count : Measure X)) (E : Set X)) ^ (-q) *
      ∫⁻ x in (E : Set X), ‖s ^ 6 * f x‖ₑ ∂(ENNReal.ofReal ((s ^ 6)⁻¹) • (Measure.count : Measure X))
    = ENNReal.ofReal (((s ^ 6)⁻¹ * (E.card : ℝ)) ^ (-q) * ∑ z ∈ E, f z) := by
  have hs6 : 0 < s ^ 6 := by positivity
  have hcard : 0 < (E.card : ℝ) := by exact_mod_cast hE.card_pos
  have hm : ((ENNReal.ofReal ((s ^ 6)⁻¹) • (Measure.count : Measure X)) (E : Set X))
      = ENNReal.ofReal ((s ^ 6)⁻¹ * E.card) := by
    rw [smul_apply, Measure.count_apply_finset, smul_eq_mul,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  have hi : ∫⁻ x in (E : Set X), ‖s ^ 6 * f x‖ₑ
      ∂(ENNReal.ofReal ((s ^ 6)⁻¹) • (Measure.count : Measure X))
      = ENNReal.ofReal (∑ z ∈ E, f z) := by
    rw [Measure.restrict_smul, lintegral_smul_measure, ← lintegral_indicator E.measurableSet,
      lintegral_count, tsum_eq_sum (s := E) (fun b hb => by simp [hb])]
    have : ∑ b ∈ E, (E : Set X).indicator (fun x => ‖s ^ 6 * f x‖ₑ) b
        = ∑ b ∈ E, ENNReal.ofReal (s ^ 6 * f b) := by
      refine Finset.sum_congr rfl (fun b hb => ?_)
      rw [Set.indicator_of_mem (by simpa using hb),
        Real.eNorm_eq_ofReal (mul_nonneg hs6.le (hf b))]
    rw [this, ← ENNReal.ofReal_sum_of_nonneg (fun b _ => mul_nonneg hs6.le (hf b)), smul_eq_mul,
      ← ENNReal.ofReal_mul (by positivity), ← Finset.mul_sum, ← mul_assoc,
      inv_mul_cancel₀ hs6.ne', one_mul]
  rw [hm, hi, ENNReal.ofReal_rpow_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]

lemma weakN_le_of {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {s : ℝ} (hs : 0 < s)
    (p : ℝ) {f : X → ℝ} (hf : ∀ z, 0 ≤ f z) {B : ℝ≥0∞}
    (h : ∀ E : Finset X, E.Nonempty →
      ENNReal.ofReal (((s ^ 6)⁻¹ * (E.card : ℝ)) ^ (-(1 - 1 / p)) * ∑ z ∈ E, f z) ≤ B) :
    weakN (ENNReal.ofReal ((s ^ 6)⁻¹) • (Measure.count : Measure X)) p (fun z => s ^ 6 * f z)
      ≤ B := by
  unfold weakN
  refine iSup_le fun E => iSup_le fun hEm => iSup_le fun hE0 => iSup_le fun hEt => ?_
  have hfin : E.Finite := by
    rw [← Measure.count_apply_lt_top (s := E)]
    by_contra hcon
    have : (Measure.count : Measure X) E = ⊤ := not_lt_top_iff.mp hcon
    rw [smul_apply, this] at hEt
    have hne : ENNReal.ofReal ((s ^ 6)⁻¹) ≠ 0 := by
      simp only [ne_eq, ENNReal.ofReal_eq_zero, not_le]; positivity
    simp [smul_eq_mul, ENNReal.mul_top hne] at hEt
  have hne : hfin.toFinset.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have : E = ∅ := by simpa [hempty] using hfin.coe_toFinset.symm
    rw [this] at hE0; simp at hE0
  have := h hfin.toFinset hne
  have e := term_eq hs (1 - 1 / p) hf hfin.toFinset hne
  rw [Set.Finite.coe_toFinset] at e
  rw [e]; exact this

lemma le_weakN_of {X : Type*} [MeasurableSpace X] [MeasurableSingletonClass X] {s : ℝ} (hs : 0 < s)
    (p : ℝ) {f : X → ℝ} (hf : ∀ z, 0 ≤ f z) (E : Finset X) (hE : E.Nonempty) :
    ENNReal.ofReal (((s ^ 6)⁻¹ * (E.card : ℝ)) ^ (-(1 - 1 / p)) * ∑ z ∈ E, f z) ≤
      weakN (ENNReal.ofReal ((s ^ 6)⁻¹) • (Measure.count : Measure X)) p (fun z => s ^ 6 * f z) := by
  rw [← term_eq hs (1 - 1 / p) hf E hE]
  unfold weakN
  have hcard : 0 < (E.card : ℝ) := by exact_mod_cast hE.card_pos
  have hs6 : 0 < s ^ 6 := by positivity
  have hm : ((ENNReal.ofReal ((s ^ 6)⁻¹) • (Measure.count : Measure X)) (E : Set X))
      = ENNReal.ofReal ((s ^ 6)⁻¹ * E.card) := by
    rw [smul_apply, Measure.count_apply_finset, smul_eq_mul,
      ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine le_iSup_of_le (E : Set X) (le_iSup_of_le E.measurableSet
    (le_iSup_of_le ?_ (le_iSup_of_le ?_ le_rfl)))
  · rw [hm]; simpa using (by positivity : 0 < (s ^ 6)⁻¹ * (E.card : ℝ))
  · rw [hm]; exact ENNReal.ofReal_lt_top

lemma scale_eq {s n : ℝ} (hs : 0 < s) (hn : 0 < n) (q : ℝ) :
    ((s ^ 6)⁻¹ * n) ^ (-q) = s ^ (6 * q) * n ^ (-q) := by
  have hs6 : 0 < s ^ 6 := by positivity
  rw [Real.mul_rpow (by positivity) hn.le, Real.inv_rpow hs6.le, Real.rpow_neg (by positivity),
    inv_inv, ← Real.rpow_natCast, ← Real.rpow_mul hs.le]
  norm_num

lemma mixture (A : ℝ) (hA : 0 < A) :
    ∃ C > (0 : ℝ), ∀ x₀ x : ℝ, 0 < x₀ → x₀ ≤ x →
      ∀ (ξ : ℝ → ℝ) (F H : ℝ → (Fin 6 → ℤ) → ℝ) (K : ℝ≥0∞), K < ⊤ →
        let weak := fun y p (f : (Fin 6 → ℤ) → ℝ) =>
          weakN (ENNReal.ofReal ((ξ y ^ 6)⁻¹) • Measure.count) p (fun z => ξ y ^ 6 * f z)
        (∀ y ∈ Set.Icc x₀ x, 0 < ξ y ∧ ξ x / ξ y ≤ A * Real.sqrt (x / y)) →
        (∀ y ∈ Set.Icc x₀ x, (∀ z, 0 ≤ F y z ∧ 0 ≤ H y z) ∧
          (∑' z, ENNReal.ofReal (F y z)) = 1 ∧ (∑' z, ENNReal.ofReal (H y z)) = 1 ∧
          weak y (12 / 7) (H y) ≤ K) →
        (∀ z, IntervalIntegrable (fun y => H y z) volume x₀ x) →
        (∀ y ∈ Set.Icc x₀ x, ∀ z, F y z = (x₀ / y) * F x₀ z +
          y⁻¹ * ∫ v in x₀..y, H v z) →
        weak x (3 / 2) (F x) ≤
          ENNReal.ofReal C * weak x₀ (3 / 2) (F x₀) + ENNReal.ofReal C * K ^ (4 / 5 : ℝ) := by
  refine ⟨5 * A ^ 2, by positivity, ?_⟩
  intro x₀ x hx₀ hx ξ F H K hK weak hs hFH hint hF
  have hweak : ∀ y p f, weak y p f =
      weakN (ENNReal.ofReal ((ξ y ^ 6)⁻¹) • Measure.count) p (fun z => ξ y ^ 6 * f z) :=
    fun _ _ _ => rfl
  simp only [hweak]
  obtain ⟨k, hk0, rfl⟩ : ∃ k : ℝ, 0 ≤ k ∧ K = ENNReal.ofReal k :=
    ⟨K.toReal, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hK.ne).symm⟩
  have hxI : x ∈ Set.Icc x₀ x := ⟨hx, le_rfl⟩
  have hx₀I : x₀ ∈ Set.Icc x₀ x := ⟨le_rfl, hx⟩
  have hC : (0 : ℝ≥0∞) < ENNReal.ofReal (5 * A ^ 2) := ENNReal.ofReal_pos.mpr (by positivity)
  by_cases hW : weakN (ENNReal.ofReal ((ξ x₀ ^ 6)⁻¹) • (Measure.count : Measure (Fin 6 → ℤ))) (3 / 2)
      (fun z => ξ x₀ ^ 6 * F x₀ z) = ⊤
  · rw [hW, ENNReal.mul_top hC.ne', top_add]; exact le_top
  obtain ⟨w, hw0, hw⟩ : ∃ w : ℝ, 0 ≤ w ∧ weakN (ENNReal.ofReal ((ξ x₀ ^ 6)⁻¹) •
      (Measure.count : Measure (Fin 6 → ℤ))) (3 / 2) (fun z => ξ x₀ ^ 6 * F x₀ z)
      = ENNReal.ofReal w :=
    ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal hW).symm⟩
  rw [hw, ← ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_rpow_of_nonneg hk0 (by norm_num),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
  have hFnn : ∀ y ∈ Set.Icc x₀ x, ∀ z, 0 ≤ F y z := fun y hy z => ((hFH y hy).1 z).1
  have hHnn : ∀ y ∈ Set.Icc x₀ x, ∀ z, 0 ≤ H y z := fun y hy z => ((hFH y hy).1 z).2
  obtain ⟨hsx, -⟩ := hs x hxI
  obtain ⟨hs₀, -⟩ := hs x₀ hx₀I
  refine weakN_le_of hsx (3 / 2) (hFnn x hxI) fun E hE => ?_
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)]
  have hn : 0 < (E.card : ℝ) := by exact_mod_cast hE.card_pos
  have q1 : (1 - 1 / (3 / 2 : ℝ)) = 1 / 3 := by norm_num
  have q2 : (1 - 1 / (12 / 7 : ℝ)) = 5 / 12 := by norm_num
  rw [q1, scale_eq hsx hn]
  have hcore := core (s := ξ) (F := F) (H := H) (E := E) (k := k) (w := w) hA hx₀ hx hk0 hE hs
    (fun z => hFnn x₀ hx₀I z)
    (fun y hy => by
      have h1 := (hFH y hy).2.2.1
      have : ENNReal.ofReal (∑ z ∈ E, H y z) ≤ 1 := by
        rw [ENNReal.ofReal_sum_of_nonneg (fun z _ => hHnn y hy z), ← h1]
        exact sum_le_tsum E
      exact (ENNReal.ofReal_le_one.mp this))
    (fun y hy => by
      obtain ⟨hsy, -⟩ := hs y hy
      have h1 := (hFH y hy).2.2.2
      simp only [hweak] at h1
      have h2 := (le_weakN_of hsy (12 / 7) (hHnn y hy) E hE).trans h1
      rw [ENNReal.ofReal_le_ofReal_iff hk0, q2, scale_eq hsy hn] at h2
      have ea : ξ y ^ (6 * (5 / 12 : ℝ)) = ξ y ^ (5 / 2 : ℝ) := by norm_num
      rw [ea] at h2
      have ha : 0 < ξ y ^ (5 / 2 : ℝ) := Real.rpow_pos_of_pos hsy _
      have hb : 0 < (E.card : ℝ) ^ (-(5 / 12 : ℝ)) := Real.rpow_pos_of_pos hn _
      have hb' : (E.card : ℝ) ^ (5 / 12 : ℝ) = ((E.card : ℝ) ^ (-(5 / 12 : ℝ)))⁻¹ := by
        rw [Real.rpow_neg hn.le, inv_inv]
      have ha' : ξ y ^ (-(5 / 2 : ℝ)) = (ξ y ^ (5 / 2 : ℝ))⁻¹ := Real.rpow_neg hsy.le _
      have h3 : ∑ z ∈ E, H y z ≤ k / (ξ y ^ (5 / 2 : ℝ) * (E.card : ℝ) ^ (-(5 / 12 : ℝ))) := by
        rw [le_div_iff₀ (mul_pos ha hb)]; nlinarith [h2]
      rw [hb', ha']
      calc _ ≤ _ := h3
        _ = _ := by rw [div_eq_mul_inv, mul_inv, mul_assoc])
    (by
      have h2 := (le_weakN_of hs₀ (3 / 2) (hFnn x₀ hx₀I) E hE).trans hw.le
      rw [ENNReal.ofReal_le_ofReal_iff hw0, q1, scale_eq hs₀ hn] at h2
      have : ξ x₀ ^ (6 * (1 / 3 : ℝ)) = ξ x₀ ^ 2 := by
        rw [show (6 * (1 / 3 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]
      rw [this] at h2
      exact h2)
    hint hF
  have : ξ x ^ (6 * (1 / 3 : ℝ)) = ξ x ^ 2 := by
    rw [show (6 * (1 / 3 : ℝ)) = (2 : ℝ) by norm_num, Real.rpow_two]
  rw [this]
  linarith [hcore]

end Auxiliary221

/-- Convolution uses the lattice Haar measure. The mixture uses coordinatewise Lebesgue integrals and
the normed weak type quantity N_p. -/
theorem lattice_weak_convolution_and_positive_mixture_of_inputs
    (h_lattice_weak_convolution_power_bound :
      ∃ C > (0 : ℝ), ∀ (a : ℝ), 0 < a →
        let m : Measure (Fin 6 → ℤ) := ENNReal.ofReal a • Measure.count
        ∀ f : (Fin 6 → ℤ) → ℝ, MemLp f 1 m → weakK m (3 / 2) f < ⊤ →
          let M := eLpNorm f 1 m
          let K := weakK m (3 / 2) f
          let conv := fun g => convolution f g (ContinuousLinearMap.mul ℝ ℝ) m
          let pow := fun j : ℕ => (conv^[j - 1]) f
          eLpNorm (pow 2) 2 m ^ 2 + eLpNorm (pow 4) ⊤ m ≤ ENNReal.ofReal C * M * K ^ 3 ∧
          ∀ j : ℕ, 4 ≤ j →
            eLpNorm (pow j) ⊤ m ≤ ENNReal.ofReal C * M ^ (j - 3) * K ^ 3)
    (h_weak_lp_normability :
      ∀ (X : Type*) [MeasurableSpace X] (m : Measure X) [SigmaFinite m]
        (p : ℝ) (_hp : 1 < p),
        (∀ f : X → ℝ, Measurable f →
          weakK m p f ≤ weakN m p f ∧
            weakN m p f ≤ ENNReal.ofReal (p / (p - 1)) * weakK m p f) ∧
        (∀ f g : X → ℝ, Measurable f → Measurable g →
          weakN m p (f + g) ≤ weakN m p f + weakN m p g) ∧
        (∀ (c : ℝ) (f : X → ℝ), weakN m p (c • f) = ‖c‖ₑ * weakN m p f) ∧
        (∀ f : X → ℝ, Measurable f → (weakN m p f = 0 ↔ f =ᵐ[m] 0))) :
    (∃ C > (0 : ℝ), ∀ (a : ℝ), 0 < a →
      let m : Measure (Fin 6 → ℤ) := ENNReal.ofReal a • Measure.count
      ∀ f : (Fin 6 → ℤ) → ℝ, MemLp f 1 m → weakK m (3 / 2) f < ⊤ →
        let M := eLpNorm f 1 m
        let K := weakK m (3 / 2) f
        let conv := fun g => convolution f g (ContinuousLinearMap.mul ℝ ℝ) m
        let pow := fun j : ℕ => (conv^[j - 1]) f
        eLpNorm (pow 2) 2 m ^ 2 + eLpNorm (pow 4) ⊤ m ≤ ENNReal.ofReal C * M * K ^ 3 ∧
        ∀ j : ℕ, 4 ≤ j →
          eLpNorm (pow j) ⊤ m ≤ ENNReal.ofReal C * M ^ (j - 3) * K ^ 3) ∧
    ∀ A > (0 : ℝ), ∃ C > (0 : ℝ), ∀ x₀ x : ℝ, 0 < x₀ → x₀ ≤ x →
      ∀ (ξ : ℝ → ℝ) (F H : ℝ → (Fin 6 → ℤ) → ℝ) (K : ℝ≥0∞), K < ⊤ →
        let weak := fun y p (f : (Fin 6 → ℤ) → ℝ) =>
          weakN (ENNReal.ofReal ((ξ y ^ 6)⁻¹) • Measure.count) p (fun z => ξ y ^ 6 * f z)
        (∀ y ∈ Set.Icc x₀ x, 0 < ξ y ∧ ξ x / ξ y ≤ A * Real.sqrt (x / y)) →
        (∀ y ∈ Set.Icc x₀ x, (∀ z, 0 ≤ F y z ∧ 0 ≤ H y z) ∧
          (∑' z, ENNReal.ofReal (F y z)) = 1 ∧ (∑' z, ENNReal.ofReal (H y z)) = 1 ∧
          weak y (12 / 7) (H y) ≤ K) →
        (∀ z, IntervalIntegrable (fun y => H y z) volume x₀ x) →
        (∀ y ∈ Set.Icc x₀ x, ∀ z, F y z = (x₀ / y) * F x₀ z +
          y⁻¹ * ∫ v in x₀..y, H v z) →
        weak x (3 / 2) (F x) ≤
          ENNReal.ofReal C * weak x₀ (3 / 2) (F x₀) + ENNReal.ofReal C * K ^ (4 / 5 : ℝ) := by
  have _ := h_weak_lp_normability
  exact ⟨h_lattice_weak_convolution_power_bound, fun A hA => Auxiliary221.mixture A hA⟩

end Z6
