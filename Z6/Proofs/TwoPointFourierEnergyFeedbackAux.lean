module

public import Mathlib
public import Z6.Foundations.TwoPoint
public import Z6.Defs.Sec5
public import Z6.External.WeakLp
import Z6.Bridge.Law
import Z6.Concentration.FirstEdge
import Z6.Bridge.Critical
import PercLib.Analysis.SpreadOutWalk.Defs

/-!
# Weak-to-strong interpolation for the Fourier energy feedback (auxiliary)

A nonnegative summable function of total mass at most one whose finite-set sums are bounded by `B
card^(1/3)` has a bounded `ℓ^r` sum for `1 < r < 3/2`, by the layer cake formula.
-/

public section

open MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary336

theorem count_bound {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι]
    (F : ι → ℝ) (hF0 : ∀ x, 0 ≤ F x) (hs : Summable F) (hmass : ∑' x, F x ≤ 1)
    {B : ℝ} (hB : 0 ≤ B) (hweak : ∀ E : Finset ι, ∑ x ∈ E, F x ≤ B * (E.card : ℝ) ^ (1 / 3 : ℝ))
    {t : ℝ} (ht : 0 < t) :
    (Measure.count {x | t < F x} : ℝ≥0∞) ≤ ENNReal.ofReal (1 / t) ∧
    (Measure.count {x | t < F x} : ℝ≥0∞) ≤ ENNReal.ofReal ((B / t) ^ (3 / 2 : ℝ)) := by
  set S : Set ι := {x | t < F x} with hS
  have hE : ∀ E : Finset ι, (E : Set ι) ⊆ S → (E.card : ℝ) * t ≤ 1 ∧
      (E.card : ℝ) * t ≤ B * (E.card : ℝ) ^ (1 / 3 : ℝ) := by
    intro E hES
    have h1 : (E.card : ℝ) * t ≤ ∑ x ∈ E, F x := by
      rw [← nsmul_eq_mul]
      exact Finset.card_nsmul_le_sum E F t fun x hx => (hES hx).le
    exact ⟨h1.trans ((hs.sum_le_tsum E (fun x _ => hF0 x)).trans hmass),
      h1.trans (hweak E)⟩
  have hfin : S.Finite := by
    by_contra hinf
    obtain ⟨E, hES, hcard⟩ := Set.Infinite.exists_subset_card_eq hinf (⌈1 / t⌉₊ + 1)
    have := (hE E hES).1
    rw [hcard] at this
    have h2 : 1 / t < (⌈1 / t⌉₊ + 1 : ℕ) := by
      push_cast
      linarith [Nat.le_ceil (1 / t)]
    rw [div_lt_iff₀ ht] at h2
    linarith
  have hcount : (Measure.count S : ℝ≥0∞) = (hfin.toFinset.card : ℝ≥0∞) := by
    rw [Measure.count_apply_finite S hfin]
  rw [hcount]
  obtain ⟨hA, hB'⟩ := hE hfin.toFinset (by simp)
  set c : ℝ := (hfin.toFinset.card : ℝ) with hc
  have hc0 : 0 ≤ c := Nat.cast_nonneg _
  constructor
  · rw [show ((hfin.toFinset.card : ℕ) : ℝ≥0∞) = ENNReal.ofReal c by simp [hc]]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [le_div_iff₀ ht]; exact hA
  · rw [show ((hfin.toFinset.card : ℕ) : ℝ≥0∞) = ENNReal.ofReal c by simp [hc]]
    refine ENNReal.ofReal_le_ofReal ?_
    rcases hc0.eq_or_lt with h0 | hpos
    · rw [← h0]
      exact Real.rpow_nonneg (div_nonneg hB ht.le) _
    · have hB0 : 0 < B := by
        rcases hB.eq_or_lt with h | h
        · have : 0 < c * t := by positivity
          rw [← h] at hB'
          simp at hB'
          linarith
        · exact h
      have h3 : c ^ (2 / 3 : ℝ) * t ≤ B := by
        have : c * t = c ^ (1 / 3 : ℝ) * (c ^ (2 / 3 : ℝ) * t) := by
          rw [← mul_assoc, ← Real.rpow_add hpos]; norm_num
        rw [this, mul_comm B] at hB'
        exact le_of_mul_le_mul_left hB' (by positivity)
      have h4 : c ^ (2 / 3 : ℝ) ≤ B / t := by rw [le_div_iff₀ ht]; exact h3
      calc c = (c ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
            rw [← Real.rpow_mul hc0]; norm_num
        _ ≤ _ := Real.rpow_le_rpow (by positivity) h4 (by norm_num)

/-- The layer cake integrand bound, in extended reals. -/
theorem rpow_tsum_le {ι : Type*} [MeasurableSpace ι] [MeasurableSingletonClass ι] [Countable ι]
    (F : ι → ℝ) (hF0 : ∀ x, 0 ≤ F x) (hs : Summable F) (hmass : ∑' x, F x ≤ 1)
    {B : ℝ} (hB : 0 < B)
    (hweak : ∀ E : Finset ι, ∑ x ∈ E, F x ≤ B * (E.card : ℝ) ^ (1 / 3 : ℝ))
    {r : ℝ} (h1 : 1 < r) (h2 : r < 3 / 2) :
    ∑' x, ENNReal.ofReal (F x ^ r) ≤
      ENNReal.ofReal (r * (1 / (r - 1) + 1 / (3 / 2 - r)) * B ^ (3 * (r - 1))) := by
  have hr0 : 0 < r := by linarith
  have hmeas : Measurable F := measurable_of_countable F
  have hint : ∀ t > (0 : ℝ), IntervalIntegrable (fun t : ℝ => r * t ^ (r - 1)) volume 0 t :=
    fun t _ => (intervalIntegral.intervalIntegrable_rpow' (by linarith)).const_mul r
  have lc := lintegral_comp_eq_lintegral_meas_lt_mul (Measure.count : Measure ι)
    (f := F) (g := fun t : ℝ => r * t ^ (r - 1)) (Filter.Eventually.of_forall hF0)
    hmeas.aemeasurable hint
    ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht =>
      mul_nonneg hr0.le (Real.rpow_nonneg (le_of_lt ht) _)))
  have hinner : ∀ x, ∫ t in (0 : ℝ)..F x, r * t ^ (r - 1) = F x ^ r := by
    intro x
    rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by linarith))]
    rw [Real.zero_rpow (by linarith)]
    have : r - 1 + 1 = r := by ring
    rw [this]
    field_simp
    ring
  simp_rw [hinner] at lc
  rw [lintegral_count] at lc
  rw [lc]
  set b : ℝ := B ^ (3 : ℝ) with hb
  have hb0 : 0 < b := Real.rpow_pos_of_pos hB _
  have hcb := fun t (ht : 0 < t) => count_bound F hF0 hs hmass hB.le hweak ht
  -- pointwise bounds
  have hp1 : ∀ t ∈ Ioc 0 b, (Measure.count {x | t < F x} : ℝ≥0∞) *
      ENNReal.ofReal (r * t ^ (r - 1)) ≤ ENNReal.ofReal (r * t ^ (r - 1 - 1)) := by
    intro t ht
    have ht0 : 0 < t := ht.1
    calc _ ≤ ENNReal.ofReal (1 / t) * ENNReal.ofReal (r * t ^ (r - 1)) :=
          mul_le_mul' (hcb t ht0).1 le_rfl
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.rpow_sub_one ht0.ne' (r - 1)]
          congr 1
          field_simp
  have hp2 : ∀ t ∈ Ioi b, (Measure.count {x | t < F x} : ℝ≥0∞) *
      ENNReal.ofReal (r * t ^ (r - 1)) ≤
        ENNReal.ofReal (r * B ^ (3 / 2 : ℝ) * t ^ (r - 1 + -(3 / 2))) := by
    intro t ht
    have ht0 : 0 < t := hb0.trans ht
    calc _ ≤ ENNReal.ofReal ((B / t) ^ (3 / 2 : ℝ)) * ENNReal.ofReal (r * t ^ (r - 1)) :=
          mul_le_mul' (hcb t ht0).2 le_rfl
      _ = _ := by
          rw [← ENNReal.ofReal_mul (by positivity), Real.div_rpow hB.le ht0.le,
            Real.rpow_add ht0, Real.rpow_neg ht0.le]
          congr 1
          field_simp
  have hsub : Ioi (0 : ℝ) ⊆ Ioc 0 b ∪ Ioi b := by
    intro t ht
    rcases le_or_gt t b with h | h
    · exact Or.inl ⟨ht, h⟩
    · exact Or.inr h
  calc _ ≤ ∫⁻ t in Ioc 0 b ∪ Ioi b, (Measure.count {x | t < F x} : ℝ≥0∞) *
        ENNReal.ofReal (r * t ^ (r - 1)) := lintegral_mono_set hsub
    _ ≤ (∫⁻ t in Ioc 0 b, (Measure.count {x | t < F x} : ℝ≥0∞) *
        ENNReal.ofReal (r * t ^ (r - 1))) + ∫⁻ t in Ioi b, (Measure.count {x | t < F x} : ℝ≥0∞) *
        ENNReal.ofReal (r * t ^ (r - 1)) := lintegral_union_le _ _ _
    _ ≤ (∫⁻ t in Ioc 0 b, ENNReal.ofReal (r * t ^ (r - 1 - 1))) +
        ∫⁻ t in Ioi b, ENNReal.ofReal (r * B ^ (3 / 2 : ℝ) * t ^ (r - 1 + -(3 / 2))) :=
        add_le_add (setLIntegral_mono' measurableSet_Ioc hp1)
          (setLIntegral_mono' measurableSet_Ioi hp2)
    _ = _ := by
        have hbr : ∀ s : ℝ, b ^ s = B ^ (3 * s) := fun s => by
          rw [hb, ← Real.rpow_mul hB.le]
        have I1 : ∫⁻ t in Ioc 0 b, ENNReal.ofReal (r * t ^ (r - 1 - 1)) =
            ENNReal.ofReal (r / (r - 1) * b ^ (r - 1)) := by
          have hii : IntervalIntegrable (fun t : ℝ => t ^ (r - 1 - 1)) volume 0 b :=
            intervalIntegral.intervalIntegrable_rpow' (by linarith)
          have hon : IntegrableOn (fun t : ℝ => r * t ^ (r - 1 - 1)) (Ioc 0 b) :=
            ((intervalIntegrable_iff_integrableOn_Ioc_of_le hb0.le).1 hii).const_mul r
          rw [← ofReal_integral_eq_lintegral_ofReal hon
            ((ae_restrict_iff' measurableSet_Ioc).2 (Filter.Eventually.of_forall fun t ht =>
              mul_nonneg hr0.le (Real.rpow_nonneg ht.1.le _)))]
          congr 1
          rw [← intervalIntegral.integral_of_le hb0.le, intervalIntegral.integral_const_mul,
            integral_rpow (Or.inl (by linarith)), Real.zero_rpow (by linarith)]
          have : r - 1 - 1 + 1 = r - 1 := by ring
          rw [this]
          have : r - 1 ≠ 0 := by linarith
          field_simp
          ring
        have ha : r - 1 + -(3 / 2 : ℝ) < -1 := by linarith
        have I2 : ∫⁻ t in Ioi b, ENNReal.ofReal (r * B ^ (3 / 2 : ℝ) * t ^ (r - 1 + -(3 / 2))) =
            ENNReal.ofReal (r * B ^ (3 / 2 : ℝ) *
              (-b ^ (r - 1 + -(3 / 2) + 1) / (r - 1 + -(3 / 2) + 1))) := by
          have hon : IntegrableOn (fun t : ℝ => r * B ^ (3 / 2 : ℝ) * t ^ (r - 1 + -(3 / 2)))
              (Ioi b) := (integrableOn_Ioi_rpow_of_lt ha hb0).const_mul _
          rw [← ofReal_integral_eq_lintegral_ofReal hon
            ((ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun t ht =>
              mul_nonneg (mul_nonneg hr0.le (Real.rpow_nonneg hB.le _))
                (Real.rpow_nonneg (hb0.le.trans (le_of_lt ht)) _)))]
          congr 1
          rw [integral_const_mul, integral_Ioi_rpow_of_lt ha hb0]
        rw [I1, I2, ← ENNReal.ofReal_add]
        · congr 1
          rw [hbr, hbr]
          have e1 : B ^ (3 / 2 : ℝ) * B ^ (3 * (r - 1 + -(3 / 2) + 1)) = B ^ (3 * (r - 1)) := by
            rw [← Real.rpow_add hB]; congr 1; ring
          have h32 : r - 1 + -(3 / 2 : ℝ) + 1 = r - 3 / 2 := by ring
          have hr1 : r - 1 ≠ 0 := by linarith
          have hr2 : r - 3 / 2 ≠ 0 := by linarith
          have e2 : r * B ^ (3 / 2 : ℝ) *
              (-B ^ (3 * (r - 1 + -(3 / 2) + 1)) / (r - 1 + -(3 / 2) + 1)) =
              r / (3 / 2 - r) * B ^ (3 * (r - 1)) := by
            have hq : (3 / 2 - r) = -(r - 3 / 2) := by ring
            rw [← e1, h32, hq, div_neg]
            field_simp
          rw [e2]
          ring
        · exact mul_nonneg (div_nonneg hr0.le (by linarith)) (Real.rpow_nonneg hb0.le _)
        · exact mul_nonneg (mul_nonneg hr0.le (Real.rpow_nonneg hB.le _))
            (div_nonneg_of_nonpos (neg_nonpos.2 (Real.rpow_nonneg hb0.le _)) (by linarith))

/-- Finite-set sums are controlled by the lattice weak `3/2` norm. -/
theorem finset_sum_le_weak {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    (F : (Fin 6 → ℤ) → ℝ) (hF0 : ∀ x, 0 ≤ F x)
    (hN : latticeWeakNorm L β (3 / 2) F ≠ ⊤) (E : Finset (Fin 6 → ℤ)) :
    ∑ x ∈ E, F x ≤ (latticeWeakNorm L β (3 / 2) F).toReal / corrLength L β ^ 2 *
      (E.card : ℝ) ^ (1 / 3 : ℝ) := by
  set ξ := corrLength L β with hξdef
  set N := latticeWeakNorm L β (3 / 2) F with hNdef
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  set a : ℝ := (ξ ^ 6)⁻¹ with ha
  have ha0 : 0 < a := by positivity
  set m : Measure (Fin 6 → ℤ) := ENNReal.ofReal a • Measure.count with hm
  have hc0 : (0 : ℝ) < E.card := by exact_mod_cast hE.card_pos
  have hmE : m (E : Set (Fin 6 → ℤ)) = ENNReal.ofReal (a * E.card) := by
    rw [hm, smul_apply, Measure.count_apply_finset, smul_eq_mul,
      ENNReal.ofReal_mul ha0.le, ENNReal.ofReal_natCast]
  have hint : ∫⁻ x in (E : Set (Fin 6 → ℤ)), ‖ξ ^ 6 * F x‖ₑ ∂m = ENNReal.ofReal (∑ x ∈ E, F x) := by
    rw [lintegral_finset]
    rw [ENNReal.ofReal_sum_of_nonneg (fun x _ => hF0 x)]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [hm, smul_apply, Measure.count_singleton, smul_eq_mul, mul_one,
      Real.eNorm_of_nonneg (by have := hF0 x; positivity), ← ENNReal.ofReal_mul (by
        have := hF0 x; positivity)]
    congr 1
    rw [ha]
    field_simp
  have hmpos : 0 < m (E : Set (Fin 6 → ℤ)) := by
    rw [hmE]; exact ENNReal.ofReal_pos.2 (by positivity)
  have hmtop : m (E : Set (Fin 6 → ℤ)) < ⊤ := by rw [hmE]; exact ENNReal.ofReal_lt_top
  have h := Auxiliary24.le_weakN (m := m) (p := 3 / 2) (f := fun x => ξ ^ 6 * F x)
    (E := (E : Set (Fin 6 → ℤ))) E.measurableSet hmpos hmtop
  have hle : N ≥ m (E : Set (Fin 6 → ℤ)) ^ (-(1 - 1 / (3 / 2 : ℝ))) *
      ∫⁻ x in (E : Set (Fin 6 → ℤ)), ‖ξ ^ 6 * F x‖ₑ ∂m := h
  rw [hint, hmE, ENNReal.ofReal_rpow_of_pos (by positivity),
    ← ENNReal.ofReal_mul (by positivity)] at hle
  have hle2 := ENNReal.toReal_mono hN hle
  rw [ENNReal.toReal_ofReal (mul_nonneg (by positivity)
    (Finset.sum_nonneg fun x _ => hF0 x))] at hle2
  have e1 : (a * E.card) ^ (-(1 - 1 / (3 / 2 : ℝ))) * ∑ x ∈ E, F x ≤ N.toReal := hle2
  have e2 : (a * (E.card : ℝ)) ^ (1 / 3 : ℝ) = (ξ ^ 2)⁻¹ * (E.card : ℝ) ^ (1 / 3 : ℝ) := by
    rw [Real.mul_rpow ha0.le hc0.le, ha, Real.inv_rpow (by positivity)]
    congr 2
    rw [← Real.rpow_natCast, ← Real.rpow_mul hξ.le]
    norm_num
  have e3 : (a * (E.card : ℝ)) ^ (-(1 - 1 / (3 / 2 : ℝ))) = ((a * (E.card : ℝ)) ^ (1 / 3 : ℝ))⁻¹ := by
    rw [← Real.rpow_neg (by positivity)]
    congr 1
    norm_num
  rw [e3, e2] at e1
  have hpos : 0 < (ξ ^ 2)⁻¹ * (E.card : ℝ) ^ (1 / 3 : ℝ) := by positivity
  rw [inv_mul_le_iff₀ hpos] at e1
  calc _ ≤ _ := e1
    _ = _ := by field_simp

private theorem scaling_alg {ξ n C r : ℝ} (hξ : 0 < ξ) (hn : 0 ≤ n) (hC : 0 ≤ C) (hr : 1 < r) :
    ξ ^ (6 * (1 - 1 / r)) * (C * (n / ξ ^ 2) ^ (3 * (r - 1))) ^ (1 / r) =
      C ^ (1 / r) * n ^ (3 * (1 - 1 / r)) := by
  have hr0 : 0 < r := by linarith
  have hnx : 0 ≤ n / ξ ^ 2 := by positivity
  rw [Real.mul_rpow hC (Real.rpow_nonneg hnx _), ← Real.rpow_mul hnx, Real.div_rpow hn (by positivity),
    ← Real.rpow_natCast, ← Real.rpow_mul hξ.le]
  have e : 3 * (r - 1) * (1 / r) = 3 * (1 - 1 / r) := by field_simp
  rw [e]
  have hpos : 0 < ξ ^ ((2 : ℕ) * (3 * (1 - 1 / r))) := Real.rpow_pos_of_pos hξ _
  have e2 : ((2 : ℕ) : ℝ) * (3 * (1 - 1 / r)) = 6 * (1 - 1 / r) := by push_cast; ring
  rw [e2]
  have hp : 0 < ξ ^ (6 * (1 - 1 / r)) := Real.rpow_pos_of_pos hξ _
  field_simp

/-- Interpolation between mass one and the weak `3/2` norm (scaled `ℓ^r` norm). -/
theorem scaledNorm_le_weak {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    (F : (Fin 6 → ℤ) → ℝ) (hF0 : ∀ x, 0 ≤ F x) (hs : Summable F) (hmass : ∑' x, F x ≤ 1)
    {r : ℝ} (h1 : 1 < r) (h2 : r < 3 / 2) :
    scaledNorm L β (ENNReal.ofReal r) F ≤
      ENNReal.ofReal ((r * (1 / (r - 1) + 1 / (3 / 2 - r))) ^ (1 / r)) *
        latticeWeakNorm L β (3 / 2) F ^ (3 * (1 - 1 / r)) := by
  have hr0 : 0 < r := by linarith
  have he : 0 < 3 * (1 - 1 / r) := by
    have : 1 / r < 1 := by rw [div_lt_one hr0]; exact h1
    linarith
  set N := latticeWeakNorm L β (3 / 2) F with hNdef
  set C : ℝ := r * (1 / (r - 1) + 1 / (3 / 2 - r)) with hC
  have hC0 : 0 ≤ C := by
    have : 0 < 3 / 2 - r := by linarith
    have : 0 < r - 1 := by linarith
    positivity
  by_cases hN : N = ⊤
  · have hCpos : 0 < ENNReal.ofReal (C ^ (1 / r)) := ENNReal.ofReal_pos.2 (by
      have : 0 < 3 / 2 - r := by linarith
      have : 0 < r - 1 := by linarith
      have : 0 < C := by positivity
      positivity)
    rw [hN, ENNReal.top_rpow_of_pos he, ENNReal.mul_top hCpos.ne']
    exact le_top
  have hweak := finset_sum_le_weak hξ F hF0 hN
  set n : ℝ := N.toReal with hn
  have hn0 : 0 ≤ n := ENNReal.toReal_nonneg
  have hRHS : ENNReal.ofReal (C ^ (1 / r)) * N ^ (3 * (1 - 1 / r)) =
      ENNReal.ofReal (C ^ (1 / r) * n ^ (3 * (1 - 1 / r))) := by
    rw [ENNReal.ofReal_mul (Real.rpow_nonneg hC0 _), ← ENNReal.ofReal_toReal hN,
      ENNReal.ofReal_rpow_of_nonneg hn0 he.le]
  rw [hRHS]
  rcases hn0.eq_or_lt with h0 | hpos
  · have hF : ∀ x, F x = 0 := fun x => by
      have := hweak {x}
      rw [← h0] at this
      simp at this
      exact le_antisymm this (hF0 x)
    have : F = 0 := funext hF
    rw [this, ← h0, Real.zero_rpow he.ne']
    simp [scaledNorm]
  · have hB : 0 < n / corrLength L β ^ 2 := by positivity
    have hsum := rpow_tsum_le F hF0 hs hmass hB hweak h1 h2
    have hrp : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr0.le
    rw [scaledNorm, eLpNorm_count_eq_tsum (by simpa using hr0) ENNReal.ofReal_ne_top, hrp]
    have hsum' : ∑' x, ‖F x‖ₑ ^ r = ∑' x, ENNReal.ofReal (F x ^ r) := by
      refine tsum_congr fun x => ?_
      rw [Real.eNorm_eq_ofReal (hF0 x), ENNReal.ofReal_rpow_of_nonneg (hF0 x) hr0.le]
    rw [hsum']
    calc ENNReal.ofReal (corrLength L β ^ (6 * (1 - r⁻¹))) * (∑' x, ENNReal.ofReal (F x ^ r)) ^ (1 / r)
        ≤ ENNReal.ofReal (corrLength L β ^ (6 * (1 - r⁻¹))) *
          (ENNReal.ofReal (C * (n / corrLength L β ^ 2) ^ (3 * (r - 1)))) ^ (1 / r) := by
          gcongr
      _ = ENNReal.ofReal (corrLength L β ^ (6 * (1 - 1 / r)) *
          (C * (n / corrLength L β ^ 2) ^ (3 * (r - 1))) ^ (1 / r)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
            ← ENNReal.ofReal_mul (by positivity), one_div]
      _ = _ := by rw [scaling_alg hξ hn0 hC0 h1]

theorem tsum_interaction_le_one' (L : ℕ) : (∑' w : Fin 6 → ℤ, interaction L w) ≤ 1 := by
  cases L with
  | zero => simp [interaction]
  | succ k =>
      rw [Bridge.interaction_eq_boxStep,
        PercLib.Analysis.tsum_boxStep (by decide) (by omega)]

/-- The convolution `F = J * μ` is nonnegative, summable, of mass at most one. -/
theorem conv_props {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∀ x, 0 ≤ ∑' y, interaction L y * normalizedTwoPoint L β (x - y)) ∧
    Summable (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)) ∧
    ∑' x, ∑' y, interaction L y * normalizedTwoPoint L β (x - y) ≤ 1 := by
  have hμ := summable_normalizedTwoPoint hβ
  have hμ1 := tsum_normalizedTwoPoint hβ
  have hJ := Bridge.summable_interaction L
  have hJ0 := Bridge.interaction_nonneg L
  obtain ⟨f, hf⟩ : ∃ f : (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ,
      f = fun q => interaction L q.1 * normalizedTwoPoint L β (q.2 - q.1) := ⟨_, rfl⟩
  have hfq : ∀ y x, f (y, x) = interaction L y * normalizedTwoPoint L β (x - y) := fun y x => by
    rw [hf]
  have hrow : ∀ y, Summable fun x => f (y, x) := fun y => by
    simp_rw [hfq]
    exact ((Equiv.subRight y).summable_iff.mpr hμ).mul_left _
  have hrows : ∀ y, ∑' x, f (y, x) = interaction L y := fun y => by
    simp_rw [hfq]
    have h := (Equiv.subRight y).tsum_eq (normalizedTwoPoint L β)
    simp only [Equiv.subRight_apply] at h
    rw [tsum_mul_left, h, hμ1, mul_one]
  have hf0 : ∀ q, 0 ≤ f q := fun q => by
    rw [hf]
    exact mul_nonneg (hJ0 _) (normalizedTwoPoint_nonneg L β _)
  have hsum : Summable f := by
    rw [summable_prod_of_nonneg hf0]
    exact ⟨hrow, by simpa [hrows] using hJ⟩
  have hcol : ∀ x, Summable fun y => f (y, x) := fun x => hsum.prod_symm.prod_factor x
  have hsum' : Summable (Function.uncurry fun b c => f (b, c)) := by
    have : Function.uncurry (fun b c => f (b, c)) = f := by funext q; rfl
    rw [this]; exact hsum
  have hcomm := hsum'.tsum_comm' (fun y => hrow y) hcol
  have hFx : ∀ x, ∑' y, interaction L y * normalizedTwoPoint L β (x - y) = ∑' y, f (y, x) :=
    fun x => by simp_rw [hfq]
  simp_rw [hFx]
  refine ⟨fun x => tsum_nonneg fun y => hf0 _, ?_, ?_⟩
  · exact hsum.prod_symm.prod
  · rw [hcomm]
    simp_rw [hrows]
    exact tsum_interaction_le_one' L

private theorem norm_mFourier_le_one' (θ : UnitAddTorus (Fin 6)) (z : Fin 6 → ℤ) :
    ‖mFourier z θ‖ ≤ 1 := by
  have h := ContinuousMap.norm_coe_le_norm (mFourier z) θ
  rwa [mFourier_norm] at h

private theorem continuous_fourier_series' {f : (Fin 6 → ℤ) → ℂ} (hf : Summable fun x => ‖f x‖) :
    Continuous fun θ : UnitAddTorus (Fin 6) => ∑' x, f x • mFourier x θ := by
  refine continuous_tsum (u := fun x => ‖f x‖) (fun x => ?_) hf fun x θ => ?_
  · exact (mFourier x).continuous.const_smul (f x)
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_le_one' θ x)

theorem continuous_phi' {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Continuous (phi L β) := by
  have h : Continuous fun θ : UnitAddTorus (Fin 6) =>
      ∑' x, (normalizedTwoPoint L β x : ℂ) • mFourier x θ := by
    refine continuous_fourier_series' (Summable.of_norm_bounded (summable_normalizedTwoPoint hβ) ?_)
    intro x
    rw [norm_norm, Complex.norm_real]
    exact (Real.norm_of_nonneg (normalizedTwoPoint_nonneg L β x)).le
  exact Complex.continuous_re.comp h

/-- Integrability of `φ^p` and the integral bound by the `L^p(ν)` norm. -/
theorem phi_rpow_integral_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {p : ℝ} (hp : 1 < p) :
    Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) ∧
    ENNReal.ofReal (∫ θ, phi L β θ ^ p ∂nuMeasure L β) ≤
      eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β) ^ p := by
  have hp0 : 0 < p := by linarith
  have hcont := continuous_phi' hβ
  have hmeas : AEStronglyMeasurable (fun θ => phi L β θ ^ p) (nuMeasure L β) :=
    ((Real.continuous_rpow_const hp0.le).comp hcont).aestronglyMeasurable
  have hX : eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β) ^ p =
      ∫⁻ θ, ‖phi L β θ‖ₑ ^ p ∂nuMeasure L β := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hp0) ENNReal.ofReal_ne_top hcont.aestronglyMeasurable,
      ENNReal.toReal_ofReal hp0.le, ← ENNReal.rpow_mul]
    rw [one_div, inv_mul_cancel₀ hp0.ne', ENNReal.rpow_one]
  have hle : ∫⁻ θ, ‖phi L β θ ^ p‖ₑ ∂nuMeasure L β ≤ ∫⁻ θ, ‖phi L β θ‖ₑ ^ p ∂nuMeasure L β := by
    refine lintegral_mono fun θ => ?_
    rw [Real.eNorm_eq_ofReal_abs, Real.eNorm_eq_ofReal_abs,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp0.le]
    exact ENNReal.ofReal_le_ofReal (Real.abs_rpow_le_abs_rpow _ _)
  rw [hX]
  have hi : Integrable (fun θ => phi L β θ ^ p) (nuMeasure L β) :=
    ((Real.continuous_rpow_const hp0.le).comp hcont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨hi, ?_⟩
  · calc ENNReal.ofReal (∫ θ, phi L β θ ^ p ∂nuMeasure L β)
        ≤ ENNReal.ofReal (∫ θ, ‖phi L β θ ^ p‖ ∂nuMeasure L β) :=
          ENNReal.ofReal_le_ofReal (le_trans (le_abs_self _) (abs_integral_le_integral_abs.trans
            (by simp [Real.norm_eq_abs])))
      _ = ∫⁻ θ, ‖phi L β θ ^ p‖ₑ ∂nuMeasure L β := ofReal_integral_norm_eq_lintegral_eNorm hi
      _ ≤ _ := hle

noncomputable def atom (L : ℕ) (β : ℝ≥0) : (Fin 6 → ℤ) → ℝ :=
  fun x => if x = 0 then (chiReal L β)⁻¹ else 0

theorem scaledNorm_atom {L : ℕ} {β : ℝ≥0} (hχ : 0 < chiReal L β) {r : ℝ} (hr : 0 < r) :
    scaledNorm L β (ENNReal.ofReal r) (atom L β) =
      ENNReal.ofReal (corrLength L β ^ (6 * (1 - 1 / r)) * (chiReal L β)⁻¹) := by
  have hrp : (ENNReal.ofReal r).toReal = r := ENNReal.toReal_ofReal hr.le
  rw [scaledNorm, eLpNorm_count_eq_tsum (by simpa using hr) ENNReal.ofReal_ne_top, hrp]
  have : ∑' x, ‖atom L β x‖ₑ ^ r = ENNReal.ofReal ((chiReal L β)⁻¹) ^ r := by
    rw [tsum_eq_single (0 : Fin 6 → ℤ)]
    · simp only [atom, ite_true, Real.eNorm_eq_ofReal (inv_nonneg.2 hχ.le)]
    · intro x hx
      simp [atom, hx, ENNReal.zero_rpow_of_pos hr]
  rw [this, ← ENNReal.rpow_mul, mul_one_div_cancel hr.ne', ENNReal.rpow_one, one_div,
    ENNReal.ofReal_mul (Real.rpow_nonneg (corrLength_nonneg L β) _)]

/-- Scaled Hausdorff–Young plus the first-edge bound:
`‖φ‖_(p, ν) ≤ ξ^(6/p)/χ + β ‖J * μ‖_(r)`, `r = p/(p-1)`. -/
theorem eLpNorm_phi_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {p r : ℝ} (hp : 3 < p) (hr : r = p / (p - 1)) :
    eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β) ≤
      scaledNorm L β (ENNReal.ofReal r) (atom L β) +
        ENNReal.ofReal (β : ℝ) * scaledNorm L β (ENNReal.ofReal r)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)) := by
  have hp1 : 1 < p := by linarith
  have hpm : 0 < p - 1 := by linarith
  have hconj : p.HolderConjugate r := by
    rw [Real.holderConjugate_iff, hr]
    refine ⟨hp1, ?_⟩
    field_simp
    ring
  have hr2 : r ≤ 2 := by
    rw [hr, div_le_iff₀ hpm]; linarith
  have hμ := summable_normalizedTwoPoint hβ
  set F : (Fin 6 → ℤ) → ℝ := fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)
    with hF
  have hsumc : Summable fun x => ‖(normalizedTwoPoint L β x : ℂ)‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun x => ?_) hμ
    rw [Complex.norm_real, Real.norm_of_nonneg (normalizedTwoPoint_nonneg L β x)]
  have hHY : eLpNorm (fun θ => ∑' x, (normalizedTwoPoint L β x : ℂ) • mFourier x θ)
      (ENNReal.ofReal p) (nuMeasure L β) ≤
      scaledNorm L β (ENNReal.ofReal r) (fun x => (normalizedTwoPoint L β x : ℂ)) := by
    have := hconj.symm.ennrealOfReal
    refine eLpNorm_tsum_smul_mFourier_nuMeasure_le L β hsumc (p := ENNReal.ofReal r)
      (q := ENNReal.ofReal p) ?_
    calc ENNReal.ofReal r ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal hr2
      _ = 2 := by simp
  have hphi : eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β) ≤
      eLpNorm (fun θ => ∑' x, (normalizedTwoPoint L β x : ℂ) • mFourier x θ)
        (ENNReal.ofReal p) (nuMeasure L β) := by
    refine eLpNorm_mono (continuous_phi' hβ).aestronglyMeasurable fun θ => ?_
    exact Complex.abs_re_le_norm _
  refine hphi.trans (hHY.trans ?_)
  -- pointwise first-edge bound
  have hpt : ∀ x, ‖(normalizedTwoPoint L β x : ℂ)‖ ≤ ‖atom L β x + (β : ℝ) * F x‖ := by
    intro x
    have hF0 : 0 ≤ F x := tsum_nonneg fun y =>
      mul_nonneg (Bridge.interaction_nonneg L y) (normalizedTwoPoint_nonneg L β _)
    have hχ : 0 ≤ (chiReal L β)⁻¹ := inv_nonneg.2 (ENNReal.toReal_nonneg.trans_eq (chiReal_coe L β).symm)
    have h1 : 0 ≤ atom L β x := by unfold atom; split_ifs <;> simp [hχ]
    rw [Complex.norm_real, Real.norm_of_nonneg (normalizedTwoPoint_nonneg L β x),
      Real.norm_of_nonneg (add_nonneg h1 (mul_nonneg β.coe_nonneg hF0))]
    have := first_edge_bound L β x
    simpa [atom] using this
  have hmono : scaledNorm L β (ENNReal.ofReal r) (fun x => (normalizedTwoPoint L β x : ℂ)) ≤
      scaledNorm L β (ENNReal.ofReal r) (fun x => atom L β x + (β : ℝ) * F x) := by
    unfold scaledNorm
    gcongr
    exact eLpNorm_mono (measurable_of_countable _).aestronglyMeasurable hpt
  refine hmono.trans ?_
  unfold scaledNorm
  have hadd : eLpNorm (fun x => atom L β x + (β : ℝ) * F x) (ENNReal.ofReal r) Measure.count ≤
      eLpNorm (atom L β) (ENNReal.ofReal r) Measure.count +
        ENNReal.ofReal (β : ℝ) * eLpNorm F (ENNReal.ofReal r) Measure.count := by
    have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal r := by
      rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (by linarith [hconj.symm.lt])
    have := eLpNorm_add_le (f := atom L β) (g := fun x => (β : ℝ) * F x) (μ := Measure.count) h1
    have h2 : eLpNorm (fun x => (β : ℝ) * F x) (ENNReal.ofReal r) Measure.count =
        ENNReal.ofReal (β : ℝ) * eLpNorm F (ENNReal.ofReal r) Measure.count := by
      have := eLpNorm_const_smul (μ := (Measure.count : Measure (Fin 6 → ℤ)))
        (p := ENNReal.ofReal r) (β : ℝ) F
      rw [show (fun x => (β : ℝ) * F x) = (β : ℝ) • F from rfl, this,
        Real.eNorm_eq_ofReal β.coe_nonneg]
    rw [← h2]
    exact this
  calc _ ≤ ENNReal.ofReal (corrLength L β ^ (6 * (1 - (ENNReal.ofReal r).toReal⁻¹))) *
        (eLpNorm (atom L β) (ENNReal.ofReal r) Measure.count +
          ENNReal.ofReal (β : ℝ) * eLpNorm F (ENNReal.ofReal r) Measure.count) := by gcongr
    _ = _ := by rw [mul_add, mul_left_comm]

/-- The interpolation constant at exponent `p`, with `r = p/(p-1)`. -/
noncomputable def interpConst (p : ℝ) : ℝ :=
  (p / (p - 1)) * (1 / (p / (p - 1) - 1) + 1 / (3 / 2 - p / (p - 1)))

theorem interpConst_nonneg {p : ℝ} (hp : 3 < p) : 0 ≤ interpConst p := by
  have hpm : 0 < p - 1 := by linarith
  have h1 : 0 < p / (p - 1) := by positivity
  have h2 : 0 < p / (p - 1) - 1 := by
    rw [sub_pos, one_lt_div hpm]; linarith
  have h3 : 0 < 3 / 2 - p / (p - 1) := by
    rw [sub_pos, div_lt_iff₀ hpm]; linarith
  unfold interpConst
  positivity

/-- The `p`-th power of the `L^p(ν)` norm of `φ`. -/
theorem phi_norm_pow_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) {p : ℝ} (hp : 3 < p) (hβ2 : (β : ℝ) ≤ 2) {Kat : ℝ}
    (hKat : corrLength L β ^ 6 / chiReal L β ^ p ≤ Kat) :
    eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β) ^ p ≤
      2 ^ (p - 1) * (ENNReal.ofReal Kat + ENNReal.ofReal (2 ^ p * interpConst p ^ (p - 1)) *
        latticeWeakNorm L β (3 / 2)
          (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)) ^ 3) := by
  have hp1 : 1 < p := by linarith
  have hp0 : 0 < p := by linarith
  have hpm : 0 < p - 1 := by linarith
  obtain ⟨r, hr⟩ : ∃ r, r = p / (p - 1) := ⟨_, rfl⟩
  have hr1 : 1 < r := by rw [hr, one_lt_div hpm]; linarith
  have hr2 : r < 3 / 2 := by rw [hr, div_lt_iff₀ hpm]; linarith
  have hr0 : 0 < r := by linarith
  have e1 : 1 - 1 / r = 1 / p := by rw [hr]; field_simp; ring
  have hχ : 0 < chiReal L β := by
    have h := chiReal_pos (β := (β : ℝ)) (by simpa using hβ)
    exact h
  obtain ⟨hF0, hFs, hFm⟩ := conv_props hβ
  set F : (Fin 6 → ℤ) → ℝ := fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y)
    with hF
  set N := latticeWeakNorm L β (3 / 2) F with hN
  set C := interpConst p with hC
  have hC' : C = r * (1 / (r - 1) + 1 / (3 / 2 - r)) := by rw [hC, interpConst, hr]
  have hC0 : 0 ≤ C := interpConst_nonneg hp
  have hSF := scaledNorm_le_weak hξ F hF0 hFs hFm hr1 hr2
  rw [← hC', e1] at hSF
  have hE := eLpNorm_phi_le hβ hp hr
  set A := scaledNorm L β (ENNReal.ofReal r) (atom L β) with hA
  set Y : ℝ≥0∞ := ENNReal.ofReal 2 * (ENNReal.ofReal (C ^ (1 / r)) * N ^ (3 * (1 / p))) with hY
  have hAY : eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β) ≤ A + Y := by
    refine hE.trans (add_le_add le_rfl ?_)
    calc ENNReal.ofReal (β : ℝ) * scaledNorm L β (ENNReal.ofReal r) F
        ≤ ENNReal.ofReal 2 * (ENNReal.ofReal (C ^ (1 / r)) * N ^ (3 * (1 / p))) :=
          mul_le_mul' (ENNReal.ofReal_le_ofReal hβ2) hSF
      _ = Y := rfl
  have h1 : eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β) ^ p ≤ (A + Y) ^ p :=
    ENNReal.rpow_le_rpow hAY hp0.le
  refine h1.trans ((ENNReal.rpow_add_le_mul_rpow_add_rpow A Y hp1.le).trans ?_)
  refine mul_le_mul' le_rfl (add_le_add ?_ ?_)
  ·
    rw [hA, scaledNorm_atom hχ hr0, e1, ENNReal.ofReal_rpow_of_nonneg
      (mul_nonneg (Real.rpow_nonneg hξ.le _) (inv_nonneg.2 hχ.le)) hp0.le]
    refine ENNReal.ofReal_le_ofReal (le_trans (le_of_eq ?_) hKat)
    rw [Real.mul_rpow (Real.rpow_nonneg hξ.le _) (inv_nonneg.2 hχ.le), ← Real.rpow_mul hξ.le,
      Real.inv_rpow hχ.le]
    have : 6 * (1 / p) * p = 6 := by field_simp
    rw [this, show ((6 : ℝ)) = ((6 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, div_eq_mul_inv]
  · rw [hY, ENNReal.mul_rpow_of_nonneg _ _ hp0.le, ENNReal.mul_rpow_of_nonneg _ _ hp0.le,
      ← ENNReal.rpow_mul, ENNReal.ofReal_rpow_of_nonneg (by positivity) hp0.le,
      ENNReal.ofReal_rpow_of_nonneg (Real.rpow_nonneg hC0 _) hp0.le,
      ← Real.rpow_mul hC0]
    have e2 : 1 / r * p = p - 1 := by rw [hr]; field_simp
    have e3 : 3 * (1 / p) * p = (3 : ℕ) := by field_simp; norm_num
    rw [e2, e3, ENNReal.rpow_natCast, ← mul_assoc,
      ← ENNReal.ofReal_mul (by positivity)]

end Auxiliary336

end Z6
