module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Clock
import Z6.TwoPoint.Inputs.Clock
import Z6.Bridge.Law
import Z6.Bridge.Critical

/-!
# The weak bound for the two-point function
One allowed step transfers the weak norm of `J * μ` to `μ`.
-/

public section
open MeasureTheory Set
open scoped NNReal ENNReal

namespace Z6.TwoPoint.Inputs

variable {L : ℕ} {β : ℝ≥0}

theorem weakBound_mono {a B B' : ℝ} {μ : Pt → ℝ} (ha : 0 ≤ a) (hB : B ≤ B') (h : WeakBound a B μ) :
    WeakBound a B' μ := fun E =>
  (h E).trans (mul_le_mul_of_nonneg_right hB (Real.rpow_nonneg (by positivity) _))

theorem step_summable (hb : Subcritical L β) (x : Pt) :
    Summable fun y => interaction L y * normalizedTwoPoint L β (x - y) :=
  Summable.of_nonneg_of_le
    (fun y => mul_nonneg (Bridge.interaction_nonneg L y) (normalizedTwoPoint_nonneg L β _))
    (fun y => mul_le_of_le_one_right (Bridge.interaction_nonneg L y) (mu_le_one hb _))
    (Bridge.summable_interaction L)

/-- Source: `tp:profiles`, step 2. -/
theorem weak_of_norm (hL : 1 ≤ L) (hb : Subcritical L β) (hξ : 0 < corrLength L β) {K : ℝ}
    (hK : 0 ≤ K)
    (h : (latticeWeakNorm L β (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤ ENNReal.ofReal K) :
    WeakBound (corrLength L β ^ 6) ((entryJ L)⁻¹ * K ^ (1 / 3 : ℝ)) (normalizedTwoPoint L β) := by
  intro E
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  set f : Pt → ℝ := fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y) with hf
  set a := corrLength L β ^ 6 with ha
  have ha0 : 0 < a := pow_pos hξ 6
  have hj := entryJ_pos hL
  have hf0 (x : Pt) : 0 ≤ f x := tsum_nonneg fun y =>
    mul_nonneg (Bridge.interaction_nonneg L y) (normalizedTwoPoint_nonneg L β _)
  let v : Pt := Pi.single 0 1
  have hv : interaction L v = entryJ L := by
    rw [interaction_eq_ite]
    refine ite_eq_left ⟨fun h0 => by simpa [v] using congrFun h0 0, fun i => ?_⟩
    rcases eq_or_ne i 0 with rfl | hi
    · simpa [v] using hL
    · simp [v, hi]
  have hstep (x : Pt) : entryJ L * normalizedTwoPoint L β x ≤ f (x + v) := by
    have := (step_summable hb (x + v)).le_tsum v fun y _ =>
      mul_nonneg (Bridge.interaction_nonneg L y) (normalizedTwoPoint_nonneg L β _)
    simpa only [hv, add_sub_cancel_right] using this
  let E' : Finset Pt := E.map (addRightEmbedding v)
  have hcard : E'.card = E.card := Finset.card_map _
  have hsum : entryJ L * ∑ x ∈ E, normalizedTwoPoint L β x ≤ ∑ x ∈ E', f x := by
    rw [Finset.mul_sum, Finset.sum_map]
    exact Finset.sum_le_sum fun x _ => hstep x
  set M : Measure Pt := ENNReal.ofReal a⁻¹ • Measure.count with hM
  have hc0 : (0 : ℝ) < E.card := Nat.cast_pos.2 hE.card_pos
  have hME : M (E' : Set Pt) = ENNReal.ofReal (E.card / a) := by
    rw [hM, _root_.smul_apply, Measure.count_apply_finset, hcard, smul_eq_mul,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    congr 1; ring
  have hint : ∫⁻ x in (E' : Set Pt), ‖a * f x‖ₑ ∂M = ENNReal.ofReal (∑ x ∈ E', f x) := by
    rw [hM, Measure.restrict_smul, lintegral_smul_measure, lintegral_finset]
    simp only [Measure.count_singleton, mul_one]
    rw [smul_eq_mul, ENNReal.ofReal_sum_of_nonneg fun x _ => hf0 x, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Real.eNorm_of_nonneg (mul_nonneg ha0.le (hf0 x)), ← ENNReal.ofReal_mul (by positivity)]
    congr 1; field_simp
  have hpos : 0 < (E.card : ℝ) / a := by positivity
  have hw : M (E' : Set Pt) ^ (-(1 - 1 / (3 / 2 : ℝ))) *
      ∫⁻ x in (E' : Set Pt), ‖a * f x‖ₑ ∂M ≤ latticeWeakNorm L β (3 / 2) f := by
    unfold latticeWeakNorm weakN
    refine le_iSup₂_of_le (E' : Set Pt) E'.measurableSet ?_
    refine le_iSup₂_of_le ?_ ?_ le_rfl
    · change 0 < M _
      rw [hME]; exact ENNReal.ofReal_pos.2 hpos
    · change M _ < ⊤
      rw [hME]; exact ENNReal.ofReal_lt_top
  have hW : latticeWeakNorm L β (3 / 2) f ≤ ENNReal.ofReal (K ^ (1 / 3 : ℝ)) := by
    have h1 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 3)
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
      ENNReal.ofReal_rpow_of_nonneg hK (by norm_num)] at h1
    simpa using h1
  have hfin := hw.trans hW
  rw [hME, hint, ENNReal.ofReal_rpow_of_pos hpos, ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_le_ofReal_iff (by positivity)] at hfin
  have e : (-(1 - 1 / (3 / 2 : ℝ))) = -(1 / 3) := by norm_num
  rw [e, Real.rpow_neg hpos.le, inv_mul_le_iff₀ (by positivity)] at hfin
  have h3 := hsum.trans hfin
  rw [← le_div_iff₀' hj] at h3
  refine h3.trans (le_of_eq ?_)
  ring

end Z6.TwoPoint.Inputs
end
