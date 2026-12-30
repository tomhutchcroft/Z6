module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Switching.Fixed
public import Z6.TwoPoint.Switching.Late
public import Z6.TwoPoint.Library

/-!
# The small side at late times
Source: `tp:small`.
-/

public section
open MeasureTheory Filter Asymptotics Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Switching

theorem piece_sum {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β) (k : ℕ) {R : ℝ}
    (hR : 2 ≤ R) : Real.exp ((β : ℝ) * aBond L β * k / (8 * Real.sqrt R)) *
      ∑' u, piece L β k R u ≤ 2 * Real.exp 1 := by
  have hc := chi_pos hs
  have h := mid_sum hL hb k hR
  have htop : ENNReal.ofReal (2 * Real.exp 1) * susceptibility L β ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (susceptibility_lt_top hs).ne
  have h2 := ENNReal.toReal_mono htop h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le,
    ENNReal.toReal_ofReal (by positivity), ← chiReal_coe,
    ENNReal.tsum_toReal_eq fun u => measure_ne_top _ _] at h2
  unfold piece
  rw [tsum_div_const, mul_div_assoc', div_le_iff₀ hc]
  exact h2

theorem beta_aBond_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) :
    (β : ℝ) * aBond L β ≤ 1 := by
  have hj := entryJ_pos hL
  have hb' : (0 : ℝ) < β := hb
  have h := Real.add_one_le_exp ((β : ℝ) * entryJ L)
  have h0 : 0 < (β : ℝ) * entryJ L := by positivity
  rw [aBond, mul_div_assoc', div_le_one (by linarith)]
  linarith

theorem nCut_ge {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β) :
    (β : ℝ) * (flowG L β * chiReal L β) ≤ nCut L β := by
  have hp := mul_pos (flowG_pos hL hs) (chi_pos hs)
  rw [nCut, le_div_iff₀ (aBond_pos hL hb)]
  nlinarith [mul_le_mul_of_nonneg_right (beta_aBond_le hL hb) hp.le]

/-- The pivotal exponent: `β a k / (8 √(hζ)) ≥ c² / (8 h^(1/4))`. -/
theorem exponent_ge {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : 0 < β) (hs : Subcritical L β) {c η : ℝ}
    (hc : 0 < c) (hη : 0 < η) (h1 : c ≤ β) (h2 : c * Real.sqrt (flowV L β) ≤ flowG L β) :
    c ^ 2 / 8 * η⁻¹ ≤ (β : ℝ) * aBond L β * (⌈nCut L β * η⌉₊ : ℕ) /
      (8 * Real.sqrt (η ^ 4 * zetaReal L β)) := by
  have hχ := chi_pos hs
  have hV : 0 < flowV L β := (flowG_flowV_bounds hL hs).2.2.1
  have hsV : 0 < Real.sqrt (flowV L β) := Real.sqrt_pos.2 hV
  have hz : η ^ 4 * zetaReal L β = (η ^ 2 * Real.sqrt (flowV L β) * chiReal L β) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt hV.le, flowV]; field_simp
  rw [hz, Real.sqrt_sq (by positivity)]
  have hba : 0 ≤ (β : ℝ) * aBond L β := mul_nonneg β.2 (aBond_pos hL hb).le
  have hk : (β : ℝ) * (flowG L β * chiReal L β) * η ≤
      (β : ℝ) * aBond L β * (⌈nCut L β * η⌉₊ : ℕ) := by
    calc _ = (β : ℝ) * aBond L β * (nCut L β * η) := by
          rw [← aBond_mul_nCut hL hb]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Nat.le_ceil _) hba
  rw [le_div_iff₀ (by positivity)]
  refine le_trans ?_ hk
  have h3 : c * (c * Real.sqrt (flowV L β)) ≤ (β : ℝ) * flowG L β :=
    mul_le_mul h1 h2 (by positivity) β.2
  calc c ^ 2 / 8 * η⁻¹ * (8 * (η ^ 2 * Real.sqrt (flowV L β) * chiReal L β))
      = c * (c * Real.sqrt (flowV L β)) * (chiReal L β * η) := by field_simp
    _ ≤ (β : ℝ) * flowG L β * (chiReal L β * η) :=
        mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = _ := by ring

theorem exp_large {c : ℝ} (hc : 0 < c) : ∀ᶠ t : ℝ in atTop, 2 ≤ c * (t⁻¹ * t⁻¹ * Real.exp t) := by
  have h := (Real.tendsto_exp_div_pow_atTop 2).const_mul_atTop hc
  filter_upwards [h.eventually_ge_atTop 2] with t ht
  refine ht.trans (le_of_eq ?_)
  rw [div_eq_mul_inv, pow_two, mul_inv]; ring

theorem exp_neg_rpow_le_inv_pow {a s : ℝ} (ha : 0 < a) (hs : 0 < s) :
    ∀ᶠ t : ℝ in atTop, 2 * Real.exp 1 * Real.exp (-(a * t ^ s)) ≤ t⁻¹ ^ 21 := by
  have h := (isLittleO_exp_neg_mul_rpow_atTop ha (-(21 / s))).comp_tendsto
    (tendsto_rpow_atTop hs)
  have h2 := h.bound (show 0 < (2 * Real.exp 1)⁻¹ by positivity)
  filter_upwards [h2, eventually_gt_atTop 0] with t ht h0
  simp only [Function.comp_apply, Real.norm_eq_abs, Real.abs_exp] at ht
  have e : (t ^ s) ^ (-(21 / s)) = t⁻¹ ^ 21 := by
    rw [← Real.rpow_mul h0.le, show s * -(21 / s) = -(21 : ℝ) by field_simp,
      Real.rpow_neg h0.le, inv_pow]
    congr 1
    exact_mod_cast Real.rpow_natCast t 21
  rw [e, abs_of_pos (by positivity)] at ht
  have h3 := mul_le_mul_of_nonneg_left ht (show 0 ≤ 2 * Real.exp 1 by positivity)
  rw [← mul_assoc, mul_inv_cancel₀ (by positivity), one_mul, neg_mul] at h3
  exact h3

/-- Source: `tp:small`. -/
theorem smallSide_proof :
    EventuallyThin fun L α C t =>
      let β := intAt L t
      let h := (t ^ (-α)) ^ (1/4 : ℝ)
      let p := rarePiece L β h
      (∀ u, 0 ≤ p u ∧ p u ≤ normalizedTwoPoint L β u) ∧
      Summable p ∧ (∑' u, p u) ≤ C / t^20 ∧
      volumeBiased L β (fun A => if normalizedVolume L β A < h then 1 else 0) ≤
        ENNReal.ofReal (C * h^(1/4 : ℝ)) ∧
      ∀ x, len L t ^ 6 / (flowG L β * chiReal L β ^ 2) *
        pinnedMean L β x (fun A B => if BothLarge L β h A B then 0 else contact L A B) ≤
          2 * h ^ (1/4 : ℝ) * scaledMu L β x + rareTerm L β h x := by
  unfold EventuallyThin
  filter_upwards [lateFacts] with L ⟨hL, c, hc, hlate⟩
  refine ⟨1, one_pos, fun α hα => ⟨4, by norm_num, ?_⟩⟩
  have hα0 : 0 < α := hα.1
  have hα1 : α < 1 := hα.2
  filter_upwards [hlate, exp_large hc, exp_large one_pos,
    exp_neg_rpow_le_inv_pow (show 0 < c ^ 2 / 8 by positivity) (show 0 < α / 16 by positivity),
    eventually_ge_atTop 1] with t hf he1 he2 he3 ht1
  obtain ⟨hs, htime, hβc, hGt, hVt, hGV, heta⟩ := hf
  intro β h p
  have ht0 : 0 < t := by linarith
  have hb : 0 < β := NNReal.coe_pos.1 (hc.trans_le hβc)
  have hG := flowG_pos hL hs
  have hχ : chiReal L β = Real.exp t := by rw [← exp_flowTime (ofReal_lt_critical hs), htime]
  have hti : 0 < t⁻¹ := inv_pos.2 ht0
  have hti1 : t⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ht1
  set η := h ^ (1/4 : ℝ) with hη
  have hh0 : 0 < h := Real.rpow_pos_of_pos (Real.rpow_pos_of_pos ht0 _) _
  have hη0 : 0 < η := Real.rpow_pos_of_pos hh0 _
  have hht : h = t ^ (-(α / 4)) := by
    change (t ^ (-α)) ^ (1/4 : ℝ) = _
    rw [← Real.rpow_mul ht0.le]; congr 1; ring
  have hηt : η = t ^ (-(α / 16)) := by
    rw [hη, hht, ← Real.rpow_mul ht0.le]; congr 1; ring
  have hη4 : h = η ^ 4 := by
    rw [hη, ← Real.rpow_natCast, ← Real.rpow_mul hh0.le]; norm_num
  have hηinv : η⁻¹ = t ^ (α / 16) := by rw [hηt, Real.rpow_neg ht0.le, inv_inv]
  have hηge : t⁻¹ ≤ η := by
    rw [hηt, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hhge : t⁻¹ ≤ h := by
    rw [hht, ← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_le ht1 (by linarith)
  have hη2 : t⁻¹ ≤ η ^ 2 := by
    rw [hηt, ← Real.rpow_natCast, ← Real.rpow_mul ht0.le, ← Real.rpow_neg_one]
    refine Real.rpow_le_rpow_of_exponent_le ht1 ?_
    push_cast; linarith
  have hk : 2 ≤ nCut L β * η := by
    have h1 : c * (t⁻¹ * Real.exp t) ≤ nCut L β := by
      refine le_trans ?_ (nCut_ge hL hb hs)
      rw [hχ]
      exact mul_le_mul hβc (mul_le_mul_of_nonneg_right hGt (Real.exp_pos t).le)
        (by positivity) β.2
    calc 2 ≤ c * (t⁻¹ * Real.exp t) * t⁻¹ := he1.trans (le_of_eq (by ring))
      _ ≤ _ := mul_le_mul h1 hηge hti.le (le_trans (by positivity) h1)
  have hζ : zetaReal L β = flowV L β * Real.exp t ^ 2 := by
    rw [flowV, hχ]; field_simp
  have hR : 2 ≤ h * zetaReal L β := by
    have h1 : t⁻¹ * Real.exp t ≤ zetaReal L β := by
      rw [hζ]
      have : Real.exp t ≤ Real.exp t ^ 2 := by
        have := Real.one_le_exp ht0.le
        nlinarith
      exact mul_le_mul hVt this (Real.exp_pos t).le (hti.le.trans hVt)
    calc 2 ≤ t⁻¹ * (t⁻¹ * Real.exp t) := he2.trans (le_of_eq (by ring))
      _ ≤ _ := mul_le_mul hhge h1 (by positivity) hh0.le
  have hp : p = piece L β ⌈nCut L β * η⌉₊ (h * zetaReal L β) := rfl
  have hsum : ∑' u, p u ≤ t⁻¹ ^ 21 := by
    have h1 := piece_sum hL hb hs ⌈nCut L β * η⌉₊ hR
    have h2 := exponent_ge hL hb hs hc hη0 hβc hGV
    rw [← hη4, hηinv] at h2
    set A := (β : ℝ) * aBond L β * (⌈nCut L β * η⌉₊ : ℕ) /
      (8 * Real.sqrt (h * zetaReal L β)) with hA
    rw [hp]
    calc _ = Real.exp (-A) * (Real.exp A *
          ∑' u, piece L β ⌈nCut L β * η⌉₊ (h * zetaReal L β) u) := by
          rw [← mul_assoc, ← Real.exp_add]; simp
      _ ≤ Real.exp (-A) * (2 * Real.exp 1) := mul_le_mul_of_nonneg_left h1 (Real.exp_pos _).le
      _ ≤ Real.exp (-(c ^ 2 / 8 * t ^ (α / 16))) * (2 * Real.exp 1) := by
          refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.2 (neg_le_neg h2)) (by positivity)
      _ ≤ _ := by rw [mul_comm]; exact he3
  have hp0 : 0 ≤ ∑' u, p u := by rw [hp]; exact tsum_nonneg (piece_nonneg hs _ _)
  refine ⟨fun u => ⟨piece_nonneg hs _ _ u, piece_le hs _ _ u⟩, summable_piece hs _ _, ?_, ?_,
    fun x => pin_small hL hb hs hk x⟩
  · refine hsum.trans ?_
    rw [div_eq_mul_inv, ← inv_pow, pow_succ]
    have : 0 < t⁻¹ ^ 20 := by positivity
    nlinarith
  · refine (mass_small hL hb hs hk hη0 heta hη2).trans (ENNReal.ofReal_le_ofReal ?_)
    have h1 : (flowG L β)⁻¹ ≤ t := by
      rw [inv_le_comm₀ hG ht0]; exact hGt
    have h2 : (flowG L β)⁻¹ * ∑' u, p u ≤ η := by
      calc _ ≤ t * t⁻¹ ^ 21 := mul_le_mul h1 hsum hp0 ht0.le
        _ = t⁻¹ ^ 20 := by rw [pow_succ]; field_simp
        _ ≤ t⁻¹ := pow_le_of_le_one hti.le hti1 (by norm_num)
        _ ≤ η := hηge
    rw [hp] at h2
    linarith

end Z6.TwoPoint.Switching
end
