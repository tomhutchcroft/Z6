module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Model
public import Z6.TwoPoint.Tilt.Scales
import PercLib.Percolation.Bond.PowerLawHighTemp.Tail

/-!
# The initial interval and the sum over directions
-/

public section
open MeasureTheory Filter Asymptotics Set
open scoped NNReal ENNReal Topology Classical Nat

namespace Z6.TwoPoint.Tilt

/-- The propagated property. -/
@[expose] def Good (L : ℕ) (A t : ℝ) : Prop :=
  ∀ i : Fin 6, Summable (tilted L (intAt L t) i (A / len L t)) ∧
    (∑' x, tilted L (intAt L t) i (A / len L t) x) ≤ 2

theorem coord_le_rad (x : Pt) (i : Fin 6) : |(x i : ℝ)| ≤ rad x := by
  have h := PiLp.norm_apply_le (latticeEuclid x) i
  rwa [Real.norm_eq_abs] at h

theorem summable_rad_exp {c : ℝ} (hc : 0 < c) :
    Summable fun x : Pt => rad x * Real.exp (-c * rad x) := by
  have h1 := PercLib.Percolation.Bond.Exploration.BFS.summable_norm_pow (d := 6) (by norm_num)
    (α := 1) one_pos
  refine Summable.of_nonneg_of_le (fun x => mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
    (fun x => ?_) (h1.mul_left (8 ! / c ^ 8))
  rcases eq_or_ne x 0 with rfl | hx
  · have : rad (0 : Pt) = 0 := by
      have h0 : latticeEuclid 0 = 0 := by ext i; simp [latticeEuclid]
      rw [rad, h0, norm_zero]
    rw [this, zero_mul]
    positivity
  have hn : 0 < ‖x‖ := norm_pos_iff.2 hx
  have hle : ‖x‖ ≤ rad x := (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => by
    rw [Int.norm_eq_abs]; exact coord_le_rad x i
  have hr : 0 < rad x := hn.trans_le hle
  have h2 := Real.pow_div_factorial_le_exp (c * rad x) (by positivity) 8
  have h3 : ‖x‖ ^ (-(((6 : ℕ) : ℝ) + 1)) = (‖x‖ ^ 7)⁻¹ := by
    rw [Real.rpow_neg hn.le, ← Real.rpow_natCast]; norm_num
  rw [h3, neg_mul, Real.exp_neg]
  calc rad x * (Real.exp (c * rad x))⁻¹ ≤ rad x * ((c * rad x) ^ 8 / 8 !)⁻¹ := by gcongr
    _ = 8 ! / c ^ 8 * (rad x ^ 7)⁻¹ := by field_simp
    _ ≤ _ := by gcongr

/-- A common tilt on a compact interval of times. -/
theorem good_initial {L : ℕ} (hL : 1 ≤ L) {s₁ s₂ : ℝ} (h0 : 0 ≤ s₁)
    (hlen : ∀ t, s₁ ≤ t → 1 ≤ len L t) (h12 : s₁ ≤ s₂) :
    ∃ A ∈ Ioc (0 : ℝ) 1, ∀ t ∈ Icc s₁ s₂, Good L A t := by
  obtain ⟨C, c, hC, hc, hdec⟩ := (modelLimits L hL).2.2.1 (intAt L s₂)
    (intAt_spec hL (h0.trans h12)).1
  have hsumK := (summable_rad_exp (half_pos hc)).mul_left C
  set K := ∑' x : Pt, C * (rad x * Real.exp (-(c / 2) * rad x)) with hK
  have hK0 : 0 ≤ K := tsum_nonneg fun x =>
    mul_nonneg hC.le (mul_nonneg (norm_nonneg _) (Real.exp_pos _).le)
  let A := min (min 1 (c / 2)) (K + 1)⁻¹
  have hA0 : 0 < A := lt_min (lt_min one_pos (half_pos hc)) (by positivity)
  have hA1 : A ≤ 1 := (min_le_left _ _).trans (min_le_left _ _)
  have hAc : A ≤ c / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have hAK : A * K ≤ 1 := by
    calc A * K ≤ (K + 1)⁻¹ * (K + 1) := by
          gcongr
          · exact min_le_right _ _
          · linarith
      _ = 1 := inv_mul_cancel₀ (by positivity)
  refine ⟨A, ⟨hA0, hA1⟩, fun t ht i => ?_⟩
  have ht0 := h0.trans ht.1
  have hβ := (intAt_spec hL ht0).1
  have hβ' : ENNReal.ofReal ((intAt L t : ℝ≥0) : ℝ) < criticalIntensity L := by
    rw [ENNReal.ofReal_coe_nnreal]; exact hβ
  have hξ := hlen t ht.1
  have hle (x : Pt) : tilted L (intAt L t) i (A / len L t) x ≤
      normalizedTwoPoint L (intAt L t) x + A * (C * (rad x * Real.exp (-(c / 2) * rad x))) := by
    have hr : 0 ≤ rad x := norm_nonneg _
    have hμ0 := normalizedTwoPoint_nonneg L (intAt L t) x
    have hμ : normalizedTwoPoint L (intAt L t) x ≤ C * Real.exp (-c * rad x) := by
      refine le_trans ?_ (hdec _ (intAt_mono hL ht0 ht.2) x)
      exact div_le_self ENNReal.toReal_nonneg (one_le_chiReal hβ')
    have h1 : A / len L t * (x i : ℝ) ≤ A * rad x := by
      calc _ ≤ A / len L t * |(x i : ℝ)| := by gcongr; exact le_abs_self _
        _ ≤ A * rad x := by
          gcongr
          · exact div_le_self hA0.le hξ
          · exact coord_le_rad x i
    have h2 : Real.exp (A * rad x) ≤ 1 + A * rad x * Real.exp (c / 2 * rad x) := by
      have h3 := Real.add_one_le_exp (-(A * rad x))
      have h4 : Real.exp (A * rad x) ≤ Real.exp (c / 2 * rad x) := by gcongr
      have h5 : Real.exp (A * rad x) * Real.exp (-(A * rad x)) = 1 := by
        rw [← Real.exp_add]; simp
      have h6 := mul_le_mul_of_nonneg_left h3 (Real.exp_pos (A * rad x)).le
      have h7 := mul_le_mul_of_nonneg_left h4 (mul_nonneg hA0.le hr)
      linarith
    have h8 : Real.exp (-c * rad x) * Real.exp (c / 2 * rad x) =
        Real.exp (-(c / 2) * rad x) := by rw [← Real.exp_add]; ring_nf
    calc _ ≤ normalizedTwoPoint L (intAt L t) x *
          (1 + A * rad x * Real.exp (c / 2 * rad x)) :=
          mul_le_mul_of_nonneg_left ((Real.exp_le_exp.2 h1).trans h2) hμ0
      _ ≤ normalizedTwoPoint L (intAt L t) x +
          C * Real.exp (-c * rad x) * (A * rad x * Real.exp (c / 2 * rad x)) := by
          rw [mul_add, mul_one]
          gcongr
      _ = _ := by rw [← h8]; ring
  have hsum := (summable_normalizedTwoPoint hβ).add (hsumK.mul_left A)
  have hs : Summable (tilted L (intAt L t) i (A / len L t)) := Summable.of_nonneg_of_le
    (fun x => mul_nonneg (normalizedTwoPoint_nonneg L _ x) (Real.exp_pos _).le) hle hsum
  refine ⟨hs, (hs.tsum_le_tsum hle hsum).trans ?_⟩
  rw [(summable_normalizedTwoPoint hβ).tsum_add (hsumK.mul_left A), tsum_mul_left,
    tsum_normalizedTwoPoint hβ]
  linarith

/-- Iterate a step of fixed length. -/
theorem iterate_step {P : ℝ → Prop} {s₁ H : ℝ} (hH : 0 < H)
    (h0 : ∀ t ∈ Icc s₁ (s₁ + H), P t) (hstep : ∀ t, s₁ ≤ t → P t → P (t + H)) {t : ℝ}
    (ht : s₁ ≤ t) : P t := by
  have h (n : ℕ) : ∀ t ∈ Icc s₁ (s₁ + H * (n + 1)), P t := by
    induction n with
    | zero => simpa using h0
    | succ n ih =>
      intro t ht
      rcases le_or_gt t (s₁ + H) with h1 | h1
      · exact h0 t ⟨ht.1, h1⟩
      · have h2 : s₁ ≤ t - H := by linarith
        have h3 := hstep _ h2 (ih _ ⟨h2, by have := ht.2; push_cast at this; linarith⟩)
        rwa [sub_add_cancel] at h3
  obtain ⟨n, hn⟩ := exists_nat_ge ((t - s₁) / H)
  refine h n t ⟨ht, ?_⟩
  rw [div_le_iff₀ hH] at hn
  nlinarith

/-- The Euclidean length is paid by one signed coordinate. -/
theorem radial_sum {L : ℕ} {β : ℝ≥0} {A ξ : ℝ} (hA : 0 < A) (hξ : 0 < ξ)
    (h : ∀ i : Fin 6, Summable (tilted L β i (A / ξ)) ∧ (∑' x, tilted L β i (A / ξ) x) ≤ 2) :
    Summable (fun x => normalizedTwoPoint L β x * Real.exp (A / 3 * rad x / ξ)) ∧
      (∑' x, normalizedTwoPoint L β x * Real.exp (A / 3 * rad x / ξ)) ≤ 24 := by
  let T : Fin 6 → Pt → ℝ := fun i x => tilted L β i (A / ξ) x + tilted L β i (A / ξ) (-x)
  have hneg (i : Fin 6) : Summable fun x => tilted L β i (A / ξ) (-x) :=
    (Equiv.neg Pt).summable_iff.2 (h i).1
  have hT (i : Fin 6) : Summable (T i) := (h i).1.add (hneg i)
  have hnn (i : Fin 6) (x : Pt) : 0 ≤ tilted L β i (A / ξ) x :=
    mul_nonneg (normalizedTwoPoint_nonneg L β x) (Real.exp_pos _).le
  have hle (x : Pt) : normalizedTwoPoint L β x * Real.exp (A / 3 * rad x / ξ) ≤ ∑ i, T i x := by
    obtain ⟨k, hk⟩ := Finite.exists_max fun i : Fin 6 => |(x i : ℝ)|
    have h1 : rad x ≤ 3 * |(x k : ℝ)| := by
      rw [rad, EuclideanSpace.norm_eq]
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      calc (∑ i, ‖latticeEuclid x i‖ ^ 2) ≤ ∑ _i : Fin 6, |(x k : ℝ)| ^ 2 := by
            refine Finset.sum_le_sum fun i _ => ?_
            rw [Real.norm_eq_abs]
            exact pow_le_pow_left₀ (abs_nonneg _) (hk i) 2
        _ ≤ _ := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_pow]
          push_cast
          linarith [sq_nonneg |(x k : ℝ)|]
    have h2 : A / 3 * rad x / ξ ≤ |A / ξ * (x k : ℝ)| := by
      rw [abs_mul, abs_of_pos (by positivity : 0 < A / ξ)]
      calc _ ≤ A / 3 * (3 * |(x k : ℝ)|) / ξ := by gcongr
        _ = _ := by ring
    have h3 : Real.exp (A / 3 * rad x / ξ) ≤ expWeight k (A / ξ) x + expWeight k (A / ξ) (-x) := by
      refine (Real.exp_le_exp.2 h2).trans ?_
      simp only [expWeight, Pi.neg_apply]
      rcases abs_cases (A / ξ * (x k : ℝ)) with h | h
      · rw [h.1]; exact le_add_of_nonneg_right (Real.exp_pos _).le
      · rw [h.1]
        refine (le_of_eq ?_).trans (le_add_of_nonneg_left (Real.exp_pos _).le)
        push_cast
        ring_nf
    calc _ ≤ normalizedTwoPoint L β x * (expWeight k (A / ξ) x + expWeight k (A / ξ) (-x)) :=
          mul_le_mul_of_nonneg_left h3 (normalizedTwoPoint_nonneg L β x)
      _ = T k x := by simp only [T, tilted, normalizedTwoPoint_neg]; ring
      _ ≤ _ := Finset.single_le_sum (f := fun i => T i x)
          (fun i _ => add_nonneg (hnn i x) (hnn i (-x))) (Finset.mem_univ k)
  have hsum : Summable fun x => ∑ i, T i x := summable_sum fun i _ => hT i
  have hs := Summable.of_nonneg_of_le (fun x => mul_nonneg (normalizedTwoPoint_nonneg L β x)
    (Real.exp_pos (A / 3 * rad x / ξ)).le) hle hsum
  refine ⟨hs, (hs.tsum_le_tsum hle hsum).trans ?_⟩
  rw [Summable.tsum_finsetSum fun i _ => hT i]
  have h4 (i : Fin 6) : (∑' x, T i x) ≤ 4 := by
    have h5 : (∑' x, tilted L β i (A / ξ) (-x)) = ∑' x, tilted L β i (A / ξ) x :=
      (Equiv.neg Pt).tsum_eq _
    rw [(h i).1.tsum_add (hneg i), h5]
    linarith [(h i).2]
  calc _ ≤ ∑ _i : Fin 6, (4 : ℝ) := Finset.sum_le_sum fun i _ => h4 i
    _ = 24 := by norm_num

end Z6.TwoPoint.Tilt
end
