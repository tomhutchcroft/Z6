module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Clock
import Z6.TwoPoint.Inputs.Amplitudes
import Z6.TwoPoint.Inputs.Clock
import Z6.TwoPoint.Inputs.Ledger
import Z6.TwoPoint.Inputs.Marks
import Z6.TwoPoint.Inputs.ProfileBounds
import Z6.TwoPoint.Inputs.Weak

/-!
# Usable bounds at late times
-/

public section
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal Topology

namespace Z6.TwoPoint.Inputs

theorem freq_nonneg (θ : UnitAddTorus (Fin 6)) : 0 ≤ torusFreqNorm θ := by
  unfold torusFreqNorm; positivity

/-- Source: `tp:profiles`. -/
theorem profiles_proof :
    ∀ᶠ L : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      let β := intAt L t
      let ξ := len L t
      ξ^6 * (∑' u, (markedKernel L β u)^2) ≤ C ∧
      WeakBound (ξ^6) (C * (1 + Real.log t)^2) (normalizedTwoPoint L β) ∧
      ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * ξ ≤ t ^ (1/2000000 : ℝ) →
      let ψ := profileAt L β θ
      let f := substMark L β θ
      |phi L β θ - ψ| + ‖markedKernelHat L β θ - (ψ : ℂ)^2‖ ≤ C * t ^ (-(1/40) : ℝ) ∧
      ‖clusterInner L β f (contactOperator L β f) - (ψ : ℂ)^4‖ ≤ C * t ^ (-(1/700) : ℝ) ∧
      (torusFreqNorm θ * ξ ≤ 1 →
        volumeBiasedReal L β (fun A => ‖contactOperator L β (fourierMark θ) A -
          (ψ : ℂ) * fourierMark θ A‖) ≤ C * t ^ (-(45/100) : ℝ)) := by
  obtain ⟨L₁, -, CS, CQ, CF, CC, CE, CW, Cmom, κ, -, hCS, hled⟩ := ledger
  filter_upwards [amplitudes, eventually_ge_atTop L₁] with L ⟨hL, βc, hc, hp, cG, cV, cS, hcG, hcV,
    hcS, hrel, hG, hV, hS⟩ hL₁
  set A := 1 + CS + |CQ| + |CF| + |CE| + |CW| with hAdef
  have hA : 1 ≤ A := by
    have := abs_nonneg CQ; have := abs_nonneg CF; have := abs_nonneg CE; have := abs_nonneg CW
    linarith
  have hA0 : 0 < A := by linarith
  have aS : CS ≤ A := by
    have := abs_nonneg CQ; have := abs_nonneg CF; have := abs_nonneg CE; have := abs_nonneg CW
    linarith
  have aQ : CQ ≤ A := by
    have := le_abs_self CQ; have := abs_nonneg CF; have := abs_nonneg CE; have := abs_nonneg CW
    linarith
  have aF : CF ≤ A := by
    have := abs_nonneg CQ; have := le_abs_self CF; have := abs_nonneg CE; have := abs_nonneg CW
    linarith
  have aE : CE ≤ A := by
    have := abs_nonneg CQ; have := abs_nonneg CF; have := le_abs_self CE; have := abs_nonneg CW
    linarith
  have aW : CW ≤ A := by
    have := abs_nonneg CQ; have := abs_nonneg CF; have := abs_nonneg CE; have := le_abs_self CW
    linarith
  have hj := entryJ_pos hL
  set W := (entryJ L)⁻¹ * (82 * A) ^ (1 / 3 : ℝ) with hW
  have hW0 : 0 < W := by positivity
  have hA2 : A ≤ A ^ 2 := by nlinarith
  obtain ⟨B, hB⟩ : ∃ B, B = 14 * A ^ 2 + W := ⟨_, rfl⟩
  have hB0 : 0 < B := by rw [hB]; positivity
  have b1 : A ≤ B := by linarith
  have b2 : 4 * A ≤ B := by linarith
  have b3 : 2 * A ^ 2 + 12 * A ≤ B := by linarith
  have b4 : 6 * A ≤ B := by linarith
  have b5 : W ≤ B := by linarith [sq_nonneg A]
  refine ⟨B, hB0, ?_⟩
  filter_upwards [lambda_bounds (lambda_limit hcS hrel hV hS), eventually_ge_atTop (entryS0 L),
    eventually_ge_atTop 1] with t hlam hs0 ht
  have ht0 : 0 < t := by linarith
  obtain ⟨hs, he⟩ := intAt_spec hL ht0.le
  obtain ⟨hprov, hSc, hQ, hF, -, hE, hw, -⟩ := hled L hL₁ _ hs (by rw [he]; exact hs0)
  have hξ : 0 < corrLength L (intAt L t) := len_pos hL ht0
  have hd0 : 0 < flowLambda L (intAt L t) := lt_of_lt_of_le (by positivity) hlam.1
  have hvar := hprov.2.2
  simp only [len]
  set β := intAt L t
  set d := flowLambda L β
  refine ⟨?_, ?_, fun θ hθ => ?_⟩
  · rw [square_sum hL hs]
    exact hE.trans (aE.trans b1)
  · obtain ⟨k0, k1⟩ := log_cost hA0.le ht hlam.1 hlam.2
    refine weakBound_mono (by positivity) ?_ (weak_of_norm hL hs hξ k0
      (hw.trans (ENNReal.ofReal_le_ofReal (by gcongr))))
    calc _ ≤ (entryJ L)⁻¹ * ((82 * A) ^ (1 / 3 : ℝ) * (1 + Real.log t) ^ 2) := by gcongr
      _ = W * (1 + Real.log t) ^ 2 := by rw [hW]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right b5 (sq_nonneg _)
  · set x := torusFreqNorm θ * corrLength L β with hx
    have hx0 : 0 ≤ x := mul_nonneg (freq_nonneg θ) hξ.le
    obtain ⟨-, w1, w2, w3⟩ := windows ht hd0 hlam.2 hθ
    obtain ⟨hφ0, hφ1⟩ := phi_pos hL hs θ
    obtain ⟨s1, s2, s3⟩ := hSc θ w1
    obtain ⟨m1, m2, m3, m4⟩ := substMark_test hL hs θ
    have hψ : profileAt L β θ = 1 / (1 + x ^ 2 / 12) := rfl
    have hR0 : 0 ≤ max 1 x := zero_le_one.trans (le_max_left _ _)
    have hlog : 0 ≤ Real.log (1 / d) := by
      refine Real.log_nonneg ?_
      rw [le_div_iff₀ hd0, one_mul]
      exact hlam.2.trans (by rw [div_le_one ht0]; exact ht)
    have s1' := s1.trans (show _ ≤ A * max 1 x ^ 4 * Real.sqrt d by gcongr)
    have s2' := s2.trans (show _ ≤ A * max 1 x ^ 4 * d * Real.log (1 / d) by gcongr)
    have s3' : 1 / (1 + x ^ 2 / 12) / A ≤ phi L β θ := by
      refine le_trans ?_ s3
      rw [hψ]; gcongr
    have q' := (hQ θ w2).trans (show _ ≤ A * d ^ (1 / 32 : ℝ) by gcongr)
    have f' := hF θ (phi L β θ) hφ0 le_rfl w3 _ _ m1 m1 m2
    rw [m3, m4, hat_real hL hs θ] at f'
    have f'' := f'.trans (show _ ≤ A / phi L β θ * d ^ (1 / 600 : ℝ) by gcongr)
    obtain ⟨r1, r2⟩ := profile_errors hA ht hd0 hlam.2 hx0 hθ hφ0 hφ1 (hat_le_one hL hs θ)
      s1' s2' s3' q' f''
    refine ⟨?_, ?_, fun _ => ?_⟩
    · have e : ‖markedKernelHat L β θ - (profileAt L β θ : ℂ) ^ 2‖ =
          |(markedKernelHat L β θ).re - (1 / (1 + x ^ 2 / 12)) ^ 2| := by
        rw [hat_real hL hs θ, hψ, ← Complex.ofReal_pow, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, Complex.ofReal_re]
      rw [e, hψ]
      exact r1.trans (mul_le_mul_of_nonneg_right b2 (Real.rpow_nonneg ht0.le _))
    · rw [hψ]
      exact r2.trans (mul_le_mul_of_nonneg_right b3 (Real.rpow_nonneg ht0.le _))
    · refine (residual_bound hs θ (d := d) _ ?_).trans ?_
      · refine le_trans ?_ hvar
        exact (le_iSup (fun θ => markVariance L β θ) θ).trans le_add_self
      · rw [rayleigh_eq hL hs θ, hψ]
        exact (residual_errors hA ht hd0 hlam.2 hθ hφ0 hφ1 s1' s2').trans
          (mul_le_mul_of_nonneg_right b4 (Real.rpow_nonneg ht0.le _))

end Z6.TwoPoint.Inputs
end
