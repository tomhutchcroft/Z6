module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Library
import Z6.Statements.LogarithmicCorrections
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Ratios over a fixed late time step
Everything follows from the scalar asymptotics of the library along `t ↦ intAt L t`.
-/

public section
open MeasureTheory Filter Asymptotics Set
open scoped NNReal ENNReal Topology

namespace Z6.TwoPoint.Tilt

/-- The scalar asymptotics in the time variable. -/
private theorem scalar_limits : ∀ᶠ L : ℕ in atTop, 1 ≤ L ∧ ∃ cG cS : ℝ, 0 < cG ∧ 0 < cS ∧
    Tendsto (fun t : ℝ => flowG L (intAt L t) * t ^ (2 / 7 : ℝ)) atTop (𝓝 cG) ∧
    Tendsto (fun t : ℝ => flowS L (intAt L t) * t ^ (1 / 21 : ℝ)) atTop (𝓝 cS) ∧
    ∃ βc : ℝ≥0, (∀ t : ℝ, 0 ≤ t → intAt L t < βc) ∧
      Tendsto (fun t : ℝ => ((βc : ℝ) - intAt L t) * flowG L (intAt L t) *
        chiReal L (intAt L t)) atTop (𝓝 1) := by
  obtain ⟨L₀, hL₀⟩ := logarithmic_corrections
  filter_upwards [eventually_ge_atTop L₀, eventually_ge_atTop 1] with L hLL hL
  obtain ⟨βc, hc, -, cG, cV, cS, hcG, -, hcS, -, hχ, -, -, hG, -, hS⟩ := hL₀ L hLL
  have hT := tendsto_intAt hL hc
  have hlt : ∀ t : ℝ, 0 ≤ t → intAt L t < βc := fun t ht => by
    have := (intAt_spec hL ht).1
    rwa [Subcritical, hc, ENNReal.coe_lt_coe] at this
  have hsus {t : ℝ} (ht : 0 ≤ t) : (susceptibility L (intAt L t)).toReal = Real.exp t := by
    rw [← chiReal_coe, chi_intAt hL ht]
  have hratio (f g : ℝ≥0 → ℝ) (h : f ~[𝓝[<] βc] g) (hg : ∀ᶠ t : ℝ in atTop, g (intAt L t) ≠ 0) :
      Tendsto (fun t : ℝ => f (intAt L t) / g (intAt L t)) atTop (𝓝 1) :=
    (isEquivalent_iff_tendsto_one hg).1 (h.comp_tendsto hT)
  -- G
  have hG1 : Tendsto (fun t : ℝ => flowG L (intAt L t) * t ^ (2 / 7 : ℝ)) atTop (𝓝 cG) := by
    have h1 := (hratio _ _ hG (by
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [hsus ht.le, Real.log_exp]; positivity)).mul_const cG
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    rw [← flowG_coe L (intAt_pos hL ht), hsus ht.le, Real.log_exp, Real.rpow_neg ht.le]
    have : 0 < t ^ (2 / 7 : ℝ) := by positivity
    field_simp
  have hS1 : Tendsto (fun t : ℝ => flowS L (intAt L t) * t ^ (1 / 21 : ℝ)) atTop (𝓝 cS) := by
    have h1 := (hratio _ _ hS (by
      filter_upwards [eventually_gt_atTop 0] with t ht
      rw [hsus ht.le, Real.log_exp]; positivity)).mul_const cS
    rw [one_mul] at h1
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    have h2 : flowS L (intAt L t) = (spatialSecondMoment L (intAt L t)).toReal /
        (susceptibility L (intAt L t)).toReal / (susceptibility L (intAt L t)).toReal := by
      rw [flowS, xiSqReal, chiReal_coe, Real.toNNReal_coe]
    rw [← h2, hsus ht.le, Real.log_exp, Real.rpow_neg ht.le]
    have : 0 < t ^ (1 / 21 : ℝ) := by positivity
    field_simp
  refine ⟨hL, cG, cS, hcG, hcS, hG1, hS1, βc, hlt, ?_⟩
  -- the distance to criticality
  let ε : ℝ → ℝ := fun t => (βc : ℝ) - intAt L t
  have hε0 : ∀ t : ℝ, 0 ≤ t → 0 < ε t := fun t ht => sub_pos.2 (NNReal.coe_lt_coe.2 (hlt t ht))
  have hεlim : Tendsto ε atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have h1 : Tendsto (fun t => ((intAt L t : ℝ≥0) : ℝ)) atTop (𝓝 (βc : ℝ)) :=
        (NNReal.continuous_coe.tendsto βc).comp (tendsto_nhdsWithin_iff.1 hT).1
      simpa [ε] using h1.const_sub (βc : ℝ)
    · filter_upwards [eventually_ge_atTop 0] with t ht using hε0 t ht
  let l : ℝ → ℝ := fun t => -Real.log (ε t)
  have hl : Tendsto l atTop atTop :=
    tendsto_neg_atBot_atTop.comp (Real.tendsto_log_nhdsGT_zero.comp hεlim)
  have hevent : ∀ᶠ t : ℝ in atTop, 0 < t ∧ 1 ≤ l t ∧ |Real.log ((βc : ℝ) - intAt L t)| = l t := by
    filter_upwards [eventually_gt_atTop 0, hl.eventually_ge_atTop 1] with t h1 h2
    refine ⟨h1, h2, ?_⟩
    have h3 : Real.log ((βc : ℝ) - intAt L t) ≤ 0 := by simp only [l, ε] at h2; linarith
    rw [abs_of_nonpos h3]
  have hχ1 : Tendsto (fun t : ℝ => Real.exp t * cG * ε t / l t ^ (2 / 7 : ℝ)) atTop (𝓝 1) := by
    have h1 := hratio _ _ hχ (by
      filter_upwards [hevent] with t ⟨h1, h2, h3⟩
      have := hε0 t h1.le
      rw [h3]
      exact (div_pos (by positivity) (mul_pos hcG this)).ne')
    refine h1.congr' ?_
    filter_upwards [hevent] with t ⟨h1, h2, h3⟩
    have h4 := hε0 t h1.le
    have h5 : 0 < l t ^ (2 / 7 : ℝ) := by positivity
    rw [h3, hsus h1.le]
    change Real.exp t / (l t ^ (2 / 7 : ℝ) / (cG * ε t)) = _
    field_simp
  -- `t / l → 1`
  have hlog : Tendsto (fun t : ℝ => t + Real.log cG - l t - 2 / 7 * Real.log (l t))
      atTop (𝓝 0) := by
    have h1 := (Real.continuousAt_log one_ne_zero).tendsto.comp hχ1
    rw [Real.log_one] at h1
    refine h1.congr' ?_
    filter_upwards [hevent] with t ⟨h1, h2, h3⟩
    have h4 := hε0 t h1.le
    have h5 : 0 < l t := by linarith
    simp only [Function.comp]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) h4.ne',
      Real.log_mul (Real.exp_pos _).ne' hcG.ne', Real.log_exp, Real.log_rpow h5]
    simp only [l]
    ring
  have hinv : Tendsto (fun t => (l t)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hl
  have hll : Tendsto (fun t => Real.log (l t) / l t) atTop (𝓝 0) :=
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp hl
  have htl : Tendsto (fun t => t / l t) atTop (𝓝 1) := by
    have h1 := (((hlog.mul hinv).add (hll.const_mul (2 / 7))).sub
      (hinv.const_mul (Real.log cG))).add
      (tendsto_const_nhds (x := (1 : ℝ)))
    simp only [mul_zero, add_zero, sub_zero, zero_add] at h1
    refine h1.congr' ?_
    filter_upwards [hevent] with t ⟨h1, h2, h3⟩
    have h5 : l t ≠ 0 := by linarith
    field_simp
    ring
  have hpow : Tendsto (fun t => (t / l t) ^ (-(2 / 7) : ℝ)) atTop (𝓝 1) := by
    have := htl.rpow_const (p := (-(2 / 7) : ℝ)) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at this
  have h1 := ((hχ1.mul hG1).mul hpow).mul_const cG⁻¹
  rw [one_mul, mul_one, mul_inv_cancel₀ hcG.ne'] at h1
  refine h1.congr' ?_
  filter_upwards [hevent] with t ⟨h1, h2, h3⟩
  have h5 : 0 < l t := by linarith
  rw [chi_intAt hL h1.le, Real.div_rpow h1.le h5.le, Real.rpow_neg h1.le, Real.rpow_neg h5.le]
  have h6 : 0 < t ^ (2 / 7 : ℝ) := by positivity
  have h7 : 0 < l t ^ (2 / 7 : ℝ) := by positivity
  simp only [ε]
  field_simp

private theorem shift_ratio (a H : ℝ) {f : ℝ → ℝ} {c : ℝ} (hc : c ≠ 0)
    (hf : Tendsto (fun t : ℝ => f t * t ^ a) atTop (𝓝 c)) :
    Tendsto (fun t : ℝ => f t / f (t + H)) atTop (𝓝 1) := by
  have hsh : Tendsto (fun t : ℝ => t + H) atTop atTop :=
    tendsto_atTop_add_const_right _ _ tendsto_id
  have h1 : Tendsto (fun t : ℝ => ((t + H) / t) ^ a) atTop (𝓝 1) := by
    have h2 : Tendsto (fun t : ℝ => (t + H) / t) atTop (𝓝 1) := by
      have h3 := (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul H |>.const_add 1
      rw [mul_zero, add_zero] at h3
      refine h3.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with t ht
      field_simp
    have := h2.rpow_const (p := a) (Or.inl one_ne_zero)
    rwa [Real.one_rpow] at this
  have h4 := (hf.div (hf.comp hsh) hc).mul h1
  rw [div_self hc, one_mul] at h4
  refine h4.congr' ?_
  filter_upwards [eventually_gt_atTop 0, hsh.eventually_gt_atTop 0] with t ht htH
  have h5 : 0 < t ^ a := by positivity
  have h6 : 0 < (t + H) ^ a := by positivity
  simp only [Function.comp, Pi.div_apply]
  rw [Real.div_rpow htH.le ht.le]
  field_simp

/-- The step data used by the tilted row and by the propagation. -/
theorem late_data : ∀ᶠ L : ℕ in atTop, 1 ≤ L ∧
    (∃ CG : ℝ, 0 < CG ∧ ∀ᶠ s : ℝ in atTop,
      (flowG L (intAt L s))⁻¹ ≤ CG * s ^ (2 / 7 : ℝ)) ∧
    (∀ᶠ s : ℝ in atTop, 1 ≤ len L s) ∧
    ∀ H δ : ℝ, 0 ≤ H → 0 < δ → ∀ᶠ s : ℝ in atTop,
      kappa L (intAt L s) (intAt L (s + H)) * flowG L (intAt L s) * chiReal L (intAt L s) ≤
        1 - Real.exp (-H) + δ ∧
      (len L s / len L (s + H)) ^ 2 ≤ Real.exp (-H) + δ := by
  filter_upwards [scalar_limits] with L ⟨hL, cG, cS, hcG, hcS, hG, hS, βc, hlt, hQ⟩
  have hGpos {s : ℝ} (hs : 0 ≤ s) : 0 < flowG L (intAt L s) :=
    flowG_pos hL (intAt_spec hL hs).1
  have hlen {s : ℝ} (hs : 0 ≤ s) : len L s ^ 2 = flowS L (intAt L s) * Real.exp s := by
    rw [len, corrLength_sq, flowS, ← chi_intAt hL hs, div_mul_cancel₀]
    rw [chi_intAt hL hs]; exact (Real.exp_pos _).ne'
  refine ⟨hL, ⟨2 / cG, by positivity, ?_⟩, ?_, fun H δ hH hδ => ?_⟩
  · filter_upwards [hG.eventually (lt_mem_nhds (half_lt_self hcG)), eventually_gt_atTop 0]
      with s h1 hs
    have h2 := hGpos hs.le
    rw [inv_le_iff_one_le_mul₀ h2]
    calc (1 : ℝ) = 2 / cG * (cG / 2) := by field_simp
      _ ≤ 2 / cG * (flowG L (intAt L s) * s ^ (2 / 7 : ℝ)) := by gcongr
      _ = _ := by ring
  · have h1 : Tendsto (fun s : ℝ => len L s ^ 2) atTop atTop := by
      have h2 := hS.pos_mul_atTop hcS (tendsto_exp_div_rpow_atTop (1 / 21))
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with s hs
      rw [hlen hs.le]
      have : 0 < s ^ (1 / 21 : ℝ) := by positivity
      field_simp
    filter_upwards [h1.eventually_ge_atTop 1] with s hs
    exact (one_le_sq_iff₀ (corrLength_nonneg L _)).1 hs
  · have hsh : Tendsto (fun t : ℝ => t + H) atTop atTop :=
      tendsto_atTop_add_const_right _ _ tendsto_id
    have hGr := shift_ratio _ H hcG.ne' hG
    have hSr := shift_ratio _ H hcS.ne' hS
    -- the ratio of distances
    have hp : Tendsto (fun s : ℝ => ((βc : ℝ) - intAt L s) * flowG L (intAt L s) *
        chiReal L (intAt L s) - ((βc : ℝ) - intAt L (s + H)) * flowG L (intAt L (s + H)) *
        chiReal L (intAt L (s + H)) * (flowG L (intAt L s) / flowG L (intAt L (s + H))) *
          Real.exp (-H)) atTop (𝓝 (1 - Real.exp (-H))) := by
      have := hQ.sub (((hQ.comp hsh).mul hGr).mul_const (Real.exp (-H)))
      rwa [one_mul, one_mul] at this
    have hx := hSr.mul_const (Real.exp (-H))
    rw [one_mul] at hx
    filter_upwards [hp.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ)),
      hx.eventually (gt_mem_nhds (lt_add_of_pos_right _ hδ)), eventually_ge_atTop 0] with s h1 h2 hs
    have hsH : 0 ≤ s + H := add_nonneg hs hH
    have hexp : Real.exp s = Real.exp (s + H) * Real.exp (-H) := by
      rw [← Real.exp_add]; ring_nf
    constructor
    · refine le_trans ?_ h1.le
      have hg1 := hGpos hs
      have hg2 := hGpos hsH
      have hj : 0 ≤ entryJ L := by unfold entryJ; positivity
      have hΔ : (0 : ℝ) ≤ (intAt L (s + H) : ℝ) - intAt L s :=
        sub_nonneg.2 (NNReal.coe_le_coe.2 (intAt_mono hL hs (by linarith)))
      have hκ : kappa L (intAt L s) (intAt L (s + H)) ≤
          (intAt L (s + H) : ℝ) - intAt L s := by
        rw [kappa]
        rcases hj.eq_or_lt with h0 | h0
        · rw [← h0]; simpa using hΔ
        · rw [div_le_iff₀ h0]
          have := Real.add_one_le_exp (-((intAt L (s + H) : ℝ) - intAt L s) * entryJ L)
          linarith
      rw [chi_intAt hL hs, chi_intAt hL hsH]
      calc _ ≤ ((intAt L (s + H) : ℝ) - intAt L s) * flowG L (intAt L s) * Real.exp s := by gcongr
        _ = _ := by
          rw [show ((βc : ℝ) - intAt L (s + H)) * flowG L (intAt L (s + H)) * Real.exp (s + H) *
            (flowG L (intAt L s) / flowG L (intAt L (s + H))) * Real.exp (-H) =
            ((βc : ℝ) - intAt L (s + H)) * flowG L (intAt L s) *
              (Real.exp (s + H) * Real.exp (-H)) by field_simp, ← hexp]
          ring
    · refine le_trans (le_of_eq ?_) h2.le
      rw [div_pow, hlen hs, hlen hsH, hexp]
      have := (Real.exp_pos (s + H)).ne'
      rw [mul_comm (Real.exp (s + H)), ← mul_assoc, mul_div_mul_right _ _ this]
      ring

end Z6.TwoPoint.Tilt
end
