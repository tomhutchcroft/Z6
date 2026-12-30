module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint

/-!
# Susceptibility, volume and length scalings in a positive window

Composition of the intensity asymptotics with a sequence in the positive window `n (βc - b n)² cG²
/ cV → w`; only algebra of asymptotic equivalences.
-/

public section

open Filter MeasureTheory UnitAddTorus Asymptotics
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace

namespace Z6

namespace Auxiliary2522

/-- Basic consequences of the window condition. -/
theorem window_aux (cG cV w : ℝ) (hcG : 0 < cG) (hcV : 0 < cV) (hw : 0 < w)
    (ε : ℕ → ℝ) (hε : ∀ᶠ n in atTop, 0 < ε n)
    (hwin : Tendsto (fun n : ℕ => (n : ℝ) * ε n ^ 2 * cG ^ 2 / cV) atTop (𝓝 w)) :
    Tendsto ε atTop (𝓝 0) ∧
    Tendsto (fun n : ℕ => |Real.log (ε n)| / (Real.log n / 2)) atTop (𝓝 1) ∧
    Tendsto (fun n : ℕ => (n : ℝ) * ε n ^ 2) atTop (𝓝 (w * cV / cG ^ 2)) := by
  have hκ : Tendsto (fun n : ℕ => (n : ℝ) * ε n ^ 2) atTop (𝓝 (w * cV / cG ^ 2)) := by
    have := hwin.mul_const (cV / cG ^ 2)
    have h2 : (fun n : ℕ => (n : ℝ) * ε n ^ 2 * cG ^ 2 / cV * (cV / cG ^ 2))
        = fun n : ℕ => (n : ℝ) * ε n ^ 2 := by
      funext n; field_simp
    rw [h2] at this
    simpa [mul_div_assoc] using this
  have hsq : Tendsto (fun n : ℕ => ε n ^ 2) atTop (𝓝 0) := by
    have h1 : Tendsto (fun n : ℕ => (n : ℝ)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have := hκ.mul h1
    rw [mul_zero] at this
    refine this.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
    field_simp
  have hε0 : Tendsto ε atTop (𝓝 0) := by
    have := (Real.continuous_sqrt.tendsto 0).comp hsq
    simp only [Real.sqrt_zero] at this
    refine this.congr' ?_
    filter_upwards [hε] with n hn
    simp [Real.sqrt_sq hn.le]
  refine ⟨hε0, ?_, hκ⟩
  have hκpos : 0 < w * cV / cG ^ 2 := by positivity
  have hlogκ : Tendsto (fun n : ℕ => Real.log ((n : ℝ) * ε n ^ 2)) atTop
      (𝓝 (Real.log (w * cV / cG ^ 2))) :=
    (Real.continuousAt_log hκpos.ne').tendsto.comp hκ
  have hℓ : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hdiv := hlogκ.div_atTop hℓ
  have h1 : Tendsto (fun n : ℕ => 1 - Real.log ((n : ℝ) * ε n ^ 2) / Real.log n) atTop
      (𝓝 (1 - 0)) := tendsto_const_nhds.sub hdiv
  rw [sub_zero] at h1
  refine h1.congr' ?_
  have hlt : ∀ᶠ n in atTop, ε n < 1 :=
    (hε0.eventually (gt_mem_nhds one_pos))
  filter_upwards [hε, hlt, eventually_gt_atTop 1] with n hn h1 hn1
  have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
  have hl : Real.log ((n : ℝ) * ε n ^ 2) = Real.log n + 2 * Real.log (ε n) := by
    rw [Real.log_mul hnpos.ne' (by positivity), Real.log_pow]; push_cast; ring
  have habs : |Real.log (ε n)| = - Real.log (ε n) := abs_of_neg (Real.log_neg hn h1)
  rw [habs, hl]
  field_simp
  ring

/-- Algebra for the amplitude ratio at the end of the window. -/
theorem alg5 (P Q cG cV ε n : ℝ) (hQ : 0 < Q) (hcG : 0 < cG) (hcV : 0 < cV) (hε : 0 < ε)
    (hn : 0 < n) :
    P / (cG * ε) / ((cV / (cG ^ 2 * ε ^ 2)) * (Q / Real.sqrt (cV * n))) =
      (P / Q) * Real.sqrt (n * ε ^ 2 * cG ^ 2 / cV) := by
  have hsv := Real.sqrt_pos.2 hcV
  have hsn := Real.sqrt_pos.2 hn
  have hs : Real.sqrt (n * ε ^ 2 * cG ^ 2 / cV) = Real.sqrt n * ε * cG / Real.sqrt cV := by
    rw [show n * ε ^ 2 * cG ^ 2 / cV = (Real.sqrt n * ε * cG / Real.sqrt cV) ^ 2 by
      rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt hn.le, Real.sq_sqrt hcV.le]]
    exact Real.sqrt_sq (by positivity)
  rw [hs, Real.sqrt_mul hcV.le]
  have h1 := Real.sq_sqrt hcV.le
  have h2 := Real.sq_sqrt hn.le
  field_simp
  rw [h1]

/-- Algebra for the length scale. -/
theorem alg4 (cG cV cS P Q ε n : ℝ) (hQ : 0 < Q) (hcG : 0 < cG) (hcV : 0 < cV)
    (hcS : 0 < cS) (hε : 0 < ε) (hn : 0 < n) :
    (Real.sqrt (cS / cG) * ε ^ (-(1 / 2) : ℝ) * P) /
        ((cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * n ^ (1 / 4 : ℝ) * Q) =
      (Real.sqrt (cS / cG) / (cS / Real.sqrt cV) ^ (1 / 2 : ℝ)) *
        (n * ε ^ 2) ^ (-(1 / 4) : ℝ) * (P / Q) := by
  have hsv := Real.sqrt_pos.2 hcV
  have h1 : (n * ε ^ 2) ^ (-(1 / 4) : ℝ) = (n ^ (1 / 4 : ℝ))⁻¹ * ε ^ (-(1 / 2) : ℝ) := by
    rw [Real.mul_rpow hn.le (by positivity), Real.rpow_neg hn.le,
      ← Real.rpow_natCast, ← Real.rpow_mul hε.le]
    norm_num
  have hN : 0 < n ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hn _
  have hD : 0 < (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
  rw [h1]
  field_simp

/-- The constant identity for the length scale. -/
theorem const4 (cG cV cS w : ℝ) (hcG : 0 < cG) (hcV : 0 < cV) (hcS : 0 < cS) (hw : 0 < w) :
    (Real.sqrt (cS / cG) / (cS / Real.sqrt cV) ^ (1 / 2 : ℝ)) *
      (w * cV / cG ^ 2) ^ (-(1 / 4) : ℝ) * 1 = w ^ (-(1 / 4) : ℝ) := by
  have hsv : 0 < cV ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hcV _
  have e1 : (cG ^ 2) ^ (-(1 / 4) : ℝ) = (cG ^ (1 / 2 : ℝ))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hcG.le, ← Real.rpow_neg hcG.le]; norm_num
  have e2 : (cV ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) = cV ^ (1 / 4 : ℝ) := by
    rw [← Real.rpow_mul hcV.le]; norm_num
  have e3 : cV ^ (-(1 / 4) : ℝ) = (cV ^ (1 / 4 : ℝ))⁻¹ := Real.rpow_neg hcV.le _
  have a1 : 0 < cS ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hcS _
  have a2 : 0 < cG ^ (1 / 2 : ℝ) := Real.rpow_pos_of_pos hcG _
  have a4 : 0 < cV ^ (1 / 4 : ℝ) := Real.rpow_pos_of_pos hcV _
  rw [mul_one, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, Real.div_rpow hcS.le hcG.le,
    Real.div_rpow hcS.le hsv.le, e2, Real.div_rpow (by positivity) (by positivity),
    Real.mul_rpow hw.le hcV.le, e1, e3]
  field_simp

end Auxiliary2522

/-- Conditional version: the intensity asymptotics are supplied as a hypothesis. -/
theorem positive_window_susceptibility_volume_and_length_scalings_of_inputs_v2
    (h_three_amplitude_intensity_asymptotics :
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
        let F := 𝓝[<] βc
        let ε (β : ℝ≥0) := (βc : ℝ) - (β : ℝ)
        (∀ᶠ β : ℝ≥0 in F, DifferentiableAt ℝ (chiReal L) (β : ℝ)) ∧
        Tendsto (fun β : ℝ≥0 => flowTime L β) F atTop ∧
        (fun β : ℝ≥0 => flowG L β) ~[F]
          (fun β => cG * flowTime L β ^ (-(2 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowV L β) ~[F]
          (fun β => cV * flowTime L β ^ (-(4 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowS L β) ~[F]
          (fun β => cS * flowTime L β ^ (-(1 / 21) : ℝ)) ∧
        (fun β : ℝ≥0 => chiReal L β) ~[F]
          (fun β => |Real.log (ε β)| ^ (2 / 7 : ℝ) / (cG * ε β)) ∧
        (fun β : ℝ≥0 => zetaReal L β) ~[F] (fun β => cV / (cG ^ 2 * (ε β) ^ 2)) ∧
        (fun β : ℝ≥0 => corrLength L β) ~[F]
          (fun β => Real.sqrt (cS / cG) * (ε β) ^ (-(1 / 2) : ℝ) *
            |Real.log (ε β)| ^ (5 / 42 : ℝ)))
    (L : ℕ) (βc : ℝ≥0) (hβc : criticalIntensity L = βc) (hβc_pos : 0 < βc)
    (cG cV cS : ℝ) (hcG : 0 < cG) (hcV : 0 < cV) (hcS : 0 < cS)
    (hχ : (fun β : ℝ≥0 => (susceptibility L β).toReal) ~[𝓝[<] βc]
      (fun β => |Real.log ((βc : ℝ) - β)| ^ (2 / 7 : ℝ) / (cG * ((βc : ℝ) - β))))
    (hζ : (fun β : ℝ≥0 => (volumeSecondMoment L β).toReal / (susceptibility L β).toReal) ~[𝓝[<] βc]
      (fun β => cV / (cG ^ 2 * ((βc : ℝ) - β) ^ 2)))
    (hξ : (fun β : ℝ≥0 =>
        Real.sqrt ((spatialSecondMoment L β).toReal / (susceptibility L β).toReal)) ~[𝓝[<] βc]
      (fun β => Real.sqrt (cS / cG) * ((βc : ℝ) - β) ^ (-(1 / 2) : ℝ) *
        |Real.log ((βc : ℝ) - β)| ^ (5 / 42 : ℝ)))
    (b : ℕ → ℝ≥0) (w : ℝ) (hw : 0 < w) (hb : ∀ n, b n ≤ βc)
    (hwin : Tendsto (fun n : ℕ => (n : ℝ) * ((βc : ℝ) - b n) ^ 2 * cG ^ 2 / cV)
      atTop (𝓝 w)) :
    let r := fun x : ℝ =>
      (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * x ^ (1 / 4 : ℝ) * (Real.log x / 2) ^ (5 / 42 : ℝ)
    let η := fun x : ℝ => (Real.log x / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * x)
    Tendsto b atTop (𝓝[<] βc) ∧
    Tendsto (fun n => flowTime L (b n)) atTop atTop ∧
    Tendsto (fun n : ℕ => zetaReal L (b n) / n) atTop (𝓝 w⁻¹) ∧
    Tendsto (fun n : ℕ => corrLength L (b n) / r n) atTop (𝓝 (w ^ (-(1 / 4) : ℝ))) ∧
    Tendsto (fun n : ℕ => chiReal L (b n) / (zetaReal L (b n) * η n))
      atTop (𝓝 (Real.sqrt w)) := by
  intro r η
  have _ := hβc
  have _ := hβc_pos
  set ε : ℕ → ℝ := fun n => (βc : ℝ) - b n with hεdef
  have hεnn : ∀ n, 0 ≤ ε n := fun n => sub_nonneg.2 (by exact_mod_cast hb n)
  have ht : Tendsto (fun n : ℕ => (n : ℝ) * ε n ^ 2 * cG ^ 2 / cV) atTop (𝓝 w) := hwin
  have hεpos : ∀ᶠ n in atTop, 0 < ε n := by
    filter_upwards [ht.eventually (lt_mem_nhds hw)] with n hn
    refine lt_of_le_of_ne (hεnn n) ?_
    intro h0
    rw [← h0] at hn
    simp at hn
  obtain ⟨hε0, hlogr, hκ⟩ := Auxiliary2522.window_aux cG cV w hcG hcV hw ε hεpos ht
  have hbt : Tendsto b atTop (𝓝[<] βc) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · rw [← NNReal.tendsto_coe]
      have : Tendsto (fun n => (βc : ℝ) - ε n) atTop (𝓝 ((βc : ℝ) - 0)) :=
        tendsto_const_nhds.sub hε0
      rw [sub_zero] at this
      refine this.congr (fun n => ?_)
      simp [hεdef]
    · filter_upwards [hεpos] with n hn
      have : (b n : ℝ) < βc := by simp only [hεdef] at hn; linarith
      exact_mod_cast this
  have hχ' := hχ.comp_tendsto hbt
  have hζ' := hζ.comp_tendsto hbt
  have hξ' := hξ.comp_tendsto hbt
  have e1 : (fun n => chiReal L (b n)) = fun n => (susceptibility L (b n)).toReal := by
    funext n; simp [chiReal]
  have e2 : (fun n => zetaReal L (b n)) =
      fun n => (volumeSecondMoment L (b n)).toReal / (susceptibility L (b n)).toReal := by
    funext n; simp [zetaReal, chiReal]
  have e3 : (fun n => corrLength L (b n)) = fun n =>
      Real.sqrt ((spatialSecondMoment L (b n)).toReal / (susceptibility L (b n)).toReal) := by
    funext n; simp [corrLength, xiSqReal, chiReal]
  have hχ2 : (fun n => chiReal L (b n)) ~[atTop]
      (fun n : ℕ => |Real.log (ε n)| ^ (2 / 7 : ℝ) / (cG * ε n)) := by
    rw [e1]; exact hχ'
  have hζ2 : (fun n => zetaReal L (b n)) ~[atTop]
      (fun n : ℕ => cV / (cG ^ 2 * ε n ^ 2)) := by
    rw [e2]; exact hζ'
  have hξ2 : (fun n => corrLength L (b n)) ~[atTop]
      (fun n : ℕ => Real.sqrt (cS / cG) * ε n ^ (-(1 / 2) : ℝ) *
        |Real.log (ε n)| ^ (5 / 42 : ℝ)) := by
    rw [e3]; exact hξ'
  have hεgt : Tendsto ε atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨hε0, hεpos⟩
  have hnat : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hℓ : Tendsto (fun n : ℕ => Real.log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp hnat
  -- ratio power
  have hpow : ∀ p : ℝ, Tendsto (fun n : ℕ => (|Real.log (ε n)| / (Real.log n / 2)) ^ p)
      atTop (𝓝 1) := by
    intro p
    have := ((Real.continuousAt_rpow_const 1 p (Or.inl one_ne_zero)).tendsto).comp hlogr
    simpa [Function.comp_def] using this
  have hκpos : 0 < w * cV / cG ^ 2 := by positivity
  have hsqrtt : Tendsto (fun n : ℕ => Real.sqrt ((n : ℝ) * ε n ^ 2 * cG ^ 2 / cV)) atTop
      (𝓝 (Real.sqrt w)) := (Real.continuous_sqrt.tendsto w).comp ht
  refine ⟨hbt, ?_, ?_, ?_, ?_⟩
  · -- flow time
    have h1 : Tendsto (fun n : ℕ => |Real.log (ε n)| ^ (2 / 7 : ℝ) / (cG * ε n)) atTop atTop := by
      have hinv : Tendsto (fun n : ℕ => (cG * ε n)⁻¹) atTop atTop := by
        have : Tendsto (fun n : ℕ => cG * ε n) atTop (𝓝[>] 0) :=
          tendsto_nhdsWithin_iff.2 ⟨by simpa using hε0.const_mul cG,
            by filter_upwards [hεpos] with n hn using mul_pos hcG hn⟩
        exact tendsto_inv_nhdsGT_zero.comp this
      refine tendsto_atTop_mono' _ ?_ hinv
      have hsmall : ∀ᶠ n in atTop, ε n < Real.exp (-1) :=
        hε0.eventually (gt_mem_nhds (Real.exp_pos _))
      filter_upwards [hεpos, hsmall] with n hn hs
      have hl : Real.log (ε n) ≤ -1 := by
        rw [← Real.log_exp (-1)]; exact Real.log_le_log hn hs.le
      have habs : 1 ≤ |Real.log (ε n)| := by
        rw [abs_of_neg (by linarith)]; linarith
      have : 1 ≤ |Real.log (ε n)| ^ (2 / 7 : ℝ) := Real.one_le_rpow habs (by norm_num)
      have hp : 0 < cG * ε n := mul_pos hcG hn
      rw [inv_eq_one_div]
      exact div_le_div_of_nonneg_right this hp.le
    have h2 : Tendsto (fun n => chiReal L (b n)) atTop atTop := hχ2.symm.tendsto_atTop h1
    exact Real.tendsto_log_atTop.comp h2
  · -- zeta / n
    have hz : (fun n : ℕ => zetaReal L (b n) / n) ~[atTop]
        (fun n : ℕ => cV / (cG ^ 2 * ε n ^ 2) / n) := hζ2.div (IsEquivalent.refl)
    rw [hz.tendsto_nhds_iff]
    have := (hsqrtt.pow 2).inv₀ (by positivity)
    have h3 : Tendsto (fun n : ℕ => ((n : ℝ) * ε n ^ 2 * cG ^ 2 / cV)⁻¹) atTop (𝓝 w⁻¹) :=
      ht.inv₀ hw.ne'
    refine h3.congr' ?_
    filter_upwards [hεpos, eventually_gt_atTop 0] with n hn hn0
    have : (n : ℝ) ≠ 0 := by exact_mod_cast hn0.ne'
    have : ε n ≠ 0 := hn.ne'
    field_simp
  · -- corr length
    have hr : (fun n : ℕ => corrLength L (b n) / r n) ~[atTop]
        (fun n : ℕ => (Real.sqrt (cS / cG) * ε n ^ (-(1 / 2) : ℝ) *
        |Real.log (ε n)| ^ (5 / 42 : ℝ)) / r n) := hξ2.div (IsEquivalent.refl)
    rw [hr.tendsto_nhds_iff]
    have hlim : Tendsto (fun n : ℕ =>
        (Real.sqrt (cS / cG) / (cS / Real.sqrt cV) ^ (1 / 2 : ℝ)) *
          ((n : ℝ) * ε n ^ 2) ^ (-(1 / 4) : ℝ) *
          (|Real.log (ε n)| / (Real.log n / 2)) ^ (5 / 42 : ℝ)) atTop
        (𝓝 ((Real.sqrt (cS / cG) / (cS / Real.sqrt cV) ^ (1 / 2 : ℝ)) *
          (w * cV / cG ^ 2) ^ (-(1 / 4) : ℝ) * 1)) :=
      (tendsto_const_nhds.mul
        ((Real.continuousAt_rpow_const _ (-(1 / 4) : ℝ) (Or.inl hκpos.ne')).tendsto.comp hκ)).mul
        (hpow _)
    rw [Auxiliary2522.const4 cG cV cS w hcG hcV hcS hw] at hlim
    refine hlim.congr' ?_
    filter_upwards [hεpos, eventually_gt_atTop 1] with n hn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hQ : 0 < (Real.log n / 2) ^ (5 / 42 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.div_rpow (abs_nonneg _) (by positivity)]
    exact (Auxiliary2522.alg4 cG cV cS _ _ (ε n) n hQ hcG hcV hcS hn hnpos).symm
  · have hz : (fun n : ℕ => chiReal L (b n) / (zetaReal L (b n) * η n)) ~[atTop]
        (fun n : ℕ => (|Real.log (ε n)| ^ (2 / 7 : ℝ) / (cG * ε n)) /
          ((cV / (cG ^ 2 * ε n ^ 2)) * η n)) := hχ2.div (hζ2.mul IsEquivalent.refl)
    rw [hz.tendsto_nhds_iff]
    have hlim : Tendsto (fun n : ℕ => (|Real.log (ε n)| / (Real.log n / 2)) ^ (2 / 7 : ℝ) *
        Real.sqrt ((n : ℝ) * ε n ^ 2 * cG ^ 2 / cV)) atTop (𝓝 (1 * Real.sqrt w)) :=
      (hpow _).mul hsqrtt
    rw [one_mul] at hlim
    refine hlim.congr' ?_
    filter_upwards [hεpos, eventually_gt_atTop 1] with n hn hn1
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have hlog : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast hn1)
    have hQ : 0 < (Real.log n / 2) ^ (2 / 7 : ℝ) := Real.rpow_pos_of_pos (by positivity) _
    rw [Real.div_rpow (abs_nonneg _) (by positivity)]
    exact (Auxiliary2522.alg5 _ _ cG cV (ε n) n hQ hcG hcV hn hnpos).symm

end Z6
