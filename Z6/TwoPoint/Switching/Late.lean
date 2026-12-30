module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Switching.Join
public import Z6.Statements.LogarithmicCorrections

/-!
# Late scalar bounds used by the small side
Source: `tp:clock` and the first component of `EntryHistory`, in the weak form needed here.
They come straight from the library, so this file does not depend on the directory `Inputs`.
-/

public section
open MeasureTheory Filter Asymptotics Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Switching

/-- The variance of the attachment rate at late times. -/
theorem eta_le : ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ β : ℝ≥0, Subcritical L β → entryS0 L ≤
    flowTime L β →
    eta1 L β ≤ ENNReal.ofReal (flowLambda L β) := by
  obtain ⟨c₀, Ce, Cboundary, Cb, CopAbs, -, -, -, -, K, K', h⟩ :=
    augmented_provisional_bounds_at_all_subcritical_times 1e-8 2 (by norm_num) le_rfl
      (by norm_num) 1e-12 (by norm_num) (by norm_num) 2700
  obtain ⟨rankMax, -, -, -, γ, ce, -, -, h⟩ := h 1 1 1 1 1 1 one_pos one_pos one_pos one_pos
    one_pos one_pos
  obtain ⟨r1, a1, r2, a2, -, -, -, -, h⟩ := h 3 1 1 1 1 le_rfl 1 zero_le_one
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc, Crow,
    Csplit, Cenv, Chs, Cfixed, -, Cmom, -, L₀, hL₀, h⟩ :=
    h r1 a1 r2 a2 le_rfl le_rfl le_rfl le_rfl
  refine ⟨L₀, hL₀, fun L hL β hs ht => ?_⟩
  have hhist := ((h L hL).2 (flowTime L β) ht).1.1.1
  have h0 : 0 ≤ entryS0 L := sq_nonneg _
  have hb := (hhist.2.2.2 β β.2 (ofReal_lt_critical hs) (by linarith) le_rfl).2.2.2.1
  rw [Real.toNNReal_coe] at hb
  exact (le_self_add.trans le_self_add).trans hb

theorem equiv_bounds {u v : ℝ → ℝ} (h : u ~[atTop] v) (hv : ∀ᶠ t in atTop, 0 < v t) :
    ∀ᶠ t in atTop, v t / 2 ≤ u t ∧ u t ≤ 2 * v t := by
  have h1 := (isEquivalent_iff_tendsto_one (hv.mono fun t ht => ht.ne')).1 h
  filter_upwards [hv, h1.eventually (Icc_mem_nhds (show (1/2 : ℝ) < 1 by norm_num)
    (show (1 : ℝ) < 2 by norm_num))] with t ht hq
  have hq1 : 1 / 2 ≤ u t / v t := hq.1
  have hq2 : u t / v t ≤ 2 := hq.2
  rw [le_div_iff₀ ht] at hq1
  rw [div_le_iff₀ ht] at hq2
  exact ⟨by linarith, hq2⟩

theorem inv_le_rpow {c s : ℝ} (hc : 0 < c) (hs : s < 1) :
    ∀ᶠ t : ℝ in atTop, t⁻¹ ≤ c * t ^ (-s) := by
  have h := (tendsto_rpow_atTop (show 0 < 1 - s by linarith)).const_mul_atTop hc
  filter_upwards [h.eventually_ge_atTop 1, eventually_gt_atTop 0] with t ht h0
  have e : t ^ (-s) = t⁻¹ * t ^ (1 - s) := by
    rw [← Real.rpow_neg_one, ← Real.rpow_add h0]; congr 1; ring
  rw [e]
  have : 0 < t⁻¹ := inv_pos.2 h0
  nlinarith

/-- Source: `tp:clock`, in the form used for `tp:small`. -/
theorem lateFacts : ∀ᶠ L : ℕ in atTop, 1 ≤ L ∧ ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in atTop,
    Subcritical L (intAt L t) ∧ flowTime L (intAt L t) = t ∧ c ≤ intAt L t ∧
    t⁻¹ ≤ flowG L (intAt L t) ∧ t⁻¹ ≤ flowV L (intAt L t) ∧
    c * Real.sqrt (flowV L (intAt L t)) ≤ flowG L (intAt L t) ∧
    eta1 L (intAt L t) ≤ ENNReal.ofReal t⁻¹ := by
  obtain ⟨L₁, hL₁, heta⟩ := eta_le
  obtain ⟨L₂, hlog⟩ := logarithmic_corrections
  filter_upwards [eventually_ge_atTop (max L₁ L₂)] with L hLm
  have hL : 1 ≤ L := hL₁.trans ((le_max_left _ _).trans hLm)
  refine ⟨hL, ?_⟩
  obtain ⟨βc, hc, hc0, cG, cV, cS, hG0, hV0, hS0, hratio, -, -, -, hG, hV, hS⟩ :=
    hlog L ((le_max_right _ _).trans hLm)
  have hT := tendsto_intAt hL hc
  have hspec : ∀ᶠ t in atTop, Subcritical L (intAt L t) ∧ flowTime L (intAt L t) = t := by
    filter_upwards [eventually_ge_atTop 0] with t ht using intAt_spec hL ht
  have hbc : ∀ᶠ t in atTop, βc / 2 < intAt L t :=
    (hT.mono_right nhdsWithin_le_nhds).eventually (lt_mem_nhds (NNReal.half_lt_self hc0.ne'))
  have hlogt : ∀ᶠ t in atTop, Real.log (susceptibility L (intAt L t)).toReal = t := by
    filter_upwards [hspec] with t ht
    rw [← flowTime_coe]; exact ht.2
  have hG' : (fun t => flowG L (intAt L t)) ~[atTop] fun t : ℝ => cG * t ^ (-(2/7) : ℝ) := by
    refine ((hG.comp_tendsto hT).congr_left ?_).congr_right ?_
    · filter_upwards [hbc] with t ht
      exact (flowG_coe L (lt_of_le_of_lt zero_le ht)).symm
    · filter_upwards [hlogt] with t ht
      simp only [Function.comp_apply, ht]
  have hV' : (fun t => flowV L (intAt L t)) ~[atTop] fun t : ℝ => cV * t ^ (-(4/7) : ℝ) := by
    refine ((hV.comp_tendsto hT).congr_left ?_).congr_right ?_
    · exact Eventually.of_forall fun t => (flowV_coe L _).symm
    · filter_upwards [hlogt] with t ht
      simp only [Function.comp_apply, ht]
  have hS' : (fun t => flowS L (intAt L t)) ~[atTop] fun t : ℝ => cS * t ^ (-(1/21) : ℝ) := by
    refine ((hS.comp_tendsto hT).congr_left ?_).congr_right ?_
    · exact Eventually.of_forall fun t => (flowS_coe L _).symm
    · filter_upwards [hlogt] with t ht
      simp only [Function.comp_apply, ht]
  have hlam : (fun t => flowLambda L (intAt L t)) ~[atTop] fun t : ℝ => 2 / 21 * t⁻¹ := by
    have h1 := (IsEquivalent.refl (u := fun _ : ℝ => continuumC4) (l := atTop)).mul
      ((hV'.pow 2).div (hS'.pow 3))
    refine h1.congr_right ?_
    filter_upwards [eventually_gt_atTop 0] with t ht
    simp only [Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
    have e1 : (t ^ (-(4/7) : ℝ)) ^ 2 = t⁻¹ * (t ^ (-(1/21) : ℝ)) ^ 3 := by
      rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul ht.le, ← Real.rpow_mul ht.le,
        ← Real.rpow_neg_one, ← Real.rpow_add ht]
      norm_num
    have hp : 0 < t ^ (-(1/21) : ℝ) := Real.rpow_pos_of_pos ht _
    rw [mul_pow, mul_pow, e1, ← hratio, continuumC4]
    field_simp
  have hpos : ∀ {a b : ℝ}, 0 < a → ∀ᶠ t : ℝ in atTop, 0 < a * t ^ b := fun ha => by
    filter_upwards [eventually_gt_atTop 0] with t ht
    exact mul_pos ha (Real.rpow_pos_of_pos ht _)
  have bG := equiv_bounds hG' (hpos hG0)
  have bV := equiv_bounds hV' (hpos hV0)
  have bL := equiv_bounds hlam (by
    filter_upwards [eventually_gt_atTop 0] with t ht
    positivity)
  set c1 := cG / (2 * Real.sqrt (2 * cV)) with hc1
  have hc1p : 0 < c1 := by positivity
  refine ⟨min c1 ((βc : ℝ) / 2), lt_min hc1p (by positivity), ?_⟩
  filter_upwards
    [hspec, hbc, bG, bV, bL, inv_le_rpow (half_pos hG0) (show (2/7 : ℝ) < 1 by norm_num),
    inv_le_rpow (half_pos hV0) (show (4/7 : ℝ) < 1 by norm_num), eventually_gt_atTop 0,
    eventually_ge_atTop (entryS0 L)] with t h1 h2 h3 h4 h5 h6 h7 h8 h9
  refine ⟨h1.1, h1.2, (min_le_right _ _).trans (by exact_mod_cast h2.le), by linarith,
    by linarith, ?_, ?_⟩
  · have hs : Real.sqrt (flowV L (intAt L t)) ≤ Real.sqrt (2 * cV) * t ^ (-(2/7) : ℝ) := by
      rw [Real.sqrt_le_left (by positivity), mul_pow, Real.sq_sqrt (by positivity),
        ← Real.rpow_natCast (t ^ _), ← Real.rpow_mul h8.le]
      refine h4.2.trans (le_of_eq ?_)
      norm_num
      ring
    calc _ ≤ c1 * (Real.sqrt (2 * cV) * t ^ (-(2/7) : ℝ)) :=
          mul_le_mul (min_le_left _ _) hs (Real.sqrt_nonneg _) hc1p.le
      _ = cG * t ^ (-(2/7) : ℝ) / 2 := by
          have : 0 < Real.sqrt (2 * cV) := by positivity
          rw [hc1]; field_simp
      _ ≤ _ := h3.1
  · refine (heta L ((le_max_left _ _).trans hLm) _ h1.1 (by rw [h1.2]; exact h9)).trans
      (ENNReal.ofReal_le_ofReal (h5.2.trans ?_))
    have : 0 < t⁻¹ := inv_pos.2 h8
    linarith

end Z6.TwoPoint.Switching
end
