module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Main.Scales
public import Z6.TwoPoint.Main.Upper
public import Z6.Assembly.SpatialMomentFlow

/-!
# The time window about `hitTime L r`

Limits along `window D`, the filter of pairs `(r, u)` with `r → ∞` uniformly in `|u| ≤ D`.
Source: `tp:integrate`, step 1.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Main

/-- Large radii, uniformly in a bounded time shift. -/
def window (D : ℝ) : Filter (ℝ × ℝ) := atTop ×ˢ 𝓟 (Icc (-D) D)

theorem window_fst (D : ℝ) : Tendsto Prod.fst (window D) atTop := tendsto_fst

theorem window_shift (D : ℝ) : ∀ᶠ p in window D, p.2 ∈ Icc (-D) D :=
  tendsto_snd.eventually (eventually_mem_principal _)

theorem eventually_window {D : ℝ} {P : ℝ × ℝ → Prop} :
    (∀ᶠ p in window D, P p) ↔ ∀ᶠ r : ℝ in atTop, ∀ u ∈ Icc (-D) D, P (r, u) := by
  rw [window, eventually_prod_principal_iff]

variable {L : ℕ} {βc : ℝ≥0} {cG cS : ℝ}

theorem Clock.hitTime_spec (H : Clock L βc cG cS) :
    ∀ᶠ r : ℝ in atTop, 0 < hitTime L r ∧ len L (hitTime L r) = r := by
  filter_upwards [H.hit_uniq] with r hr
  exact TwoPoint.hitTime_spec hr

theorem Clock.hitTime_atTop (H : Clock L βc cG cS) : Tendsto (hitTime L) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_ Real.tendsto_log_atTop
  filter_upwards [H.hit_lim.eventually (lt_mem_nhds (by norm_num : (1 / 2 : ℝ) < 1)),
    eventually_gt_atTop 1] with r hr h1
  have h2 := Real.log_pos h1
  rw [lt_div_iff₀ (by positivity)] at hr
  linarith

theorem Clock.time_atTop (H : Clock L βc cG cS) (D : ℝ) :
    Tendsto (fun p : ℝ × ℝ => hitTime L p.1 + p.2) (window D) atTop := by
  have h := tendsto_atTop_add_const_right _ (-D) (H.hitTime_atTop.comp (window_fst D))
  refine tendsto_atTop_mono' _ ?_ h
  filter_upwards [window_shift D] with p hp
  simp only [Function.comp]
  linarith [hp.1]

/-- `S_T / S_t → 1` in the window. -/
theorem Clock.S_ratio (H : Clock L βc cG cS) (D : ℝ) :
    Tendsto (fun p : ℝ × ℝ => runS L p.1 / flowS L (intAt L (hitTime L p.1 + p.2)))
      (window D) (𝓝 1) := by
  have hT := H.hitTime_atTop.comp (window_fst D)
  have ht := H.time_atTop D
  have h1 := H.S_lim.comp hT
  have h2 := H.S_lim.comp ht
  have h3 := h1.div h2 H.cS_pos.ne'
  rw [div_self H.cS_pos.ne'] at h3
  have h4 : Tendsto (fun p : ℝ × ℝ => (hitTime L p.1 + p.2) / hitTime L p.1) (window D) (𝓝 1) := by
    have h5 : Tendsto (fun p : ℝ × ℝ => p.2 / hitTime L p.1) (window D) (𝓝 0) := by
      refine squeeze_zero_norm' ?_ (hT.const_div_atTop D)
      filter_upwards [window_shift D, hT.eventually_gt_atTop 0] with p hp h0
      simp only [Function.comp] at h0 ⊢
      rw [Real.norm_eq_abs, abs_div, abs_of_pos h0]
      gcongr
      exact abs_le.2 hp
    have h6 := h5.const_add 1
    rw [add_zero] at h6
    refine h6.congr' ?_
    filter_upwards [hT.eventually_gt_atTop 0] with p h0
    simp only [Function.comp] at h0
    field_simp
  have h7 := h4.rpow_const (p := (1 / 21 : ℝ)) (Or.inl one_ne_zero)
  rw [Real.one_rpow] at h7
  have h8 := h3.mul h7
  rw [one_mul] at h8
  refine h8.congr' ?_
  filter_upwards [hT.eventually_gt_atTop 0, ht.eventually_gt_atTop 0] with p h0 h1
  simp only [Function.comp, Pi.div_apply] at h0 ⊢
  have h9 := (H.S_pos h1).ne'
  rw [Real.div_rpow h1.le h0.le, runS]
  have h10 : (hitTime L p.1) ^ (1 / 21 : ℝ) ≠ 0 := by positivity
  have h11 : (hitTime L p.1 + p.2) ^ (1 / 21 : ℝ) ≠ 0 := by positivity
  field_simp

/-- The ratio of the radius to the length is `e^{-u/2} sqrt(S_T/S_t)`. -/
theorem Clock.ratio_eq (H : Clock L βc cG cS) (D : ℝ) :
    ∀ᶠ p in window D, p.1 / len L (hitTime L p.1 + p.2) =
      Real.exp (-p.2 / 2) * Real.sqrt (runS L p.1 / flowS L (intAt L (hitTime L p.1 + p.2))) := by
  filter_upwards [(window_fst D).eventually H.hitTime_spec,
    (window_fst D).eventually_gt_atTop 0,
    (H.time_atTop D).eventually_gt_atTop 0] with p ⟨h1, h2⟩ h0 h3
  have hl := H.len_pos h3
  have hS := H.S_pos h3
  have hS1 := H.S_pos h1
  have e1 := H.len_sq h1.le
  have e2 := H.len_sq h3.le
  rw [h2] at e1
  have hR : 0 ≤ runS L p.1 / flowS L (intAt L (hitTime L p.1 + p.2)) := (div_pos hS1 hS).le
  refine (sq_eq_sq₀ (by positivity) (by positivity)).1 ?_
  rw [div_pow, mul_pow, Real.sq_sqrt hR, e1, e2, runS, Real.exp_add, ← Real.exp_nat_mul]
  have e3 : Real.exp (((2 : ℕ) : ℝ) * (-p.2 / 2)) = (Real.exp p.2)⁻¹ := by
    rw [← Real.exp_neg]; congr 1; push_cast; ring
  rw [e3]
  field_simp

theorem Clock.ratio_lim (H : Clock L βc cG cS) (D : ℝ) :
    Tendsto (fun p : ℝ × ℝ => p.1 / len L (hitTime L p.1 + p.2) - Real.exp (-p.2 / 2))
      (window D) (𝓝 0) := by
  have h1 := (H.S_ratio D).sqrt
  rw [Real.sqrt_one] at h1
  have h2 := h1.sub_const 1
  rw [sub_self] at h2
  have h3 := h2.abs.const_mul (Real.exp (D / 2))
  rw [abs_zero, mul_zero] at h3
  refine squeeze_zero_norm' ?_ h3
  filter_upwards [H.ratio_eq D, window_shift D] with p hp hu
  rw [hp, Real.norm_eq_abs, ← mul_sub_one, abs_mul, abs_of_pos (Real.exp_pos _)]
  gcongr
  linarith [hu.1]

/-- At one shift, a limit in the radius alone. -/
theorem Clock.ratio_at (H : Clock L βc cG cS) (u : ℝ) :
    Tendsto (fun r : ℝ => r / len L (hitTime L r + u)) atTop (𝓝 (Real.exp (-u / 2))) := by
  have h := H.ratio_lim |u|
  have h1 : Tendsto (fun r : ℝ => (r, u)) atTop (window |u|) :=
    tendsto_id.prodMk (tendsto_principal.2 (Eventually.of_forall fun _ => abs_le.1 le_rfl))
  have h2 := (h.comp h1).add_const (Real.exp (-u / 2))
  simpa [Function.comp_def] using h2

/-! ### The length at earlier times -/

theorem Clock.len_atTop (H : Clock L βc cG cS) : Tendsto (len L) atTop atTop := by
  have h : Tendsto (fun t : ℝ => Real.exp (t / 4)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.atTop_div_const (by norm_num))
  refine tendsto_atTop_mono' atTop ?_ h
  filter_upwards [H.time_le_log, eventually_gt_atTop 0] with t ht h0
  rw [← Real.le_log_iff_exp_le (H.len_pos h0)]
  linarith

theorem Clock.len_bdd (H : Clock L βc cG cS) {T : ℝ} (hT : 0 < T) :
    ∃ B : ℝ, ∀ t ∈ Ioc 0 T, len L t ≤ B := by
  have hf := spatial_moment_flow H.hL (H.int_pos hT) (H.sub_int T hT.le) 2
  refine ⟨Real.sqrt (chiReal L (intAt L T) * xiSqReal L (intAt L T)), fun t ht => ?_⟩
  have hg := spatial_moment_flow H.hL (H.int_pos ht.1) (H.sub_int t ht.1.le) 2
  refine Real.sqrt_le_sqrt ?_
  have hχt : 1 ≤ chiReal L (intAt L t) := one_le_chiReal (ofReal_lt_critical (H.sub_int t ht.1.le))
  have hχT : 0 < chiReal L (intAt L T) := chiReal_pos (ofReal_lt_critical (H.sub_int T hT.le))
  rw [← hf.2.2.2.2.1, ← hg.2.2.2.2.1]
  unfold twoPointMoment
  rw [← tsum_mul_left]
  refine hg.1.tsum_le_tsum (fun z => ?_) (hf.1.mul_left _)
  have h1 := H.tau_mono_time ht.1.le ht.2 z
  unfold tau at h1
  unfold normalizedTwoPoint
  have h2 : (twoPoint L (intAt L t) z).toReal / chiReal L (intAt L t) ≤
      (twoPoint L (intAt L T) z).toReal :=
    (div_le_self ENNReal.toReal_nonneg hχt).trans h1
  calc ‖latticeEuclid z‖ ^ 2 * ((twoPoint L (intAt L t) z).toReal / chiReal L (intAt L t))
      ≤ ‖latticeEuclid z‖ ^ 2 * (twoPoint L (intAt L T) z).toReal := by gcongr
    _ = _ := by field_simp

/-- At late times the length is the largest so far. -/
theorem Clock.len_record (H : Clock L βc cG cS) :
    ∀ᶠ s : ℝ in atTop, ∀ t ∈ Ioc 0 s, len L t ≤ len L s := by
  obtain ⟨T, hT1, hT⟩ := H.slope_from
  obtain ⟨B, hB⟩ := H.len_bdd (by linarith : 0 < T)
  filter_upwards [H.len_atTop.eventually_ge_atTop B] with s hs t ht
  rcases le_total t T with h | h
  · exact (hB t ⟨ht.1, h⟩).trans hs
  · exact H.len_mono_late hT1 hT h ht.2

end Z6.TwoPoint.Main
end
