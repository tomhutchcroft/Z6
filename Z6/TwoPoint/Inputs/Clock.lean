module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Clock
import Z6.TwoPoint.Model
import Z6.Assembly.FlowGFlowVBounds

/-!
# The clock
`intAt L` inverts the flow time on the subcritical interval and is smooth at positive times.
-/

public section
open MeasureTheory Filter Asymptotics Set
open scoped NNReal ENNReal Topology

namespace Z6.TwoPoint.Inputs

variable {L : ℕ}

/-- `G > 0` and `dt/dβ = G χ` at positive subcritical intensities. Source: `tp:switch`. -/
theorem flowTime_deriv (hL : 1 ≤ L) {b : ℝ≥0} (hb0 : 0 < b) (hb : Subcritical L b) :
    0 < flowG L b ∧ HasDerivAt (flowTime L) (flowG L b * chiReal L b) (b : ℝ) := by
  have hb' : (0 : ℝ) < b := NNReal.coe_pos.2 hb0
  refine ⟨(flowG_flowV_bounds hL hb).1, ?_⟩
  have hd : DifferentiableAt ℝ (flowTime L) (b : ℝ) :=
    (((modelLimits L hL).2.2.2 _ hb' (by simpa using hb)).1.differentiableAt two_ne_zero).log
      (chiReal_pos (ofReal_lt_critical hb)).ne'
  rw [← derivWithin_flowTime hb'.le (ofReal_lt_critical hb),
    derivWithin_of_mem_nhds (Ici_mem_nhds hb')]
  exact hd.hasDerivAt

/-- Source: `tp:switch` (the inverse function theorem in intensity coordinates). -/
theorem contDiffAt_intAt (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t) :
    ContDiffAt ℝ 2 (fun s : ℝ => (intAt L s : ℝ)) t := by
  obtain ⟨hs, he⟩ := intAt_spec hL ht.le
  have hb := intAt_pos hL ht
  have hb' : (0 : ℝ) < intAt L t := NNReal.coe_pos.2 hb
  obtain ⟨hG, hd⟩ := flowTime_deriv hL hb hs
  have hχ := chiReal_pos (ofReal_lt_critical hs)
  have hf : ContDiffAt ℝ 2 (flowTime L) (intAt L t : ℝ) :=
    ((modelLimits L hL).2.2.2 _ hb' (by simpa using hs)).1.log hχ.ne'
  have hd' := hd.hasFDerivAt_equiv (mul_pos hG hχ).ne'
  have hc := hf.to_localInverse hd' two_ne_zero
  have hr := (hf.hasStrictFDerivAt hd' two_ne_zero).eventually_right_inverse
  have hval := hf.localInverse_apply_image hd' two_ne_zero
  set g := hf.localInverse hd' two_ne_zero with hg
  rw [he] at hc hr hval
  have hU : {x : ℝ | 0 < x ∧ ENNReal.ofReal x < criticalIntensity L} ∈ 𝓝 (g t) := by
    rw [hval]
    exact (eventually_gt_nhds hb').and
      ((ENNReal.continuous_ofReal.tendsto _).eventually (gt_mem_nhds (ofReal_lt_critical hs)))
  refine hc.congr_of_eventuallyEq ?_
  filter_upwards [hr, hc.continuousAt.eventually_mem hU] with s h1 h2
  have h3 : flowTime L (g s) = s := h1
  have h4 := intAt_flowTime hL (b := (g s).toNNReal) h2.2
  rw [Real.coe_toNNReal _ h2.1.le, h3] at h4
  rw [h4, Real.coe_toNNReal _ h2.1.le]

/-- The derivative in time along the inverse clock is `timeDeriv`. -/
theorem hasDerivAt_comp_intAt (hL : 1 ≤ L) {f : ℝ → ℝ} {t : ℝ} (ht : 0 < t)
    (hf : DifferentiableAt ℝ f (intAt L t)) :
    HasDerivAt (fun s => f (intAt L s)) (timeDeriv L f (intAt L t)) t := by
  have hb := intAt_pos hL ht
  refine hasDerivAt_comp_of_leftInverse (φ := fun s : ℝ => (intAt L s : ℝ))
    ((contDiffAt_intAt hL ht).differentiableAt two_ne_zero).hasDerivAt (NNReal.coe_pos.2 hb)
    ?_ hf (flowTime_deriv hL hb (intAt_spec hL ht.le).1).2.differentiableAt
  filter_upwards [eventually_ge_nhds ht] with s hs using (intAt_spec hL hs).2

theorem log_len (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t) :
    Real.log (len L t) = (Real.log (flowS L (intAt L t)) + t) / 2 := by
  have h := congrArg Real.log (len_sq hL ht.le)
  rw [Real.log_pow, Real.log_mul (S_pos hL ht).ne' (Real.exp_pos t).ne', Real.log_exp] at h
  push_cast at h; linarith

theorem contDiffAt_len (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t) : ContDiffAt ℝ 1 (len L) t := by
  obtain ⟨hs, he⟩ := intAt_spec hL ht.le
  have hb' : (0 : ℝ) < intAt L t := NNReal.coe_pos.2 (intAt_pos hL ht)
  have hS := ((modelLimits L hL).2.2.2 _ hb' (by simpa using hs)).2.1
  have hφ : ContDiffAt ℝ 1 (fun s : ℝ => (intAt L s : ℝ)) t :=
    (contDiffAt_intAt hL ht).of_le (by norm_num)
  have h1 : ContDiffAt ℝ 1 (fun s : ℝ => flowS L (intAt L s) * Real.exp s) t :=
    (ContDiffAt.comp (g := flowS L) (f := fun s : ℝ => (intAt L s : ℝ)) t hS hφ).mul
      Real.contDiff_exp.contDiffAt
  refine (h1.sqrt (mul_pos (S_pos hL ht) (Real.exp_pos t)).ne').congr_of_eventuallyEq ?_
  filter_upwards [eventually_ge_nhds ht] with s hs
  exact (len_sq hL hs ▸ Real.sqrt_sq (corrLength_nonneg L (intAt L s)) :).symm

/-- The length is bounded on bounded time intervals. -/
theorem len_bounded (hL : 1 ≤ L) {t₀ : ℝ} (ht₀ : 0 < t₀) :
    ∃ M : ℝ, ∀ t : ℝ, 0 < t → t ≤ t₀ → len L t ≤ M := by
  obtain ⟨hs₀, -⟩ := intAt_spec hL ht₀.le
  refine ⟨Real.sqrt (spatialSecondMoment L (intAt L t₀)).toReal, fun t ht h => ?_⟩
  obtain ⟨hs, -⟩ := intAt_spec hL ht.le
  refine Real.sqrt_le_sqrt ?_
  have hm : spatialSecondMoment L (intAt L t) ≤ spatialSecondMoment L (intAt L t₀) := by
    refine lintegral_cluster_mono L (intAt_mono hL ht.le h)
      (Φ := fun A => ∑' x : A, ENNReal.ofReal (∑ i, (((x : Fin 6 → ℤ) i : ℤ) : ℝ) ^ 2)) ?_ ?_
    · have : (fun A : Set (Fin 6 → ℤ) =>
          ∑' x : A, ENNReal.ofReal (∑ i, (((x : Fin 6 → ℤ) i : ℤ) : ℝ) ^ 2)) = fun A =>
          ∑' x : Fin 6 → ℤ, {A : Set (Fin 6 → ℤ) | x ∈ A}.indicator
            (fun _ => ENNReal.ofReal (∑ i, ((x i : ℤ) : ℝ) ^ 2)) A := by
        funext A
        rw [tsum_subtype A fun x : Fin 6 → ℤ => ENNReal.ofReal (∑ i, ((x i : ℤ) : ℝ) ^ 2)]
        rfl
      rw [this]
      exact Measurable.tsum fun x => measurable_const.indicator (measurableSet_mem x)
    · intro A B hAB
      exact _root_.tsum_mono_subtype
        (fun x : Fin 6 → ℤ => ENNReal.ofReal (∑ i, ((x i : ℤ) : ℝ) ^ 2)) hAB
  rw [xiSqReal, Real.toNNReal_coe]
  refine (div_le_self ENNReal.toReal_nonneg (one_le_chiReal (ofReal_lt_critical hs))).trans ?_
  exact ENNReal.toReal_mono (spatialSecondMoment_lt_top hs₀).ne hm

end Z6.TwoPoint.Inputs
end
