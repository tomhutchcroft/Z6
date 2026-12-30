module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
import Z6.Bridge.Law
import Z6.Foundations.FlowVariables
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.SubcriticalAnalyticity
import PercLib.Percolation.Bond.Intensity

/-!
# Power integral of the running coupling on a stopped interval

Conditional on `clock_stopped_scale_consequences`.
-/

public section

open MeasureTheory Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology

namespace Z6

namespace Auxiliary648

private theorem chiReal_eq_cluster_integral {L : ℕ} {b : ℝ}
    (hb : ENNReal.ofReal b < criticalIntensity L) :
    chiReal L b = ∫ ω,
      ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ)
        ∂PercLib.Percolation.Bond.law
          (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) := by
  rw [chiReal, Bridge.susceptibility_eq_chi]
  exact (PercLib.Percolation.Bond.integral_ncard_cluster_eq_toReal_chi _ _
    (by simpa only [← Bridge.susceptibility_eq_chi] using (susceptibility_lt_top hb).ne)).symm

private theorem analyticOnNhd_chiReal (L : ℕ) :
    AnalyticOnNhd ℝ (chiReal L)
      {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  let U : Set ℝ := {b | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L}
  have hU : IsOpen U := isOpen_Ioi.inter
    (isOpen_lt ENNReal.continuous_ofReal continuous_const)
  have hAnalytic : AnalyticOnNhd ℝ
      (fun b : ℝ => ∫ ω,
        ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ)
          ∂PercLib.Percolation.Bond.law
            (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal)) U := by
    have heq : U = {b : ℝ | 0 < b ∧
        (b.toNNReal : ℝ≥0∞) < PercLib.Percolation.Bond.rootCriticalIntensity
          (Bridge.boxKernel L) 0} := by
      ext b
      simp only [U, Set.mem_ofPred_eq, ← Bridge.criticalIntensity_eq_rootCriticalIntensity]
      rfl
    rw [heq]
    simpa only [pow_one] using
      (PercLib.Percolation.Bond.analyticOnNhd_integral_clusterCard_pow_of_transitive
        (Bridge.boxKernel L) (Bridge.boxKernel_transitive L)
        (Bridge.boxKernel_summable L) (0 : Fin 6 → ℤ) 1)
  exact hAnalytic.congr hU (fun b hb => (chiReal_eq_cluster_integral hb.2).symm)

private theorem time_mono {L : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : flowTime L a ≤ flowTime L b := by
  have ha' : ENNReal.ofReal a < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hab).trans_lt hb
  apply Real.log_le_log (chiReal_pos ha')
  exact ENNReal.toReal_mono (susceptibility_lt_top (β := b.toNNReal) hb).ne
    (susceptibility_mono L (Real.toNNReal_le_toNNReal hab))

private theorem chi_contOn {L : ℕ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (hG : ∀ x ∈ Icc a b, 0 < flowG L x) : ContinuousOn (chiReal L) (Icc a b) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    have hxc : ENNReal.ofReal 0 < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
    have hne : derivWithin (chiReal L) (Ici 0) 0 ≠ 0 := by
      intro h0
      have := hG 0 hx
      rw [flowG, h0] at this
      simp at this
    exact (differentiableWithinAt_of_derivWithin_ne_zero hne).continuousWithinAt.mono
      (fun y hy => ha.trans hy.1)
  · have hxpos : 0 < x := lt_of_le_of_ne (ha.trans hx.1) (Ne.symm hx0)
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
    exact ((analyticOnNhd_chiReal L x ⟨hxpos, hxc⟩).continuousAt).continuousWithinAt

private theorem time_strict {L : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (hG : ∀ x ∈ Icc a b, 0 < flowG L x) : flowTime L a < flowTime L b := by
  have hcx : ∀ x ∈ Icc a b, ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have hcont : ContinuousOn (flowTime L) (Icc a b) :=
    (chi_contOn ha hb hG).log (fun x hx => (chiReal_pos (hcx x hx)).ne')
  have hmono : StrictMonoOn (flowTime L) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hcont
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := ha.trans_lt hx.1
    have h1 := derivWithin_flowTime (L := L) hx0.le (hcx x (Ioo_subset_Icc_self hx))
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx0)] at h1
    rw [h1]
    exact mul_pos (hG x (Ioo_subset_Icc_self hx)) (chiReal_pos (hcx x (Ioo_subset_Icc_self hx)))
  exact hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab

/-- The analytic core: the integral bound on a compact interval of the carrier. -/
private theorem analysis {L : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {ε : ℝ} (hε : 0 < ε)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (hdG : ∀ x ∈ Icc a b, DifferentiableAt ℝ (fun y => Real.log (flowG L y)) x)
    (hdl : ∀ x ∈ Icc a b, DifferentiableAt ℝ (flowLambda L) x)
    (hl : ∀ x ∈ Icc a b, 0 < flowLambda L x)
    (hG : ∀ x ∈ Icc a b, 0 < flowG L x)
    (hd : ∀ x ∈ Icc a b, 10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x) :
    IntervalIntegrable (fun x => flowLambda L x ^ (1 + ε) * (flowG L x * chiReal L x))
        volume a b ∧
      ∫ x in a..b, flowLambda L x ^ (1 + ε) * (flowG L x * chiReal L x) ≤
        flowLambda L a ^ ε / (10 * ε) := by
  have hcx : ∀ x ∈ Icc a b, ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have hlc : ContinuousOn (flowLambda L) (Icc a b) := fun x hx =>
    (hdl x hx).continuousAt.continuousWithinAt
  have hGc : ContinuousOn (flowG L) (Icc a b) := by
    have h1 : ContinuousOn (fun x => Real.exp (Real.log (flowG L x))) (Icc a b) := fun x hx =>
      (Real.continuous_exp.continuousAt.comp (hdG x hx).continuousAt).continuousWithinAt
    refine h1.congr (fun x hx => ?_)
    exact (Real.exp_log (hG x hx)).symm
  have hχc := chi_contOn ha hb hG
  have hfc : ContinuousOn (fun x => flowLambda L x ^ (1 + ε) * (flowG L x * chiReal L x))
      (Icc a b) :=
    (hlc.rpow_const (fun x hx => Or.inl (hl x hx).ne')).mul (hGc.mul hχc)
  have hint : IntegrableOn (fun x => flowLambda L x ^ (1 + ε) * (flowG L x * chiReal L x))
      (Icc a b) volume := hfc.integrableOn_Icc
  refine ⟨?_, ?_⟩
  · exact (hfc.intervalIntegrable_of_Icc hab.le)
  · let g : ℝ → ℝ := fun x => -(flowLambda L x ^ ε) / (10 * ε)
    let g' : ℝ → ℝ := fun x =>
      -(timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x) * ε *
        flowLambda L x ^ (ε - 1)) / (10 * ε)
    have hgc : ContinuousOn g (Icc a b) :=
      ((hlc.rpow_const (fun x hx => Or.inl (hl x hx).ne')).neg).div_const _
    have hder : ∀ x ∈ Ioo a b, HasDerivWithinAt g (g' x) (Ioi x) x := by
      intro x hx
      have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
      have hx0 : 0 < x := ha.trans_lt hx.1
      have hGχ : 0 < flowG L x * chiReal L x := mul_pos (hG x hxI) (chiReal_pos (hcx x hxI))
      have h1 : deriv (flowLambda L) x = timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x) := by
        rw [timeDeriv_eq _ hx0.le (hcx x hxI), derivWithin_of_mem_nhds (Ici_mem_nhds hx0)]
        exact (div_mul_cancel₀ _ hGχ.ne').symm
      have h2 : HasDerivAt (flowLambda L)
          (timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x)) x := by
        rw [← h1]; exact (hdl x hxI).hasDerivAt
      have h3 := ((h2.rpow_const (p := ε) (Or.inl (hl x hxI).ne')).neg).div_const (10 * ε)
      exact h3.hasDerivWithinAt
    have hle : ∀ x ∈ Ioo a b,
        flowLambda L x ^ (1 + ε) * (flowG L x * chiReal L x) ≤ g' x := by
      intro x hx
      have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
      have hGχ : 0 < flowG L x * chiReal L x :=
        mul_pos (hG x hxI) (chiReal_pos (hcx x hxI))
      have ha0 := hl x hxI
      have hdx := hd x hxI
      set lam := flowLambda L x
      set td := timeDeriv L (flowLambda L) x
      set P := flowG L x * chiReal L x
      have hr : lam ^ (1 + ε) = lam ^ (ε - 1) * lam ^ 2 := by
        rw [← Real.rpow_natCast lam 2, ← Real.rpow_add ha0]
        congr 1; push_cast; ring
      have hA : 0 ≤ lam ^ (ε - 1) := (Real.rpow_pos_of_pos ha0 _).le
      have hAP : 0 ≤ lam ^ (ε - 1) * P := mul_nonneg hA hGχ.le
      have hk := mul_le_mul_of_nonneg_left hdx hAP
      have hε' : ε ≠ 0 := hε.ne'
      have : g' x = lam ^ (ε - 1) * P * (-td) / 10 := by
        simp only [g', P, td, lam]
        field_simp
      rw [this, hr]
      have : lam ^ (ε - 1) * lam ^ 2 * P = lam ^ (ε - 1) * P * lam ^ 2 := by ring
      rw [this]
      linarith
    have key := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab.le hgc hder hint hle
    refine key.trans ?_
    have hpos : 0 < flowLambda L b ^ ε := Real.rpow_pos_of_pos (hl b (right_mem_Icc.2 hab.le)) _
    simp only [g]
    have : 0 < flowLambda L b ^ ε / (10 * ε) := by positivity
    have e : -(flowLambda L b ^ ε) / (10 * ε) - -(flowLambda L a ^ ε) / (10 * ε) =
        flowLambda L a ^ ε / (10 * ε) - flowLambda L b ^ ε / (10 * ε) := by ring
    rw [e]
    linarith

end Auxiliary648

/-- The displayed interval integrability uses its intensity Jacobian Gχ. Conditional on
`clock_stopped_scale_consequences`. -/
theorem clock_stopped_coupling_power_integral_of_inputs
    (h_clock_stopped_scale_consequences :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
    ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
      ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let dlam := timeDeriv L (flowLambda L) β
          DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
          0 < lam ∧ 0 < clockScale L β ∧
          0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
          10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
          cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
          (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
            C_A * lam ^ A)
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ (ε : ℝ), 0 < ε → ∀ βs βt : ℝ≥0, βs ≤ βt →
        (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T →
        let f : ℝ → ℝ := fun b => flowLambda L b ^ (1 + ε) * (flowG L b * chiReal L b)
        IntervalIntegrable f volume (βs : ℝ) (βt : ℝ) ∧
        F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt)
          (fun b => flowLambda L b ^ ε) ≤ flowLambda L βs ^ ε / (10 * ε) := by
  obtain ⟨C, cₑ, hC, hce, hA⟩ := h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨C_A, hCA, L₀, hL⟩ := hA 0
  refine ⟨L₀, fun L hL₀ T hE hB ε hε βs βt hle hcrit hs hT => ?_⟩
  intro f
  have hβs0 : (0 : ℝ) ≤ βs := βs.2
  have hlet : (βs : ℝ) ≤ βt := hle
  have hcritR : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hcx : ∀ x : ℝ, x ≤ βt → ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx).trans_lt hcritR
  -- pointwise facts
  have hpt : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < criticalIntensity L →
      entryS0 L ≤ flowTime L x → flowTime L x ≤ T →
      DifferentiableAt ℝ (fun y => Real.log (flowG L y)) x ∧
      DifferentiableAt ℝ (flowLambda L) x ∧ 0 < flowLambda L x ∧ 0 < flowG L x ∧
      10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x := by
    intro x hx0 hxc hs' hT'
    have hbx : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx0
    have hs'' : entryS0 L ≤ flowTime L ((x.toNNReal : ℝ≥0) : ℝ) := by rw [hbx]; exact hs'
    have hT'' : flowTime L ((x.toNNReal : ℝ≥0) : ℝ) ≤ T := by rw [hbx]; exact hT'
    have h := hL L hL₀ T hE hB x.toNNReal hxc hs'' hT''
    dsimp only at h
    rw [hbx] at h
    obtain ⟨hdG, -, -, hdl, hlam, -, hr, -, hd, -, -, -⟩ := h
    have hχ := chiReal_pos hxc
    have hGχ : 0 < flowG L x * chiReal L x := by
      by_contra hcon
      have hle' : flowG L x * chiReal L x ≤ 0 := not_lt.1 hcon
      have : (rangeCount L : ℝ) * flowG L x * chiReal L x ≤ 0 := by
        rw [mul_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle'
      linarith
    have hG : 0 < flowG L x := (mul_pos_iff_of_pos_right hχ).1 hGχ
    exact ⟨hdG, hdl, hlam, hG, hd⟩
  have hpt' : ∀ x : ℝ, (βs : ℝ) ≤ x → x ≤ βt →
      DifferentiableAt ℝ (fun y => Real.log (flowG L y)) x ∧
      DifferentiableAt ℝ (flowLambda L) x ∧ 0 < flowLambda L x ∧ 0 < flowG L x ∧
      10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x := by
    intro x h1 h2
    exact hpt x (hβs0.trans h1) (hcx x h2)
      (hs.trans (Auxiliary648.time_mono h1 (hcx x h2)))
      ((Auxiliary648.time_mono h2 hcritR).trans hT)
  have hls := (hpt' βs le_rfl hlet).2.2.1
  rcases eq_or_lt_of_le hlet with heq | hlt
  · rw [← heq]
    refine ⟨IntervalIntegrable.refl, ?_⟩
    have : F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βs)
        (fun b => flowLambda L b ^ ε) = 0 := by
      unfold F18.weightedTimeIntegral
      simp only [sub_self]
    rw [this]
    have := Real.rpow_pos_of_pos (heq ▸ hls : 0 < flowLambda L βs) ε
    positivity
  · obtain ⟨hint, hbound⟩ := Auxiliary648.analysis (a := (βs : ℝ)) (b := (βt : ℝ)) hβs0 hlt hε hcritR
      (fun x hx => (hpt' x hx.1 hx.2).1) (fun x hx => (hpt' x hx.1 hx.2).2.1)
      (fun x hx => (hpt' x hx.1 hx.2).2.2.1) (fun x hx => (hpt' x hx.1 hx.2).2.2.2.1)
      (fun x hx => (hpt' x hx.1 hx.2).2.2.2.2)
    refine ⟨hint, ?_⟩
    have hts : flowTime L βs ≤ flowTime L βt := Auxiliary648.time_mono hlet hcritR
    have hS : {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L ∧
        flowTime L v ∈ Ioc (flowTime L βs) (flowTime L βt)} = Ioc (βs : ℝ) βt := by
      ext v
      simp only [mem_ofPred_eq, mem_Ioc]
      constructor
      · rintro ⟨hv0, hvc, hv1, hv2⟩
        have h1 : (βs : ℝ) < v := by
          by_contra hcon
          have := Auxiliary648.time_mono (not_lt.1 hcon) (hcx βs hlet)
          linarith
        refine ⟨h1, ?_⟩
        by_contra hcon
        have hbv : (βt : ℝ) < v := not_le.1 hcon
        have hG : ∀ x ∈ Icc (βt : ℝ) v, 0 < flowG L x := by
          intro x hx
          have hx0 : 0 ≤ x := (hβs0.trans hlet).trans hx.1
          have hxc : ENNReal.ofReal x < criticalIntensity L :=
            (ENNReal.ofReal_le_ofReal hx.2).trans_lt hvc
          have hs1 : flowTime L βt ≤ flowTime L x := Auxiliary648.time_mono hx.1 hxc
          have hs2 : flowTime L x ≤ flowTime L v := Auxiliary648.time_mono hx.2 hvc
          exact (hpt x hx0 hxc (hs.trans (hts.trans hs1)) (hs2.trans (hv2.trans hT))).2.2.2.1
        have := Auxiliary648.time_strict (L := L) (hβs0.trans hlet) hbv hvc hG
        linarith
      · rintro ⟨h1, h2⟩
        have hv0 : 0 ≤ v := hβs0.trans h1.le
        refine ⟨hv0, hcx v h2, ?_, Auxiliary648.time_mono h2 hcritR⟩
        refine Auxiliary648.time_strict hβs0 h1 (hcx v h2) (fun x hx => ?_)
        exact (hpt' x hx.1 (hx.2.trans h2)).2.2.2.1
    have hS' : {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L ∧
        flowTime L v ∈ Ioc (flowTime L βt) (flowTime L βs)} = ∅ := by
      ext v
      simp only [mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false]
      rintro ⟨-, -, h1, h2⟩
      linarith
    have hval : F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt)
        (fun b => flowLambda L b ^ ε) = ∫ x in (βs : ℝ)..βt, f x := by
      unfold F18.weightedTimeIntegral
      simp only [hS, hS', Measure.restrict_empty, integral_zero_measure, sub_zero]
      rw [intervalIntegral.integral_of_le hlet]
      refine setIntegral_congr_fun measurableSet_Ioc (fun v hv => ?_)
      have hv0 : 0 ≤ v := hβs0.trans hv.1.le
      have hlp : 0 < flowLambda L v := (hpt' v hv.1.le hv.2).2.2.1
      simp only [f, Real.coe_toNNReal v hv0]
      rw [Real.rpow_add hlp, Real.rpow_one]
    rw [hval]
    exact hbound

end Z6

end
