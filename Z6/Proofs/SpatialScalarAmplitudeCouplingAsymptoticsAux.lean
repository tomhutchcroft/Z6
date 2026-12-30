module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Bridge.Law
import Z6.Bridge.Moments
import Z6.Bridge.Critical
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.SubcriticalAnalyticity
import PercLib.Percolation.Bond.Intensity

public section

open Filter MeasureTheory UnitAddTorus Asymptotics Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology RealInnerProductSpace ComplexConjugate

namespace Z6

namespace Auxiliary743

private noncomputable def m2R (L : ℕ) (b : ℝ) : ℝ := (volumeSecondMoment L b.toNNReal).toReal
private noncomputable def s2R (L : ℕ) (b : ℝ) : ℝ := (spatialSecondMoment L b.toNNReal).toReal

private theorem set_eq (L : ℕ) : {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} =
    {b : ℝ | 0 < b ∧ (b.toNNReal : ℝ≥0∞) < PercLib.Percolation.Bond.rootCriticalIntensity
        (Bridge.boxKernel L) 0} := by
  ext b
  rw [← Bridge.criticalIntensity_eq_rootCriticalIntensity]
  rfl

private theorem isOpen_set (L : ℕ) :
    IsOpen {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} :=
  isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)

private theorem chiR_eq {L : ℕ} {b : ℝ} (hb : ENNReal.ofReal b < criticalIntensity L) :
    chiReal L b = ∫ ω,
      ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ) ^ 1
        ∂PercLib.Percolation.Bond.law
          (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) := by
  rw [chiReal, Bridge.susceptibility_eq_chi]
  simp only [pow_one]
  exact (PercLib.Percolation.Bond.integral_ncard_cluster_eq_toReal_chi _ _
    (by simpa only [← Bridge.susceptibility_eq_chi] using (susceptibility_lt_top hb).ne)).symm

private theorem m2R_eq {L : ℕ} {b : ℝ} (hb : ENNReal.ofReal b < criticalIntensity L) :
    m2R L b = ∫ ω,
      ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ) ^ 2
        ∂PercLib.Percolation.Bond.law
          (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) := by
  have hfin : volumeSecondMoment L b.toNNReal < ⊤ := volumeSecondMoment_lt_top hb
  have hχ : PercLib.Percolation.Bond.chi
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) 0 ≠ ⊤ := by
    rw [← Bridge.susceptibility_eq_chi]
    exact (susceptibility_lt_top hb).ne
  have hm : Measurable fun ω : PercLib.Percolation.Bond.Config (Fin 6 → ℤ) =>
      ((PercLib.Percolation.Bond.cluster ω 0).encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard.comp (PercLib.Percolation.Bond.measurable_cluster 0)
  have hfin_ae : ∀ᵐ ω ∂PercLib.Percolation.Bond.law
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal),
      (PercLib.Percolation.Bond.cluster ω 0).Finite := by
    rw [ae_iff]
    exact PercLib.Percolation.Bond.law_cluster_infinite_eq_zero_of_chi_ne_top _ 0 hχ
  have hv := Bridge.volumeSecondMoment_eq L b.toNNReal
  have hlt : ∀ᵐ ω ∂PercLib.Percolation.Bond.law
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal),
      ((PercLib.Percolation.Bond.cluster ω 0).encard : ℝ≥0∞) ^ 2 < ⊤ :=
    ae_lt_top (hm.pow_const 2) (by rw [← hv]; exact hfin.ne)
  rw [m2R, hv, ← integral_toReal (hm.pow_const 2).aemeasurable hlt]
  apply integral_congr_ae
  filter_upwards [hfin_ae] with ω hω
  rw [ENNReal.toReal_pow, hω.encard_eq_coe]
  simp [Set.ncard_def]

private theorem analytic_mom (L : ℕ) (k : ℕ) :
    AnalyticOnNhd ℝ (fun b : ℝ => ∫ ω,
        ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ) ^ k
          ∂PercLib.Percolation.Bond.law
            (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal))
      {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  rw [set_eq]
  exact PercLib.Percolation.Bond.analyticOnNhd_integral_clusterCard_pow_of_transitive
    (Bridge.boxKernel L) (Bridge.boxKernel_transitive L)
    (Bridge.boxKernel_summable L) (0 : Fin 6 → ℤ) k

private theorem diff_m2 {L : ℕ} {b : ℝ} (h0 : 0 < b) (h : ENNReal.ofReal b < criticalIntensity L) :
    DifferentiableAt ℝ (m2R L) b := by
  have := ((analytic_mom L 2).congr (isOpen_set L) (fun _ hb => (m2R_eq hb.2).symm)) b ⟨h0, h⟩
  exact this.differentiableAt

/-! ### The spatial moment -/

private noncomputable def rho (x y : Fin 6 → ℤ) : ℝ≥0 :=
  ‖(WithLp.toLp 2 (fun i : Fin 6 => ((x i : ℝ) - (y i : ℝ))) : EuclideanSpace ℝ (Fin 6))‖₊

private theorem rho_tri (x y z : Fin 6 → ℤ) : rho x z ≤ rho x y + rho y z := by
  unfold rho
  have : (WithLp.toLp 2 (fun i : Fin 6 => ((x i : ℝ) - (z i : ℝ))) : EuclideanSpace ℝ (Fin 6)) =
      WithLp.toLp 2 (fun i : Fin 6 => ((x i : ℝ) - (y i : ℝ))) +
        WithLp.toLp 2 (fun i : Fin 6 => ((y i : ℝ) - (z i : ℝ))) := by
    ext i; simp
  rw [this]
  exact nnNorm_add_le _ _

private theorem rho_sq (x y : Fin 6 → ℤ) :
    ((rho x y : ℝ≥0) : ℝ) ^ 2 = ∑ i, (((x i : ℝ) - (y i : ℝ))) ^ 2 := by
  unfold rho
  rw [coe_nnNorm, EuclideanSpace.norm_sq_eq]
  simp [Real.norm_eq_abs, sq_abs]

private theorem rho_range (L : ℕ) (x y : Fin 6 → ℤ) (h : ((3 * L : ℕ) : ℝ≥0) < rho x y) :
    Bridge.boxKernel L s(x, y) = 0 := by
  rw [Bridge.boxKernel_mk]
  by_cases hz : y - x ∈ Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))
  · exfalso
    rw [Finset.mem_Icc] at hz
    have hb : ∀ i, (((x i : ℝ) - (y i : ℝ))) ^ 2 ≤ (L : ℝ) ^ 2 := by
      intro i
      have h1 : -(L : ℤ) ≤ y i - x i := by simpa using hz.1 i
      have h2 : y i - x i ≤ (L : ℤ) := by simpa using hz.2 i
      have h1' : -(L : ℝ) ≤ (y i : ℝ) - x i := by exact_mod_cast h1
      have h2' : (y i : ℝ) - x i ≤ (L : ℝ) := by exact_mod_cast h2
      nlinarith
    have hs : ((rho x y : ℝ≥0) : ℝ) ^ 2 ≤ 6 * (L : ℝ) ^ 2 := by
      rw [rho_sq]
      calc ∑ i : Fin 6, (((x i : ℝ) - (y i : ℝ))) ^ 2 ≤ ∑ _i : Fin 6, (L : ℝ) ^ 2 :=
            Finset.sum_le_sum fun i _ => hb i
        _ = 6 * (L : ℝ) ^ 2 := by simp
    have h3 : ((3 * L : ℕ) : ℝ) < (rho x y : ℝ) := by exact_mod_cast h
    have hL0 : (0 : ℝ) ≤ L := Nat.cast_nonneg L
    push_cast at h3
    nlinarith
  · rw [Bridge.interaction_eq_zero_of_notMem L _ hz]
    simp

private theorem diff_s2 {L : ℕ} {b : ℝ} (h0 : 0 < b) (h : ENNReal.ofReal b < criticalIntensity L) :
    DifferentiableAt ℝ (s2R L) b := by
  have hA := PercLib.Percolation.Bond.analyticOnNhd_tsum_spatial_moment_of_transitive
    (Bridge.boxKernel L) (Bridge.boxKernel_transitive L) (Bridge.boxKernel_summable L)
    rho rho_tri ((3 * L : ℕ) : ℝ≥0) (fun x y hr => rho_range L x y hr) (0 : Fin 6 → ℤ) 2
  rw [← set_eq] at hA
  have hb := hA b ⟨h0, h⟩
  refine hb.differentiableAt.congr_of_eventuallyEq ?_
  filter_upwards [(isOpen_set L).mem_nhds (⟨h0, h⟩ :
      b ∈ {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L})] with c hc
  unfold s2R
  rw [Bridge.spatialSecondMoment_eq_spatialMoment,
    PercLib.Percolation.Bond.spatialMoment_eq_tsum,
    ENNReal.tsum_toReal_eq]
  · refine tsum_congr fun x => ?_
    rw [ENNReal.toReal_mul]
    congr 1
    rw [sub_zero, Bridge.sqLength, ENNReal.toReal_ofReal (Finset.sum_nonneg fun i _ => sq_nonneg _),
      rho_sq]
    simp
  · intro x
    refine ENNReal.mul_ne_top ?_ ?_
    · exact ENNReal.ofReal_ne_top
    · unfold PercLib.Percolation.Bond.tau
      exact measure_ne_top _ _

/-! ### Differentiability and continuity on the carrier -/

theorem chi_analyticAt {L : ℕ} {b : ℝ} (h0 : 0 < b) (h : ENNReal.ofReal b < criticalIntensity L) :
    AnalyticAt ℝ (chiReal L) b :=
  ((analytic_mom L 1).congr (isOpen_set L) (fun _ hb => (chiR_eq hb.2).symm)) b ⟨h0, h⟩

theorem contAt_chi {L : ℕ} {b : ℝ} (h0 : 0 < b) (h : ENNReal.ofReal b < criticalIntensity L) :
    ContinuousAt (chiReal L) b :=
  (chi_analyticAt h0 h).continuousAt

theorem diffAt_chi {L : ℕ} {b : ℝ} (h0 : 0 < b) (h : ENNReal.ofReal b < criticalIntensity L) :
    DifferentiableAt ℝ (chiReal L) b :=
  (chi_analyticAt h0 h).differentiableAt

theorem contAt_flowG {L : ℕ} {b : ℝ} (h0 : 0 < b) (h : ENNReal.ofReal b < criticalIntensity L) :
    ContinuousAt (flowG L) b := by
  have hχ := chiReal_pos h
  have hd : ContinuousAt (deriv (chiReal L)) b := (chi_analyticAt h0 h).deriv.continuousAt
  have hc : ContinuousAt (fun y => deriv (chiReal L) y / chiReal L y ^ 2) b :=
    hd.div ((contAt_chi h0 h).pow 2) (pow_ne_zero 2 hχ.ne')
  refine hc.congr ?_
  filter_upwards [Ioi_mem_nhds h0] with y hy
  exact (flowG_eq_deriv L hy).symm

theorem contAt_flowLambda {L : ℕ} (hL : 1 ≤ L) {b : ℝ} (h0 : 0 < b)
    (h : ENNReal.ofReal b < criticalIntensity L) : ContinuousAt (flowLambda L) b := by
  have hχ := chiReal_pos h
  have hchi := diffAt_chi h0 h
  have hm2 := diff_m2 h0 h
  have hs2 := diff_s2 h0 h
  have hV : DifferentiableAt ℝ (flowV L) b :=
    (hm2.div hchi hχ.ne').div (hchi.pow 2) (pow_ne_zero 2 hχ.ne')
  have hS : DifferentiableAt ℝ (flowS L) b :=
    (hs2.div hchi hχ.ne').div hchi hχ.ne'
  have hSp : 0 < flowS L b := flowS_pos hL h0 h
  exact ((hV.continuousAt.pow 2).div (hS.continuousAt.pow 3) (pow_ne_zero 3 hSp.ne')).const_mul
    continuumC4

theorem contAt_integrand {L : ℕ} (hL : 1 ≤ L) {b : ℝ} (h0 : 0 < b)
    (h : ENNReal.ofReal b < criticalIntensity L) :
    ContinuousAt (fun x : ℝ => flowLambda L x * (flowG L x * chiReal L x)) b :=
  (contAt_flowLambda hL h0 h).mul ((contAt_flowG h0 h).mul (contAt_chi h0 h))

/-! ### Right-continuity of the time at the origin -/

private theorem rowSum_le_one (L : ℕ) (hL : 1 ≤ L) (v : Fin 6 → ℤ) :
    PercLib.Percolation.Bond.rowSum (fun e => (Bridge.boxKernel L e : ℝ≥0∞)) v ≤ 1 := by
  open PercLib.Percolation.Bond in
  classical
  rw [rowSum_def]
  have hs : Summable (fun w : Fin 6 → ℤ => interaction L (w - v)) :=
    (Equiv.subRight v).summable_iff.mpr (Bridge.summable_interaction L)
  calc
    (∑' w : Fin 6 → ℤ, if w = v then 0 else (Bridge.boxKernel L s(v, w) : ℝ≥0∞))
        ≤ ∑' w : Fin 6 → ℤ, ENNReal.ofReal (interaction L (w - v)) :=
          tsum_le_tsum fun w => by
            split_ifs <;> simp [← ENNReal.ofReal_coe_nnreal, Bridge.coe_boxKernel_mk]
    _ = ENNReal.ofReal (∑' w : Fin 6 → ℤ, interaction L (w - v)) :=
      (ENNReal.ofReal_tsum_of_nonneg (fun w => Bridge.interaction_nonneg L _) hs).symm
    _ = 1 := by
      have ht : (∑' w : Fin 6 → ℤ, interaction L (w - v)) =
          ∑' w : Fin 6 → ℤ, interaction L w := (Equiv.subRight v).tsum_eq _
      rw [ht, Bridge.interaction_eq_boxStep,
        PercLib.Analysis.tsum_boxStep (by decide) hL]
      simp

private theorem chi_le_inv {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    susceptibility L x.toNNReal < ⊤ ∧ chiReal L x ≤ (1 - x)⁻¹ := by
  have hb : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) * 1 < 1 := by
    rw [mul_one, ENNReal.coe_lt_one_iff]
    exact_mod_cast (Real.toNNReal_lt_toNNReal_iff_of_nonneg hx0).2 hx1 |>.trans_eq (by simp)
  have h := PercLib.Percolation.Bond.chi_intensity_le (Bridge.boxKernel L) 1
    (rowSum_le_one L hL) x.toNNReal hb 0
  rw [← Bridge.susceptibility_eq_chi] at h
  have hlt : (1 - ((x.toNNReal : ℝ≥0) : ℝ≥0∞) * 1)⁻¹ ≠ ⊤ := by
    rw [mul_one, Ne, ENNReal.inv_eq_top, tsub_eq_zero_iff_le, not_le]
    exact hb.trans_le' (by rw [mul_one])
  refine ⟨lt_of_le_of_lt h (lt_top_iff_ne_top.2 hlt), ?_⟩
  have h2 := ENNReal.toReal_mono hlt h
  have hxx : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal _ hx0
  have hb1 : ((x.toNNReal : ℝ≥0) : ℝ≥0∞) ≤ 1 := by
    rw [mul_one] at hb
    exact hb.le
  rw [chiReal]
  rw [mul_one, ENNReal.toReal_inv, ENNReal.toReal_sub_of_le hb1 ENNReal.one_ne_top] at h2
  simpa [hxx] using h2

theorem chiReal_zero (L : ℕ) : chiReal L 0 = 1 := by
  simp [chiReal, Bridge.susceptibility_eq_chi, PercLib.Percolation.Bond.chi_intensity_zero]

theorem flowTime_zero (L : ℕ) : flowTime L 0 = 0 := by
  rw [flowTime, chiReal_zero, Real.log_one]

theorem contWithinAt_flowTime_zero {L : ℕ} (hL : 1 ≤ L) :
    ContinuousWithinAt (flowTime L) (Ici 0) 0 := by
  have hup : Tendsto (fun x : ℝ => (1 - x)⁻¹) (𝓝[Ici 0] 0) (𝓝 1) := by
    have : ContinuousAt (fun x : ℝ => (1 - x)⁻¹) 0 :=
      (continuousAt_const.sub continuousAt_id).inv₀ (by norm_num)
    simpa using this.tendsto.mono_left nhdsWithin_le_nhds
  have hchi : Tendsto (chiReal L) (𝓝[Ici 0] 0) (𝓝 1) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hup ?_ ?_
    · have : Iio (1 : ℝ) ∈ 𝓝[Ici 0] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
      filter_upwards [self_mem_nhdsWithin, this] with x hx hx1
      obtain ⟨hfin, -⟩ := chi_le_inv hL hx hx1
      have h1 := one_le_susceptibility L x.toNNReal
      have := ENNReal.toReal_mono hfin.ne h1
      rw [chiReal]
      simpa using this
    · have : Iio (1 : ℝ) ∈ 𝓝[Ici 0] (0 : ℝ) := mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds one_pos)
      filter_upwards [self_mem_nhdsWithin, this] with x hx hx1
      exact (chi_le_inv hL hx hx1).2
  have hlog : Tendsto (fun x => Real.log (chiReal L x)) (𝓝[Ici 0] 0) (𝓝 (Real.log 1)) :=
    (Real.continuousAt_log one_ne_zero).tendsto.comp hchi
  rw [Real.log_one] at hlog
  exact (show ContinuousWithinAt (flowTime L) (Ici 0) 0 from by
    rw [ContinuousWithinAt, flowTime_zero]
    exact hlog)

end Auxiliary743

end Z6

end
