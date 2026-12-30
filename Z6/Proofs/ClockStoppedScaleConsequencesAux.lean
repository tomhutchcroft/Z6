module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Foundations.FlowVariables
import Z6.Bridge.Law
import Z6.Bridge.Moments
import Z6.Bridge.Critical
import Z6.Bridge.Sharpness
import Z6.Proofs.LargeContactLowFrequencyCap
import PercLib.Percolation.Bond.SubcriticalAnalyticity

/-!
# Differentiability of the flow variables

Differentiability of `G`, `V`, `S` at a positive subcritical intensity.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary645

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

private theorem diff_chi {L : ℕ} {b : ℝ} (h0 : 0 < b) (h : ENNReal.ofReal b < criticalIntensity L) :
    DifferentiableAt ℝ (chiReal L) b := by
  have := ((analytic_mom L 1).congr (isOpen_set L) (fun _ hb => (chiR_eq hb.2).symm)) b ⟨h0, h⟩
  exact this.differentiableAt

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

theorem differentiableAt_flowV {L : ℕ} {b : ℝ} (h0 : 0 < b)
    (h : ENNReal.ofReal b < criticalIntensity L) : DifferentiableAt ℝ (flowV L) b := by
  have hχ := chiReal_pos h
  exact ((diff_m2 h0 h).div (diff_chi h0 h) hχ.ne').div ((diff_chi h0 h).pow 2)
    (pow_ne_zero 2 hχ.ne')

theorem differentiableAt_flowS {L : ℕ} {b : ℝ} (h0 : 0 < b)
    (h : ENNReal.ofReal b < criticalIntensity L) : DifferentiableAt ℝ (flowS L) b := by
  have hχ := chiReal_pos h
  exact ((diff_s2 h0 h).div (diff_chi h0 h) hχ.ne').div (diff_chi h0 h) hχ.ne'

theorem differentiableAt_flowG {L : ℕ} {b : ℝ}
    (hb0 : 0 < b) (hb : ENNReal.ofReal b < criticalIntensity L) :
    DifferentiableAt ℝ (flowG L) b := by
  let U : Set ℝ := {z | 0 < z ∧ ENNReal.ofReal z < criticalIntensity L}
  have hU : U ∈ 𝓝 b :=
    (isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)).mem_nhds
      ⟨hb0, hb⟩
  have hχ := (Auxiliary269.analyticOnNhd_chiReal L b ⟨hb0, hb⟩).differentiableAt
  have hχ' := ((Auxiliary269.analyticOnNhd_chiReal L).deriv b ⟨hb0, hb⟩).differentiableAt
  have hfun : (fun z => flowG L z) =ᶠ[𝓝 b]
      (fun z => deriv (chiReal L) z / chiReal L z ^ 2) := by
    filter_upwards [hU] with z hz
    exact flowG_eq_deriv L hz.1
  exact ((hχ'.div (hχ.pow 2) (pow_ne_zero 2 (chiReal_pos hb).ne'))).congr_of_eventuallyEq
    hfun

end Auxiliary645
end Z6

end
