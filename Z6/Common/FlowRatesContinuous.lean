module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
import Z6.Bridge.Critical
import Z6.Foundations.FlowVariables

import all Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue

/-! # Continuity of the flow coupling and rates -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary929

@[expose] def subcriticalWindow (L : ℕ) : Set ℝ :=
  {b | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L}

private noncomputable def m2R (L : ℕ) (b : ℝ) : ℝ := (volumeSecondMoment L b.toNNReal).toReal

private noncomputable def s2R (L : ℕ) (b : ℝ) : ℝ := (spatialSecondMoment L b.toNNReal).toReal

private theorem set_eq (L : ℕ) : subcriticalWindow L =
    {b : ℝ | 0 < b ∧ (b.toNNReal : ℝ≥0∞) < PercLib.Percolation.Bond.rootCriticalIntensity
        (Bridge.boxKernel L) 0} := by
  ext b
  rw [← Bridge.criticalIntensity_eq_rootCriticalIntensity]
  rfl

private theorem isOpen_set (L : ℕ) :
    IsOpen (subcriticalWindow L) :=
  isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)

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
      (subcriticalWindow L) := by
  rw [set_eq]
  exact PercLib.Percolation.Bond.analyticOnNhd_integral_clusterCard_pow_of_transitive
    (Bridge.boxKernel L) (Bridge.boxKernel_transitive L)
    (Bridge.boxKernel_summable L) (0 : Fin 6 → ℤ) k

private theorem analytic_m2 (L : ℕ) : AnalyticOnNhd ℝ (m2R L) (subcriticalWindow L) :=
  (analytic_mom L 2).congr (isOpen_set L) (fun _ hb => (m2R_eq hb.2).symm)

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

private theorem analytic_s2 (L : ℕ) : AnalyticOnNhd ℝ (s2R L) (subcriticalWindow L) := by
  have hA := PercLib.Percolation.Bond.analyticOnNhd_tsum_spatial_moment_of_transitive
    (Bridge.boxKernel L) (Bridge.boxKernel_transitive L) (Bridge.boxKernel_summable L)
    rho rho_tri ((3 * L : ℕ) : ℝ≥0) (fun x y hr => rho_range L x y hr) (0 : Fin 6 → ℤ) 2
  rw [← set_eq] at hA
  refine hA.congr (isOpen_set L) ?_
  intro c _
  symm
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

theorem analytic_chi (L : ℕ) :
    AnalyticOnNhd ℝ (chiReal L) (subcriticalWindow L) :=
  Auxiliary269.analyticOnNhd_chiReal L

private theorem chi_ne_zero {L : ℕ} {b : ℝ} (hb : b ∈ subcriticalWindow L) :
    chiReal L b ≠ 0 :=
  (chiReal_pos hb.2).ne'

private theorem flowG_pos_real {L : ℕ} (hL : 1 ≤ L) {b : ℝ}
    (hb : b ∈ subcriticalWindow L) : 0 < flowG L b := by
  have hG := Auxiliary243.flowG_pos hL (β := b.toNNReal) hb.2
  rwa [Real.coe_toNNReal b hb.1.le] at hG

private theorem analytic_flowG (L : ℕ) :
    AnalyticOnNhd ℝ (flowG L) (subcriticalWindow L) := by
  have hχ := analytic_chi L
  refine (hχ.deriv.div (hχ.pow 2) (fun _ hb => pow_ne_zero _ (chi_ne_zero hb))).congr
    (isOpen_set L) ?_
  intro b hb
  exact (flowG_eq_deriv L hb.1).symm

theorem analytic_flowV (L : ℕ) :
    AnalyticOnNhd ℝ (flowV L) (subcriticalWindow L) := by
  have hχ := analytic_chi L
  have hζ := (analytic_m2 L).div hχ (fun _ hb => chi_ne_zero hb)
  exact hζ.div (hχ.pow 2) (fun _ hb => pow_ne_zero _ (chi_ne_zero hb))

theorem analytic_flowS (L : ℕ) :
    AnalyticOnNhd ℝ (flowS L) (subcriticalWindow L) := by
  have hχ := analytic_chi L
  have hξ := (analytic_s2 L).div hχ (fun _ hb => chi_ne_zero hb)
  exact hξ.div hχ (fun _ hb => chi_ne_zero hb)

private theorem analytic_flowLambda {L : ℕ} (hL : 1 ≤ L) :
    AnalyticOnNhd ℝ (flowLambda L) (subcriticalWindow L) := by
  have hquot := ((analytic_flowV L).pow 2).div ((analytic_flowS L).pow 3)
    (fun _ hb => pow_ne_zero _ (flowS_pos hL hb.1 hb.2).ne')
  exact (analyticOnNhd_const (v := continuumC4)).mul hquot

private theorem continuousOn_timeDeriv {L : ℕ} (hL : 1 ≤ L) {f : ℝ → ℝ}
    (hf : AnalyticOnNhd ℝ f (subcriticalWindow L)) :
    ContinuousOn (timeDeriv L f) (subcriticalWindow L) := by
  have hclock := (analytic_flowG L).continuousOn.mul (analytic_chi L).continuousOn
  refine (hf.deriv.continuousOn.div hclock ?_).congr ?_
  · intro b hb
    exact (mul_pos (flowG_pos_real hL hb) (chiReal_pos hb.2)).ne'
  · intro b hb
    rw [timeDeriv_eq f hb.1.le hb.2, derivWithin_of_mem_nhds (Ici_mem_nhds hb.1)]
    rfl

end Auxiliary929

namespace Common.ParametricScore

/-- Continuity of the coupling `λ = C₄ V²/S³` on the open subcritical window. The window excludes `b
= 0`, where `S = ξ²/χ = 0` and the Lean quotient is zero by convention while `λ → ∞` from the right.
Proof: `χ`, `m₂ = volumeSecondMoment`, `s₂ = spatialSecondMoment` are real-analytic below
criticality, `χ ≥ 1` and `s₂ > 0` for `b > 0`; then `V`, `S` and `λ` are quotients with nonvanishing
denominators. -/
theorem flowLambda_continuousOn {L : ℕ} (hL : 1 ≤ L) :
    ContinuousOn (flowLambda L) {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  exact (Auxiliary929.analytic_flowLambda hL).continuousOn

/-- Continuity on the open subcritical window of the four remaining conjuncts of `strict`: the rates
`g = (log G)'`, `v = (log V)'`, the time derivative `λ' = timeDeriv L (flowLambda L)` of the
coupling and `B = √V/G`. Proof: `g`, `v`, `λ'`, `B` are `timeDeriv`s, i.e. `derivWithin` of `log G`,
`log V`, `λ` over `derivWithin (flowTime L)`, and `flowB = √V/G` involves `G` and `V`. Then `G =
χ'/χ²`, `V = ζ/χ²`, `ζ = m₂/χ`, `S = ξ²/χ`, `ξ² = s₂/χ` are quotients of analytic functions with
positive denominators, `log ∘ G`, `log ∘ V` are analytic, `derivWithin (flowTime L) (Ici 0) b = G χ
> 0`, so each `timeDeriv` is a quotient of a continuous derivative by a positive continuous
function. The positivity facts used are: `G > 0` is `flowG_pos`; `χ > 0` is `chiReal_pos` and `χ ≥
1` is `one_le_chiReal`; `ζ ≥ 1` is `one_le_zetaReal`; `V > 0` is `flowV_pos`; `S > 0` is
`flowS_pos`; `λ > 0` is `flowLambda_pos` (which needs `hL` and `0 < β`). The paper refers to this as
the continuity of the subcritical moments. -/
theorem flowRates_continuousOn {L : ℕ} (hL : 1 ≤ L) :
    let W : Set ℝ := {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L}
    ContinuousOn (gRate L) W ∧ ContinuousOn (vRate L) W ∧
      ContinuousOn (timeDeriv L (flowLambda L)) W ∧ ContinuousOn (flowB L) W := by
  have hG := Auxiliary929.analytic_flowG L
  have hV := Auxiliary929.analytic_flowV L
  have hGpos : ∀ b ∈ Auxiliary929.subcriticalWindow L, 0 < flowG L b :=
    fun _ hb => Auxiliary929.flowG_pos_real hL hb
  exact ⟨Auxiliary929.continuousOn_timeDeriv hL (hG.log hGpos),
    Auxiliary929.continuousOn_timeDeriv hL (hV.log (fun _ hb => flowV_pos hb.2)),
    Auxiliary929.continuousOn_timeDeriv hL (Auxiliary929.analytic_flowLambda hL),
    hV.continuousOn.sqrt.div hG.continuousOn (fun b hb => (hGpos b hb).ne')⟩

end Common.ParametricScore
end Z6
