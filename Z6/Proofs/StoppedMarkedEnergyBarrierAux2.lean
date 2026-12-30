module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.TwoPoint
public import Z6.Proofs.StoppedMarkedEnergyBarrierAux

/-!
# C¹ surrogate profile for the stopped marked-energy barrier

Localizes the cutoff profile `η (x / λ(b)^(-3/20))^2` near one intensity `β` to a globally C¹
profile on `ℝ × ℝ`, using the real-analyticity of `flowLambda` below criticality.
-/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology ContDiff
open UnitAddTorus

namespace Z6
namespace StoppedMarkedEnergyBarrierAuxAlt

/-- A globally C¹ profile agreeing with the true cutoff profile near `β`. -/
theorem aux26_surrogate {L : ℕ} (hL : 1 ≤ L) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) {β : ℝ}
    (hβ0 : 0 < β) (hβc : ENNReal.ofReal β < criticalIntensity L) :
    ∃ (E : ℝ × ℝ → ℝ) (r : ℝ), ContDiff ℝ 1 E ∧ 0 < r ∧
      ∀ b ∈ Metric.ball β r, 0 < b ∧ ENNReal.ofReal b < criticalIntensity L ∧
        ∀ x : ℝ, E (x, b) = η (x / flowLambda L b ^ (-3 / 20 : ℝ)) ^ 2 := by
  have hU : IsOpen {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} :=
    isOpen_Ioi.inter (isOpen_lt ENNReal.continuous_ofReal continuous_const)
  have hmem : {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} ∈ 𝓝 β :=
    hU.mem_nhds ⟨hβ0, hβc⟩
  have hAn := aux26_analyticOnNhd_flowLambda hL β ⟨hβ0, hβc⟩
  have hev : ∀ᶠ b in 𝓝 β, (0 < b ∧ ENNReal.ofReal b < criticalIntensity L) ∧
      AnalyticAt ℝ (flowLambda L) b :=
    Filter.Eventually.and hmem hAn.eventually_analyticAt
  obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff_ball.mp hev
  let φ : ContDiffBump β := ⟨r / 4, r / 2, by positivity, by linarith⟩
  have hcd : ∀ b ∈ Metric.ball β r,
      ContDiffAt ℝ 1 (fun b => flowLambda L b ^ (3 / 20 : ℝ)) b := by
    intro b hb
    obtain ⟨⟨hb0, hbc⟩, han⟩ := hball b hb
    exact (han.contDiffAt).rpow_const_of_ne (flowLambda_pos hL hb0 hbc).ne'
  have hρ : ContDiff ℝ 1 (fun b => φ b * flowLambda L b ^ (3 / 20 : ℝ)) := by
    rw [contDiff_iff_contDiffAt]
    intro b
    by_cases hb : b ∈ Metric.ball β r
    · exact φ.contDiff.contDiffAt.mul (hcd b hb)
    · have hns : b ∉ tsupport φ := by
        rw [φ.tsupport_eq]
        intro h
        apply hb
        rw [Metric.mem_closedBall] at h
        rw [Metric.mem_ball]
        have : φ.rOut = r / 2 := rfl
        linarith
      have h0 : (φ : ℝ → ℝ) =ᶠ[𝓝 b] 0 := notMem_tsupport_iff_eventuallyEq.mp hns
      refine (contDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h0] with y hy
      simp [hy]
  refine ⟨fun p => η (p.1 * (φ p.2 * flowLambda L p.2 ^ (3 / 20 : ℝ))) ^ 2, r / 4, ?_, by positivity, ?_⟩
  · exact (hη.comp (contDiff_fst.mul (hρ.comp contDiff_snd))).pow 2
  · intro b hb
    have hb' : b ∈ Metric.ball β r := by
      rw [Metric.mem_ball] at hb ⊢
      linarith
    obtain ⟨⟨hb0, hbc⟩, -⟩ := hball b hb'
    refine ⟨hb0, hbc, fun x => ?_⟩
    have hφ : φ b = 1 := by
      apply φ.one_of_mem_closedBall
      rw [Metric.mem_closedBall]
      have : φ.rIn = r / 4 := rfl
      rw [Metric.mem_ball] at hb
      linarith
    have hpos := flowLambda_pos hL hb0 hbc
    have h1 : (-3 / 20 : ℝ) = -(3 / 20) := by norm_num
    simp only [hφ, one_mul, h1, Real.rpow_neg hpos.le, div_inv_eq_mul]

/-- The surrogate profile in the `ℝ≥0`-parametrized form used by the cutoff energy. -/
theorem aux26_surrogate_nnreal {L : ℕ} (hL : 1 ≤ L) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) {β : ℝ}
    (hβ0 : 0 < β) (hβc : ENNReal.ofReal β < criticalIntensity L) :
    ∃ (E : ℝ × ℝ → ℝ) (r : ℝ), ContDiff ℝ 1 E ∧ 0 < r ∧
      ∀ b ∈ Metric.ball β r, ∀ x : ℝ,
        E (x, b) = η (x / flowLambda L (b.toNNReal : ℝ) ^ (-3 / 20 : ℝ)) ^ 2 := by
  obtain ⟨E, r, hE, hr, h⟩ := aux26_surrogate hL hη hβ0 hβc
  refine ⟨E, r, hE, hr, fun b hb x => ?_⟩
  obtain ⟨hb0, -, hx⟩ := h b hb
  rw [hx x, Real.coe_toNNReal b hb0.le]

/-- A globally C¹ profile `E` whose frequency-intensity multiplier equals the true cutoff in a
neighbourhood of `β`, for every frequency `θ`. -/
theorem aux26_agree {L : ℕ} (hL : 1 ≤ L) {η : ℝ → ℝ} (hη : ContDiff ℝ 1 η) {β : ℝ}
    (hβ0 : 0 < β) (hβc : ENNReal.ofReal β < criticalIntensity L) :
    ∃ E : ℝ × ℝ → ℝ, ContDiff ℝ 1 E ∧
      ∀ᶠ b in 𝓝 β, ∀ θ : UnitAddTorus (Fin 6),
        E (torusFreqNorm θ * corrLength L b.toNNReal, b) =
          η (torusFreqNorm θ * corrLength L b.toNNReal /
            flowLambda L (b.toNNReal : ℝ) ^ (-3 / 20 : ℝ)) ^ 2 := by
  obtain ⟨E, r, hE, hr, h⟩ := aux26_surrogate_nnreal hL hη hβ0 hβc
  exact ⟨E, hE, Filter.mem_of_superset (Metric.ball_mem_nhds β hr)
    (fun b hb θ => h b hb _)⟩

end StoppedMarkedEnergyBarrierAuxAlt
end Z6
