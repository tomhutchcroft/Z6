module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Evolution.ChiDivergence
import Z6.Evolution.FiniteVolumeTreeBound
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning
import Z6.Model.CriticalFinite

/-! # Three positive log-time amplitudes -/

public section

open Filter MeasureTheory UnitAddTorus Asymptotics
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace

namespace Z6

namespace Auxiliary742

/-- The time tends to infinity along the subcritical filter. -/
theorem tendsto_flowTime {L : ℕ} (hL : 1 ≤ L) {βc : ℝ≥0} (hcrit : criticalIntensity L = βc) :
    Tendsto (fun β : ℝ≥0 => flowTime L β) (𝓝[<] βc) atTop := by
  have hdiv := (chi_divergence_of_inputs
    (finite_volume_tree_bound_of_inputs
      (fun (Λ : Type) _ _ J hJ f _ hb => merger_generator_deriv J hJ f hb)
      (fun L b A x _ hE => cluster_conditioning_indep L b A x hE)) hL).2.2
  rw [hcrit, ENNReal.coe_toReal] at hdiv
  have hcoe : Tendsto (fun β : ℝ≥0 => (β : ℝ)) (𝓝[<] βc) (𝓝[<] (βc : ℝ)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((NNReal.continuous_coe.tendsto βc).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with b hb
    exact NNReal.coe_lt_coe.2 hb
  exact Real.tendsto_log_atTop.comp (hdiv.comp hcoe)

/-- Differentiability of the susceptibility from that of the time. -/
theorem differentiableAt_chi {L : ℕ} {β : ℝ} (hβ : 0 < β)
    (hsub : ENNReal.ofReal β < criticalIntensity L)
    (hd : DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β) :
    DifferentiableAt ℝ (chiReal L) β := by
  have hd' : DifferentiableAt ℝ (flowTime L) β := hd.differentiableAt (Ici_mem_nhds hβ)
  have hopen : IsOpen {x : ℝ | ENNReal.ofReal x < criticalIntensity L} :=
    isOpen_Iio.preimage ENNReal.continuous_ofReal
  have heq : (fun x => Real.exp (flowTime L x)) =ᶠ[𝓝 β] chiReal L := by
    filter_upwards [hopen.mem_nhds hsub] with x hx
    exact exp_flowTime hx
  exact (heq.differentiableAt_iff).1 hd'.exp

end Auxiliary742

theorem three_positive_log_time_amplitudes_of_inputs
    (_h_corrected_log_amplitude_coordinates_converge :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      let F := 𝓝[<] βc
      let ell (b : ℝ) := F18.weightedTimeIntegral L (entryS0 L) (flowTime L b) (fun _ => 1)
      (∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
          volume (β₀ : ℝ) (βt : ℝ)) ∧
      ∃ aG aV aS : ℝ, 0 < aG ∧ 0 < aV ∧ 0 < aS ∧
        Tendsto (fun β : ℝ≥0 => Real.log (flowG L β) + 3 * ell β) F (𝓝 (Real.log aG)) ∧
        Tendsto (fun β : ℝ≥0 => Real.log (flowV L β) + vRate L β + 6 * ell β) F (𝓝 (Real.log aV)) ∧
        Tendsto (fun β : ℝ≥0 => Real.log (flowS L β) + uRate L β + ell β / 2) F (𝓝 (Real.log aS)) ∧
        Tendsto (fun β : ℝ≥0 => flowG L β * Real.exp (3 * ell β)) F (𝓝 aG) ∧
        Tendsto (fun β : ℝ≥0 => flowV L β * Real.exp (6 * ell β)) F (𝓝 aV) ∧
        Tendsto (fun β : ℝ≥0 => flowS L β * Real.exp (ell β / 2)) F (𝓝 aS))
    (h_spatial_scalar_amplitude_coupling_asymptotics :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      let F := 𝓝[<] βc
      let ell (b : ℝ) := F18.weightedTimeIntegral L (entryS0 L) (flowTime L b) (fun _ => 1)
      (∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
          volume (β₀ : ℝ) (βt : ℝ)) ∧
      ∃ aG aV aS : ℝ, 0 < aG ∧ 0 < aV ∧ 0 < aS ∧
        Tendsto (fun β : ℝ≥0 => flowG L β * Real.exp (3 * ell β)) F (𝓝 aG) ∧
        Tendsto (fun β : ℝ≥0 => flowV L β * Real.exp (6 * ell β)) F (𝓝 aV) ∧
        Tendsto (fun β : ℝ≥0 => flowS L β * Real.exp (ell β / 2)) F (𝓝 aS) ∧
        let K := continuumC4 * (aV ^ 2 / aS ^ 3)
        let H (b : ℝ) := Real.exp ((21 / 2 : ℝ) * ell b)
        let scale := (21 / 2 : ℝ) * K
        let cG := aG * scale ^ (-(2 / 7) : ℝ)
        let cV := aV * scale ^ (-(4 / 7) : ℝ)
        let cS := aS * scale ^ (-(1 / 21) : ℝ)
        0 < K ∧ 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
        Tendsto (fun β : ℝ≥0 => flowLambda L β * H β) F (𝓝 K) ∧
        (∀ᶠ β : ℝ≥0 in F,
          DifferentiableWithinAt ℝ H (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          0 < derivWithin (flowTime L) (Set.Ici 0) β) ∧
        Tendsto (fun β : ℝ≥0 => timeDeriv L H β) F (𝓝 scale) ∧
        (fun β : ℝ≥0 => H β) ~[F] (fun β => scale * flowTime L β) ∧
        Tendsto (fun β : ℝ≥0 => flowTime L β * flowLambda L β) F (𝓝 (2 / 21)) ∧
        (fun β : ℝ≥0 => flowG L β) ~[F]
          (fun β => cG * flowTime L β ^ (-(2 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowV L β) ~[F]
          (fun β => cV * flowTime L β ^ (-(4 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowS L β) ~[F]
          (fun β => cS * flowTime L β ^ (-(1 / 21) : ℝ)) ∧
        (fun β : ℝ≥0 => flowLambda L β) ~[F] (fun β => 2 / (21 * flowTime L β)) ∧
        continuumC4 * (cV ^ 2 / cS ^ 3) = 2 / 21) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
        let F := 𝓝[<] βc
        (∀ᶠ β : ℝ≥0 in F, DifferentiableAt ℝ (chiReal L) (β : ℝ)) ∧
        Tendsto (fun β : ℝ≥0 => flowTime L β) F atTop ∧
        (fun β : ℝ≥0 => flowG L β) ~[F]
          (fun β => cG * flowTime L β ^ (-(2 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowV L β) ~[F]
          (fun β => cV * flowTime L β ^ (-(4 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowS L β) ~[F]
          (fun β => cS * flowTime L β ^ (-(1 / 21) : ℝ)) ∧
        (fun β : ℝ≥0 => flowLambda L β) ~[F] (fun β => 2 / (21 * flowTime L β)) ∧
        continuumC4 * (cV ^ 2 / cS ^ 3) = 2 / 21 := by
  obtain ⟨L₀, hL₀, h⟩ := h_spatial_scalar_amplitude_coupling_asymptotics
  refine ⟨L₀, hL₀, fun L hL => ?_⟩
  obtain ⟨βc, hcrit, hc, _, aG, aV, aS, _, _, _, _, _, _, _, hcG, hcV, hcS, _, hev, _, _, _,
    hG, hV, hS, hlam, hid⟩ := h L hL
  refine ⟨βc, hcrit, hc, _, _, _, hcG, hcV, hcS, ?_, ?_, hG, hV, hS, hlam, hid⟩
  · have hmem : Set.Ioo (0 : ℝ≥0) βc ∈ 𝓝[<] βc := Ioo_mem_nhdsLT hc
    filter_upwards [hev, hmem] with β hb hβ
    refine Auxiliary742.differentiableAt_chi (NNReal.coe_pos.2 hβ.1) ?_ hb.2.1
    rw [ENNReal.ofReal_coe_nnreal, hcrit]
    exact_mod_cast hβ.2
  · exact Auxiliary742.tendsto_flowTime (hL₀.trans hL) hcrit

end Z6
