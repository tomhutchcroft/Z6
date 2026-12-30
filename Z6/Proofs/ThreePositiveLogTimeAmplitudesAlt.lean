module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Proofs.ThreePositiveLogTimeAmplitudes

/-! # Three positive log-time amplitudes -/

public section

open Filter MeasureTheory UnitAddTorus Asymptotics
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace

namespace Z6

theorem three_positive_log_time_amplitudes_of_inputs_v2
    (h_corrected_log_amplitude_coordinates_converge :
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
  exact three_positive_log_time_amplitudes_of_inputs
    h_corrected_log_amplitude_coordinates_converge
    h_spatial_scalar_amplitude_coupling_asymptotics

end Z6
