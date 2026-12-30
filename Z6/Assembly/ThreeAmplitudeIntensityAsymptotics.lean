module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.TwoPoint
import Z6.Assembly.CriticalDistanceIntegralInLogTime
import Z6.Assembly.ThreePositiveLogTimeAmplitudes
import Z6.Proofs.CriticalDistanceAndLogTimeAsymptotics
import Z6.Proofs.ThreeAmplitudeIntensityAsymptotics

/-! # `three_amplitude_intensity_asymptotics` -/

public section

namespace Z6

open Filter MeasureTheory UnitAddTorus Asymptotics
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace
open Z6.TreeWitnesses (Site)

theorem three_amplitude_intensity_asymptotics :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
        let F := 𝓝[<] βc
        let ε (β : ℝ≥0) := (βc : ℝ) - (β : ℝ)
        (∀ᶠ β : ℝ≥0 in F, DifferentiableAt ℝ (chiReal L) (β : ℝ)) ∧
        Tendsto (fun β : ℝ≥0 => flowTime L β) F atTop ∧
        (fun β : ℝ≥0 => flowG L β) ~[F]
          (fun β => cG * flowTime L β ^ (-(2 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowV L β) ~[F]
          (fun β => cV * flowTime L β ^ (-(4 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowS L β) ~[F]
          (fun β => cS * flowTime L β ^ (-(1 / 21) : ℝ)) ∧
        (fun β : ℝ≥0 => chiReal L β) ~[F]
          (fun β => |Real.log (ε β)| ^ (2 / 7 : ℝ) / (cG * ε β)) ∧
        (fun β : ℝ≥0 => zetaReal L β) ~[F] (fun β => cV / (cG ^ 2 * (ε β) ^ 2)) ∧
        (fun β : ℝ≥0 => corrLength L β) ~[F]
          (fun β => Real.sqrt (cS / cG) * (ε β) ^ (-(1 / 2) : ℝ) *
            |Real.log (ε β)| ^ (5 / 42 : ℝ)) := by
  exact
    have h_critical_distance_integral_in_log_time := @Z6.critical_distance_integral_in_log_time
    have h_three_positive_log_time_amplitudes := @Z6.three_positive_log_time_amplitudes
    have h_critical_distance_and_log_time_asymptotics := @Z6.critical_distance_and_log_time_asymptotics_of_inputs
        (@h_critical_distance_integral_in_log_time) (@h_three_positive_log_time_amplitudes)
    @Z6.three_amplitude_intensity_asymptotics_of_inputs
        (@h_critical_distance_and_log_time_asymptotics) (@h_three_positive_log_time_amplitudes)

end Z6
