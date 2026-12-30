module

public import Mathlib
public import Z6.Spatial.SpatialMomentsBadEventMixed
public import Z6.Assembly.SpatialMomentsBadEventProb
public import Z6.Assembly.SpatialSeedBound
public import Z6.Assembly.SpatialReroot
public import Z6.Assembly.CrudeSpatialMomentBound
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.SpatialMomentsStoppingSetup
public import Z6.Assembly.CrudeSpatialWindowTransport

/-! # Assembly of the mixed terms on the bad event -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- **Mixed terms on the bad event.** Under SH, for `N ≥ 12` and every `H ≥ 1` there is `C_H`: at
`t` in the stopped history before the stop (`M_(2N)(t) ≤ H ξ(t)^(2N)`), `d = λ(t)`, `s = t - 2
log(1/d)`, `G = G(s)`, the mixed terms of eq:even-power on the complement of `{h_2(A), h_2(B) ≤ 2}`
satisfy `∑_(j=1)^(N-1) 𝔼_(p,s)[H_(2j)(A) H_(2N-2j)(B); bad] ≤ C_H d^(3/5) G⁻² ξ(t)^(2N) + C_H d
ξ(t)^(2N)` (which is `o(ξ(t)^(2N))`). -/
theorem spatial_moments_bad_event_mixed (N : ℕ) (hN : 12 ≤ N)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∀ H : ℝ, 1 ≤ H → ∃ CH : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      twoPointMoment L βt (2 * N) ≤ H * corrLength L βt ^ (2 * N) →
        ∑ j ∈ Finset.Icc 1 (N - 1),
          (rootBracket L βs (fun ω A =>
              ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
                (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                  finLift (fun A' : Finset (Fin 6 → ℤ) => finLift (fun B' : Finset (Fin 6 → ℤ) =>
                    if ¬(seedRadialMoment L βs βt 2 A' ≤ 2 ∧ seedRadialMoment L βs βt 2 B' ≤ 2) then
                seedSpatialMoment L βs βt (2 * j) A' * seedSpatialMoment L βs βt (2 * N - 2 * j) B' else 0) (B : Set (Fin 6 → ℤ))) A) /
            ENNReal.ofReal (flowG L βs * chiReal L βs ^ 2)) ≤
          ENNReal.ofReal (CH * flowLambda L βt ^ (3 / 5 : ℝ) * corrLength L βt ^ (2 * N) / flowG L βs ^ 2 +
            CH * flowLambda L βt * corrLength L βt ^ (2 * N)) := by
  exact spatial_moments_bad_event_mixed_of_inputs
    Z6.spatial_moments_bad_event_prob Z6.spatial_seed_bound
    (fun L βs βt hst hβ p => Z6.spatial_reroot hst hβ p)
    Z6.crude_spatial_moment_bound Z6.stopped_scale_window
    (fun L β hβ N hN H hH hY => Z6.spatial_moments_stopping_setup hβ hN hH hY)
    Z6.crude_spatial_window_transport N hN δ M c₀ K K' hc₀ hc₀1

end Z6
