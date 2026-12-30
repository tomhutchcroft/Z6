module

public import Mathlib
public import Z6.Proofs.SmallClosingClusterShells
public import Z6.Proofs.DoubleMarkCycleSwitching
public import Z6.Proofs.PivotalTruncatedExponentialBoundAlt
public import Z6.Assembly.JoiningPairMomentsAndPowerTails
public import Z6.Assembly.ResolvedTwoContactMassAndMarginal
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Foundations.ClusterConditioning
public import Z6.Assembly.MomentGenerator

/-! # Assembly of the small closing cluster shells -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The first moment resolves one selecting bond under the pair law.
The Hölder exponent p₀ is at least one. The shell is measured after removing the uniform mark from
the closing cluster. -/
theorem small_closing_cluster_shells (r : ℕ) (hr : 6 ≤ r) (he : Even r)
    (q : ℝ) (hq : 0 ≤ q) (γ' p₀ : ℝ) (hγ' : 0 < γ') (hp : 8 / γ' ≤ p₀)
    (hp₁ : 1 ≤ p₀)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let contacts := fun
                (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                  (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                    (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                      f ω A C v w (fun j => x j) (fun j => y j)) /
                ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        let nχ := flowG L β * chiReal L β /
              (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
        let lam := flowLambda L β
        let B := flowB L β
        let G := flowG L β
        let shell := fun h : ℝ =>
          contacts (fun ω A H _ _ _ y =>
            let Z := normalizedVolume L β H
            if h / 2 < Z ∧ Z ≤ h then
              ((pivotalDist ω (y 0) (y 1)).choose (r - 2) : ℝ≥0∞) *
                ENNReal.ofReal (normalizedVolume L β A / Z) else 0) /
              ENNReal.ofReal (lam * nχ ^ (r - 2))
        (∀ h > (0 : ℝ),
          rootBracket L β (fun ω A =>
            ∑' H : {H : Set (Fin 6 → ℤ) // H ∈ clusters ω ∧ H ≠ A},
              if normalizedVolume L β H ≤ h then
                (A.encard : ℝ≥0∞) * ∑' (x : A) (y : H.val) (v : H.val),
                  ENNReal.ofReal (interaction L (y.val - x.val) *
                    ((pivotalDist ω y v : ℝ) / nχ) ^ q) else 0) /
              ENNReal.ofReal (G * chiReal L β ^ 2) ≤ ENNReal.ofReal (C * G⁻¹ * (B * Real.sqrt h) ^ q)
          ∧ shell h ≤ ENNReal.ofReal (C * lam ^ (-1 / p₀) * (B * G ^ (-1 / 4 : ℝ)) ^ (1 / p₀) *
              B ^ (r - 2) * h ^ (((r : ℝ) - 4) / 2))) ∧
        (∑' j : ℕ, shell ((2 : ℝ) ^ (-(j : ℤ)) * lam ^ γ')) ≤
          ENNReal.ofReal (C * lam ^ (γ' / 5)) := by

  exact small_closing_cluster_shells_of_inputs
    (fun L hL β hβ₀ hβ r inst hr g => Z6.double_mark_cycle_switching L hL β hβ₀ hβ r hr g)
    Z6.pivotal_truncated_exponential_bound
    Z6.joining_pair_moments_and_power_tails
    Z6.resolved_two_contact_mass_and_marginal
    Z6.stopped_scale_window
    (fun L β A x E hE => Z6.cluster_conditioning_indep L β A x hE)
    (fun L hL β hβ => Z6.moment_generator hL hβ)
    r hr he q hq γ' p₀ hγ' hp hp₁ δ M c₀ K K' hc₀ hc₁

end Z6
