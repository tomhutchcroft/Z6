module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Assembly.ChiBijection
import Z6.Proofs.EntryStoppedDriftDecayAndStopImprovementAux
import Z6.Proofs.EntryStoppedForcingBeforeVarianceTransientAux
import all Z6.Proofs.EntryStoppedForcingBeforeVarianceTransient
import Z6.Proofs.EntryCalibratedScalarSlopesAux
import Z6.Proofs.EntryDyadicPositivePiecesAux

/-!
# Drift closure on the stopped interval
First obtain an absolute square bound on the given history. Use the dyadic estimates at that fixed
threshold for the two weighted loops, then restart the damped scalar comparison after the variance
transient.
-/

public section

open Classical
open Filter MeasureTheory UnitAddTorus
open MeasureTheory Filter Set UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set
open scoped DiscreteConvolution NNReal ENNReal Topology
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
open Auxiliary1332

private theorem Auxiliary1332.cutoff {P : ℕ → Prop} (h : ∀ᶠ L in atTop, 1 ≤ L ∧ P L) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → P L := by
  obtain ⟨L₀,hL₀⟩ := eventually_atTop.1 h
  exact ⟨L₀,(hL₀ L₀ le_rfl).1,fun L hL => (hL₀ L hL).2⟩

set_option linter.unusedVariables false in
/-- The integrals in flow time are pullbacks with the Jacobian Gχ. The uniform integral bound is for
absolute drifts, and the two improvements hold up to the current stopped endpoint. -/
theorem entry_stopped_drift_decay_and_stop_improvement_of_inputs
    (h_entry_stopped_forcing_before_variance_transient :
        ∃ εmax : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧
        ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
          let te := flowTime L βe
          let J := fun z => ENNReal.ofReal (interaction L z)
          let K4 := fun β : ℝ≥0 =>
            let τ := twoPoint L β
            let τ2 := τ ⋆ᵣ₊ τ
            J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
          let stop₁ := fun β : ℝ≥0 =>
            |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
          let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
          let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
          let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
            stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
          ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
          (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
            te ≤ flowTime L b → flowTime L b ≤ T → good b) →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
          flowTime L β ≤ T →
          let j := entryJ L
          let R := entryR L
          (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cstar * j ^ 2 * R ^ 2) →
          eta2 L β ≤ ENNReal.ofReal (Cstar * j ^ 2 * R ^ 4) →
          let χ := chiReal L β
          let G := flowG L β
          let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
          let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
          let FV := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - 2 / 3 * vRate L β ^ 2
          let FS := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
            (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
          volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
          0 < G ∧ 0 < χ ∧ 0 < m₂ β ∧ 0 < s₂ β ∧
          (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
          (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
          DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
          |gRate L β| ≤ C * j ∧ |FV| + |FS| ≤ C * j * R)
    (h_v_flow : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L),
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (vRate L) (Set.Ici 0) β ∧
        timeDeriv L (vRate L) β + (1 + gRate L β + vRate L β / 3) * vRate L β =
          (derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
                (flowG L β ^ 2 * chiReal L β ^ 2 * m₂ β) - 12 - 6 * vRate L β -
              2 / 3 * vRate L β ^ 2) - 3 * gRate L β)
    (h_u_flow : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L),
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (uRate L) (Set.Ici 0) β ∧
        timeDeriv L (uRate L) β + (1 + gRate L β + uRate L β) * uRate L β =
          (derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
                (flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β) - 6 - 4 * uRate L β) -
            2 * gRate L β)
    (h_entry_initial_walk_comparison :
        ∃ C c radius : ℝ, 1 ≤ C ∧ 0 < c ∧ 0 < radius ∧
        let βe (L : ℕ) := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        (∀ L : ℕ, 1 ≤ L →
          let J := fun z => ENNReal.ofReal (interaction L z)
          let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
          let Jpow (n : ℕ) := ((fun f => J ⋆ᵣ₊ f)^[n]) atom
          let Jhat (θ : UnitAddTorus (Fin 6)) := ∑' z, (interaction L z : ℂ) * mFourier z θ
          let d θ := 1 - (Jhat θ).re
          (∀ n : ℕ, 1 ≤ n → (⨆ z, Jpow n z) ≤
            ENNReal.ofReal (C * entryJ L / (n : ℝ) ^ 3)) ∧
          Integrable (fun θ => ‖Jhat θ‖) volume ∧
          (∫ θ, ‖Jhat θ‖) ≤ C * entryJ L * entryR L ^ 6 ∧
          (∀ θ, torusFreqNorm θ ≤ radius / L →
            c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ d θ ∧
            d θ ≤ C * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) ∧
          (∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ d θ) ∧
          (∀ β : ℝ≥0, β ≤ βe L →
            let χ := chiReal L β
            let τ := twoPoint L β
            let τ2 := τ ⋆ᵣ₊ τ
            (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
            DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
            C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
            1 - flowG L β ≤ C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹)) ∧
            (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
            twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2) ∧
          0 < entryQJ L ∧ 0 < flowG L (βe L) ∧ 0 < flowV L (βe L) ∧ 0 < flowS L (βe L) ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe L) ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe L) ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe L)) ∧
        Tendsto (fun L : ℕ => flowG L (βe L)) atTop (𝓝 1) ∧
        Tendsto (fun L : ℕ => flowV L (βe L)) atTop (𝓝 1) ∧
        Tendsto (fun L : ℕ => flowS L (βe L) / entryQJ L) atTop (𝓝 1) ∧
        Tendsto (fun L : ℕ => |vRate L (βe L)| + |uRate L (βe L)|) atTop (𝓝 0))
    (h_entry_stopped_variance_bounds_before_and_after_transient :
        ∃ εmax C : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧
        ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
        ∃ Cearly K : ℝ, 0 < Cearly ∧ 0 < K ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
        ∀ L : ℕ, L₀ ≤ L →
          let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
          let te := flowTime L βe
          let J := fun z => ENNReal.ofReal (interaction L z)
          let K4 := fun β : ℝ≥0 =>
            let τ := twoPoint L β
            let τ2 := τ ⋆ᵣ₊ τ
            J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
          let stop₁ := fun β : ℝ≥0 =>
            |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
          let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
          let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
          let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
            stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
          ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
          (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
            te ≤ flowTime L b → flowTime L b ≤ T → good b) →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
          flowTime L β ≤ T →
          let j := entryJ L
          let R := entryR L
          let τ := twoPoint L β
          let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))) z
          let A := ⨆ θ, markVariance L β θ
          H ≤ ENNReal.ofReal (Cearly * j * (1 + flowTime L β)) ∧
          A ≤ ENNReal.ofReal (Cearly * j ^ 2 * R ^ 2) ∧
          eta2 L β ≤ ENNReal.ofReal (Cearly * j ^ 2 * R ^ 4) ∧
          (te + K * R ≤ flowTime L β →
            A + eta1 L β ≤ ENNReal.ofReal (C * j ^ 2) ∧
            eta2 L β ≤ ENNReal.ofReal (C * j ^ 2 * R ^ 2)))
    (h_entry_coarse_early_forcing : ∀ (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀),
        ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          let J := fun z => ENNReal.ofReal (interaction L z)
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          let τ3 := τ ⋆ᵣ₊ τ2
          let K2 := J ⋆ᵣ₊ τ2
          let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
          let χ := chiReal L β
          let G := flowG L β
          let ξ2 := xiSqReal L β
          c₀ ≤ G → c₀ ≤ flowV L β →
          c₀ * entryQJ L * χ ≤ ξ2 → ξ2 ≤ C₀ * entryQJ L * χ →
          (⨆ z, K4 z) ≤ ENNReal.ofReal (C₀ * entryJ L * χ) →
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * K2 z ^ 2) ≤
            ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z * ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z) ≤
            ENNReal.ofReal (C₀ * entryJ L * entryQJ L * χ ^ 2) →
          1 / 2 ≤ G →
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) →
          twoPointMoment L β 4 ≤ C₀ * corrLength L β ^ 4 →
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * sigmaLaw L β z) →
          sigmaMoment L β 4 ≤ C₀ * corrLength L β ^ 4 →
          eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * entryJ L ^ 2) →
          eta2 L β ≤ ENNReal.ofReal (C₀ * entryJ L ^ 2 * (Real.log (1 / entryJ L)) ^ 2) →
          let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
          let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
          let FV := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
            (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - 2 / 3 * vRate L β ^ 2
          let FS := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
            (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
          0 < ξ2 ∧ volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
          0 < m₂ β ∧ 0 < s₂ β ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
          (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
          (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
          DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
          DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
          |gRate L β| + |FV| + |FS| ≤ C * entryJ L)
    (h_entry_coarse_bootstrap_setup :
        ∃ εmax Cg Cmin : ℝ, 0 < εmax ∧ εmax ≤ 1 / 2 ∧ 0 < Cg ∧ 0 < Cmin ∧
        ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ εmax →
        ∀ Cstar : ℝ, Cmin ≤ Cstar →
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
          let te := flowTime L βe
          let J := fun z => ENNReal.ofReal (interaction L z)
          let K4 := fun β : ℝ≥0 =>
            let τ := twoPoint L β
            let τ2 := τ ⋆ᵣ₊ τ
            J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
          let stop₁ := fun β : ℝ≥0 =>
            |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
          let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
          let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
          let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
            stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
          let exits : Set ℝ := { t | te ≤ t ∧ t ≤ entryS0 L ∧
            ∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = t ∧ ¬ good β }
          let T := sInf (insert (entryS0 L) exits)
          (βe : ℝ≥0∞) < criticalIntensity L ∧ 0 < te ∧ te < T ∧ T ≤ entryS0 L ∧
          0 < entryQJ L ∧ 0 < flowG L βe ∧ 0 < flowV L βe ∧ 0 < flowS L βe ∧
          stop₁ βe < ε₀ ∧ stop₂ βe < ε₀ ∧
          stop₃ βe < ENNReal.ofReal (Cstar * entryJ L * chiReal L βe) ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe : ℝ) ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) (βe : ℝ) ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe : ℝ) ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe : ℝ) ∧
          |gRate L βe| ≤ Cg * entryJ L ∧
          (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            te ≤ flowTime L β → flowTime L β ≤ T → good β))
    (h_entry_stopped_volume_and_spatial_moments :
        ∃ εmax C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧ 0 < c ∧
        ∀ m k : ℕ, ∃ Cmk > (0 : ℝ),
        ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
          let te := flowTime L βe
          let J := fun z => ENNReal.ofReal (interaction L z)
          let K4 := fun β : ℝ≥0 =>
            let τ := twoPoint L β
            let τ2 := τ ⋆ᵣ₊ τ
            J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
          let stop₁ := fun β : ℝ≥0 =>
            |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
          let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
          let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
          let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
            stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
          ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
          (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
            te ≤ flowTime L b → flowTime L b ≤ T → good b) →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
          flowTime L β ≤ T →
          let j := entryJ L
          let scale := entryQJ L * chiReal L β
          let μ := normalizedTwoPoint L β
          let Z := normalizedVolume L β
          let N4 (b : ℝ) := twoPointMoment L b.toNNReal 4 / (entryQJ L * chiReal L b) ^ 2
          let U (i : Fin 6) (n : ℕ) (b : ℝ) :=
            (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * normalizedTwoPoint L b.toNNReal z) /
              ((2 * n).factorial * (entryQJ L * chiReal L b) ^ n)
          let Ji (i : Fin 6) (n : ℕ) :=
            (∑' z, ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) /
              ((2 * n).factorial * scale ^ n)
          let spatial := finLift fun A : Finset (Fin 6 → ℤ) =>
            ((A.card : ℝ) ^ 2 * corrLength L β ^ (2 * m))⁻¹ *
              ∑ x ∈ A, ∑ y ∈ A, ‖latticeEuclid (x - y)‖ ^ (2 * m)
          0 < j ∧ 0 < scale ∧ 0 < zetaReal L β ∧ 0 < corrLength L β ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * μ z) ∧
          twoPointMoment L β 4 ≤ C * scale ^ 2 ∧
          DifferentiableWithinAt ℝ N4 (Set.Ici 0) β ∧
          timeDeriv L N4 β + (3 - 2 / flowG L β) * N4 β ≤ C ∧
          (∀ i : Fin 6,
            Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * m) * μ z) ∧
            U i m β ≤ Cmk ∧
            (1 ≤ m →
              U i m 0 = 0 ∧
              (∀ n ≤ m, Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * μ z) ∧
                Summable (fun z => ((z i : ℤ) : ℝ) ^ (2 * n) * interaction L z) ∧ Ji i n ≤ C ^ n) ∧
              DifferentiableWithinAt ℝ (U i m) (Set.Ici 0) β ∧
              timeDeriv L (U i m) β + ((m : ℝ) + 1 - 2 / flowG L β) * U i m β ≤
                (flowG L β)⁻¹ * ∑ h ∈ Finset.range m, ∑ l ∈ Finset.range m,
                  if h + l ≤ m then Ji i (m - h - l) * U i h β * U i l β else 0)) ∧
          (∑' z, ENNReal.ofReal (Real.exp (c * ‖latticeEuclid z‖ / Real.sqrt scale) * μ z)) ≤
            ENNReal.ofReal C ∧
          volumeBiased L β (fun A => ENNReal.ofReal (Real.exp (c * Z A))) ≤ ENNReal.ofReal C ∧
          (1 ≤ k → volumeMoment L β k < ⊤ ∧
            (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmk) ∧
          volumeBiased L β (fun A => ENNReal.ofReal (Z A ^ k * spatial A)) ≤ ENNReal.ofReal Cmk)
    (h_entry_stopped_dyadic_history_and_kernel_bounds :
        ∃ εmax C₀ : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C₀ ∧
        ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
        ∃ C > (0 : ℝ),
        ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 1 ≤ Cstar →
        ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
          let te := flowTime L βe
          let J := fun z => ENNReal.ofReal (interaction L z)
          let K4 := fun β : ℝ≥0 =>
            let τ := twoPoint L β
            let τ2 := τ ⋆ᵣ₊ τ
            J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
          let stop₁ := fun β : ℝ≥0 =>
            |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
          let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
          let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
          let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
            stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
          ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
          (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
            te ≤ flowTime L b → flowTime L b ≤ T → good b) →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → 1 ≤ chiReal L β → flowTime L β ≤ T →
          let τ := twoPoint L β
          let χ := chiReal L β
          let j := entryJ L
          let qJ := entryQJ L
          let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
          let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
            | 0 => atom
            | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
          (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
            1 ≤ chiReal L γ → chiReal L γ ≤ χ →
            1 / 2 ≤ flowG L γ ∧
            Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
            twoPointMoment L γ 4 ≤ C₀ * (qJ * chiReal L γ) ^ 2 ∧
            stop₃ γ ≤ ENNReal.ofReal (C₀ * Cstar * j * chiReal L γ)) ∧
          (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
            (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
              (if a = 0 then atom z else 0) + ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
            ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
              let Y := (2 : ℝ) ^ n
              (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * Y ^ r) ∧
              (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * j * Y ^ r / Y ^ 3) ∧
              ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
                (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
                  ENNReal.ofReal (C * Cstar * Y ^ r * (qJ * Y) ^ m')) ∧
          (3 < r + s + m →
            (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
              (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
                ENNReal.ofReal (C * Cstar ^ 2 * j * qJ ^ m * χ ^ (r + s + m - 3))) ∧
          (let K1 := J ⋆ᵣ₊ τ
           let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
           let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
           (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (C₀ * Cstar * j) ∧
           (⨆ z, K3 z) ≤ ENNReal.ofReal (C₀ * Cstar * j * (1 + flowTime L β)) ∧
           (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal (C₀ * Cstar * (j * χ) ^ (3 / 4 : ℝ)) ∧
           (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ) ∧
           (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ ^ 2) ∧
           0 ≤ 1 - flowG L β ∧ ENNReal.ofReal (1 - flowG L β) ≤ K3 0))
    (h_entry_initial_spatial_scale :
        ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
          let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
          ∀ β : ℝ≥0, β ≤ βe →
            let t := flowTime L β
            let χ := chiReal L β
            let q := entryQJ L
            (β : ℝ≥0∞) < criticalIntensity L ∧ 0 < flowG L β ∧
            DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
            DifferentiableWithinAt ℝ (flowS L) (Set.Ici 0) β ∧
            |timeDeriv L (flowS L) β - q / (flowG L β * χ)| ≤ C * entryJ L * q * (1 + t) ∧
            |flowS L β - q * β| ≤ C * entryJ L * q * (1 + t) ^ 2 ∧
            (1 / 2 ≤ (β : ℝ) →
              0 < flowS L β ∧
              DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
              |uRate L β| ≤ C * (χ⁻¹ + entryJ L * (1 + t))))
    (h_entry_initial_volume_drift :
        let βe (L : ℕ) := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let majorant (L : ℕ) :=
          let J := fun z => ENNReal.ofReal (interaction L z)
          let τ := twoPoint L (βe L)
          let τ2 := τ ⋆ᵣ₊ τ
          (⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z) +
            (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) / susceptibility L (βe L)
        (∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L →
          (βe L : ℝ≥0∞) < criticalIntensity L ∧ majorant L < ⊤ ∧
          0 < flowV L (βe L) ∧
          DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe L) ∧
          DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe L) ∧
          |vRate L (βe L)| ≤ C * (majorant L).toReal) ∧
        Tendsto (fun L : ℕ => (majorant L).toReal) atTop (𝓝 0))
    :
    ∃ εmax C c : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C ∧ 0 < c ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ Cearly K₁ K₂ : ℝ, 0 < Cearly ∧ 0 < K₁ ∧ K₁ < K₂ ∧
    ∀ tolerance > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
      flowTime L β ≤ T →
      let j := entryJ L
      let R := entryR L
      let drift (b : ℝ) := (|gRate L b| + |vRate L b| + |uRate L b|) * (flowG L b * chiReal L b)
      IntervalIntegrable drift volume (βe : ℝ) (β : ℝ) ∧
      (∫ b in (βe : ℝ)..(β : ℝ), drift b) ≤ tolerance ∧
      stop₁ β < ε₀ ∧ stop₂ β < ε₀ ∧
      |vRate L β| + |uRate L β| ≤
        C * Real.exp (-c * (flowTime L β - te)) * j ^ (1 / 100 : ℝ) + Cearly * j * R ∧
      (te + K₁ * R ≤ flowTime L β →
        let χ := chiReal L β
        let G := flowG L β
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        let FV := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - 2 / 3 * vRate L β ^ 2
        let FS := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
        volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
        0 < G ∧ 0 < χ ∧ 0 < m₂ β ∧ 0 < s₂ β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β| + |FV| + |FS| ≤ C * j) ∧
      (te + K₂ * R ≤ flowTime L β → stop₂ β ≤ C * j) := by
  obtain ⟨ep, hep, hep', prelim⟩ := h_entry_stopped_forcing_before_variance_transient
  obtain ⟨ev, Cv, hev, -, hCv, variance⟩ := h_entry_stopped_variance_bounds_before_and_after_transient
  obtain ⟨em, M, _, hem, -, hM, -, moments⟩ := h_entry_stopped_volume_and_spatial_moments
  obtain ⟨ed, Cd, hed, -, hCd, dyadic⟩ := h_entry_stopped_dyadic_history_and_kernel_bounds
  obtain ⟨eb, _, Cmin, heb, -, -, -, setup⟩ := h_entry_coarse_bootstrap_setup
  obtain ⟨W,c,radius,hW,hc,-,walk⟩ := h_entry_initial_walk_comparison
  obtain ⟨U,hU,spatial⟩ := h_entry_initial_spatial_scale
  obtain ⟨V,hV,volumeAt⟩ := h_entry_initial_volume_drift.1
  obtain ⟨I,hI,init⟩ := initial hU hV
  obtain ⟨S,hS,hsq⟩ := square hM (one_pos.trans_le hW) hc
  obtain ⟨_, -, moment⟩ := moments 1 1
  obtain ⟨N,hN,sigma⟩ := Auxiliary612.transient_moment_bounds M hM
  obtain ⟨Ca,hCa,dyA⟩ := dyadic 1 1 2 2 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  obtain ⟨Cb,hCb,dyB⟩ := dyadic 0 2 1 3 1 (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide)
  let A := max 1 S
  have hA : 1 ≤ A := le_max_left _ _
  have hA0 := one_pos.trans_le hA
  let F := 2 + A + Ca*A^2 + Cb*A^2 + 4*M + 4*N + 4*Cv
  have hF : 0 < F := by unfold F; positivity
  have hf : 2 ≤ F ∧ A ≤ F ∧ Ca*A^2 ≤ F ∧ Cb*A^2 ≤ F ∧ 4*M ≤ F ∧ 4*N ≤ F ∧ 4*Cv ≤ F := by
    have ha := mul_pos hCa (sq_pos_of_pos hA0)
    have hb := mul_pos hCb (sq_pos_of_pos hA0)
    unfold F
    exact ⟨by linarith,by linarith,by linarith,by linarith,by linarith,by linarith,by linarith⟩
  obtain ⟨D,hD,coarse⟩ := h_entry_coarse_early_forcing (1/2) F (by norm_num) hF
  refine ⟨min ep (min ev (min em (min ed eb))), I+13*D+1, 1/4,
    lt_min hep (lt_min hev (lt_min hem (lt_min hed heb))), (min_le_left _ _).trans hep',
    by positivity, by norm_num, ?_⟩
  intro ε₀ Cstar hε hle hstar
  simp only [le_min_iff] at hle
  obtain ⟨hp,hv,hm,hd,hb⟩ := hle
  have hε' := hp.trans hep'
  obtain ⟨Ce,K,hCe,hK,Lv,-,varAt⟩ := variance ε₀ Cstar hε hv hstar
  let B := max Cstar Ce
  let E := max 1 Cstar
  have hE : 1 ≤ E := le_max_left _ _
  have hB : 0 < B := hstar.trans_le (le_max_left _ _)
  obtain ⟨P,hP,Lp,-,preAt⟩ := prelim ε₀ B hε hp hB
  obtain ⟨Lm,-,momAt⟩ := moment ε₀ Cstar hε hm hstar
  obtain ⟨Le,-,histAt⟩ := dyA ε₀ E hε hd hE
  obtain ⟨La,-,aAt⟩ := dyA ε₀ A hε hd hA
  obtain ⟨Lb,-,bAt⟩ := dyB ε₀ A hε hd hA
  obtain ⟨Li,-,setAt⟩ := setup (ε₀/2) (by positivity) (by linarith only [hb,hε]) Cmin le_rfl
  refine ⟨24*P,K,K+4,by positivity,hK,by linarith,?_⟩
  intro tol htol
  apply Auxiliary1332.cutoff
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop Lv, eventually_ge_atTop Lp,
    eventually_ge_atTop Lm, eventually_ge_atTop Le, eventually_ge_atTop La,
    eventually_ge_atTop Lb, eventually_ge_atTop Li, init, hsq (Cd*E)
      (mul_pos hCd (one_pos.trans_le hE)), tendsto_log_rangeCount.eventually_ge_atTop 1,
    small (min tol (ε₀/16) / (I + 26*P)) (by positivity)]
    with L hL hlv hlp hlm hle hla hlb hli hini hsqL hlog hsm
  refine ⟨hL,?_⟩
  intro e te J K4 stop₁ stop₂ stop₃ good T het hT history β hβ hte hbt j R drift
  have hj : 0 < j := entryJ_pos hL
  have hR : 1 ≤ R := one_le_entryR hL
  have hq : 0 < entryQJ L := (setAt L hli).2.2.2.2.1
  have hec : (e : ℝ≥0∞) < criticalIntensity L := (setAt L hli).1
  have hs₀ : stop₁ e < ε₀/2 := (setAt L hli).2.2.2.2.2.2.2.2.1
  obtain ⟨hehalf,helo,hehi,hinit⟩ := hini
  have he : 0 < (e:ℝ) := (by norm_num : (0:ℝ)<1/2).trans_le hehalf
  have hi := hinit (volumeAt L hL).2.2.2.2.2
    ((spatial L hL e le_rfl).2.2.2.2.2.2 hehalf).2.2
  have mono := Real.strictMonoOn_log.comp (chi_bijection hL).1 (fun _ h => chiReal_pos h.2)
  have after (b : ℝ≥0) (hc : (b : ℝ≥0∞) < criticalIntensity L)
      (ht : te ≤ flowTime L b) : e ≤ b :=
    (mono.le_iff_le ⟨e.coe_nonneg,Auxiliary1332.sub hec⟩ ⟨b.coe_nonneg,Auxiliary1332.sub hc⟩).mp ht
  have hist' (D' : ℝ) (h : Cstar ≤ D') (b : ℝ≥0) (hc : (b : ℝ≥0∞) < criticalIntensity L)
      (ht : te ≤ flowTime L b) (ht' : flowTime L b ≤ T) :
      stop₁ b ≤ ε₀ ∧ stop₂ b ≤ ε₀ ∧ stop₃ b ≤ ENNReal.ofReal (D' * j * chiReal L b) := by
    obtain ⟨hs,hr,hk⟩ := history b hc ht ht'
    exact ⟨hs,hr,hk.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h hj.le) (chiReal_pos (Auxiliary1332.sub hc)).le))⟩
  have histE := histAt L hle T het hT (hist' E (le_max_right _ _))
  have mom := momAt L hlm T het hT history
  obtain ⟨-,hint,hmass,hlo,hhi,-⟩ := walk.1 L hL
  have histA (b : ℝ≥0) (hc : (b : ℝ≥0∞) < criticalIntensity L)
      (ht : te ≤ flowTime L b) (ht' : flowTime L b ≤ T) :
      stop₁ b ≤ ε₀ ∧ stop₂ b ≤ ε₀ ∧ stop₃ b ≤ ENNReal.ofReal (A * j * chiReal L b) := by
    obtain ⟨hs,hr,-⟩ := history b hc ht ht'
    have heb' := after b hc ht
    refine ⟨hs,hr, le_trans (hsqL hint hmass ?_ e b (NNReal.coe_pos.mp he) heb' hc (ht'.trans hT)
      helo hehi ?_ ?_) (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (le_max_right _ _) hj.le) (chiReal_pos (Auxiliary1332.sub hc)).le))⟩
    · intro θ
      exact (le_total (torusFreqNorm θ) (radius/L)).imp (fun h => (hlo θ h).1) (hhi θ)
    · intro y hy
      have hyc := (ENNReal.coe_le_coe.mpr hy).trans_lt hc
      have hχ := one_le_chiReal (Auxiliary1332.sub hyc)
      obtain ⟨hh,-,-,_,h3,-,-,-,-,hg⟩ := histE y hyc hχ
        ((Auxiliary603.flowTime_mono (NNReal.coe_le_coe.mpr hy) (Auxiliary1332.sub hc)).trans ht')
      have hhist := hh y hyc hχ le_rfl
      exact ⟨hhist.1,hg,h3,hhist.2.2.2⟩
    · intro y hy
      have hyc := (ENNReal.coe_le_coe.mpr hy.2).trans_lt hc
      have hyt := Auxiliary603.flowTime_mono (NNReal.coe_le_coe.mpr hy.1) (Auxiliary1332.sub hyc)
      have hyT := (Auxiliary603.flowTime_mono (NNReal.coe_le_coe.mpr hy.2) (Auxiliary1332.sub hc)).trans ht'
      have hyS := stopped_scales hε' hq (chiReal_pos (Auxiliary1332.sub hyc)) (history y hyc hyt hyT).1
      obtain ⟨-,-,-,-,h4,h4',-⟩ := mom y hyc hyt hyT
      exact ⟨hyS.2.2.1,h4,h4'⟩
  have varianceL := varAt L hlv T het hT history
  have pre (b : ℝ≥0) (hc : (b : ℝ≥0∞) < criticalIntensity L)
      (ht : te ≤ flowTime L b) (ht' : flowTime L b ≤ T) :=
    let v := varianceL b hc ht ht'
    preAt L hlp T het hT (hist' B (le_max_left _ _)) b hc ht ht'
      (v.2.1.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right Cstar Ce) (sq_nonneg j)) (sq_nonneg R))))
      (v.2.2.1.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
          (le_max_right Cstar Ce) (sq_nonneg j)) (pow_nonneg (one_pos.trans_le hR).le 4))))
  have late (b : ℝ≥0) (hc : (b : ℝ≥0∞) < criticalIntensity L)
      (ht : te ≤ flowTime L b) (ht' : flowTime L b ≤ T) (hlate : te + K*R ≤ flowTime L b) :
      let χ := chiReal L b
      let G := flowG L b
      let m₂ : ℝ → ℝ := fun x => (volumeSecondMoment L x.toNNReal).toReal
      let s₂ : ℝ → ℝ := fun x => (spatialSecondMoment L x.toNNReal).toReal
      let FV := derivWithin (derivWithin m₂ (Ici 0)) (Ici 0) b /
        (G ^ 2 * χ ^ 2 * m₂ b) - 12 - 6 * vRate L b - 2 / 3 * vRate L b ^ 2
      let FS := derivWithin (derivWithin s₂ (Ici 0)) (Ici 0) b /
        (G ^ 2 * χ ^ 2 * s₂ b) - 6 - 4 * uRate L b
      |gRate L b| + |FV| + |FS| ≤ D * j := by
    intro χ G m₂ s₂ FV FS
    have hχ := chiReal_pos (Auxiliary1332.sub hc)
    have hχ1 := one_le_chiReal (Auxiliary1332.sub hc)
    obtain ⟨hF2,hFA,hFa,hFb,hFM,hFN,hFC⟩ := hf
    obtain ⟨hg,hv',hx,hy⟩ := stopped_scales hε' hq hχ (history b hc ht ht').1
    have hξ := hy.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hF2 hq.le) hχ.le)
    have hs := (histA b hc ht ht').2.2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFA hj.le) hχ.le))
    -- The convolution identifications follow EntryStoppedForcingBeforeVarianceTransient.
    let τ := twoPoint L b
    let τ2 := τ ⋆ᵣ₊ τ
    let τ3 := τ ⋆ᵣ₊ τ2
    let K2 := J ⋆ᵣ₊ τ2
    have hwa : (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * K2 z ^ 2) ≤
        ENNReal.ofReal (F * j * entryQJ L * χ ^ 2) := by
      have ha := (aAt L hla T het hT histA b hc hχ1 ht').2.2.1 (by norm_num)
      change (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * K2 z * K2 z) ≤
        ENNReal.ofReal (Ca * A ^ 2 * j * entryQJ L ^ 1 * χ ^ 2) at ha
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFa hj.le) hq.le) (sq_nonneg χ)))
      simpa only [pow_one, pow_two, mul_assoc] using ha
    have hwb : (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * τ z *
        ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z) ≤ ENNReal.ofReal (F * j * entryQJ L * χ ^ 2) := by
      have h := (bAt L hlb T het hT histA b hc hχ1 ht').2.2.1 (by norm_num)
      change (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ 2) * (Auxiliary523.atm ⋆ᵣ₊ τ) z *
        ((J ⋆ᵣ₊ J) ⋆ᵣ₊ τ3) z) ≤ _ at h
      refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFb hj.le) hq.le) (sq_nonneg χ)))
      simpa only [Auxiliary523.atm_conv, pow_one, show (1 + 3 + 1 - 3 : ℕ) = 2 by decide] using h
    obtain ⟨-,-,-,-,h4,hμ,-⟩ := mom b hc ht ht'
    obtain ⟨h4σ,hσ⟩ := sigma hL hc hg hμ
    have hm' := (fourth_at_correlation_scale hM.le hq.le hχ.le hx hμ).trans
      (mul_le_mul_of_nonneg_right hFM (by positivity))
    have hn' := (fourth_at_correlation_scale hN.le hq.le hχ.le hx hσ).trans
      (mul_le_mul_of_nonneg_right hFN (by positivity))
    obtain ⟨h₁,h₂⟩ := (varianceL b hc ht ht').2.2.2 hlate
    rw [add_comm] at h₁
    have hη₁ := h₁.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (show Cv ≤ F by linarith only [hCv,hFC]) (sq_nonneg j)))
    have hη₂ : eta2 L b ≤ ENNReal.ofReal (F * j ^ 2 * Real.log (1 / j) ^ 2) := by
      have hlog' : 1 ≤ Real.log (1/j) := by rw [one_div]; unfold j entryJ; rwa [inv_inv]
      have hR' : R ≤ 2 * Real.log (1/j) := by
        rw [one_div] at hlog' ⊢
        unfold R entryR
        linarith only [hlog']
      refine h₂.trans (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ Cv * j ^ 2 * (2 * Real.log (1/j)) ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (one_pos.trans_le hR).le hR' 2) (by positivity)
        _ = 4 * Cv * j ^ 2 * Real.log (1/j) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hFC (sq_nonneg _)) (sq_nonneg _)
    exact (coarse L hL b hc hg hv' hx hξ hs hwa hwb hg h4 hm' h4σ hn' hη₁ hη₂
      ).2.2.2.2.2.2.2.2.2.2.2.2.2
  have hresult := finish hI hD hP hK hε hε' hL he
    (NNReal.coe_le_coe.mpr (after β hβ hte)) (Auxiliary1332.sub hβ) (hbt.trans hT)
    (tol := tol) hsm hs₀ hi (by
      intro x hx
      have hx' : (x.toNNReal : ℝ) = x := Real.coe_toNNReal _ (he.le.trans hx.1)
      have hxc := (ENNReal.ofReal_le_ofReal hx.2).trans_lt (Auxiliary1332.sub hβ)
      have hyc : (x.toNNReal : ℝ≥0∞) < criticalIntensity L := hxc
      have hyt : te ≤ flowTime L x.toNNReal := by
        rw [hx']; exact Auxiliary603.flowTime_mono hx.1 hxc
      have hyT : flowTime L x.toNNReal ≤ T := by
        rw [hx']; exact (Auxiliary603.flowTime_mono hx.2 (Auxiliary1332.sub hβ)).trans hbt
      have hy0 := Real.toNNReal_pos.mpr (he.trans_le hx.1)
      obtain ⟨hs,hr,-⟩ := history _ hyc hyt hyT
      obtain ⟨-,-,dv,v⟩ := h_v_flow L hL _ hyc
      obtain ⟨-,-,du,u⟩ := h_u_flow L hL _ hy0 hyc
      obtain ⟨-,-,-,-,-,-,-,-,-,-,hg,hf'⟩ := pre _ hyc hyt hyT
      rw [← hx']
      refine ⟨hs,hr,dv,du,_,_,v,u,?_,late _ hyc hyt hyT⟩
      have h₀ := le_mul_of_one_le_right (mul_pos hP hj).le hR
      linarith only [hg,hf',h₀])
  obtain ⟨hint',hbound,h1,h2,h3,h4⟩ := hresult
  refine ⟨hint',hbound,h1,h2,h3,?_,h4⟩
  intro hlate χ G m₂ s₂ FV FS
  obtain ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,-⟩ := pre β hβ hte hbt
  refine ⟨h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,(late β hβ hte hbt hlate).trans ?_⟩
  exact mul_le_mul_of_nonneg_right (by linarith only [hI,hD]) hj.le

end Z6
