module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.StoppedSingleFutureVolumeMarkEvolution
public import Z6.Evolution.Generator
public import Z6.Assembly.FutureVolumeTransport
public import Z6.Assembly.StoppedLowNormalizedVolumeMoments
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.StoppedFutureVolumeMarks
public import Z6.Assembly.BoxTruncation
public import Z6.Foundations.UniformIntegrability

/-! # Assembly of the stopped single future volume mark evolution -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- S is represented by its earlier intensity. The lookback length is 10(n+1) log(1/d), equivalent
to the paper's definition of y. The norms use the cluster marginal of rootedLaw. The terminal
derivative is expressed in intensity, right-sided at the initial time. -/
theorem stopped_single_future_volume_mark_evolution
    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      ∀ βs : ℝ≥0, flowTime L βs = s →
        let Site := Fin 6 → ℤ
        let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
        let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
          susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
            ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
        let D := fun (b c : ℝ≥0) => (seedSpatialMoment L b c 0)
        let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
          (chiReal L b / (chiReal L c * A.card)) *
            ∫ q, ((later A q).encard : ℝ≥0∞).toReal * f (later A q) ∂seedLaw b c
        let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 2 A - 1 +
          2 * normalizedVolume L b (A : Set Site) * (attachRate L b 1 A - 1))
        let U1 := fun c A => (U βs c 1 A).toReal
        let D0 := fun c A => (D βs c A).toReal
        (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt →
          (∀ A : Finset Site, A.Nonempty →
            U βs βl 1 A < ⊤ ∧
            Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal * err βl (later A q))
              (seedLaw βs βl) ∧
            HasDerivWithinAt (fun b : ℝ => U1 b.toNNReal A)
              (flowG L βl * chiReal L βl *
                (D0 βl A + P βs βl (err βl) A - (1 + vRate L βl) * U1 βl A))
              (Set.Ici (βs : ℝ)) (βl : ℝ)) ∧
          eLpNorm (fun q => finLift (P βs βl (err βl)) q.1) 1 (rootedLaw L βs) ≤
            ENNReal.ofReal (C * Real.sqrt d)) ∧
        eLpNorm (fun q => finLift (fun A => U1 βt A - 1) q.1) 1 (rootedLaw L βs) ≤
          ENNReal.ofReal (2 * Real.exp (-h / 2) + C * (1 + h) * Real.sqrt d) ∧
        eLpNorm (fun q => finLift (fun A => D0 βt A - 1) q.1) 1 (rootedLaw L βs) ≤
          ENNReal.ofReal (C * (1 + h) * Real.sqrt d) := by
  exact stopped_single_future_volume_mark_evolution_of_inputs.{0}
    (fun Λ _ _ J hJ f β hβ => merger_generator_deriv J hJ f hβ)
    (fun κ hκ => future_volume_transport κ hκ)
    (fun δ M c₀ K K' hc₀ hc₀1 => stopped_low_normalized_volume_moments δ M c₀ K K' hc₀ hc₀1)
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 => stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    (fun n δ M c₀ K K' hc₀ hc₀1 => stopped_future_volume_marks n δ M c₀ K K' hc₀ hc₀1)
    (fun L => box_truncation L)
    (fun L hL β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂)
    n δ M c₀ K K' hc₀ hc₀1

end Z6
