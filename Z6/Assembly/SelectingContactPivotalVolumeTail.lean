module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Proofs.SelectingContactPivotalVolumeTail
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.MomentGenerator
public import Z6.Foundations.ClusterConditioning
public import Z6.Assembly.PivotalVolumeMomentBound

/-! # Assembly of the selecting contact pivotal volume tail -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The selecting bond is summed out to J_A(x), and its far-end volume label is uniform under the
marked pair law. The exterior configuration is the one off A. -/
theorem selecting_contact_pivotal_volume_tail (q : ℝ) (hq : 0 < q)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := G * χ / a
          let marked (f : (Bond → Bool) → Set Site → Set Site → Site → Site → ℝ≥0∞) :=
            rootBracket L β (fun _ A => finLift (fun A' : Finset Site =>
              (A'.card : ℝ≥0∞) * ∫⁻ ω,
                ∑' C : clustersOff A' ω, ∑' x : (C : Set Site),
                  ENNReal.ofReal (attachWeight L A' x) *
                    ∑' v : (C : Set Site), f (closeAt A' ω) A C x v
                ∂percolationMeasure L β) A) / ENNReal.ofReal (G * χ ^ 2)
          marked (fun ω _ _ x v => ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ) ^ q) ≤
            ENNReal.ofReal (C * G⁻¹) := by
  exact selecting_contact_pivotal_volume_tail_of_inputs
    (fun n δ M c₀ K K' hc₀ hc₀1 =>
      stopped_normalized_volume_moments n δ M c₀ K K' hc₀ hc₀1)
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 =>
      stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    (fun L hL β hβ => moment_generator hL hβ)
    (fun L β A x E hE => cluster_conditioning_indep L β A x hE)
    (fun j hj => pivotal_volume_moment_bound j hj)
    q hq δ M c₀ K K' hc₀ hc₀₁ hδ

end Z6
