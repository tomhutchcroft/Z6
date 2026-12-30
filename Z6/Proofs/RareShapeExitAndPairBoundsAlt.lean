module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.RareShapeExitAndPairBounds
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.LastVisitExitWeightBounds
public import Z6.Assembly.ScaleExponentLowerBound
public import Z6.Assembly.PairFirstDeletionMeanIdentity
public import Z6.Assembly.AttachmentNormalization

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

/-! # Rare-shape exit and pair bounds -/

public section

namespace Z6

theorem rare_shape_exit_and_pair_bounds (C₀ : ℝ) (hC₀ : 0 < C₀) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ ν m : ℝ, 0 < ν → 1 < m →
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let lossAC (m : ℕ) (A C : Set (Fin 6 → ℤ)) :=
          finLift (fun a => finLift (fun c => ENNReal.ofReal (contactLoss L β m a c)) C) A
        let exitWeight (C : Finset (Fin 6 → ℤ)) (w : Fin 6 → ℤ) : ℝ≥0∞ :=
          (1 + ∑' x : {x : Fin 6 → ℤ // x ∉ C},
            ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * interaction L (x.1 - w)))) *
              offMoment L β C 1 x) / susceptibility L β
        ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ (x : Fin 6 → ℤ) A, f ((· + x) '' A) = f A) →
          (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
          volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal d →
          let F (A : Set (Fin 6 → ℤ)) := if ENNReal.ofReal (d ^ ν) < f A then f A else 0
          let p := m / (m - 1)
          pair (fun A B => (f B - F B) * lossAC 1 A B) ≤ ENNReal.ofReal (3 * d ^ (1 + ν)) ∧
          (∫⁻ s, (F s.1 * finLift (fun C => exitWeight C s.2) s.1) ^ p ∂rootedLaw L β) ^
            (1 / p) ≤ ENNReal.ofReal (C * G * d ^ (1 - ν - 3 / m)) := by
  exact rare_shape_exit_and_pair_bounds_of_inputs
    stopped_scale_window
    (fun L hL β hβ => last_visit_exit_weight_bounds hL hβ)
    scale_exponent_lower_bound
    pair_first_deletion_mean_identity
    (fun L hL β hβ => attachment_normalization hL hβ)
    C₀ hC₀ δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
