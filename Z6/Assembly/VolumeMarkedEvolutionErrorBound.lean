module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.VolumeMarkedEvolutionErrorBound
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.MarkedAttachmentMeans

/-! # Assembly of the volume marked evolution error bound -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

theorem volume_marked_evolution_error_bound (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let X := fourierMark θ
    let Z := normalizedVolume L β
    let D (j : ℕ) := finLift (attachRate L β j)
    let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
    let inner := clusterInner L β
    let f₁ (A : Set (Fin 6 → ℤ)) := Z A * (D 1 A - 1) * ‖X A‖ ^ 2
    let e₁ := volumeBiasedReal L β f₁ + 2 * (inner (ZX 1) (markResidual L β θ)).re
    let f₂ (A : Set (Fin 6 → ℤ)) := Z A ^ 2 * (D 1 A - 1) * ‖X A‖ ^ 2
    let f₃ (A : Set (Fin 6 → ℤ)) := Z A * (D 2 A - 1 - vRate L β / 3) * ‖X A‖ ^ 2
    let e₂ := 2 * volumeBiasedReal L β f₂ + volumeBiasedReal L β f₃ +
      2 * (inner (ZX 2) (markResidual L β θ)).re
    Integrable (fun q => f₁ q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (ZX 1 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
    Integrable (fun q => f₂ q.1) (rootedLaw L β) ∧
    Integrable (fun q => f₃ q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (ZX 2 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
    |e₁| + |e₂| ≤ C * Real.sqrt (flowLambda L β) := by
  exact volume_marked_evolution_error_bound_of_inputs
    stopped_normalized_volume_moments
    (fun L hL β hβ => marked_attachment_means hL hβ) δ M c₀ K K' hc₀ hc₀₁

end Z6
