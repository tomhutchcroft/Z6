module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.ScalarFourierProfileComparison
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.VolumeMarkedEvolutionErrorBound
import Z6.Assembly.VolumeMarkedTwoPointRatioFlow
import Z6.Foundations.SmallFrequency
import Z6.Proofs.MarkedKernelDisplacementSecondMoment
import Z6.Proofs.MarkedKernelRatioProfile

/-! # `marked_kernel_ratio_profile` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

theorem marked_kernel_ratio_profile (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    EntryCycleProfiles Klook 0 Cprofile Cmark Cform L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    let H := Real.log (1 / d)
    ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    let R (b : ℝ) := (markedKernelHat L b.toNNReal θ).re / phi L b.toNNReal θ ^ 2
    (∀ b : ℝ≥0, b ≤ β → flowTime L β - H ≤ flowTime L b →
        Ω ^ (-2 : ℤ) / C ≤ phi L b θ ∧ |timeDeriv L R b| ≤ C * Ω ^ 4 * Real.sqrt d) ∧
    (∀ y : ℝ≥0, y ≤ β → flowTime L y = flowTime L β - H →
        |R y - 1| ≤ C * Ω ^ 2 * d / flowG L β ^ 2) ∧
    |R β - 1| ≤ C * d ^ (1 / 32 : ℝ) := by
  exact
    have h_marked_kernel_displacement_second_moment := @Z6.marked_kernel_displacement_second_moment
    have h_one_sub_phi_le := @Z6.one_sub_phi_le
    have h_scalar_fourier_profile_comparison := @Z6.scalar_fourier_profile_comparison
    have h_volume_marked_two_point_ratio_flow := @Z6.volume_marked_two_point_ratio_flow
    have h_volume_marked_evolution_error_bound := @Z6.volume_marked_evolution_error_bound
    have h_stopped_scale_window := @Z6.stopped_scale_window
    @Z6.marked_kernel_ratio_profile_of_inputs (@h_marked_kernel_displacement_second_moment)
        (@h_one_sub_phi_le) (@h_scalar_fourier_profile_comparison)
        (@h_volume_marked_two_point_ratio_flow) (@h_volume_marked_evolution_error_bound)
        (@h_stopped_scale_window) δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop Cprofile Cmark Cform

end Z6
