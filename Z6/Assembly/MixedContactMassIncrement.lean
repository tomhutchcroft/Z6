module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.MixedContactMassIncrement
public import Z6.Assembly.MixedContactPathSeriesDomination
public import Z6.Assembly.PeelingActualContactPaths
public import Z6.Assembly.MixedWindowFutureVolumeEstimates
public import Z6.Assembly.StoppedScaleWindow
public import Z6.Assembly.ContactOperatorBoundaryForm

/-! # Assembly of the mixed contact mass increment -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in

theorem mixed_contact_mass_increment (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let h := flowTime L β - flowTime L βs
    let d := flowLambda L β
    h ≤ Real.log (1 / d) / 2 →
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
      mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
    let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
      ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let S (s t : ℝ≥0) := ∑' A, ∑' B, ENNReal.ofReal (w s A * w t B * (mixed t 0 A B).re)
    let ϑ := Real.exp (-h)
    let G := flowG L β
    S βs β < ⊤ ∧ S β β < ⊤ ∧ boundaryMass L β < ⊤ ∧
    max ((S βs β).toReal - (S β β).toReal) 0 / G ^ 3 ≤
      C * ((boundaryMass L β).toReal / G + (1 + h) * Real.sqrt d / (G * ϑ) +
        d / (G ^ 2 * ϑ ^ 3) + h * d / (G ^ (5 / 2 : ℝ) * ϑ ^ 2)) := by
  exact mixed_contact_mass_increment_of_inputs
    Z6.mixed_contact_path_series_domination
    Z6.peeling_actual_contact_paths
    Z6.mixed_window_future_volume_estimates
    Z6.stopped_scale_window
    (fun L hL β hβ θ f hf hf₂ => Z6.contact_operator_boundary_form hL hβ θ f hf hf₂)
    δ M c₀ K K' hc₀ hc₀₁

end Z6
