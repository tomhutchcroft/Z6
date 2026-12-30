module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
import Z6.Assembly.StoppedScaleWindow
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Proofs.LargeAttachmentRowEventBounds

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

/-! # Large attachment-row event bounds -/

public section

namespace Z6

theorem large_attachment_row_event_bounds
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let D (m : ℕ) := finLift (attachRate L β m)
          let Dstar := fun A => 1 + D 1 A + D 2 A
          let s : ℝ := (1 / 250 : ℝ) / 4
          let mean := volumeBiased L β (fun A => ENNReal.ofReal (Dstar A))
          let F := fun A => lam ^ (-s) < Dstar A
          let pv := volumeBiased L β (fun A => if F A then 1 else 0)
          let pp := E (fun A _ => if F A then 1 else 0)
          mean ≤ 4 ∧
          volumeBiased L β (fun A => ENNReal.ofReal ((Dstar A - mean.toReal) ^ 2)) ≤
            ENNReal.ofReal (2 * lam) ∧
          pv ≤ ENNReal.ofReal (C * lam ^ (1 + 2 * s)) ∧
          pp ≤ pv + (eta1 L β * pv) ^ (1 / 2 : ℝ) ∧
          pv + (eta1 L β * pv) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (C * lam ^ (1 + s)) := by
  exact large_attachment_row_event_bounds_of_inputs
    stopped_scale_window
    attachment_row_marginal_and_loss_bounds
    (fun L hL β hβ => @marked_attachment_means L hL β hβ)
    δ M c₀ K K' hc₀ hc₀₁ hδ

end Z6
