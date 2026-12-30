module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.LargeRatePartOfAttachmentShell
public import Z6.Proofs.PairSmallClusterContactMomentAlt
public import Z6.Assembly.AttachmentRowMarginalAndLossBounds
public import Z6.Assembly.JoiningPairVolumeMoment

/-! # Assembly of the large-rate part of the attachment shell -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- J indexes the first tail bound. The high row expectation uses a separate moment order chosen after
P and ε. -/
theorem large_rate_part_of_attachment_shell (ε : ℝ) (hε : 0 < ε) (hε₁ : ε ≤ 1 / 10) (P : ℝ) (hP : 0 < P) (j : ℕ) (hj : 1 ≤ j)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ z : ℝ, lam ^ 2 ≤ z → z ≤ lam⁻¹ →
            let ystar := lam ^ (-(ε / 2)) * Real.sqrt z
            let low (A : Finset Site) := R A (fun C =>
              if Y A C ≤ ENNReal.ofReal ystar then Z C ^ (m - 1) else 0)
            let high (A : Finset Site) := R A (fun C =>
              if ENNReal.ofReal ystar < Y A C then Z C ^ (m - 1) else 0)
            (∀ A : Finset Site, A.Nonempty →
              ENNReal.ofReal (attachRate L β m A) = low A + high A) ∧
            E (fun A C => if ENNReal.ofReal ystar < Y A C ∧ Z A ≤ ENNReal.ofReal (2 * z)
                then 1 else 0) ≤ ENNReal.ofReal (C * (M * lam ^ (ε / 2)) ^ j) ∧
            volumeBiased L β (fun A => if Z A ≤ ENNReal.ofReal (2 * z)
                then finLift high A else 0) ≤ ENNReal.ofReal (C * lam ^ (P + 1)) ∧
            volumeBiased L β (fun A => if Z A ≤ ENNReal.ofReal (2 * z) ∧ 1 < finLift high A
                then 1 else 0) ≤ ENNReal.ofReal (C * lam ^ P) := by
  exact large_rate_part_of_attachment_shell_of_inputs
    (fun j hj δ M c₀ K K' hδ hc₀ hc₀₁ =>
      pair_small_cluster_contact_moment j hj δ M c₀ K K' hδ hc₀ hc₀₁)
    attachment_row_marginal_and_loss_bounds
    (fun q hq δ M c₀ K K' hδ hc₀ hc₀₁ =>
      joining_pair_volume_moment q hq δ M c₀ K K' hδ hc₀ hc₀₁)
    ε hε hε₁ P hP j hj δ M c₀ K K' hc₀ hc₀₁ hδ

end Z6
