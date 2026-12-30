module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.TruncatePairContactLossVolumeMarks
public import Z6.Assembly.AttachmentRowMarginalAndLossBounds
public import Z6.Assembly.PivotalPairAllPowerTail

/-! # Assembly of the volume-mark truncation of the pair contact loss -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem truncate_pair_contact_loss_volume_marks (i j : ℕ) (ρ P : ℝ) (hρ : 0 < ρ) (hP : 0 < P)
    (hcost : ρ * (i + j : ℝ) < ((1 / 250 : ℝ) / 8) / 8)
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
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          ∀ m : ℕ, (m = 1 ∨ m = 2) →
            let good := fun A B => Z A ≤ ENNReal.ofReal (lam ^ (-ρ)) ∧
              Z B ≤ ENNReal.ofReal (lam ^ (-ρ))
            let F := fun A B => mark i j A B * Y A B * loss m A B
            E (fun A B => if good A B then F A B else 0) ≤
              ENNReal.ofReal (lam ^ (-ρ * (i + j : ℝ))) * E (fun A B => Y A B * loss m A B) ∧
            E (fun A B => if good A B then 0 else F A B) ≤ ENNReal.ofReal (C * lam ^ P) := by
  exact truncate_pair_contact_loss_volume_marks_of_inputs
    attachment_row_marginal_and_loss_bounds
    (fun n q P ν aY aG hq hP hν haY haG hInsert δ M c₀ K K' hc₀ hc₀₁ hδ =>
      pivotal_pair_all_power_tail n q P ν aY aG hq hP hν haY haG hInsert δ M c₀ K K' hc₀ hc₀₁ hδ)
    i j ρ P hρ hP hcost δ M c₀ K K' hc₀ hc₀₁ hδ

end Z6
