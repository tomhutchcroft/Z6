module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry

/-!
# Weighted triple contact bound

The bound is that of the pair weighted attachment contact statement, which is taken as hypothesis.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem weighted_triple_contact_bound_of_inputs
    (h_pair_weighted_attachment_contact_bound :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
        (_ : 0 < c₀) (_ : c₀ ≤ 1) (_ : δ ≤ 1e-8),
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
              let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
              let D (m : ℕ) := finLift (attachRate L β m)
              let Dstar := fun A => 1 + D 1 A + D 2 A
              let κ : ℝ := (1 / 250 : ℝ) / 8
              E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
                  E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
                ENNReal.ofReal (C * lam ^ (1 + κ)))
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
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let D (m : ℕ) := finLift (attachRate L β m)
          let Dstar := fun A => 1 + D 1 A + D 2 A
          let κ : ℝ := (1 / 250 : ℝ) / 8
          E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
              E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
            ENNReal.ofReal (C * lam ^ (1 + κ)) :=
  h_pair_weighted_attachment_contact_bound δ M c₀ K K' hc₀ hc₀₁ hδ

end Z6
