module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryItems

/-!
# Positive pair forcing bounds

The five individual estimates give the first conjunction in order. Both the constant and the range
threshold are chosen before the stopped time and the test function.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace PositivePairForcingBoundsAlt

private theorem common_bound {α : Type*} [LinearOrder α] (a b c d e f : α) :
    ∃ x, a ≤ x ∧ b ≤ x ∧ c ≤ x ∧ d ≤ x ∧ e ≤ x ∧ f ≤ x := by
  refine ⟨max (max a (max b c)) (max d (max e f)), ?_⟩
  simp [le_max_iff]

-- Factor the positive coefficient out of ofReal before comparing the bounds.
private theorem enlarge {a b r : ℝ} {x : ℝ≥0∞} (ha : 0 < a) (hab : a ≤ b)
    (h : x ≤ ENNReal.ofReal (a * r)) : x ≤ ENNReal.ofReal (b * r) := by
  apply h.trans
  rw [ENNReal.ofReal_mul ha.le, ENNReal.ofReal_mul (ha.le.trans hab)]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal hab) bot_le

end PositivePairForcingBoundsAlt

/-- The test is a translation-invariant function on finite cluster shapes. -/
theorem positive_pair_forcing_bounds_of_inputs
    (h_marked_same_end_pair_forcing_bound :
      ∀ (C_f : ℝ) (_hC_f : 0 ≤ C_f) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀)
        (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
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
              let κ : ℝ := (1 / 250 : ℝ) / 8
              let ca := κ / 4
              ∀ f : Finset Site → ℝ≥0∞,
                (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
                (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
                volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal lam →
                ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) →
                  E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤
                    ENNReal.ofReal (C * lam ^ (1 + ca)))
    (h_marked_mixed_end_pair_forcing_bound :
      ∀ (C_f : ℝ) (_hC_f : 0 ≤ C_f) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀)
        (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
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
              let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
              let ell (m : ℕ) (A C : Finset Site) :=
                ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
                  (offMoment L β A m x - offMoment L β (A ∪ C) m x)
              let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
                ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
              let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
              ∀ f : Finset Site → ℝ≥0∞,
                (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
                (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
                volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal lam →
                ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) →
                  E (fun A C => mark i j A C * finLift f C * loss m A C) ≤
                    ENNReal.ofReal (C * lam ^ (1 + (1 / 200 : ℝ))))
    (h_marked_pair_deletion_square_bound :
      ∀ (C_f : ℝ) (_hC_f : 0 ≤ C_f) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀)
        (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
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
              let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
              let ell (m : ℕ) (A C : Finset Site) :=
                ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
                  (offMoment L β A m x - offMoment L β (A ∪ C) m x)
              let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
                ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
              let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
              let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
              let κ : ℝ := (1 / 250 : ℝ) / 8
              let ca := κ / 4
              ∀ f : Finset Site → ℝ≥0∞,
                (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
                (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
                volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal lam →
                ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) →
                  E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤
                    ENNReal.ofReal (C * lam ^ (1 + ca)))
    (h_marked_pair_opposite_deletion_product_bound :
      ∀ (C_f : ℝ) (_hC_f : 0 ≤ C_f) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀)
        (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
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
              let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
              let ell (m : ℕ) (A C : Finset Site) :=
                ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
                  (offMoment L β A m x - offMoment L β (A ∪ C) m x)
              let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
                ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
              let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
              let κ : ℝ := (1 / 250 : ℝ) / 8
              let ca := κ / 4
              ∀ f : Finset Site → ℝ≥0∞,
                (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
                (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
                volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal lam →
                ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
                  E (fun A C => mark i j A C * loss m C A * loss m' A C) ≤
                    ENNReal.ofReal (C * lam ^ (1 + ca)))
    (h_marked_pair_same_end_deletion_product_bound :
      ∀ (C_f : ℝ) (_hC_f : 0 ≤ C_f) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀)
        (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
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
              let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
              let ell (m : ℕ) (A C : Finset Site) :=
                ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
                  (offMoment L β A m x - offMoment L β (A ∪ C) m x)
              let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
                ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
              let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
              let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
              let κ : ℝ := (1 / 250 : ℝ) / 8
              let ca := κ / 4
              ∀ f : Finset Site → ℝ≥0∞,
                (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
                (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
                volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal lam →
                ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
                  E (fun A C => mark i j A C * ratio A C * loss m A C * loss m' A C) ≤
                    ENNReal.ofReal (C * lam ^ (1 + ca)))
    (h_marked_pair_deficit_deletion_forcing :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀)
        (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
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
              let κ : ℝ := (1 / 250 : ℝ) / 8
              let ca := κ / 4
              ∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) →
                let B (A C : Finset Site) :=
                  ∑' u : Site, ∑' v : Site, attachWeight L A u * attachWeight L A v *
                    (offDeficit L β A s p u v - offDeficit L β (A ∪ C) s p u v)
                let exterior (A : Finset Site) (ω : Bond → Bool) :=
                  ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift (B A) C
                let outer := finLift (fun A =>
                  (Z (A : Set Site)).toReal ^ i * ∫ ω, exterior A ω ∂percolationMeasure L β)
                let signed := clusterAverageReal L β outer / (G ^ 3 * χ ^ 4 * ζ ^ (s + p - 2))
                E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤
                  ENNReal.ofReal (C * lam ^ (1 + ca)) ∧
                E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤
                  ENNReal.ofReal (C * lam ^ (1 + ca)) ∧
                (∀ A : Finset Site,
                  (∀ᵐ ω ∂percolationMeasure L β, Summable (fun C : clustersOff A ω =>
                    (mergeRate L A C).toReal * finLift (B A) C)) ∧
                  Integrable (exterior A) (percolationMeasure L β)) ∧
                Integrable (fun ω => outer (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
                  (percolationMeasure L β) ∧
                signed ≤ (E (fun A C => mark i (s - 1) A C * Y A C * loss p A C)).toReal +
                    (E (fun A C => mark i (p - 1) A C * Y A C * loss s A C)).toReal ∧
                signed ≤ 2 * C * lam ^ (1 + ca))
    (C_f : ℝ) (hC_f : 0 ≤ C_f) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀)
    (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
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
          let ratio (A C : Set Site) := (A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          let κ : ℝ := (1 / 250 : ℝ) / 8
          let ca := κ / 4
          (∀ f : Finset Site → ℝ≥0∞,
            (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
            (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
            volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal lam →
            ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
              (E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca))) ∧
              (E (fun A C => mark i j A C * finLift f C * loss m A C) ≤
                ENNReal.ofReal (C * lam ^ (1 + (1 / 200 : ℝ)))) ∧
              (E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca))) ∧
              (E (fun A C => mark i j A C * loss m C A * loss m' A C) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca))) ∧
              (E (fun A C => mark i j A C * ratio A C * loss m A C * loss m' A C) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca)))) ∧
          (∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) →
            E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤
              ENNReal.ofReal (C * lam ^ (1 + ca)) ∧
            E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤
              ENNReal.ofReal (C * lam ^ (1 + ca))) := by
  obtain ⟨τ₁, hτ₁, h₁⟩ := h_marked_same_end_pair_forcing_bound C_f hC_f Cb CopAbs δ M c₀ K K' hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₂, hτ₂, h₂⟩ := h_marked_mixed_end_pair_forcing_bound C_f hC_f Cb CopAbs δ M c₀ K K' hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₃, hτ₃, h₃⟩ := h_marked_pair_deletion_square_bound C_f hC_f Cb CopAbs δ M c₀ K K' hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₄, hτ₄, h₄⟩ := h_marked_pair_opposite_deletion_product_bound C_f hC_f Cb CopAbs δ M c₀ K K' hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₅, hτ₅, h₅⟩ := h_marked_pair_same_end_deletion_product_bound C_f hC_f Cb CopAbs δ M c₀ K K' hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₆, hτ₆, h₆⟩ := h_marked_pair_deficit_deletion_forcing Cb CopAbs δ M c₀ K K' hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τ₁ (min (min τ₂ τ₃) (min τ₄ (min τ₅ τ₆))), lt_min hτ₁ (lt_min (lt_min hτ₂ hτ₃) (lt_min hτ₄ (lt_min hτ₅ hτ₆))), ?_⟩
  intro τe hτ hle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C1, hC1, L1, h1'⟩ := h₁ τe hτ (hle.trans (min_le_left _ _)) Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C2, hC2, L2, h2'⟩ := h₂ τe hτ (hle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C3, hC3, L3, h3'⟩ := h₃ τe hτ (hle.trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C4, hC4, L4, h4'⟩ := h₄ τe hτ (hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C5, hC5, L5, h5'⟩ := h₅ τe hτ (hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))) Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C6, hC6, L6, h6'⟩ := h₆ τe hτ (hle.trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))) Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C, c₁, c₂, c₃, c₄, c₅, c₆⟩ := PositivePairForcingBoundsAlt.common_bound C1 C2 C3 C4 C5 C6
  obtain ⟨L₀, l₁, l₂, l₃, l₄, l₅, l₆⟩ := PositivePairForcingBoundsAlt.common_bound L1 L2 L3 L4 L5 L6
  refine ⟨C, hC1.trans_le c₁, L₀, ?_⟩
  intro L hL T hist β hβ hs ht
  constructor
  · intro f hinv hbound hvol i j hij m hm m' hm'
    exact ⟨PositivePairForcingBoundsAlt.enlarge hC1 c₁
             (h1' L (l₁.trans hL) T hist β hβ hs ht f hinv hbound hvol i j hij m hm),
           PositivePairForcingBoundsAlt.enlarge hC2 c₂
             (h2' L (l₂.trans hL) T hist β hβ hs ht f hinv hbound hvol i j hij m hm),
           PositivePairForcingBoundsAlt.enlarge hC3 c₃
             (h3' L (l₃.trans hL) T hist β hβ hs ht f hinv hbound hvol i j hij m hm),
           PositivePairForcingBoundsAlt.enlarge hC4 c₄
             (h4' L (l₄.trans hL) T hist β hβ hs ht f hinv hbound hvol i j hij m hm m' hm'),
           PositivePairForcingBoundsAlt.enlarge hC5 c₅
             (h5' L (l₅.trans hL) T hist β hβ hs ht f hinv hbound hvol i j hij m hm m' hm')⟩
  · intro i j hij s p hs' hp
    have h := h6' L (l₆.trans hL) T hist β hβ hs ht i j hij s p hs' hp
    exact ⟨PositivePairForcingBoundsAlt.enlarge hC6 c₆ h.1, PositivePairForcingBoundsAlt.enlarge hC6 c₆ h.2.1⟩

end Z6

end
