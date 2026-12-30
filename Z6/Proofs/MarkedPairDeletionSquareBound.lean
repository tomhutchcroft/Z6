module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding

/-!
# The marked pair deletion square bound (standing entry bundle)

The conditional theorem `Z6.marked_pair_deletion_square_bound_of_inputs` combines the
reduction of the square to the marked contact loss (`ana:square-to-contact`) with the fixed-volume
marked contact loss bound (`ana:pair-forcing#marked-loss`), taking the minimum of the finitely
many contraction tolerances and the maximum of the finitely many constants and thresholds for the
mark pairs that occur.
-/

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

theorem marked_pair_deletion_square_bound_of_inputs
    (h_pair_deletion_square_le_marked_contact_loss : ∀ (i j : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (_ : 0 < c₀) (_ : c₀ ≤ 1) (_ : δ ≤ 1e-8),
    ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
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
          ∀ m : ℕ, (m = 1 ∨ m = 2) →
                  let rhs := E (fun A C => mark i (j + m - 1) A C * Y A C * loss m A C)
                  rhs < ⊤ ∧ E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤ rhs)
    (h_fixed_volume_mark_pair_contact_loss_bound : ∀ (i j : ℕ) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1) (_ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
          ∀ m : ℕ, (m = 1 ∨ m = 2) →
            E (fun A C => mark i j A C * Y A C * loss m A C) ≤
                  ENNReal.ofReal (C * lam ^ (1 + ca)))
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
                ENNReal.ofReal (C * lam ^ (1 + ca)) := by
  classical
  have _hCf := hC_f
  choose L₁ hL₁ using fun i j : ℕ =>
    h_pair_deletion_square_le_marked_contact_loss i j δ M c₀ K K' hc₀ hc₀₁ hδ
  choose τ₂ hτ₂pos hτ₂ using fun (a : Fin 3) (b : Fin 4) =>
    h_fixed_volume_mark_pair_contact_loss_bound a b Cb CopAbs δ M c₀ K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth
  have hne : (Finset.univ : Finset (Fin 3 × Fin 4)).Nonempty := ⟨(0, 0), Finset.mem_univ _⟩
  refine ⟨(Finset.univ : Finset (Fin 3 × Fin 4)).inf' hne (fun p => τ₂ p.1 p.2), ?_, ?_⟩
  · exact (Finset.lt_inf'_iff hne).2 fun p _ => hτ₂pos p.1 p.2
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  have hτi : ∀ (a : Fin 3) (b : Fin 4), τe ≤ τ₂ a b := fun a b =>
    le_trans hτle (Finset.inf'_le (fun p : Fin 3 × Fin 4 => τ₂ p.1 p.2) (Finset.mem_univ (a, b)))
  choose C₂ hC₂ L₂ hL₂ using fun (a : Fin 3) (b : Fin 4) =>
    hτ₂ a b τe hτe (hτi a b) Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
      Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
  refine ⟨1 + ∑ a : Fin 3, ∑ b : Fin 4, C₂ a b, ?_,
    ∑ a : Fin 3, ∑ b : Fin 3, L₁ a b + ∑ a : Fin 3, ∑ b : Fin 4, L₂ a b, ?_⟩
  · have : 0 ≤ ∑ a : Fin 3, ∑ b : Fin 4, C₂ a b :=
      Finset.sum_nonneg fun a _ => Finset.sum_nonneg fun b _ => (hC₂ a b).le
    linarith
  intro L hL T hT β hβ h1 h2 Site G χ ζ lam E Z ell loss ratio mark κ ca f hfinv hfbd hfsq i j hij m hm
  have hi : i < 3 := by omega
  have hj : j < 3 := by omega
  have hjm : j + m - 1 < 4 := by omega
  have hL1 : L₁ i j ≤ L := by
    refine le_trans ?_ hL
    refine le_trans ?_ (Nat.le_add_right _ _)
    have e1 := Finset.single_le_sum (f := fun b : Fin 3 => L₁ i b) (fun _ _ => Nat.zero_le _)
      (Finset.mem_univ (⟨j, hj⟩ : Fin 3))
    have e2 := Finset.single_le_sum (f := fun a : Fin 3 => ∑ b : Fin 3, L₁ a b)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i, hi⟩ : Fin 3))
    exact le_trans e1 e2
  have hL2 : L₂ ⟨i, hi⟩ ⟨j + m - 1, hjm⟩ ≤ L := by
    refine le_trans ?_ hL
    refine le_trans ?_ (Nat.le_add_left _ _)
    have e1 := Finset.single_le_sum (f := fun b : Fin 4 => L₂ ⟨i, hi⟩ b)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨j + m - 1, hjm⟩ : Fin 4))
    have e2 := Finset.single_le_sum (f := fun a : Fin 3 => ∑ b : Fin 4, L₂ a b)
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ (⟨i, hi⟩ : Fin 3))
    exact le_trans e1 e2
  have hsq := hL₁ i j L hL1 T hT.1 β hβ h1 h2 m hm
  have hbd := (hL₂ ⟨i, hi⟩ ⟨j + m - 1, hjm⟩) L hL2 T hT β hβ h1 h2 m hm
  refine le_trans hsq.2 (le_trans hbd ?_)
  have hCle : C₂ ⟨i, hi⟩ ⟨j + m - 1, hjm⟩ ≤ 1 + ∑ a : Fin 3, ∑ b : Fin 4, C₂ a b := by
    have h0 : ∀ a ∈ (Finset.univ : Finset (Fin 3)), 0 ≤ ∑ b : Fin 4, C₂ a b :=
      fun a _ => Finset.sum_nonneg fun b _ => (hC₂ a b).le
    have e1 := Finset.single_le_sum (f := fun b : Fin 4 => C₂ ⟨i, hi⟩ b)
      (fun b _ => (hC₂ ⟨i, hi⟩ b).le) (Finset.mem_univ (⟨j + m - 1, hjm⟩ : Fin 4))
    have e2 := Finset.single_le_sum (f := fun a : Fin 3 => ∑ b : Fin 4, C₂ a b) h0
      (Finset.mem_univ (⟨i, hi⟩ : Fin 3))
    linarith
  rcases le_or_gt 0 (lam ^ (1 + ca)) with hx | hx
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hCle hx)
  · have := mul_neg_of_pos_of_neg (hC₂ ⟨i, hi⟩ ⟨j + m - 1, hjm⟩) hx
    rw [ENNReal.ofReal_of_nonpos this.le]
    exact zero_le

end Z6
