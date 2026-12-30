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
public import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-!
# The marked same-end deletion product bound

The conditional theorem `Z6.marked_pair_same_end_deletion_product_bound_of_inputs` derives the
mixed square bound from `ana:pair-square` by the pointwise inequality `2 l l' ≤ l ^ 2 + l' ^ 2`
(no mass transport).
-/

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6
namespace Auxiliary2977.MarkedPairSameEndDeletionProductBound

-- Local copies of `Ebr`, `Rrow` and their lemmas (the originals are not exposed).

noncomputable def Ebr (L : ℕ) (β : ℝ≥0) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * Φ A C)

noncomputable def Rrow (L : ℕ) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
    ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) * Φ (cluster ω 0) B.1

theorem Ebr_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    Ebr L β Φ = ∫⁻ ω, Rrow L Φ ω ∂percolationMeasure L β :=
  (Auxiliary45.lintegral_pair_row_eq_rootBracket hβ Φ).symm

theorem Rrow_eq_tsum (L : ℕ) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (ω : Bond → Bool) :
    Rrow L Φ ω = ∑' y : Fin 6 → ℤ, if cluster ω y = cluster ω 0 then 0 else
      mergeRate L (cluster ω 0) (cluster ω y) * Φ (cluster ω 0) (cluster ω y) := by
  rw [Auxiliary45.tsum_cluster_partition_except ω (cluster ω 0)
    (fun B => mergeRate L (cluster ω 0) B * Φ (cluster ω 0) B)]
  unfold Rrow
  exact tsum_congr fun B => mul_assoc _ _ _

theorem measurable_Rrow (L : ℕ) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hΦ0 : ∀ A C, ¬A.Finite ∨ ¬C.Finite → Φ A C = 0) : Measurable (Rrow L Φ) := by
  have : Rrow L Φ = fun ω => ∑' y : Fin 6 → ℤ, if cluster ω y = cluster ω 0 then 0 else
      mergeRate L (cluster ω 0) (cluster ω y) * Φ (cluster ω 0) (cluster ω y) :=
    funext (Rrow_eq_tsum L Φ)
  rw [this]
  refine Measurable.tsum fun y => ?_
  have := Auxiliary45.measurable_pair_of_zero_infinite
    (fun A B => if B = A then 0 else mergeRate L A B * Φ A B)
    (fun A B hA => by simp [hΦ0 A B (Or.inl hA)])
    (fun A B hB => by simp [hΦ0 A B (Or.inr hB)]) 0 y
  exact this

theorem core {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (mk l l' : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hl0 : ∀ A C, (¬A.Finite ∨ ¬C.Finite) → l A C = 0) :
    2 * Ebr L β (fun A C => mk A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * l A C * l' A C) ≤
      Ebr L β (fun A C => mk A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * l A C ^ 2) +
      Ebr L β (fun A C => mk A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * l' A C ^ 2) := by
  let X : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞ :=
    fun A C => mk A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * l A C ^ 2
  let Y : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞ :=
    fun A C => mk A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * l' A C ^ 2
  let P : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞ :=
    fun A C => mk A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * l A C * l' A C
  have hX0 : ∀ A C, (¬A.Finite ∨ ¬C.Finite) → X A C = 0 := by
    intro A C h
    simp [X, hl0 A C h]
  have hrow : ∀ ω, 2 * Rrow L P ω ≤ Rrow L X ω + Rrow L Y ω := by
    intro ω
    unfold Rrow
    rw [← ENNReal.tsum_mul_left, ← tsum_add]
    refine tsum_le_tsum fun B => ?_
    have h := Auxiliary276.ennreal_amgm (l (cluster ω 0) B.1) (l' (cluster ω 0) B.1) 1 one_ne_zero
      ENNReal.one_ne_top
    simp only [one_mul, inv_one] at h
    calc 2 * (((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) * P (cluster ω 0) B.1)
        = ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) *
          (mk (cluster ω 0) B.1 * ((cluster ω 0).encard / B.1.encard) *
            (2 * (l (cluster ω 0) B.1 * l' (cluster ω 0) B.1))) := by
          simp only [P]; ring
      _ ≤ ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) *
          (mk (cluster ω 0) B.1 * ((cluster ω 0).encard / B.1.encard) *
            (l (cluster ω 0) B.1 ^ 2 + l' (cluster ω 0) B.1 ^ 2)) := by gcongr
      _ = _ := by simp only [X, Y]; ring
  have hmX : Measurable (Rrow L X) := measurable_Rrow L X hX0
  rw [Ebr_eq hβ, Ebr_eq hβ, Ebr_eq hβ]
  rw [← lintegral_add_left hmX]
  rw [← lintegral_const_mul' _ _ ENNReal.ofNat_ne_top]
  exact lintegral_mono hrow

end Auxiliary2977.MarkedPairSameEndDeletionProductBound

/-- Conditional form: the square bound `ana:pair-square` is an extra hypothesis. -/
theorem marked_pair_same_end_deletion_product_bound_of_inputs
    (h_marked_pair_deletion_square_bound : ∀ (C_f : ℝ) (_ : 0 ≤ C_f) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀)
    (_ : c₀ ≤ 1) (_ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
            ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
              E (fun A C => mark i j A C * ratio A C * loss m A C * loss m' A C) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca)) := by
  obtain ⟨τe₀, hτ, hτmain⟩ := h_marked_pair_deletion_square_bound C_f hC_f Cb CopAbs δ M c₀ K K'
    hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτ, ?_⟩
  intro τe h0 h1 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨C, hC, L₀, hmain⟩ := hτmain τe h0 h1 Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  refine ⟨C, hC, L₀, ?_⟩
  intro L hL T hT β hβ h1 h2 Site G χ ζ lam E Z ell loss ratio mark κ ca f hfinv hfbd hfsq i j hij m hm m' hm'
  have hkey := hmain L hL T hT β hβ h1 h2
  have sq1 : E (fun A C => mark i j A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) *
      loss m A C ^ 2) ≤ ENNReal.ofReal (C * lam ^ (1 + ca)) :=
    hkey f hfinv hfbd hfsq i j hij m hm
  have sq2 : E (fun A C => mark i j A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) *
      loss m' A C ^ 2) ≤ ENNReal.ofReal (C * lam ^ (1 + ca)) :=
    hkey f hfinv hfbd hfsq i j hij m' hm'
  have hl0 : ∀ n : ℕ, ∀ A C : Set Site, (¬A.Finite ∨ ¬C.Finite) → loss n A C = 0 := fun n A C h =>
    Auxiliary276.finLift2_zero (fun A' C' => ell n A' C' /
      ENNReal.ofReal (G * (volumeMoment L β n).toReal * A'.card)) A C h
  have hcore := Auxiliary2977.MarkedPairSameEndDeletionProductBound.core hβ (mark i j) (loss m) (loss m') (hl0 m)
  have hs1 : Auxiliary2977.MarkedPairSameEndDeletionProductBound.Ebr L β (fun A C => mark i j A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) *
      loss m A C ^ 2) / ENNReal.ofReal (G * χ ^ 2) ≤ ENNReal.ofReal (C * lam ^ (1 + ca)) := sq1
  have hs2 : Auxiliary2977.MarkedPairSameEndDeletionProductBound.Ebr L β (fun A C => mark i j A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) *
      loss m' A C ^ 2) / ENNReal.ofReal (G * χ ^ 2) ≤ ENNReal.ofReal (C * lam ^ (1 + ca)) := sq2
  show Auxiliary2977.MarkedPairSameEndDeletionProductBound.Ebr L β (fun A C => mark i j A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) *
      loss m A C * loss m' A C) / ENNReal.ofReal (G * χ ^ 2) ≤ _
  have h3 : 2 * (Auxiliary2977.MarkedPairSameEndDeletionProductBound.Ebr L β (fun A C => mark i j A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) *
      loss m A C * loss m' A C) / ENNReal.ofReal (G * χ ^ 2)) ≤
      2 * ENNReal.ofReal (C * lam ^ (1 + ca)) := by
    calc _ = (2 * Auxiliary2977.MarkedPairSameEndDeletionProductBound.Ebr L β (fun A C => mark i j A C * ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) *
          loss m A C * loss m' A C)) / ENNReal.ofReal (G * χ ^ 2) := by
          simp only [div_eq_mul_inv, mul_assoc]
      _ ≤ _ := by gcongr
      _ = _ := ENNReal.add_div
      _ ≤ ENNReal.ofReal (C * lam ^ (1 + ca)) + ENNReal.ofReal (C * lam ^ (1 + ca)) :=
          add_le_add hs1 hs2
      _ = _ := (two_mul _).symm
  exact (ENNReal.mul_le_mul_iff_right (by norm_num) (by simp)).1 h3

end Z6
