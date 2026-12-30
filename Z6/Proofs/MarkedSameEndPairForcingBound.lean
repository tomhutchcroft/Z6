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
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Marked same-end pair forcing bound

The pair bracket is additive because the loss part vanishes on pairs with an infinite cluster,
which makes its row measurable.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2977
namespace MarkedSameEndPairForcingBound

noncomputable def aux25_pairBr (L : ℕ) (β : ℝ≥0)
    (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β (fun ω A =>
    ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
      (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A C * Φ A C)

noncomputable def aux25_rowB (L : ℕ) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (ω : Bond → Bool) : ℝ≥0∞ :=
  ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ cluster ω 0},
    ((B.1.encard : ℝ≥0∞) * mergeRate L (cluster ω 0) B.1) * Φ (cluster ω 0) B.1

theorem aux25_pairBr_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    aux25_pairBr L β Φ = ∫⁻ ω, aux25_rowB L Φ ω ∂percolationMeasure L β :=
  (Auxiliary45.lintegral_pair_row_eq_rootBracket hβ Φ).symm

theorem aux25_rowB_eq_tsum (L : ℕ) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (ω : Bond → Bool) :
    aux25_rowB L Φ ω = ∑' y : Fin 6 → ℤ, if cluster ω y = cluster ω 0 then 0 else
      mergeRate L (cluster ω 0) (cluster ω y) * Φ (cluster ω 0) (cluster ω y) := by
  rw [Auxiliary45.tsum_cluster_partition_except ω (cluster ω 0)
    (fun B => mergeRate L (cluster ω 0) B * Φ (cluster ω 0) B)]
  unfold aux25_rowB
  exact tsum_congr fun B => mul_assoc _ _ _

theorem aux25_measurable_rowB (L : ℕ) (Φ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hΦ0 : ∀ A C, ¬A.Finite ∨ ¬C.Finite → Φ A C = 0) : Measurable (aux25_rowB L Φ) := by
  have : aux25_rowB L Φ = fun ω => ∑' y : Fin 6 → ℤ, if cluster ω y = cluster ω 0 then 0 else
      mergeRate L (cluster ω 0) (cluster ω y) * Φ (cluster ω 0) (cluster ω y) :=
    funext (aux25_rowB_eq_tsum L Φ)
  rw [this]
  refine Measurable.tsum fun y => ?_
  have := Auxiliary45.measurable_pair_of_zero_infinite
    (fun A B => if B = A then 0 else mergeRate L A B * Φ A B)
    (fun A B hA => by simp [hΦ0 A B (Or.inl hA)])
    (fun A B hB => by simp [hΦ0 A B (Or.inr hB)]) 0 y
  exact this

theorem aux25_pairBr_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Φ Ψ : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hΨ : ∀ A C, ¬A.Finite ∨ ¬C.Finite → Ψ A C = 0) :
    aux25_pairBr L β (fun A C => Φ A C + Ψ A C) = aux25_pairBr L β Φ + aux25_pairBr L β Ψ := by
  have hadd : ∀ ω, aux25_rowB L (fun A C => Φ A C + Ψ A C) ω = aux25_rowB L Φ ω + aux25_rowB L Ψ ω := by
    intro ω
    unfold aux25_rowB
    rw [← tsum_add]
    exact tsum_congr fun B => mul_add _ _ _
  rw [aux25_pairBr_eq hβ, aux25_pairBr_eq hβ, aux25_pairBr_eq hβ]
  simp_rw [hadd]
  exact lintegral_add_right _ (aux25_measurable_rowB L Ψ hΨ)

end MarkedSameEndPairForcingBound
end Auxiliary2977

theorem marked_same_end_pair_forcing_bound_of_inputs
    (h_marked_same_end_pair_test_contact_bound : ∀ (C_f : ℝ) (_hC_f : 0 ≤ C_f)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8),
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
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          let D₁ := finLift (attachRate L β 1)
          let κ : ℝ := (1 / 250 : ℝ) / 8
          let ca := κ / 4
          ∀ f : Finset Site → ℝ≥0∞,
            (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
            (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
            volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal lam →
            let q := finLift (fun A => R A (Y A))
            let Q₂ := volumeBiased L β (fun A => q A ^ 2)
            E (fun A C => finLift f A * Y A C) = volumeBiased L β (fun A => finLift f A * q A) ∧
            Q₂ ≤ E (fun A C => ENNReal.ofReal (D₁ A) * Y A C ^ 2) ∧
            E (fun A C => ENNReal.ofReal (D₁ A) * Y A C ^ 2) ≤ ENNReal.ofReal (C * lam ^ (1 + κ)) ∧
            E (fun A C => finLift f A * Y A C) ≤
              ENNReal.ofReal (C * lam ^ ((1 + κ) / 2)) *
                (volumeBiased L β (fun A => finLift f A ^ 2)) ^ (1 / 2 : ℝ) ∧
            E (fun A C => finLift f A * Y A C) ≤ ENNReal.ofReal (C * lam ^ (1 + κ / 2)) ∧
            ∀ i j : ℕ, i + j ≤ 2 →
              E (fun A C => mark i j A C * finLift f A * Y A C) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca)))
    (h_fixed_volume_mark_pair_contact_loss_bound : ∀ (i j : ℕ) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8)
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
                ENNReal.ofReal (C * lam ^ (1 + ca)) := by
  have hl := fun i j => h_fixed_volume_mark_pair_contact_loss_bound i j Cb CopAbs δ M c₀ K K' hc₀
    hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth
  choose! τ0 hτ0 using hl
  have hne : (Finset.range 3 ×ˢ Finset.range 3).Nonempty := ⟨(0, 0), by simp⟩
  refine ⟨(Finset.range 3 ×ˢ Finset.range 3).inf' hne (fun x : ℕ × ℕ => τ0 x.1 x.2), ?_, ?_⟩
  · exact (Finset.lt_inf'_iff hne).2 fun x _ => (hτ0 x.1 x.2).1
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Ct, hCt, Lt, hT⟩ := h_marked_same_end_pair_test_contact_bound C_f hC_f δ M c₀ K K' hc₀
    hc₀₁ hδ
  have hl2 := fun (i j : ℕ) (hi : i < 3) (hj : j < 3) =>
    (hτ0 i j).2 τe hτe (hτle.trans (Finset.inf'_le (fun x : ℕ × ℕ => τ0 x.1 x.2)
      (by simp only [Finset.mem_product, Finset.mem_range]; exact ⟨hi, hj⟩ :
        (i, j) ∈ Finset.range 3 ×ˢ Finset.range 3))) Klook profileOrder rowContactOrder
      rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
      Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
  choose! Cl hCl Ll hLl using hl2
  have hsum0 : 0 ≤ ∑ x ∈ Finset.range 3 ×ˢ Finset.range 3, Cl x.1 x.2 :=
    Finset.sum_nonneg fun x hx => by
      simp only [Finset.mem_product, Finset.mem_range] at hx
      exact (hCl x.1 x.2 hx.1 hx.2).le
  refine ⟨Ct + ∑ x ∈ Finset.range 3 ×ˢ Finset.range 3, Cl x.1 x.2,
    add_pos_of_pos_of_nonneg hCt hsum0, Lt + ∑ x ∈ Finset.range 3 ×ˢ Finset.range 3, Ll x.1 x.2, ?_⟩
  intro L hL T hS β hβ hs hT' Site G χ ζ lam E Y Z ell loss mark κ ca f hfinv hfb hfvb i j hij m hm
  have hi : i < 3 := by omega
  have hj : j < 3 := by omega
  have hmem : (i, j) ∈ Finset.range 3 ×ˢ Finset.range 3 := by
    simp only [Finset.mem_product, Finset.mem_range]; exact ⟨hi, hj⟩
  have hCle : Cl i j ≤ ∑ x ∈ Finset.range 3 ×ˢ Finset.range 3, Cl x.1 x.2 := by
    have := Finset.single_le_sum (s := Finset.range 3 ×ˢ Finset.range 3)
      (f := fun x : ℕ × ℕ => Cl x.1 x.2) (fun x hx => by
        simp only [Finset.mem_product, Finset.mem_range] at hx
        exact (hCl x.1 x.2 hx.1 hx.2).le) hmem
    simpa using this
  have hLle : Ll i j ≤ L := by
    have := Finset.single_le_sum (s := Finset.range 3 ×ˢ Finset.range 3)
      (f := fun x : ℕ × ℕ => Ll x.1 x.2) (fun x _ => Nat.zero_le _) hmem
    simp only at this
    omega
  have hLt : Lt ≤ L := by omega
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hlam : 0 ≤ flowLambda L β := Auxiliary274.flowLambda_nonneg L β hχ
  have htest := hT L hLt T hS.1 β hβ hs hT' f hfinv hfb hfvb
  dsimp only at htest
  have hf1 := htest.2.2.2.2.2 i j hij
  have hloss := hLl i j hi hj L hLle T hS β hβ hs hT'
  dsimp only at hloss
  have hf2 := hloss m hm
  have hl0 : ∀ A C : Set (Fin 6 → ℤ), (¬A.Finite ∨ ¬C.Finite) → loss m A C = 0 := fun A C h =>
    Auxiliary276.finLift2_zero (fun A' C' => ell m A' C' /
      ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) A C h
  have hEdef : ∀ g : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
      E g = Auxiliary2977.MarkedSameEndPairForcingBound.aux25_pairBr L β g /
        ENNReal.ofReal (G * χ ^ 2) := fun g => rfl
  have hsplit : E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) =
      E (fun A C => mark i j A C * finLift f A * Y A C) +
        E (fun A C => mark i j A C * Y A C * loss m A C) := by
    simp only [hEdef]
    have e : (fun A C : Set (Fin 6 → ℤ) => mark i j A C * Y A C * (finLift f A + loss m A C)) =
        fun A C => mark i j A C * finLift f A * Y A C + mark i j A C * Y A C * loss m A C := by
      funext A C; ring
    rw [e, Auxiliary2977.MarkedSameEndPairForcingBound.aux25_pairBr_add hβ _ _
      (fun A C h => by simp [hl0 A C h]), ENNReal.add_div]
  rw [hsplit]
  refine (add_le_add hf1 hf2).trans ?_
  have hx : 0 ≤ lam ^ (1 + ca) := Real.rpow_nonneg hlam _
  rw [← ENNReal.ofReal_add (by have := hCt.le; positivity)
    (by have := (hCl i j hi hj).le; positivity)]
  apply ENNReal.ofReal_le_ofReal
  show Ct * lam ^ (1 + ca) + Cl i j * lam ^ (1 + ca) ≤
    (Ct + ∑ x ∈ Finset.range 3 ×ˢ Finset.range 3, Cl x.1 x.2) * lam ^ (1 + ca)
  rw [add_mul]
  have := mul_le_mul_of_nonneg_right hCle hx
  linarith

end Z6

end
