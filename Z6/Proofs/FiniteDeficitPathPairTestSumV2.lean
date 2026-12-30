module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.PairForcingControlsVarianceDeletionTerms
import all Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import all Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.TripleContactPairMoments

/-! # Finite sum of the path error pair tests -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2905

private abbrev Site := Fin 6 → ℤ
private abbrev Test := Set Site → Set Site → ℝ≥0∞

-- Pair additivity with the normalization used by the tests.
private theorem pair_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (d : ℝ≥0∞) (f g : Test) :
    Auxiliary282.pairE L β d (fun A F => f A F + g A F) =
      Auxiliary282.pairE L β d f + Auxiliary282.pairE L β d g := by
  unfold Auxiliary282.pairE
  rw [← ENNReal.add_div]
  congr 1
  simp only [mul_add]
  exact Auxiliary45.rootBracket_pair_add hβ
    (fun A F => (A.encard : ℝ≥0∞) * (F.encard : ℝ≥0∞) * mergeRate L A F * f A F)
    (fun A F => (A.encard : ℝ≥0∞) * (F.encard : ℝ≥0∞) * mergeRate L A F * g A F)

private theorem lift_abs_sq (f : Finset Site → ℝ) (A : Set Site) :
    finLift (fun F => ENNReal.ofReal |f F|) A ^ 2 =
      finLift (fun F => ENNReal.ofReal (f F ^ 2)) A := by
  by_cases hA : A.Finite
  · obtain ⟨F, rfl⟩ := hA.exists_finset_coe
    simp only [finLift_coe, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs]
  · simp [finLift, hA]

private theorem order_one_or_two (p : Fin 2) : p.val + 1 = 1 ∨ p.val + 1 = 2 := by
  have := p.isLt
  omega

private theorem loss_eq
    (hdelp : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset (Fin 6 → ℤ)) (_hAC : Disjoint A C) (m : ℕ) (_hm : 1 ≤ m),
    let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
    let Lm := ℓ.toReal / normalizer
    let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
    (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
    ℓ < ⊤ ∧
    Summable (fun x => attachWeight L A x *
      ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
    ℓ.toReal = ∑' x, attachWeight L A x *
      ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
    0 ≤ ℓ.toReal ∧
    mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
    (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (m : ℕ) (hm : m = 1 ∨ m = 2) (A F : Set Site) (hA : A.Nonempty) (hAF : Disjoint A F) :
    finLift (fun A' => finLift (fun F' => ENNReal.ofReal (contactLoss L β m A' F')) F) A =
      finLift (fun A' => finLift (fun F' =>
        (∑' x : Site, ENNReal.ofReal (attachWeight L A' x) *
          (offMoment L β A' m x - offMoment L β (A' ∪ F') m x)) /
          ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) F) A := by
  by_cases hAfin : A.Finite
  · obtain ⟨A', rfl⟩ := hAfin.exists_finset_coe
    by_cases hFfin : F.Finite
    · obtain ⟨F', rfl⟩ := hFfin.exists_finset_coe
      have hm₁ : 1 ≤ m := by omega
      have hdel := hdelp L hL β hβ A' F'
        (Finset.disjoint_coe.mp hAF) m hm₁
      have hell : ENNReal.ofReal (contactLossNum L β m A' F') =
          ∑' x : Site, ENNReal.ofReal (attachWeight L A' x) *
            (offMoment L β A' m x - offMoment L β (A' ∪ F') m x) := by
        rw [← show ((∑' x : Site, ENNReal.ofReal (attachWeight L A' x) *
            (offMoment L β A' m x - offMoment L β (A' ∪ F') m x)).toReal) =
            contactLossNum L β m A' F' from hdel.2.2.2.1]
        exact ENNReal.ofReal_toReal hdel.2.1.ne
      have hcard : (0 : ℝ) < A'.card := by
        exact_mod_cast (show A'.Nonempty by simpa using hA).card_pos
      have hχ : 0 < chiReal L β := Auxiliary214.chiReal_pos' hβ
      have hζ : 0 < zetaReal L β := Auxiliary214.zetaReal_pos' hβ
      have hden : 0 < flowG L β * chiReal L β * zetaReal L β ^ (m - 1) * A'.card := by
        positivity
      simp only [finLift_coe, contactLoss]
      rw [ENNReal.ofReal_div_of_pos hden, hell, Auxiliary282.volumeMoment_toReal_eq hβ m hm]
      congr 2
      ring
    · simp [finLift, hFfin]
  · simp [finLift, hAfin]

end Auxiliary2905

open Auxiliary2905 in
theorem finite_deficit_path_pair_test_sum_of_inputs_v2
    (h_positive_pair_forcing_bounds : ∀ (C_f : ℝ) (_hC_f : 0 ≤ C_f) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀)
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
              ENNReal.ofReal (C * lam ^ (1 + ca))))
    (h_exterior_deletion_loss_nonneg : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A C : Finset (Fin 6 → ℤ)) (_hAC : Disjoint A C) (m : ℕ) (_hm : 1 ≤ m),
    let ℓ := ∑' x, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A m x - offMoment L β (A ∪ C) m x)
    let normalizer := flowG L β * (volumeMoment L β m).toReal * A.card
    let Lm := ℓ.toReal / normalizer
    let Y := (mergeRate L A C).toReal / (flowG L β * chiReal L β)
    (∀ x, offMoment L β (A ∪ C) m x ≤ offMoment L β A m x ∧ offMoment L β A m x < ⊤) ∧
    ℓ < ⊤ ∧
    Summable (fun x => attachWeight L A x *
      ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal)) ∧
    ℓ.toReal = ∑' x, attachWeight L A x *
      ((offMoment L β A m x).toReal - (offMoment L β (A ∪ C) m x).toReal) ∧
    0 ≤ ℓ.toReal ∧
    mergeRate L A C < ⊤ ∧ Y * (flowG L β * chiReal L β) = (mergeRate L A C).toReal ∧
    (A.Nonempty → 0 ≤ Lm ∧ Lm * normalizer = ℓ.toReal))
    (h_attachment_row_marginal_and_loss_bounds :
      ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let G := flowG L β
            let χ := chiReal L β
            let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                    mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
            (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
              attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
            (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
              volumeBiased L β (attachmentRow L β f) = pair f) ∧
            ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
              attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :

    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let lam := flowLambda L β
        let pair (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' F : {F : Set Site // F ∈ clusters ω ∧ F ≠ A},
              (A.encard : ℝ≥0∞) * (F.val.encard : ℝ≥0∞) * mergeRate L A F * f A F) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A F : Set Site) := mergeRate L A F / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let loss (m : ℕ) (A F : Set Site) :=
          finLift (fun A' => finLift (fun F' => ENNReal.ofReal (contactLoss L β m A' F')) F) A
        let test (q : Fin 3) (k : EuclideanSpace ℝ (Fin 6)) (A : Set Site) :=
          let θ : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
          if q = 0 then finLift (fun A' => ENNReal.ofReal |attachRate L β 1 A' - 1|) A
          else if q = 1 then
            let D := attachRate L β 2
            finLift (fun A' => ENNReal.ofReal |D A' - volumeBiasedReal L β (finLift D)|) A
          else ‖markResidual L β θ A‖ₑ
        let Tsum (k : EuclideanSpace ℝ (Fin 6)) :=
          ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i.val + j.val ≤ 2),
            ∑ p : Fin 2, ∑ p' : Fin 2, ∑ q : Fin 3,
              pair (fun A F => Z A ^ i.val * Z F ^ j.val *
                (Y A F * (test q k A + loss (p.val + 1) A F) +
                (test q k F + loss (p.val + 1) F A) * loss (p'.val + 1) A F +
                (A.encard : ℝ≥0∞) / (F.encard : ℝ≥0∞) *
                  loss (p.val + 1) A F * loss (p'.val + 1) A F))
        let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
        (⨆ k : {k : EuclideanSpace ℝ (Fin 6) // ‖k‖ * corrLength L β ≤ 1}, Tsum k.val) ≤
          ENNReal.ofReal (C * lam ^ (1 + ca)) := by
  classical
  obtain ⟨τ₀, hτ₀, hpos⟩ :=
    h_positive_pair_forcing_bounds 3 (by norm_num) Cb CopAbs δ M c₀ K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τ₀, hτ₀, ?_⟩
  intro τe hτe hτ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cp, hCp, Lp, hp⟩ := hpos τe hτe hτ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨_, _, hrows⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨Lr, hr⟩ := hrows δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨432 * Cp, by positivity, 1 + ⌈c₀⁻¹⌉₊ + Lp + Lr, ?_⟩
  intro L hlarge T HS β hβ hs hT S G χ lam pair Y Z loss test Tsum ca
  have H := HS.1
  have hL : 1 ≤ L := by omega
  have hLc : ⌈c₀⁻¹⌉₊ ≤ L := by omega
  have hLp : Lp ≤ L := by omega
  have hLr : Lr ≤ L := by omega
  have ⟨hlam, hlam₁⟩ := Auxiliary242.lambda_le_one hL hLc H hβ hs hT
  have hG : 0 < G := Auxiliary282.flowG_pos_stopped hL H hβ hs hT
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hs' : entryS0 L / 2 ≤ flowTime L β := by linarith [Auxiliary269.one_le_entryS0 hL]
  have hvar := (H.1.2.2.2 β β.coe_nonneg hβ' hs' hT).2.2.2.1
  rw [Real.toNNReal_coe] at hvar
  have hη₁ : eta1 L β ≤ ENNReal.ofReal lam :=
    le_trans le_self_add (le_trans le_self_add hvar)
  have hη₂ : eta2 L β ≤ ENNReal.ofReal lam :=
    le_trans le_add_self (le_trans le_self_add hvar)
  have hmark_var (θ : UnitAddTorus (Fin 6)) :
      markVariance L β θ ≤ ENNReal.ofReal lam :=
    (le_iSup (markVariance L β) θ).trans (le_trans le_add_self hvar)
  have hrate (m : ℕ) (hm : m = 1 ∨ m = 2) (A : Finset Site) :
      attachRate L β m A ∈ Set.Icc 0 G⁻¹ := by
    refine ⟨div_nonneg ENNReal.toReal_nonneg (by positivity), ?_⟩
    by_cases hA : A.Nonempty
    · exact ((hr L hLr T H β hβ hs hT).2.2 A ∅ m hA (by simp) hm).1
    · rw [Finset.not_nonempty_iff_eq_empty.mp hA]
      simpa [attachRate] using inv_nonneg.mpr hG.le
  have hlift_rate (m : ℕ) (hm : m = 1 ∨ m = 2) (A : Set Site) :
      finLift (attachRate L β m) A ∈ Set.Icc 0 G⁻¹ := by
    by_cases hA : A.Finite
    · obtain ⟨F, rfl⟩ := hA.exists_finset_coe
      simpa only [finLift_coe] using hrate m hm F
    · simp [finLift, hA, inv_nonneg.mpr hG.le]
  have hmean₁ := Auxiliary154.attach_mean hL hβ
  have hinv : 1 ≤ G⁻¹ := by
    have h := (Auxiliary1046.mean_mem_Icc hβ _ (hlift_rate 1 (Or.inl rfl))).2
    rwa [hmean₁] at h
  have hmean₂ := Auxiliary1046.mean_mem_Icc hβ _ (hlift_rate 2 (Or.inr rfl))

  
  let ell (m : ℕ) (A F : Finset Site) :=
    ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A m x - offMoment L β (A ∪ F) m x)
  let forcingLoss (m : ℕ) (A F : Set Site) :=
    finLift (fun A' => finLift (fun F' =>
      ell m A' F' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) F) A
  have hloss (m : ℕ) (hm : m = 1 ∨ m = 2) (A F : Set Site)
      (hA : A.Nonempty) (hAF : Disjoint A F) : loss m A F = forcingLoss m A F :=
    loss_eq h_exterior_deletion_loss_nonneg hL hβ hG m hm A F hA hAF

  let b := ENNReal.ofReal (Cp * lam ^ (1 + ca))
  have hmixed : ENNReal.ofReal (Cp * lam ^ (1 + (1 / 200 : ℝ))) ≤ b := by
    apply ENNReal.ofReal_le_ofReal
    apply mul_le_mul_of_nonneg_left _ hCp.le
    exact Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (by dsimp [ca]; norm_num)
  have hp := (hp L hLp T HS β hβ hs hT).1
  refine iSup_le fun k => ?_
  let θ := Auxiliary541.angle k.val
  let f (q : Fin 3) : Finset Site → ℝ≥0∞ :=
    if q = 0 then fun A => ENNReal.ofReal |attachRate L β 1 A - 1|
    else if q = 1 then fun A => ENNReal.ofReal |centredD2 L β A|
    else fun A => ‖markResidual L β θ (A : Set Site)‖ₑ
  have hf_eq (q : Fin 3) (A : Set Site) : finLift (f q) A = test q k.val A := by
    by_cases hq₀ : q = 0
    · simp only [f, test, ite_eq_left hq₀]
    · by_cases hq₁ : q = 1
      · simp only [f, test, ite_eq_right hq₀, ite_eq_left hq₁]
        rfl
      · simp only [f, test, ite_eq_right hq₀, ite_eq_right hq₁]
        exact Auxiliary1046.finLift_residual_norm θ A
  have hf_trans (q : Fin 3) (A : Set Site) (x : Site) :
      finLift (f q) ((fun a : Site => x + a) '' A) = finLift (f q) A := by
    simpa only [add_comm x] using Auxiliary227.finLift_image (f q) (fun F z => by
      by_cases hq₀ : q = 0
      · simp only [f, ite_eq_left hq₀, Auxiliary1046.attachRate_translate]
      · by_cases hq₁ : q = 1
        · simp only [f, ite_eq_right hq₀, ite_eq_left hq₁, centredD2, Auxiliary1046.attachRate_translate]
        · simpa only [f, ite_eq_right hq₀, ite_eq_right hq₁] using Auxiliary1046.residual_norm_translate hL hβ θ F z)
      A x
  have hf_bound (q : Fin 3) (A : Finset Site) :
      f q A ≤ ENNReal.ofReal (3 / G) := by
    by_cases hq₀ : q = 0
    · simp only [f, ite_eq_left hq₀]
      apply ENNReal.ofReal_le_ofReal
      rw [abs_le, div_eq_mul_inv]
      have ⟨hlo, hhi⟩ := hrate 1 (Or.inl rfl) A
      constructor <;> linarith
    · by_cases hq₁ : q = 1
      · simp only [f, ite_eq_right hq₀, ite_eq_left hq₁, centredD2]
        apply ENNReal.ofReal_le_ofReal
        rw [abs_le, div_eq_mul_inv]
        have ⟨hlo, hhi⟩ := hrate 2 (Or.inr rfl) A
        have ⟨hlo', hhi'⟩ := hmean₂
        constructor <;> linarith
      · simp only [f, ite_eq_right hq₀, ite_eq_right hq₁, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (Auxiliary541.mark hL hβ hG k.val k.property A)
  have hf_var (q : Fin 3) : volumeBiased L β (fun A => finLift (f q) A ^ 2) ≤
      ENNReal.ofReal lam := by
    by_cases hq₀ : q = 0
    · simpa only [f, ite_eq_left hq₀, lift_abs_sq, eta1, hmean₁] using hη₁
    · by_cases hq₁ : q = 1
      · simpa only [f, ite_eq_right hq₀, ite_eq_left hq₁, lift_abs_sq, eta2] using hη₂
      · simp only [f, ite_eq_right hq₀, ite_eq_right hq₁]
        simp_rw [Auxiliary1046.finLift_residual_norm θ]
        exact hmark_var θ

  have hterm (i j : Fin 3) (hij : i.val + j.val ≤ 2) (p p' : Fin 2) (q : Fin 3) :
      pair (fun A F => Z A ^ i.val * Z F ^ j.val *
        (Y A F * (test q k.val A + loss (p.val + 1) A F) +
        (test q k.val F + loss (p.val + 1) F A) * loss (p'.val + 1) A F +
        (A.encard : ℝ≥0∞) / (F.encard : ℝ≥0∞) *
          loss (p.val + 1) A F * loss (p'.val + 1) A F)) ≤ 4 * b := by
    let m := p.val + 1
    let m' := p'.val + 1
    have hm : m = 1 ∨ m = 2 := order_one_or_two p
    have hm' : m' = 1 ∨ m' = 2 := order_one_or_two p'
    let W (A F : Set Site) := Z A ^ i.val * Z F ^ j.val
    let near : Test := fun A F => W A F * Y A F * (finLift (f q) A + forcingLoss m A F)
    let far : Test := fun A F => W A F * finLift (f q) F * forcingLoss m' A F
    let cross : Test := fun A F => W A F * forcingLoss m F A * forcingLoss m' A F
    let edge : Test := fun A F => W A F * ((A.encard : ℝ≥0∞) / (F.encard : ℝ≥0∞)) *
      forcingLoss m A F * forcingLoss m' A F
    have hforce := hp (f q) (hf_trans q) (fun A _ => hf_bound q A) (hf_var q) i.val j.val hij
    have hnear : pair near ≤ b := (hforce m hm m' hm').1
    have hfar : pair far ≤ b := (hforce m' hm' m hm).2.1.trans hmixed
    have hcross : pair cross ≤ b := (hforce m hm m' hm').2.2.2.1
    have hedge : pair edge ≤ b := (hforce m hm m' hm').2.2.2.2
    calc
      _ ≤ pair near + pair far + pair cross + pair edge := by
        let d := ENNReal.ofReal (G * χ ^ 2)
        have hpair (g : Test) : pair g = Auxiliary282.pairE L β d g := by
          unfold Auxiliary282.pairE
          rfl
        simp only [hpair, ← pair_add hβ]
        refine Auxiliary282.pairE_mono_on fun ω F hF hne => ?_
        have hAF := Auxiliary282.pair_disjoint ω F hF hne
        have hA₀ : (cluster ω 0).Nonempty := ⟨0, mem_cluster_self ω 0⟩
        have hF₀ : F.Nonempty := by
          obtain ⟨x, rfl⟩ := hF
          exact ⟨x, mem_cluster_self ω x⟩
        rw [← hf_eq q (cluster ω 0), ← hf_eq q F,
          hloss m hm _ _ hA₀ hAF, hloss m hm _ _ hF₀ hAF.symm, hloss m' hm' _ _ hA₀ hAF]
        exact le_of_eq (by
          simp only [near, far, cross, edge, W, mul_add, add_mul, mul_assoc, add_assoc])
      _ ≤ b + b + b + b := add_le_add (add_le_add (add_le_add hnear hfar) hcross) hedge
      _ = 4 * b := by ring

  have hsum : Tsum k.val ≤
      ∑ _i : Fin 3, ∑ _j : Fin 3, ∑ _p : Fin 2, ∑ _p' : Fin 2, ∑ _q : Fin 3, 4 * b := by
    dsimp only [Tsum]
    refine Finset.sum_le_sum fun i _ => ?_
    refine le_trans (Finset.sum_le_sum (fun j hj => ?_))
      (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => bot_le))
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun p' _ =>
      Finset.sum_le_sum fun q _ => hterm i j (Finset.mem_filter.mp hj).2 p p' q
  calc
    Tsum k.val ≤ _ := hsum
    _ = (432 : ℝ≥0∞) * b := by
      simp only [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, Fintype.card_fin]
      norm_num [← mul_assoc]
    _ = _ := by
      dsimp only [b]
      rw [show (432 : ℝ≥0∞) = ENNReal.ofReal 432 by norm_num,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 432), mul_assoc]

end Z6
