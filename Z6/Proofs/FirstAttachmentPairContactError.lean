module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
import Z6.Assembly.AttachmentNormalization
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureSeedPairMassErrorAux
import Z6.Proofs.ConditionalContactRowSecondMoment
import Z6.Proofs.MarkedMixedEndPairForcingBound
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.UnmarkedFirstPairContactLossBound

/-!
# First attachment pair contact error

The row marginal turns the centered term into a volume-biased product. Cauchy–Schwarz pairs the
row second moment with the provisional variance bound. For the loss term we apply the unmarked
first pair contact loss estimate to the weighted contact bound and the deletion mean identity.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1043

open Auxiliary60 (pairEval)

private theorem pair_split {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Y F H : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :
    pairEval L β (fun A C => Y A C * (F A C + H A C)) =
      pairEval L β (fun A C => Y A C * F A C) +
      pairEval L β (fun A C => Y A C * H A C) := by
  unfold pairEval
  rw [← ENNReal.add_div]
  congr 1
  simp only [mul_add]
  exact Auxiliary45.rootBracket_pair_add hβ
    (fun A C => (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C * (Y A C * F A C))
    (fun A C => (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C * (Y A C * H A C))

private theorem row_factor {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (Y : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) (g : Set (Fin 6 → ℤ) → ℝ)
    (hrow : ∀ f, volumeBiased L β (attachmentRow L β f) = pairEval L β f) :
    pairEval L β (fun A C => Y A C * ENNReal.ofReal (g A)) =
      volumeBiased L β (fun A => attachmentRow L β Y A * ENNReal.ofReal (g A)) := by
  rw [← hrow, Auxiliary214.volumeBiased_eq_tsum hβ, Auxiliary214.volumeBiased_eq_tsum hβ]
  refine tsum_congr fun A => congrArg (_ * ·) ?_
  rw [attachmentRow_coe, attachmentRow_coe, mul_comm _ (ENNReal.ofReal (g A))]
  exact Auxiliary301.num_mul_const L β A (Y A) _ _ ENNReal.ofReal_ne_top

private theorem product_bound {x : ℝ≥0∞} {C lam κ : ℝ}
    (hC : 0 < C) (hlam : 0 ≤ lam) (hκ : 0 < κ)
    (hx : x ^ 2 ≤ ENNReal.ofReal (C * lam ^ (1 + κ)) * ENNReal.ofReal lam) :
    x ≤ ENNReal.ofReal (Real.sqrt C * lam ^ (1 + κ / 2)) := by
  have hp : lam ^ (1 + κ) * lam = (lam ^ (1 + κ / 2)) ^ 2 := by
    rw [sq, ← Real.rpow_add' hlam (by positivity),
      show 1 + κ / 2 + (1 + κ / 2) = 1 + κ + 1 by ring,
      Real.rpow_add' (y := 1 + κ) (z := 1) hlam (by positivity), Real.rpow_one]
  have hs : x ^ 2 ≤ ENNReal.ofReal (Real.sqrt C * lam ^ (1 + κ / 2)) ^ 2 := by
    rw [← ENNReal.ofReal_pow (by positivity), mul_pow, Real.sq_sqrt hC.le,
      ← hp, ← mul_assoc, ENNReal.ofReal_mul (by positivity)]
    exact hx
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_two] at hs
  have h := ENNReal.rpow_le_rpow hs (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [← ENNReal.rpow_mul, mul_one_div_cancel (two_ne_zero : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one] using h

end Auxiliary1043

set_option linter.unusedVariables false in
theorem first_attachment_pair_contact_error_of_inputs
    (h_conditional_contact_row_second_moment : ∀
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          let κ : ℝ := (1 / 250 : ℝ) / 8
          volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤
            ENNReal.ofReal (C * lam ^ (1 + κ)))
    (h_pair_first_deletion_mean_identity : ∀
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
    ∃ L₀ : ℕ,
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
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let e := E (loss 1)
          let q := lossQ L β / (G ^ 2 * χ ^ 3)
          let rhs := (eta1 L β).toReal - (gRate L β + (lossP L β).toReal / (G ^ 2 * χ ^ 3)) / 2
          e < ⊤ ∧ lossP L β < ⊤ ∧
          Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
            ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
          e.toReal = q ∧ q = rhs ∧ rhs ≤ 3 * lam)
    (h_pair_weighted_attachment_contact_bound : ∀
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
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
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let κ : ℝ := (1 / 250 : ℝ) / 8
          E (fun A C => Y A C * (ENNReal.ofReal |D 1 A - 1| + loss 1 A C)) ≤
            ENNReal.ofReal (C * lam ^ (1 + κ / 2)) := by
  obtain ⟨Cq, hCq, Lq, hq⟩ :=
    h_conditional_contact_row_second_moment δ M c₀ K K' hc₀ hc₀₁ hδ
  -- The weighted hypothesis of the loss estimate is exactly the pair contact bound.
  obtain ⟨Cl, hCl, Ll, hl⟩ := unmarked_first_pair_contact_loss_bound_of_inputs
    h_pair_weighted_attachment_contact_bound h_pair_first_deletion_mean_identity
    h_attachment_row_marginal_and_loss_bounds δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨_, _, hrows⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨Lr, hr⟩ := hrows δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨Real.sqrt Cq + Cl, by positivity, max (max Lq Ll) (max Lr 1), ?_⟩
  intro L hL T H β hβ hs ht Site G χ lam E Y D ell loss κ
  simp only [max_le_iff] at hL
  obtain ⟨⟨hLq, hLl⟩, hLr, hL1⟩ := hL
  have hlam : 0 ≤ lam := Auxiliary274.flowLambda_nonneg L β (Auxiliary214.chiReal_pos' hβ)
  have hη : eta1 L β ≤ ENNReal.ofReal lam := by
    have hs' : entryS0 L / 2 ≤ flowTime L β :=
      (half_le_self (show 0 ≤ entryS0 L from sq_nonneg _)).trans hs
    have h := (H.1.2.2.2 β β.coe_nonneg (by simpa using hβ) hs' ht).2.2.2.1
    rw [Real.toNNReal_coe] at h
    exact le_self_add.trans (le_self_add.trans h)
  let q := attachmentRow L β Y
  let g (A : Set Site) := |D 1 A - 1|
  have hq₂ : volumeBiased L β (fun A => q A ^ 2) ≤
      ENNReal.ofReal (Cq * lam ^ (1 + κ)) := by
    have h := hq L hLq T H β hβ hs ht
    dsimp only at h
    rw [Auxiliary214.volumeBiased_eq_tsum hβ] at h ⊢
    simpa only [q, attachmentRow, finLift_coe] using h
  have hg₂ : volumeBiased L β (fun A => ENNReal.ofReal (g A) ^ 2) ≤
      ENNReal.ofReal lam := by
    rw [eta1, (attachment_normalization hL1 hβ).2.2.2.1] at hη
    rw [Auxiliary214.volumeBiased_eq_tsum hβ] at hη ⊢
    simpa only [g, D, finLift_coe, ← ENNReal.ofReal_pow (abs_nonneg _), sq_abs] using hη
  have hcenter : E (fun A C => Y A C * ENNReal.ofReal (g A)) ≤
      ENNReal.ofReal (Real.sqrt Cq * lam ^ (1 + κ / 2)) := by
    refine (Auxiliary1043.row_factor hβ Y g (hr L hLr T H β hβ hs ht).2.1).trans_le ?_
    apply Auxiliary1043.product_bound hCq hlam (by norm_num [κ])
    exact (Auxiliary214.volumeBiased_cs hβ q (fun A => ENNReal.ofReal (g A))).trans
      (mul_le_mul' hq₂ hg₂)
  obtain ⟨hcs, hloss⟩ := hl L hLl T H β hβ hs ht
  rw [add_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
  exact (Auxiliary1043.pair_split hβ Y (fun A _ => ENNReal.ofReal (g A)) (loss 1)).trans_le
    (add_le_add hcenter (hcs.trans hloss))

end Z6

end
