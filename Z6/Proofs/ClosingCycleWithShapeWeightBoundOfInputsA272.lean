module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Assembly.ClosingCycleShapeMomentBounds
public import Z6.Proofs.PathDeficitsLeClosingCycleAux
import Z6.Foundations.FlowVariables
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.SeparatedTripleContactInitialValue
import all Z6.Proofs.CappedClosingCycleParityBoundAux
import all Z6.Proofs.CappedClosingCycleParityBound
import Z6.Evolution.FutureVolumeExteriorFormulaAux
/-!
# Removing the shape cap on the closing cycle

loss:closure
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2395
open Auxiliary576 in
theorem closing_expansion {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (R : ℕ) [NeZero R]
    (w : Finset (Fin 6 → ℤ) → ℝ≥0∞) :
    closingCycleFunctional L β R w = Auxiliary574.anchored L β (0 : Fin R) (fun A =>
      cycleWeight L (Auxiliary574.shapes A) * ENNReal.ofReal (zetaReal L β ^ 2) * w (A 0)) := by
  cases R with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    unfold closingCycleFunctional
    rw [Auxiliary574.rootBracket_anchored hb (n := n) (fun A =>
      cycleWeight L A * ENNReal.ofReal (zetaReal L β ^ 2) * finLift w (A 0))]
    simp only [Auxiliary574.shapes, finLift_coe]

private theorem closing_le {L R : ℕ} [NeZero R] {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f g h : Finset (Fin 6 → ℤ) → ℝ≥0∞) (a : ℝ≥0∞)
    (hf : ∀ A, f A ≤ g A + a * h A) :
    closingCycleFunctional L β R f ≤
      closingCycleFunctional L β R g + a * closingCycleFunctional L β R h := by
  rw [closing_expansion hb, closing_expansion hb, closing_expansion hb]
  unfold Auxiliary574.anchored
  rw [← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun A => ?_
  dsimp only
  calc
    _ ≤ percolationMeasure L β (Auxiliary574.tupleEvent A) *
        (cycleWeight L (Auxiliary574.shapes A) * ENNReal.ofReal (zetaReal L β ^ 2) *
          (g (A 0) + a * h (A 0))) * Auxiliary574.rootFactor 0 (A 0) := by
      gcongr
      exact hf _
    _ = _ := by ring
private theorem remove_cap {L R : ℕ} [NeZero R] {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {U a B : ℝ} (hU : 0 < U) (ha : 0 ≤ a) (hB : 0 ≤ B)
    (f g h : Finset (Fin 6 → ℤ) → ℝ)
    (hf : ∀ A, f A - g A ≤ a * h A)
    (hg : closingCycleFunctional L β R (fun A => ENNReal.ofReal (g A)) < ⊤)
    (hh : closingCycleFunctional L β R (fun A => ENNReal.ofReal (h A)) /
        ENNReal.ofReal U ≤ ENNReal.ofReal B) :
    let S := fun w : Finset (Fin 6 → ℤ) → ℝ =>
      closingCycleFunctional L β R (fun A => ENNReal.ofReal (w A))
    S f < ⊤ ∧ (S f).toReal / U ≤ (S g).toReal / U + a * B := by
  intro S
  have h₁ : S f ≤ S g + ENNReal.ofReal a * S h := by
    apply closing_le hb
    intro A
    rw [← ENNReal.ofReal_mul ha]
    exact (ENNReal.ofReal_le_ofReal (sub_le_iff_le_add'.mp (hf A))).trans ENNReal.ofReal_add_le
  have h₂ : S h ≤ ENNReal.ofReal B * ENNReal.ofReal U :=
    (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hU).ne' ENNReal.ofReal_ne_top).mp hh
  have h₃ : S f ≤ S g + ENNReal.ofReal a * (ENNReal.ofReal B * ENNReal.ofReal U) :=
    h₁.trans (by gcongr)
  have hp := ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := a))
    (ENNReal.mul_lt_top (ENNReal.ofReal_lt_top (r := B)) (ENNReal.ofReal_lt_top (r := U)))
  have ht := ENNReal.add_lt_top.mpr ⟨hg, hp⟩
  refine ⟨h₃.trans_lt ht, ?_⟩
  have hr := ENNReal.toReal_mono ht.ne h₃
  rw [ENNReal.toReal_add hg.ne hp.ne, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hB, ENNReal.toReal_ofReal hU.le] at hr
  rw [div_le_iff₀ hU, add_mul, div_mul_cancel₀ _ hU.ne', mul_assoc a]
  exact hr
private theorem cap_error {lam d e C : ℝ} (hl : 0 < lam) (hl' : lam ≤ 1) (hd : 0 < d)
    (he : 4 * d ≤ e) (hC : 0 < C) :
    C * lam ^ (-(2 * d)) * lam ^ e ≤ C * lam ^ d := by
  rw [mul_assoc, ← Real.rpow_add hl]
  exact mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hl hl' (by linarith only [hd, he])) hC.le
private theorem balance {lam d t C₁ C₃ X Y I A : ℝ}
    (hl : 0 < lam) (hl' : lam ≤ 1) (hd : 0 < d)
    (ht : 4 * d ≤ t) (hC₁ : 0 < C₁)
    (htrace : I ≤ A + C₁ * lam ^ (-(2 * d)) * lam ^ t)
    (htail : X ≤ Y + (lam ^ (-(2 * d)))⁻¹ * (C₃ * lam ^ (-d))) :
    X - (Y - I) ≤ A + (C₁ + C₃) * lam ^ d := by
  have tail : (lam ^ (-(2 * d)))⁻¹ * (C₃ * lam ^ (-d)) = C₃ * lam ^ d := by
    rw [mul_left_comm, ← Real.rpow_neg hl.le, ← Real.rpow_add hl,
      show - -(2 * d) + -d = d by ring]
  linarith only [htrace, htail, tail, cap_error hl hl' hd ht hC₁]
private theorem split_shape {Z S Φ : Finset (Fin 6 → ℤ) → ℝ} {Λ : ℝ}
    (hΦ : Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
      (fun A => Z A ^ 2 * S A)} : Set (Finset (Fin 6 → ℤ) → ℝ)))
    (hΛ : 1 ≤ Λ)
    (hcap : ∀ A, min (Z A ^ 2) (Λ * Z A ^ 2) = Z A ^ 2 ∧
      (∀ x ∈ ({Z A, S A} : Set ℝ),
        0 ≤ Z A ^ 2 * x - min (Z A ^ 2 * x) (Λ * Z A ^ 2) ∧
        Z A ^ 2 * x - min (Z A ^ 2 * x) (Λ * Z A ^ 2) ≤ Λ⁻¹ * (Z A ^ 2 * x ^ 2))) :
    ∃ x ∈ ({Z, S} : Set (Finset (Fin 6 → ℤ) → ℝ)), ∀ A,
      Φ A - min (Φ A) (Λ * Z A ^ 2) ≤ Λ⁻¹ * (Z A ^ 2 * x A ^ 2) := by
  simp only [mem_insert_iff, mem_singleton_iff] at hΦ
  rcases hΦ with rfl | rfl | rfl
  · refine ⟨Z, by simp, fun A => ?_⟩
    rw [(hcap A).1, sub_self]
    have : 0 < Λ := zero_lt_one.trans_le hΛ
    positivity
  · refine ⟨Z, by simp, fun A => ?_⟩
    dsimp only
    rw [show Z A ^ 3 = Z A ^ 2 * Z A by ring]
    exact ((hcap A).2 _ (Or.inl rfl)).2
  · exact ⟨S, by simp, fun A => ((hcap A).2 _ (Or.inr rfl)).2⟩

end Auxiliary2395

section
variable
    (h_capped_closing_cycle_trace_bound : ∀ (m : ℕ) (_ : NeZero m) (_ : 2700 ≤ 2 * m) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8)
      (_ : 0 < c₀) (_ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ d > (0 : ℝ), ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          ∀ Λ ≥ (1 : ℝ),
          let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
          let g := ContactGraph.cycle m
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
          let marks := markVector [root, root]
          ∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
              (fun A => Z A ^ 2 * shapeSpread L β A)} : Set ((Finset (Fin 6 → ℤ)) → ℝ)),
            let E := volumeBiased L β (finLift fun A => ENNReal.ofReal (Φ A))
            let F : LabelledTest g marks := fun _ A _ _ =>
              ENNReal.ofReal (min (Φ (A root)) (Λ * Z (A root) ^ 2) / Z (A root) ^ 2)
            let p := fun k => profilePsi k ^ (2 * m - 1)
            E < ⊤ ∧ Integrable p omegaMeasure ∧
            ∫ k, p k ∂omegaMeasure = cycleConst (2 * m - 3) ∧
            exposureIe L β g root marks F ≤
              2 * E.toReal * cycleConst (2 * m - 3) + C * Λ * flowLambda L β ^ d)
    (h_closing_cycle_shape_cap_tail : ∀ (R : ℕ) (_ : NeZero R) (_ : 2700 ≤ R) (_ : Even R)
      (ε δ M c₀ : ℝ) (K K' : ℕ → ℝ)
      (_ : 0 < ε) (_ : δ ≤ 1e-8) (_ : 0 < c₀) (_ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
          let U := cycleUnitU L β R
          let lam := flowLambda L β
          let q := R - 2
          let contacts := fun (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
              (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
            rootBracket L β (fun ω A =>
              ∑' F : {F : Set (Fin 6 → ℤ) // F ∈ clusters ω ∧ F ≠ A},
                ∑' (v : A) (w : F.val) (x : Fin 2 → A) (y : Fin 2 → F.val),
                  (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                    f ω A F v w (fun j => x j) (fun j => y j)) /
              ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
          (∀ Λ ≥ (1 : ℝ), ∀ A : Finset (Fin 6 → ℤ),
            min (Z A ^ 2) (Λ * Z A ^ 2) = Z A ^ 2 ∧
            (∀ x ∈ ({Z A, shapeSpread L β A} : Set ℝ),
              0 ≤ Z A ^ 2 * x - min (Z A ^ 2 * x) (Λ * Z A ^ 2) ∧
              Z A ^ 2 * x - min (Z A ^ 2 * x) (Λ * Z A ^ 2) ≤ Λ⁻¹ * (Z A ^ 2 * x ^ 2))) ∧
          ∀ x ∈ ({Z, shapeSpread L β} : Set (Finset (Fin 6 → ℤ) → ℝ)),
            let Ψ := fun A => Z A ^ 2 * (x A) ^ 2
            let integral := contacts (fun ω A F _ _ _ y =>
              let ZA := normalizedVolume L β A
              let ZF := normalizedVolume L β F
              let ratio := (pivotalDist ω (y 0) (y 1) : ℝ) / (clockScale L β * Real.sqrt ZF)
              ENNReal.ofReal (finLift Ψ A / ZA * ZF ^ ((q : ℝ) / 2 - 1) * ratio ^ q))
            closingCycleFunctional L β R (fun A => ENNReal.ofReal (Ψ A)) / ENNReal.ofReal U ≤
              integral / ENNReal.ofReal lam ∧
            integral / ENNReal.ofReal lam ≤ ENNReal.ofReal (C * lam ^ (-ε)))
    (h_capped_closing_cycle_parity_bound : ∀ (m : ℕ) (_ : NeZero m) (_ : 2700 ≤ 2 * m) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_ : δ ≤ 1e-8)
      (_ : 0 < c₀) (_ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ γ₀ > (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
      ∃ c > (0 : ℝ), ∀ M : ℝ,
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          ∀ Λ ≥ (1 : ℝ),
          let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
          let g := ContactGraph.cycle m
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
          let marks := markVector [root, root]
          ∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
              (fun A => Z A ^ 2 * shapeSpread L β A)} : Set ((Finset (Fin 6 → ℤ)) → ℝ)),
            let cap := fun A => min (Φ A) (Λ * Z A ^ 2)
            let F : LabelledTest g marks := fun _ A _ _ =>
              ENNReal.ofReal (cap (A root) / Z (A root) ^ 2)
            let S := closingCycleFunctional L β (2 * m) (fun A => ENNReal.ofReal (cap A))
            let Ie := exposureIe L β g root marks F
            Monotone cap ∧
            exposureG L β g root marks (withCutoff L β g marks γ F) ≤ Ie +
              exposureJo L β g root marks (withCutoff L β g marks γ fun η A ℓ v =>
                F η A ℓ v * ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * sharedBoundary L g A)))) ∧
            S < ⊤ ∧ S.toReal / cycleUnitU L β (2 * m) ≤ Ie + C * Λ * flowLambda L β ^ c)
include h_capped_closing_cycle_trace_bound h_closing_cycle_shape_cap_tail
    h_capped_closing_cycle_parity_bound

theorem closing_cycle_with_shape_weight_bound_of_inputs
    (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ d : ℕ → ℝ, (∀ (R' : ℕ), 2700 ≤ R' → Even R' → 0 < d R') ∧
    ∀ M : ℝ, ∃ Cmom > (0 : ℝ), ∀ (R : ℕ) [NeZero R], 2700 ≤ R → Even R →
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        ∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
            (fun A => Z A ^ 2 * shapeSpread L β A)} : Set ((Finset (Fin 6 → ℤ)) → ℝ)),
          let E := volumeBiased L β (finLift fun A => ENNReal.ofReal (Φ A))
          let S := closingCycleFunctional L β R (fun A => ENNReal.ofReal (Φ A))
          E ≤ ENNReal.ofReal Cmom ∧ S < ⊤ ∧
          S.toReal / cycleUnitU L β R ≤
            2 * E.toReal * cycleConst (R - 3) + C * flowLambda L β ^ d R := by
  have trace (m : ℕ) (hm : 2700 ≤ 2 * m) :=
    h_capped_closing_cycle_trace_bound m ⟨by omega⟩ hm Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  choose! t ht htr using trace
  have par (m : ℕ) (hm : 2700 ≤ 2 * m) :=
    h_capped_closing_cycle_parity_bound m ⟨by omega⟩ hm Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  choose! γ₀ hγ₀ hpar using par
  have par2 (m : ℕ) (hm : 2700 ≤ 2 * m) := hpar m hm (γ₀ m) (hγ₀ m hm) le_rfl
  choose! c hc hcp using par2
  let d (R : ℕ) := min (t (R / 2)) (c (R / 2)) / 4
  have hd (R : ℕ) (hR : 2700 ≤ R) (he : Even R) : 0 < d R := by
    have hr : 2700 ≤ 2 * (R / 2) := by rwa [Nat.mul_div_cancel' (even_iff_two_dvd.mp he)]
    exact div_pos (lt_min (ht _ hr) (hc _ hr)) (by norm_num)
  refine ⟨d, hd, ?_⟩
  intro M
  obtain ⟨Cmom, hmom, Lmom, mom⟩ :=
    closing_cycle_shape_moment_bounds δ M c₀ K K' hδ hc₀ hc₀₁
  refine ⟨Cmom, hmom, ?_⟩
  intro R _ hR he
  obtain ⟨m, rfl⟩ := even_iff_two_dvd.mp he
  have : NeZero m := ⟨by omega⟩
  have hd' := hd _ hR he
  have hdt : 4 * d (2 * m) ≤ t m := by
    simp only [d, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    linarith [min_le_left (t m) (c m)]
  have hdc : 4 * d (2 * m) ≤ c m := by
    simp only [d, Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
    linarith [min_le_right (t m) (c m)]
  have he : Even (2 * m) := even_iff_two_dvd.mpr (dvd_mul_right _ _)
  obtain ⟨Ct, hCt, Lt, tail⟩ := h_closing_cycle_shape_cap_tail (2 * m) inferInstance hR he
    (d (2 * m)) δ M c₀ K K' hd' hδ hc₀ hc₀₁
  obtain ⟨τ₁, hτ₁, tr⟩ := htr m hR M
  obtain ⟨τ₂, hτ₂, pr⟩ := hcp m hR M
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, ?_⟩
  intro τe hτ hτle look prof co mo to₁ Re ae rr rt cut ci cw op cp cm form cc pc tc pv sc trc sp env hpo
  obtain ⟨C₁, hC₁, L₁, h₁⟩ := tr τe hτ (le_min_iff.mp hτle).1
    look prof co mo to₁ Re ae rr rt cut ci cw op cp cm form cc pc tc pv sc trc sp env hpo
  obtain ⟨C₂, hC₂, L₂, h₂⟩ := pr τe hτ (le_min_iff.mp hτle).2
    look prof co mo to₁ Re ae rr rt cut ci cw op cp cm form cc pc tc pv sc trc sp env hpo
  refine ⟨C₁ + Ct + C₂, by positivity,
    max L₁ (max L₂ (max (max Lt Lmom) (max 1 ⌈c₀⁻¹⌉₊))), ?_⟩
  intro L hL T H β hb hs hT Z Φ hΦ E S
  obtain ⟨hl, hl'⟩ := Auxiliary242.lambda_le_one (by omega) (by omega) H.1 hb hs hT
  let Λ := flowLambda L β ^ (-(2 * d (2 * m)))
  have hU : 0 < cycleUnitU L β (2 * m) := by
    have hG := Auxiliary243.flowG_pos (by omega) hb
    have hχ := chiReal_pos (L := L) (β := β) (by simpa using hb)
    unfold cycleUnitU
    positivity
  have hΛ : 1 ≤ Λ := by
    dsimp only [Λ]
    rw [← Real.rpow_zero (flowLambda L β)]
    exact Real.rpow_le_rpow_of_exponent_ge hl hl' (by linarith only [hd'])
  have hΛ' : 0 < Λ := zero_lt_one.trans_le hΛ
  constructor
  · obtain ⟨hm₂, hm₃, _, _, hm₄, hm₅⟩ := mom L (by omega) T H.1 β hb hs hT
    simp only [mem_insert_iff, mem_singleton_iff] at hΦ
    rcases hΦ with rfl | rfl | rfl
    · exact hm₂
    · exact hm₃
    · exact hm₄.trans hm₅
  have ht' := tail L (by omega) T H.1 β hb hs hT
  obtain ⟨x, hx, hdiff⟩ := Auxiliary2395.split_shape (Z := Z) (S := shapeSpread L β) hΦ hΛ (ht'.1 Λ hΛ)
  have hx' := ht'.2 x hx
  have htrace := (h₁ L (by omega) T H β hb hs hT Λ hΛ Φ hΦ).2.2.2
  obtain ⟨_, _, hcapfin, hpar⟩ := h₂ L (by omega) T H β hb hs hT Λ hΛ Φ hΦ
  obtain ⟨hfin, hmass⟩ := Auxiliary2395.remove_cap hb hU (inv_nonneg.mpr hΛ'.le)
    (mul_nonneg hCt.le (Real.rpow_nonneg hl.le _)) Φ
    (fun A => min (Φ A) (Λ * Z A ^ 2)) (fun A => Z A ^ 2 * x A ^ 2)
    hdiff hcapfin (hx'.1.trans hx'.2)
  have hbal := Auxiliary2395.balance hl hl' hd' hdt hC₁ htrace hmass
  have e₂ := Auxiliary2395.cap_error hl hl' hd' hdc hC₂
  refine ⟨hfin, ?_⟩
  dsimp only [Λ] at hpar e₂
  linarith only [hpar, hbal, e₂]

end

end Z6
