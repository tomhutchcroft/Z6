module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# First two-end deficit: pairwise product bound (auxiliary)

The normalized two-end deficit is at most the product of the two rooted attachment rates.
-/

public section

open MeasureTheory Filter Set Classical
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary533

abbrev Site := Fin 6 → ℤ

theorem hasSum_attach {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (k : ℕ) (hk : k ≠ 0) :
    HasSum (fun x => attachWeight L A x * (offMoment L β A k x).toReal)
      (attachMoment L β A k).toReal := by
  have hfin : ∀ x : {x : Site // x ∉ A},
      ENNReal.ofReal (attachWeight L A x) * offMoment L β A k x ≠ ⊤ := fun x =>
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      ((lt_of_le_of_lt (Auxiliary49.offMoment_le_volumeMoment L β A k x x.property)
        (volumeMoment_lt_top hβ k)).ne)
  have hsum : (∑' x : {x : Site // x ∉ A},
      ENNReal.ofReal (attachWeight L A x) * offMoment L β A k x) ≠ ⊤ :=
    ((Auxiliary49.attachMoment_le hL β A k).trans_lt
      (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (volumeMoment_lt_top hβ k))).ne
  have h1 := (ENNReal.summable_toReal hsum).hasSum
  have h3 := ENNReal.tsum_toReal_eq hfin
  have h2 : (fun x : {x : Site // x ∉ A} =>
      (ENNReal.ofReal (attachWeight L A x) * offMoment L β A k x).toReal) =
      (fun x : Site => attachWeight L A x * (offMoment L β A k x).toReal) ∘
        (Subtype.val : {x : Site // x ∉ A} → Site) := by
    funext x
    simp only [Function.comp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (attachWeight_nonneg L A _)]
  have h4 : HasSum ((fun x : Site => attachWeight L A x * (offMoment L β A k x).toReal) ∘
      (Subtype.val : {x : Site // x ∉ A} → Site)) (attachMoment L β A k).toReal := by
    rw [← h2]
    have : (attachMoment L β A k).toReal = ∑' x : {x : Site // x ∉ A},
        (ENNReal.ofReal (attachWeight L A x) * offMoment L β A k x).toReal := h3
    rw [this]
    exact h1
  exact (hasSum_subtype_iff_of_support_subset (s := {x : Site | x ∉ A}) (fun x hx => by
    by_contra h
    exact hx (by simp [offMoment_of_mem L β (not_not.1 h) hk]))).1 h4

theorem pair_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A F : Finset Site) (m : ℕ+) (hm : m = 1 ∨ m = 2) :
    clockPairDeficit L β m A F ≤ attachRate L β 1 A * attachRate L β m F := by
  have hm0 : (m : ℕ) ≠ 0 := m.ne_zero
  have hgA := hasSum_attach hL hβ A 1 one_ne_zero
  have hgF := hasSum_attach hL hβ F m hm0
  set g : Site → ℝ := fun x => attachWeight L A x * (offMoment L β A 1 x).toReal with hg
  set h : Site → ℝ := fun y => attachWeight L F y * (offMoment L β F m y).toReal with hh
  have hg0 : ∀ x, 0 ≤ g x := fun x =>
    mul_nonneg (attachWeight_nonneg L A x) ENNReal.toReal_nonneg
  have hh0 : ∀ y, 0 ≤ h y := fun y =>
    mul_nonneg (attachWeight_nonneg L F y) ENNReal.toReal_nonneg
  set T : Site → Site → ℝ := fun x y =>
    attachWeight L A x * attachWeight L F y * offDeficit L β (A ∪ F) 1 m x y with hT
  have hT0 : ∀ x y, 0 ≤ T x y := fun x y =>
    mul_nonneg (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L F y))
      (Auxiliary47.offDeficit_nonneg hβ _ 1 m le_rfl m.pos x y)
  have hTle : ∀ x y, T x y ≤ g x * h y := by
    intro x y
    have hq : offDeficit L β (A ∪ F) 1 m x y ≤
        (offMoment L β A 1 x).toReal * (offMoment L β F m y).toReal := by
      have e1 : (offMoment L β (A ∪ F) 1 x).toReal ≤ (offMoment L β A 1 x).toReal :=
        ENNReal.toReal_mono (lt_of_le_of_lt (Auxiliary271.offMoment_le_vol (L := L) β A 1 one_ne_zero x)
          (volumeMoment_lt_top hβ 1)).ne
          (Auxiliary227.offMoment_anti Finset.subset_union_left 1 x)
      have e2 : (offMoment L β (A ∪ F) m y).toReal ≤ (offMoment L β F m y).toReal :=
        ENNReal.toReal_mono (lt_of_le_of_lt (Auxiliary271.offMoment_le_vol (L := L) β F m hm0 y)
          (volumeMoment_lt_top hβ m)).ne
          (Auxiliary227.offMoment_anti Finset.subset_union_right m y)
      have := Auxiliary271.Dis_eq L β (A ∪ F) 1 m x y
      have h3 : 0 ≤ (Auxiliary271.Dis L β (A ∪ F) 1 m x y).toReal := ENNReal.toReal_nonneg
      rw [Auxiliary271.offDeficit_eq]
      have := mul_le_mul e1 e2 ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      linarith
    calc T x y = (attachWeight L A x * attachWeight L F y) * offDeficit L β (A ∪ F) 1 m x y := rfl
      _ ≤ (attachWeight L A x * attachWeight L F y) *
          ((offMoment L β A 1 x).toReal * (offMoment L β F m y).toReal) :=
        mul_le_mul_of_nonneg_left hq
          (mul_nonneg (attachWeight_nonneg L A x) (attachWeight_nonneg L F y))
      _ = g x * h y := by simp only [hg, hh]; ring
  have hsumP : Summable (fun p : Site × Site => g p.1 * h p.2) :=
    Summable.mul_of_nonneg hgA.summable hgF.summable hg0 hh0
  have hsumT : Summable (fun p : Site × Site => T p.1 p.2) :=
    Summable.of_nonneg_of_le (fun p => hT0 _ _) (fun p => hTle _ _) hsumP
  have hinner : ∀ x, Summable (T x) := fun x =>
    Summable.of_nonneg_of_le (hT0 x) (hTle x) (hgF.summable.mul_left (g x))
  have hmain : (∑' x, ∑' y, T x y) ≤
      (attachMoment L β A 1).toReal * (attachMoment L β F m).toReal := by
    rw [← hgA.tsum_eq, ← hgF.tsum_eq, tsum_mul_tsum_of_summable_norm
      (hgA.summable.norm) (hgF.summable.norm)]
    calc (∑' x, ∑' y, T x y) = ∑' p : Site × Site, T p.1 p.2 := (hsumT.tsum_prod' hinner).symm
      _ ≤ _ := hsumT.tsum_le_tsum (fun p => hTle _ _) hsumP
  have hG := Auxiliary243.flowG_pos hL hβ
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hζ : 0 ≤ zetaReal L β := by
    unfold zetaReal
    exact div_nonneg ENNReal.toReal_nonneg hχ.le
  have hv : (volumeMoment L β m).toReal = chiReal L β * zetaReal L β ^ ((m : ℕ) - 1) := by
    rcases hm with rfl | rfl
    · simp [volumeMoment_one, chiReal_coe]
    · simp only [PNat.val_ofNat, volumeMoment_two, volumeSecondMoment_toReal_eq hβ]
      norm_num
  have hv1 : (volumeMoment L β 1).toReal = chiReal L β := by
    simp [volumeMoment_one, chiReal_coe]
  have hden : 0 ≤ (flowG L β * chiReal L β) ^ 2 * A.card * F.card *
      zetaReal L β ^ ((m : ℕ) - 1) := by positivity
  unfold clockPairDeficit attachRate
  rw [hv, hv1, div_mul_div_comm]
  have : (flowG L β * (A.card : ℝ) * chiReal L β) *
      (flowG L β * (F.card : ℝ) * (chiReal L β * zetaReal L β ^ ((m : ℕ) - 1))) =
      (flowG L β * chiReal L β) ^ 2 * A.card * F.card * zetaReal L β ^ ((m : ℕ) - 1) := by ring
  rw [this]
  exact div_le_div_of_nonneg_right (le_trans (by
    have e : ∑' x, ∑' y, T x y = ∑' x : Site, ∑' y : Site, attachWeight L A x * attachWeight L F y *
      offDeficit L β (A ∪ F) 1 m x y := rfl
    exact e.le) hmain) hden

end Auxiliary533
end Z6

end
