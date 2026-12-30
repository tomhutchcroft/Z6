module

public import Mathlib
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Proofs.PhasedOuterIntegrabilityAux
import all Z6.Proofs.PhasedOuterIntegrabilityAux
import all Z6.Proofs.PhasedOuterIntegrabilityAux2
import all Z6.Proofs.PhasedOuterDerivativeLimitAux
import all Z6.Proofs.PhasedOuterDerivativeLimit
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.PhasedDeficitPathInnerDerivative
import Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import Z6.Proofs.TwoRootAttachmentDeficitDeletionIdentityAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Proofs.MixedContactPathSeriesDominationAux
import Z6.Assembly.BoxTruncation
import Z6.Evolution.Generator
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.FutureFourierMarkTransportAux

/-! # Outer variation of volume-marked paths -/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology
namespace Z6.Auxiliary890
noncomputable section
open Auxiliary877
private abbrev Shape := Finset Site
private abbrev Tuple := Auxiliary877.Path
variable {L n : ℕ} {β : ℝ≥0} [NeZero n]
omit [NeZero n] in
/-- Count the two copies at the split mark separately. The final two
summands are the appended roots. -/
private theorem split_count (i : Fin n) (x y : ℝ) :
    (∑ j : Fin n, ((if j ≤ i then x else 0) + (if i ≤ j then y else 0))) + x + y =
      ((i.val : ℝ) + 2) * x + ((n : ℝ) - i.val + 1) * y := by
  have h₁ : Finset.univ.filter (· ≤ i) = Finset.Iic i := by ext; simp
  have h₂ : Finset.univ.filter (i ≤ ·) = Finset.Ici i := by ext; simp
  rw [Finset.sum_add_distrib, ← Finset.sum_filter, ← Finset.sum_filter, h₁, h₂,
    Finset.sum_const, Finset.sum_const, Fin.card_Iic, Fin.card_Ici,
    nsmul_eq_mul, nsmul_eq_mul, Nat.cast_sub i.isLt.le]
  push_cast
  ring

omit [NeZero n] in
private theorem split_mark (i j : Fin (n+1)) (X Y : Shape) (hXY : Disjoint X Y)
    (A : Tuple n) :
    let P : Tuple (n+2) := j.succ.insertNth Y (j.insertNth X A)
    ((((j.insertNth (X ∪ Y) A : Tuple (n+1)) i).card : ℝ)) =
      (if j ≤ i then ((P i.succ).card : ℝ) else 0) +
        (if i ≤ j then ((P i.castSucc).card : ℝ) else 0) := by
  intro P
  have left (h : i ≤ j) : P i.castSucc = (j.insertNth X A : Tuple (n+1)) i := by
    rw [← Fin.succAbove_of_castSucc_lt j.succ i (Nat.lt_succ_of_le h)]
    exact Fin.insertNth_apply_succAbove ..
  have right (h : j < i) : P i.succ = (j.insertNth X A : Tuple (n+1)) i := by
    rw [← Fin.succAbove_of_le_castSucc j.succ i h]
    exact Fin.insertNth_apply_succAbove ..
  rcases lt_trichotomy i j with h|rfl|h
  · rw [ite_eq_right (not_le.mpr h), ite_eq_left h.le, zero_add, left h.le]
    simp [Fin.insertNth_apply_below h]
  · rw [ite_eq_left le_rfl, ite_eq_left le_rfl, left le_rfl]
    simp [P, Finset.card_union_of_disjoint hXY, add_comm]
  · rw [ite_eq_left h.le, ite_eq_right (not_le.mpr h), add_zero, right h]
    simp [Fin.insertNth_apply_above h]
private theorem finite_merger {r : ℕ}
    (P : Finset Shape) (hn : ∀ U ∈ P, U.Nonempty)
    (hd : ∀ U ∈ P, ∀ V ∈ P, U ≠ V → Disjoint U V)
    (w : Shape → Shape → ℝ) (hw : ∀ x y, w x y = w y x)
    (g : Tuple (r+1) → ℝ) (g' : Fin (r+1) → Tuple (r+2) → ℝ)
    (D : Fin (r+1) → Tuple (r+1) → Shape → ℝ)
    (hslot : ∀ U V : Shape, Disjoint U V → ∀ (j : Fin (r+1)) (A : Tuple r),
      let A₁ : Tuple (r+1) := j.insertNth U A
      let A₂ : Tuple (r+1) := j.insertNth V A
      w U V * (g (j.insertNth (U ∪ V) A) - g A₁ - g A₂) =
        (g' j (j.succ.insertNth V A₁) + w U V * D j A₁ V) +
        (g' j (j.succ.insertNth U A₂) + w V U * D j A₂ U)) :
    let f (Q : Finset Shape) := ∑ A ∈ finiteTuples (r+1) Q, g A
    (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, w p.1 p.2 *
      (f (insert (p.1 ∪ p.2) ((P.erase p.1).erase p.2)) - f P)) =
      (∑ j, ∑ A ∈ finiteTuples (r+2) P, g' j A) -
      (∑ A ∈ finiteTuples (r+1) P, g A * ∑ j, ∑ l, if j < l then w (A j) (A l) else 0) +
      ∑ A ∈ finiteTuples (r+1) P, ∑ V ∈ P.filter (fun V => ∀ l, A l ≠ V),
        ∑ j, w (A j) V * D j A V := by
  intro f
  let Q (U V : Finset Site) := (P.erase U).erase V
  let G (j : Fin (r+1)) (A : Tuple (r+1)) (V : Finset Site) :=
    g' j (j.succ.insertNth V A) + w (A j) V * D j A V
  let H (U V : Finset Site) := ∑ j, ∑ A ∈ finiteTuples r (Q U V), G j (j.insertNth U A) V
  let B (U V : Finset Site) := ∑ A ∈ finiteTuples (r+1) P,
    if U ∈ Set.range A ∧ V ∈ Set.range A then w U V * g A else 0
  have hgen (p : Finset Site × Finset Site) (hp : p ∈ P.offDiag) :
      w p.1 p.2 * (f (insert (p.1 ∪ p.2) (Q p.1 p.2)) - f P) =
        H p.1 p.2 + H p.2 p.1 - B p.1 p.2 := by
    obtain ⟨hU, hV, hUV⟩ := Finset.mem_offDiag.mp hp
    have hM : p.1 ∪ p.2 ∉ Q p.1 p.2 := by
      intro hu
      have hne := Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hu)
      have h := hd p.1 hU (p.1 ∪ p.2) (Finset.mem_of_mem_erase
        (Finset.mem_of_mem_erase hu)) hne.symm
      obtain ⟨x, hx⟩ := hn p.1 hU
      exact Finset.disjoint_left.mp h hx (Finset.mem_union_left _ hx)
    have hQ : Q p.2 p.1 = Q p.1 p.2 := Finset.erase_right_comm
    have he₁ : insert p.2 (Q p.1 p.2) = P.erase p.1 :=
      Finset.insert_erase (Finset.mem_erase.mpr ⟨hUV.symm, hV⟩)
    have he₂ : insert p.1 (Q p.1 p.2) = P.erase p.2 := by
      rw [← hQ]
      exact Finset.insert_erase (Finset.mem_erase.mpr ⟨hUV, hU⟩)
    have ht := both_blocks_sum P p.1 p.2 g
    rw [← he₁, ← he₂, sum_insert_block (x := p.2) (by simp [Q]),
      sum_insert_block (x := p.1) (by simp [Q])] at ht
    have he₃ : (insert p.2 (Q p.1 p.2)).erase p.2 = Q p.1 p.2 := by simp [Q]
    rw [he₃] at ht
    change w p.1 p.2 * (_ - ∑ A ∈ finiteTuples (r+1) P, g A) = _
    rw [ht]
    change w p.1 p.2 * ((∑ A ∈ finiteTuples (r+1) (insert _ (Q p.1 p.2)), g A) - _) = _
    rw [sum_insert_block hM]
    have hsum : (∑ j : Fin (r+1), ∑ A ∈ finiteTuples r (Q p.1 p.2),
        w p.1 p.2 * (g (j.insertNth (p.1 ∪ p.2) A) - g (j.insertNth p.1 A) -
          g (j.insertNth p.2 A))) = H p.1 p.2 + H p.2 p.1 := by
      simp only [H, hQ, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun A _ => ?_
      simpa only [G, Fin.insertNth_apply_same] using hslot _ _ (hd _ hU _ hV hUV) j A
    rw [← hsum]
    simp only [B, mul_add, mul_sub, Finset.mul_sum, Finset.sum_sub_distrib, mul_ite, mul_zero]
    ring
  have hchord : (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, B p.1 p.2) =
      ∑ A ∈ finiteTuples (r+1) P, g A * ∑ j, ∑ l, if j < l then w (A j) (A l) else 0 := by
    unfold B
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun A hA => ?_
    have h (p : Finset Site × Finset Site) :
        (if p.1 ∈ Set.range A ∧ p.2 ∈ Set.range A then w p.1 p.2 * g A else 0) =
        (if p.1 ∈ Set.range A ∧ p.2 ∈ Set.range A then w p.1 p.2 else 0) * g A := by
      split <;> simp
    simp only [h, ← Finset.sum_mul, ← mul_assoc, chord_sum_reindex P A hA w hw]
    ring
  change (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, w p.1 p.2 *
    (f (insert (p.1 ∪ p.2) (Q p.1 p.2)) - f P)) = _
  rw [Finset.sum_congr rfl hgen, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← sum_offDiag_flip P H, mul_sub, hchord]
  rw [show (1 / 2 : ℝ) * ((∑ p ∈ P.offDiag, H p.1 p.2) + ∑ p ∈ P.offDiag, H p.1 p.2) =
    ∑ p ∈ P.offDiag, H p.1 p.2 by ring]
  rw [show (∑ p ∈ P.offDiag, H p.1 p.2) = _ from sum_growth_reindex P G]
  have hcross (j : Fin (r+1)) :
      (∑ A ∈ finiteTuples (r+1) P, ∑ V ∈ P.filter (fun V => ∀ l, A l ≠ V),
        g' j (j.succ.insertNth V A)) = ∑ A ∈ finiteTuples (r+2) P, g' j A :=
    sum_cross_reindex P j.succ (g' j)
  simp only [G, Finset.sum_add_distrib, hcross]
  rw [sub_add_eq_add_sub, sub_left_inj, add_right_inj, Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm

private def score (L : ℕ) (β : ℝ≥0) (m : ℕ+) (A : Tuple n) (U : Shape) : ℝ :=
  (pathWeight L A).toReal * pathEndDeficit L β (A 0) (A (Fin.rev 0)) U 1 m

private theorem score_eq (L : ℕ) (β : ℝ≥0) (m : ℕ+) {r : ℕ} (A : Tuple (r+1)) (U Λ : Shape)
    (h : pathUnion A ⊆ Λ) :
    score L β m A U =
      ∑ u ∈ Auxiliary271.Fs L Λ, ∑ v ∈ Auxiliary271.Fs L Λ,
        chain (fun S T : Shape => (mergeRate L S T).toReal) {v} {u} (List.ofFn A) *
        offDeficit L β U 1 m u v := by
  have hz (i) (x) (hx : x ∉ Auxiliary271.Fs L Λ) : attachWeight L (A i) x = 0 := by
    have hi : A i ⊆ Λ := fun y hy => h (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hy⟩)
    exact le_antisymm ((Finset.sum_le_sum_of_subset_of_nonneg hi
      (fun a _ _ => Bridge.interaction_nonneg L (x-a))).trans_eq
        (Auxiliary271.Fs_zero L Λ x hx)) (attachWeight_nonneg L (A i) x)
  unfold score pathEndDeficit
  rw [tsum_eq_sum (s := Auxiliary271.Fs L Λ) (fun u hu => by simp [hz _ u hu]), Finset.mul_sum]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [tsum_eq_sum (s := Auxiliary271.Fs L Λ) (fun v hv => by simp [hz _ v hv]), Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ => by rw [chain_pathRate]; ring_nf; rfl

private theorem score_split {r : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (m : ℕ+) (j : Fin (r+1))
    (A : Tuple r) (X Y : Shape) (hd : Disjoint X Y) (a b c : ℝ) :
    let w (X Y : Shape) := (mergeRate L X Y).toReal
    let s {t : ℕ} [NeZero t] := @score t ‹_› L β m
    let P : Tuple (r+1) := j.insertNth X A
    let Q : Tuple (r+1) := j.insertNth Y A
    let R : Tuple (r+1) := j.insertNth (X ∪ Y) A
    let P' : Tuple (r+2) := j.succ.insertNth Y P
    let Q' : Tuple (r+2) := j.succ.insertNth X Q
    w X Y * (c * s R (pathUnion R) - a * s P (pathUnion P) - b * s Q (pathUnion Q)) =
      (c * s P' (pathUnion P') + w X Y * (c * s P (pathUnion P ∪ Y) - a * s P (pathUnion P))) +
      (c * s Q' (pathUnion Q') + w Y X * (c * s Q (pathUnion Q ∪ X) - b * s Q (pathUnion Q))) := by
  intro w s P Q R P' Q'
  let Λ := pathUnion R
  have sp : pathUnion P ∪ Y = Λ := by simp [Λ, R, P, path_union_insert, Finset.union_assoc]
  have sq : pathUnion Q ∪ X = Λ := by
    simp [Λ, R, Q, path_union_insert, Finset.union_assoc, Finset.union_comm Y X]
  have sp' : pathUnion P' = Λ :=  (path_union_insert _ P Y).trans sp
  have sq' : pathUnion Q' = Λ := (path_union_insert _ Q X).trans sq
  have hp : pathUnion P ⊆ Λ := sp ▸ Finset.subset_union_left
  have hq : pathUnion Q ⊆ Λ := sq ▸ Finset.subset_union_left
  dsimp only [s]
  rw [sp, sq, sp', sq', score_eq L β m R _ Λ le_rfl, score_eq L β m P _ Λ hp,
    score_eq L β m Q _ Λ hq, score_eq L β m P' _ Λ sp'.le, score_eq L β m Q' _ Λ sq'.le,
    score_eq L β m P Λ Λ hp, score_eq L β m Q Λ Λ hq]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
  let B := (List.ofFn A).take j
  let C := (List.ofFn A).drop j
  have hlen : B.length = j := by simp [B, Nat.min_eq_left (Nat.le_of_lt_succ j.isLt)]
  have h₂ (X Y : Shape) :
      List.ofFn (j.succ.insertNth Y (j.insertNth X A)) = B ++ X :: Y :: C := by
    rw [ofFn_insert, ofFn_insert]
    change (B ++ X :: C).take (j.val+1) ++ Y :: (B ++ X :: C).drop (j.val+1) = _
    rw [← hlen]
    have hb : B.length ≤ B.length + 1 := Nat.le_succ _
    simp [List.take_append, List.drop_append, List.take_of_length_le hb, List.drop_eq_nil_of_le hb]
  have hl (T : Shape) : w T (X ∪ Y) = w T X + w T Y := by
    unfold w
    rw [Auxiliary45.mergeRate_symm L T, Auxiliary45.mergeRate_symm L T X, Auxiliary45.mergeRate_symm L T Y]
    exact rate_union_left L hL hd
  have hr (T : Shape) : w (X ∪ Y) T = w X T + w Y T := rate_union_left L hL hd
  have ht := chain_merge w {u} {v} X Y (X∪Y) B C (c * offDeficit L β Λ 1 m u v)
    (a * offDeficit L β (pathUnion P) 1 m u v) (b * offDeficit L β (pathUnion Q) 1 m u v)
    (congrArg ENNReal.toReal (Auxiliary45.mergeRate_symm L X Y)) hl hr
  simp only [P', Q', P, Q, R, h₂, ofFn_insert, w, B, C, Λ] at ht ⊢
  linear_combination ht

omit [NeZero n] in
private theorem update_card (i j : Fin (n+1)) (X Y : Shape) (hXY : Disjoint X Y)
    (A : Tuple n) :
    (((j.insertNth (X ∪ Y) A : Tuple (n+1)) i).card : ℝ) =
      ((j.insertNth X A : Tuple (n+1)) i).card +
      (if i = j then (Y.card : ℝ) else 0) := by
  rcases lt_trichotomy i j with h|rfl|h
  · simp [h.ne, Fin.insertNth_apply_below h]
  · simp [Finset.card_union_of_disjoint hXY]
  · simp [h.ne', Fin.insertNth_apply_above h]

/-- Finite outer generator expansion. Taking the coefficients 0,1 gives a volume
mark on the path. Taking 1,0 leaves the path unmarked for the second exterior moment.
The exterior intensity is fixed and the domain changes with the partition. -/
private theorem finite_outer_merger {r : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (m : ℕ+) (i : Fin (r+1))
    (c d : ℝ) (P : Finset Shape) (hn : ∀ U ∈ P, U.Nonempty)
    (hd : ∀ U ∈ P, ∀ V ∈ P, U ≠ V → Disjoint U V) :
    let w (X Y : Shape) := (mergeRate L X Y).toReal
    let s {t : ℕ} [NeZero t] (A : Tuple t) := score L β m A (pathUnion A)
    let M (A : Tuple (r+1)) := c + d * (A i).card
    let f (Q : Finset Shape) := ∑ A ∈ finiteTuples (r+1) Q, M A * s A
    (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, w p.1 p.2 *
      (f (insert (p.1 ∪ p.2) ((P.erase p.1).erase p.2)) - f P)) =
      (∑ A ∈ finiteTuples (r+2) P, (((r+1 : ℕ) : ℝ) * c +
        d * (((i.val : ℝ) + 1) * (A i.succ).card +
          ((r+1 : ℕ) - (i.val : ℝ)) * (A i.castSucc).card)) * s A) -
      (∑ A ∈ finiteTuples (r+1) P, M A * s A *
        ∑ j, ∑ l ∈ Finset.univ.filter (j < ·), w (A j) (A l)) +
      ∑ A ∈ finiteTuples (r+1) P, ∑ V ∈ P.filter (fun V => ∀ l, A l ≠ V),
        ((∑ j, w (A j) V) * M A * (score L β m A (pathUnion A ∪ V) - s A) +
          d * w (A i) V * V.card * score L β m A (pathUnion A ∪ V)) := by
  intro w s M f
  let N (j : Fin (r+1)) (A : Tuple (r+2)) :=
    c + d * ((if j ≤ i then ((A i.succ).card : ℝ) else 0) +
      (if i ≤ j then ((A i.castSucc).card : ℝ) else 0))
  let D (j : Fin (r+1)) (A : Tuple (r+1)) (V : Shape) :=
    (M A + d * (if i = j then (V.card : ℝ) else 0)) * score L β m A (pathUnion A ∪ V) - M A * s A
  have hw (X Y : Shape) : w X Y = w Y X := congrArg ENNReal.toReal (Auxiliary45.mergeRate_symm L X Y)
  have slot (X Y : Shape) (h : Disjoint X Y) (j : Fin (r+1)) (A : Tuple r) :
      let T : Tuple (r+1) := j.insertNth (X ∪ Y) A
      let E : Tuple (r+1) := j.insertNth X A
      let F : Tuple (r+1) := j.insertNth Y A
      let E' : Tuple (r+2) := j.succ.insertNth Y E
      let F' : Tuple (r+2) := j.succ.insertNth X F
      w X Y * (M T * s T - M E * s E - M F * s F) =
        (N j E' * s E' + w X Y * D j E Y) + (N j F' * s F' + w Y X * D j F X) := by
    intro T E F E' F'
    have h₁ : N j E' = M T := congrArg (fun x : ℝ => c + d * x) (split_mark i j X Y h A).symm
    have h₂ : N j F' = M T := by
      unfold T
      rw [Finset.union_comm]
      exact congrArg (fun x : ℝ => c + d * x) (split_mark i j Y X h.symm A).symm
    have h₃ : M E + d * (if i = j then (Y.card : ℝ) else 0) = M T := by
      simp only [E, T, M, update_card i j X Y h A, mul_add, add_assoc]
    have h₄ : M F + d * (if i = j then (X.card : ℝ) else 0) = M T := by
      unfold T
      rw [Finset.union_comm]
      simp only [F, M, update_card i j Y X h.symm A, mul_add, add_assoc]
    rw [h₁, h₂]
    simp only [D, h₃, h₄]
    exact score_split hL β m j A X Y h (M E) (M F) (M T)
  have ht := finite_merger P hn hd w hw (fun A => M A * s A) (fun j A => N j A * s A) D slot
  refine ht.trans ?_
  simp only [← Finset.sum_filter]
  congr 2
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_mul]
    congr 1
    simp only [N, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have h := split_count i ((A i.succ).card : ℝ) ((A i.castSucc).card : ℝ)
    rw [Finset.sum_add_distrib] at h
    linear_combination d * h
  · funext A
    refine Finset.sum_congr rfl fun V _ => ?_
    simp only [D, mul_sub, add_mul, mul_add, Finset.sum_sub_distrib, Finset.sum_add_distrib,
      mul_ite, ite_mul, mul_zero, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true, ← Finset.sum_mul, ← mul_assoc]
    ring

open Auxiliary878
open Auxiliary839 (cut cut_le cube)
open Auxiliary155 (shiftTuple)
private def Core (L n r : ℕ) (B : ℝ) (f : Path n → ℂ) :=
  ∀ A, (∀ j, A j ⊆ cube (n * (r+L+1))) → ‖f A‖ ≤ B

private theorem core_bound (hL : 1 ≤ L) {r σ η} (hg : good L n r σ) (hη : η ≤ σ)
    {f : Path n → ℂ} {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    (hf : Core L n r (C * ((window L n r).card : ℝ)^p) f)
    (P : Path n → Prop) [DecidablePred P] :
    ‖row L (fun A => if P A then f A else 0) η‖ ≤ C * ((window L n r).card : ℝ)^(n+n+p) := by
  let R (A : Path n) := ∀ j, A j ⊆ cube (n * (r+L+1))
  have he : row L (fun A => if P A then f A else 0) η =
      row L (fun A => if P A ∧ R A then f A else 0) η := by
    apply tsum_congr; intro A
    by_cases ha : pathOccurs η A
    · by_cases hw : pathWeight L A = 0
      · simp [entry,hw]
      simp [entry,show R A from path_in_core hg hη ha hw]
    simp [ha]
  rw [he,pow_add,mul_comm (_ ^ (n+n)),← mul_assoc]
  apply bound_row (p := 0) hL (by positivity) hg hη
  intro Q A _
  simp only [pow_zero,mul_one]
  split
  · next h => exact hf A h.2
  rw [norm_zero]; positivity

private theorem core_limit (hL : 1 ≤ L) {c : ℝ≥0} (hc0 : 0 < c)
    (hc : (c : ℝ≥0∞) < criticalIntensity L) (q : Projection) (g : Score n)
    (hm : ∀ D A, Measurable fun η => g D η A) (hs : Covariant g) (hl : Local L g)
    {C : ℝ} (hC : 0 ≤ C) (p : ℕ) (hb : ∀ D {r σ η}, good L n r σ → η ≤ σ → Core L n r (C * ((window L n r).card : ℝ)^p) (g D η))
    (T : Test) (hT : Represents L q g T) :
    TendstoUniformlyOn (avg L T)
      (fun t : ℝ => q (∫ ω, full L g ω ∂percolationMeasure L t.toNNReal)) atTop (Icc 0 (c : ℝ)) := by
  let m := n+n+p
  have hmF : Measurable (full L g) := row_meas L (hm univ)
  have hmD := local_meas L hm
  have bF {r σ η} (hr : good L n r σ) (hη : η ≤ σ) :
      ‖full L g η‖ ≤ C * ((window L n r).card : ℝ)^m :=
    by simpa only [full, ite_true] using core_bound hL hr hη hC p (hb univ hr hη) (fun _ => True)
  have bD (D : Block) {r σ η} (hr : good L n r σ) (hη : η ≤ σ) :
      ‖localRow L g D η‖ ≤ C * ((window L n r).card : ℝ)^m :=
    core_bound hL hr ((cut_le _ _).trans hη) hC p (hb _ hr ((cut_le _ _).trans hη)) (fun A => ∀ j, (A j : Set Site) ⊆ D)
  obtain ⟨K,hK⟩ := bound_means hL hc0 hc n m hC
  have hiF := hK _ hmF @bF
  have hiD D := hK _ (hmD D) (@bD D)
  have bq (x : ℂ) (r : ℕ) (h : ‖x‖ ≤ C * ((window L n r).card : ℝ)^m) :
      ‖q x‖ ≤ ‖q‖ * C * ((window L n r).card : ℝ)^m := by
    rw [mul_assoc]
    exact (q.le_opNorm x).trans (mul_le_mul_of_nonneg_left h (norm_nonneg _))
  have hlim := cutoff_means_uniform hL hc0 hc n m (mul_nonneg (norm_nonneg q) hC)
    (fun ω => q (full L g ω)) (fun D ω => q (localRow L g D ω))
    (q.continuous.measurable.comp hmF) (fun D => q.continuous.measurable.comp (hmD D))
    (fun hr hη => bq _ _ (bF hr hη)) (fun D {_ _ _} hr hη => bq _ _ (bD D hr hη))
    (fun hr hη hd => congrArg q (row_local hr hη hd g (hl hr hη hd)))
  have hdist (D : Block) (t : ℝ) (ht : t ∈ Icc 0 (c : ℝ)) :
      dist (∫ ω, q (full L g ω) ∂percolationMeasure L t.toNNReal)
        (∫ ω, q (localRow L g D ω) ∂percolationMeasure L t.toNNReal) ≤ ‖q‖ * (K+K) := by
    rw [q.integral_comp_comm (hiF t ht).1,q.integral_comp_comm (hiD D t ht).1]
    exact (q.lipschitzWith.dist_le_mul _ _).trans (mul_le_mul_of_nonneg_left
      ((dist_le_norm_add_norm ..).trans (add_le_add (hiF t ht).2 (hiD D t ht).2)) (norm_nonneg q))
  have h := box_uniform (nonempty_Icc.mpr c.coe_nonneg) L _ _ hlim hdist
  refine (h.congr_right (fun t ht => q.integral_comp_comm (hiF t ht).1)).congr
    (.of_forall fun m t ht => ?_)
  exact congrArg (· / ((cube m).card : ℝ)) (recenter L _ q hs hT (fun D => (hiD D t ht).1) _)

private theorem core_sum (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Config → Path n → ℂ) (hm : ∀ A, Measurable fun ω => f ω A)
    {C : ℝ} (hC : 0 ≤ C) (p : ℕ) (hb : ∀ {r σ η}, good L n r σ → η ≤ σ → Core L n r (C * ((window L n r).card : ℝ)^p) (f η)) :
    HasSum (fun A => ∫ ω, summand L f A ω ∂percolationMeasure L β)
      (∫ ω, row L (f ω) ω ∂percolationMeasure L β) := by
  let μ := percolationMeasure L β
  obtain ⟨M,hM,hB⟩ := envelope hL hβ n (n+n+p) hC
  have he (S : Finset (Path n)) (ω : Config) :
      ∑ A ∈ S, summand L f A ω = row L (fun A => if A ∈ S then f ω A else 0) ω := by
    unfold row
    rw [tsum_eq_sum (s := S)]
    · exact Finset.sum_congr rfl fun A hA => by simp [summand,entry,hA]
    intro A hA
    simp [entry,hA]
  have hi A : Integrable (summand L f A) μ := by
    have hm' : Measurable (summand L f A) :=
      (((hm A).const_smul (pathWeight L A).toReal).div_const _).indicator (measurable_occ A)
    refine hM.mono' hm'.aestronglyMeasurable ?_
    filter_upwards [hB] with ω ⟨r,hr,hle⟩
    rw [← Finset.sum_singleton (f := fun A => summand L f A ω) A, he]
    exact (core_bound hL hr le_rfl hC p (hb hr le_rfl) _).trans hle
  change Tendsto (fun S : Finset (Path n) => ∑ A ∈ S, ∫ ω, summand L f A ω ∂μ) atTop _
  simp_rw [← integral_finsetSum _ (fun A _ => hi A)]
  apply tendsto_integral_filter_of_dominated_convergence M
    (.of_forall fun S => (integrable_finsetSum S (fun A _ => hi A)).1) _ hM
  · filter_upwards [hB] with ω ⟨r,hr,_⟩
    let S := Fintype.piFinset fun _ : Fin n => (window L n r).powerset
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop S] with T hT
    refine tsum_eq_sum (s := T) fun A ha => ?_
    by_cases h : pathOccurs ω A
    · have hz : pathWeight L A = 0 := by
        by_contra hn
        exact ha (hT (Fintype.mem_piFinset.mpr fun j =>
          Finset.mem_powerset.mpr (path_within hr le_rfl h hn j)))
      simp [entry,hz]
    simp [h]
  · refine .of_forall fun S => ?_
    filter_upwards [hB] with ω ⟨r,hr,hle⟩
    rw [he]
    exact (core_bound hL hr le_rfl hC p (hb hr le_rfl) _).trans hle

/-- Probability weight of one rooted finite path, including the per-site normalization. -/
@[expose] def pathMass (L : ℕ) (β : ℝ≥0) (A : Path n) :=
  (percolationMeasure L β).real {ω | pathOccurs ω A} * (pathWeight L A).toReal / (A 0).card

private theorem term_eq (L : ℕ) (β : ℝ≥0) (f : Path n → ℂ) (A : Path n) :
    (∫ ω, summand L (fun _ => f) A ω ∂percolationMeasure L β) =
      (pathMass L β A : ℂ) * f A := by
  change (∫ ω, {ω | pathOccurs ω A}.indicator (fun _ => entry L f A) ω ∂percolationMeasure L β) = _
  rw [integral_indicator (measurable_occ A),setIntegral_const]
  simp only [entry,pathMass,Complex.real_smul,Complex.ofReal_div,Complex.ofReal_mul,Complex.ofReal_natCast]
  ring

theorem cast_bracket (L : ℕ) (β : ℝ≥0) (f : Path n → ℝ) :
    rootBracketComplex L β (F16.pathSum L n fun A => (f A : ℂ)) =
      (rootBracketReal L β (F16.pathSum L n f) : ℂ) := by
  rw [rootBracketReal,rootBracketComplex,← integral_complex_ofReal]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  unfold F16.pathSum finLift
  dsimp only
  split <;> simp [Complex.ofReal_tsum,Complex.real_smul]

theorem path_series (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {C : ℝ} (hC : 0 ≤ C) (p : ℕ) (f : Path n → ℂ)
    (hb : ∀ Q : Finset Site, ∀ A, (∀ j, A j ⊆ Q) → ‖f A‖ ≤ C * (Q.card : ℝ)^p) :
    HasSum (fun A => (pathMass L β A : ℂ) * f A)
      (rootBracketComplex L β (F16.pathSum L n f)) := by
  have h := sum_integral hL hβ (fun _ => f) (fun _ => measurable_const) hC p (fun _ => hb)
  simp only [term_eq,row_eq] at h
  exact h

private def linked (L : ℕ) (F : Path n → Shape → ℂ) : Score n :=
  fun D ω A => off L (pathUnion A) ω (trunc D (F A))

omit [NeZero n] in
private theorem linked_bound (hL : 1 ≤ L) {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    {F : Path n → Shape → ℂ}
    (hf : ∀ Q : Shape, ∀ A, (∀ j, A j ⊆ Q) → ∀ B ⊆ Q, ‖F A B‖ ≤ C * (Q.card : ℝ)^p)
    (D : Set Site) {r σ η} (hg : good L n r σ) (hη : η ≤ σ) :
    Core L n r (C * ((window L n r).card : ℝ)^(p+1)) (linked L F D η) := by
  intro A ha
  let Q := window L n r
  have hu : pathUnion A ⊆ cube (n * (r+L+1)) := Finset.biUnion_subset.mpr fun i _ => ha i
  have hs : cube (n * (r+L+1)) ⊆ Q := cube_le (Nat.mul_le_mul_right _ (Nat.le_succ n))
  rw [linked,← off_local hg hη (Finset.Subset.refl Q) hu]
  have hb (B) : ‖trunc Q (trunc D (F A)) B‖ ≤ C * (Q.card : ℝ)^p := by
    unfold trunc
    split_ifs with h h'
    · exact hf Q A (fun j => (ha j).trans hs) B h
    all_goals rw [norm_zero]; positivity
  refine (sum_off_norm_le hL (pathUnion A) _ _ (by positivity) hb).trans ?_
  exact (mul_le_mul_of_nonneg_right (show ((pathUnion A).card : ℝ) ≤ Q.card by
    exact_mod_cast Finset.card_le_card (hu.trans hs)) (by positivity)).trans_eq (by unfold Q; ring)

private theorem linked_limit (hL : 1 ≤ L) {t : ℝ≥0} (hbt : β < t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (F : Path n → Shape → ℝ)
    (hs : ∀ z A B, F (shiftTuple z A) (B.image (· + z)) = F A B)
    {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    (hf : ∀ Q : Shape, ∀ A, (∀ j, A j ⊆ Q) → ∀ B ⊆ Q, |F A B| ≤ C * (Q.card : ℝ)^p)
    (T : Test) (hT : Represents L Complex.reCLM (linked L fun A B => F A B) T) :
    ∃ g : ℝ, HasSum (fun A => pathMass L β A * ∫ ω, ∑' Y : clustersOff (pathUnion A) ω,
      (mergeRate L (pathUnion A) Y).toReal * finLift (F A) Y ∂percolationMeasure L β) g ∧
      Tendsto (fun a : ℕ × ℝ => avg L T a.1 a.2) (limitFilter β t) (𝓝 g) := by
  let G := linked L (fun A B => (F A B : ℂ))
  have hm D A : Measurable fun η => G D η A :=
    Auxiliary45.measurable_tsum_clustersOff_complex (pathUnion A)
      (fun Y => ((mergeRate L (pathUnion A) Y).toReal : ℂ) * finLift (trunc D (fun B => (F A B : ℂ))) Y)
      (fun Y h => by simp [finLift,h])
  have hc : Covariant G := by
    intro D ω z A
    unfold G linked
    rw [union_shift]
    exact off_shift L _ _ _ _ _ _ (fun B => congrArg Complex.ofReal (hs z A B))
  have hl : Local L G := by
    intro D r σ η hg hη hD A ha
    unfold G linked
    rw [trunc_univ,off_local (U := pathUnion A) hg hη hD (Finset.biUnion_subset.mpr fun i _ => ha i)]
  have hb := linked_bound (n := n) hL hC p (F := fun A B => (F A B : ℂ))
    (fun Q A ha B hB => by simpa using hf Q A ha B hB)
  have lim := joint hbt.le (core_limit hL (zero_le.trans_lt hbt) ht Complex.reCLM G hm hc hl hC
    (p+1) (fun D {_ _ _} => hb D) T hT)
  simp only [Real.toNNReal_coe] at lim
  refine ⟨_,?_,lim⟩
  have hcl (ω A) : G univ (closeAt (pathUnion A) ω) A = G univ ω A := by
    simp only [G,linked,off_eq,Auxiliary49.clustersOff_closeAt]
  have hβ := Auxiliary545.subcrit hbt.le ht
  have h := core_sum hL hβ (G univ) (hm univ) hC (p+1) (fun {_ _ _} => hb univ)
  refine (Complex.reCLM.hasSum h).congr_fun fun A => ?_
  rw [condition_entry L β _ (hm univ) hcl,term_eq]
  have he ω : G univ ω A = ((∑' Y : clustersOff (pathUnion A) ω,
      (mergeRate L (pathUnion A) Y).toReal * finLift (F A) Y : ℝ) : ℂ) := by
    rw [Complex.ofReal_tsum]
    unfold G linked off
    rw [trunc_univ]
    apply tsum_congr; intro Y
    unfold finLift; split <;> simp
  simp only [he,integral_complex_ofReal,← Complex.ofReal_mul,Complex.reCLM_apply,Complex.ofReal_re]

private def tab (L : ℕ) (f : Path n → ℝ) : Test :=
  fun P => ∑ A ∈ finiteTuples n P, (pathWeight L A).toReal * f A

private theorem fixed (hL : 1 ≤ L) {t : ℝ≥0} (ht0 : 0 < t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (f : Path n → ℝ)
    (hs : ∀ z A, f (shiftTuple z A) = f A)
    {C : ℝ} (hC : 0 ≤ C) (p : ℕ)
    (hf : ∀ Q : Shape, ∀ A, (∀ j, A j ⊆ Q) → |f A| ≤ C * (Q.card : ℝ)^p) :
    TendstoUniformlyOn (avg L (tab L f))
      (fun x => rootBracketReal L x.toNNReal (F16.pathSum L n f)) atTop (Icc 0 (t : ℝ)) ∧
    ∀ b : ℝ≥0, b ≤ t → HasSum (fun A => pathMass L b A * f A)
      (rootBracketReal L b (F16.pathSum L n f)) := by
  let g (A) := (f A : ℂ)
  have hb : Poly C p g := fun Q A hA => by simpa [g] using hf Q A hA
  constructor
  · have h := fixed_limit hL ht0 ht Complex.reCLM g (fun _ _ z A => by simp [g,hs]) hC p hb
      (tab L f) (fun _ _ => rfl)
    simpa only [bracket,g,cast_bracket,Complex.reCLM_apply,Complex.ofReal_re] using h
  intro b hb'
  have h := Complex.reCLM.hasSum (path_series hL (Auxiliary545.subcrit hb' ht) hC p g hb)
  simpa only [g,cast_bracket,← Complex.ofReal_mul,Complex.reCLM_apply,Complex.ofReal_re] using h

private theorem weighted {ι : Type} (hL : 1 ≤ L) (A : Shape) {x : ι → Site}
    (hx : Function.Injective x) (f : ι → ℝ) {C : ℝ} (hc : 0 ≤ C) (hf : ∀ i, |f i| ≤ C) :
    |∑' i, attachWeight L A (x i) * f i| ≤ A.card * C := by
  apply (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp
  rw [← Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_natCast]
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  have hu := tsum_comp_le_tsum_of_injective hx (fun a => ENNReal.ofReal (attachWeight L A a))
  refine le_trans ?_ (mul_le_mul_left (hu.trans (show (∑' x, ENNReal.ofReal (attachWeight L A x)) ≤ (A.card : ℝ≥0∞) by
    rw [← (Equiv.Set.univ Site).tsum_eq]
    exact (Auxiliary49.mergeRate_finite_left L A univ).symm.le.trans (Auxiliary243.mergeRate_le_card hL A univ))) (ENNReal.ofReal C))
  rw [← ENNReal.tsum_mul_right]
  refine tsum_le_tsum fun i => ?_
  rw [eNorm_mul, Real.eNorm_eq_ofReal_abs, abs_of_nonneg (attachWeight_nonneg ..),
    Real.eNorm_eq_ofReal_abs]
  exact mul_le_mul_right (ENNReal.ofReal_le_ofReal (hf i)) _

private theorem weighted₂ {ι : Type} (hL : 1 ≤ L) (A B : Shape) {x : ι → Site}
    (hx : Function.Injective x) (f : ι → ι → ℝ) {C : ℝ} (hc : 0 ≤ C)
    (hf : ∀ i j, |f i j| ≤ C) :
    |∑' i, ∑' j, attachWeight L A (x i) * attachWeight L B (x j) * f i j| ≤
      A.card * (B.card * C) := by
  simp_rw [mul_assoc, tsum_mul_left]
  exact weighted hL A hx _ (by positivity) fun i => weighted hL B hx _ hc (hf i)

theorem deficit_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ+) (A B U : Finset Site) :
    |pathEndDeficit L β A B U 1 m| ≤ A.card * (B.card *
      ((volumeMoment L β 1).toReal * (volumeMoment L β m).toReal)) := by
  apply weighted₂ hL A B (Function.injective_id) (offDeficit L β U 1 m) (by positivity)
  intro u v
  refine le_trans (abs_of_nonneg (Auxiliary47.offDeficit_nonneg hb U 1 m le_rfl m.property u v)).le ?_
  exact Auxiliary271.offDeficit_le hb _ _ _ le_rfl m.property u v

private def E (L : ℕ) (β : ℝ≥0) (m : ℕ+) (A : Path n) (U : Shape) :=
  pathEndDeficit L β (A 0) (A (Fin.rev 0)) U 1 m
private theorem eshift (L : ℕ) (β : ℝ≥0) (m : ℕ+) (z : Site) (A : Path n) (U : Shape) :
    E L β m (shiftTuple z A) (U.image (· + z)) = E L β m A U := by
  unfold E pathEndDeficit
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun u => ?_
  rw [← (Equiv.addRight z).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [Auxiliary155.shiftTuple_apply,Equiv.coe_addRight,Auxiliary276.attachWeight_image,offDeficit,Auxiliary276.offMoment_image]
  congr 3
  rw [← lintegral_indicator (Auxiliary47.measurable_off_distinct _ _ _),
    ← lintegral_indicator (Auxiliary47.measurable_off_distinct _ _ _),
    ← (measurePreserving_shiftConfig L β z).lintegral_comp_emb (shiftConfig z).measurableEmbedding]
  refine lintegral_congr fun ω => ?_
  simp only [Set.indicator_apply,Set.mem_ofPred_eq,Auxiliary276.clusterOff_shiftConfig,(add_left_injective z).encard_image]
  exact if_congr (not_congr (add_left_injective z).image_injective.eq_iff) rfl rfl

omit [NeZero n] in
private theorem rate_frac (hL : 1 ≤ L) (i : Fin n) (A : Path n) (B : Shape) :
    let x := (mergeRate L (A i) B).toReal
    let y := (mergeRate L (pathUnion A) B).toReal
    |x / y| ≤ 1 ∧ y * (x / y) = x := by
  intro x y
  have hx : 0 ≤ x := ENNReal.toReal_nonneg
  have h : x ≤ y := by
    unfold x y
    apply ENNReal.toReal_mono ((Auxiliary243.mergeRate_le_card hL _ _).trans_lt (by finiteness)).ne
    rw [Auxiliary45.mergeRate_symm,Auxiliary45.mergeRate_symm L (pathUnion A)]
    exact Auxiliary2966.mergeRate_mono L B (Finset.coe_subset.mpr (Finset.subset_biUnion_of_mem A (Finset.mem_univ i)))
  rcases (hx.trans h).eq_or_lt with he|hp
  · simp [← he,le_antisymm (h.trans_eq he.symm) hx]
  exact ⟨by rw [abs_of_nonneg (div_nonneg hx hp.le)];exact div_le_one_of_le₀ h hp.le,
    mul_div_cancel₀ _ hp.ne'⟩

/-- Per-site outer variation. The coefficients select the unmarked or marked path.
The expectation of the same-side growth is left in the exterior law. -/
theorem outer (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (m : ℕ+) (i : Fin n) (c d : ℝ) :
    let F {k : ℕ} [NeZero k] (A : Path k) (U : Finset Site) :=
      pathEndDeficit L β (A 0) (A (Fin.rev 0)) U 1 m
    let M (A : Path n) := c + d * (A i).card
    let v (A : Path n) := M A * F A (pathUnion A)
    let l (A : Path (n+1)) := ((n : ℝ) * c + d * (((i.val : ℝ)+1) * (A i.succ).card +
      ((n : ℝ) - i.val) * (A i.castSucc).card)) * F A (pathUnion A)
    let ch (A : Path n) := v A * ∑ j, ∑ k ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A k)).toReal
    let g (A : Path n) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω,
        ((mergeRate L U Y).toReal * finLift (fun B => M A * (F A (U ∪ B) - F A U)) Y +
          d * (mergeRate L (A i) Y).toReal * (Y.val.encard : ℝ≥0∞).toReal *
            finLift (fun B => F A (U ∪ B)) Y) ∂percolationMeasure L β
    ∃ a b e : ℝ, HasSum (fun A => pathMass L β A * l A) a ∧
      HasSum (fun A => pathMass L β A * ch A) b ∧ HasSum (fun A => pathMass L β A * g A) e ∧
      HasDerivWithinAt (fun x : ℝ => rootBracketReal L x.toNNReal (F16.pathSum L n v))
        (a - b + e) (Ici 0) β := by
  obtain _|r := n
  · exact (NeZero.ne 0 rfl).elim
  intro F M v l ch g
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  have hbt' := ENNReal.coe_lt_coe.mp hbt
  have ht0 := zero_le.trans_lt hbt'
  let K := (volumeMoment L β 1).toReal * (volumeMoment L β m).toReal
  have hk : 0 ≤ K := by unfold K; positivity
  have bF {k : ℕ} [NeZero k] (Q : Shape) (A : Path k) (ha : ∀ j, A j ⊆ Q) (U) :
      |F A U| ≤ K * (Q.card : ℝ)^2 := by
    refine (deficit_bound hL hβ m _ _ _).trans ?_
    rw [pow_two,mul_comm K, mul_assoc]
    gcongr <;> exact ha _
  have bc {k : ℕ} {Q : Shape} {A : Path k} (ha : ∀ j, A j ⊆ Q) (j) :
      |((A j).card : ℝ)| ≤ Q.card := by rw [abs_of_nonneg (by positivity)]; exact_mod_cast Finset.card_le_card (ha j)
  let C := |c| + |d|
  have hC : 0 ≤ C := by unfold C; positivity
  have bm {Q : Shape} {A : Path (r+1)} (ha : ∀ j, A j ⊆ Q) (hq : 1 ≤ (Q.card : ℝ)) :
      |M A| ≤ C * Q.card := by
    unfold M C
    rw [add_mul]
    refine (abs_add_le ..).trans (add_le_add (le_mul_of_one_le_right (abs_nonneg _) hq) ?_)
    rw [abs_mul]; exact mul_le_mul_of_nonneg_left (bc ha i) (abs_nonneg _)
  have bv (Q : Shape) (A : Path (r+1)) (ha : ∀ j, A j ⊆ Q) : |v A| ≤ C * K * (Q.card : ℝ)^3 := by
    unfold v; rw [abs_mul]
    rcases Q.eq_empty_or_nonempty with rfl|hn
    · simp [show F A (pathUnion A) = 0 from abs_nonpos_iff.mp (by simpa using bF ∅ A ha (pathUnion A))]
    exact (mul_le_mul (bm ha (by exact_mod_cast hn.card_pos)) (bF Q A ha _) (abs_nonneg _)
      (by positivity)).trans_eq (by ring)

  let a := ((r+1 : ℕ) : ℝ) * c
  let u := (i.val : ℝ) + 1
  let w := ((r+1 : ℕ) : ℝ) - i.val
  have bl (Q : Shape) (A : Path (r+2)) (ha : ∀ j, A j ⊆ Q) :
      |l A| ≤ (|a| + |d| * (|u| + |w|))*K*(Q.card : ℝ)^3 := by
    unfold l; rw [abs_mul]
    rcases Q.eq_empty_or_nonempty with rfl|hn
    · simp [show F A (pathUnion A) = 0 from abs_nonpos_iff.mp (by simpa using bF ∅ A ha (pathUnion A))]
    have hq : 1 ≤ (Q.card : ℝ) := by exact_mod_cast hn.card_pos
    have h : |a+d*(u*(A i.succ).card+w*(A i.castSucc).card)| ≤
        (|a| + |d| * (|u| + |w|))*Q.card := by
      rw [add_mul |a|, mul_assoc |d|,add_mul |u|]
      refine (abs_add_le ..).trans (add_le_add (le_mul_of_one_le_right (abs_nonneg _) hq) ?_)
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ((abs_add_le ..).trans ?_) (abs_nonneg _)
      rw [abs_mul,abs_mul]; gcongr <;> exact bc ha _
    exact (mul_le_mul h (bF Q A ha _) (abs_nonneg _) (by positivity)).trans_eq (by ring)
  have sF {k : ℕ} [NeZero k] (z : Site) (A : Path k) (U : Shape) :
      F (shiftTuple z A) (U.image (· + z)) = F A U := eshift L β m z A U
  have sc {k : ℕ} (z : Site) (A : Path k) (j) : (shiftTuple z A j).card = (A j).card := by
    rw [Auxiliary155.shiftTuple_apply,Finset.card_image_of_injective _ (add_left_injective z)]
  have sv z A : v (shiftTuple z A) = v A := by simp only [v,M,sc,union_shift,sF]
  have hv := fixed hL ht0 ht v sv (by positivity) 3 bv
  have hl := fixed hL ht0 ht l (by intros; simp only [l,sc,union_shift,sF]) (by positivity) 3 bl
  have hh := fixed hL ht0 ht ch (by intros; simp only [ch,sv,Auxiliary155.shiftTuple_apply,
    Finset.coe_image,Auxiliary45.mergeRate_shift]) (C := C*K*((r+1 : ℕ) : ℝ)^2) (by positivity) 4 (by
      intro Q A ha
      have hp : 0 ≤ chords L A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      change |v A * chords L A| ≤ _
      rw [abs_mul,abs_of_nonneg hp]
      exact (mul_le_mul (bv Q A ha) (chord_rate_le hL ha) hp (by positivity)).trans_eq (by ring))

  let G (A : Path (r+1)) (B : Shape) := M A * (F A (pathUnion A ∪ B) - F A (pathUnion A)) +
    d * ((mergeRate L (A i) B).toReal / (mergeRate L (pathUnion A) B).toReal) * B.card * F A (pathUnion A ∪ B)
  have sg z A B : G (shiftTuple z A) (B.image (· + z)) = G A B := by
    simp only [G,M,union_shift,← Finset.image_union,sF,Auxiliary155.shiftTuple_apply,Finset.coe_image,
      Auxiliary45.mergeRate_shift,Finset.card_image_of_injective _ (add_left_injective z)]
  have bg (Q : Shape) A (ha : ∀ j, A j ⊆ Q) B (hB : B ⊆ Q) :
      |G A B| ≤ (2*C+|d|)*K*(Q.card : ℝ)^3 := by
    rcases Q.eq_empty_or_nonempty with rfl|hn
    · have he (U) : F A U = 0 := abs_nonpos_iff.mp (by simpa using bF ∅ A ha U)
      simp [G,he]
    unfold G
    refine (abs_add_le ..).trans ?_
    rw [abs_mul,abs_mul,abs_mul (d * _),abs_mul d]
    have hq : 1 ≤ (Q.card : ℝ) := by exact_mod_cast hn.card_pos
    have hu : |(B.card : ℝ)| ≤ Q.card := by rw [abs_of_nonneg (by positivity)];exact_mod_cast Finset.card_le_card hB
    calc
      _ ≤ C * Q.card * (K * (Q.card : ℝ)^2 + K * (Q.card : ℝ)^2) +
          |d| * 1 * Q.card * (K * (Q.card : ℝ)^2) := by
        gcongr
        · exact bm ha hq
        · exact (abs_sub ..).trans (add_le_add (bF Q A ha _) (bF Q A ha _))
        · exact (rate_frac hL i A B).1
        · exact bF Q A ha _
      _ = _ := by ring
  let T : Test := fun P => ∑ A ∈ finiteTuples (r+1) P, ∑ B ∈ P.filter (fun B => ∀ j, A j ≠ B),
    (pathWeight L A).toReal * ((mergeRate L (pathUnion A) B).toReal * G A B)
  obtain ⟨e,he,lim⟩ := linked_limit hL hbt' ht G sg (by positivity) 3 bg T (by
    intro D ω
    refine Finset.sum_congr rfl fun A ha => ?_
    rw [linked,off_part L D ω A ha,map_sum,Finset.mul_sum]
    exact Finset.sum_congr rfl fun B _ => by simp [← Complex.ofReal_mul])
  have eqG (A : Path (r+1)) (B : Shape) :
      (mergeRate L (pathUnion A) B).toReal * G A B =
      (mergeRate L (pathUnion A) B).toReal * M A * (F A (pathUnion A ∪ B) - F A (pathUnion A)) +
        d * (mergeRate L (A i) B).toReal * B.card * F A (pathUnion A ∪ B) := by
    unfold G
    linear_combination d * B.card * F A (pathUnion A ∪ B) * (rate_frac hL i A B).2
  refine ⟨_,_,e,hl.2 β hbt'.le,hh.2 β hbt'.le,he.congr_fun ?_,?_⟩
  · intro A
    congr 1
    refine integral_congr_ae (ae_of_all _ fun ω => tsum_congr fun Y => ?_)
    unfold finLift
    split
    · next h =>
        have h' := eqG A h.toFinset
        rw [h.coe_toFinset] at h'
        rw [h',h.encard_eq_coe_toFinset_card,ENat.toENNReal_coe,ENNReal.toReal_natCast];ring
    · ring

  have hlim := ((joint hbt'.le hl.1).sub (joint hbt'.le hh.1)).add lim
  simp only [Real.toNNReal_coe] at hlim
  have hs : Icc (0 : ℝ) (t : ℝ) ∈ 𝓝[Ici 0] (β : ℝ) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (β : ℝ) < t from hbt')))
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin ?_ hs
  refine cutoff_derivative_limit atTop (convex_Icc ..) ⟨β.coe_nonneg,hbt'.le⟩ (avg L (tab L v))
    (fun j x => avg L (tab L l) j x - avg L (tab L ch) j x + avg L T j x) _ _
    ?_ (fun _ hx => hv.1.tendsto_at hx) hlim
  intro j x hx
  let D := cube j
  have hi := sum_integrable L x.toNNReal D
  have hd := window_generator (fun X hF hD => @merger_generator_deriv X hF hD)
    (D := D) (Equiv.refl _) L (tab L v) hx.1
  apply ((hd.div_const (D.card : ℝ)).mono Icc_subset_Ici_self).congr_deriv
  unfold avg
  have hi' : Integrable (fun ω => tab L l (part D ω) - tab L ch (part D ω))
      (percolationMeasure L x.toNNReal) := (hi _).sub (hi _)
  rw [← sub_div,← add_div,← integral_sub (hi _) (hi _),← integral_add hi' (hi _)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  let P := part D ω
  have hp := windowPartition_ok (D := D) (Equiv.refl _) ω
  let f := fun R => ∑ A ∈ finiteTuples (r+1) R, M A * score L β m A (pathUnion A)
  have hf : tab L v = f := by
    funext R; exact Finset.sum_congr rfl fun A _ => by simp only [v,F,score];ring
  rw [hf]
  refine (finite_outer_merger hL β m i c d P hp.1 hp.2).trans ?_
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_
  · exact Finset.sum_congr rfl fun A _ => by simp only [l,F,score]; ring
  · exact Finset.sum_congr rfl fun A _ => by simp only [ch,v,M,F,score]; ring
  refine Finset.sum_congr rfl fun A ha => Finset.sum_congr rfl fun B _ => ?_
  have hm := mem_finiteTuples.mp ha
  have dis : Pairwise (Function.onFun Disjoint A) := fun i j hij =>
    hp.2 _ (hm.1 i) _ (hm.1 j) (hm.2.ne hij)
  rw [eqG,path_union_rate L hL A dis]
  simp only [score,M,F];ring
end
end Z6.Auxiliary890
