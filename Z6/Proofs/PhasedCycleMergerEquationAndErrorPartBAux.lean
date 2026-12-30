module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
import Z6.Proofs.PathDeficitsLeClosingCycleAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.GhostHittingScoreDerivativeBoundAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.PolynomialAttachmentOnInitialHistoryAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import Z6.Proofs.FourierVarianceThresholds
import Z6.Foundations.SmallFrequency
public import Z6.Proofs.CycleGeneratorRootResidualBoundAux
public import Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import Z6.Proofs.TwoContactPolynomialReductionToOne
import Z6.Proofs.TwoStageClusterExplorationTranscript
public import Z6.Proofs.TripleGeneratorFreeBoxLimitAux
public import Z6.Proofs.PhasedOuterIntegrabilityAux2

import all Z6.Proofs.ExteriorDeficitByRootExposure
import all Z6.Proofs.PhasedOuterIntegrabilityAux
import all Z6.Proofs.PhasedOuterDerivativeLimitAux
import all Z6.Proofs.PhasedOuterDerivativeLimit
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.PhasedDeficitPathInnerDerivative
import all Z6.Proofs.VolumeMarkedPathMarkedDerivativeAux
import all Z6.Proofs.DeletedMeanPhasedAttachmentVolume
import all Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import Z6.Evolution.Generator

/-! # Phased merger equation and error for two marked positions -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2972

theorem cycle_finite {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {r : ℕ} [NeZero r] (a : Fin r → ℕ) : cycleSum L β r a < ⊤ := by
  cases r with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n =>
    rw [cycleSum, Auxiliary574.rootBracket_anchored hb (n := n) (fun A =>
      cycleWeight L A * ∏ j, ((A j).encard : ℝ≥0∞) ^ a j)]
    simpa only [Auxiliary574.shapes, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      pow_zero, mul_one] using
      Auxiliary574.cycle_finite hb (fun B => (B.card : ℝ≥0∞) ^ 0) (Auxiliary574.card_moments hb 0) a

open Auxiliary877
open Auxiliary839 (cut cut_le)
noncomputable section
abbrev Wave := EuclideanSpace ℝ (Fin 6)

variable {L r : ℕ} [NeZero r] {β : ℝ≥0}

@[expose] def closeScore (L : ℕ) (i : Fin r) (w : Wave) (A : Path r) : ℂ :=
  ((mergeRate L (A (Fin.rev 0)) (A (finRotate r (Fin.rev 0)))).toReal : ℂ) *
    ∑' x : (A 0 : Set Site), ∑' y : (A i : Set Site), F16.latticePhase w (y.val - x.val)

theorem closeScore_le (L : ℕ) (i : Fin r) (w : Wave) (Q : Finset Site) (A : Path r)
    (hA : ∀ j, A j ⊆ Q) : ‖closeScore L i w A‖ ≤ 1 * (Q.card : ℝ) ^ 3 := by
  have hc (j : Fin r) : ((A j).card : ℝ) ≤ Q.card := by exact_mod_cast Finset.card_le_card (hA j)
  have hm := Auxiliary574.mergeRate_le_encard L (A (Fin.rev 0)) (A (finRotate r (Fin.rev 0)))
  rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at hm
  have hm' := ENNReal.toReal_mono (by finiteness) hm
  rw [ENNReal.toReal_natCast] at hm'
  rw [closeScore, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    one_mul, pow_succ, sq, mul_assoc]
  refine mul_le_mul (hm'.trans (hc _)) ?_ (norm_nonneg _) (by positivity)
  simp only [tsum_fintype]
  refine (norm_sum_le _ _).trans (le_trans (Finset.sum_le_sum fun x _ =>
    (norm_sum_le _ _).trans (c := (Q.card : ℝ)) (by
      simpa [F16.latticePhase, Complex.norm_exp_I_mul_ofReal] using hc i)) ?_)
  simpa using mul_le_mul_of_nonneg_right (hc 0) (Nat.cast_nonneg (α := ℝ) Q.card)

@[expose] def row (L : ℕ) (i : Fin r) (w : Wave) (η : Config) : ℂ :=
  F16.pathSum L r (closeScore L i w) η (cluster η 0) /
    (((cluster η 0).encard : ℝ≥0∞).toReal : ℂ)

theorem phase_eq (hb : (β : ℝ≥0∞) < criticalIntensity L) (i : Fin r) (w : Wave) :
    phasedCycleSum L β r i w = ∫ η, row L i w η ∂percolationMeasure L β := by
  apply integral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with η hη
  rw [row, path_row_eq]
  congr 1
  let e : {A : Path r // pathOccurs η A} ≃ cycleTuples r η (cluster η 0) :=
    Equiv.ofBijective (fun A => ⟨_, A.2⟩) (by
      constructor
      · exact fun A B h => Subtype.ext (funext fun j =>
          Finset.coe_injective (congrFun (congrArg Subtype.val h) j))
      · intro A
        have hf (j : Fin r) : (A.val j).Finite := by
          obtain ⟨x, hx⟩ := A.property.1 j
          exact hx ▸ hη x
        have he : (fun j => ((hf j).toFinset : Set Site)) = A.val :=
          funext fun j => (hf j).coe_toFinset
        exact ⟨⟨fun j => (hf j).toFinset, by unfold pathOccurs; rw [he]; exact A.2⟩, Subtype.ext he⟩)
  rw [← e.tsum_eq]
  symm
  change (∑' A : Path r, ({A : Path r | pathOccurs η A} : Set (Path r)).indicator
      (fun A => (pathWeight L A).toReal • closeScore L i w A) A) = _
  rw [← tsum_subtype]
  refine tsum_congr fun A => ?_
  have he : cycleWeight L (e A).val = pathWeight L A.val *
      mergeRate L (A.val (Fin.rev 0)) (A.val (finRotate r (Fin.rev 0))) :=
    (Finset.prod_erase_mul _ (fun j => mergeRate L (A.val j) (A.val (finRotate r j)))
      (Finset.mem_univ (Fin.rev 0))).symm
  rw [he, ENNReal.toReal_mul, Complex.ofReal_mul, Complex.real_smul, mul_assoc]
  rfl

open Auxiliary878 (chords Test avg joint part sum_integrable off_part)
open Auxiliary890 (tab fixed linked_limit pathMass)
open Auxiliary155 (rotate shiftTuple)
abbrev Block := Finset Site
abbrev Proj := ℂ →L[ℝ] ℝ
def rate (L : ℕ) (X Y : Block) := (mergeRate L X Y).toReal
def cw (L : ℕ) (A : Path r) := ∏ j, rate L (A j) (A (finRotate r j))
def pc (q : Proj) (k : Wave) (X Y : Block) := q (fourierVolume (-k) X * fourierVolume k Y)
def endRate (L : ℕ) (A : Path r) := rate L (A (Fin.rev 0)) (A (finRotate r (Fin.rev 0)))
def val (L : ℕ) (i : Fin r) (q : Proj) (k : Wave) (A : Path r) :=
  endRate L A * pc q k (A 0) (A i)
theorem close_eq (L : ℕ) (i : Fin r) (k : Wave) (A : Path r) :
    closeScore L i k A = endRate L A • (fourierVolume (-k) (A 0) * fourierVolume k (A i)) := by
  rw [closeScore, Complex.real_smul]
  congr 1
  simp only [phase_sub,tsum_mul_left,tsum_mul_right]
  exact congrArg₂ (· * ·) (Finset.tsum_subtype (A 0) _) (Finset.tsum_subtype (A i) _)

theorem closed (L : ℕ) (A : Path r) : (pathWeight L A).toReal * endRate L A = cw L A := by
  rw [pathWeight, ENNReal.toReal_prod]
  exact Finset.prod_erase_mul _ (fun j => rate L (A j) (A (finRotate r j))) (Finset.mem_univ _)

private theorem rv {n : ℕ} (i : Fin n) :
    (finRotate n i).val = if i.val + 1 < n then i.val + 1 else 0 := by
  let _ := i.neZero
  have hi := i.isLt
  rw [finRotate_apply, Fin.add_def, Fin.val_one']
  by_cases hn : n = 1
  · subst n; simp
  rw [Nat.mod_eq_of_lt (by omega : 1 < n)]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · change (i.val + 1) % n = 0
    rw [show i.val + 1 = n by omega, Nat.mod_self]

private def rect (L : ℕ) (j : Fin r) (A : Path r) (X Y : Block) :=
  ∏ l, rate L (Function.update A j Y l) (Function.update A j X (finRotate r l))

omit [NeZero r] in
private theorem ins (L : ℕ) (j : Fin r) (A : Path r) (Y : Block) :
    cw L (j.succ.insertNth Y A) = rate L (A j) Y * rect L j A (A j) Y := by
  have hv (l : Fin r) : (j.succ.succAbove l).val = if l.val ≤ j.val then l.val else l.val+1 := by
    unfold Fin.succAbove
    split_ifs with hpos hle hle
    · rfl
    · exact False.elim (hle (by exact Nat.le_of_lt_succ hpos))
    · exact False.elim (hpos (Nat.lt_succ_of_le hle))
    · rfl
  have hl (l : Fin r) : finRotate (r+1) (j.succ.succAbove l) =
      if l = j then j.succ else j.succ.succAbove (finRotate r l) := by
    apply Fin.ext
    by_cases he : l = j
    · subst l; simp
    rw [ite_eq_right he, rv, hv, hv, rv]
    simp only [Fin.ne_iff_vne] at he
    split_ifs <;> omega
  have hj : finRotate (r+1) j.succ = j.succ.succAbove (finRotate r j) := by
    apply Fin.ext; rw [rv, hv, rv]; simp only [Fin.val_succ]; split_ifs <;> omega
  simp only [cw, Fin.prod_univ_succAbove _ j.succ, hj, Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove, rect, Function.update_eq_self]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ j),
    ← Finset.mul_prod_erase _ (fun l =>
      rate L (Function.update A j Y l) (A (finRotate r l))) (Finset.mem_univ j)]
  simp only [hl, ite_true, Fin.insertNth_apply_same, Function.update_self]
  rw [mul_left_comm]
  congr 2
  apply Finset.prod_congr rfl
  intro l hl'
  have h : l ≠ j := by simpa using hl'
  simp [h]

private theorem slot (hL : 1 ≤ L) (j : Fin r) (A : Path r)
    (X Y : Block) (h : Disjoint X Y) :
    let T (B) := Function.update A j B
    rate L X Y * (cw L (T (X ∪ Y)) - cw L (T X) - cw L (T Y)) =
      cw L (j.succ.insertNth Y (T X)) + cw L (j.succ.insertNth X (T Y)) := by
  intro T
  have hs (B C) : rate L B C = rate L C B := congrArg ENNReal.toReal (Auxiliary45.mergeRate_symm L B C)
  have add₁ (B) : rect L j A B (X ∪ Y) = rect L j A B X + rect L j A B Y := by
    unfold rect
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
        ← Finset.prod_erase_mul _ (fun l => rate L (Function.update A j X l)
          (Function.update A j B (finRotate r l))) (Finset.mem_univ j),
        ← Finset.prod_erase_mul _ (fun l => rate L (Function.update A j Y l)
          (Function.update A j B (finRotate r l))) (Finset.mem_univ j)]
    simp only [Function.update_self, show ∀ C, rate L (X ∪ Y) C = rate L X C + rate L Y C from
      fun _ => rate_union_left L hL h, mul_add]
    congr 2 <;> refine Finset.prod_congr rfl fun l hl => ?_ <;> simp [Finset.ne_of_mem_erase hl]
  have add₂ (B) : rect L j A (X ∪ Y) B = rect L j A X B + rect L j A Y B := by
    let p := (finRotate r).symm j
    unfold rect
    rw [← Finset.prod_erase_mul _ _ (Finset.mem_univ p),
        ← Finset.prod_erase_mul _ (fun l => rate L (Function.update A j B l)
          (Function.update A j X (finRotate r l))) (Finset.mem_univ p),
        ← Finset.prod_erase_mul _ (fun l => rate L (Function.update A j B l)
          (Function.update A j Y (finRotate r l))) (Finset.mem_univ p)]
    simp only [show finRotate r p = j by simp [p], Function.update_self,
      show ∀ C, rate L C (X ∪ Y) = rate L C X + rate L C Y from fun C => by
        rw [hs C, hs C X, hs C Y]; exact rate_union_left L hL h, mul_add]
    congr 2 <;> refine Finset.prod_congr rfl fun l hl => ?_ <;>
      simp only [Function.update_of_ne (show finRotate r l ≠ j from fun e => Finset.ne_of_mem_erase hl ((finRotate r).eq_symm_apply.mpr e))]
  have hh (B C) : rect L j (T B) B C = rect L j A B C := by simp [T,rect]
  rw [ins,ins,show T X j = X by simp [T],show T Y j = Y by simp [T],hh,hh,hs Y X]
  change rate L X Y * (rect L j A (X ∪ Y) (X ∪ Y) - rect L j A X X - rect L j A Y Y) = _
  rw [add₁,add₂,add₂]; ring

def fresh (i j : Fin r) (q : Proj) (k : Wave) (A : Path (r+1)) :=
  ((if j ≤ i then pc q k (A 0) (A i.succ) else 0) +
    (if i ≤ j then pc q k (A 0) (A i.castSucc) else 0)) +
    (if j = 0 then pc q k (A (finRotate _ 0)) (A (finRotate _ i.castSucc)) else 0)
def more (i j : Fin r) (q : Proj) (k : Wave) (A : Path r) (B : Block) :=
  (if j = 0 then pc q k B (A i) else 0) + (if j = i then pc q k (A 0) B else 0)

private theorem marks {n : ℕ} (i j : Fin (n+1)) (hi : i ≠ 0) (q : Proj) (k : Wave)
    (X Y : Block) (hd : Disjoint X Y) (A : Path n) :
    let T (B) : Path (n+1) := j.insertNth B A
    let P : Path (n+2) := j.succ.insertNth Y (T X)
    fresh i j q k P = pc q k (T (X ∪ Y) 0) (T (X ∪ Y) i) ∧
    pc q k (T (X ∪ Y) 0) (T (X ∪ Y) i) = pc q k (T X 0) (T X i) + more i j q k (T X) Y := by
  intro T P
  have h0 := Fin.pos_iff_ne_zero.mpr hi
  have he : P 0 = T X 0 := by simp [P,Fin.insertNth_apply_below (Fin.succ_pos j)]
  have hl (h : i ≤ j) : P i.castSucc = T X i := by
    rw [← Fin.succAbove_of_castSucc_lt j.succ i (Nat.lt_succ_of_le h)]
    exact Fin.insertNth_apply_succAbove ..
  have hr (h : j < i) : P i.succ = T X i := by
    rw [← Fin.succAbove_of_le_castSucc j.succ i h]
    exact Fin.insertNth_apply_succAbove ..
  have ht (B C : Block) (l) (h : l ≠ j) : T B l = T C l := by
    rw [show T B = Function.update (T C) j B from (Fin.update_insertNth ..).symm,
      Function.update_of_ne h]
  have hf (w : Wave) : fourierVolume w (X ∪ Y) = fourierVolume w X + fourierVolume w Y :=
    Finset.sum_union hd
  unfold fresh more
  have hrot (a : Fin (n+1)) : finRotate _ a.castSucc = a.succ := finRotate_of_lt a.isLt
  by_cases hj : j = 0
  · subst j
    rw [he,hr h0,ht (X ∪ Y) X i hi,hrot i,show finRotate (n+2) 0 = (0 : Fin (n+1)).succ from hrot 0,hr h0]
    simp [P,T,Ne.symm hi,not_le.mpr h0,pc,hf,add_mul,map_add]
  rw [he,ht (X ∪ Y) X 0 (Ne.symm hj)]
  rcases lt_trichotomy i j with h|rfl|h
  · simp [hj,h.ne.symm,not_le.mpr h,h.le,hl h.le,ht (X ∪ Y) X i h.ne]
  · simp [hj,hl le_rfl,P,T,pc,hf,mul_add,map_add,add_comm]
  · simp [hj,h.ne,not_le.mpr h,h.le,hr h,ht (X ∪ Y) X i h.ne.symm]

omit [NeZero r] in
private theorem rot_sum (P : Finset Block) (e : Equiv.Perm (Fin r))
    (he : ∀ a, e (finRotate r a) = finRotate r (e a)) (f : Path r → ℝ) :
    ∑ A ∈ finiteTuples r P, cw L A * f (A ∘ e) = ∑ A ∈ finiteTuples r P, cw L A * f A := by
  let E : Equiv.Perm (Path r) := e.symm.arrowCongr (Equiv.refl _)
  have hE (A : Path r) : E A = A ∘ e := by funext a; simp [E,Equiv.arrowCongr_apply]
  refine Finset.sum_equiv E (fun A => ?_) (fun A _ => ?_)
  · rw [hE,mem_finiteTuples,mem_finiteTuples]
    symm
    refine and_congr (e.surjective.forall (p := fun j => A j ∈ P)).symm ⟨fun hi a b hab => ?_,fun h => h.comp e.injective⟩
    obtain ⟨a,rfl⟩ := e.surjective a
    obtain ⟨b,rfl⟩ := e.surjective b
    exact congrArg e (hi hab)
  rw [hE]
  congr 1
  unfold cw
  simpa only [Function.comp_apply, he] using
    (Equiv.prod_comp e (fun l => rate L (A l) (A (finRotate r l)))).symm

def grow (L : ℕ) (i : Fin r) (q : Proj) (k : Wave) (P : Finset Block) :=
  ∑ A ∈ finiteTuples r P, cw L A * ∑ B ∈ P.filter (fun B => ∀ j, A j ≠ B),
    rate L (A 0) B * pc q k B (A i)

private theorem swap (L : ℕ) (i : Fin r) (q : Proj) (k : Wave) (P : Finset Block) :
    tab L (val L (-i) q (-k)) P = tab L (val L i q k) P := by
  simp only [tab,val,← mul_assoc,closed]
  rw [← rot_sum P (rotate i) (by intro a; simp [rotate]; abel)]
  simp [rotate,pc,mul_comm]

private theorem merge (hL : 1 ≤ L) (i : Fin r) (hi : i ≠ 0) (q : Proj) (k : Wave)
    (P : Finset Block) (hn : ∀ U ∈ P, U.Nonempty) (hd : ∀ U ∈ P, ∀ V ∈ P, U ≠ V → Disjoint U V) :
    let f := tab L (val L i q k)
    (1 / 2 : ℝ) * (∑ p ∈ P.offDiag, rate L p.1 p.2 *
      (f (insert (p.1 ∪ p.2) ((P.erase p.1).erase p.2)) - f P)) =
      (((i.val : ℝ)+1) * tab L (val L i.succ q k) P +
        ((r : ℝ)-i.val+1) * tab L (val L i.castSucc q k) P -
        tab L (fun A => val L i q k A * chords L A) P) +
      (grow L i q k P + grow L (-i) q (-k) P) := by
  obtain _|n := r
  · exact Fin.elim0 i
  intro f
  let g (A : Path (n+1)) := cw L A * pc q k (A 0) (A i)
  have hf : f = fun R => ∑ A ∈ finiteTuples (n+1) R, g A := by
    funext R; simp only [f,tab,val,← mul_assoc,closed,g]
  rw [hf]
  have hs (X Y) : rate L X Y = rate L Y X := congrArg ENNReal.toReal (Auxiliary45.mergeRate_symm L X Y)
  refine (Auxiliary890.finite_merger P hn hd (rate L) hs g (fun j A => cw L A * fresh i j q k A)
    (fun j A B => cw L A * more i j q k A B) ?_).trans ?_
  · intro X Y h j A E F
    have m := marks i j hi q k X Y h A
    have m' := marks i j hi q k Y X h.symm A
    dsimp only at m m'
    rw [Finset.union_comm Y] at m'
    have t := slot hL j E X Y h
    simp only [E,Fin.update_insertNth] at t
    dsimp only [g,E,F]
    rw [m.1,m'.1,hs Y X]
    linear_combination pc q k ((j.insertNth (X ∪ Y) A : Path (n+1)) 0) ((j.insertNth (X ∪ Y) A : Path (n+1)) i) * t +
      rate L X Y * cw L E * m.2 + rate L X Y * cw L F * m'.2
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_
  · rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, fresh, Finset.sum_add_distrib, Finset.sum_ite_eq',
      Finset.mem_univ,ite_true, mul_add, Finset.sum_add_distrib]
    have hrot := rot_sum P (finRotate _) (fun _ => rfl)
      (fun A => pc q k (A 0) (A i.castSucc)) (L := L)
    simp only [Function.comp_apply] at hrot
    rw [hrot]
    simp only [tab,val,← mul_assoc,closed,Finset.mul_sum,← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    have h := Auxiliary890.split_count i (pc q k (A 0) (A i.succ)) (pc q k (A 0) (A i.castSucc))
    rw [Finset.sum_add_distrib] at h
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    linear_combination cw L A * h
  · simp only [tab,g,val,← mul_assoc,closed,chords,rate,Finset.sum_filter]
  · unfold grow
    rw [← rot_sum P (rotate i) (by intro a; simp [rotate]; abel) (fun A =>
      ∑ B ∈ P.filter (fun B => ∀ j, A j ≠ B), rate L (A 0) B * pc q (-k) B (A (-i)))]
    have h (A : Path (n+1)) (B) : (∀ j, (A ∘ rotate i) j ≠ B) ↔ ∀ j, A j ≠ B :=
      ((rotate i).surjective.forall (p := fun j => A j ≠ B)).symm
    simp only [h,Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun A _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun B _ => ?_
    simp [more,mul_add,mul_ite,Finset.sum_add_distrib,rotate,pc]
    ring

private theorem pc_shift (q : Proj) (k : Wave) (X Y : Block) (z : Site) :
    pc q k (X.image (· + z)) (Y.image (· + z)) = pc q k X Y := by
  change q (Auxiliary545.V (-k) (X.image (· + z)) * Auxiliary545.V k (Y.image (· + z))) = _
  rw [← Auxiliary93.translate_apply, ← Auxiliary93.translate_apply, Auxiliary545.vshift, Auxiliary545.vshift,
    mul_mul_mul_comm, ← phase_sub, sub_self, F16.latticePhase,
    show latticeEuclid 0 = 0 by ext; simp [latticeEuclid]]
  simp [pc,Auxiliary545.V]

private theorem val_shift (L : ℕ) (i : Fin r) (q : Proj) (k : Wave) (z : Site) (A : Path r) :
    val L i q k (shiftTuple z A) = val L i q k A := by
  simp only [val,endRate,rate,Auxiliary155.shiftTuple_apply,pc_shift,Finset.coe_image,Auxiliary45.mergeRate_shift]

private theorem vb (hL : 1 ≤ L) (i : Fin r) (q : Proj) (k : Wave) (Q : Block) (A : Path r)
    (ha : ∀ j, A j ⊆ Q) (B : Block) (hb : B ⊆ Q) :
    |endRate L A * pc q k B (A i)| ≤ ‖q‖ * (Q.card : ℝ)^3 := by
  have u : |endRate L A| ≤ Q.card := by
    have h := Auxiliary545.wl hL (A (Fin.rev 0)) (A (finRotate r (Fin.rev 0)))
    rw [Complex.norm_real,Real.norm_eq_abs] at h
    exact h.trans (Nat.cast_le.mpr (Finset.card_le_card (ha _)))
  rw [abs_mul,pc,← Real.norm_eq_abs]
  refine (mul_le_mul u ((q.le_opNorm _).trans ?_) (norm_nonneg _)
    (Nat.cast_nonneg Q.card)).trans_eq (b := (Q.card : ℝ)*(‖q‖*(Q.card * (Q.card : ℝ)))) (by ring)
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (mul_le_mul ((Auxiliary545.vs _ B).trans (Nat.cast_le.mpr
    (Finset.card_le_card hb))) ((Auxiliary545.vs _ _).trans (Nat.cast_le.mpr
    (Finset.card_le_card (ha i)))) (norm_nonneg _) (by positivity)) (norm_nonneg _)
private theorem phase_transfer (hL : 1 ≤ L) {t : ℝ≥0} (ht0 : 0 < t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (i : Fin r) (q : Proj) (k : Wave) :
    TendstoUniformlyOn (avg L (tab L (val L i q k))) (fun b => q (phasedCycleSum L b.toNNReal r i k))
      atTop (Icc 0 (t : ℝ)) ∧ ∀ b : ℝ≥0, b ≤ t →
    HasSum (fun A => pathMass L b A * val L i q k A) (q (phasedCycleSum L b r i k)) := by
  have h := fixed hL ht0 ht (val L i q k) (val_shift L i q k) (norm_nonneg q) 3
    (fun Q A ha => vb hL i q k Q A ha _ (ha 0))
  have he (b : ℝ≥0) (hb : b ≤ t) :
      HasSum (fun A => pathMass L b A * val L i q k A) (q (phasedCycleSum L b r i k)) := by
    have hbt := Auxiliary545.subcrit hb ht
    rw [phase_eq hbt]
    refine (q.hasSum (Auxiliary890.path_series hL hbt zero_le_one 3 (closeScore L i k)
      (closeScore_le L i k))).congr_fun fun A => ?_
    rw [close_eq,← Complex.real_smul,map_smul,map_smul,smul_eq_mul,smul_eq_mul]; rfl
  refine ⟨h.1.congr_right ?_,he⟩
  intro b hb
  exact (h.2 b.toNNReal (Real.toNNReal_le_iff_le_coe.mpr hb.2)).unique (he _ (Real.toNNReal_le_iff_le_coe.mpr hb.2))

def gt (L : ℕ) (i : Fin r) (q : Proj) (k : Wave) (A : Path r) (B : Block) :=
  rate L (A 0) B / rate L (pathUnion A) B * (endRate L A * pc q k B (A i))
def gl (L : ℕ) (β : ℝ≥0) (i : Fin r) (q : Proj) (k : Wave) (A : Path r) :=
  ∫ ω, ∑' Y : clustersOff (pathUnion A) ω, (mergeRate L (pathUnion A) Y).toReal *
    finLift (gt L i q k A) Y ∂percolationMeasure L β

private theorem growth_transfer (hL : 1 ≤ L) {t : ℝ≥0} (hbt : β < t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (i : Fin r) (q : Proj) (k : Wave) :
    ∃ g : ℝ, HasSum (fun A => pathMass L β A * gl L β i q k A) g ∧
      Tendsto (fun a : ℕ × ℝ => avg L (grow L i q k) a.1 a.2) (Auxiliary878.limitFilter β t) (𝓝 g) := by
  refine linked_limit hL hbt ht (gt L i q k) ?_ (norm_nonneg q) 3 ?_ _ ?_
  · intro z A B
    simp only [gt,endRate,rate,Auxiliary878.union_shift,Auxiliary155.shiftTuple_apply,pc_shift,
      Finset.coe_image,Auxiliary45.mergeRate_shift]
  · intro Q A ha B hb
    rw [gt,abs_mul]
    exact (mul_le_mul (Auxiliary890.rate_frac hL 0 A B).1 (vb hL i q k Q A ha B hb)
      (abs_nonneg _) zero_le_one).trans_eq (one_mul _)
  intro D ω
  refine Finset.sum_congr rfl fun A ha => ?_
  rw [Auxiliary890.linked,off_part L D ω A ha,map_sum,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun B _ => ?_
  simp only [← Complex.ofReal_mul, Complex.reCLM_apply, Complex.ofReal_re, gt]
  rw [← closed, ← mul_assoc (mergeRate L (pathUnion A) B).toReal]
  unfold rate
  rw [(Auxiliary890.rate_frac hL 0 A B).2];ring

private theorem same (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (i : Fin r) (q : Proj) (k : Wave) :
    q (phasedCycleSum L β r (-i) (-k)) = q (phasedCycleSum L β r i k) := by
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hp := ENNReal.coe_lt_coe.mp hbt
  have hu := (phase_transfer hL (zero_le.trans_lt hp) ht (-i) q (-k)).1
  rw [funext (swap L i q k)] at hu
  have hm : (β : ℝ) ∈ Icc 0 (t : ℝ) := ⟨β.coe_nonneg,hp.le⟩
  simpa only [Real.toNNReal_coe] using tendsto_nhds_unique (hu.tendsto_at hm)
    ((phase_transfer hL (zero_le.trans_lt hp) ht i q k).1.tendsto_at hm)

private theorem variation (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (i : Fin r) (hi : i ≠ 0) (q : Proj) (k : Wave) :
    ∃ a b c : ℝ, HasSum (fun A => pathMass L β A * (val L i q k A * chords L A)) a ∧
      HasSum (fun A => pathMass L β A * gl L β i q k A) b ∧
      HasSum (fun A => pathMass L β A * gl L β (-i) q (-k) A) c ∧
      HasDerivWithinAt (fun x : ℝ => q (phasedCycleSum L x.toNNReal r i k))
        ((((i.val : ℝ)+1) * q (phasedCycleSum L β (r+1) i.succ k) +
          ((r : ℝ)-i.val+1) * q (phasedCycleSum L β (r+1) i.castSucc k) - a) +
          (b+c)) (Ici 0) β := by
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hp := ENNReal.coe_lt_coe.mp hbt
  have ht0 := zero_le.trans_lt hp
  let x := (i.val : ℝ)+1
  let y := (r : ℝ)-i.val+1
  let X := tab L (val L i.succ q k)
  let Y := tab L (val L i.castSucc q k)
  let V := tab L (val L i q k)
  let C := tab L (fun A => val L i q k A * chords L A)
  let B := grow L i q k
  let D := grow L (-i) q (-k)
  have hh := fixed hL ht0 ht (fun A => val L i q k A * chords L A)
    (by intros; simp only [val_shift,chords,Auxiliary155.shiftTuple_apply,Finset.coe_image,Auxiliary45.mergeRate_shift])
    (C := ‖q‖*(r : ℝ)^2) (by positivity) 4 (by
      intro Q A ha
      have h : 0 ≤ chords L A := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => ENNReal.toReal_nonneg
      rw [abs_mul,abs_of_nonneg h]
      exact (mul_le_mul (vb hL i q k Q A ha _ (ha 0)) (chord_rate_le hL ha) h (by positivity)).trans_eq (by ring))
  obtain ⟨b,hb',lb⟩ := growth_transfer hL hp ht i q k
  obtain ⟨c,hc,lc⟩ := growth_transfer hL hp ht (-i) q (-k)
  have lim := (((tendsto_const_nhds (x := x) |>.mul (joint hp.le (phase_transfer hL ht0 ht i.succ q k).1)).add
      (tendsto_const_nhds (x := y) |>.mul (joint hp.le (phase_transfer hL ht0 ht i.castSucc q k).1))).sub
      (joint hp.le hh.1)).add (lb.add lc)
  simp only [Real.toNNReal_coe] at lim
  refine ⟨_,b,c,hh.2 β hp.le,hb',hc,?_⟩
  have hs : Icc (0 : ℝ) (t : ℝ) ∈ 𝓝[Ici 0] (β : ℝ) :=
    inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds (Iic_mem_nhds (show (β : ℝ) < t from hp)))
  refine HasDerivWithinAt.mono_of_mem_nhdsWithin ?_ hs
  refine cutoff_derivative_limit atTop (convex_Icc ..) ⟨β.coe_nonneg,hp.le⟩ (avg L V)
    (fun j z => x * avg L X j z + y * avg L Y j z - avg L C j z + (avg L B j z + avg L D j z))
    _ _ ?_ (fun _ hz => (phase_transfer hL ht0 ht i q k).1.tendsto_at hz) lim
  intro j z hz
  let R := Auxiliary839.cube j
  have hu := sum_integrable L z.toNNReal R
  have hd := window_generator (fun W hF hD => @merger_generator_deriv W hF hD)
    (D := R) (Equiv.refl _) L V hz.1
  apply ((hd.div_const (R.card : ℝ)).mono Icc_subset_Ici_self).congr_deriv
  unfold avg
  have hu' : Integrable (fun ω => x * X (part R ω) + y * Y (part R ω)) (percolationMeasure L z.toNNReal) :=
    ((hu X).const_mul x).add ((hu Y).const_mul y)
  have hu'' : Integrable (fun ω => B (part R ω) + D (part R ω)) (percolationMeasure L z.toNNReal) :=
    (hu B).add (hu D)
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,← sub_div,← add_div,← add_div,
    ← integral_const_mul,← integral_const_mul,← integral_add ((hu X).const_mul x) ((hu Y).const_mul y),
    ← integral_sub hu' (hu C),← integral_add (hu B) (hu D),
    ← integral_add (hu'.sub' (hu C)) hu'']
  congr 1
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have ok := windowPartition_ok (D := R) (Equiv.refl _) ω
  exact merge hL i hi q k (part R ω) ok.1 ok.2

open Auxiliary155 (markedWeight mass tupleEvent siteWeight)
private theorem by_mass (i : Fin r) (f : Path r → ℝ) {a b : ℝ}
    (h : HasSum (fun A => pathMass L β A * f A) a)
    (W : Path r → ℝ≥0∞) (hb : 0 ≤ b)
    (hw : mass L β 0 (fun A => markedWeight L (markVector [0,i]) A * W A) ≤ ENNReal.ofReal b)
    (hf : ∀ A : Path r, (A 0).Nonempty →
      |f A| ≤ endRate L A * ((A 0).card * ((A i).card : ℝ)) * (W A).toReal) : |a| ≤ b := by
  let u (A : Path r) := percolationMeasure L β (tupleEvent A) * (siteWeight (A 0) 0 *
    (markedWeight L (markVector [0,i]) A * W A))
  change (∑' A, u A) ≤ _ at hw
  have ht := (hw.trans_lt ENNReal.ofReal_lt_top).ne
  have hs := ENNReal.summable_toReal ht
  rw [← h.tsum_eq,← Real.norm_eq_abs]
  refine (norm_tsum_le_tsum_norm h.summable.norm).trans ((h.summable.norm.tsum_le_tsum
    (g := fun A => (u A).toReal) ?_ hs).trans ?_)
  swap
  · rw [← ENNReal.tsum_toReal_eq (ne_top_of_tsum_ne_top ht)]
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hw).trans_eq (ENNReal.toReal_ofReal hb)
  intro A
  have he : {ω | pathOccurs ω A} = if 0 ∈ A 0 then tupleEvent A else ∅ := by
    ext ω; by_cases h0 : 0 ∈ A 0 <;> simp [Auxiliary878.occ_iff,h0]
  rw [pathMass,he]
  split_ifs with h0
  · have hp : ∏ l, ((A l).card : ℝ) ^ markVector [0,i] l =
        (A 0).card * ((A i).card : ℝ) := by
      simp only [markVector,List.count_cons,List.count_nil,pow_add,Finset.prod_mul_distrib,pow_ite]
      simp [mul_comm]
    have hc : (cycleWeight L (fun j => (A j : Set Site))).toReal =
        (pathWeight L A).toReal * endRate L A := by
      rw [closed,cycleWeight,ENNReal.toReal_prod]; rfl
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (show 0 ≤
      (percolationMeasure L β).real (tupleEvent A) * (pathWeight L A).toReal / (A 0).card by positivity)]
    simp only [u,ENNReal.toReal_mul,Auxiliary155.markedWeight_toReal,hp,hc,siteWeight,ite_eq_left h0,
      ENNReal.toReal_inv,ENNReal.toReal_natCast,Measure.real]
    exact (mul_le_mul_of_nonneg_left (hf A ⟨0,h0⟩) (by positivity)).trans_eq (by ring)
  simp only [measureReal_empty,zero_mul,zero_div,norm_zero]
  exact ENNReal.toReal_nonneg

theorem mark (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (k : Wave) (hk : ‖k‖ * corrLength L β ≤ 1) (B : Set Site) :
    ‖markResidual L β (F19.rescaledTorusFrequency 1 k) B‖ ≤ 3 / flowG L β := by
  rw [show F19.rescaledTorusFrequency 1 k = Auxiliary541.angle k by funext j; simp [F19.rescaledTorusFrequency,Auxiliary541.angle]]
  exact Auxiliary541.mark hL hβ hg k hk B

@[expose] def residual (L : ℕ) (β : ℝ≥0) (k : Wave) (A : Set Site) :=
  ‖markResidual L β (F19.rescaledTorusFrequency 1 k) A‖

@[expose] def test (L : ℕ) (β : ℝ≥0) (k : Wave) (A : Finset Site) :=
  ENNReal.ofReal (residual L β k A)

theorem residual_test (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β) (k : Wave) (hk : ‖k‖ * corrLength L β ≤ 1)
    (hv : markVariance L β (F19.rescaledTorusFrequency 1 k) ≤ ENNReal.ofReal (flowLambda L β)) :
    (∀ (A : Set Site) (x : Site), finLift (test L β k) ((fun a => x + a) '' A) =
      finLift (test L β k) A) ∧
    (∀ A : Finset Site, A.Nonempty → test L β k A ≤ ENNReal.ofReal (3 / flowG L β)) ∧
    volumeBiased L β (fun A => finLift (test L β k) A ^ 2) ≤ ENNReal.ofReal (flowLambda L β) := by
  let θ := F19.rescaledTorusFrequency 1 k
  have he (A : Set Site) (hA : A.Finite) : finLift (test L β k) A =
      ENNReal.ofReal (residual L β k A) := by
    rw [← hA.coe_toFinset, finLift_coe]
    rfl
  refine ⟨?_, fun A _ => ENNReal.ofReal_le_ofReal (mark hL hb hg k hk _), ?_⟩
  · intro A x
    by_cases hA : A.Finite
    · have hm := Auxiliary265.isCovariant_fourierMark θ
      have hfin : volumeBiased L β (fun B => ‖fourierMark θ B‖ₑ ^ 2) < ⊤ := by
        refine lt_of_le_of_lt (b := volumeBiased L β (fun _ => 1)) (Auxiliary214.volumeBiased_mono _ _ ?_) ?_
        · intro B
          rw [← ofReal_norm]
          exact pow_le_one₀ (by simp) (ENNReal.ofReal_le_one.mpr (Auxiliary265.norm_fourierMark_le θ B))
        · rw [Auxiliary265.volumeBiased_one hb]; exact ENNReal.one_lt_top
      have hc := Auxiliary140.contact_covariant hL hb _ hm hfin
      rw [he _ (hA.image _), he A hA]
      change ENNReal.ofReal ‖markResidual L β θ (x +ᵥ A)‖ = ENNReal.ofReal ‖markResidual L β θ A‖
      rw [markResidual, hc A hA x, hm A hA x, mul_left_comm (markRayleigh _ _ _),
        ← mul_sub, norm_mul, Auxiliary257.norm_mFourier_eq_one, one_mul]
      rfl
    · have hI : ¬ ((fun a => x + a) '' A).Finite :=
        fun h => hA (h.of_finite_image (add_right_injective x).injOn)
      simp only [finLift, hI, hA, dite_false]
  · refine (Auxiliary214.volumeBiased_mono _ _ ?_).trans hv
    intro A
    by_cases hA : A.Finite
    · rw [he _ hA, residual, ofReal_norm]
      exact le_rfl
    simp [finLift, hA]

end
end Auxiliary2972

namespace Auxiliary2972
open Auxiliary877
noncomputable section
open Auxiliary366 (oneContact marks tailTest contactBracket)

@[expose] def κ : ℝ := (1 / 250 : ℝ) / 8

@[expose] def twoMark (L : ℕ) (β : ℝ≥0) (r : ℕ) (n : ℝ) (B : Set Site → ℝ) :=
  contactBracket L β fun ω A _ y y' v =>
    ENNReal.ofReal ((1 + ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ) / n) ^
      (r - 2) * B A)

@[expose] def singleMark (L : ℕ) (β : ℝ≥0) (B : Set Site → ℝ) :=
  oneContact L β (fun _ A H _ _ =>
    mergeRate L A H / ENNReal.ofReal (flowG L β * chiReal L β) * ENNReal.ofReal (B A))

@[expose] def cap (r : ℕ) (lam : ℝ) := ENNReal.ofReal (lam ^ (-(κ / (16 * r))))

theorem capped {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β)
    {r : ℕ} (hr : 2 ≤ r) {n : ℝ} (hn : 0 < n)
    {lam C T : ℝ} (hl : 0 < lam) (hl₁ : lam ≤ 1) (hC : 0 < C) (hT : 0 < T)
    (B : Set Site → ℝ) (hB : ∀ A, B A ≤ 3 / flowG L β)
    (hs : singleMark L β B ≤ ENNReal.ofReal (C * lam ^ (1 + κ / 4)))
    (ht : oneContact L β (fun ω A H x v => tailTest (cap r lam)
      (ENNReal.ofReal (flowG L β)⁻¹) r (marks L β n ω A H x v)) ≤ ENNReal.ofReal (T * lam ^ 2)) :
    twoMark L β r n B ≤ ENNReal.ofReal
      (2 ^ (r - 2) * 2 * (C + 3 * T) * lam ^ (1 + κ / 16)) := by
  let f (ω : Config) (A _ : Set Site) (x v : Site) :=
    ENNReal.ofReal ((1 + ((pivotalDist ω x v : ℝ) / n)) ^ (r - 2) * B A)
  have hsplit : twoMark L β r n B ≤ (2 : ℝ≥0∞) ^ (r - 2) * 2 *
      oneContact L β (fun ω A H x v =>
        mergeRate L A H / ENNReal.ofReal (flowG L β * chiReal L β) * f ω A H x v) := by
    unfold twoMark
    refine Auxiliary366.contact_reduce hG hχ _ (by simp) _ f ?_
    intro ω A H y y' v
    have h := Auxiliary532.ofReal_poly_le (P := B A)
      (D := ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ))
      (D₁ := (pivotalDist ω y v : ℝ)) (D₂ := (pivotalDist ω y' v : ℝ)) (r - 2) hn.le
      (by push_cast; exact le_rfl) (by positivity) (by positivity) (by positivity)
    simpa only [f, mul_comm, mul_left_comm, mul_assoc] using h
  have hc := Auxiliary366.oneContact_cutoff hβ hζ r hr n hn.le (fun A _ => B A) false (cap r lam)
    (ENNReal.ofReal 3) (ENNReal.ofReal (flowG L β)⁻¹) (fun A _ _ _ _ _ => by
      rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ← div_eq_mul_inv]
      exact ENNReal.ofReal_le_ofReal (hB A))
  simp only [Bool.false_eq_true, ite_false, mul_one] at hc
  have htotal := hsplit.trans (mul_le_mul' le_rfl (hc.trans
    (add_le_add (mul_le_mul' le_rfl hs) (mul_le_mul' le_rfl ht))))
  refine htotal.trans ?_
  have hcap : cap r lam ^ r = ENNReal.ofReal (lam ^ (-(κ / 16))) := by
    unfold cap
    rw [← ENNReal.ofReal_pow (by positivity), ← Real.rpow_natCast, ← Real.rpow_mul hl.le]
    congr 2
    have hr' : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    field_simp
  have hpow : (2 : ℝ≥0∞) ^ (r - 2) * 2 = ENNReal.ofReal (2 ^ (r - 2) * 2) := by
    rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by norm_num)]
    norm_num
  rw [hcap, hpow, ← ENNReal.ofReal_mul (by positivity : 0 ≤ lam ^ (-(κ / 16))),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 3), ← ENNReal.ofReal_add (by positivity) (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_assoc (2 ^ (r - 2) * 2 : ℝ) (C + 3*T), add_mul (C : ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply add_le_add
  · rw [mul_left_comm, ← Real.rpow_add hl]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hl hl₁ (by norm_num [κ])) hC.le
  · rw [← mul_assoc, ← Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hl hl₁ (by norm_num [κ])) (by positivity)

@[expose] def waveMass (L : ℕ) (β : ℝ≥0) {r : ℕ} [NeZero r] (i : Fin r) (w : Wave) :=
  Auxiliary155.mass L β 0 (fun A => Auxiliary155.markedWeight L (markVector [0,i]) A * test L β w (A 0))

@[expose] def Control (L : ℕ) (β : ℝ≥0) (r : ℕ) [NeZero r] (d : ℝ) :=
  ∀ i : Fin r, i ≠ 0 →
    (∀ w : Wave, ‖w‖ * corrLength L β ≤ 1 →
      waveMass L β i w ≤ ENNReal.ofReal (cycleUnitU L β r * d)) ∧
    Auxiliary155.mass L β 0 (Auxiliary155.residualTerm L β (markVector [0,i]) 1 0) ≤
      ENNReal.ofReal (cycleUnitU L β r * d) ∧
    ∀ j l : Fin r, j ≠ l →
      Auxiliary155.mass L β 0 (Auxiliary155.chordTerm L (markVector [0,i]) j l) ≤
        ENNReal.ofReal (flowG L β * chiReal L β * cycleUnitU L β r * d)

variable {L r : ℕ} [NeZero r] {β : ℝ≥0}
private theorem chord_bound (hL : 1 ≤ L) {d : ℝ} (H : Control L β r d)
    (hd : 0 ≤ flowG L β * chiReal L β * cycleUnitU L β r * d)
    (i : Fin r) (hi : i ≠ 0) (q : Proj) (hq : ∀ z, |q z| ≤ ‖z‖) (k : Wave)
    {a : ℝ} (ha : HasSum (fun A => Auxiliary890.pathMass L β A * (val L i q k A * Auxiliary878.chords L A)) a) :
    |a| ≤ (r : ℝ)^2 * (flowG L β * chiReal L β * cycleUnitU L β r * d) := by
  let S (j : Fin r) := Finset.univ.filter (j < ·)
  let W (A : Path r) := ∑ j, ∑ l ∈ S j, mergeRate L (A j) (A l)
  let z := ENNReal.ofReal (flowG L β * chiReal L β * cycleUnitU L β r * d)
  refine by_mass i _ ha W (by positivity) ?_ ?_
  · simp only [W,Finset.mul_sum,Auxiliary155.mass_sum]
    have h (j : Fin r) :
        ∑ l ∈ S j, Auxiliary155.mass L β 0 (Auxiliary155.chordTerm L (markVector [0,i]) j l) ≤ (r : ℝ≥0∞) * z := by
      refine (Finset.sum_le_sum (fun l hl => (H i hi).2.2 j l (Finset.mem_filter.mp hl).2.ne)).trans ?_
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul' (Nat.cast_le.mpr ((Finset.card_le_univ _).trans_eq (Fintype.card_fin _))) le_rfl
    refine (Finset.sum_le_sum (fun j _ => h j)).trans ?_
    rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_pow (by positivity),ENNReal.ofReal_natCast,
      sq,mul_assoc]
  intro A _
  have ht (j l : Fin r) : mergeRate L (A j) (A l) ≠ ⊤ :=
    ((Auxiliary243.mergeRate_le_card hL _ _).trans_lt (by finiteness)).ne
  have he : (W A).toReal = Auxiliary878.chords L A := by
    unfold W
    rw [ENNReal.toReal_sum (fun j _ => ENNReal.sum_ne_top.mpr fun l _ => ht j l)]
    exact Finset.sum_congr rfl fun j _ => ENNReal.toReal_sum fun l _ => ht j l
  rw [← he,val,abs_mul,abs_mul,abs_of_nonneg ENNReal.toReal_nonneg,
    abs_of_nonneg (show 0 ≤ endRate L A from ENNReal.toReal_nonneg)]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ((hq _).trans (by
    rw [norm_mul]; exact mul_le_mul (Auxiliary545.vs _ _) (Auxiliary545.vs _ _) (norm_nonneg _) (by positivity)))
      ENNReal.toReal_nonneg) ENNReal.toReal_nonneg

def raw (L : ℕ) (β : ℝ≥0) (B U : Block) (k : Wave) :=
  ∫ ω, ∑' C : clustersOff U ω, ((mergeRate L B C).toReal : ℂ) *
    finLift (fourierVolume k) C ∂percolationMeasure L β

private theorem raw_bound (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β * chiReal L β) (B U : Block) (hB : B.Nonempty) (k : Wave) :
    ‖raw L β B (B ∪ U) k - ((flowG L β * chiReal L β : ℝ) : ℂ) *
      markRayleigh L β (Auxiliary543.freq k) * fourierVolume k B‖ ≤
      flowG L β * chiReal L β * B.card * (residual L β k B + Auxiliary155.residualBound L β 1 B U) := by
  let g := flowG L β * chiReal L β
  have h : 0 < g * B.card := mul_pos hg (by exact_mod_cast hB.card_pos)
  have hd := Auxiliary543.mean_difference B U k (Auxiliary545.om hb _) (Auxiliary545.om hb _)
  dsimp only at hd
  rw [Auxiliary543.original_mean B k h] at hd
  have hv := Auxiliary543.volume_mark k B
  rw [finLift_coe,Set.encard_coe_eq_coe_finsetCard,ENat.toENNReal_coe,
    ENNReal.toReal_natCast,Complex.ofReal_natCast] at hv
  let D := ∑' x, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x k
  have hD : ‖D‖ ≤ contactLossNum L β 1 B U := by
    apply tsum_of_norm_bounded
    · exact (summable_of_ne_finset_zero (s := Auxiliary47.attachCandidates L B) (fun x hx => by
        simp [Auxiliary47.attachWeight_zero_of_notMem L B x hx])).hasSum
    intro x
    rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg (Auxiliary415.attachWeight_nonneg L B x)]
    exact mul_le_mul_of_nonneg_left (Auxiliary541.phase_le hb B U x k) (Auxiliary415.attachWeight_nonneg ..)
  have he : raw L β B (B ∪ U) k - (g : ℂ) * markRayleigh L β (Auxiliary543.freq k) * fourierVolume k B =
      ((g * B.card : ℝ) : ℂ) * markResidual L β (Auxiliary543.freq k) B - D := by
    unfold raw
    rw [hv,markResidual]
    dsimp only [D,g]
    push_cast at hd ⊢
    linear_combination -hd
  rw [he]
  refine (norm_sub_le ..).trans ?_
  have hf : F19.rescaledTorusFrequency 1 k = Auxiliary543.freq k := by funext j; simp [F19.rescaledTorusFrequency,Auxiliary543.freq]
  rw [norm_mul,Complex.norm_real,Real.norm_of_nonneg h.le,residual,hf, mul_add,Auxiliary155.residualBound,
    mul_add,contactLoss,Nat.sub_self,pow_zero,mul_one,mul_div_cancel₀ _ h.ne']
  exact add_le_add le_rfl (hD.trans (le_add_of_nonneg_left (mul_nonneg h.le (abs_nonneg _))))

theorem control_scale {x : ℝ≥0∞} {lam u C d : ℝ}
    (hl : 0 < lam) (hu : 0 < u) (hc' : C ≤ d)
    (hx : x / ENNReal.ofReal u ≤ (ENNReal.ofReal lam)⁻¹ *
      ENNReal.ofReal (C * lam ^ (1 + κ / 16))) :
    x ≤ ENNReal.ofReal (u * (d * lam ^ (κ / 16))) := by
  rw [Real.rpow_add hl, Real.rpow_one, mul_left_comm, ENNReal.ofReal_mul hl.le,
    ← mul_assoc, ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hl).ne'
      ENNReal.ofReal_ne_top, one_mul] at hx
  rw [mul_comm u, ENNReal.ofReal_mul' hu.le]
  refine (ENNReal.div_le_iff (ENNReal.ofReal_pos.mpr hu).ne' ENNReal.ofReal_ne_top).mp ?_
  exact hx.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hc' (by positivity)))

end
end Auxiliary2972

theorem Auxiliary2972.residual_lift (L : ℕ) (β : ℝ≥0) (k : Auxiliary2972.Wave) (A : Set Auxiliary877.Site) :
    ENNReal.ofReal (Auxiliary2972.residual L β k A) = finLift (Auxiliary2972.test L β k) A := by
  by_cases h : A.Finite
  · rw [← h.coe_toFinset, finLift_coe]
    rfl
  simp [Auxiliary2972.residual, finLift, h, markResidual, fourierMark, contactOperator,
    Set.Infinite.encard_eq h]

end Z6
