module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux
public import Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import all Z6.Proofs.CappedDeficitPathExteriorRootBoundsAux
import all Z6.Proofs.HigherTripleContactPairMoment

/-!
# Extracting the path tests from the finite sum

Pair additivity below uses the subcritical cluster decomposition.
-/

@[expose] public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2977.PathErrorMajorantsAfterTruncationChoice

noncomputable section

open Auxiliary1304
variable {L : ℕ} {β : ℝ≥0}

def Y (L : ℕ) (β : ℝ≥0) : Test := fun A F =>
  mergeRate L A F / ENNReal.ofReal (flowG L β * chiReal L β)

def ratio : Test := fun A F => (A.encard : ℝ≥0∞) / (F.encard : ℝ≥0∞)

def unmarked (L : ℕ) (β : ℝ≥0) : Test := fun A F =>
  2 * Y L β A F * loss L β 1 A F + ratio A F * loss L β 1 A F ^ 2

def second (L : ℕ) (β : ℝ≥0) : Test := fun A F =>
  Y L β A F * loss L β 2 A F + Y L β A F * Z L β F * loss L β 1 A F +
    ratio A F * loss L β 1 A F * loss L β 2 A F

def markedRoot (L : ℕ) (β : ℝ≥0) : Test := fun A F =>
  Y L β A F * (Z L β F * (D₁ L β A + loss L β 1 A F))

def markedDomain (L : ℕ) (β : ℝ≥0) : Test := fun A F => Y L β A F * loss L β 1 A F

def zz (L : ℕ) (β : ℝ≥0) (A : Set Pt) :=
  (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)

def probe (L : ℕ) (β : ℝ≥0) (q : Fin 3) (k : Vec) (A : Set Pt) :=
  if q = 0 then D₁ L β A else if q = 1 then D₂ L β A else ‖markResidual L β (Auxiliary541.angle k) A‖ₑ

def summand (L : ℕ) (β : ℝ≥0) (k : Vec) (i j : Fin 3) (p p' : Fin 2) (q : Fin 3) : Test :=
  fun A F => zz L β A ^ i.val * zz L β F ^ j.val *
    (Y L β A F * (probe L β q k A + loss L β (p.val+1) A F) +
      (probe L β q k F + loss L β (p.val+1) F A) * loss L β (p'.val+1) A F +
      ratio A F * loss L β (p.val+1) A F * loss L β (p'.val+1) A F)

def allTests (L : ℕ) (β : ℝ≥0) :=
  ⨆ k : {k : Vec // ‖k‖ * corrLength L β ≤ 1},
    ∑ i : Fin 3, ∑ j ∈ Finset.univ.filter (fun j : Fin 3 => i.val + j.val ≤ 2),
      ∑ p : Fin 2, ∑ p' : Fin 2, ∑ q : Fin 3,
        pair L β (summand L β k i j p p' q)

structure PairBounds (L : ℕ) (β : ℝ≥0) (D : ℝ≥0∞) : Prop where
  wave : ∀ k : Vec, ‖k‖ * corrLength L β ≤ 1 → pair L β (ht L β k) ≤ D
  volume : pair L β (fun A B => Z L β A * ht L β 0 A B) ≤ D
  moment : pair L β (kt L β) ≤ D
  plain : pair L β (unmarked L β) ≤ D
  extra : pair L β (fun A F => Z L β A * unmarked L β A F) ≤ D
  high : pair L β (second L β) ≤ D
  root : pair L β (markedRoot L β) ≤ D
  domain : pair L β (markedDomain L β) ≤ D

private theorem pair_mono {f g : Test} (h : ∀ A F, f A F ≤ g A F) :
    pair L β f ≤ pair L β g :=
  ENNReal.div_le_div_right (Auxiliary253.pairNum_mono h) _

private theorem pair_plus (hb : (β : ℝ≥0∞) < criticalIntensity L) (f g : Test) :
    pair L β (fun A F => f A F + g A F) = pair L β f + pair L β g := by
  unfold pair
  rw [← ENNReal.add_div]
  exact congrArg (· / ENNReal.ofReal (flowG L β * chiReal L β ^ 2)) (Auxiliary253.pairNum_add hb f g)

private theorem extract_test {d : ℝ≥0∞} (h : allTests L β ≤ d) (k : Vec)
    (hk : ‖k‖ * corrLength L β ≤ 1) (i j : Fin 3) (hij : i.val + j.val ≤ 2)
    (p p' : Fin 2) (q : Fin 3) :
    pair L β (summand L β k i j p p' q) ≤ d := by
  refine le_trans ?_ ((le_iSup _ (⟨k,hk⟩ : {k : Vec // ‖k‖ * corrLength L β ≤ 1})).trans h)
  refine le_trans ?_ (Finset.single_le_sum (f := _) (fun _ _ => bot_le) (Finset.mem_univ i))
  refine le_trans ?_ (Finset.single_le_sum (f := _) (fun _ _ => bot_le)
    (Finset.mem_filter.mpr ⟨Finset.mem_univ j,hij⟩))
  refine le_trans ?_ (Finset.single_le_sum (f := _) (fun _ _ => bot_le) (Finset.mem_univ p))
  refine le_trans ?_ (Finset.single_le_sum (f := _) (fun _ _ => bot_le) (Finset.mem_univ p'))
  exact Finset.single_le_sum (f := fun q => pair L β (summand L β k i j p p' q)) (fun _ _ => bot_le) (Finset.mem_univ q)

private theorem first_le (k : Vec) (p p' : Fin 2) (q : Fin 3) (A F : Set Pt) :
    Y L β A F * (probe L β q k A + loss L β (p.val+1) A F) ≤
      summand L β k 0 0 p p' q A F := by
  simp only [summand, Fin.val_zero, pow_zero, one_mul]
  exact le_self_add.trans le_self_add

private theorem snd_le (k : Vec) (p p' : Fin 2) (q : Fin 3) (A F : Set Pt) :
    (probe L β q k F + loss L β (p.val+1) F A) * loss L β (p'.val+1) A F ≤
      summand L β k 0 0 p p' q A F := by
  simp only [summand, Fin.val_zero, pow_zero, one_mul]
  exact le_add_self.trans le_self_add

private theorem last_le (k : Vec) (p p' : Fin 2) (q : Fin 3) (A F : Set Pt) :
    ratio A F * loss L β (p.val+1) A F * loss L β (p'.val+1) A F ≤
      summand L β k 0 0 p p' q A F := by
  simp only [summand, Fin.val_zero, pow_zero, one_mul]
  exact le_add_self

private theorem left_mark (hz : 0 < zetaReal L β)
    (k : Vec) (p p' : Fin 2) (q : Fin 3) (A F : Set Pt) :
    Z L β A * summand L β k 0 0 p p' q A F ≤ summand L β k 1 0 p p' q A F := by
  simp only [summand, Fin.val_zero, Fin.val_one, pow_one, pow_zero, one_mul, mul_one]
  apply mul_le_mul_left
  unfold Z zz normalizedVolume
  rw [ENNReal.ofReal_div_of_pos hz]
  exact ENNReal.div_le_div_right ENNReal.ofReal_toReal_le _

private theorem right_mark (hz : 0 < zetaReal L β)
    (k : Vec) (p p' : Fin 2) (q : Fin 3) (A F : Set Pt) :
    Z L β F * summand L β k 0 0 p p' q A F ≤ summand L β k 0 1 p p' q A F := by
  simp only [summand, Fin.val_zero, Fin.val_one, pow_one, pow_zero, one_mul]
  apply mul_le_mul_left
  unfold Z zz normalizedVolume
  rw [ENNReal.ofReal_div_of_pos hz]
  exact ENNReal.div_le_div_right ENNReal.ofReal_toReal_le _

private theorem join {d : ℝ≥0∞} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    {f : Test} (g h k m : Test) (hg : pair L β g ≤ d) (hh : pair L β h ≤ d)
    (hk : pair L β k ≤ d) (hm : pair L β m ≤ d)
    (hle : ∀ A F, f A F ≤ g A F + h A F + k A F + m A F) :
    pair L β f ≤ 4*d := by
  refine (pair_mono hle).trans ?_
  rw [pair_plus hb, pair_plus hb, pair_plus hb]
  exact (add_le_add (add_le_add (add_le_add hg hh) hk) hm).trans_eq (by ring)

theorem pair_bounds (hb : (β : ℝ≥0∞) < criticalIntensity L) {d : ℝ≥0∞}
    (h : allTests L β ≤ d) : PairBounds L β (4*d) := by
  have hz := zero_lt_one.trans_le (one_le_zetaReal (L := L) (β := (β : ℝ)) (by simpa using hb))
  have h0 : ‖(0 : Vec)‖ * corrLength L β ≤ 1 := by simp
  have e := extract_test h 0 h0
  have e0 := e 0 0 (by decide)
  have e1 := e 1 0 (by decide)
  have e2 := e 0 1 (by decide)
  have hd : d ≤ 4*d := le_mul_of_one_le_left bot_le (by norm_num)
  have ha (A F : Set Pt) : markedDomain L β A F ≤ summand L β 0 0 0 0 0 0 A F :=
    (mul_le_mul_right le_add_self _).trans (first_le 0 0 0 0 A F)
  have hu (A F : Set Pt) : unmarked L β A F ≤ summand L β 0 0 0 0 0 0 A F +
      summand L β 0 0 0 0 0 0 A F + summand L β 0 0 0 0 0 0 A F := by
    unfold unmarked
    rw [mul_assoc, two_mul, sq, ← mul_assoc (ratio A F)]
    exact add_le_add (add_le_add (ha A F) (ha A F)) (last_le 0 0 0 0 A F)
  constructor
  · intro k hk
    refine (pair_mono ?_).trans ((extract_test h k hk 0 0 (by decide) 0 0 2).trans hd)
    exact snd_le k 0 0 2
  · refine (pair_mono ?_).trans ((e1 0 0 2).trans hd)
    intro A F
    exact (mul_le_mul_right (snd_le 0 0 0 2 A F) _).trans (left_mark hz 0 0 0 2 A F)
  · refine join hb _ _ _ _ (e0 0 1 0) (e2 0 0 0) (e2 0 0 0) (e0 1 0 1) ?_
    intro A F
    have hm := (mul_le_mul_right (snd_le 0 0 0 0 A F) _).trans (right_mark hz 0 0 0 0 A F)
    unfold kt
    rw [mul_assoc 2, mul_assoc 2, mul_assoc (Z L β F), two_mul, ← add_assoc]
    exact add_le_add (add_le_add (add_le_add (snd_le 0 0 1 0 A F) hm) hm) (snd_le 0 1 0 1 A F)
  · refine join hb _ _ _ _ (e0 0 0 0) (e0 0 0 0) (e0 0 0 0) (e0 0 0 0) ?_
    exact fun A F => (hu A F).trans le_self_add
  · refine join hb _ _ _ _ (e1 0 0 0) (e1 0 0 0) (e1 0 0 0) (e1 0 0 0) ?_
    intro A F
    refine (mul_le_mul_right (hu A F) _).trans (le_trans ?_ le_self_add)
    rw [mul_add, mul_add]
    have hl := left_mark hz 0 0 0 0 A F
    exact add_le_add (add_le_add hl hl) hl
  · refine join hb _ _ _ _ (e0 1 0 0) (e2 0 0 0) (e0 0 1 0) (e0 0 0 0) ?_
    intro A F
    unfold second
    rw [mul_comm (Y L β A F) (Z L β F), mul_assoc (Z L β F)]
    refine le_trans (add_le_add (add_le_add ?_ ?_) (last_le 0 0 1 0 A F)) le_self_add
    · exact (mul_le_mul_right le_add_self _).trans (first_le 0 1 0 0 A F)
    · exact (mul_le_mul_right (ha A F) _).trans (right_mark hz 0 0 0 0 A F)
  · refine (pair_mono ?_).trans ((e2 0 0 0).trans hd)
    intro A F
    unfold markedRoot
    rw [mul_left_comm]
    exact (mul_le_mul_right (first_le 0 0 0 0 A F) _).trans (right_mark hz 0 0 0 0 A F)
  · exact (pair_mono ha).trans ((e0 0 0 0).trans hd)

end
end Auxiliary2977.PathErrorMajorantsAfterTruncationChoice
end Z6
