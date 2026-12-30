module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Proofs.OddFirstPathSmallNeighbourBoundaryAux
import Z6.Proofs.GenuineParityIdentificationMass
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint.Translation
import Z6.Foundations.TreeGraphBounds
import Z6.Evolution.FutureVolumeExteriorFormulaAux

/-!
# Odd-first comparison after removing a small-rate endpoint: leaf summation
An unmarked even endpoint is a cluster off the odd sets and is summed out.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary1024
open Auxiliary164
noncomputable section

/-- The path with the leaf `E` removed and the contact `O', E''` added. -/
abbrev PathG (t : ℕ) (c : Bool) : ContactGraph := ContactGraph.path (t+1) c

abbrev LeafG (t : ℕ) (c : Bool) (O E : Fin (t+1)) : ContactGraph :=
  extra (ContactGraph.path t c) O E

theorem tsum_split {t : ℕ} (E : Fin (t+2)) (F : (Fin (t+2) → Finset Site) → ℝ≥0∞) :
    ∑' A : Fin (t+2) → Finset Site, F A =
      ∑' Â : Fin (t+1) → Finset Site, ∑' B : Finset Site, F (Fin.insertNth E B Â) := by
  rw [← (Fin.insertNthEquiv (fun _ : Fin (t+2) => Finset Site) E).tsum_eq F]
  exact (tsum_prod (f := fun (B : Finset Site) (Â : Fin (t+1) → Finset Site) =>
    F (Fin.insertNth E B Â))).trans tsum_comm

theorem ins_succ {t : ℕ} (E : Fin (t+2)) (B : Finset Site) (Â : Fin (t+1) → Finset Site)
    (j : Fin (t+1)) :
    (Fin.insertNth E B Â : Fin (t+2) → Finset Site) (E.succAbove j) = Â j :=
  Fin.insertNth_apply_succAbove (α := fun _ => Finset Site) E B Â j

theorem ins_self {t : ℕ} (E : Fin (t+2)) (B : Finset Site) (Â : Fin (t+1) → Finset Site) :
    (Fin.insertNth E B Â : Fin (t+2) → Finset Site) E = B :=
  Fin.insertNth_apply_same (α := fun _ => Finset Site) E B Â

theorem union_split {t : ℕ} {c : Bool} {c' : Bool} {O E' : Fin (t+1)} (E : Fin (t+2))
    (hE : (PathG t c).odd E = false)
    (hodd : ∀ j : Fin (t+1), (ContactGraph.path t c').odd j = (PathG t c).odd (E.succAbove j))
    (B : Finset Site) (Â : Fin (t+1) → Finset Site) :
    (PathG t c).oddUnion (Fin.insertNth E B Â : Fin (t+2) → Finset Site) =
      (LeafG t c' O E').oddUnion Â := by
  ext x
  constructor
  · intro h
    obtain ⟨i, hi, hx⟩ := Finset.mem_biUnion.mp h
    have hi' := (Finset.mem_filter.mp hi).2
    have hne : i ≠ E := fun h => by simp [h, hE] at hi'
    obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
    refine Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, ?_⟩
    · exact (hodd j).trans hi'
    · exact (ins_succ E B Â j) ▸ hx
  · intro h
    obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp h
    have hj' := (Finset.mem_filter.mp hj).2
    refine Finset.mem_biUnion.mpr ⟨E.succAbove j, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, (hodd j).symm.trans hj'⟩, ?_⟩
    exact (ins_succ E B Â j).symm ▸ hx

theorem J_split {L : ℕ} {β : ℝ≥0} {t : ℕ} {c c' : Bool} {O E' : Fin (t+1)} (E : Fin (t+2))
    (hE : (PathG t c).odd E = false)
    (hodd : ∀ j : Fin (t+1), (ContactGraph.path t c').odd j = (PathG t c).odd (E.succAbove j))
    (B : Finset Site) (Â : Fin (t+1) → Finset Site) :
    J L β (PathG t c) (Fin.insertNth E B Â : Fin (t+2) → Finset Site) =
      J L β (LeafG t c' O E') Â *
        percolationMeasure L β {ω | (B : Set Site) ∈ clustersOff ((LeafG t c' O E').oddUnion Â) ω} := by
  have hu := union_split (O := O) (E' := E') (c := c) (c' := c') E hE hodd B Â
  have ho : odds (PathG t c) (Fin.insertNth E B Â : Fin (t+2) → Finset Site) =
      odds (LeafG t c' O E') Â := by
    ext ω
    simp only [odds, Set.mem_ofPred_eq]
    constructor
    · intro h j hj
      exact (ins_succ E B Â j) ▸ h (E.succAbove j) ((hodd j).symm.trans hj)
    · intro h i hi
      have hne : i ≠ E := fun h' => by simp [h', hE] at hi
      obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq hne
      exact (ins_succ E B Â j).symm ▸ h j ((hodd j).trans hi)
  have hs (j : Fin (t+1)) : sides (PathG t c) (Fin.insertNth E B Â : Fin (t+2) → Finset Site)
      (E.succAbove j) = sides (LeafG t c' O E') Â j := by
    ext ω
    simp only [sides, Set.mem_ofPred_eq, hu]
    have h1 : (Fin.insertNth E B Â : Fin (t+2) → Finset Site) (E.succAbove j) = Â j := ins_succ E B Â j
    rw [h1]
    exact imp_congr_left (by rw [← hodd j])
  have hE' : sides (PathG t c) (Fin.insertNth E B Â : Fin (t+2) → Finset Site) E =
      {ω | (B : Set Site) ∈ clustersOff ((LeafG t c' O E').oddUnion Â) ω} := by
    ext ω
    simp only [sides, Set.mem_ofPred_eq, hu, ins_self, hE, forall_const]
  unfold J boxJ
  have hp : (∏ i : Fin (PathG t c).n, percolationMeasure L β
        (sides (PathG t c) (Fin.insertNth E B Â : Fin (t+2) → Finset Site) i)) =
      percolationMeasure L β (sides (PathG t c) (Fin.insertNth E B Â : Fin (t+2) → Finset Site) E) *
      ∏ j : Fin (t+1), percolationMeasure L β
        (sides (PathG t c) (Fin.insertNth E B Â : Fin (t+2) → Finset Site) (E.succAbove j)) :=
    Fin.prod_univ_succAbove _ E
  rw [rect_mu, rect_mu, hp, ho, hE']
  simp only [hs]
  rw [mul_comm (percolationMeasure L β {ω | (B : Set Site) ∈ clustersOff _ ω}), ← mul_assoc]
  rfl

theorem mergeRate_sum (L : ℕ) (Q R : Finset Site) :
    mergeRate L Q R = ∑ z ∈ R, ENNReal.ofReal (attachWeight L Q z) := by
  rw [Auxiliary49.mergeRate_finite_left]
  exact Finset.tsum_subtype R (fun x => ENNReal.ofReal (attachWeight L Q x))

theorem one_sub_exp_le (L : ℕ) (β : ℝ≥0) (Q R B : Finset Site) :
    ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L Q (↑B ∩ ↑R)).toReal))) ≤
      ENNReal.ofReal (β : ℝ) *
        ∑ z ∈ R, (if z ∈ B then ENNReal.ofReal (attachWeight L Q z) else 0) := by
  have h1 : ((B : Set Site) ∩ (R : Set Site)) = ((R ∩ B : Finset Site) : Set Site) := by
    rw [Finset.coe_inter, Set.inter_comm]
  have hfin : mergeRate L Q (↑B ∩ ↑R) ≠ ⊤ := (Auxiliary57.mergeRate_lt_top L Q _).ne
  have h2 : ∑ z ∈ R, (if z ∈ B then ENNReal.ofReal (attachWeight L Q z) else 0) =
      mergeRate L Q (↑B ∩ ↑R) := by
    rw [h1, mergeRate_sum, Finset.sum_ite_mem]
  rw [h2]
  calc ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L Q (↑B ∩ ↑R)).toReal)))
      ≤ ENNReal.ofReal ((β : ℝ) * (mergeRate L Q (↑B ∩ ↑R)).toReal) := by
        refine ENNReal.ofReal_le_ofReal ?_
        have := Real.add_one_le_exp (-((β : ℝ) * (mergeRate L Q (↑B ∩ ↑R)).toReal))
        linarith
    _ = _ := by rw [ENNReal.ofReal_mul β.coe_nonneg, ENNReal.ofReal_toReal hfin]

theorem pt_bound (L : ℕ) (β : ℝ≥0) (γ cap : ℝ) (P Q R B : Finset Site) :
    mergeRate L P B * ((if flowLambda L β ^ γ ≤ normalizedVolume L β B then (1 : ℝ≥0∞) else 0) *
        (if (mergeRate L P B).toReal ≤ cap then
          ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L Q (↑B ∩ ↑R)).toReal))) else 0)) ≤
      ENNReal.ofReal cap * ENNReal.ofReal (β : ℝ) *
        ∑ z ∈ R, (if z ∈ B ∧ flowLambda L β ^ γ ≤ normalizedVolume L β B
          then ENNReal.ofReal (attachWeight L Q z) else 0) := by
  by_cases hp : flowLambda L β ^ γ ≤ normalizedVolume L β B
  · by_cases hr : (mergeRate L P B).toReal ≤ cap
    · simp only [hp, hr, ↓reduceIte, one_mul, and_true]
      have hm : mergeRate L P B ≤ ENNReal.ofReal cap := by
        rw [← ENNReal.ofReal_toReal (Auxiliary57.mergeRate_lt_top L P B).ne]
        exact ENNReal.ofReal_le_ofReal hr
      calc mergeRate L P B * ENNReal.ofReal (1 - Real.exp
            (-((β : ℝ) * (mergeRate L Q (↑B ∩ ↑R)).toReal)))
          ≤ ENNReal.ofReal cap * (ENNReal.ofReal (β : ℝ) *
              ∑ z ∈ R, (if z ∈ B then ENNReal.ofReal (attachWeight L Q z) else 0)) :=
            mul_le_mul hm (one_sub_exp_le L β Q R B) zero_le zero_le
        _ = _ := by rw [mul_assoc]
    · simp only [hp, hr, ↓reduceIte, mul_zero]
      exact zero_le
  · simp only [hp, ↓reduceIte, zero_mul, mul_zero, and_false]
    exact zero_le

theorem inner_bound (L : ℕ) (β : ℝ≥0) (γ cap : ℝ) (Bd : ℝ≥0∞) (U P Q R : Finset Site)
    (hζ : 0 < zetaReal L β)
    (hM : ∀ z : Site, ENNReal.ofReal cap * percolationMeasure L β
      {ω | ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β) ≤
        ((clusterOff U ω z).encard : ℝ≥0∞)} ≤ Bd) :
    ∑' B : Finset Site, percolationMeasure L β {ω | (B : Set Site) ∈ clustersOff U ω} *
      (mergeRate L P B * ((if flowLambda L β ^ γ ≤ normalizedVolume L β B then (1 : ℝ≥0∞) else 0) *
        (if (mergeRate L P B).toReal ≤ cap then
          ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L Q (↑B ∩ ↑R)).toReal))) else 0))) ≤
    ENNReal.ofReal (β : ℝ) * Bd * mergeRate L Q R := by
  let p : Finset Site → Prop := fun B => flowLambda L β ^ γ ≤ normalizedVolume L β B
  let c := ENNReal.ofReal cap * ENNReal.ofReal (β : ℝ)
  let w (z : Site) := ENNReal.ofReal (attachWeight L Q z)
  let E (B : Finset Site) := percolationMeasure L β {ω | (B : Set Site) ∈ clustersOff U ω}
  have hp : ∀ B, p B → ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β) ≤ (B.card : ℝ≥0∞) := by
    intro B hB
    have h1 : flowLambda L β ^ γ * zetaReal L β ≤ (B.card : ℝ) := by
      have := (le_div_iff₀ hζ).mp hB
      simpa only [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.toReal_natCast] using this
    calc ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β) ≤ ENNReal.ofReal (B.card : ℝ) :=
          ENNReal.ofReal_le_ofReal h1
      _ = _ := ENNReal.ofReal_natCast _
  calc _ ≤ ∑' B : Finset Site, E B * (c * ∑ z ∈ R, (if z ∈ B ∧ p B then w z else 0)) :=
        tsum_le_tsum fun B => mul_le_mul_right (pt_bound L β γ cap P Q R B) _
    _ = ∑' B : Finset Site, ∑ z ∈ R, (c * w z) * (if z ∈ B ∧ p B then E B else 0) := by
        refine tsum_congr fun B => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        split_ifs <;> simp [mul_comm]
    _ = ∑ z ∈ R, (c * w z) * ∑' B : Finset Site, (if z ∈ B ∧ p B then E B else 0) := by
        rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        refine Finset.sum_congr rfl fun z _ => ?_
        rw [ENNReal.tsum_mul_left]
    _ ≤ ∑ z ∈ R, (c * w z) * percolationMeasure L β
          {ω | ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β) ≤
            ((clusterOff U ω z).encard : ℝ≥0∞)} :=
        Finset.sum_le_sum fun z _ => mul_le_mul_right
          (leaf_prob L β U z _ p hp) _
    _ ≤ ∑ z ∈ R, (ENNReal.ofReal (β : ℝ) * w z) * Bd := by
        refine Finset.sum_le_sum fun z _ => ?_
        calc (c * w z) * _ = (ENNReal.ofReal (β : ℝ) * w z) * (ENNReal.ofReal cap *
              percolationMeasure L β {ω | ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β) ≤
                ((clusterOff U ω z).encard : ℝ≥0∞)}) := by
              simp only [c]; ring
          _ ≤ _ := mul_le_mul_right (hM z) _
    _ = ENNReal.ofReal (β : ℝ) * Bd * mergeRate L Q R := by
        rw [mergeRate_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun z _ => ?_
        simp only [w]; ring

theorem cutoff_split {L : ℕ} {β : ℝ≥0} {t : ℕ} {c c' : Bool} {O E' : Fin (t+1)} (γ : ℝ)
    (E : Fin (t+2)) (B : Finset Site) (Â : Fin (t+1) → Finset Site) :
    cutoffWeight L β (PathG t c) γ (Fin.insertNth E B Â : Fin (t+2) → Finset Site) =
      (if flowLambda L β ^ γ ≤ normalizedVolume L β B then (1 : ℝ≥0∞) else 0) *
        cutoffWeight L β (LeafG t c' O E') γ Â := by
  have hp : (∏ i : Fin (PathG t c).n, if flowLambda L β ^ γ ≤ normalizedVolume L β
        ((Fin.insertNth E B Â : Fin (t+2) → Finset Site) i) then (1 : ℝ≥0∞) else 0) =
      (if flowLambda L β ^ γ ≤ normalizedVolume L β
        ((Fin.insertNth E B Â : Fin (t+2) → Finset Site) E) then (1 : ℝ≥0∞) else 0) *
      ∏ j : Fin (t+1), if flowLambda L β ^ γ ≤ normalizedVolume L β
        ((Fin.insertNth E B Â : Fin (t+2) → Finset Site) (E.succAbove j)) then (1 : ℝ≥0∞) else 0 :=
    Fin.prod_univ_succAbove _ E
  unfold cutoffWeight
  rw [hp]
  simp only [ins_succ, ins_self]
  rfl

theorem marks_split {t : ℕ} {c : Bool} (E : Fin (t+2)) (a : Fin (t+2) → ℕ) (â : Fin (t+1) → ℕ)
    (ha : ∀ j, a (E.succAbove j) = â j) (ha0 : a E = 0) (B : Finset Site)
    (Â : Fin (t+1) → Finset Site) :
    (∏ i : Fin (PathG t c).n, (((Fin.insertNth E B Â : Fin (t+2) → Finset Site) i).card : ℝ≥0∞) ^ a i) =
      ∏ j : Fin (t+1), ((Â j).card : ℝ≥0∞) ^ â j := by
  have hp : (∏ i : Fin (PathG t c).n, (((Fin.insertNth E B Â : Fin (t+2) → Finset Site) i).card : ℝ≥0∞) ^ a i) =
      ((((Fin.insertNth E B Â : Fin (t+2) → Finset Site) E).card : ℝ≥0∞) ^ a E) *
      ∏ j : Fin (t+1), ((((Fin.insertNth E B Â : Fin (t+2) → Finset Site) (E.succAbove j)).card : ℝ≥0∞) ^
        a (E.succAbove j)) :=
    Fin.prod_univ_succAbove (fun i => ((((Fin.insertNth E B Â : Fin (t+2) → Finset Site) i).card : ℝ≥0∞) ^ a i)) E
  rw [hp, ha0, pow_zero, one_mul]
  refine Finset.prod_congr rfl fun j _ => ?_
  rw [ha j]
  have h1 : (Fin.insertNth E B Â : Fin (t+2) → Finset Site) (E.succAbove j) = Â j := ins_succ E B Â j
  rw [h1]

/-- The residual weight of the shorter path. -/
def resid (L : ℕ) (t : ℕ) (c' : Bool) (â : Fin (t+1) → ℕ) (Â : Fin (t+1) → Finset Site) : ℝ≥0∞ :=
  (∏ e : Fin t, mergeRate L (Â ((ContactGraph.path t c').ends e).1)
      (Â ((ContactGraph.path t c').ends e).2)) *
    ∏ j : Fin (t+1), ((Â j).card : ℝ≥0∞) ^ â j

theorem term_eq {L : ℕ} {β : ℝ≥0} {t : ℕ} {c c' : Bool} (E : Fin (t+2)) (O' E'' H' : Fin (t+1))
    (hE : (PathG t c).odd E = false)
    (hodd : ∀ j : Fin (t+1), (ContactGraph.path t c').odd j = (PathG t c).odd (E.succAbove j))
    (a : Fin (t+2) → ℕ) (â : Fin (t+1) → ℕ)
    (ha : ∀ j, a (E.succAbove j) = â j) (ha0 : a E = 0)
    (hprod : ∀ (Â : Fin (t+1) → Finset Site) (B : Finset Site),
      ∏ e : Fin (PathG t c).m, mergeRate L
          ((Fin.insertNth E B Â : Fin (t+2) → Finset Site) ((PathG t c).ends e).1)
          ((Fin.insertNth E B Â : Fin (t+2) → Finset Site) ((PathG t c).ends e).2) =
        mergeRate L (Â H') B * ∏ e : Fin t, mergeRate L
          (Â ((ContactGraph.path t c').ends e).1) (Â ((ContactGraph.path t c').ends e).2))
    (γ cap : ℝ) (B : Finset Site) (Â : Fin (t+1) → Finset Site) :
    J L β (PathG t c) (Fin.insertNth E B Â : Fin (t+2) → Finset Site) *
      anchor ((Fin.insertNth E B Â : Fin (t+2) → Finset Site) (E.succAbove O')) *
      (Wm L (PathG t c) a (Fin.insertNth E B Â : Fin (t+2) → Finset Site) *
        (cutoffWeight L β (PathG t c) γ (Fin.insertNth E B Â : Fin (t+2) → Finset Site) *
          (if (mergeRate L ((Fin.insertNth E B Â : Fin (t+2) → Finset Site) (E.succAbove H'))
              ((Fin.insertNth E B Â : Fin (t+2) → Finset Site) E)).toReal ≤ cap then
            ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L
              ((Fin.insertNth E B Â : Fin (t+2) → Finset Site) (E.succAbove O'))
              (↑((Fin.insertNth E B Â : Fin (t+2) → Finset Site) E) ∩
                ↑((Fin.insertNth E B Â : Fin (t+2) → Finset Site) (E.succAbove E'')))).toReal)))
          else 0))) =
    (J L β (LeafG t c' O' E'') Â * anchor (Â O') * resid L t c' â Â *
        cutoffWeight L β (LeafG t c' O' E'') γ Â) *
      (percolationMeasure L β {ω | (B : Set Site) ∈
          clustersOff ((LeafG t c' O' E'').oddUnion Â) ω} *
        (mergeRate L (Â H') B *
          ((if flowLambda L β ^ γ ≤ normalizedVolume L β B then (1 : ℝ≥0∞) else 0) *
            (if (mergeRate L (Â H') B).toReal ≤ cap then
              ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L (Â O')
                (↑B ∩ ↑(Â E''))).toReal))) else 0)))) := by
  have h1 : ∀ j, (Fin.insertNth E B Â : Fin (t+2) → Finset Site) (E.succAbove j) = Â j :=
    fun j => ins_succ E B Â j
  have h2 : (Fin.insertNth E B Â : Fin (t+2) → Finset Site) E = B := ins_self E B Â
  have hW : Wm L (PathG t c) a (Fin.insertNth E B Â : Fin (t+2) → Finset Site) =
      mergeRate L (Â H') B * resid L t c' â Â := by
    unfold Wm resid
    rw [hprod Â B, marks_split E a â ha ha0 B Â]
    ring
  rw [J_split (O := O') (E' := E'') (c' := c') E hE hodd B Â, hW,
    cutoff_split (O := O') (E' := E'') (c' := c') γ E B Â, h1 O', h1 H', h1 E'', h2]
  ring

theorem leaf_bound {L : ℕ} {β : ℝ≥0} {t : ℕ} {c c' : Bool} (E : Fin (t+2)) (O' E'' H' : Fin (t+1))
    (hE : (PathG t c).odd E = false)
    (hodd : ∀ j : Fin (t+1), (ContactGraph.path t c').odd j = (PathG t c).odd (E.succAbove j))
    (a : Fin (t+2) → ℕ) (â : Fin (t+1) → ℕ)
    (ha : ∀ j, a (E.succAbove j) = â j) (ha0 : a E = 0)
    (hprod : ∀ (Â : Fin (t+1) → Finset Site) (B : Finset Site),
      ∏ e : Fin (PathG t c).m, mergeRate L
          ((Fin.insertNth E B Â : Fin (t+2) → Finset Site) ((PathG t c).ends e).1)
          ((Fin.insertNth E B Â : Fin (t+2) → Finset Site) ((PathG t c).ends e).2) =
        mergeRate L (Â H') B * ∏ e : Fin t, mergeRate L
          (Â ((ContactGraph.path t c').ends e).1) (Â ((ContactGraph.path t c').ends e).2))
    (γ cap : ℝ) (Bd : ℝ≥0∞) (hζ : 0 < zetaReal L β)
    (hM : ∀ (U : Finset Site) (z : Site), ENNReal.ofReal cap * percolationMeasure L β
      {ω | ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β) ≤
        ((clusterOff U ω z).encard : ℝ≥0∞)} ≤ Bd) :
    wsum L β (PathG t c) (E.succAbove O') a (fun A => cutoffWeight L β (PathG t c) γ A *
        (if (mergeRate L (A (E.succAbove H')) (A E)).toReal ≤ cap then
          ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L (A (E.succAbove O'))
            (A E ∩ A (E.succAbove E''))).toReal))) else 0)) ≤
      ENNReal.ofReal (β : ℝ) * Bd *
        wsum L β (LeafG t c' O' E'') O' â (fun Â => cutoffWeight L β (LeafG t c' O' E'') γ Â) := by
  unfold wsum
  refine (le_of_eq (tsum_split E _)).trans ?_
  have hW' (Â : Fin (t+1) → Finset Site) :
      Wm L (LeafG t c' O' E'') â Â = mergeRate L (Â O') (Â E'') * resid L t c' â Â := by
    unfold Wm resid
    simp only [LeafG, extra, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ]
    rw [mul_assoc]
    congr 2
    exact Fin.prod_univ_succ (fun i : Fin (t+1) => ((Â i).card : ℝ≥0∞) ^ â i)
  calc ∑' Â : Fin (t+1) → Finset Site, ∑' B : Finset Site, _
      = ∑' Â : Fin (t+1) → Finset Site,
          (J L β (LeafG t c' O' E'') Â * anchor (Â O') * resid L t c' â Â *
            cutoffWeight L β (LeafG t c' O' E'') γ Â) *
          ∑' B : Finset Site, percolationMeasure L β {ω | (B : Set Site) ∈
              clustersOff ((LeafG t c' O' E'').oddUnion Â) ω} *
            (mergeRate L (Â H') B *
              ((if flowLambda L β ^ γ ≤ normalizedVolume L β B then (1 : ℝ≥0∞) else 0) *
                (if (mergeRate L (Â H') B).toReal ≤ cap then
                  ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L (Â O')
                    (↑B ∩ ↑(Â E''))).toReal))) else 0))) := by
        refine tsum_congr fun Â => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun B => term_eq (c := c) (c' := c') E O' E'' H' hE hodd a â ha ha0 hprod γ cap B Â
    _ ≤ ∑' Â : Fin (t+1) → Finset Site,
          (J L β (LeafG t c' O' E'') Â * anchor (Â O') * resid L t c' â Â *
            cutoffWeight L β (LeafG t c' O' E'') γ Â) *
          (ENNReal.ofReal (β : ℝ) * Bd * mergeRate L (Â O') (Â E'')) :=
        tsum_le_tsum fun Â => mul_le_mul_right
          (inner_bound L β γ cap Bd _ (Â H') (Â O') (Â E'') hζ (hM _)) _
    _ = _ := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun Â => ?_
        rw [hW']
        ring

theorem leaf_zero (L : ℕ) (t : ℕ) (c : Bool) :
    (∀ j : Fin (t+1), (ContactGraph.path t (!c)).odd j = (PathG t c).odd ((0 : Fin (t+2)).succAbove j)) ∧
    (∀ (Â : Fin (t+1) → Finset Site) (B : Finset Site),
      ∏ e : Fin (PathG t c).m, mergeRate L
          ((Fin.insertNth (0 : Fin (t+2)) B Â : Fin (t+2) → Finset Site) ((PathG t c).ends e).1)
          ((Fin.insertNth (0 : Fin (t+2)) B Â : Fin (t+2) → Finset Site) ((PathG t c).ends e).2) =
        mergeRate L (Â 0) B * ∏ e : Fin t, mergeRate L
          (Â ((ContactGraph.path t (!c)).ends e).1) (Â ((ContactGraph.path t (!c)).ends e).2)) := by
  constructor
  · intro j
    simp only [ContactGraph.path, PathG, Fin.succAbove_zero, Fin.val_succ]
    cases c <;> simp <;> rcases Nat.mod_two_eq_zero_or_one (j : ℕ) with h | h <;> simp [h, Nat.add_mod]
  · intro Â B
    have h0 : (Fin.insertNth (0 : Fin (t+2)) B Â : Fin (t+2) → Finset Site) = Fin.cons B Â :=
      Fin.insertNth_zero' _ _
    rw [h0]
    have := Fin.prod_univ_succ (n := t) (fun e : Fin (t+1) => mergeRate L
          ((Fin.cons B Â : Fin (t+2) → Finset Site) ((PathG t c).ends e).1)
          ((Fin.cons B Â : Fin (t+2) → Finset Site) ((PathG t c).ends e).2))
    refine this.trans ?_
    simp only [PathG, ContactGraph.path, Fin.castSucc_zero, Fin.succ_zero_eq_one, Fin.cons_zero,
      Fin.cons_succ]
    have e1 : (Fin.cons B Â : Fin (t+2) → Finset Site) 1 = Â 0 := by
      rw [← Fin.succ_zero_eq_one]
      exact Fin.cons_succ (α := fun _ => Finset Site) B Â 0
    rw [e1, Auxiliary45.mergeRate_symm L (B : Set Site)]
    simp only [← Fin.succ_castSucc, Fin.cons_succ]

theorem leaf_last (L : ℕ) (t : ℕ) (c : Bool) :
    (∀ j : Fin (t+1), (ContactGraph.path t c).odd j =
      (PathG t c).odd ((Fin.last (t+1)).succAbove j)) ∧
    (∀ (Â : Fin (t+1) → Finset Site) (B : Finset Site),
      ∏ e : Fin (PathG t c).m, mergeRate L
          ((Fin.insertNth (Fin.last (t+1)) B Â : Fin (t+2) → Finset Site) ((PathG t c).ends e).1)
          ((Fin.insertNth (Fin.last (t+1)) B Â : Fin (t+2) → Finset Site) ((PathG t c).ends e).2) =
        mergeRate L (Â (Fin.last t)) B * ∏ e : Fin t, mergeRate L
          (Â ((ContactGraph.path t c).ends e).1) (Â ((ContactGraph.path t c).ends e).2)) := by
  constructor
  · intro j
    simp only [ContactGraph.path, PathG, Fin.succAbove_last, Fin.val_castSucc]
  · intro Â B
    have h0 : (Fin.insertNth (Fin.last (t+1)) B Â : Fin (t+2) → Finset Site) = Fin.snoc Â B :=
      Fin.insertNth_last' _ _
    rw [h0]
    have := Fin.prod_univ_castSucc (n := t) (fun e : Fin (t+1) => mergeRate L
          ((Fin.snoc Â B : Fin (t+2) → Finset Site) ((PathG t c).ends e).1)
          ((Fin.snoc Â B : Fin (t+2) → Finset Site) ((PathG t c).ends e).2))
    refine this.trans ?_
    simp only [PathG, ContactGraph.path]
    simp only [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, Fin.succ_last]
    exact mul_comm _ _

theorem leaf_H_zero (t : ℕ) (c : Bool) (H : Fin (t+2))
    (h : ∃ e : Fin (t+1), (PathG t c).ends e = ((0 : Fin (t+2)), H) ∨ (PathG t c).ends e = (H, (0 : Fin (t+2)))) :
    H = (0 : Fin (t+2)).succAbove (0 : Fin (t+1)) := by
  rw [Fin.succAbove_zero]
  obtain ⟨e, he | he⟩ := h
  · have he' : (Fin.castSucc (n := t+1) e, Fin.succ (n := t+1) e) = ((0 : Fin (t+2)), H) := he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he'
    have h3 : e = 0 := by
      apply Fin.ext
      have := congrArg Fin.val h1
      simpa using this
    rw [← h2, h3]
  · have he' : (Fin.castSucc (n := t+1) e, Fin.succ (n := t+1) e) = (H, (0 : Fin (t+2))) := he
    exact absurd (Prod.mk.inj he').2 (Fin.succ_ne_zero _)

theorem leaf_H_last (t : ℕ) (c : Bool) (H : Fin (t+2))
    (h : ∃ e : Fin (t+1), (PathG t c).ends e = (Fin.last (t+1), H) ∨ (PathG t c).ends e = (H, Fin.last (t+1))) :
    H = (Fin.last (t+1)).succAbove (Fin.last t) := by
  rw [Fin.succAbove_last]
  obtain ⟨e, he | he⟩ := h
  · have he' : (Fin.castSucc (n := t+1) e, Fin.succ (n := t+1) e) = (Fin.last (t+1), H) := he
    exact absurd (Prod.mk.inj he').1 (Fin.castSucc_lt_last e).ne
  · have he' : (Fin.castSucc (n := t+1) e, Fin.succ (n := t+1) e) = (H, Fin.last (t+1)) := he
    obtain ⟨h1, h2⟩ := Prod.mk.inj he'
    have h3 : e = Fin.last t := Fin.succ_injective _ (by rw [h2]; exact (Fin.succ_last t).symm)
    rw [← h1, h3]

/-- The truncated test: rate cap on the neighbour contact times the shared-boundary factor. -/
def psi (L : ℕ) (β : ℝ≥0) (cap : ℝ) {n : ℕ} (H O E E' : Fin n)
    (A : Fin n → Finset Site) : ℝ≥0∞ :=
  if (mergeRate L (A H) (A E)).toReal ≤ cap then
    ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L (A O) (A E ∩ A E')).toReal))) else 0

theorem psi_move (L : ℕ) (β : ℝ≥0) (cap : ℝ) (g : ContactGraph) (H O E E' : Fin g.n) (z : Site)
    (A : Tup g) : psi L β cap H O E E' (move z A) = psi L β cap H O E E' A := by
  have hinj : Function.Injective (fun x : Site => x + z) := add_left_injective z
  unfold psi
  simp only [move_coe, ← Set.image_inter hinj, Auxiliary45.mergeRate_shift]

theorem touches_leaf (t : ℕ) (ht : 1 ≤ t) (c : Bool) (O' E'' : Fin (t+1)) (i : Fin (t+1)) :
    ∃ e, ((LeafG t c O' E'').ends e).1 = i ∨ ((LeafG t c O' E'').ends e).2 = i := by
  cases i using Fin.cases with
  | zero => exact ⟨Fin.succ (⟨0, by omega⟩ : Fin t), Or.inl rfl⟩
  | succ i => exact ⟨Fin.succ i, Or.inr rfl⟩

theorem main_chain {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {t : ℕ} (ht : 1 ≤ t)
    {c c' : Bool} (E : Fin (t+2)) (O' E'' H' : Fin (t+1))
    (hE : (PathG t c).odd E = false)
    (hodd : ∀ j : Fin (t+1), (ContactGraph.path t c').odd j = (PathG t c).odd (E.succAbove j))
    (hO' : (ContactGraph.path t c').odd O' = true)
    (a : Fin (t+2) → ℕ) (â : Fin (t+1) → ℕ)
    (ha : ∀ j, a (E.succAbove j) = â j) (ha0 : a E = 0)
    (hprod : ∀ (Â : Fin (t+1) → Finset Site) (B : Finset Site),
      ∏ e : Fin (PathG t c).m, mergeRate L
          ((Fin.insertNth E B Â : Fin (t+2) → Finset Site) ((PathG t c).ends e).1)
          ((Fin.insertNth E B Â : Fin (t+2) → Finset Site) ((PathG t c).ends e).2) =
        mergeRate L (Â H') B * ∏ e : Fin t, mergeRate L
          (Â ((ContactGraph.path t c').ends e).1) (Â ((ContactGraph.path t c').ends e).2))
    (γ cap : ℝ) (Bd : ℝ≥0∞) (hζ : 0 < zetaReal L β)
    (hM : ∀ (U : Finset Site) (z : Site), ENNReal.ofReal cap * percolationMeasure L β
      {ω | ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β) ≤
        ((clusterOff U ω z).encard : ℝ≥0∞)} ≤ Bd)
    (r : Fin (PathG t c).n) :
    exposureSum L β (PathG t c) r (joLaw (PathG t c)) (joEta (PathG t c)) a
      (withCutoff L β (PathG t c) a γ fun _ A _ _ =>
        psi L β cap (E.succAbove H') (E.succAbove O') E (E.succAbove E'') A) ≤
      ENNReal.ofReal (β : ℝ) * Bd * ∑ b, block L β (LeafG t c' O' E'') O' â γ b := by
  refine (jo_le L β (PathG t c) r a γ _).trans ?_
  have hw (z : Site) (A : Tup (PathG t c)) :
      Wm L (PathG t c) a (move z A) * (cutoffWeight L β (PathG t c) γ (move z A) *
        psi L β cap (E.succAbove H') (E.succAbove O') E (E.succAbove E'') (move z A)) =
      Wm L (PathG t c) a A * (cutoffWeight L β (PathG t c) γ A *
        psi L β cap (E.succAbove H') (E.succAbove O') E (E.succAbove E'') A) := by
    exact congrArg₂ (· * ·) (Wm_move L (PathG t c) a z A)
      (congrArg₂ (· * ·) (cutoffWeight_move L β (PathG t c) γ z A)
        (psi_move L β cap (PathG t c) _ _ _ _ z A))
  have hroot := reroot_gen L β (PathG t c) r (E.succAbove O')
    (fun A => Wm L (PathG t c) a A * (cutoffWeight L β (PathG t c) γ A *
      psi L β cap (E.succAbove H') (E.succAbove O') E (E.succAbove E'') A)) hw
  have hle := leaf_bound (L := L) (β := β) (c := c) (c' := c') E O' E'' H' hE hodd a â ha ha0 hprod
    γ cap Bd hζ hM
  have hmass := mass_le_blocks (L := L) (β := β) (g := LeafG t c' O' E'') hβ O' O' hO'
    (touches_leaf t ht c' O' E'') â γ
  have hm2 := (wsum_leaf_eq L β (LeafG t c' O' E'') O' â γ).le.trans hmass
  exact hroot.le.trans (hle.trans (mul_le_mul_right hm2 _))

theorem rpow_three_halves (g : ℝ) (hg : 0 < g) : g ^ (3 / 2 : ℝ) = Real.sqrt g * g := by
  rw [Real.sqrt_eq_rpow]
  calc g ^ (3 / 2 : ℝ) = g ^ (1 / 2 : ℝ) * g ^ (1 : ℝ) := by rw [← Real.rpow_add hg]; norm_num
    _ = _ := by rw [Real.rpow_one]

theorem susc_markov {L : ℕ} {β : ℝ≥0} (U : Finset Site) (z : Site) (τ : ℝ≥0∞) :
    τ * percolationMeasure L β {ω | τ ≤ ((clusterOff U ω z).encard : ℝ≥0∞)} ≤
      susceptibility L β := by
  have hmeas : Measurable fun ω : Config => ((cluster ω z).encard : ℝ≥0∞) :=
    Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster z)
  have hsub : {ω : Config | τ ≤ ((clusterOff U ω z).encard : ℝ≥0∞)} ⊆
      {ω : Config | τ ≤ ((cluster ω z).encard : ℝ≥0∞)} := by
    intro ω h
    have h' : τ ≤ ((clusterOff U ω z).encard : ℝ≥0∞) := h
    refine le_trans h' ?_
    refine ENat.toENNReal_le.2 (Set.encard_le_encard ?_)
    intro y hy
    exact cluster_mono (Auxiliary13.closeAt_le U ω) z hy.2
  calc τ * percolationMeasure L β {ω | τ ≤ ((clusterOff U ω z).encard : ℝ≥0∞)}
      ≤ τ * percolationMeasure L β {ω | τ ≤ ((cluster ω z).encard : ℝ≥0∞)} :=
        mul_le_mul_right (measure_mono hsub) _
    _ ≤ ∫⁻ ω, ((cluster ω z).encard : ℝ≥0∞) ∂percolationMeasure L β :=
        mul_meas_ge_le_lintegral hmeas τ
    _ = susceptibility L β := by
        have h := lintegral_cluster_add L β 0 z (fun K => (K.encard : ℝ≥0∞))
        simp only [zero_add] at h
        rw [h]
        unfold susceptibility
        refine lintegral_congr fun ω => ?_
        rw [(add_left_injective z).injOn.encard_image]

theorem conc_c {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (Γ : ℝ)
    (hlam : 0 < flowLambda L β) (hG : 0 < flowG L β) (U : Finset Site) (z : Site) :
    ENNReal.ofReal (flowG L β ^ (3 / 2 : ℝ) * chiReal L β) *
      percolationMeasure L β {ω | ENNReal.ofReal (flowLambda L β ^ Γ * zetaReal L β) ≤
        ((clusterOff U ω z).encard : ℝ≥0∞)} ≤
    ENNReal.ofReal (Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 *
      flowLambda L β ^ (-Γ) / zetaReal L β) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hτ : 0 < flowLambda L β ^ Γ * zetaReal L β := mul_pos (Real.rpow_pos_of_pos hlam _) hζ
  have hs := susc_markov (L := L) (β := β) U z (ENNReal.ofReal (flowLambda L β ^ Γ * zetaReal L β))
  have hχe : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal, Real.toNNReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  rw [hχe] at hs
  set μ := percolationMeasure L β {ω | ENNReal.ofReal (flowLambda L β ^ Γ * zetaReal L β) ≤
        ((clusterOff U ω z).encard : ℝ≥0∞)} with hμ
  set τ := flowLambda L β ^ Γ * zetaReal L β with hτdef
  have hcap : 0 ≤ flowG L β ^ (3 / 2 : ℝ) * chiReal L β := by positivity
  have h1 : ENNReal.ofReal (flowG L β ^ (3 / 2 : ℝ) * chiReal L β) =
      ENNReal.ofReal ((flowG L β ^ (3 / 2 : ℝ) * chiReal L β) / τ) * ENNReal.ofReal τ := by
    rw [← ENNReal.ofReal_mul (by positivity), div_mul_cancel₀ _ hτ.ne']
  calc ENNReal.ofReal (flowG L β ^ (3 / 2 : ℝ) * chiReal L β) * μ
      = ENNReal.ofReal ((flowG L β ^ (3 / 2 : ℝ) * chiReal L β) / τ) * (ENNReal.ofReal τ * μ) := by
        rw [h1]; ring
    _ ≤ ENNReal.ofReal ((flowG L β ^ (3 / 2 : ℝ) * chiReal L β) / τ) *
          ENNReal.ofReal (chiReal L β) := mul_le_mul_right hs _
    _ = ENNReal.ofReal (((flowG L β ^ (3 / 2 : ℝ) * chiReal L β) / τ) * chiReal L β) :=
        (ENNReal.ofReal_mul (by positivity)).symm
    _ = _ := by
        congr 1
        rw [rpow_three_halves _ hG, hτdef, Real.rpow_neg hlam.le]
        field_simp

theorem conc_d {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hb : (1 / 2 : ℝ) ≤ β) (hV : (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β) :
    (β : ℝ) * Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 / zetaReal L β ≤
      2 / Real.sqrt (flowG L β) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hs : 0 < Real.sqrt (flowG L β) := Real.sqrt_pos.mpr hG
  have hss : Real.sqrt (flowG L β) * Real.sqrt (flowG L β) = flowG L β := Real.mul_self_sqrt hG.le
  have hV' : (β : ℝ) ^ 2 * flowG L β ^ 2 * chiReal L β ^ 2 ≤ zetaReal L β := by
    have := hV
    unfold flowV at this
    rw [le_div_iff₀ (by positivity)] at this
    exact this
  rw [div_le_div_iff₀ hζ hs]
  have hb0 : 0 ≤ (β : ℝ) := β.coe_nonneg
  have h2 : (β : ℝ) * flowG L β ^ 2 * chiReal L β ^ 2 ≤ 2 * zetaReal L β := by
    have h3 : (β : ℝ) * flowG L β ^ 2 * chiReal L β ^ 2 ≤
        2 * ((β : ℝ) ^ 2 * flowG L β ^ 2 * chiReal L β ^ 2) := by
      have hp : 0 ≤ (β : ℝ) * flowG L β ^ 2 * chiReal L β ^ 2 := by positivity
      nlinarith
    linarith
  calc (β : ℝ) * Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 * Real.sqrt (flowG L β)
      = (β : ℝ) * flowG L β ^ 2 * chiReal L β ^ 2 := by
        have : Real.sqrt (flowG L β) * Real.sqrt (flowG L β) = flowG L β := hss
        calc _ = (β : ℝ) * (Real.sqrt (flowG L β) * Real.sqrt (flowG L β)) * flowG L β *
              chiReal L β ^ 2 := by ring
          _ = _ := by rw [this]; ring
    _ ≤ 2 * zetaReal L β := h2

theorem conc_b (L : ℕ) (β : ℝ≥0) (O E E' : Finset Site) :
    ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L O (↑E ∩ ↑E')).toReal))) ≤
      ENNReal.ofReal ((β : ℝ) * ∑ z ∈ E' ∩ E, attachWeight L O z) := by
  have h1 : ((E : Set Site) ∩ (E' : Set Site)) = ((E' ∩ E : Finset Site) : Set Site) := by
    rw [Finset.coe_inter, Set.inter_comm]
  have h2 : (mergeRate L O (↑E ∩ ↑E')).toReal = ∑ z ∈ E' ∩ E, attachWeight L O z := by
    rw [h1, mergeRate_sum, ENNReal.toReal_sum (fun z _ => ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl fun z _ => ENNReal.toReal_ofReal (attachWeight_nonneg L O z)
  rw [h2]
  refine ENNReal.ofReal_le_ofReal ?_
  have := Real.add_one_le_exp (-((β : ℝ) * ∑ z ∈ E' ∩ E, attachWeight L O z))
  linarith

end
end Auxiliary1024
end Z6
