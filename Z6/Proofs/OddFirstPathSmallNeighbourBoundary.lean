module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Defs.Entry
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Proofs.GenuineParityIdentificationMass
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.FlowVariables
public import Z6.Proofs.OddFirstPathSmallNeighbourBoundaryAux
public import Z6.Proofs.OddFirstPathSmallNeighbourBoundaryAux2

/-!
# Small neighbour rate on the retained path

Reroot at an odd mark, sum out the unmarked even endpoint `E` as a cluster off the odd sets, and
bound the remaining odd-first mass of the shorter path with the added contact by Harris at the
even clusters and the genuine one-cycle graph bound in every parity-preserving quotient.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary1024
open Auxiliary164
noncomputable section

abbrev Data (t : ℕ) := Bool × Fin (t+1) × Fin (t+1)

abbrev aug {t : ℕ} (d : Data t) : ContactGraph := LeafG t d.1 d.2.1 d.2.2

def labels {t : ℕ} (d : Data t) : Fin (t+1) → ℕ := markVector [d.2.1, d.2.2]

def good {t : ℕ} (d : Data t) : Prop :=
  (ContactGraph.path t d.1).odd d.2.1 = true ∧ (ContactGraph.path t d.1).odd d.2.2 = false

abbrev Job (t : ℕ) := Σ d : Data t, Index (aug d)

abbrev cost (L : ℕ) (β : ℝ≥0) (γ : ℝ) {t : ℕ} (j : Job t) :=
  block L β (aug j.1) j.1.2.1 (labels j.1) γ j.2

theorem bipartite {t : ℕ} (d : Data t) (hd : good d) (k : Fin (t+1)) :
    (aug d).odd ((aug d).ends k).1 ≠ (aug d).odd ((aug d).ends k).2 := by
  let p := ContactGraph.path t d.1
  have h (i : Fin t) : p.odd (p.ends i).1 ≠ p.odd (p.ends i).2 := by
    simp only [p, ContactGraph.path, Fin.val_castSucc, Fin.val_succ]
    cases d.1 <;> simp <;> omega
  cases k using Fin.cases with
  | zero =>
    change p.odd d.2.1 ≠ p.odd d.2.2
    rw [hd.1, hd.2]
    simp
  | succ i => exact h i

def leftEnd {t : ℕ} (d : Data t) (b : Index (aug d)) (k : Fin (t+1)) :=
  b.2.val ((aug d).ends k).1
def rightEnd {t : ℕ} (d : Data t) (b : Index (aug d)) (k : Fin (t+1)) :=
  b.2.val ((aug d).ends k).2

theorem connected {t : ℕ} (d : Data t) (b : Index (aug d)) (i j : Fin b.1.val) :
    Relation.ReflTransGen (fun x y =>
      ∃ k, (leftEnd d b k = x ∧ rightEnd d b k = y) ∨
           (leftEnd d b k = y ∧ rightEnd d b k = x)) i j := by
  obtain ⟨x, rfl⟩ := b.2.property.1 i
  obtain ⟨y, rfl⟩ := b.2.property.1 j
  refine Relation.ReflTransGen.lift b.2.val ?_ x y
    (conn_of_hg (ContactGraph.path t d.1) (Or.inr ⟨t, d.1, rfl⟩) x y)
  rintro u v ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨k.succ, Or.inl (by simp only [leftEnd, rightEnd, aug, LeafG, extra, Fin.cons_succ, and_self])⟩
  · exact ⟨k.succ, Or.inr (by simp only [leftEnd, rightEnd, aug, LeafG, extra, Fin.cons_succ, and_self])⟩

theorem has_cycle {t : ℕ} (d : Data t) (b : Index (aug d)) :
    ∃ j, Relation.ReflTransGen (fun x y => ∃ k, k ≠ j ∧
      ((leftEnd d b k = x ∧ rightEnd d b k = y) ∨
       (leftEnd d b k = y ∧ rightEnd d b k = x))) (leftEnd d b j) (rightEnd d b j) := by
  refine ⟨0, ?_⟩
  refine Relation.ReflTransGen.lift b.2.val ?_ d.2.1 d.2.2
    (conn_of_hg (ContactGraph.path t d.1) (Or.inr ⟨t, d.1, rfl⟩) d.2.1 d.2.2)
  rintro u v ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨k.succ, Fin.succ_ne_zero k, Or.inl (by simp only [leftEnd, rightEnd, aug, LeafG, extra, Fin.cons_succ, and_self])⟩
  · exact ⟨k.succ, Fin.succ_ne_zero k, Or.inr (by simp only [leftEnd, rightEnd, aug, LeafG, extra, Fin.cons_succ, and_self])⟩

theorem degree_two {t : ℕ} (d : Data t) (b : Index (aug d)) :
    ∑ i, marks (aug d) b (labels d) i = 2 := by
  have h := Finset.sum_fiberwise Finset.univ b.2.val (labels d)
  exact h.trans (by unfold labels; exact sum_markVector [d.2.1, d.2.2])

theorem path_unit (L : ℕ) (β : ℝ≥0) (s : ℕ) (c : Bool) (a : Fin (ContactGraph.path s c).n → ℕ)
    (h : ∑ i, a i = 2) : exposureUnit L β (ContactGraph.path s c) a = cycleUnitT L β s := by
  have h0 : (((∑ i, a i : ℕ)) : ℤ) - 2 = 0 := by simp [h]
  simp only [exposureUnit]
  rw [show (ContactGraph.path s c).cyclic = false from rfl,
    show (ContactGraph.path s c).m = s from rfl, h0]
  simp

variable {γ δ M c₀ : ℝ} {K K' : ℕ → ℝ}

theorem chain_general {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {t : ℕ} (ht : 1 ≤ t)
    {c c' : Bool} (E O E' : Fin (t+2)) (H' : Fin (t+1))
    (hO : (PathG t c).odd O = true) (hE : (PathG t c).odd E = false)
    (hE' : (PathG t c).odd E' = false) (hne : E ≠ E')
    (hodd : ∀ j : Fin (t+1), (ContactGraph.path t c').odd j = (PathG t c).odd (E.succAbove j))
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
    ∃ d : Data t, good d ∧
      exposureSum L β (PathG t c) r (joLaw (PathG t c)) (joEta (PathG t c)) (markVector [O, E'])
        (withCutoff L β (PathG t c) (markVector [O, E']) γ fun _ A _ _ =>
          psi L β cap (E.succAbove H') O E E' A) ≤
      ENNReal.ofReal (β : ℝ) * Bd * ∑ b, cost L β γ (t := t) ⟨d, b⟩ := by
  have hOE : O ≠ E := fun h => by rw [h, hE] at hO; exact Bool.false_ne_true hO
  obtain ⟨O', rfl⟩ := Fin.exists_succAbove_eq hOE
  obtain ⟨E'', rfl⟩ := Fin.exists_succAbove_eq hne.symm
  have hinj : Function.Injective E.succAbove := Fin.succAbove_right_injective
  have hmap : [E.succAbove O', E.succAbove E''] = [O', E''].map E.succAbove := rfl
  have ha : ∀ j, markVector [E.succAbove O', E.succAbove E''] (E.succAbove j) =
      markVector [O', E''] j := by
    intro j
    unfold markVector
    rw [hmap, List.count_map_of_injective _ _ hinj]
  have ha0 : markVector [E.succAbove O', E.succAbove E''] E = 0 := by
    unfold markVector
    rw [List.count_eq_zero]
    simp
  refine ⟨(c', O', E''), ⟨(hodd O').trans hO, (hodd E'').trans hE'⟩, ?_⟩
  exact main_chain hβ ht E O' E'' H' hE hodd ((hodd O').trans hO)
    (markVector [E.succAbove O', E.succAbove E'']) (markVector [O', E'']) ha ha0 hprod γ cap Bd hζ hM r

theorem chain_exists {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {t : ℕ} (ht : 1 ≤ t)
    (c : Bool) (E O E' H : Fin (t+2)) (hEr : E = 0 ∨ E = Fin.last (t+1))
    (hO : (PathG t c).odd O = true) (hE : (PathG t c).odd E = false)
    (hE' : (PathG t c).odd E' = false) (hne : E ≠ E')
    (hadj : ∃ e : Fin (t+1), (PathG t c).ends e = (E, H) ∨ (PathG t c).ends e = (H, E))
    (γ cap : ℝ) (Bd : ℝ≥0∞) (hζ : 0 < zetaReal L β)
    (hM : ∀ (U : Finset Site) (z : Site), ENNReal.ofReal cap * percolationMeasure L β
      {ω | ENNReal.ofReal (flowLambda L β ^ γ * zetaReal L β) ≤
        ((clusterOff U ω z).encard : ℝ≥0∞)} ≤ Bd)
    (r : Fin (PathG t c).n) :
    ∃ d : Data t, good d ∧
      exposureSum L β (PathG t c) r (joLaw (PathG t c)) (joEta (PathG t c)) (markVector [O, E'])
        (withCutoff L β (PathG t c) (markVector [O, E']) γ fun _ A _ _ =>
          psi L β cap H O E E' A) ≤
      ENNReal.ofReal (β : ℝ) * Bd * ∑ b, cost L β γ (t := t) ⟨d, b⟩ := by
  rcases hEr with rfl | rfl
  · obtain ⟨hodd, hprod⟩ := leaf_zero L t c
    have hH := leaf_H_zero t c H hadj
    subst hH
    exact chain_general hβ ht 0 O E' 0 hO hE hE' hne hodd hprod γ cap Bd hζ hM r
  · obtain ⟨hodd, hprod⟩ := leaf_last L t c
    have hH := leaf_H_last t c H hadj
    subst hH
    exact chain_general hβ ht (Fin.last (t+1)) O E' (Fin.last t) hO hE hE' hne hodd hprod
      γ cap Bd hζ hM r

end
end Auxiliary1024
open Auxiliary1024

end Z6
