module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Defs.Entry
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.GenuineParityIdentificationMass
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.FlowVariables
public import Z6.Proofs.OddFirstPathLargeNeighbourBoundaryAux

/-!
# The large neighbour rate on the retained path

The parallel edge gives a cycle in every parity-preserving quotient. Apply the genuine graph bound
uniformly over these finitely many graphs.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary1023
open Auxiliary164
noncomputable section
variable {L : ℕ} {β : ℝ≥0} {g : ContactGraph}

variable {s : ℕ}

abbrev Data (s : ℕ) := Bool × Fin (s+1) × Fin (s+1) × Fin (s+1) × Fin (s+1)
def aug (d : Data s) := extra (ContactGraph.path s d.1) d.2.1 d.2.2.1
def root (d : Data s) : Fin (s+1) := d.2.2.2.1
def labels (d : Data s) := markVector [root d, d.2.2.2.2]
def adjacent (d : Data s) : Prop :=
  ∃ e, (ContactGraph.path s d.1).ends e = (d.2.2.1, d.2.1) ∨
       (ContactGraph.path s d.1).ends e = (d.2.1, d.2.2.1)

abbrev Job (s : ℕ) := Σ d : Data s, Index (aug d)
abbrev cost (L : ℕ) (β : ℝ≥0) (γ : ℝ) (j : Job s) :=
  block L β (aug j.1) (root j.1) (labels j.1) γ j.2

theorem touches (hs : 2 ≤ s) (c : Bool) (i : Fin (s+1)) :
    ∃ e, ((ContactGraph.path s c).ends e).1 = i ∨ ((ContactGraph.path s c).ends e).2 = i := by
  cases i using Fin.cases with
  | zero => exact ⟨⟨0, show 0 < s by omega⟩, Or.inl rfl⟩
  | succ i => exact ⟨i, Or.inr rfl⟩

theorem bipartite (d : Data s) (hd : adjacent d) (k : Fin (s+1)) :
    (aug d).odd ((aug d).ends k).1 ≠ (aug d).odd ((aug d).ends k).2 := by
  let p := ContactGraph.path s d.1
  have h (i : Fin s) : p.odd (p.ends i).1 ≠ p.odd (p.ends i).2 := by
    simp only [p, ContactGraph.path, Fin.val_castSucc, Fin.val_succ]
    cases d.1 <;> simp <;> omega
  cases k using Fin.cases with
  | zero =>
    change p.odd d.2.1 ≠ p.odd d.2.2.1
    obtain ⟨i, hi | hi⟩ := hd
    · have hh := h i
      change p.ends i = _ at hi
      rw [hi] at hh
      exact Ne.symm hh
    · have hh := h i
      change p.ends i = _ at hi
      rw [hi] at hh
      exact hh
  | succ i => exact h i

def leftEnd (d : Data s) (b : Index (aug d)) (k : Fin (s+1)) :=
  b.2.val ((aug d).ends k).1
def rightEnd (d : Data s) (b : Index (aug d)) (k : Fin (s+1)) :=
  b.2.val ((aug d).ends k).2

theorem connected (d : Data s) (b : Index (aug d)) (i j : Fin b.1.val) :
    Relation.ReflTransGen (fun x y =>
      ∃ k, (leftEnd d b k = x ∧ rightEnd d b k = y) ∨
           (leftEnd d b k = y ∧ rightEnd d b k = x)) i j := by
  obtain ⟨x, rfl⟩ := b.2.property.1 i
  obtain ⟨y, rfl⟩ := b.2.property.1 j
  refine Relation.ReflTransGen.lift b.2.val ?_ x y
    (conn_of_hg (ContactGraph.path s d.1) (Or.inr ⟨s, d.1, rfl⟩) x y)
  rintro u v ⟨k, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  · exact ⟨k.succ, Or.inl (by simp only [leftEnd, rightEnd, aug, extra, Fin.cons_succ, and_self])⟩
  · exact ⟨k.succ, Or.inr (by simp only [leftEnd, rightEnd, aug, extra, Fin.cons_succ, and_self])⟩

theorem has_cycle (d : Data s) (b : Index (aug d)) (hd : adjacent d) :
    ∃ j, Relation.ReflTransGen (fun x y => ∃ k, k ≠ j ∧
      ((leftEnd d b k = x ∧ rightEnd d b k = y) ∨
       (leftEnd d b k = y ∧ rightEnd d b k = x))) (leftEnd d b j) (rightEnd d b j) := by
  obtain ⟨i, hi⟩ := hd
  refine ⟨0, .single ⟨i.succ, Fin.succ_ne_zero _, ?_⟩⟩
  rcases hi with hi | hi
  · right
    simp only [leftEnd, rightEnd, aug, extra, Fin.cons_succ, hi]
    exact ⟨rfl, rfl⟩
  · left
    simp only [leftEnd, rightEnd, aug, extra, Fin.cons_succ, hi]
    exact ⟨rfl, rfl⟩

theorem degree_two (d : Data s) (b : Index (aug d)) :
    ∑ i, marks (aug d) b (labels d) i = 2 := by
  have h := Finset.sum_fiberwise Finset.univ b.2.val (labels d)
  exact h.trans (by unfold labels; exact sum_markVector [root d, d.2.2.2.2])

theorem path_unit (L : ℕ) (β : ℝ≥0) (s : ℕ) (c : Bool) (a : Fin (ContactGraph.path s c).n → ℕ)
    (h : ∑ i, a i = 2) : exposureUnit L β (ContactGraph.path s c) a = cycleUnitT L β s := by
  have h0 : (((∑ i, a i : ℕ)) : ℤ) - 2 = 0 := by simp [h]
  simp only [exposureUnit]
  rw [show (ContactGraph.path s c).cyclic = false from rfl,
    show (ContactGraph.path s c).m = s from rfl, h0]
  simp

variable {γ δ M c₀ : ℝ} {K K' : ℕ → ℝ}

theorem units (s : ℕ) (hG : 0 < flowG L β) (hχ : 0 < chiReal L β) (x : ℝ) :
    (flowG L β ^ (3 / 2 : ℝ) * chiReal L β)⁻¹ * x / cycleUnitT L β s =
      x / cycleUnitT L β (s+1) / Real.sqrt (flowG L β) := by
  rw [← Auxiliary269.rpow_half_mul _ hG, Real.sqrt_eq_rpow, cycleUnitT, cycleUnitT, pow_succ]
  have := Real.rpow_pos_of_pos hG (1 / 2 : ℝ)
  field_simp

theorem finish (hs : 2 ≤ s) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β)
    (c : Bool) (H E O E' r : Fin (s+1)) (hO : (ContactGraph.path s c).odd O = true)
    (γ X : ℝ)
    (hb : let d : Data s := (c,H,E,O,E')
          (∀ b, cost L β γ (s := s) ⟨d,b⟩ < ⊤) ∧
          (∑ b, (cost L β γ (s := s) ⟨d,b⟩).toReal) / cycleUnitT L β (s+1) ≤ X)
    (f : (Fin (s+1) → Finset Site) → ℝ≥0∞) (hf : ∀ A, f A ≤ 1) :
    let g := ContactGraph.path s c
    let a := markVector [O, E']
    let rate := fun A : Tup g => (mergeRate L (A H) (A E)).toReal
    let cap := flowG L β ^ (3 / 2 : ℝ) * chiReal L β
    let high := exposureJo L β g r a (withCutoff L β g a γ fun _ A _ _ =>
      if cap < rate A then f A else 0)
    let par := exposureJo L β g r a (withCutoff L β g a γ fun _ A _ _ =>
      ENNReal.ofReal (rate A / cap) * f A)
    high ≤ par ∧ par ≤ X / Real.sqrt (flowG L β) := by
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hc : 0 < flowG L β ^ (3 / 2 : ℝ) * chiReal L β := by positivity
  obtain ⟨h₁, h₂⟩ := large_compare (g := ContactGraph.path s c) hβ r O H E hO
    (touches hs c) (markVector [O,E']) γ _ hc f hf hb.1
  refine ⟨h₁, h₂.trans ?_⟩
  rw [path_unit L β s c (markVector [O, E']) ((sum_markVector [O, E']).trans rfl), units s hG hχ]
  exact div_le_div_of_nonneg_right hb.2 (Real.sqrt_nonneg _)

end
end Auxiliary1023
open Auxiliary1023

-- The comparison needed with a parallel edge goes beyond its graph class and is proved directly in
-- large_compare.
end Z6
