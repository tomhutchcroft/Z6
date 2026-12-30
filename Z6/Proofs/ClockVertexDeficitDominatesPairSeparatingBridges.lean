module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Evolution.DeficitPositivityAux
import Z6.External.BK

/-!
# The vertex-resolved deficit dominates the probability of a pair-separating bridge

The bridge event and the event that the two connections live in different clusters are disjoint,
and their union lies in the disjoint occurrence of the two connections. The BK inequality bounds
the latter by the product of the two-point functions.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators ContDiff
open Z6.TreeWitnesses (Site)

namespace Z6

namespace Auxiliary709

private theorem closeAt_update {U : Finset Site} {cfg : Bond → Bool} {e : Bond}
    (he : closeAt U cfg e = true) :
    closeAt U (Function.update cfg e false) = Function.update (closeAt U cfg) e false := by
  classical
  have ht : ¬ ∃ a ∈ U, a ∈ e.1 := by
    intro h
    simp [closeAt, h] at he
  funext d
  by_cases hd : d = e
  · subst hd
    simp [closeAt, ht]
  · simp [closeAt, Function.update_of_ne hd]

end Auxiliary709

theorem clock_vertex_deficit_dominates_pair_separating_bridges
    (L : ℕ) (β : ℝ≥0) (U : Finset Site) (x x' y y' : Site) (hx : x ∉ U) (hy : y ∉ U) :
    vertexDeficit L β U x x' y y' ≥ (percolationMeasure L β
      {cfg | ∃ e ∈ pivotalBonds (closeAt U cfg) x y,
        x' ∈ clusterOff U (Function.update cfg e false) x ∧
        y' ∈ clusterOff U (Function.update cfg e false) y}).toReal := by
  classical
  have _hy := hy
  set B : Set (Bond → Bool) := {cfg | ∃ e ∈ pivotalBonds (closeAt U cfg) x y,
        x' ∈ clusterOff U (Function.update cfg e false) x ∧
        y' ∈ clusterOff U (Function.update cfg e false) y} with hBdef
  set D : Set (Bond → Bool) := {cfg | x' ∈ clusterOff U cfg x ∧ y' ∈ clusterOff U cfg y ∧
    y ∉ clusterOff U cfg x} with hDdef
  have hBsub : B ⊆ DisjointOccurrence {η : Bond → Bool | x' ∈ clusterOff U η x}
        {η : Bond → Bool | y' ∈ clusterOff U η y} := by
    intro cfg hcfg
    obtain ⟨e, he, h1, h2⟩ := hcfg
    obtain ⟨he1, he2, he3⟩ := he
    have hcomm := Auxiliary709.closeAt_update (U := U) he1
    obtain ⟨hxU, hxx'⟩ := h1
    obtain ⟨hyU, hyy'⟩ := h2
    obtain ⟨F, hFω, hFforce, hFcluster⟩ := Auxiliary47.connection_witness hxx'
    obtain ⟨H, hHω, hHforce, hHcluster⟩ := Auxiliary47.connection_witness hyy'
    have hopen : ∀ d, Function.update cfg e false d = true → cfg d = true := by
      intro d hd
      by_cases hde : d = e
      · subst hde
        simp at hd
      · simpa [Function.update_of_ne hde] using hd
    refine ⟨F, H, ?_, fun d hd => hopen d (hFω d hd), fun d hd => hopen d (hHω d hd), ?_, ?_⟩
    · rw [Finset.disjoint_left]
      intro d hdF hdH
      rcases d with ⟨d, hd⟩
      induction d using Sym2.ind with
      | _ a b =>
        let d' : Bond := ⟨s(a, b), hd⟩
        have hax := hFcluster d' hdF a (Sym2.mem_mk_left a b)
        have hay := hHcluster d' hdH a (Sym2.mem_mk_left a b)
        have hcl := (cluster_eq_of_mem hax).symm.trans (cluster_eq_of_mem hay)
        have hyx : y ∈ cluster (closeAt U (Function.update cfg e false)) x := by
          rw [hcl]
          exact mem_cluster_self _ _
        rw [hcomm] at hyx
        exact he3 hyx
    · intro η hη
      exact ⟨hxU, hFforce η hη⟩
    · intro η hη
      exact ⟨hyU, hHforce η hη⟩
  have hDsub := Auxiliary47.distinct_off_connections_subset U x x' y y'
  have hdisj : Disjoint B D := by
    rw [Set.disjoint_left]
    rintro cfg ⟨e, he, _, _⟩ ⟨_, _, hnot⟩
    exact hnot ⟨hx, he.2.1⟩
  have hunion : percolationMeasure L β (B ∪ D) =
      percolationMeasure L β B + percolationMeasure L β D :=
    measure_union hdisj (Auxiliary47.measurable_off_pair U x y x' y')
  have hle : percolationMeasure L β (B ∪ D) ≤
      twoPointOff L β U x x' * twoPointOff L β U y y' :=
    (measure_mono (Set.union_subset hBsub hDsub)).trans
      (percolationMeasure_bk L β (Auxiliary47.off_connection_upper U x x')
        (Auxiliary47.off_connection_upper U y y'))
  have hfin : twoPointOff L β U x x' * twoPointOff L β U y y' ≠ ⊤ :=
    ENNReal.mul_ne_top (measure_ne_top _ _) (measure_ne_top _ _)
  have hr := ENNReal.toReal_mono hfin hle
  rw [hunion, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr
  unfold vertexDeficit
  linarith

end Z6
