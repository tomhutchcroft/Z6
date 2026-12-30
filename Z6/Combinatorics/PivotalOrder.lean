module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw

/-!
# Order of the open pivotal bonds

Every simple open path from `u` to `v` uses every pivotal bond, and any two such paths traverse
the pivotal bonds in the same order. The proof tracks the side of a pivotal bond containing `u` in
the configuration with that bond closed.
-/

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology

public section

namespace Z6

namespace Auxiliary21

open SimpleGraph TreeWitnesses

theorem walk_avoid (ω : Bond → Bool) (e : Bond) {x y : Site} (p : (openGraph ω).Walk x y)
    (h : e.1 ∉ p.edges) : (openGraph (Function.update ω e false)).Reachable x y := by
  induction p with
  | nil => exact Reachable.refl _
  | @cons x z y hxz p ih =>
    rw [Walk.edges_cons, List.mem_cons, not_or] at h
    have hadj : (openGraph (Function.update ω e false)).Adj x z := by
      obtain ⟨hne, hx⟩ := hxz
      refine ⟨hne, ?_⟩
      have : (⟨s(x, z), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ≠ e := fun hh =>
        h.1 (by rw [← hh])
      rw [Function.update_of_ne this]
      exact hx
    exact hadj.reachable.trans (ih h.2)

theorem key (ω : Bond → Bool) (e : Bond) {a x y : Site} (p : (openGraph ω).Walk x y)
    (hp : p.edges.Nodup) (hx : (openGraph (Function.update ω e false)).Reachable a x)
    (hy : ¬ (openGraph (Function.update ω e false)).Reachable a y) :
    e.1 ∈ p.edges ∧ ∀ f ∈ p.edges, f ≠ e.1 →
      (p.edges.idxOf f < p.edges.idxOf e.1 →
        ∀ w ∈ f, (openGraph (Function.update ω e false)).Reachable a w) ∧
      (p.edges.idxOf e.1 < p.edges.idxOf f →
        ∀ w ∈ f, ¬ (openGraph (Function.update ω e false)).Reachable a w) := by
  induction p with
  | nil => exact absurd hx hy
  | @cons x z y hxz p ih =>
    rw [Walk.edges_cons, List.nodup_cons] at hp
    by_cases hxe : s(x, z) = e.1
    · have hz : ¬ (openGraph (Function.update ω e false)).Reachable a z := by
        intro hz
        exact hy (hz.trans (walk_avoid ω e p (fun hh => hp.1 (hxe ▸ hh))))
      refine ⟨by simp [Walk.edges_cons, hxe], ?_⟩
      intro f hf hfe
      rw [Walk.edges_cons, List.mem_cons] at hf
      rcases hf with hf | hf
      · exact absurd (hf.trans hxe) hfe
      rw [Walk.edges_cons, ← hxe, List.idxOf_cons_self, List.idxOf_cons_ne _ (fun hh => hp.1 (by rw [hh]; exact hf))]
      refine ⟨fun h => by omega, fun _ w hw => ?_⟩
      intro hwa
      have hwmem : w ∈ p.support := by
        induction f using Sym2.ind with
        | _ s t =>
          rcases Sym2.mem_iff.1 hw with rfl | rfl
          · exact p.fst_mem_support_of_mem_edges hf
          · exact p.snd_mem_support_of_mem_edges hf
      have := walk_avoid ω e (p.takeUntil w hwmem) (fun hh =>
        hp.1 (hxe ▸ p.edges_takeUntil_subset_edges hwmem hh))
      exact hz (hwa.trans this.symm)
    · have hadj : (openGraph (Function.update ω e false)).Adj x z := by
        obtain ⟨hne, hx'⟩ := hxz
        refine ⟨hne, ?_⟩
        have : (⟨s(x, z), Sym2.mk_isDiag_iff.not.mpr hne⟩ : Bond) ≠ e := fun hh =>
          hxe (by rw [← hh])
        rw [Function.update_of_ne this]
        exact hx'
      have hz := hx.trans hadj.reachable
      obtain ⟨he, ih⟩ := ih hp.2 hz hy
      refine ⟨List.mem_cons_of_mem _ he, fun f hf hfe => ?_⟩
      rw [Walk.edges_cons, List.idxOf_cons_ne p.edges hxe]
      rw [Walk.edges_cons, List.mem_cons] at hf
      rcases hf with hf | hf
      · subst hf
        rw [List.idxOf_cons_self]
        refine ⟨fun _ w hw => ?_, fun h => by omega⟩
        rcases Sym2.mem_iff.1 hw with rfl | rfl
        · exact hx
        · exact hz
      · have hf' : s(x, z) ≠ f := fun hh => hp.1 (by rw [hh]; exact hf)
        rw [List.idxOf_cons_ne _ hf']
        obtain ⟨h1, h2⟩ := (ih f hf hfe)
        exact ⟨fun h => h1 (by omega), fun h => h2 (by omega)⟩

theorem not_reach {ω : Bond → Bool} {u v : Site} {e : Bond} (h : e ∈ pivotalBonds ω u v) :
    ¬ (openGraph (Function.update ω e false)).Reachable u v := by
  intro hr
  exact h.2.2 ((SimpleGraph.reachable_iff_reflTransGen (G := openGraph _) u v).1 hr)

theorem mem_edges {ω : Bond → Bool} {u v : Site} (p : (openGraph ω).Walk u v) {e : Bond}
    (h : e ∈ pivotalBonds ω u v) : e.1 ∈ p.edges := by
  by_contra hh
  exact not_reach h (walk_avoid ω e p hh)

end Auxiliary21

theorem pivotal_path_order {ω : Bond → Bool} {u v : Fin 6 → ℤ} (huv : v ∈ cluster ω u) :
    (∀ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath →
      ∀ e ∈ pivotalBonds ω u v, e.1 ∈ p.edges) ∧
    (∀ p q : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath → q.IsPath →
      ∀ e ∈ pivotalBonds ω u v, ∀ e' ∈ pivotalBonds ω u v,
        p.edges.idxOf e.1 < p.edges.idxOf e'.1 → q.edges.idxOf e.1 < q.edges.idxOf e'.1) := by
  have _ := huv
  refine ⟨fun p _ e he => Auxiliary21.mem_edges p he, ?_⟩
  intro p q hp hq e he e' he' hlt
  by_contra hnot
  have hne : e.1 ≠ e'.1 := fun hh => by rw [hh] at hlt; exact lt_irrefl _ hlt
  have hq' : q.edges.idxOf e'.1 < q.edges.idxOf e.1 := by
    have h1 : q.edges.idxOf e.1 ≠ q.edges.idxOf e'.1 := fun hh =>
      hne ((List.idxOf_inj (Auxiliary21.mem_edges q he)).1 hh)
    omega
  have kp := (Auxiliary21.key ω e p hp.isTrail.edges_nodup (SimpleGraph.Reachable.refl _)
    (Auxiliary21.not_reach he)).2 e'.1 (Auxiliary21.mem_edges p he') hne.symm
  have kq := (Auxiliary21.key ω e q hq.isTrail.edges_nodup (SimpleGraph.Reachable.refl _)
    (Auxiliary21.not_reach he)).2 e'.1 (Auxiliary21.mem_edges q he') hne.symm
  obtain ⟨w, hw⟩ : ∃ w, w ∈ e'.1 := by
    induction e'.1 using Sym2.ind with
    | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
  exact kp.2 hlt w hw (kq.1 hq' w hw)

end Z6
