module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Proofs.PathSwitchingCollapseIdentityAux
public import Z6.Spatial.PivotalPathSwitchingAux
import all Z6.Proofs.PathSwitchingCollapseIdentityAux
import all Z6.Proofs.ClockPairBridgePolynomialCycleCoefficientsAux
import Z6.Proofs.PathContactPivotalSubsetBijection

/-! # Pointwise labelled count for a general test -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2986
namespace ClockPairBridgeRemainderDecoratedUpperBound
noncomputable section

private theorem aux31_count {d : ℕ} (hd : 1 ≤ d) (cfg : Bond → Bool) (x u y v : Site)
    (hfin : (cluster cfg x).Finite) (W : Finset Bond → ℝ≥0∞) :
    (∑' A : Auxiliary556.Tuple (d + 1), ∑' p : Fin d → Bond,
      (Auxiliary556.after (pathUnion A) x y A p).indicator (fun _ =>
        if u ∈ A 0 ∧ v ∈ A (Fin.last d) then W (Auxiliary556.edges p) else 0) cfg) =
      ∑' E : Finset Bond,
        if E.card = d ∧ (E : Set Bond) ⊆
            {e ∈ pivotalBonds cfg x y | u ∈ cluster (Function.update cfg e false) x ∧
              v ∈ cluster (Function.update cfg e false) y} then W E else 0 := by
  by_cases hxy : y ∈ cluster cfg x
  · let F := hfin.toFinset
    have hf : cluster cfg x = (F : Set Site) := hfin.coe_toFinset.symm
    have hy : y ∈ F := hfin.mem_toFinset.mpr hxy
    have hb : (Auxiliary711.pairs cfg x u y v).Finite :=
      (pivotalBonds_finite hxy).subset fun _ h => h.1
    let P := hb.toFinset
    let S : Set (Auxiliary556.Tuple (d+1) × (Fin d → Bond)) :=
      {q | cfg ∈ Auxiliary556.after (pathUnion q.1) x y q.1 q.2 ∧ u ∈ q.1 0 ∧ v ∈ q.1 (Fin.last d)}
    have hpowers (E : Finset Bond) :
        E ∈ P.powersetCard d ↔ E.card = d ∧ (E : Set Bond) ⊆ Auxiliary711.pairs cfg x u y v := by
      rw [Finset.mem_powersetCard, and_comm]
      simp only [Finset.subset_iff, Set.Finite.mem_toFinset, Finset.mem_coe, P, Set.subset_def]
    obtain ⟨fw,bw⟩ := Auxiliary711.bijection cfg F x y hf hy d
    have hs (q : S) : Auxiliary556.cut cfg F x y d (Auxiliary556.edges q.val.2) q.val.1 q.val.2 := by
      rw [Finset.coe_injective (hf.symm.trans (Auxiliary711.post_info q.2.1).1)]
      exact Auxiliary556.post_cut q.2.1
    let f (q : S) : P.powersetCard d := ⟨Auxiliary556.edges q.val.2, (hpowers _).mpr
      ⟨(fw _ _ _ (hs q)).1, (Auxiliary711.post_marks q.2.1 u v hd).mpr q.2.2⟩⟩
    have hbij : Function.Bijective f := by
      constructor
      · intro q r he
        have he' : Auxiliary556.edges q.val.2 = Auxiliary556.edges r.val.2 := congrArg Subtype.val he
        obtain ⟨hc,hsub⟩ := (hpowers _).mp (f q).2
        exact Subtype.ext ((bw _ hc (fun _ h => (hsub h).1)).unique (hs q)
          (by change Auxiliary556.cut _ _ _ _ _ (Auxiliary556.edges q.val.2) _ _; rw [he']; exact hs r))
      · intro E
        obtain ⟨hc,hsub⟩ := (hpowers _).mp E.2
        obtain ⟨q,hq,_⟩ := bw _ hc (fun _ h => (hsub h).1)
        have hpost : cfg ∈ Auxiliary556.after (pathUnion q.1) x y q.1 q.2 := by
          rw [hq.1]; exact Auxiliary556.cut_post hq
        have he : E.val = Auxiliary556.edges q.2 := hq.2.2.2.2.2.1
        exact ⟨⟨q,hpost,(Auxiliary711.post_marks hpost u v hd).mp (he ▸ hsub)⟩, Subtype.ext he.symm⟩
    calc
      _ = ∑' q : S, W (Auxiliary556.edges q.val.2) := by
        rw [tsum_subtype S (fun q => W (Auxiliary556.edges q.2)), tsum_prod']
        refine tsum_congr fun A => tsum_congr fun p => ?_
        simp [S, indicator_apply, ite_and]
      _ = ∑' E : P.powersetCard d, W E.val :=
        (Equiv.ofBijective f hbij).tsum_eq (fun E => W E.val)
      _ = ∑' E : Finset Bond, (↑(P.powersetCard d) : Set (Finset Bond)).indicator W E :=
        tsum_subtype (↑(P.powersetCard d) : Set (Finset Bond)) W
      _ = _ := by
        refine tsum_congr fun E => ?_
        by_cases h : E.card = d ∧ (E : Set Bond) ⊆ Auxiliary711.pairs cfg x u y v
        · have h' := (hpowers E).mpr h
          simp only [Set.indicator_of_mem (show E ∈ (↑(P.powersetCard d) : Set (Finset Bond))
            from h')]
          exact (ite_eq_left_iff.mpr fun hc => absurd h hc).symm
        · have h' : E ∉ (↑(P.powersetCard d) : Set (Finset Bond)) := fun hh => h ((hpowers E).mp hh)
          rw [Set.indicator_of_notMem h']
          exact (ite_eq_right_iff.mpr fun hc => absurd hc h).symm
  · have hn (A : Auxiliary556.Tuple (d+1)) (p : Fin d → Bond) :
        cfg ∉ Auxiliary556.after (pathUnion A) x y A p := by
      intro h
      apply hxy
      rw [(Auxiliary711.post_info h).1]
      exact (Auxiliary711.post_info h).2
    have he : Auxiliary711.pairs cfg x u y v = ∅ :=
      Set.eq_empty_of_forall_notMem fun _ h => hxy h.1.2.1
    have hr (E : Finset Bond) : ¬ (E.card = d ∧ (E : Set Bond) ⊆ Auxiliary711.pairs cfg x u y v) := by
      rintro ⟨hc, hs⟩
      rw [he, Set.subset_empty_iff] at hs
      have : E = ∅ := by exact_mod_cast hs
      rw [this] at hc
      simp at hc
      omega
    have h0 (A : Auxiliary556.Tuple (d+1)) (p : Fin d → Bond) :
        (Auxiliary556.after (pathUnion A) x y A p).indicator (fun _ =>
          if u ∈ A 0 ∧ v ∈ A (Fin.last d) then W (Auxiliary556.edges p) else 0) cfg = 0 :=
      Set.indicator_of_notMem (hn A p) _
    simp only [h0, tsum_zero]
    symm
    refine tsum_eq_zero_iff.mpr fun E => ?_
    exact ite_eq_right_iff.mpr fun hc => absurd hc (hr E)

/-- Pointwise labelled count for a general test of the chosen bridge set. -/
theorem aux30_labelled_count {d : ℕ} (hd : 1 ≤ d) (cfg : Bond → Bool) (x u y v : Site)
    (hfin : (cluster cfg x).Finite) (W : Finset Bond → ℝ≥0∞) :
    (∑' A : Auxiliary556.Tuple (d + 1), ∑' p : Fin d → Bond,
      {η : Bond → Bool | (∀ e ∈ Finset.univ.image p, η e = true) ∧
          (∀ i : Fin d, ∃ a ∈ A i.castSucc, ∃ b ∈ A i.succ, (p i).val = s(a, b)) ∧
          Auxiliary107.setBonds (Finset.univ.image p) false η ∈ Auxiliary556.before (pathUnion A) x y A}.indicator
        (fun _ =>
          if u ∈ A 0 ∧ v ∈ A (Fin.last d) then W (Finset.univ.image p) else 0) cfg) =
      ∑' E : Finset Bond,
        if E.card = d ∧ (E : Set Bond) ⊆
            {e ∈ pivotalBonds cfg x y | u ∈ cluster (Function.update cfg e false) x ∧
              v ∈ cluster (Function.update cfg e false) y} then W E else 0 :=
  aux31_count hd cfg x u y v hfin W

end
end ClockPairBridgeRemainderDecoratedUpperBound
end Auxiliary2986
end Z6
