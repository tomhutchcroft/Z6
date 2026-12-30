module

public import Mathlib
public import Z6.Defs.Sec6
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux

/-!
# Indices for the local path and the complementary run
The relative index zero is the chosen even cycle position. The two injections for vertices include
the endpoints in the local path.
-/

public section
open scoped NNReal ENNReal BigOperators
open Classical

namespace Z6.Auxiliary2984.AlternatingCycleLocalPathTestBound
noncomputable section

private abbrev g (u d : ℕ) := ContactGraph.cycle (u + (d + 1))
private abbrev p (u : ℕ) := ContactGraph.path (2*u) false

private instance cycleNeZero (u d : ℕ) : NeZero (2 * (u + (d+1))) :=
  ⟨by omega⟩

private def pRoot (u : ℕ) : Fin (2*u+1) := ⟨0, Nat.zero_lt_succ _⟩

private def vertexEquiv (u d : ℕ) (s : Fin (2 * (u + (d + 1)))) :
    Fin (2*u+1) ⊕ Fin (2*d+1) ≃ Fin (2 * (u + (d + 1))) :=
  finSumFinEquiv.trans ((finCongr (by omega)).trans
    (Equiv.addLeft s))

private def edgeEquiv (u d : ℕ) (s : Fin (2 * (u + (d + 1)))) :
    Fin (2*u) ⊕ Fin (2*(d+1)) ≃ Fin (2 * (u + (d + 1))) :=
  finSumFinEquiv.trans ((finCongr (by omega)).trans
    (Equiv.addLeft s))

private theorem val_vertexLeft (u d : ℕ) (s : Fin (2 * (u + (d + 1)))) (i : Fin (2*u+1)) :
    (vertexEquiv u d s (.inl i)).val = (s.val + i.val) % (2 * (u + (d+1))) := by
  simp [vertexEquiv, Fin.val_add]

private theorem val_vertexRight (u d : ℕ) (s : Fin (2 * (u + (d + 1)))) (i : Fin (2*d+1)) :
    (vertexEquiv u d s (.inr i)).val = (s.val + (2*u+1+i.val)) % (2 * (u + (d+1))) := by
  simp [vertexEquiv, Fin.val_add]

private theorem val_edgeLeft (u d : ℕ) (s : Fin (2 * (u + (d + 1)))) (i : Fin (2*u)) :
    (edgeEquiv u d s (.inl i)).val = (s.val + i.val) % (2 * (u + (d+1))) := by
  simp [edgeEquiv, Fin.val_add]

private theorem val_edgeRight (u d : ℕ) (s : Fin (2 * (u + (d + 1)))) (i : Fin (2*(d+1))) :
    (edgeEquiv u d s (.inr i)).val = (s.val + (2*u+i.val)) % (2 * (u + (d+1))) := by
  simp [edgeEquiv, Fin.val_add]

private theorem start_relative (u d : ℕ) (s : Fin (2 * (u + (d + 1)))) :
    vertexEquiv u d s (.inl (pRoot u)) = s := by
  apply Fin.ext
  rw [val_vertexLeft]
  exact Nat.mod_eq_of_lt s.isLt

private theorem odd_from_val (u d : ℕ) (s : Fin (2 * (u + (d + 1))))
    (hs : (g u d).odd s = false) (i : Fin (2 * (u + (d + 1)))) (j : ℕ)
    (h : i.val = (s.val+j) % (2 * (u + (d+1)))) :
    (g u d).odd i = (j % 2 == 1) := by
  have hv : s.val % 2 = 0 := by
    change (s.val % 2 == 1) = false at hs
    have hn : s.val % 2 ≠ 1 := fun he => by simp [he] at hs
    omega
  change (i.val % 2 == 1) = _
  have hmod : 2 ∣ 2 * (u + (d+1)) := ⟨u+(d+1), rfl⟩
  rw [h, Nat.mod_mod_of_dvd _ hmod, Nat.add_mod, hv, zero_add, Nat.mod_mod]

private theorem odd_vertexLeft (u d : ℕ) (s : Fin (2 * (u + (d + 1)))) (hs : (g u d).odd s = false)
    (i : Fin (2*u+1)) : (g u d).odd (vertexEquiv u d s (.inl i)) = (p u).odd i := by
  rw [odd_from_val u d s hs _ _ (val_vertexLeft u d s i)]
  simp [p, ContactGraph.path]

private theorem odd_vertexRight (u d : ℕ) (s : Fin (2 * (u + (d + 1)))) (hs : (g u d).odd s = false)
    (i : Fin (2*d+1)) :
    (g u d).odd (vertexEquiv u d s (.inr i)) = (i.val % 2 == 0) := by
  rw [odd_from_val u d s hs _ _ (val_vertexRight u d s i)]
  by_cases hi : i.val % 2 = 0
  · have h : (2*u+1+i.val) % 2 = 1 := by omega
    simp [h, hi]
  · have h : (2*u+1+i.val) % 2 = 0 := by omega
    simp [h, hi]

private theorem rotate_val (u d : ℕ) (i : Fin (2 * (u + (d + 1)))) :
    (finRotate (2 * (u+(d+1))) i).val = (i.val + 1) % (2 * (u + (d+1))) := by
  rw [finRotate_apply, Fin.val_add]
  exact (Nat.add_mod_mod _ _ _)

private theorem edgeLeft_ends (u d : ℕ) (s : Fin (2 * (u + (d + 1)))) (i : Fin (2*u)) :
    (g u d).ends (edgeEquiv u d s (.inl i)) =
      (vertexEquiv u d s (.inl ((p u).ends i).1), vertexEquiv u d s (.inl ((p u).ends i).2)) := by
  apply Prod.ext <;> apply Fin.ext
  · exact (val_edgeLeft u d s i).trans (val_vertexLeft u d s i.castSucc).symm
  · change (finRotate (2 * (u+(d+1))) (edgeEquiv u d s (.inl i))).val =
      (vertexEquiv u d s (.inl i.succ)).val
    rw [rotate_val, val_edgeLeft, val_vertexLeft, Nat.mod_add_mod]
    change (s.val + i.val + 1) % (2 * (u + (d+1))) = (s.val + (i.val + 1)) % (2 * (u + (d+1)))
    rw [Nat.add_assoc]

private theorem mem_evenNeighbourUnion {G : ContactGraph} (U : Fin G.n → Finset (Fin 6 → ℤ))
    (i : Fin G.n) (x : Fin 6 → ℤ) :
    x ∈ G.evenNeighbourUnion U i ↔
      ∃ j, (G.odd j = false ∧ ∃ e, G.ends e = (i, j) ∨ G.ends e = (j, i)) ∧ x ∈ U j := by
  simp [ContactGraph.evenNeighbourUnion]

private theorem evenNeighbourUnion_left (u d : ℕ) (s : Fin (2 * (u + (d + 1)))) (hs : (g u d).odd s = false)
    (U : Fin (2 * (u + (d + 1))) → Finset (Fin 6 → ℤ)) (i : Fin (2*u+1)) (hi : (p u).odd i = true) :
    (g u d).evenNeighbourUnion U (vertexEquiv u d s (.inl i)) =
      (p u).evenNeighbourUnion (fun j => U (vertexEquiv u d s (.inl j))) i := by
  have hn : i.val % 2 = 1 := by simpa [p, ContactGraph.path] using hi
  have hi' : i.val < 2*u+1 := i.isLt
  let prev : Fin (2*u) := ⟨i.val - 1, by omega⟩
  let next : Fin (2*u) := ⟨i.val, by omega⟩
  have hp : ((p u).ends prev).2 = i := Fin.ext (by change i.val-1+1 = i.val; omega)
  have hn' : ((p u).ends next).1 = i := rfl
  ext x
  have hl := mem_evenNeighbourUnion (G := g u d) U (vertexEquiv u d s (.inl i)) x
  have hr := mem_evenNeighbourUnion (G := p u) (fun j => U (vertexEquiv u d s (.inl j))) i x
  refine hl.trans (Iff.trans ?_ hr.symm)
  constructor
  · rintro ⟨j, ⟨hj, e, he | he⟩, hx⟩
    · have he' : e = edgeEquiv u d s (.inl next) :=
        (congrArg Prod.fst he).trans ((congrArg Prod.fst (edgeLeft_ends u d s next)).trans
          (congrArg (fun j => vertexEquiv u d s (.inl j)) hn')).symm
      have heq : vertexEquiv u d s (.inl ((p u).ends next).2) = j := calc
        _ = ((g u d).ends (edgeEquiv u d s (.inl next))).2 :=
          (congrArg Prod.snd (edgeLeft_ends u d s next)).symm
        _ = ((g u d).ends e).2 := congrArg (fun l => ((g u d).ends l).2) he'.symm
        _ = j := congrArg Prod.snd he
      refine ⟨((p u).ends next).2, ⟨?_, next, Or.inl ?_⟩, heq ▸ hx⟩
      · exact (odd_vertexLeft u d s hs _).symm.trans
          ((congrArg (g u d).odd heq).trans hj)
      · exact Prod.ext hn' rfl
    · have he' : e = edgeEquiv u d s (.inl prev) := by
        have eh := (congrArg Prod.snd he).trans
          ((congrArg Prod.snd (edgeLeft_ends u d s prev)).trans
            (congrArg (fun j => vertexEquiv u d s (.inl j)) hp)).symm
        exact (finRotate (2 * (u+(d+1)))).injective eh
      have heq : vertexEquiv u d s (.inl ((p u).ends prev).1) = j := calc
        _ = ((g u d).ends (edgeEquiv u d s (.inl prev))).1 :=
          (congrArg Prod.fst (edgeLeft_ends u d s prev)).symm
        _ = ((g u d).ends e).1 := congrArg (fun l => ((g u d).ends l).1) he'.symm
        _ = j := congrArg Prod.fst he
      refine ⟨((p u).ends prev).1, ⟨?_, prev, Or.inr ?_⟩, heq ▸ hx⟩
      · exact (odd_vertexLeft u d s hs _).symm.trans
          ((congrArg (g u d).odd heq).trans hj)
      · exact Prod.ext rfl hp
  · rintro ⟨j, ⟨hj, e, he | he⟩, hx⟩
    · exact ⟨_, ⟨(odd_vertexLeft u d s hs j).trans hj, edgeEquiv u d s (.inl e),
        Or.inl ((edgeLeft_ends u d s e).trans
          (congrArg (fun xy => (vertexEquiv u d s (.inl xy.1), vertexEquiv u d s (.inl xy.2))) he))⟩, hx⟩
    · exact ⟨_, ⟨(odd_vertexLeft u d s hs j).trans hj, edgeEquiv u d s (.inl e),
        Or.inr ((edgeLeft_ends u d s e).trans
          (congrArg (fun xy => (vertexEquiv u d s (.inl xy.1), vertexEquiv u d s (.inl xy.2))) he))⟩, hx⟩

private def gapEven (u d : ℕ) (s : Fin (2*(u+(d+1)))) (j : Fin (d+2)) :
    Fin (2*(u+(d+1))) := ⟨(s.val + (2*u+2*j.val)) % (2*(u+(d+1))), Nat.mod_lt _ (by omega)⟩

private def gapOdd (u d : ℕ) (s : Fin (2*(u+(d+1)))) (j : Fin (d+1)) :
    Fin (2*(u+(d+1))) := vertexEquiv u d s (.inr ⟨2*j.val, by omega⟩)

private def gapInsideEven (d : ℕ) (j : Fin d) : Fin (2*d+1) := ⟨2*j.val+1, by omega⟩

private theorem gapEven_zero (u d : ℕ) (s : Fin (2*(u+(d+1)))) :
    gapEven u d s 0 = vertexEquiv u d s (.inl (Fin.last (2*u))) := by
  apply Fin.ext
  rw [val_vertexLeft]
  simp [gapEven]

private theorem gapEven_last (u d : ℕ) (s : Fin (2*(u+(d+1)))) :
    gapEven u d s (Fin.last (d+1)) = vertexEquiv u d s (.inl (pRoot u)) := by
  rw [start_relative]
  apply Fin.ext
  change (s.val + (2*u+2*(d+1))) % (2*(u+(d+1))) = s.val
  rw [show 2*u+2*(d+1) = 2*(u+(d+1)) by omega, Nat.add_mod_right, Nat.mod_eq_of_lt s.isLt]

private theorem gapEven_inside (u d : ℕ) (s : Fin (2*(u+(d+1)))) (j : Fin d) :
    gapEven u d s j.succ.castSucc = vertexEquiv u d s (.inr (gapInsideEven d j)) := by
  apply Fin.ext
  rw [val_vertexRight]
  change (s.val + (2*u+2*(j.val+1))) % (2*(u+(d+1))) =
    (s.val + (2*u+1+(2*j.val+1))) % (2*(u+(d+1)))
  congr 1
  omega

private theorem odd_gapEven (u d : ℕ) (s : Fin (2*(u+(d+1)))) (hs : (g u d).odd s = false)
    (j : Fin (d+2)) : (g u d).odd (gapEven u d s j) = false := by
  rw [odd_from_val u d s hs _ _ rfl]
  have he : (2*u+2*j.val) % 2 = 0 := by omega
  simp [he]

private theorem odd_gapOdd (u d : ℕ) (s : Fin (2*(u+(d+1)))) (hs : (g u d).odd s = false)
    (j : Fin (d+1)) : (g u d).odd (gapOdd u d s j) = true := by
  rw [gapOdd, odd_vertexRight u d s hs]
  simp

private theorem gapLeft_ends (u d : ℕ) (s : Fin (2*(u+(d+1)))) (i : Fin (d+1)) :
    (g u d).ends (edgeEquiv u d s (.inr (Auxiliary170.even i))) =
      (gapEven u d s i.castSucc, gapOdd u d s i) := by
  have h1 : (↑(edgeEquiv u d s (.inr (Auxiliary170.even i))) : ℕ) =
      (s.val + (2*u+2*i.val)) % (2*(u+(d+1))) := val_edgeRight u d s (Auxiliary170.even i)
  apply Prod.ext <;> apply Fin.ext
  · exact h1
  · change (finRotate (2*(u+(d+1))) (edgeEquiv u d s (.inr (Auxiliary170.even i)))).val =
      (vertexEquiv u d s (.inr ⟨2*i.val, by omega⟩)).val
    rw [rotate_val, h1, val_vertexRight, Nat.mod_add_mod]
    dsimp only
    congr 1
    omega

private theorem gapRight_ends (u d : ℕ) (s : Fin (2*(u+(d+1)))) (i : Fin (d+1)) :
    (g u d).ends (edgeEquiv u d s (.inr (Auxiliary170.odd i))) =
      (gapOdd u d s i, gapEven u d s i.succ) := by
  have h1 : (↑(edgeEquiv u d s (.inr (Auxiliary170.odd i))) : ℕ) =
      (s.val + (2*u+(2*i.val+1))) % (2*(u+(d+1))) := val_edgeRight u d s (Auxiliary170.odd i)
  apply Prod.ext <;> apply Fin.ext
  · change (edgeEquiv u d s (.inr (Auxiliary170.odd i))).val =
      (vertexEquiv u d s (.inr ⟨2*i.val, by omega⟩)).val
    rw [h1, val_vertexRight]
    dsimp only
    congr 1
    omega
  · change (finRotate (2*(u+(d+1))) (edgeEquiv u d s (.inr (Auxiliary170.odd i)))).val =
      (s.val + (2*u+2*(i.val+1))) % (2*(u+(d+1)))
    rw [rotate_val, h1, Nat.mod_add_mod]
    congr 1

private theorem cycle_neighbours {k : ℕ} (U : Fin (2*k) → Finset (Fin 6 → ℤ))
    (a b c : Fin (2*k)) (ha : (ContactGraph.cycle k).odd a = false)
    (hc : (ContactGraph.cycle k).odd c = false)
    (e f : Fin (2*k)) (he : (ContactGraph.cycle k).ends e = (a,b))
    (hf : (ContactGraph.cycle k).ends f = (b,c)) :
    (ContactGraph.cycle k).evenNeighbourUnion U b = U a ∪ U c := by
  ext x
  rw [Finset.mem_union]
  refine (mem_evenNeighbourUnion (G := ContactGraph.cycle k) U b x).trans ?_
  constructor
  · rintro ⟨j, ⟨_, l, hl | hl⟩, hj⟩
    · have hlf : l = f := (congrArg Prod.fst hl).trans (congrArg Prod.fst hf).symm
      have hjc : j = c := (congrArg Prod.snd hl).symm.trans
        ((congrArg (fun l => ((ContactGraph.cycle k).ends l).2) hlf).trans (congrArg Prod.snd hf))
      exact Or.inr (hjc ▸ hj)
    · have hle : l = e := (finRotate (2*k)).injective
        ((congrArg Prod.snd hl).trans (congrArg Prod.snd he).symm)
      have hja : j = a := ((congrArg Prod.fst hl).symm.trans hle).trans (congrArg Prod.fst he)
      exact Or.inl (hja ▸ hj)
  · rintro (hx | hx)
    · exact ⟨a, ⟨ha, e, Or.inr he⟩, hx⟩
    · exact ⟨c, ⟨hc, f, Or.inl hf⟩, hx⟩

private theorem evenNeighbourUnion_gap (u d : ℕ) (s : Fin (2*(u+(d+1))))
    (hs : (g u d).odd s = false) (U : Fin (2*(u+(d+1))) → Finset (Fin 6 → ℤ)) (i : Fin (d+1)) :
    (g u d).evenNeighbourUnion U (gapOdd u d s i) =
      U (gapEven u d s i.castSucc) ∪ U (gapEven u d s i.succ) :=
  cycle_neighbours (k := u+(d+1)) U _ _ _ (odd_gapEven u d s hs _) (odd_gapEven u d s hs _)
    _ _ (gapLeft_ends u d s i) (gapRight_ends u d s i)

end
end Z6.Auxiliary2984.AlternatingCycleLocalPathTestBound
