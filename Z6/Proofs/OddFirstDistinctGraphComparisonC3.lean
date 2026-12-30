module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.IncreasingDistinctClusterComparisonAlt
import Z6.Evolution.FutureDistinctSeedMeanMassAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Proofs.TwoStageClusterExplorationTranscript
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
import all Z6.Proofs.CappedClosingCycleParityBoundAux
import all Z6.Proofs.DecoratedCycleDominatedEvenMarkClockLawOfInputsAux3
import all Z6.Proofs.DecoratedCycleDominatedEvenMarkClockLawOfInputsAux4
import all Z6.Proofs.DecoratedCycleDominatedEvenMarkClockLawOfInputsAux7

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

/-!
# Odd-first comparison of the genuine graph measure for a joint odd test

When the root is even, the root cell is conditioned together with the odd cells, so the decreasing
root weight is held fixed; the other even cells are then compared in the smaller domain and the
domain is enlarged afterwards.
-/

public section

namespace Z6
namespace Auxiliary2413

open Auxiliary2131.DecoratedCycleDominatedEvenMarkClockLawPartB

/-- A recorded cell: a finite shape and its internal open bonds. -/
private abbrev FS := Finset (Fin 6 → ℤ) × Finset Bond

/-- Distinct recorded cells of one configuration in the domain `D`, over any index type. -/
private def dC {ι : Type*} (D : Set (Fin 6 → ℤ)) (A : ι → FS) : Set (Bond → Bool) :=
  {ω | Function.Injective (fun i => (A i).1) ∧ ∀ i, ω ∈ Auxiliary164.Ex.cell D (A i).1 (A i).2}

/-- The union of the shapes of a tuple of cells. -/
private abbrev uS {ι : Type*} [Fintype ι] (A : ι → FS) : Finset (Fin 6 → ℤ) :=
  Auxiliary576.unionShapes (fun i => (A i).1)

private theorem meas_dC {ι : Type*} [Countable ι] (D : Set (Fin 6 → ℤ)) (A : ι → FS) :
    MeasurableSet (dC D A) := by
  unfold dC
  rw [Set.ofPred_and, Set.ofPred_forall]
  exact (MeasurableSet.const _).inter (MeasurableSet.iInter fun i => Auxiliary164.Ex.meas_cell ..)

private theorem cut_cut (D D' : Set (Fin 6 → ℤ)) (ω : Bond → Bool) :
    Auxiliary164.Ex.cut D' (Auxiliary164.Ex.cut D ω) = Auxiliary164.Ex.cut (D' ∩ D) ω := by
  funext e
  simp only [Auxiliary164.Ex.cut, Set.mem_inter_iff]
  split_ifs <;> first | rfl | (exfalso; aesop)

private theorem cell_cut (D D' : Set (Fin 6 → ℤ)) (X : Finset (Fin 6 → ℤ)) (R : Finset Bond)
    (ω : Bond → Bool) :
    ω ∈ Auxiliary164.Ex.cell (D' ∩ D) X R ↔
      Auxiliary164.Ex.cut D ω ∈ Auxiliary164.Ex.cell D' X R ∧ Auxiliary164.Ex.pick X ∈ D := by
  change (Auxiliary164.Ex.pick X ∈ D' ∩ D ∧ cluster (Auxiliary164.Ex.cut (D' ∩ D) ω) (Auxiliary164.Ex.pick X) = X ∧
      Auxiliary164.Ex.records X R (Auxiliary164.Ex.cut (D' ∩ D) ω)) ↔
    (Auxiliary164.Ex.pick X ∈ D' ∧ cluster (Auxiliary164.Ex.cut D' (Auxiliary164.Ex.cut D ω)) (Auxiliary164.Ex.pick X) = X ∧
      Auxiliary164.Ex.records X R (Auxiliary164.Ex.cut D' (Auxiliary164.Ex.cut D ω))) ∧ Auxiliary164.Ex.pick X ∈ D
  rw [cut_cut]
  exact ⟨fun ⟨⟨a, b⟩, c, d⟩ => ⟨⟨a, c, d⟩, b⟩, fun ⟨⟨a, c, d⟩, b⟩ => ⟨⟨a, b⟩, c, d⟩⟩

private theorem dC_cut {ι : Type*} (D D' : Set (Fin 6 → ℤ)) (A : ι → FS) (ω : Bond → Bool) :
    ω ∈ dC (D' ∩ D) A ↔
      Auxiliary164.Ex.cut D ω ∈ dC D' A ∧ ∀ i, Auxiliary164.Ex.pick (A i).1 ∈ D := by
  change (_ ∧ ∀ i, _) ↔ (_ ∧ ∀ i, _) ∧ _
  simp only [cell_cut, forall_and]
  tauto

private theorem dC_dom {ι : Type*} (D : Set (Fin 6 → ℤ)) (A : ι → FS) (ω : Bond → Bool) :
    ω ∈ dC D A ↔ Auxiliary164.Ex.cut D ω ∈ dC Set.univ A ∧ ∀ i, Auxiliary164.Ex.pick (A i).1 ∈ D := by
  have := dC_cut D Set.univ A ω
  rwa [Set.univ_inter] at this

private theorem dC_off {ι : Type*} (D : Set (Fin 6 → ℤ)) (U : Finset (Fin 6 → ℤ)) (A : ι → FS)
    (ω : Bond → Bool) :
    ω ∈ dC (D \ (U : Set (Fin 6 → ℤ))) A ↔
      Auxiliary164.Ex.cut D ω ∈ dC (Set.univ \ (U : Set (Fin 6 → ℤ))) A ∧
        ∀ i, Auxiliary164.Ex.pick (A i).1 ∈ D := by
  have := dC_cut D (Set.univ \ (U : Set (Fin 6 → ℤ))) A ω
  rwa [show (Set.univ \ (U : Set (Fin 6 → ℤ))) ∩ D = D \ (U : Set (Fin 6 → ℤ)) from by
    ext x; simp [and_comm]] at this

/-- Splitting distinct cells of one configuration along a predicate, in the full domain. -/
private theorem dC_univ_split {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (A : ι → FS) (ξ : Bond → Bool) :
    ξ ∈ dC Set.univ A ↔ ξ ∈ dC Set.univ (fun i : Subtype P => A i) ∧
      ξ ∈ dC (Set.univ \ (uS (fun i : Subtype P => A i) : Set (Fin 6 → ℤ)))
        (fun i : {i // ¬ P i} => A i) := by
  let B := fun i : Subtype P => A i
  have full (X : FS) : ξ ∈ Auxiliary164.Ex.cell Set.univ X.1 X.2 ↔
      (X.1 : Set (Fin 6 → ℤ)) ∈ clusters ξ ∧ Auxiliary164.Ex.records X.1 X.2 ξ := by
    rw [Auxiliary164.Ex.mem_cell, Auxiliary164.Ex.cut_all, Auxiliary164.Ex.hit_all]
  have out (hB : ξ ∈ dC Set.univ B) (X : FS) :
      ξ ∈ Auxiliary164.Ex.cell (Set.univ \ (uS B : Set (Fin 6 → ℤ))) X.1 X.2 ↔
        ((X.1 : Set (Fin 6 → ℤ)) ∈ clusters ξ ∧ X.1 ∉ Set.range (fun i => (B i).1)) ∧
          Auxiliary164.Ex.records X.1 X.2 ξ := by
    have HB : ξ ∈ Auxiliary576.distinctEvent ∅ (fun i => (B i).1) :=
      ⟨fun i => (Auxiliary576.off_empty _ _).mpr ((full _).mp (hB.2 i)).1, hB.1⟩
    rw [Auxiliary164.Ex.mem_cell, Auxiliary164.Ex.hit_off, Auxiliary164.Ex.cut_off]
    refine (and_congr_right fun hA => ?_).trans
      (and_congr_left fun _ => Auxiliary576.outside_iff _ HB _)
    have hdis := Auxiliary57.clustersOff_disjoint_seed (uS B) ξ hA
    unfold Auxiliary164.Ex.records
    refine forall_congr' fun e => ?_
    by_cases hi : ∀ x ∈ e.1, x ∈ X.1
    · have hs : ¬ ∃ x ∈ uS B, x ∈ e.1 := fun ⟨x, hx, he⟩ =>
        Set.disjoint_left.mp hdis (hi x he) hx
      rw [show closeAt (uS B) ξ e = ξ e from by simp only [closeAt, hs, ↓reduceIte]]
    · simp [hi]
  constructor
  · rintro ⟨hinj, hc⟩
    have hB : ξ ∈ dC Set.univ B := ⟨fun i j h => Subtype.ext (hinj h), fun i => hc i⟩
    refine ⟨hB, fun i j h => Subtype.ext (hinj h), fun i =>
      (out hB _).mpr ⟨⟨((full _).mp (hc i)).1, ?_⟩, ((full _).mp (hc i)).2⟩⟩
    rintro ⟨j, hj⟩
    have hji : j.val = i.val := hinj hj
    exact i.2 (hji ▸ j.2)
  · rintro ⟨hB, hC⟩
    have hC' (i) := (out hB _).mp (hC.2 i)
    refine ⟨fun i j hij => ?_, fun i => ?_⟩
    · by_cases hi : P i <;> by_cases hj : P j
      · exact congrArg Subtype.val (hB.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hij)
      · exact ((hC' ⟨j, hj⟩).1.2 ⟨⟨i, hi⟩, hij⟩).elim
      · exact ((hC' ⟨i, hi⟩).1.2 ⟨⟨j, hj⟩, hij.symm⟩).elim
      · exact congrArg Subtype.val (hC.1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) hij)
    · by_cases hi : P i
      · exact hB.2 ⟨i, hi⟩
      · exact (full _).mpr ⟨(hC' ⟨i, hi⟩).1.1, (hC' ⟨i, hi⟩).2⟩

/-- Splitting distinct cells of one configuration along a predicate, in a domain `D`. -/
private theorem dC_split {ι : Type*} [Fintype ι] (P : ι → Prop) [DecidablePred P]
    (D : Set (Fin 6 → ℤ)) (A : ι → FS) :
    dC D A = dC D (fun i : Subtype P => A i) ∩
      dC (D \ (uS (fun i : Subtype P => A i) : Set (Fin 6 → ℤ)))
        (fun i : {i // ¬ P i} => A i) := by
  ext ω
  rw [Set.mem_inter_iff, dC_dom D A, dC_dom D (fun i : Subtype P => A i),
    dC_off D _ (fun i : {i // ¬ P i} => A i), dC_univ_split P A]
  constructor
  · rintro ⟨⟨hb, hc⟩, hp⟩
    exact ⟨⟨hb, fun i => hp i⟩, hc, fun i => hp i⟩
  · rintro ⟨⟨hb, hpb⟩, hc, hpc⟩
    refine ⟨⟨hb, hc⟩, fun i => ?_⟩
    by_cases hi : P i
    · exact hpb ⟨i, hi⟩
    · exact hpc ⟨i, hi⟩

private theorem dC_transfer {ι : Type*} [Fintype ι] (D : Set (Fin 6 → ℤ)) (B : ι → FS)
    (ω σ : Bond → Bool) (h : ∀ e : Bond, (∃ x ∈ uS B, x ∈ e.1) → ω e = σ e) :
    ω ∈ dC D B → σ ∈ dC D B := by
  rintro ⟨hd, hc⟩
  refine ⟨hd, fun i => ?_⟩
  have hB : (B i).1 ⊆ uS B := fun x hx =>
    Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hx⟩
  obtain ⟨hpD, hs, hm⟩ := hc i
  have hag : ∀ e : Bond, (∃ a ∈ (B i).1, a ∈ e.1) →
      Auxiliary164.Ex.cut D ω e = Auxiliary164.Ex.cut D σ e := by
    rintro e ⟨x, hx, hxe⟩
    unfold Auxiliary164.Ex.cut
    rw [h e ⟨x, hB hx, hxe⟩]
  have hp : Auxiliary164.Ex.pick (B i).1 ∈ (B i).1 :=
    Finset.mem_coe.mp (hs ▸ mem_cluster_self _ (Auxiliary164.Ex.pick (B i).1))
  refine ⟨hpD, (Auxiliary59.cluster_eq_of_agree_touching (B i).1 _ hp _ _ hag).mp hs, ?_⟩
  intro e
  rw [hm e]
  by_cases hi : ∀ x ∈ e.1, x ∈ (B i).1
  · obtain ⟨x, hx⟩ : ∃ x, x ∈ e.1 := Sym2.inductionOn e.1 fun x y => ⟨x, Sym2.mem_mk_left x y⟩
    rw [hag e ⟨x, hi x hx, hx⟩]
  · simp [hi]

/-- The cells of the conditioned class are independent of the cells off their union. -/
private theorem indep_split {ι κ : Type*} [Fintype ι] [Fintype κ] (L : ℕ) (β : ℝ≥0)
    (D : Set (Fin 6 → ℤ)) (B : ι → FS) (C : κ → FS) :
    percolationMeasure L β (dC D B ∩ dC (D \ (uS B : Set (Fin 6 → ℤ))) C) =
      percolationMeasure L β (dC D B) *
        percolationMeasure L β (dC (D \ (uS B : Set (Fin 6 → ℤ))) C) := by
  let touch : Set Bond := {e | ∃ x ∈ uS B, x ∈ e.1}
  refine Auxiliary218.indep_percolation L β (S := touch) (T := touchᶜ) disjoint_compl_right
    (meas_dC _ _) (meas_dC _ _) ?_ ?_
  · intro ω σ h
    exact ⟨dC_transfer D B ω σ h, dC_transfer D B σ ω fun e he => (h e he).symm⟩
  · intro ω σ h
    have he : Auxiliary164.Ex.cut (D \ (uS B : Set (Fin 6 → ℤ))) ω =
        Auxiliary164.Ex.cut (D \ (uS B : Set (Fin 6 → ℤ))) σ := by
      funext e
      unfold Auxiliary164.Ex.cut
      split_ifs with he
      · exact h e (fun ⟨x, hx, hxe⟩ => (he x hxe).2 hx)
      · rfl
    change (_ ∧ ∀ i, ω ∈ Auxiliary164.Ex.cell _ _ _) ↔ (_ ∧ ∀ i, σ ∈ Auxiliary164.Ex.cell _ _ _)
    unfold Auxiliary164.Ex.cell
    simp only [Set.mem_ofPred_eq, he]

private theorem compare_atoms {L : ℕ} {β : ℝ≥0} {ι : Type*} [Fintype ι]
    (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (D : Set (Fin 6 → ℤ)) (E : ι → Set (Fin 6 → ℤ)) (hDE : ∀ i, D ⊆ E i)
    (r : ι → Fin 6 → ℤ) (w : (ι → FS) → ℝ≥0∞) (hw : Monotone w)
    (hr : ∀ A, w A ≠ 0 → ∀ i, r i ∈ (A i).1) :
    (∑' A, percolationMeasure L β (dC D A) * w A) ≤
      ∑' A, (∏ i, percolationMeasure L β (Auxiliary164.Ex.cell (E i) (A i).1 (A i).2)) * w A := by
  let e := Fintype.equivFin ι
  let Φ : (Fin (Fintype.card ι) → FS) ≃ (ι → FS) := e.symm.arrowCongr (Equiv.refl FS)
  have hΦ (A : Fin (Fintype.card ι) → FS) (i : ι) : Φ A i = A (e i) := rfl
  rw [← Φ.tsum_eq, ← Φ.tsum_eq]
  have h := compare_marked_atoms (L := L) (β := β) hb D (fun j => E (e.symm j))
    (fun j => hDE _) (fun j => r (e.symm j)) (fun A => w (Φ A))
    (fun A B h => hw fun i => h (e i))
    (fun A hA j => by simpa [hΦ] using hr (Φ A) hA (e.symm j))
  refine le_of_eq_of_le ?_ (h.trans_eq ?_)
  · refine tsum_congr fun A => ?_
    congr 2
    ext ω
    change (Function.Injective (fun i => (A (e i)).1) ∧ ∀ i, ω ∈ Auxiliary164.Ex.cell D (A (e i)).1 (A (e i)).2) ↔
      (Function.Injective (fun j => (A j).1) ∧ ∀ j, ω ∈ Auxiliary164.Ex.cell D (A j).1 (A j).2)
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨fun j k hjk => e.symm.injective (h1 (by simpa using hjk)), fun j => ?_⟩
      simpa using h2 (e.symm j)
    · rintro ⟨h1, h2⟩
      exact ⟨fun i k hik => e.injective (h1 hik), fun i => h2 (e i)⟩
  · refine tsum_congr fun A => ?_
    congr 1
    exact (Fintype.prod_equiv e _ _ (fun i => by simp [hΦ])).symm

private theorem prob_sub {L : ℕ} {β : ℝ≥0} {κ : Type*} [Fintype κ] [Subsingleton κ]
    (D : Set (Fin 6 → ℤ)) (c : κ → FS) :
    percolationMeasure L β (dC D c) =
      ∏ j, percolationMeasure L β (Auxiliary164.Ex.cell D (c j).1 (c j).2) := by
  rcases isEmpty_or_nonempty κ with hκ | ⟨⟨j0⟩⟩
  · have he : dC D c = Set.univ := by
      ext ω
      exact ⟨fun _ => trivial, fun _ => ⟨fun i => isEmptyElim i, fun i => isEmptyElim i⟩⟩
    rw [he, measure_univ, Finset.univ_eq_empty, Finset.prod_empty]
  · have he : dC D c = Auxiliary164.Ex.cell D (c j0).1 (c j0).2 := by
      ext ω
      refine ⟨fun h => h.2 j0, fun h => ⟨fun i k _ => Subsingleton.elim i k, fun i => ?_⟩⟩
      rwa [Subsingleton.elim i j0]
    rw [he, Fintype.prod_subsingleton _ j0]

/-- The sequential comparison of the remaining cells, holding at most one cell fixed. -/
private theorem step {L : ℕ} {β : ℝ≥0} {κ : Type*} [Fintype κ]
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (R : κ → Prop) [DecidablePred R]
    (hR : ∀ i j, R i → R j → i = j) (D : Set (Fin 6 → ℤ))
    (w : (κ → FS) → ℝ≥0∞) (hw : ∀ S T, S ≤ T → (∀ j, R j → S j = T j) → w S ≤ w T)
    (r : κ → Fin 6 → ℤ) (hr : ∀ S, w S ≠ 0 → ∀ j, ¬ R j → r j ∈ (S j).1) :
    (∑' C, percolationMeasure L β (dC D C) * w C) ≤
      ∑' C, (∏ j, percolationMeasure L β (Auxiliary164.Ex.cell D (C j).1 (C j).2)) * w C := by
  have : Subsingleton {j // R j} := ⟨fun a b => Subtype.ext (hR a b a.2 b.2)⟩
  let Ψ := (Equiv.piEquivPiSubtypeProd R (fun _ => FS)).symm
  have h1 (c1 : {j // R j} → FS) (c2 : {j // ¬ R j} → FS) :
      (fun j : {j // R j} => Ψ (c1, c2) j) = c1 := by
    funext j; simp [Ψ, Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
  have h2 (c1 : {j // R j} → FS) (c2 : {j // ¬ R j} → FS) :
      (fun j : {j // ¬ R j} => Ψ (c1, c2) j) = c2 := by
    funext j; simp [Ψ, Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
  rw [← Ψ.tsum_eq, ← Ψ.tsum_eq]
  have e1 : (∑' c, percolationMeasure L β (dC D (Ψ c)) * w (Ψ c)) =
      ∑' c1, ∑' c2, percolationMeasure L β (dC D (Ψ (c1, c2))) * w (Ψ (c1, c2)) :=
    tsum_prod (f := fun c1 c2 => percolationMeasure L β (dC D (Ψ (c1, c2))) * w (Ψ (c1, c2)))
  have e2 : (∑' c, (∏ j, percolationMeasure L β (Auxiliary164.Ex.cell D (Ψ c j).1 (Ψ c j).2)) *
        w (Ψ c)) =
      ∑' c1, ∑' c2, (∏ j, percolationMeasure L β
        (Auxiliary164.Ex.cell D (Ψ (c1, c2) j).1 (Ψ (c1, c2) j).2)) * w (Ψ (c1, c2)) :=
    tsum_prod (f := fun c1 c2 => (∏ j, percolationMeasure L β
        (Auxiliary164.Ex.cell D (Ψ (c1, c2) j).1 (Ψ (c1, c2) j).2)) * w (Ψ (c1, c2)))
  rw [e1, e2]
  refine tsum_le_tsum fun c1 => ?_
  have hL (c2) : percolationMeasure L β (dC D (Ψ (c1, c2))) =
      percolationMeasure L β (dC D c1) *
        percolationMeasure L β (dC (D \ (uS c1 : Set (Fin 6 → ℤ))) c2) := by
    rw [dC_split R D, h1, h2, indep_split]
  have hP (c2 : {j // ¬ R j} → FS) :
      (∏ j, percolationMeasure L β (Auxiliary164.Ex.cell D (Ψ (c1, c2) j).1 (Ψ (c1, c2) j).2)) =
        percolationMeasure L β (dC D c1) *
          ∏ j, percolationMeasure L β (Auxiliary164.Ex.cell D (c2 j).1 (c2 j).2) := by
    rw [← Fintype.prod_subtype_mul_prod_subtype R, prob_sub]
    congr 1
    · exact Finset.prod_congr rfl fun j _ => by
        rw [show Ψ (c1, c2) j.val = c1 j from congrFun (h1 c1 c2) j]
    · exact Finset.prod_congr rfl fun j _ => by
        rw [show Ψ (c1, c2) j.val = c2 j from congrFun (h2 c1 c2) j]
  simp only [hL, hP, mul_assoc, ENNReal.tsum_mul_left]
  refine mul_le_mul' le_rfl ?_
  refine compare_atoms hb _ (fun _ => D) (fun _ => Set.sdiff_subset)
    (fun j : {j // ¬ R j} => r j.val) (fun c2 : {j // ¬ R j} → FS => w (Ψ (c1, c2))) ?_ ?_
  · intro c2 c2' h
    refine hw _ _ (fun j => ?_) (fun j hj => ?_)
    · by_cases hj : R j
      · simp [Ψ, Equiv.piEquivPiSubtypeProd_symm_apply, hj]
      · simpa [Ψ, Equiv.piEquivPiSubtypeProd_symm_apply, hj] using h ⟨j, hj⟩
    · simp [Ψ, Equiv.piEquivPiSubtypeProd_symm_apply, hj]
  · intro c2 hc j
    have := hr _ hc j.1 j.2
    simpa [Ψ, Equiv.piEquivPiSubtypeProd_symm_apply, j.2] using this

/-- Conditioning on the cells of the class `Q`, then the sequential comparison of the rest. -/
private theorem top {L : ℕ} {β : ℝ≥0} {ι : Type*} [Fintype ι]
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (Q R : ι → Prop) [DecidablePred Q]
    [DecidablePred R] (hR : ∀ i j, R i → R j → i = j)
    (w : (ι → FS) → ℝ≥0∞) (hw : ∀ S T, S ≤ T → (∀ i, Q i ∨ R i → S i = T i) → w S ≤ w T)
    (r : ι → Fin 6 → ℤ) (hr : ∀ S, w S ≠ 0 → ∀ i, ¬ Q i → ¬ R i → r i ∈ (S i).1) :
    (∑' S, percolationMeasure L β (dC Set.univ S) * w S) ≤
      ∑' S, (percolationMeasure L β (dC Set.univ (fun i : Subtype Q => S i)) *
        ∏ i : {i // ¬ Q i}, percolationMeasure L β (Auxiliary164.Ex.cell
          (Set.univ \ (uS (fun i : Subtype Q => S i) : Set (Fin 6 → ℤ))) (S i).1 (S i).2)) *
          w S := by
  let Ψ := (Equiv.piEquivPiSubtypeProd Q (fun _ => FS)).symm
  have h1 (c1 : {j // Q j} → FS) (c2 : {j // ¬ Q j} → FS) :
      (fun j : {j // Q j} => Ψ (c1, c2) j) = c1 := by
    funext j; simp [Ψ, Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
  have h2 (c1 : {j // Q j} → FS) (c2 : {j // ¬ Q j} → FS) :
      (fun j : {j // ¬ Q j} => Ψ (c1, c2) j) = c2 := by
    funext j; simp [Ψ, Equiv.piEquivPiSubtypeProd_symm_apply, j.2]
  rw [← Ψ.tsum_eq, ← Ψ.tsum_eq]
  have e1 : (∑' c, percolationMeasure L β (dC Set.univ (Ψ c)) * w (Ψ c)) =
      ∑' c1, ∑' c2, percolationMeasure L β (dC Set.univ (Ψ (c1, c2))) * w (Ψ (c1, c2)) :=
    tsum_prod (f := fun c1 c2 =>
      percolationMeasure L β (dC Set.univ (Ψ (c1, c2))) * w (Ψ (c1, c2)))
  let G (S : ι → FS) := (percolationMeasure L β (dC Set.univ (fun i : Subtype Q => S i)) *
        ∏ i : {i // ¬ Q i}, percolationMeasure L β (Auxiliary164.Ex.cell
          (Set.univ \ (uS (fun i : Subtype Q => S i) : Set (Fin 6 → ℤ))) (S i).1 (S i).2)) *
          w S
  have e2 : (∑' c, G (Ψ c)) = ∑' c1, ∑' c2, G (Ψ (c1, c2)) :=
    tsum_prod (f := fun c1 c2 => G (Ψ (c1, c2)))
  change _ ≤ ∑' c, G (Ψ c)
  rw [e1, e2]
  refine tsum_le_tsum fun B => ?_
  let D : Set (Fin 6 → ℤ) := Set.univ \ (uS B : Set (Fin 6 → ℤ))
  have hL (C : {j // ¬ Q j} → FS) : percolationMeasure L β (dC Set.univ (Ψ (B, C))) =
      percolationMeasure L β (dC Set.univ B) * percolationMeasure L β (dC D C) := by
    rw [dC_split Q Set.univ, h1, h2, indep_split]
  have hG (C : {j // ¬ Q j} → FS) : G (Ψ (B, C)) =
      percolationMeasure L β (dC Set.univ B) *
        ((∏ i, percolationMeasure L β (Auxiliary164.Ex.cell D (C i).1 (C i).2)) * w (Ψ (B, C))) := by
    change (percolationMeasure L β (dC Set.univ (fun i : Subtype Q => Ψ (B, C) i)) * _) * _ = _
    rw [h1, mul_assoc]
    congr 2
    exact Finset.prod_congr rfl fun i _ => by
      rw [show Ψ (B, C) i.val = C i from congrFun (h2 B C) i]
  calc _ = ∑' C, percolationMeasure L β (dC Set.univ B) *
          (percolationMeasure L β (dC D C) * w (Ψ (B, C))) :=
        tsum_congr fun C => by rw [hL, mul_assoc]
    _ = percolationMeasure L β (dC Set.univ B) *
          ∑' C, percolationMeasure L β (dC D C) * w (Ψ (B, C)) := ENNReal.tsum_mul_left
    _ ≤ percolationMeasure L β (dC Set.univ B) *
          ∑' C, (∏ i, percolationMeasure L β (Auxiliary164.Ex.cell D (C i).1 (C i).2)) *
            w (Ψ (B, C)) := by
        refine mul_le_mul' le_rfl (step hb (fun j : {j // ¬ Q j} => R j.val)
          (fun i j hi hj => Subtype.ext (hR _ _ hi hj)) D (fun C => w (Ψ (B, C))) ?_
          (fun j => r j.val) ?_)
        · intro C C' h hR'
          refine hw _ _ (fun j => ?_) (fun j hj => ?_)
          · by_cases hj : Q j
            · simp [Ψ, Equiv.piEquivPiSubtypeProd_symm_apply, hj]
            · simpa [Ψ, Equiv.piEquivPiSubtypeProd_symm_apply, hj] using h ⟨j, hj⟩
          · by_cases hq : Q j
            · simp [Ψ, Equiv.piEquivPiSubtypeProd_symm_apply, hq]
            · have hRj : R j := hj.resolve_left hq
              simpa [Ψ, Equiv.piEquivPiSubtypeProd_symm_apply, hq] using hR' ⟨j, hq⟩ hRj
        · intro C hC j hj
          have := hr _ hC j.1 j.2 hj
          simpa [Ψ, Equiv.piEquivPiSubtypeProd_symm_apply, j.2] using this
    _ = ∑' C, G (Ψ (B, C)) := by
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun C => (hG C).symm

private theorem G_mass (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (S : Fin g.n → FS) :
    (Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β)
      (exposureAtom (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
        Function.Injective A) (fun ω _ _ => ω none) S) =
      percolationMeasure L β (dC Set.univ S) := by
  have he : exposureAtom (g := g) (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
        Function.Injective A) (fun ω _ _ => ω none) S =
      Function.eval none ⁻¹' dC Set.univ S := by
    ext ω
    change ((∀ i, ((S i).1 : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
        Function.Injective (fun i => (S i).1)) ∧
        (∀ i, Auxiliary164.Ex.records (S i).1 (S i).2 (ω none)) ↔
      Function.Injective (fun i => (S i).1) ∧ ∀ i, ω none ∈ Auxiliary164.Ex.cell Set.univ (S i).1 (S i).2
    simp only [Auxiliary164.Ex.mem_cell, Auxiliary164.Ex.cut_all, Auxiliary164.Ex.hit_all]
    exact ⟨fun ⟨⟨a, b⟩, c⟩ => ⟨b, fun i => ⟨a i, c i⟩⟩,
      fun ⟨b, h⟩ => ⟨⟨fun i => (h i).1, b⟩, fun i => (h i).2⟩⟩
  rw [he, (measurePreserving_eval (fun _ : Option (Fin g.n) => percolationMeasure L β)
    none).measure_preimage (meas_dC _ _).nullMeasurableSet]

private theorem oddUnion_eq (g : ContactGraph) (S : Fin g.n → FS) :
    g.oddUnion (fun i => (S i).1) = uS (fun i : {i // g.odd i = true} => S i) := by
  ext x
  simp only [ContactGraph.oddUnion, Finset.mem_biUnion, Finset.mem_filter,
    Finset.mem_univ, true_and, Subtype.exists, exists_prop]

private theorem J_mass (L : ℕ) (β : ℝ≥0) (g : ContactGraph) (S : Fin g.n → FS) :
    (Measure.pi fun _ : Option (Fin g.n) => percolationMeasure L β)
      (exposureAtom (Auxiliary164.joLaw g) (Auxiliary164.joEta g) S) =
      percolationMeasure L β (dC Set.univ (fun i : {i // g.odd i = true} => S i)) *
        ∏ i : {i // ¬ g.odd i = true}, percolationMeasure L β (Auxiliary164.Ex.cell
          (Set.univ \ (uS (fun i : {i // g.odd i = true} => S i) : Set (Fin 6 → ℤ)))
            (S i).1 (S i).2) := by
  rw [Jo_atom, Auxiliary164.Ex.atom, Measure.pi_pi, Fintype.prod_option, oddUnion_eq]
  congr 1
  · congr 1
    ext ω
    change (Set.InjOn (fun i => (S i).1) (g.parityClass true : Set (Fin g.n)) ∧
        ∀ i ∈ g.parityClass true, ω ∈ Auxiliary164.Ex.cell Set.univ (S i).1 (S i).2) ↔ _
    rw [Auxiliary164.Ex.inj]
    simp only [ContactGraph.parityClass, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩
      exact ⟨fun i j h => Subtype.ext (h1 i j i.2 j.2 h), fun i => h2 i i.2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨fun i j hi hj h => congrArg Subtype.val (h1 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h),
        fun i hi => h2 ⟨i, hi⟩⟩
  · rw [← Fintype.prod_subtype_mul_prod_subtype (fun i => g.odd i = true)]
    have h1 : (∏ i : {i // g.odd i = true}, percolationMeasure L β
        (Auxiliary164.Ex.sides g (Set.univ \ (uS (fun i : {i // g.odd i = true} => S i) :
          Set (Fin 6 → ℤ))) Set.univ (fun i => (S i).1) (fun i => (S i).2) (some i.val))) = 1 :=
      Finset.prod_eq_one fun i _ => by
        simp [Auxiliary164.Ex.sides, i.2]
    rw [h1, one_mul]
    exact Finset.prod_congr rfl fun i _ => by
      simp [Auxiliary164.Ex.sides, Bool.eq_false_iff.mpr i.2]

private theorem has_contact (g : ContactGraph)
    (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root i : Fin g.n) (hi : i ≠ root) :
    ∃ e, (g.ends e).1 = i ∨ (g.ends e).2 = i := by
  rcases hg with ⟨m, rfl⟩ | ⟨n, c, rfl⟩
  · exact ⟨i, Or.inl rfl⟩
  · have hi2 : i.val < n + 1 := i.2
    have hr2 : root.val < n + 1 := root.2
    by_cases h : i.val < n
    · exact ⟨⟨i.val, h⟩, Or.inl (Fin.ext rfl)⟩
    · have hn : 0 < n := by
        rcases Nat.eq_zero_or_pos n with rfl | hn
        · exact (hi (Fin.ext (by omega))).elim
        · exact hn
      refine ⟨⟨n - 1, show n - 1 < n by omega⟩, Or.inr (Fin.ext ?_)⟩
      change n - 1 + 1 = i.val
      omega

private theorem key {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) (H : LabelledTest g a) (hInt : Auxiliary164.Ex.Internal H)
    (hF : ∀ (S T : Fin g.n → FS) ℓ v, S ≤ T →
      H (Auxiliary164.Ex.readMarks fun i => (S i).2) (fun i => (S i).1) ℓ v ≤
        H (Auxiliary164.Ex.readMarks fun i => (T i).2) (fun i => (T i).1) ℓ v) :
    exposureSum L β g root
      (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a H ≤
    exposureSum L β g root (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a H := by
  have hmG := exposureAtom_measurable (g := g)
    (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
    (fun ω _ _ => ω none) (Auxiliary576.meas_genuine (ι := Fin g.n))
    (fun _ => measurable_pi_iff.mpr fun _ => measurable_pi_apply none)
  have hmJ (S : Fin g.n → FS) :
      MeasurableSet (exposureAtom (Auxiliary164.joLaw g) (Auxiliary164.joEta g) S) := by
    rw [Jo_atom]; exact Auxiliary164.Ex.meas_atom ..
  rw [exposure_atoms (L := L) (β := β) _ _ H hInt hmG,
    exposure_atoms (L := L) (β := β) _ _ H hInt hmJ]
  refine tsum_le_tsum fun ℓ => tsum_le_tsum fun v => ?_
  let Q := fun i : Fin g.n => g.odd i = true
  let R := fun i : Fin g.n => i = root ∧ g.odd i = false
  have hR : ∀ i j, R i → R j → i = j := fun i j hi hj => hi.1.trans hj.1.symm
  choose ce hce using fun i (hi : i ≠ root) => has_contact g hg root i hi
  let r : Fin g.n → Fin 6 → ℤ := fun i =>
    if hi : i ≠ root then
      (if (g.ends (ce i hi)).1 = i then (ℓ (ce i hi)).1 else (ℓ (ce i hi)).2) else 0
  have hw : ∀ S T, S ≤ T → (∀ i, Q i ∨ R i → S i = T i) →
      atomWeights L root H ℓ v S ≤ atomWeights L root H ℓ v T := by
    intro S T hST hQR
    have hroot : S root = T root := by
      apply hQR
      cases hodd : g.odd root
      · exact Or.inr ⟨rfl, hodd⟩
      · exact Or.inl hodd
    exact atomWeights_mono H ℓ v hST (congrArg Prod.fst hroot) (fun _ => hF S T ℓ v hST)
  have hr : ∀ S, atomWeights L root H ℓ v S ≠ 0 → ∀ i, ¬ Q i → ¬ R i → r i ∈ (S i).1 := by
    intro S hS i hQ hR'
    have hi : i ≠ root := fun h => hR' ⟨h, Bool.eq_false_iff.mpr hQ⟩
    have hc := atomWeights_contact H ℓ v hS (ce i hi)
    simp only [r, ne_eq, hi, not_false_eq_true, ↓reduceDIte]
    split_ifs with h1
    · have h3 := hc.1
      rwa [h1] at h3
    · have h2 := (hce i hi).resolve_left h1
      have h3 := hc.2
      rwa [h2] at h3
  calc _ = ∑' S, percolationMeasure L β (dC Set.univ S) * atomWeights L root H ℓ v S :=
        tsum_congr fun S => by rw [G_mass]
    _ ≤ _ := top hβ Q R hR (atomWeights L root H ℓ v) hw r hr
    _ = _ := tsum_congr fun S => by rw [J_mass]

private theorem main (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ)
    (b : ((Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)) → ℝ≥0∞)
    (hb1 : ∀ l, b l ≤ 1)
    (f : Fin g.n → ((Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)) →
      Finset (Fin 6 → ℤ) × Set Bond → ℝ≥0∞)
    (hf : ∀ i l, Monotone (f i l)) (hf1 : ∀ i l S, f i l S ≤ 1)
    (h : ((Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)) →
      ({j : Fin g.n // g.odd j = true} → Finset (Fin 6 → ℤ) × Set Bond) → ℝ≥0∞)
    (hh : ∀ l, Monotone (h l)) (hh1 : ∀ l S, h l S ≤ 1) :
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      ((A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i}) : Finset (Fin 6 → ℤ) × Set Bond)
    let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
    exposureG L β g root a (withCutoff L β g a γ joint) ≤
      exposureJo L β g root a (withCutoff L β g a γ joint) := by
  intro state joint
  have hInt : Auxiliary164.Ex.Internal (withCutoff L β g a γ joint) := by
    intro η η' A ℓ v he
    have hs : ∀ i, state η A i = state η' A i := fun i =>
      Prod.ext rfl (Set.ext fun e => ⟨fun ⟨h1, h2⟩ => ⟨(he i e h2) ▸ h1, h2⟩,
        fun ⟨h1, h2⟩ => ⟨(he i e h2).symm ▸ h1, h2⟩⟩)
    change cutoffWeight L β g γ A * (b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)) =
      cutoffWeight L β g γ A * (b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η' A i)) *
            h (ℓ, v) (fun j => state η' A j.val))
    simp only [hs]
  have hle : ∀ η A ℓ v, withCutoff L β g a γ joint η A ℓ v ≤ 1 :=
    Auxiliary164.withCutoff_le_one L β g a γ joint fun η A ℓ v =>
      mul_le_one' (mul_le_one' (hb1 _) (Finset.prod_le_one fun i _ => hf1 _ _ _)) (hh1 _ _)
  have hF : ∀ (S T : Fin g.n → FS) ℓ v, S ≤ T →
      withCutoff L β g a γ joint (Auxiliary164.Ex.readMarks fun i => (S i).2) (fun i => (S i).1) ℓ v ≤
        withCutoff L β g a γ joint (Auxiliary164.Ex.readMarks fun i => (T i).2) (fun i => (T i).1) ℓ v := by
    intro S T ℓ v hST
    have hst : ∀ i, state (Auxiliary164.Ex.readMarks fun i => (S i).2) (fun i => (S i).1) i ≤
        state (Auxiliary164.Ex.readMarks fun i => (T i).2) (fun i => (T i).1) i := fun i =>
      ⟨(hST i).1, fun e ⟨h1, h2⟩ => ⟨by
        simp only [Auxiliary164.Ex.readMarks, decide_eq_true_eq] at h1 ⊢; exact (hST i).2 h1,
        fun x hx => (hST i).1 (h2 x hx)⟩⟩
    exact mul_le_mul' (cutoff_mono hβ γ (fun i => (hST i).1))
      (mul_le_mul' (mul_le_mul' le_rfl (Finset.prod_le_prod fun i _ => hf i _ (hst i)))
        (hh _ fun j => hst j.val))
  have k := key hβ g hg root a _ hInt hF
  unfold exposureG exposureJo
  exact div_le_div_of_nonneg_right
    (ENNReal.toReal_mono (Auxiliary164.jo_finite hβ g hg root a _ hle).ne k)
    (Auxiliary164.exposureUnit_nonneg hβ g a)

end Auxiliary2413

set_option linter.unusedVariables false in
theorem odd_first_distinct_graph_comparison_c3 (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (hγ : 0 < γ)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) :
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        exposureG L β g root a (cut joint) ≤ exposureJo L β g root a (cut joint) := by
  intro Shape Labels state cut Inv b hb1 f hf hf1 F h hh hh1 joint
  exact Auxiliary2413.main L β hβ γ g hg root a b hb1 f hf hf1 h hh hh1

end Z6
