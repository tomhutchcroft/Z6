module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
import all Z6.Proofs.SequentialClusterExposureCoupling
import Z6.Proofs.IncreasingDistinctClusterComparisonAlt
import Z6.Proofs.TripleGeneratorFreeBoxLimitAux
import Z6.Proofs.DeficitPathGeneratorCompactSubcriticalExhaustionAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FourierAttachmentFixedSetDerivativeAux

/-! # Conditional sequential comparison of marked cluster atoms -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2410.Seq

noncomputable section

variable {L : ℕ} {β : ℝ≥0}

abbrev ASite := Fin 6 → ℤ

abbrev FiniteShape := Finset ASite × Finset Bond
abbrev Shape := Set ASite × Set Bond

/-- Distinct marked cells in the domain `D`. -/
def distinctCellsI {ι : Type} (D : Set ASite) (A : ι → FiniteShape) : Set (Bond → Bool) :=
  {ω | Function.Injective (fun i => (A i).1) ∧ ∀ i, ω ∈ Auxiliary164.Ex.cell D (A i).1 (A i).2}

private def shapeSet (A : FiniteShape) : Shape := (A.1, A.2)

private def extendShapeWeight {ι : Type*} (w : (ι → FiniteShape) → ℝ≥0∞) (S : ι → Shape) :=
  ⨆ A : ι → FiniteShape, if ∀ i, shapeSet (A i) ≤ S i then w A else 0

private theorem extendShapeWeight_mono {ι : Type*} (w : (ι → FiniteShape) → ℝ≥0∞) :
    Monotone (extendShapeWeight w) := by
  intro S T h
  refine iSup_le fun A => ?_
  by_cases hA : ∀ i, shapeSet (A i) ≤ S i
  · exact (ite_eq_left hA).le.trans
      (le_iSup_of_le A (ite_eq_left (fun i => (hA i).trans (h i))).ge)
  · simp [hA]

private theorem extendShapeWeight_measurable {ι : Type*} [Fintype ι]
    (w : (ι → FiniteShape) → ℝ≥0∞) : Measurable (extendShapeWeight w) := by
  refine Measurable.iSup fun A => Measurable.ite ?_ measurable_const measurable_const
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have h₁ : MeasurableSet {S : ι → Shape | (shapeSet (A i)).1 ⊆ (S i).1} :=
    ((measurable_const (a := (shapeSet (A i)).1)).subset
      (measurable_fst.comp (measurable_pi_apply i))).setOf
  have h₂ : MeasurableSet {S : ι → Shape | (shapeSet (A i)).2 ⊆ (S i).2} :=
    ((measurable_const (a := (shapeSet (A i)).2)).subset
      (measurable_snd.comp (measurable_pi_apply i))).setOf
  exact h₁.inter h₂

private theorem extendShapeWeight_eq {ι : Type*} {w : (ι → FiniteShape) → ℝ≥0∞}
    (hw : Monotone w) (A : ι → FiniteShape) : extendShapeWeight w (shapeSet ∘ A) = w A := by
  apply le_antisymm (iSup_le fun B => ?_) (le_iSup_of_le A (by simp))
  split_ifs with h
  · exact hw (fun i => ⟨Finset.coe_subset.mp (h i).1, Finset.coe_subset.mp (h i).2⟩)
  · exact zero_le

private theorem shapeSet_injective : Function.Injective shapeSet := by
  intro A B h
  exact Prod.ext (Finset.coe_injective (congrArg Prod.fst h))
    (Finset.coe_injective (congrArg Prod.snd h))

private theorem shapeWeight_fibers {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Set Ω) (S : Ω → ι → Shape) (hS : Measurable S)
    (hf : ∀ᵐ ω ∂μ, ∀ i, ((S ω i).1).Finite ∧ ((S ω i).2).Finite)
    (w : (ι → FiniteShape) → ℝ≥0∞) (hw : Monotone w) :
    (∑' A : ι → FiniteShape, μ.restrict E {ω | S ω = shapeSet ∘ A} * w A) =
      ∫⁻ ω in E, extendShapeWeight w (S ω) ∂μ := by
  let fiber (A : ι → FiniteShape) := {ω | S ω = shapeSet ∘ A}
  have hm (A : ι → FiniteShape) : MeasurableSet (fiber A) :=
    hS (measurableSet_singleton _)
  change (∑' A, μ.restrict E (fiber A) * w A) = _
  have hin (A : ι → FiniteShape) :
      μ.restrict E (fiber A) * w A = ∫⁻ ω in E, (fiber A).indicator (fun _ => w A) ω ∂μ := by
    rw [lintegral_indicator_const (hm A), mul_comm]
  simp_rw [hin]
  rw [← lintegral_tsum (fun A => (measurable_const.indicator (hm A)).aemeasurable)]
  refine lintegral_congr_ae ((ae_restrict_of_ae hf).mono fun ω hω => ?_)
  let A : ι → FiniteShape := fun i => ((hω i).1.toFinset, (hω i).2.toFinset)
  have hA : shapeSet ∘ A = S ω := by
    funext i
    exact Prod.ext (hω i).1.coe_toFinset (hω i).2.coe_toFinset
  change (∑' B, (fiber B).indicator (fun _ => w B) ω) = extendShapeWeight w (S ω)
  rw [tsum_eq_single A, Set.indicator_of_mem (show ω ∈ fiber A from hA.symm), ← hA,
    extendShapeWeight_eq hw A]
  intro B hB
  refine Set.indicator_of_notMem (fun h => hB ?_) _
  exact funext fun i => shapeSet_injective (congrFun ((show S ω = shapeSet ∘ B from h).symm.trans hA.symm) i)

private theorem finite_exposedShape (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (D : Set ASite) (r : ASite) :
    ∀ᵐ ω ∂percolationMeasure L β,
      (exposedShape D ω r).1.Finite ∧ (exposedShape D ω r).2.Finite := by
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  have ha : (exposedShape D ω r).1.Finite := by
    by_cases hr : r ∈ D
    · rw [exposedShape_fst_of_mem hr]
      exact (hω r).subset (cluster_mono (cut_mono_domain (Set.subset_univ D) ω) r |>.trans
        (by rw [show Auxiliary839.cut Set.univ ω = ω from funext fun e => by simp [Auxiliary839.cut]]))
    · simp [exposedShape, Auxiliary78.Domain.domainCluster, hr]
  refine ⟨ha, ?_⟩
  apply ((ha.toFinset.sym2.finite_toSet).preimage Subtype.val_injective.injOn).subset
  intro e he
  apply Finset.mem_sym2_iff.mpr
  exact fun x hx => ha.mem_toFinset.mpr (he.2 x hx)

/-- Conditional sequential comparison with enlargement of the independent domains. -/
private theorem conditional_marked_shapes {m : ℕ} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (D : Set ASite) (E : Fin m → Set ASite) (hDE : ∀ i, D ⊆ E i)
    (r : Fin m → ASite) (hr : ∀ i, r i ∈ D)
    (w : (Fin m → FiniteShape) → ℝ≥0∞) (hw : Monotone w) :
    let μ := percolationMeasure L β
    let μp := Measure.pi (fun _ : Fin m => μ)
    let S := fun ω i => exposedShape D ω (r i)
    let T := fun (ω : Fin m → Bond → Bool) i => exposedShape (E i) (ω i) (r i)
    let distinct := {ω | Function.Injective fun i => (S ω i).1}
    (∑' A, μ.restrict distinct {ω | S ω = shapeSet ∘ A} * w A) ≤
      ∑' A, μp {ω | T ω = shapeSet ∘ A} * w A := by
  intro μ μp S T distinct
  have hS : Measurable S := Measurable.of_eval (fun i => measurable_exposedShape D (r i))
  have hT : Measurable T := Measurable.of_eval (fun i =>
    (measurable_exposedShape (E i) (r i)).comp (measurable_pi_apply i))
  have hfS := ae_all_iff.mpr (fun i => finite_exposedShape hb D (r i))
  have hfT : ∀ᵐ ω ∂μp, ∀ i, (T ω i).1.Finite ∧ (T ω i).2.Finite := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin m => μ) i).quasiMeasurePreserving.ae
      (finite_exposedShape hb (E i) (r i))
  rw [shapeWeight_fibers μ distinct S hS hfS w hw, ← Measure.restrict_univ (μ := μp),
    shapeWeight_fibers μp Set.univ T hT hfT w hw, Measure.restrict_univ]
  have heq (ω) (i) : S ω i =
      (cluster (Auxiliary839.cut D ω) (r i),
        {e | Auxiliary839.cut D ω e = true ∧ ∀ x ∈ e.1, x ∈ cluster (Auxiliary839.cut D ω) (r i)}) := by
    apply Prod.ext
    · exact exposedShape_fst_of_mem (hr i) ω
    · change {e | Auxiliary839.cut D ω e = true ∧ ∀ x ∈ e.1, x ∈ (S ω i).1} = _
      rw [show (S ω i).1 = _ from exposedShape_fst_of_mem (hr i) ω]
  have h₁ := (increasing_distinct_cluster_comparison L β hb D r hr).1
    (extendShapeWeight w) (extendShapeWeight_mono w) (extendShapeWeight_measurable w)
  dsimp only at h₁
  have h₁' : (∫⁻ ω in distinct, extendShapeWeight w (S ω) ∂μ) ≤
      ∫⁻ ω, extendShapeWeight w (fun i => S (ω i) i) ∂μp := by
    have hS' : S = fun ω i =>
        (cluster (Auxiliary839.cut D ω) (r i),
          {e | Auxiliary839.cut D ω e = true ∧ ∀ x ∈ e.1, x ∈ cluster (Auxiliary839.cut D ω) (r i)}) :=
      funext fun ω => funext (heq ω)
    unfold distinct
    rw [hS']
    unfold Auxiliary839.cut
    exact h₁
  exact h₁'.trans (lintegral_mono fun ω =>
    extendShapeWeight_mono w fun i => exposedShape_mono (hDE i) (ω i) (r i))

private theorem fiber_eq_cell (D : Set ASite) (A : FiniteShape) (r : ASite)
    (hr : r ∈ A.1) (ω : Bond → Bool) :
    exposedShape D ω r = shapeSet A ↔ ω ∈ Auxiliary164.Ex.cell D A.1 A.2 := by
  let τ := Auxiliary164.Ex.cut D ω
  have hcut : Auxiliary839.cut D ω = τ := by ext e; simp [τ, Auxiliary839.cut, Auxiliary164.Ex.cut]
  constructor
  · intro h
    have hA : (exposedShape D ω r).1 = A.1 := congrArg Prod.fst h
    have hrD := exposedShape_subset (S := D) ω r (show r ∈ (exposedShape D ω r).1 by
      rw [hA]; exact hr)
    have hc : cluster τ r = A.1 := ((exposedShape_fst_of_mem hrD ω).trans (by rw [hcut])).symm.trans hA
    have hp := Auxiliary164.Ex.rep hc
    have hpD := exposedShape_subset (S := D) ω r (show Auxiliary164.Ex.pick A.1 ∈ (exposedShape D ω r).1 by
      rw [hA, ← hc]; exact hp)
    refine ⟨hpD, (cluster_eq_of_mem hp).trans hc, ?_⟩
    intro e
    have he : (e ∈ ((exposedShape D ω r).2)) ↔ e ∈ (A.2 : Set Bond) :=
      Iff.of_eq (congrArg (fun S : Shape => e ∈ S.2) h)
    change e ∈ A.2 ↔ (∀ x ∈ e.1, x ∈ A.1) ∧ τ e = true
    change e ∈ (exposedShape D ω r).2 ↔ e ∈ A.2 at he
    rw [← he]
    change (Auxiliary839.cut D ω e = true ∧ ∀ x ∈ e.1, x ∈ (exposedShape D ω r).1) ↔ _
    rw [hA, hcut, and_comm]
    rfl
  · rintro ⟨hp, hA, hB⟩
    have hr' : r ∈ cluster τ (Auxiliary164.Ex.pick A.1) := hA ▸ hr
    have hrD : r ∈ D := Auxiliary843.cutCluster_subset hp hr'
    have hc : (exposedShape D ω r).1 = A.1 :=
      (exposedShape_fst_of_mem hrD ω).trans ((cluster_eq_of_mem hr').trans hA)
    apply Prod.ext hc
    ext e
    change (Auxiliary839.cut D ω e = true ∧ ∀ x ∈ e.1, x ∈ (exposedShape D ω r).1) ↔ e ∈ A.2
    rw [hc, hcut, hB, and_comm]
    rfl

private theorem compare_marked_atoms {m : ℕ} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (D : Set ASite) (E : Fin m → Set ASite) (hDE : ∀ i, D ⊆ E i)
    (r : Fin m → ASite) (w : (Fin m → FiniteShape) → ℝ≥0∞) (hw : Monotone w)
    (hr : ∀ A, w A ≠ 0 → ∀ i, r i ∈ (A i).1) :
    (∑' A, percolationMeasure L β (distinctCellsI D A) * w A) ≤
      ∑' A, (∏ i, percolationMeasure L β (Auxiliary164.Ex.cell (E i) (A i).1 (A i).2)) * w A := by
  by_cases hD : ∀ i, r i ∈ D
  · refine le_of_eq ?_ |>.trans ((conditional_marked_shapes hb D E hDE r hD w hw).trans (le_of_eq ?_))
    · refine tsum_congr fun A => ?_
      by_cases hA : w A = 0
      · simp [hA]
      congr 1
      have hmeas : MeasurableSet {ω | (fun i => exposedShape D ω (r i)) = shapeSet ∘ A} :=
        (Measurable.of_eval fun i => measurable_exposedShape D (r i)) (measurableSet_singleton _)
      rw [Measure.restrict_apply hmeas]
      congr 1
      ext ω
      let S := fun i => exposedShape D ω (r i)
      change (Function.Injective (fun i => (A i).1) ∧
        ∀ i, ω ∈ Auxiliary164.Ex.cell D (A i).1 (A i).2) ↔
        S = shapeSet ∘ A ∧ Function.Injective (fun i => (S i).1)
      have h : S = shapeSet ∘ A ↔ ∀ i, ω ∈ Auxiliary164.Ex.cell D (A i).1 (A i).2 :=
        funext_iff.trans (forall_congr' (fun i => fiber_eq_cell D (A i) (r i) (hr A hA i) ω))
      constructor
      · intro ha
        refine ⟨h.mpr ha.2, ?_⟩
        rw [h.mpr ha.2]
        exact fun i j hij => ha.1 (Finset.coe_injective hij)
      · intro ha
        have hs := ha.2
        rw [ha.1] at hs
        exact ⟨fun i j hij => hs (congrArg (fun A : Finset ASite => (A : Set ASite)) hij), h.mp ha.1⟩
    · refine tsum_congr fun A => ?_
      by_cases hA : w A = 0
      · simp [hA]
      congr 1
      have h : {ω : Fin m → Bond → Bool | (fun i => exposedShape (E i) (ω i) (r i)) = shapeSet ∘ A} =
          Set.univ.pi (fun i => Auxiliary164.Ex.cell (E i) (A i).1 (A i).2) := by
        ext ω
        simp only [Set.mem_ofPred_eq, funext_iff, Set.mem_pi, Set.mem_univ, true_implies]
        exact forall_congr' fun i => fiber_eq_cell (E i) (A i) (r i) (hr A hA i) (ω i)
      rw [h, Measure.pi_pi]
  · simp only [not_forall] at hD
    obtain ⟨i, hi⟩ := hD
    refine le_of_eq ?_ |>.trans zero_le
    apply tsum_eq_zero_iff.mpr
    intro A
    by_cases hA : w A = 0
    · simp [hA]
    have he : distinctCellsI D A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω h
      have hf := (fiber_eq_cell D (A i) (r i) (hr A hA i) ω).mpr (h.2 i)
      apply hi
      apply exposedShape_subset (S := D) ω (r i)
      rw [congrArg Prod.fst hf]
      exact hr A hA i
    simp [he]

/-- The conditional sequential comparison over any finite index type. -/
theorem compare_marked {ι : Type} [Fintype ι] (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (D : Set ASite) (E : ι → Set ASite) (hDE : ∀ i, D ⊆ E i)
    (r : ι → ASite) (w : (ι → FiniteShape) → ℝ≥0∞) (hw : Monotone w)
    (hr : ∀ A, w A ≠ 0 → ∀ i, r i ∈ (A i).1) :
    (∑' A, percolationMeasure L β (distinctCellsI D A) * w A) ≤
      ∑' A, (∏ i, percolationMeasure L β (Auxiliary164.Ex.cell (E i) (A i).1 (A i).2)) * w A := by
  let e := Fintype.equivFin ι
  let T : (ι → FiniteShape) ≃ (Fin (Fintype.card ι) → FiniteShape) := e.arrowCongr (Equiv.refl _)
  have hT (A : ι → FiniteShape) (j) : T A j = A (e.symm j) := rfl
  have hTs (C : Fin (Fintype.card ι) → FiniteShape) (i) : T.symm C i = C (e i) := rfl
  have h := compare_marked_atoms (L := L) (β := β) hb D (fun j => E (e.symm j)) (fun j => hDE _)
    (fun j => r (e.symm j)) (fun C => w (T.symm C)) (hw.comp fun C C' h i => h (e i)) ?_
  · rw [← T.symm.tsum_eq, ← T.symm.tsum_eq]
    refine le_of_eq_of_le ?_ (h.trans (le_of_eq ?_))
    · refine tsum_congr fun C => ?_
      congr 2
      ext ω
      simp only [distinctCellsI, Set.mem_ofPred_eq, hTs]
      refine and_congr ⟨fun hi j j' hjj => e.symm.injective ?_, fun hi i i' hii => e.injective ?_⟩
        ⟨fun h j => by simpa using h (e.symm j), fun h i => h (e i)⟩
      · exact hi (by simpa using hjj)
      · exact hi hii
    · refine tsum_congr fun C => ?_
      congr 1
      exact (Equiv.prod_comp e (fun j => percolationMeasure L β
        (Auxiliary164.Ex.cell (E (e.symm j)) (C j).1 (C j).2))).symm.trans
        (Finset.prod_congr rfl fun i _ => by simp [hTs])
  · intro C hC j
    have := hr (T.symm C) hC (e.symm j)
    simpa [hTs] using this

end

end Auxiliary2410.Seq
end Z6
