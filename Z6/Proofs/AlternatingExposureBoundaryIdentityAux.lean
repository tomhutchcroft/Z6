module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Proofs.ClusterShapeScoreDifference
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.MarkedPairOppositeDeletionProductBound
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.AlternatingClusterKernel
import Z6.Foundations.TreeGraphBounds
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-! # Alternating exposure at the common boundary -/

@[expose] public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary93
abbrev Site := Fin 6 → ℤ
abbrev Config := Bond → Bool
noncomputable def shapeProb (L : ℕ) (β : ℝ≥0) (U A : Finset Site) : ℝ≥0∞ :=
  percolationMeasure L β {ω | (A : Set Site) ∈ clustersOff U ω}
theorem mem_shape_event {U A : Finset Site} {ω : Config} {u : Site} (hu : u ∈ A) :
    (A : Set Site) ∈ clustersOff U ω ↔ clusterOff U ω u = (A : Set Site) := by
  constructor
  · rintro ⟨x, hx, hA⟩
    have hmem : u ∈ cluster (closeAt U ω) x := hA ▸ hu
    rw [clusterOff_of_notMem (Auxiliary257.notMem_of_mem_cluster_closeAt hx hmem),
      cluster_eq_of_mem hmem, ← hA]
  · intro h
    have huU : u ∉ U := by
      intro huU
      rw [clusterOff_of_mem huU] at h
      exact Set.notMem_empty u (h.symm ▸ Finset.mem_coe.mpr hu)
    exact ⟨u, huU, h.symm.trans (Z6.clusterOff_of_notMem huU ω)⟩
@[simp] theorem shapeProb_empty (L : ℕ) (β : ℝ≥0) (U : Finset Site) :
    shapeProb L β U ∅ = 0 := by
  unfold shapeProb
  rw [show {ω : Config | ((∅ : Finset Site) : Set Site) ∈ clustersOff U ω} = ∅ from ?_,
    measure_empty]
  ext ω
  constructor
  · rintro ⟨u, -, hu⟩
    have hm := mem_cluster_self (closeAt U ω) u
    rw [← hu, Finset.coe_empty] at hm
    exact hm.elim
  · exact False.elim
theorem shapeProb_eq_zero {L : ℕ} {β : ℝ≥0} {U A : Finset Site} (h : ¬ Disjoint A U) :
    shapeProb L β U A = 0 := by
  unfold shapeProb
  rw [show {ω : Config | (A : Set Site) ∈ clustersOff U ω} = ∅ from ?_, measure_empty]
  ext ω
  constructor
  · rintro ⟨x, hx, hA⟩
    exact h (Finset.disjoint_left.mpr fun u huA huU =>
      Auxiliary257.notMem_of_mem_cluster_closeAt hx (hA ▸ Finset.mem_coe.mpr huA) huU)
  · exact False.elim

theorem shapeProb_delete {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) {U A : Finset Site} (h : Disjoint A U) :
    shapeProb L β ∅ A =
      ENNReal.ofReal (Real.exp (-(β : ℝ) * (mergeRate L (A : Set Site) U).toReal)) *
        shapeProb L β U A := by
  obtain rfl | ⟨u, hu⟩ := A.eq_empty_or_nonempty
  · simp
  unfold shapeProb
  simp only [mem_shape_event hu]
  by_cases hb : β = 0
  · subst β
    have huU : u ∉ U := fun hU => Finset.disjoint_left.mp h hu hU
    classical
    rw [Auxiliary243.percolationMeasure_zero, Measure.dirac_apply, Measure.dirac_apply]
    have hclose (V : Finset Site) : (closeAt V fun _ : Bond => false) = fun _ => false := by
      funext e
      simp [closeAt]
    simp [Set.indicator_apply, Z6.clusterOff_of_notMem huU,
      Z6.clusterOff_of_notMem (Finset.notMem_empty u), hclose]
  have hh := (cluster_shape_score_difference hL (show 0 < (β : ℝ) from
    (NNReal.coe_pos.mpr (pos_iff_ne_zero.mpr hb))) ∅ A U u hu
    (by simpa only [Finset.empty_union] using h) disjoint_bot_right).1
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _)
    (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ _))).mp
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le]
  simpa only [Real.toNNReal_coe, Finset.empty_union] using hh
theorem shapeProb_shift (L : ℕ) (β : ℝ≥0) (U A : Finset Site) (z : Site) :
    shapeProb L β (U.image (· + z)) (A.image (· + z)) = shapeProb L β U A := by
  obtain rfl | ⟨u, hu⟩ := A.eq_empty_or_nonempty
  · simp
  unfold shapeProb
  have huz : u + z ∈ A.image (· + z) := Finset.mem_image_of_mem _ hu
  simp only [mem_shape_event hu, mem_shape_event huz]
  have hmeas : MeasurableSet {ω : Config |
      clusterOff (U.image (· + z)) ω (u + z) = (A.image (· + z) : Set Site)} := by
    simpa only [mem_shape_event huz] using
      Auxiliary45.measurableSet_mem_clustersOff (U.image (· + z)) (A.image (· + z))
  rw [← (measurePreserving_shiftConfig L β z).measure_preimage hmeas.nullMeasurableSet]
  congr 1
  ext ω
  change clusterOff (U.image (· + z)) (shiftConfig z ω) (u + z) = _ ↔ _
  rw [Auxiliary276.clusterOff_shiftConfig, Finset.coe_image,
    (add_left_injective z).image_injective.eq_iff]
  rfl
theorem rootProb_eq (L : ℕ) (β : ℝ≥0) (A : Finset Site) :
    percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} =
      if 0 ∈ A then shapeProb L β ∅ A else 0 := by
  classical
  split_ifs with h
  · unfold shapeProb
    congr 1
    ext ω
    rw [mem_ofPred_eq, mem_ofPred_eq, mem_shape_event h]
    have he : closeAt ∅ ω = ω := by funext e; simp [closeAt]
    simp [clusterOff, he]
  · rw [show {ω : Config | cluster ω 0 = (A : Set Site)} = ∅ from ?_, measure_empty]
    ext ω
    constructor
    · intro he
      exact h (Finset.mem_coe.mp (he ▸ mem_cluster_self ω 0))
    · exact False.elim
abbrev ShapePairRoot := Finset Site × Finset Site × Site
private theorem shifted_mem (A : Finset Site) (x z : Site) :
    x + z ∈ A.image (· + z) ↔ x ∈ A := by
  simp
private def swapRootFun (p : ShapePairRoot) : ShapePairRoot :=
  (p.2.1.image (· + -p.2.2), p.1.image (· + -p.2.2), -p.2.2)
private theorem swapRoot_involutive : Function.Involutive swapRootFun := by
  rintro ⟨A, C, x⟩
  simp only [swapRootFun, neg_neg, Finset.image_image, Function.comp_def, add_assoc,
    neg_add_cancel, add_zero, Finset.image_id']
private def swapRoot : ShapePairRoot ≃ ShapePairRoot where
  toFun := swapRootFun
  invFun := swapRootFun
  left_inv := swapRoot_involutive
  right_inv := swapRoot_involutive
private theorem rootSum_summable {E : Type*} [NormedAddCommGroup E] [CompleteSpace E]
    {F : ShapePairRoot → E}
    (h : (∑' A, ∑' C, ∑' x, ‖F (A, C, x)‖ₑ) ≠ ⊤) : Summable F := by
  apply Summable.of_eNorm
  rwa [tsum_prod (f := fun (A : Finset Site) (p : Finset Site × Site) => ‖F (A, p)‖ₑ),
    show (∑' A, ∑' p : Finset Site × Site, ‖F (A, p)‖ₑ) =
        ∑' A, ∑' C, ∑' x, ‖F (A, C, x)‖ₑ from
          tsum_congr fun A => tsum_prod (f := fun C x => ‖F (A, C, x)‖ₑ)]
private theorem swapRoot_value {E : Type*} [Zero E] (F : Finset Site → Finset Site → E)
    (hF : ∀ A C z, F (A.image (· + z)) (C.image (· + z)) = F A C)
    (C A : Finset Site) (x : Site) :
    (let p := swapRoot (C, A, x)
      if 0 ∈ p.1 ∧ p.2.2 ∈ p.2.1 then F p.1 p.2.1 else 0) =
      if 0 ∈ C ∧ x ∈ A then F A C else 0 := by
  change (if 0 ∈ A.image (· + -x) ∧ -x ∈ C.image (· + -x) then
      F (A.image (· + -x)) (C.image (· + -x)) else 0) = _
  simp only [show (0 : Site) ∈ A.image (· + -x) ↔ x ∈ A by
      simpa only [add_neg_cancel] using shifted_mem A x (-x),
    show -x ∈ C.image (· + -x) ↔ 0 ∈ C by
      simpa only [zero_add] using shifted_mem C 0 (-x), hF, and_comm]
/-- Move the origin from the first shape to a vertex in the second shape. -/
private theorem reroot_pair {E : Type*} [AddCommMonoid E] [TopologicalSpace E] [ContinuousAdd E]
    [T3Space E] (F : Finset Site → Finset Site → E)
    (hF : ∀ A C z, F (A.image (· + z)) (C.image (· + z)) = F A C)
    (hs : Summable (fun p : ShapePairRoot =>
      if 0 ∈ p.1 ∧ p.2.2 ∈ p.2.1 then F p.1 p.2.1 else 0))
    (h₁ : ∀ A, Summable (fun p : Finset Site × Site =>
      if 0 ∈ A ∧ p.2 ∈ p.1 then F A p.1 else 0))
    (h₂ : ∀ C, Summable (fun p : Finset Site × Site =>
      if 0 ∈ C ∧ p.2 ∈ p.1 then F p.1 C else 0)) :
    (∑' A, ∑' C, if 0 ∈ A then C.card • F A C else 0) =
      ∑' C, ∑' A, if 0 ∈ C then A.card • F A C else 0 := by
  classical
  let f : ShapePairRoot → E := fun p =>
    if 0 ∈ p.1 ∧ p.2.2 ∈ p.2.1 then F p.1 p.2.1 else 0
  have hswap (C A : Finset Site) (x : Site) :
      f (swapRoot (C, A, x)) = if 0 ∈ C ∧ x ∈ A then F A C else 0 :=
    swapRoot_value F hF C A x
  have hsum (C : Finset Site) (v : E) :
      (∑' x : Site, if x ∈ C then v else 0) = C.card • v := by
    rw [tsum_eq_sum (s := C) (fun x hx => ite_eq_right hx)]
    simp
  have hfib (A C : Finset Site) (v : E) :
      Summable (fun x : Site => if 0 ∈ A ∧ x ∈ C then v else 0) :=
    summable_of_ne_finset_zero (s := C) fun x hx => by simp [hx]
  calc
    _ = ∑' p, f p := by
      rw [hs.tsum_prod' h₁]
      refine tsum_congr fun A => ?_
      rw [(h₁ A).tsum_prod' fun C => hfib A C (F A C)]
      refine tsum_congr fun C => ?_
      by_cases ha : 0 ∈ A <;> simp [ha, hsum]
    _ = ∑' p, f (swapRoot p) := (swapRoot.tsum_eq f).symm
    _ = _ := by
      have ht : Summable (fun p => f (swapRoot p)) := swapRoot.summable_iff.mpr hs
      rw [ht.tsum_prod' fun C => (h₂ C).congr fun p => (hswap C p.1 p.2).symm]
      refine tsum_congr fun C => ?_
      simp only [hswap]
      rw [(h₂ C).tsum_prod' fun A => hfib C A (F A C)]
      exact tsum_congr fun A => by by_cases hc : 0 ∈ C <;> simp [hc, hsum]
theorem reroot_pair_ennreal (F : Finset Site → Finset Site → ℝ≥0∞)
    (hF : ∀ A C z, F (A.image (· + z)) (C.image (· + z)) = F A C) :
    (∑' A, ∑' C, if 0 ∈ A then (C.card : ℝ≥0∞) * F A C else 0) =
      ∑' C, ∑' A, if 0 ∈ C then (A.card : ℝ≥0∞) * F A C else 0 := by
  simpa only [nsmul_eq_mul] using reroot_pair F hF CompleteLattice.summable
    (fun _ => CompleteLattice.summable) (fun _ => CompleteLattice.summable)
theorem reroot_pair_complex (F : Finset Site → Finset Site → ℂ)
    (hF : ∀ A C z, F (A.image (· + z)) (C.image (· + z)) = F A C)
    (hs : (∑' A, ∑' C, if 0 ∈ A then (C.card : ℝ≥0∞) * ‖F A C‖ₑ else 0) < ⊤) :
    (∑' A, ∑' C, if 0 ∈ A then (C.card : ℂ) * F A C else 0) =
      ∑' C, ∑' A, if 0 ∈ C then (A.card : ℂ) * F A C else 0 := by
  have hm (C : Finset Site) (v : ℝ≥0∞) :
      (∑' x : Site, if x ∈ C then v else 0) = (C.card : ℝ≥0∞) * v := by
    rw [tsum_eq_sum (s := C) (fun x hx => ite_eq_right hx)]
    simp [nsmul_eq_mul]
  have hs' : Summable (fun p : ShapePairRoot =>
      if 0 ∈ p.1 ∧ p.2.2 ∈ p.2.1 then F p.1 p.2.1 else 0) := rootSum_summable (by
    refine (show (∑' A, ∑' C, ∑' x : Site, ‖if 0 ∈ A ∧ x ∈ C then F A C else 0‖ₑ) =
        ∑' A, ∑' C, if 0 ∈ A then (C.card : ℝ≥0∞) * ‖F A C‖ₑ else 0 from ?_).trans_ne hs.ne
    refine tsum_congr fun A => tsum_congr fun C => ?_
    by_cases ha : 0 ∈ A
    · simp only [ha, true_and, ite_true]
      rw [← hm C]
      exact tsum_congr fun x => by split_ifs <;> simp
    · simp [ha])
  have h := reroot_pair F hF hs' hs'.prod_factor (fun C => by
    have ht := swapRoot.summable_iff.mpr hs'
    exact (ht.prod_factor C).congr fun p => swapRoot_value F hF C p.1 p.2)
  simpa only [nsmul_eq_mul] using h
theorem shape_lintegral (L : ℕ) (β : ℝ≥0) (U : Finset Site) (F : Finset Site → ℝ≥0∞) :
    (∫⁻ ω, ∑' A : Finset Site, if (A : Set Site) ∈ clustersOff U ω then F A else 0
      ∂percolationMeasure L β) = ∑' A, shapeProb L β U A * F A := by
  classical
  let s (A : Finset Site) : Set Config := {ω | (A : Set Site) ∈ clustersOff U ω}
  change (∫⁻ ω, ∑' A, (s A).indicator (fun _ => F A) ω ∂percolationMeasure L β) = _
  rw [lintegral_tsum fun A : Finset Site =>
    (measurable_const.indicator (Auxiliary45.measurableSet_mem_clustersOff U A)).aemeasurable]
  exact tsum_congr fun A => by
    rw [lintegral_indicator_const (Auxiliary45.measurableSet_mem_clustersOff U A), mul_comm]
    rfl
noncomputable def closedFactor (L : ℕ) (β : ℝ≥0) (C : Finset Site) (A : Set Site) : ℝ≥0∞ :=
  ENNReal.ofReal (Real.exp (-(β : ℝ) * (mergeRate L C A).toReal))
theorem pair_prob_swap {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A C : Finset Site) :
    shapeProb L β ∅ A * shapeProb L β A C =
      shapeProb L β ∅ C * shapeProb L β C A := by
  by_cases h : Disjoint A C
  · rw [shapeProb_delete hL β h, shapeProb_delete hL β h.symm,
      Auxiliary45.mergeRate_symm L (A : Set Site) C]
    ac_rfl
  · rw [shapeProb_eq_zero (fun hd => h hd.symm), shapeProb_eq_zero h]
    simp
private theorem merge_union_inter (L : ℕ) (C : Finset Site) (A B : Set Site) :
    mergeRate L C A + mergeRate L C B = mergeRate L C (A ∪ B) + mergeRate L C (A ∩ B) := by
  let w (x : Site) := ENNReal.ofReal (attachWeight L C x)
  have hw (S : Set Site) : mergeRate L C S = ∑' x, S.indicator w x :=
    (Auxiliary49.mergeRate_finite_left L C S).trans (tsum_subtype S w)
  rw [hw, hw, hw, hw, ← tsum_add, ← tsum_add]
  refine tsum_congr fun x => ?_
  by_cases ha : x ∈ A <;> by_cases hb : x ∈ B <;> simp [ha, hb]
theorem closedFactor_union_inter {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0)
    (C : Finset Site) (A B : Set Site) :
    closedFactor L β C A * closedFactor L β C B =
      closedFactor L β C (A ∪ B) * closedFactor L β C (A ∩ B) := by
  have hfin (S : Set Site) : mergeRate L C S ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL C S)
  have h := congrArg ENNReal.toReal (merge_union_inter L C A B)
  rw [ENNReal.toReal_add (hfin A) (hfin B), ENNReal.toReal_add (hfin _) (hfin _)] at h
  unfold closedFactor
  rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le,
    ← Real.exp_add, ← Real.exp_add, ← mul_add, ← mul_add, h]
/-- The change in the three shape probabilities when the middle cluster is exposed last. -/
theorem triple_prob_factor {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (C A B : Finset Site) :
    shapeProb L β ∅ A * shapeProb L β ∅ B * shapeProb L β (A ∪ B) C =
      shapeProb L β ∅ C * shapeProb L β C A * shapeProb L β C B *
        closedFactor L β C ((A : Set Site) ∩ B) := by
  by_cases ha : Disjoint C A
  · by_cases hb : Disjoint C B
    · have hab : Disjoint C (A ∪ B) := Finset.disjoint_union_right.mpr ⟨ha, hb⟩
      rw [shapeProb_delete hL β ha.symm, shapeProb_delete hL β hb.symm,
        shapeProb_delete hL β hab, Auxiliary45.mergeRate_symm L (A : Set Site) C,
        Auxiliary45.mergeRate_symm L (B : Set Site) C, Finset.coe_union]
      change (closedFactor L β C A * shapeProb L β C A) *
        (closedFactor L β C B * shapeProb L β C B) * shapeProb L β (A ∪ B) C =
        (closedFactor L β C ((A : Set Site) ∪ B) * shapeProb L β (A ∪ B) C) *
          shapeProb L β C A * shapeProb L β C B * closedFactor L β C ((A : Set Site) ∩ B)
      rw [show (closedFactor L β C A * shapeProb L β C A) *
          (closedFactor L β C B * shapeProb L β C B) =
          (closedFactor L β C A * closedFactor L β C B) *
            (shapeProb L β C A * shapeProb L β C B) by ac_rfl, closedFactor_union_inter hL]
      ac_rfl
    · have hab : ¬ Disjoint C (A ∪ B) := fun h => hb (Finset.disjoint_union_right.mp h).2
      rw [shapeProb_eq_zero hab, shapeProb_eq_zero (fun h => hb h.symm)]
      simp
  · have hab : ¬ Disjoint C (A ∪ B) := fun h => ha (Finset.disjoint_union_right.mp h).1
    rw [shapeProb_eq_zero hab, shapeProb_eq_zero (fun h => ha h.symm)]
    simp
noncomputable def edge (L : ℕ) (β : ℝ≥0) (A C : Finset Site) : ℝ≥0∞ :=
  shapeProb L β A C * ((C.card : ℝ≥0∞) * mergeRate L A C)
noncomputable def rootProb (L : ℕ) (β : ℝ≥0) (A : Finset Site) : ℝ≥0∞ :=
  percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)}
noncomputable def rootedMass (L : ℕ) (β : ℝ≥0) (A : Finset Site) : ℝ≥0∞ :=
  rootProb L β A * A.card
theorem edge_ne_top {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A C : Finset Site) :
    edge L β A C ≠ ⊤ :=
  ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL A C)))
theorem edge_shift (L : ℕ) (β : ℝ≥0) (A C : Finset Site) (z : Site) :
    edge L β (A.image (· + z)) (C.image (· + z)) = edge L β A C := by
  rw [edge, shapeProb_shift, Finset.card_image_of_injective _ (add_left_injective z)]
  simp only [Finset.coe_image, Auxiliary45.mergeRate_shift, edge]
theorem root_mass_lintegral {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Set Site → ℝ≥0∞) :
    (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * f (cluster ω 0) ∂percolationMeasure L β) =
      ∑' A, rootedMass L β A * f (A : Set Site) := by
  rw [lintegral_comp_cluster_eq_tsum hβ (fun C => (C.encard : ℝ≥0∞) * f C)]
  exact tsum_congr fun A => by simp [rootedMass, rootProb, mul_assoc]
theorem pair_marginal {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (F : Finset Site → ℝ≥0∞)
    (hF : ∀ A z, F (A.image (· + z)) = F A) :
    (∑' A, rootProb L β A * ∑' C, edge L β A C * F C) =
      ∑' C, rootProb L β C * F C * ∑' A, edge L β C A := by
  let H (A C : Finset Site) :=
    shapeProb L β ∅ A * shapeProb L β A C * mergeRate L A C * F C
  have h := reroot_pair_ennreal H (by
    intro A C z
    have h0 := shapeProb_shift L β ∅ A z
    simp only [Finset.image_empty] at h0
    simp only [H, h0, shapeProb_shift, Finset.coe_image, Auxiliary45.mergeRate_shift, hF])
  simp_rw [← ENNReal.tsum_mul_left]
  refine Eq.trans ?_ (h.trans ?_)
  · refine tsum_congr fun A => tsum_congr fun C => ?_
    rw [rootProb, rootProb_eq]
    by_cases ha : 0 ∈ A <;> simp only [ha, ite_true, ite_false, zero_mul, H, edge]
    ac_rfl
  · refine tsum_congr fun C => tsum_congr fun A => ?_
    rw [rootProb, rootProb_eq]
    by_cases hc : 0 ∈ C <;> simp only [hc, ite_true, ite_false, zero_mul, H, edge]
    rw [pair_prob_swap hL, Auxiliary45.mergeRate_symm L (A : Set Site) C]
    ac_rfl
theorem edge_row_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A : Finset Site) :
    (∑' C, edge L β A C) ≤ A.card * susceptibility L β := by
  let F : Set Site → ℝ≥0∞ := fun C => (C.encard : ℝ≥0∞) * mergeRate L A C
  let F₀ : Set Site → ℝ≥0∞ := fun C => if C.Finite then F C else 0
  calc
    _ = ∫⁻ ω, ∑' C : clustersOff A ω, F₀ C.1 ∂percolationMeasure L β := by
      simp_rw [Auxiliary45.tsum_clustersOff_eq_finset A _ F₀ (fun B hB => ite_eq_right hB)]
      simpa only [Set.indicator_apply, F₀, Finset.finite_toSet, ite_true, F,
        Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, edge]
        using (shape_lintegral L β A fun C => (C.card : ℝ≥0∞) * mergeRate L A C).symm
    _ ≤ ∫⁻ ω, ∑' x, ENNReal.ofReal (attachWeight L A x) *
        ((clusterOff A ω x).encard : ℝ≥0∞) ∂percolationMeasure L β := by
      refine lintegral_mono fun ω => ?_
      have h := Auxiliary257.tsum_clustersOff_eq A ω (fun x => ENNReal.ofReal (attachWeight L A x))
        (fun _ => 1)
      simp only [ENNReal.tsum_set_const, mul_one] at h
      rw [← h]
      refine tsum_le_tsum fun C => ?_
      rw [← Auxiliary49.mergeRate_finite_left L A C.1, mul_comm]
      by_cases hC : C.1.Finite <;> simp [F₀, F, hC]
    _ ≤ _ := by
      have hm (x : Site) : Measurable fun ω : Config => ((clusterOff A ω x).encard : ℝ≥0∞) := by
        by_cases hx : x ∈ A
        · simp only [Z6.clusterOff_of_mem hx]; exact measurable_const
        · simp only [Z6.clusterOff_of_notMem hx]
          exact Bridge.measurable_coe_encard.comp (measurable_clusterOff A x)
      rw [lintegral_tsum fun x => ((hm x).const_mul _).aemeasurable, ← Auxiliary243.weight_sum hL A,
        ← ENNReal.tsum_mul_right]
      refine tsum_le_tsum fun x => ?_
      rw [lintegral_const_mul _ (hm x)]
      gcongr
      have hle : offMoment L β A 1 x ≤ susceptibility L β := by
        by_cases hx : x ∈ A
        · rw [offMoment_of_mem L β hx (by decide : (1 : ℕ) ≠ 0)]
          exact bot_le
        · exact Auxiliary45.offMoment_one_le_susceptibility L β A x hx
      simpa only [offMoment, pow_one] using hle
def translate (z : Site) : Finset Site ≃ Finset Site :=
  (Equiv.addRight z).finsetCongr
theorem translate_apply (z : Site) (A : Finset Site) :
    translate z A = A.image (· + z) := by
  exact Finset.map_eq_image (Equiv.addRight z).toEmbedding A
private theorem shapeProb_le_full {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A C : Finset Site) :
    shapeProb L β A C ≤ ENNReal.ofReal (Real.exp ((β : ℝ) * A.card)) * shapeProb L β ∅ C := by
  by_cases h : Disjoint C A
  · rw [shapeProb_delete hL β h, Auxiliary45.mergeRate_symm L (C : Set Site) A, ← mul_assoc]
    have hm : (mergeRate L A C).toReal ≤ A.card := by
      simpa using ENNReal.toReal_mono (ENNReal.natCast_ne_top _)
        (Auxiliary243.mergeRate_le_card hL A C)
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add]
    calc
      _ = 1 * shapeProb L β A C := (one_mul _).symm
      _ ≤ _ := by
        apply mul_le_mul_left
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (Real.one_le_exp_iff.mpr (by
          rw [neg_mul, ← sub_eq_add_neg, ← mul_sub]
          exact mul_nonneg β.coe_nonneg (sub_nonneg.mpr hm)))
  · rw [shapeProb_eq_zero h]
    exact bot_le
theorem edge_row_finite {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A : Finset Site)
    (F : Finset Site → ℝ≥0∞) (hF : ∀ C z, F (C.image (· + z)) = F C)
    (hf : (∑' C, rootedMass L β C * F C) < ⊤) :
    (∑' C, edge L β A C * F C) < ⊤ := by
  let k := ENNReal.ofReal (Real.exp ((β : ℝ) * A.card))
  let J (x : Site) := ENNReal.ofReal (attachWeight L A x)
  have hshift (x : Site) :
      (∑' C : Finset Site, if x ∈ C then
        shapeProb L β ∅ C * C.card * F C else 0) = ∑' C, rootedMass L β C * F C := by
    rw [← (translate x).tsum_eq]
    refine tsum_congr fun C => ?_
    have h0 := shapeProb_shift L β ∅ C x
    simp only [Finset.image_empty] at h0
    rw [translate_apply, h0, Finset.card_image_of_injective _ (add_left_injective x), hF,
      rootedMass, rootProb, rootProb_eq]
    simpa only [zero_add] using (show _ = _ by
      have hm := shifted_mem C 0 x
      simp only [zero_add] at hm
      by_cases hc : 0 ∈ C <;> simp [hc])
  calc
    _ ≤ ∑' C, k * (shapeProb L β ∅ C * C.card * mergeRate L A C * F C) := by
      refine tsum_le_tsum fun C => ?_
      simp only [edge]
      calc
        _ ≤ (k * shapeProb L β ∅ C) * (C.card * mergeRate L A C) * F C :=
          mul_le_mul_left (mul_le_mul_left (shapeProb_le_full hL β A C) _) _
        _ = _ := by ac_rfl
    _ = k * (A.card * ∑' C, rootedMass L β C * F C) := by
      rw [ENNReal.tsum_mul_left]
      congr 1
      have hh (C : Finset Site) :
          shapeProb L β ∅ C * C.card * mergeRate L A C * F C =
            ∑' x : Site, J x *
              (if x ∈ C then shapeProb L β ∅ C * C.card * F C else 0) := by
        rw [Auxiliary49.mergeRate_finite_left, tsum_subtype (C : Set Site) J, ← ENNReal.tsum_mul_left,
          ← ENNReal.tsum_mul_right]
        exact tsum_congr fun x => by
          by_cases hx : x ∈ C
          · have hx' : x ∈ (C : Set Site) := hx
            simp only [Set.indicator_of_mem hx', hx, ite_true, J]
            ac_rfl
          · simp [hx]
      simp_rw [hh]
      rw [tsum_comm]
      simp_rw [ENNReal.tsum_mul_left, hshift, ENNReal.tsum_mul_right, J, Auxiliary243.weight_sum hL A]
    _ < ⊤ := ENNReal.mul_lt_top ENNReal.ofReal_lt_top (ENNReal.mul_lt_top (by simp) hf)
theorem enorm_real (r : ℝ≥0∞) (hr : r ≠ ⊤) :
    ‖(r.toReal : ℂ)‖ₑ = r := by
  rw [eNorm_eq_nnNorm, Complex.nnNorm_real, ← eNorm_eq_nnNorm,
    Real.eNorm_of_nonneg ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hr]
theorem weighted_schwarz {ι : Type*} (w f : ι → ℝ≥0∞) :
    (∑' i, w i * f i) ^ 2 ≤ (∑' i, w i) * ∑' i, w i * f i ^ 2 := by
  have hhalf (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ (2 : ℕ) = x := by
    rw [← ENNReal.rpow_mul_natCast]
    norm_num
  have h : (∑' i, w i * f i) ≤ (∑' i, w i) ^ (1 / 2 : ℝ) *
        (∑' i, w i * f i ^ 2) ^ (1 / 2 : ℝ) := by
    rw [tsum_eq_iSup_sum]
    refine iSup_le fun s => ?_
    have hw := ENNReal.inner_le_weight_mul_Lp_of_nonneg s (show (1 : ℝ) ≤ 2 by norm_num) w f
    rw [show (1 - (2 : ℝ)⁻¹) = 1 / 2 by norm_num,
      show (2 : ℝ)⁻¹ = 1 / 2 by norm_num] at hw
    simp only [ENNReal.rpow_two] at hw
    refine hw.trans ?_
    exact mul_le_mul' (ENNReal.rpow_le_rpow (sum_le_tsum (f := w) s) (by norm_num))
      (ENNReal.rpow_le_rpow (sum_le_tsum (f := fun i => w i * f i ^ 2) s) (by norm_num))
  exact (pow_le_pow_left' h 2).trans_eq (by rw [mul_pow, hhalf, hhalf])
noncomputable def contactIntegrand (L : ℕ) (A : Finset Site) (g : Set Site → ℂ)
    (C : Set Site) : ℂ :=
  ((C.encard : ℝ≥0∞).toReal : ℂ) * ((mergeRate L A C).toReal : ℂ) * g C
theorem contact_integral {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A : Finset Site) (g : Set Site → ℂ)
    (hg : (∑' C, edge L β A C * ‖g (C : Set Site)‖ₑ) < ⊤) :
    let t (ω : Config) (C : clustersOff A ω) := contactIntegrand L A g C.1
    (∀ᵐ ω ∂percolationMeasure L β, Summable (t ω)) ∧
    Integrable (fun ω => ∑' C, t ω C) (percolationMeasure L β) ∧
    (∫ ω, ∑' C, t ω C ∂percolationMeasure L β) =
      ∑' C : Finset Site, ((edge L β A C).toReal : ℂ) * g C := by
  intro t
  let H := contactIntegrand L A g
  have hzero (C : Set Site) (hC : ¬ C.Finite) : H C = 0 := by
    simp [H, contactIntegrand, Set.encard_eq_top_iff.mpr hC]
  have hterm (C : Finset Site) :
      ‖H (C : Set Site)‖ₑ = (C.card : ℝ≥0∞) * mergeRate L A C * ‖g (C : Set Site)‖ₑ := by
    have hm := ne_top_of_le_ne_top (ENNReal.natCast_ne_top _) (Auxiliary243.mergeRate_le_card hL A C)
    simp only [H, contactIntegrand, eNorm_mul, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      enorm_real _ (ENNReal.natCast_ne_top _), enorm_real _ hm]
  have hnorm :
      (∫⁻ ω, ∑' C : clustersOff A ω, ‖t ω C‖ₑ ∂percolationMeasure L β) < ⊤ := by
    simp_rw [show ∀ (ω : Config), (∑' C : clustersOff A ω, ‖t ω C‖ₑ) =
        ∑' C : Finset Site, if (C : Set Site) ∈ clustersOff A ω then ‖H (C : Set Site)‖ₑ else 0
        from fun ω => by
          simpa only [Set.indicator_apply] using Auxiliary45.tsum_clustersOff_eq_finset A ω
            (fun C => ‖H C‖ₑ) (fun C hc => by simp [hzero C hc])]
    rw [shape_lintegral]
    simpa only [hterm, edge, mul_assoc] using hg
  have hm := Auxiliary45.measurable_tsum_clustersOff A (fun C => ‖H C‖ₑ)
    (fun C hc => by simp [hzero C hc])
  refine ⟨(ae_lt_top hm hnorm.ne).mono fun ω hω => Summable.of_eNorm hω.ne, ⟨?_, ?_⟩, ?_⟩
  · exact (Auxiliary45.measurable_tsum_clustersOff_complex A H hzero).aestronglyMeasurable
  · exact hasFiniteIntegral_iff_eNorm.mpr
      ((lintegral_mono fun ω => eNorm_tsum_le_tsum_eNorm).trans_lt hnorm)
  let s (C : Finset Site) : Set Config := {ω | (C : Set Site) ∈ clustersOff A ω}
  let T (C : Finset Site) := (s C).indicator (fun _ => H (C : Set Site))
  have hT (C : Finset Site) : Measurable (T C) :=
    measurable_const.indicator (Auxiliary45.measurableSet_mem_clustersOff A C)
  have htω (C : Finset Site) (ω : Config) :
      ‖T C ω‖ₑ = (s C).indicator (fun _ => ‖H (C : Set Site)‖ₑ) ω := by
    by_cases hh : ω ∈ s C <;> simp [T, hh]
  have hs : (∑' C, ∫⁻ ω, ‖T C ω‖ₑ ∂percolationMeasure L β) ≠ ⊤ := by
    have he (C : Finset Site) :
        (∫⁻ ω, ‖T C ω‖ₑ ∂percolationMeasure L β) =
          shapeProb L β A C * ‖H (C : Set Site)‖ₑ := by
      simp_rw [htω]
      rw [lintegral_indicator_const (Auxiliary45.measurableSet_mem_clustersOff A C), mul_comm]
      rfl
    simp_rw [he]
    simpa only [hterm, edge, mul_assoc] using hg.ne
  have hpoint (ω : Config) : (∑' C, t ω C) = ∑' C, T C ω := by
    rw [show (∑' C, t ω C) = ∑' C : Set Site, (clustersOff A ω).indicator H C
      from tsum_subtype (clustersOff A ω) H]
    rw [← tsum_subtype_eq_of_support_subset (s := {C : Set Site | C.Finite})
      (f := (clustersOff A ω).indicator H) (by
        intro C hc
        by_contra hf
        exact hc (by simp [hzero C hf]))]
    exact (Auxiliary45.finsetFiniteEquiv.tsum_eq _).symm
  rw [integral_congr_ae (ae_of_all _ hpoint),
    integral_tsum (fun C => (hT C).aestronglyMeasurable) hs]
  refine tsum_congr fun C => ?_
  simp only [T]
  rw [integral_indicator_const _ (Auxiliary45.measurableSet_mem_clustersOff A C)]
  simp only [measureReal_def, Complex.real_smul, H, contactIntegrand, edge, shapeProb,
    ENNReal.toReal_mul, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast, Complex.ofReal_mul, mul_assoc]
/-- Reroot a triple at its second shape and sum the third shape in the translated coordinates. -/
theorem reroot_triple (F : Finset Site → Finset Site → Finset Site → ℂ)
    (hF : ∀ C A B z, F (C.image (· + z)) (A.image (· + z)) (B.image (· + z)) = F C A B)
    (hf : (∑' C, ∑' A, ∑' B, if 0 ∈ C then (A.card : ℝ≥0∞) * ‖F C A B‖ₑ else 0) < ⊤) :
    (∑' C, ∑' A, ∑' B, if 0 ∈ C then (A.card : ℂ) * F C A B else 0) =
      ∑' A, ∑' B, ∑' C, if 0 ∈ A then (C.card : ℂ) * F C A B else 0 := by
  let M (C A : Finset Site) := ∑' B, ‖F C A B‖ₑ
  let J (C A : Finset Site) := ∑' B, F C A B
  have hm (C A : Finset Site) (z : Site) :
      M (C.image (· + z)) (A.image (· + z)) = M C A := by
    unfold M
    rw [← (translate z).tsum_eq]
    simp only [translate_apply, hF]
  have hj (C A : Finset Site) (z : Site) :
      J (C.image (· + z)) (A.image (· + z)) = J C A := by
    unfold J
    rw [← (translate z).tsum_eq]
    simp only [translate_apply, hF]
  have hmfin : (∑' C, ∑' A, if 0 ∈ C then (A.card : ℝ≥0∞) * M C A else 0) < ⊤ := by
    convert hf using 1
    refine tsum_congr fun C => tsum_congr fun A => ?_
    by_cases hC : 0 ∈ C <;> simp [hC, M, ENNReal.tsum_mul_left]
  have ht := reroot_pair_complex J hj ((tsum_le_tsum fun C => tsum_le_tsum fun A => by
    by_cases hc : 0 ∈ C
    · simpa only [hc, ite_true] using
        mul_le_mul_right (eNorm_tsum_le_tsum_eNorm (f := fun B => F C A B)) (A.card : ℝ≥0∞)
    · simp [hc]).trans_lt hmfin)
  have hr := reroot_pair_ennreal M hm
  have hcard (n : ℕ) : ‖(n : ℂ)‖ₑ = (n : ℝ≥0∞) := by
    simp only [← ofReal_norm, Complex.norm_natCast, ENNReal.ofReal_natCast]
  calc
    _ = ∑' C, ∑' A, if 0 ∈ C then (A.card : ℂ) * J C A else 0 := by
      exact tsum_congr fun C => tsum_congr fun A => by
        by_cases hc : 0 ∈ C <;> simp [hc, J, tsum_mul_left]
    _ = _ := ht
    _ = _ := by
      refine tsum_congr fun A => ?_
      by_cases ha : 0 ∈ A
      · simp only [ha, ite_true, J, ← tsum_mul_left]
        have hs : Summable (fun p : Finset Site × Finset Site => (p.1.card : ℂ) * F p.1 A p.2) :=
          Summable.of_eNorm (by
            rw [tsum_prod (f := fun C B => ‖(C.card : ℂ) * F C A B‖ₑ)]
            simp only [eNorm_mul, hcard, ENNReal.tsum_mul_left]
            have hh := (le_tsum (fun A => ∑' C, if 0 ∈ A then (C.card : ℝ≥0∞) * M C A else 0)
              A).trans_lt (hr ▸ hmfin)
            simpa only [ha, ite_true, M] using hh.ne)
        exact (Summable.tsum_comm (f := fun C B : Finset Site => (C.card : ℂ) * F C A B) hs).symm
      · simp [ha]

noncomputable def kernel (L : ℕ) (β : ℝ≥0) (A B : Finset Site) : ℝ≥0∞ :=
  ∑' u : Site, ∑' v : Site, ENNReal.ofReal (attachWeight L A u) * twoPointOff L β (A ∪ B) u v *
    ENNReal.ofReal (attachWeight L B v)
theorem kernel_real (L : ℕ) (β : ℝ≥0) (A B : Finset Site) (ha : A.Nonempty) (hb : B.Nonempty) :
    (kernel L β A B).toReal =
      ∑' u : Site, ∑' v : Site, attachWeight L A u *
        (twoPointOff L β (A ∪ B) u v).toReal * attachWeight L B v := by
  have h (u v : Site) :
      ENNReal.ofReal (attachWeight L A u) * twoPointOff L β (A ∪ B) u v *
        ENNReal.ofReal (attachWeight L B v) =
      ENNReal.ofReal (attachWeight L A u * (twoPointOff L β (A ∪ B) u v).toReal *
        attachWeight L B v) := by
    rw [ENNReal.ofReal_mul (mul_nonneg (Auxiliary257.attachWeight_nonneg ..) ENNReal.toReal_nonneg),
      ENNReal.ofReal_mul (Auxiliary257.attachWeight_nonneg ..)]
    have hfin : twoPointOff L β (A ∪ B) u v ≠ ⊤ := measure_ne_top _ _
    rw [ENNReal.ofReal_toReal hfin]
  have hn (u v : Site) : 0 ≤ attachWeight L A u *
      (twoPointOff L β (A ∪ B) u v).toReal * attachWeight L B v :=
    mul_nonneg (mul_nonneg (Auxiliary257.attachWeight_nonneg ..) ENNReal.toReal_nonneg)
      (Auxiliary257.attachWeight_nonneg ..)
  simp_rw [kernel, h, ← ENNReal.ofReal_tsum_of_nonneg (hn _) (Auxiliary77.contact_rows L β ⟨A, ha⟩ ⟨B, hb⟩ _)]
  exact Auxiliary257.toReal_tsum_ofReal (fun u => tsum_nonneg (hn u))
theorem kernel_expand {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A B : Finset Site) :
    kernel L β A B =
      ∑' C : Finset Site, shapeProb L β (A ∪ B) C * (mergeRate L A C * mergeRate L B C) := by
  let U := A ∪ B
  let j (S : Finset Site) (x : Site) := ENNReal.ofReal (attachWeight L S x)
  let W (C : Set Site) := mergeRate L A C * mergeRate L B C
  rw [← shape_lintegral L β U (fun C => W C)]
  have hf : ∀ᵐ ω ∂percolationMeasure L β, ∀ C ∈ clustersOff U ω, (C : Set Site).Finite := by
    filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
    rintro C ⟨x, hx, rfl⟩
    exact (hω x).subset (fun _ hy => isUpperSet_connection _ _ (Auxiliary13.closeAt_le U ω) hy)
  have he (ω : Config) (hω : ∀ C ∈ clustersOff U ω, (C : Set Site).Finite) :
      (∑' C : Finset Site, if (C : Set Site) ∈ clustersOff U ω then W C else 0) =
      ∑' x : Site, j A x * ∑' y : Site, if y ∈ clusterOff U ω x then j B y else 0 := by
    let W₀ (C : Set Site) := if C.Finite then W C else 0
    rw [← show (∑' C : clustersOff U ω, W₀ C.1) =
        (∑' C : Finset Site, if (C : Set Site) ∈ clustersOff U ω then W C else 0) by
      simpa only [W₀, Finset.finite_toSet, ite_true, Set.indicator_apply] using
        Auxiliary45.tsum_clustersOff_eq_finset U ω W₀ (fun C hc => ite_eq_right hc)]
    have ht (x : Site) : (∑' y : Site, if y ∈ clusterOff U ω x then j B y else 0) =
        ∑' y : clusterOff U ω x, j B y := (tsum_subtype _ _).symm
    simp_rw [ht]
    rw [← Auxiliary257.tsum_clustersOff_eq U ω (j A) (j B)]
    exact tsum_congr fun C => by
      rw [show W₀ C.1 = W C.1 by simp [W₀, hω C.1 C.2]]
      simp only [W, Auxiliary49.mergeRate_finite_left, j]
  rw [lintegral_congr_ae (hf.mono fun ω hω => he ω hω)]
  let E (x y : Site) : Set Config := {ω | y ∈ clusterOff U ω x}
  change _ = ∫⁻ ω, ∑' x : Site, j A x * ∑' y : Site, (E x y).indicator (fun _ => j B y) ω
    ∂percolationMeasure L β
  have hm (x y : Site) : Measurable ((E x y).indicator (fun _ => j B y)) :=
    measurable_const.indicator (Auxiliary257.measurableSet_mem_clusterOff U x y)
  rw [lintegral_tsum fun x => ((Measurable.tsum (hm x)).const_mul _).aemeasurable]
  refine tsum_congr fun x => ?_
  rw [lintegral_const_mul _ (Measurable.tsum (hm x)), lintegral_tsum fun y => (hm x y).aemeasurable,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun y => ?_
  rw [lintegral_indicator_const (Auxiliary257.measurableSet_mem_clusterOff U x y)]
  change j A x * percolationMeasure L β (E x y) * j B y = _
  ac_rfl
theorem kernel_shift_majorant {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A B : Finset Site) :
    (∑' z : Site, ‖((kernel L β A (B.image (· + z))).toReal : ℂ)‖ₑ) ≤
      ENNReal.ofReal (chiReal L β * A.card * B.card) := by
  obtain rfl | hA := A.eq_empty_or_nonempty
  · simp [kernel, attachWeight]
  obtain rfl | hB := B.eq_empty_or_nonempty
  · simp [kernel, attachWeight]
  let a : Auxiliary77.Shape := ⟨A, hA⟩
  let b : Auxiliary77.Shape := ⟨B, hB⟩
  let m (z : Site) := ∑ x ∈ Auxiliary77.attachCandidates L A, ∑ y ∈ Auxiliary77.attachCandidates L B,
    attachWeight L A x * (twoPoint L β (y + z - x)).toReal * attachWeight L B y
  have hs (x y : Site) := ((Auxiliary77.sum_shift_tau hβ y x).mul_left
    (attachWeight L A x)).mul_right (attachWeight L B y)
  have hm : (∑' z, m z) = chiReal L β * A.card * B.card := by
    have hA' : ∑ x ∈ Auxiliary77.attachCandidates L A, attachWeight L A x = (A.card : ℝ) :=
      Auxiliary77.attach_total hL a
    have hB' : ∑ y ∈ Auxiliary77.attachCandidates L B, attachWeight L B y = (B.card : ℝ) :=
      Auxiliary77.attach_total hL b
    unfold m
    rw [Summable.tsum_finsetSum (fun x _ => summable_sum fun y _ => (hs x y).summable)]
    simp_rw [Summable.tsum_finsetSum (fun y _ => (hs _ y).summable), (hs _ _).tsum_eq]
    simp_rw [← Finset.mul_sum, hB']
    rw [← Finset.sum_mul, ← Finset.sum_mul, hA']
    ring
  rw [← hm, ENNReal.ofReal_tsum_of_nonneg
    (fun z => Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ =>
      mul_nonneg (mul_nonneg (Auxiliary257.attachWeight_nonneg ..) ENNReal.toReal_nonneg)
        (Auxiliary257.attachWeight_nonneg ..))
    (summable_sum fun x _ => summable_sum fun y _ => (hs x y).summable)]
  refine tsum_le_tsum fun z => ?_
  rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    kernel_real L β A (B.image (· + z)) hA (hB.image _)]
  apply ENNReal.ofReal_le_ofReal
  change (∑' x : Site, ∑' y : Site, attachWeight L A x *
    (twoPointOff L β (A ∪ B.image (· + z)) x y).toReal *
      attachWeight L (B.image (· + z)) y) ≤ m z
  rw [tsum_eq_sum (s := Auxiliary77.attachCandidates L A)
    (fun x hx => by simp [Auxiliary77.attachWeight_zero_of_notMem L A x hx])]
  refine Finset.sum_le_sum fun x _ => ?_
  rw [← (Equiv.addRight z).tsum_eq]
  simp only [Equiv.coe_addRight, Auxiliary276.attachWeight_image]
  rw [tsum_eq_sum (s := Auxiliary77.attachCandidates L B)
    (fun y hy => by simp [Auxiliary77.attachWeight_zero_of_notMem L B y hy])]
  exact Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (Auxiliary77.off_le ..) (Auxiliary257.attachWeight_nonneg ..))
    (Auxiliary257.attachWeight_nonneg ..)
private def shiftPair : (Finset Site × Site) ≃ (Finset Site × Site) where
  toFun p := (translate p.2 p.1, p.2)
  invFun p := ((translate p.2).symm p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

theorem sum_shift_rooted (L : ℕ) (β : ℝ≥0) (H : Finset Site → ℂ)
    (h : (∑' B : Finset Site, ∑' z : Site, rootProb L β B * ‖H (B.image (· + z))‖ₑ) < ⊤) :
    (∑' B : Finset Site, (rootProb L β B).toReal * ∑' z : Site, H (B.image (· + z))) =
      ∑' B : Finset Site, ((shapeProb L β ∅ B * B.card).toReal : ℂ) * H B := by
  let F (p : Finset Site × Site) :=
    (rootProb L β p.1).toReal * H (p.1.image (· + p.2))
  let S (p : Finset Site × Site) :=
    if p.2 ∈ p.1 then (shapeProb L β ∅ p.1).toReal * H p.1 else 0
  have hr (B : Finset Site) : rootProb L β B ≠ ⊤ := measure_ne_top _ _
  have hs : Summable F := Summable.of_eNorm (by
    rw [tsum_prod (f := fun B z => ‖F (B, z)‖ₑ)]
    simpa only [F, eNorm_mul, enorm_real _ (hr _)] using h.ne)
  have hF (p : Finset Site × Site) : S (shiftPair p) = F p := by
    rcases p with ⟨B, z⟩
    change (if z ∈ translate z B then (shapeProb L β ∅ (translate z B)).toReal *
      H (translate z B) else 0) = _
    rw [translate_apply]
    have hp := shapeProb_shift L β ∅ B z
    simp only [Finset.image_empty] at hp
    have hm : z ∈ B.image (· + z) ↔ 0 ∈ B := by
      simpa only [zero_add] using (show 0 + z ∈ B.image (· + z) ↔ 0 ∈ B by simp)
    change (if z ∈ B.image (· + z) then (shapeProb L β ∅ (B.image (· + z))).toReal *
        H (B.image (· + z)) else 0) =
      ((rootProb L β B).toReal : ℂ) * H (B.image (· + z))
    rw [rootProb, rootProb_eq]
    simp only [hm, hp]
    split_ifs <;> simp
  have ht : Summable S := shiftPair.summable_iff.mp (hs.congr fun p => (hF p).symm)
  simp_rw [← tsum_mul_left]
  rw [← hs.tsum_prod, ← tsum_congr hF, shiftPair.tsum_eq, ht.tsum_prod]
  refine tsum_congr fun B => ?_
  change (∑' z : Site, if z ∈ B then (shapeProb L β ∅ B).toReal * H B else 0) = _
  rw [tsum_eq_sum (s := B) (fun z hz => ite_eq_right hz)]
  rw [Finset.sum_congr rfl fun z hz => ite_eq_left hz, Finset.sum_const]
  simp only [nsmul_eq_mul, ENNReal.toReal_mul,
    Complex.ofReal_mul, ENNReal.toReal_natCast, Complex.ofReal_natCast]
  ring

theorem tsum_div_eq {ι : Type*} (F : ι → ℂ) (z : ℂ) :
    (∑' i, F i / z) = (∑' i, F i) / z := by simp only [div_eq_mul_inv, tsum_mul_right]

abbrev Triple := Finset Site × Finset Site × Finset Site
abbrev Boundary := Finset Site × Set Site × Set Site

def asBoundary (p : Triple) : Boundary := (p.1, p.2.1, p.2.2)

noncomputable def raw (L : ℕ) (β : ℝ≥0) (p : Triple) : ℝ≥0∞ :=
  (rootProb L β p.1 / p.1.card) * edge L β p.1 p.2.1 * edge L β p.1 p.2.2

private theorem shape_event_null {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (U : Finset Site) {C : Set Site} (hC : ¬ C.Finite) :
    percolationMeasure L β {ω | C ∈ clustersOff U ω} = 0 := by
  apply measure_eq_zero_iff_ae_notMem.mpr
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  rintro ⟨x, hx, rfl⟩
  exact hC ((hω x).subset (fun y hy => Auxiliary13.mem_cluster_of_closeAt hy))

theorem boundary_atoms {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    boundaryMeasure L β = Measure.sum fun p : Triple =>
      (raw L β p / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)) • Measure.dirac (asBoundary p) := by
  ext s hs
  rw [boundaryMeasure, Measure.sum_apply _ hs, Measure.sum_apply _ hs]
  let F (q : Boundary) := ((percolationMeasure L β
      {ω | cluster ω 0 = (q.1 : Set Site)} / q.1.card *
        (percolationMeasure L β {ω | q.2.1 ∈ clustersOff q.1 ω} *
          ((q.2.1.encard : ℝ≥0∞) * mergeRate L q.1 q.2.1)) *
        (percolationMeasure L β {ω | q.2.2 ∈ clustersOff q.1 ω} *
          ((q.2.2.encard : ℝ≥0∞) * mergeRate L q.1 q.2.2)) /
        ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)) • Measure.dirac q) s
  have hi : Function.Injective asBoundary := by
    rintro ⟨C, A, B⟩ ⟨D, E, F⟩ h
    simpa only [asBoundary, Prod.mk.injEq, Finset.coe_inj] using h
  change (∑' q, F q) = _
  rw [← tsum_subtype_eq_of_support_subset (s := Set.range asBoundary) (f := F) (by
    rintro ⟨C, A, B⟩ hm
    by_contra hh
    exact hm (by
      by_cases ha : A.Finite
      · have hb : ¬ B.Finite := fun hb => hh ⟨⟨C, ha.toFinset, hb.toFinset⟩, by simp [asBoundary]⟩
        simp [F, shape_event_null hβ C hb]
      · simp [F, shape_event_null hβ C ha]))]
  rw [← (Equiv.ofInjective asBoundary hi).tsum_eq]
  refine tsum_congr fun p => ?_
  simp [asBoundary, raw, F, rootProb, edge, shapeProb]

theorem norm_prod_le (a b : ℝ≥0∞) : a * b ≤ a ^ 2 + b ^ 2 := by
  rcases le_total a b with h | h
  · exact (mul_le_mul_left h b).trans (by rw [← sq]; exact le_add_left le_rfl)
  · exact (mul_le_mul_right h a).trans (by rw [← sq]; exact le_add_right le_rfl)

theorem root_mass_total {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' A, rootedMass L β A) = susceptibility L β := by
  simpa only [mul_one, susceptibility] using (root_mass_lintegral hβ (fun _ => 1)).symm

end Auxiliary93
end Z6

end
