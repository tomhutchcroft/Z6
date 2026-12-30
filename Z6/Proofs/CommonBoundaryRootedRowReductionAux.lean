module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.TreeGraphBounds
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.EntryTwoRootDeficitBounds
import Z6.Proofs.MarkedPairOppositeDeletionProductBound

/-! # Rerooting the common boundary at an overlap vertex -/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal Pointwise

namespace Z6
namespace Auxiliary259

abbrev Site := Fin 6 → ℤ
private abbrev Config := Bond → Bool

noncomputable def attach (L : ℕ) (C : Finset Site) (x : Site) : ℝ≥0∞ :=
  ENNReal.ofReal (attachWeight L C x)

noncomputable def markedArm (L : ℕ) (β : ℝ≥0) (C : Finset Site) (w : Site) : ℝ≥0∞ :=
  ∑' v, attach L C v * volumeMarkedTwoPoint L β (v - w)

noncomputable def middleRow (L : ℕ) (β : ℝ≥0) (A : Finset Site) (w : Site) : ℝ≥0∞ :=
  ∑' C : Finset Site, Auxiliary93.shapeProb L β A C * mergeRate L A C *
    attach L C w * markedArm L β C w

private theorem attach_shift (L : ℕ) (C : Finset Site) (z v : Site) :
    attach L (C.image (· + z)) (v + z) = attach L C v := by
  simp only [attach, Auxiliary276.attachWeight_image]

private theorem markedArm_shift (L : ℕ) (β : ℝ≥0) (C : Finset Site) (z w : Site) :
    markedArm L β (C.image (· + z)) (w + z) = markedArm L β C w := by
  unfold markedArm
  rw [← (Equiv.addRight z).tsum_eq]
  simp only [Equiv.coe_addRight, attach_shift, add_sub_add_right_eq_sub]

private theorem merge_inter_sum (L : ℕ) (C A B : Finset Site) :
    mergeRate L C ((A : Set Site) ∩ B) =
      ∑ x ∈ A, if x ∈ B then attach L C x else 0 := by
  classical
  rw [Auxiliary49.mergeRate_finite_left]
  change (∑' x : ↥((A : Set Site) ∩ (B : Set Site)), attach L C x) = _
  rw [tsum_subtype ((A : Set Site) ∩ B) (attach L C), tsum_eq_sum (s := A)]
  · exact Finset.sum_congr rfl fun x hx => by simp [Set.indicator, hx]
  · intro x hx
    simp [Set.indicator, hx]

private theorem markedAt (L : ℕ) (β : ℝ≥0) (w v : Site) :
    (∫⁻ ω, {η : Config | v ∈ cluster η w}.indicator
      (fun η => ((cluster η w).encard : ℝ≥0∞)) ω ∂percolationMeasure L β) =
      volumeMarkedTwoPoint L β (v - w) := by
  classical
  unfold volumeMarkedTwoPoint
  rw [← lintegral_indicator (measurableSet_mem_cluster _)]
  rw [← (measurePreserving_shiftConfig L β w).lintegral_comp_emb
    (shiftConfig w).measurableEmbedding]
  refine lintegral_congr fun ω => ?_
  have he : cluster (shiftConfig w ω) w = (· + w) '' cluster ω 0 := by
    simpa only [zero_add] using cluster_shiftConfig w ω 0
  have hecard : ((· + w) '' cluster ω 0).encard = (cluster ω 0).encard :=
    (add_left_injective w).encard_image _
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, he]
  rw [hecard]
  simp only [Set.image_add_right, Set.mem_preimage, sub_eq_add_neg]

private theorem exterior_marked_le (L : ℕ) (β : ℝ≥0) (C : Finset Site) (w : Site) :
    (∑' B : Finset Site,
      Auxiliary93.shapeProb L β C B * (if w ∈ B then (B.card : ℝ≥0∞) * mergeRate L C B else 0)) ≤
      markedArm L β C w := by
  classical
  let E (v : Site) : Set Config := {ω | v ∈ cluster ω w}
  have hmeas (v : Site) : MeasurableSet (E v) := Auxiliary474.measurableSet_mem_cluster_at w v
  have henc : Measurable fun ω : Config => ((cluster ω w).encard : ℝ≥0∞) :=
    Auxiliary474.measurable_encard_at w
  let g (v : Site) (ω : Config) := attach L C v * (E v).indicator
    (fun η => ((cluster η w).encard : ℝ≥0∞)) ω
  rw [← Auxiliary93.shape_lintegral]
  calc
    _ ≤ ∫⁻ ω, ∑' v, g v ω ∂percolationMeasure L β := by
      apply lintegral_mono
      intro ω
      dsimp only
      by_cases h : w ∈ C
      · have hz (B : Finset Site) (hB : (B : Set Site) ∈ clustersOff C ω) : w ∉ B := by
          intro hw
          have he := (Auxiliary93.mem_shape_event hw).1 hB
          rw [clusterOff_of_mem h] at he
          exact Set.notMem_empty w (he.symm ▸ (show w ∈ (B : Set Site) from hw))
        have hs (B : Finset Site) : (if (B : Set Site) ∈ clustersOff C ω then
            if w ∈ B then (B.card : ℝ≥0∞) * mergeRate L C B else 0 else 0) = 0 := by
          split_ifs with hB hw
          · exact (hz B hB hw).elim
          · rfl
          · rfl
        simp only [hs, tsum_zero, zero_le]
      · by_cases hf : (clusterOff C ω w).Finite
        · let B := hf.toFinset
          have hB : (B : Set Site) = clusterOff C ω w := hf.coe_toFinset
          have hw : w ∈ B := by
            rw [← Finset.mem_coe, hB, clusterOff_of_notMem h]
            exact mem_cluster_self _ _
          rw [tsum_eq_single B]
          · rw [ite_eq_left ((Auxiliary93.mem_shape_event hw).2 hB.symm), ite_eq_left hw,
              Auxiliary49.mergeRate_finite_left]
            change (B.card : ℝ≥0∞) * (∑' v : (B : Set Site), attach L C v) ≤ _
            rw [← ENNReal.tsum_mul_left, tsum_subtype (B : Set Site) (fun v => (B.card : ℝ≥0∞) * attach L C v)]
            refine tsum_le_tsum fun v => ?_
            by_cases hv : v ∈ (B : Set Site)
            · have hsub : clusterOff C ω w ⊆ cluster ω w := fun _ hmem =>
                Auxiliary13.mem_cluster_of_closeAt hmem.2
              have he : ω ∈ E v := hsub (hB ▸ hv)
              dsimp only [g]
              rw [Set.indicator_of_mem hv, Set.indicator_of_mem he, mul_comm]
              refine mul_le_mul_right ?_ _
              rw [← ENat.toENNReal_coe, ← Set.encard_coe_eq_coe_finsetCard, hB]
              exact ENat.toENNReal_mono (Set.encard_mono hsub)
            · simp [Set.indicator_of_notMem hv]
          · intro D hD
            by_cases hd : (D : Set Site) ∈ clustersOff C ω ∧ w ∈ D
            · exact (hD (Finset.coe_injective (((Auxiliary93.mem_shape_event hd.2).1 hd.1).symm.trans hB.symm))).elim
            · by_cases hD' : (D : Set Site) ∈ clustersOff C ω
              · have hw : w ∉ D := fun hw => hd ⟨hD', hw⟩
                simp [hD', hw]
              · simp [hD']
        · have hs (B : Finset Site) : (if (B : Set Site) ∈ clustersOff C ω then
              if w ∈ B then (B.card : ℝ≥0∞) * mergeRate L C B else 0 else 0) = 0 := by
            by_cases hb : (B : Set Site) ∈ clustersOff C ω
            · have hw : w ∉ B := fun hw =>
                hf (((Auxiliary93.mem_shape_event hw).1 hb).symm ▸ B.finite_toSet)
              simp [hb, hw]
            · simp [hb]
          simp only [hs, tsum_zero, zero_le]
    _ = _ := by
      rw [lintegral_tsum fun v => ((henc.indicator (hmeas v)).const_mul _).aemeasurable]
      refine tsum_congr fun v => ?_
      change (∫⁻ ω, attach L C v * (E v).indicator _ ω ∂percolationMeasure L β) = _
      rw [lintegral_const_mul _ (henc.indicator (hmeas v))]
      exact congrArg (attach L C v * ·) (markedAt L β w v)

private theorem exterior_overlap_le (L : ℕ) (β : ℝ≥0) (C A : Finset Site) :
    (∑' B : Finset Site, Auxiliary93.edge L β C B * mergeRate L C ((A : Set Site) ∩ B)) ≤
      ∑ w ∈ A, attach L C w * markedArm L β C w := by
  classical
  simp_rw [merge_inter_sum, Finset.mul_sum]
  rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
  refine Finset.sum_le_sum fun w _ => ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_right (exterior_marked_le L β C w) _)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun B => ?_
  by_cases hw : w ∈ B <;> simp only [hw, ite_true, ite_false, mul_zero, Auxiliary93.edge]
  ac_rfl

private theorem overlapFactor_le_rate (L : ℕ) (β : ℝ≥0) (q : Auxiliary93.Boundary) :
    overlapFactor L β q ≤ (β : ℝ≥0∞) * mergeRate L q.1 (q.2.1 ∩ q.2.2) := by
  unfold overlapFactor
  let W := mergeRate L q.1 (q.2.1 ∩ q.2.2)
  have hW : W ≠ ⊤ := (Auxiliary57.mergeRate_lt_top L q.1 _).ne
  calc
    _ ≤ ENNReal.ofReal ((β : ℝ) * W.toReal) :=
      ENNReal.ofReal_le_ofReal (by linarith [Real.add_one_le_exp (-((β : ℝ) * W.toReal))])
    _ = _ := by rw [ENNReal.ofReal_mul β.coe_nonneg, ENNReal.ofReal_coe_nnreal,
      ENNReal.ofReal_toReal hW]

/-- Expand the overlap and move the root from the middle cluster to the tested cluster. -/
theorem boundary_test_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Set Site → ℝ≥0∞)
    (hf : ∀ (A : Set Site) (z : Site), f (z +ᵥ A) = f A) :
    volumeBiased L β (fun A => boundaryOverlapWeight L β A * f A) ≤
      ((β : ℝ≥0∞) * susceptibility L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)) *
        ∫⁻ p, f p.1 * finLift (fun A => middleRow L β A p.2) p.1 ∂rootedLaw L β := by
  classical
  let Z := ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
  let s (C A : Finset Site) := ∑ w ∈ A, attach L C w * markedArm L β C w
  have hs (C A : Finset Site) (z : Site) :
      s (C.image (· + z)) (A.image (· + z)) = s C A := by
    unfold s
    rw [Finset.sum_image (fun a _ b _ h => add_right_cancel h)]
    exact Finset.sum_congr rfl fun w _ => by rw [attach_shift, markedArm_shift]
  let F (C A : Finset Site) := Auxiliary93.shapeProb L β ∅ C / C.card *
    (Auxiliary93.shapeProb L β C A * mergeRate L C A) * s C A * f A
  have hreroot := Auxiliary93.reroot_pair_ennreal F (by
    intro C A z
    have hC := Auxiliary93.shapeProb_shift L β ∅ C z
    simp only [Finset.image_empty] at hC
    have hA : (↑(A.image (· + z)) : Set Site) = z +ᵥ (A : Set Site) := by
      ext x
      simp only [Finset.coe_image, Set.mem_image, Set.mem_vadd_set, vadd_eq_add, add_comm z]
    simp only [F, hC, Auxiliary93.shapeProb_shift, Finset.card_image_of_injective _ (add_left_injective z), hs]
    rw [hA, hf, ← hA]
    rw [Finset.coe_image, Finset.coe_image, Auxiliary45.mergeRate_shift])
  have hl (C A : Finset Site) :
      (if 0 ∈ C then (A.card : ℝ≥0∞) * F C A else 0) =
        Auxiliary93.rootProb L β C / C.card * Auxiliary93.edge L β C A * s C A * f A := by
    rw [Auxiliary93.rootProb, Auxiliary93.rootProb_eq]
    by_cases hC : 0 ∈ C <;> simp only [hC, ite_true, ite_false, ENNReal.zero_div, zero_mul, F, Auxiliary93.edge]
    ac_rfl
  have hr (C A : Finset Site) :
      (if 0 ∈ A then (C.card : ℝ≥0∞) * F C A else 0) =
        Auxiliary93.rootProb L β A * (Auxiliary93.shapeProb L β A C * mergeRate L A C) * s C A * f A := by
    rw [Auxiliary93.rootProb, Auxiliary93.rootProb_eq]
    by_cases hA : 0 ∈ A <;> simp only [hA, ite_true, ite_false, zero_mul]
    obtain rfl | hC := C.eq_empty_or_nonempty
    · simp [F]
    have hc : (C.card : ℝ≥0∞) ≠ 0 := by exact_mod_cast hC.card_ne_zero
    calc
      _ = (Auxiliary93.shapeProb L β ∅ C / C.card * C.card) *
          Auxiliary93.shapeProb L β C A * mergeRate L C A * s C A * f A := by unfold F; ac_rfl
      _ = _ := by rw [ENNReal.div_mul_cancel hc (ENNReal.natCast_ne_top _),
        ← Auxiliary93.pair_prob_swap hL β A C, Auxiliary45.mergeRate_symm L (C : Set Site) A]; ac_rfl
  simp_rw [hl, hr] at hreroot
  have hχ : susceptibility L β ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  rw [volumeBiased_boundaryOverlapWeight_mul hβ f hf, Auxiliary93.boundary_atoms hβ,
    lintegral_sum_measure]
  simp only [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
  calc
    _ ≤ ((β : ℝ≥0∞) / Z) * ∑' p : Auxiliary93.Triple, Auxiliary93.raw L β p *
        mergeRate L p.1 ((p.2.1 : Set Site) ∩ p.2.2) * f p.2.1 := by
      rw [← ENNReal.tsum_mul_left]
      refine tsum_le_tsum fun p => ?_
      calc
        _ ≤ (Auxiliary93.raw L β p / Z) * (f p.2.1 *
            ((β : ℝ≥0∞) * mergeRate L p.1 ((p.2.1 : Set Site) ∩ p.2.2))) :=
          mul_le_mul_right (mul_le_mul_right (overlapFactor_le_rate L β (Auxiliary93.asBoundary p)) _) _
        _ = _ := by rw [div_eq_mul_inv, div_eq_mul_inv]; ac_rfl
    _ ≤ ((β : ℝ≥0∞) / Z) * ∑' C : Finset Site, ∑' A : Finset Site,
        Auxiliary93.rootProb L β C / C.card * Auxiliary93.edge L β C A * s C A * f A := by
      apply mul_le_mul_right
      rw [tsum_prod']
      refine tsum_le_tsum fun C => ?_
      rw [tsum_prod']
      refine tsum_le_tsum fun A => ?_
      simp only [Auxiliary93.raw]
      have he := mul_le_mul_left
        (mul_le_mul_right (exterior_overlap_le L β C A) (Auxiliary93.rootProb L β C / C.card * Auxiliary93.edge L β C A)) (f A)
      refine (le_of_eq ?_).trans he
      simp only [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun B => by ac_rfl
    _ = _ := by
      rw [hreroot, lintegral_rootedLaw]
      have hc (S : ℝ≥0∞) : ((β : ℝ≥0∞) * susceptibility L β / Z) *
          (S / susceptibility L β) = ((β : ℝ≥0∞) / Z) * S := by
        simp only [div_eq_mul_inv]
        calc
          _ = (susceptibility L β * (susceptibility L β)⁻¹) *
              ((β : ℝ≥0∞) * Z⁻¹ * S) := by ac_rfl
          _ = _ := by rw [ENNReal.mul_inv_cancel hχ (susceptibility_lt_top hβ).ne, one_mul]
      rw [hc]
      congr 1
      refine tsum_congr fun A => ?_
      simp only [finLift_coe]
      have hw : (∑' w : (A : Set Site), f A * middleRow L β A w) =
          ∑ w ∈ A, f A * middleRow L β A w := by
        rw [tsum_fintype]
        exact Finset.sum_finset_coe (fun w => f A * middleRow L β A w) A
      rw [hw]
      calc
        _ = ∑' C, ∑ w ∈ A, Auxiliary93.rootProb L β A * f A *
            (Auxiliary93.shapeProb L β A C * mergeRate L A C * attach L C w * markedArm L β C w) := by
          refine tsum_congr fun C => ?_
          dsimp only [s]
          rw [Finset.mul_sum, Finset.sum_mul]
          exact Finset.sum_congr rfl fun w _ => by ac_rfl
        _ = _ := by
          rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable), Finset.mul_sum]
          refine Finset.sum_congr rfl fun w _ => ?_
          rw [middleRow, ← mul_assoc, ENNReal.tsum_mul_left]
          rfl

end Auxiliary259
end Z6

end
