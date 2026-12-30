module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Library
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.MarkedAttachmentMeansAux

/-!
# Weighted sums over finite shapes
Rerooting, exchange of two clusters and restoration of a deleted seed, for exponential weights,
in `ℝ≥0∞`. No use is made of any later intensity.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology Classical

namespace Z6.TwoPoint.Exit
open Auxiliary93

/-- The tilt in `ℝ≥0∞`. -/
def wE (i : Fin 6) (b : ℝ) (y : Pt) : ℝ≥0∞ := ENNReal.ofReal (expWeight i b y)

theorem expWeight_pos (i : Fin 6) (b : ℝ) (y : Pt) : 0 < expWeight i b y := Real.exp_pos _

theorem wE_ne_top (i : Fin 6) (b : ℝ) (y : Pt) : wE i b y ≠ ⊤ := ENNReal.ofReal_ne_top

theorem wE_add (i : Fin 6) (b : ℝ) (x y : Pt) : wE i b (x + y) = wE i b x * wE i b y := by
  rw [wE, wE, wE, ← ENNReal.ofReal_mul (expWeight_pos i b x).le]
  congr 1
  simp only [expWeight, ← Real.exp_add, Pi.add_apply, Int.cast_add]
  ring_nf

theorem wE_zero (i : Fin 6) (b : ℝ) : wE i b 0 = 1 := by simp [wE, expWeight]

theorem wE_neg (i : Fin 6) (b : ℝ) (y : Pt) : wE i b (-y) = wE i (-b) y := by
  simp [wE, expWeight]

theorem wE_cancel (i : Fin 6) (b : ℝ) (y : Pt) : wE i (-b) y * wE i b y = 1 := by
  rw [← wE_neg, ← wE_add, neg_add_cancel, wE_zero]

/-- Unnormalised mark. -/
def sS (i : Fin 6) (b : ℝ) (A : Finset Pt) : ℝ≥0∞ := ∑ u ∈ A, wE i b u

/-- The mark `X_±` in `ℝ≥0∞`. -/
def xS (i : Fin 6) (b : ℝ) (A : Finset Pt) : ℝ≥0∞ := sS i b A / A.card

theorem sS_ne_top (i : Fin 6) (b : ℝ) (A : Finset Pt) : sS i b A ≠ ⊤ :=
  ENNReal.sum_ne_top.2 fun _ _ => wE_ne_top i b _

theorem card_mul_xS (i : Fin 6) (b : ℝ) (A : Finset Pt) :
    (A.card : ℝ≥0∞) * xS i b A = sS i b A := by
  obtain rfl | h := A.eq_empty_or_nonempty
  · simp [sS]
  · exact ENNReal.mul_div_cancel (by simpa using h.ne_empty) (ENNReal.natCast_ne_top _)

theorem xS_ne_top (i : Fin 6) (b : ℝ) (A : Finset Pt) : xS i b A ≠ ⊤ := by
  obtain rfl | h := A.eq_empty_or_nonempty
  · simp [xS, sS]
  · exact ENNReal.div_ne_top (sS_ne_top i b A) (by simpa using h.ne_empty)

theorem sS_shift (i : Fin 6) (b : ℝ) (A : Finset Pt) (z : Pt) :
    sS i b (A.image (· + z)) = wE i b z * sS i b A := by
  rw [sS, Finset.sum_image fun _ _ _ _ h => add_right_cancel h, sS, Finset.mul_sum]
  exact Finset.sum_congr rfl fun u _ => by rw [wE_add, mul_comm]

theorem card_shift (A : Finset Pt) (z : Pt) : (A.image (· + z)).card = A.card :=
  Finset.card_image_of_injective _ (add_left_injective z)

theorem xS_shift (i : Fin 6) (b : ℝ) (A : Finset Pt) (z : Pt) :
    xS i b (A.image (· + z)) = wE i b z * xS i b A := by
  rw [xS, sS_shift, card_shift, mul_div_assoc, xS]

theorem xS_toReal (i : Fin 6) (b : ℝ) (A : Finset Pt) :
    (xS i b A).toReal = expMean i b (A : Set Pt) := by
  rw [xS, expMean, ENNReal.toReal_div, sS, ENNReal.toReal_sum fun _ _ => wE_ne_top i b _, sizeR,
    Finset.tsum_subtype' A (fun u => expWeight i b u)]
  simp [wE, ENNReal.toReal_ofReal (expWeight_pos i b _).le]

theorem sum_mem (A : Finset Pt) (f : Pt → ℝ≥0∞) :
    (∑' a, if a ∈ A then f a else 0) = ∑ a ∈ A, f a := by
  rw [tsum_eq_sum (s := A) fun a ha => ite_eq_right ha]
  exact Finset.sum_congr rfl fun a ha => ite_eq_left ha

theorem shape_shift (L : ℕ) (β : ℝ≥0) (A : Finset Pt) (z : Pt) :
    shapeProb L β ∅ (A.image (· + z)) = shapeProb L β ∅ A := by
  simpa only [Finset.image_empty] using shapeProb_shift L β ∅ A z

private def flip (p : Finset Pt × Pt) : Finset Pt × Pt := (p.1.image (· + -p.2), -p.2)

private theorem flip_invol : Function.Involutive flip := by
  rintro ⟨A, x⟩
  simp only [flip, neg_neg, Finset.image_image, Function.comp_def, add_assoc,
    neg_add_cancel, add_zero, Finset.image_id']

/-- Free the root of a covariant sum. Source: `tp:exit`, step 2. -/
theorem root_free (L : ℕ) (β : ℝ≥0) (i : Fin 6) (b : ℝ) (g : Finset Pt → ℝ≥0∞)
    (hg : ∀ A z, g (A.image (· + z)) = wE i b z * g A) :
    (∑' A, rootProb L β A * g A) =
      ∑' A, rootedMass L β A * (xS i (-b) A * (g A / A.card)) := by
  let f : Finset Pt × Pt → ℝ≥0∞ := fun p =>
    if 0 ∈ p.1 ∧ p.2 ∈ p.1 then shapeProb L β ∅ p.1 * (g p.1 / p.1.card) else 0
  have hm (A : Finset Pt) (a z : Pt) : a + z ∈ A.image (· + z) ↔ a ∈ A := by simp
  have hf (A : Finset Pt) (a : Pt) : f (flip (A, a)) =
      if 0 ∈ A ∧ a ∈ A then wE i (-b) a * (shapeProb L β ∅ A * (g A / A.card)) else 0 := by
    change (if 0 ∈ A.image (· + -a) ∧ -a ∈ A.image (· + -a) then
      shapeProb L β ∅ (A.image (· + -a)) * (g (A.image (· + -a)) / (A.image (· + -a)).card)
      else 0) = _
    simp only [show (0 : Pt) ∈ A.image (· + -a) ↔ a ∈ A by
        simpa only [add_neg_cancel] using hm A a (-a),
      show -a ∈ A.image (· + -a) ↔ 0 ∈ A by simpa only [zero_add] using hm A 0 (-a),
      shape_shift, hg, card_shift, wE_neg]
    refine if_congr and_comm ?_ rfl
    rw [mul_div_assoc]
    ring
  calc
    _ = ∑' p, f p := by
      rw [tsum_prod']
      refine tsum_congr fun A => ?_
      rw [rootProb, rootProb_eq]
      by_cases h0 : 0 ∈ A
      · have hc : (A.card : ℝ≥0∞) ≠ 0 := by simpa using Finset.ne_empty_of_mem h0
        simp only [f, h0, true_and, ite_true]
        rw [sum_mem, Finset.sum_const, nsmul_eq_mul, mul_left_comm,
          ENNReal.mul_div_cancel hc (ENNReal.natCast_ne_top _)]
      · simp [f, h0]
    _ = ∑' p, f (flip p) := (flip_invol.toPerm.tsum_eq f).symm
    _ = _ := by
      rw [tsum_prod']
      refine tsum_congr fun A => ?_
      simp_rw [hf]
      rw [rootedMass, rootProb, rootProb_eq]
      by_cases h0 : 0 ∈ A
      · simp only [h0, true_and, ite_true]
        rw [sum_mem, ← Finset.sum_mul, ← sS, ← card_mul_xS]
        ring
      · simp [h0]

/-- Exchange of the two earlier clusters. Source: `eq:tp-exchange`. -/
theorem exchange {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (i : Fin 6) (b : ℝ) (f h : Finset Pt → ℝ≥0∞)
    (hf : ∀ A z, f (A.image (· + z)) = wE i (-b) z * f A)
    (hh : ∀ A z, h (A.image (· + z)) = wE i b z * h A) :
    (∑' B, rootProb L β B * (f B * ∑' C, edge L β B C * h C)) =
      ∑' C, rootProb L β C * (h C * ∑' B, edge L β C B * f B) := by
  let H (A C : Finset Pt) :=
    shapeProb L β ∅ A * shapeProb L β A C * mergeRate L A C * (f A * h C)
  have key := reroot_pair_ennreal H (by
    intro A C z
    have hw : wE i (-b) z * f A * (wE i b z * h C) = f A * h C := by
      calc _ = (wE i (-b) z * wE i b z) * (f A * h C) := by ring
        _ = _ := by rw [wE_cancel, one_mul]
    simp only [H, shape_shift, shapeProb_shift, Finset.coe_image, mergeRate_shift,
      hf, hh, hw])
  simp_rw [← ENNReal.tsum_mul_left]
  refine Eq.trans ?_ (key.trans ?_)
  · refine tsum_congr fun A => tsum_congr fun C => ?_
    rw [rootProb, rootProb_eq]
    by_cases ha : 0 ∈ A <;> simp only [ha, ite_true, ite_false, zero_mul, H, edge]
    ring
  · refine tsum_congr fun C => tsum_congr fun A => ?_
    rw [rootProb, rootProb_eq]
    by_cases hc : 0 ∈ C <;> simp only [hc, ite_true, ite_false, zero_mul, H, edge]
    rw [pair_prob_swap hL, mergeRate_symm L (A : Set Pt) C]
    ring

/-- Probability that the cluster of `v` off `B` is `C`. -/
theorem exit_prob (L : ℕ) (β : ℝ≥0) (B C : Finset Pt) (v : Pt) :
    percolationMeasure L β (Auxiliary108.exitEvent B v C v) =
      if v ∈ C then shapeProb L β B C else 0 := by
  split_ifs with h
  · unfold shapeProb Auxiliary108.exitEvent
    congr 1
    ext ω
    simp only [Set.mem_ofPred_eq, mem_shape_event h, h, and_true]
  · convert measure_empty (μ := percolationMeasure L β)
    ext ω
    simp [Auxiliary108.exitEvent, h]

/-- Group the ends of the contact edges by their exterior cluster. -/
theorem group_ends (L : ℕ) (β : ℝ≥0) (B : Finset Pt) (φ : Finset Pt → ℝ≥0∞) :
    (∑' v, ENNReal.ofReal (attachWeight L B v) *
      ∑' C, percolationMeasure L β (Auxiliary108.exitEvent B v C v) * φ C) =
      ∑' C, shapeProb L β B C * (mergeRate L B C * φ C) := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun C => ?_
  rw [Auxiliary49.mergeRate_finite_left, tsum_subtype (C : Set Pt)
    (fun v => ENNReal.ofReal (attachWeight L B v)), ← ENNReal.tsum_mul_right,
    ← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  rw [exit_prob]
  by_cases hv : v ∈ C
  · rw [Set.indicator_of_mem (show v ∈ (C : Set Pt) from hv), ite_eq_left hv]
    ring
  · rw [Set.indicator_of_notMem (show v ∉ (C : Set Pt) from hv), ite_eq_right hv]
    simp

/-- `J_b` in `ℝ≥0∞`. -/
def jE (L : ℕ) (i : Fin 6) (b : ℝ) : ℝ≥0∞ := ∑' v, ENNReal.ofReal (interaction L v) * wE i b v

theorem jE_neg (L : ℕ) (i : Fin 6) (b : ℝ) : jE L i (-b) = jE L i b := by
  rw [jE, ← (Equiv.neg Pt).tsum_eq]
  refine tsum_congr fun v => ?_
  rw [Equiv.neg_apply, Bridge.interaction_neg, wE_neg, neg_neg]

theorem jE_eq (L : ℕ) (i : Fin 6) (b : ℝ) : jE L i b = ENNReal.ofReal (stepTilt L i b) := by
  have hs : Summable fun v => interaction L v * expWeight i b v :=
    summable_of_ne_finset_zero
      (s := Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ))) fun z hz => by
        rw [Bridge.interaction_eq_zero_of_notMem L z hz, zero_mul]
  rw [stepTilt, ENNReal.ofReal_tsum_of_nonneg
    (fun v => mul_nonneg (Bridge.interaction_nonneg L v) (expWeight_pos i b v).le) hs]
  exact tsum_congr fun v => (ENNReal.ofReal_mul (Bridge.interaction_nonneg L v)).symm

/-- One tilted step out of `C`. -/
theorem attach_tilt (L : ℕ) (i : Fin 6) (b : ℝ) (C : Finset Pt) :
    (∑' v, ENNReal.ofReal (attachWeight L C v) * wE i b v) = sS i b C * jE L i b := by
  simp_rw [attachWeight, ENNReal.ofReal_sum_of_nonneg fun _ _ => Bridge.interaction_nonneg L _,
    Finset.sum_mul]
  rw [Summable.tsum_finsetSum fun _ _ => CompleteLattice.summable, sS, Finset.sum_mul]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [jE, ← ENNReal.tsum_mul_left, ← (Equiv.addRight u).tsum_eq]
  refine tsum_congr fun v => ?_
  simp only [Equiv.coe_addRight, add_sub_cancel_right, wE_add]
  ring

/-- The tilted total `χ m` of the earlier two-point function. -/
def tE (L : ℕ) (β : ℝ≥0) (i : Fin 6) (b : ℝ) : ℝ≥0∞ := ∑' y, wE i b y * twoPoint L β y

theorem tE_neg (L : ℕ) (β : ℝ≥0) (i : Fin 6) (b : ℝ) : tE L β i (-b) = tE L β i b := by
  rw [tE, ← (Equiv.neg Pt).tsum_eq]
  refine tsum_congr fun v => ?_
  rw [Equiv.neg_apply, twoPoint_neg, wE_neg, neg_neg]

theorem conn_shift (L : ℕ) (β : ℝ≥0) (v y : Pt) :
    percolationMeasure L β {ω | y ∈ cluster ω v} = twoPoint L β (y - v) := by
  have hm : MeasurableSet {ω : Config | y ∈ cluster ω v} :=
    Bridge.measurable_cluster v (measurableSet_mem y)
  rw [twoPoint, ← (measurePreserving_shiftConfig L β v).measure_preimage hm.nullMeasurableSet]
  congr 1
  ext ω
  change y ∈ cluster (shiftConfig v ω) v ↔ y - v ∈ cluster ω 0
  have := add_mem_cluster_shiftConfig_iff v ω 0 (y - v)
  simpa only [sub_add_cancel, zero_add] using this

theorem exposed_conn (L : ℕ) (β : ℝ≥0) (A : Finset Pt) (v y : Pt) :
    (∑' B : Finset Pt, if y ∈ B then
      percolationMeasure L β (Auxiliary108.exitEvent A v B v) else 0) ≤
      percolationMeasure L β {ω | y ∈ clusterOff A ω v} := by
  let E (B : Finset Pt) : Set Config :=
    if y ∈ B then Auxiliary108.exitEvent A v B v else ∅
  have hE (B : Finset Pt) : MeasurableSet (E B) := by
    simp only [E]
    split_ifs
    · exact Auxiliary108.measurable_exitEvent A v B v
    · exact MeasurableSet.empty
  have hd : Pairwise (Function.onFun Disjoint E) := by
    intro B C hBC
    refine Set.disjoint_left.2 fun ω hB hC => hBC ?_
    simp only [E] at hB hC
    split_ifs at hB hC
    · exact Finset.coe_injective (hB.1.symm.trans hC.1)
    all_goals simp_all
  have h := measure_iUnion (μ := percolationMeasure L β) hd hE
  calc _ = ∑' B, percolationMeasure L β (E B) :=
        tsum_congr fun B => by simp only [E]; split_ifs <;> simp
    _ = _ := h.symm
    _ ≤ _ := measure_mono (Set.iUnion_subset fun B ω hω => by
        simp only [E] at hω
        split_ifs at hω with hy
        · exact (hω.1 ▸ hy : y ∈ clusterOff A ω v)
        · exact hω.elim)

/-- Restoring the deleted seed in an earlier exterior sum. -/
theorem exterior_tilt (L : ℕ) (β : ℝ≥0) (i : Fin 6) (b : ℝ) (A : Finset Pt) (v : Pt) :
    (∑' B : Finset Pt, percolationMeasure L β (Auxiliary108.exitEvent A v B v) * sS i b B) ≤
      wE i b v * tE L β i b := by
  calc _ = ∑' y, wE i b y * ∑' B : Finset Pt, if y ∈ B then
        percolationMeasure L β (Auxiliary108.exitEvent A v B v) else 0 := by
        simp_rw [← ENNReal.tsum_mul_left]
        rw [tsum_comm]
        refine tsum_congr fun B => ?_
        rw [sS, ← sum_mem, ← ENNReal.tsum_mul_left]
        exact tsum_congr fun y => by split_ifs <;> ring
    _ ≤ ∑' y, wE i b y * twoPoint L β (y - v) := by
        gcongr with y
        refine (exposed_conn L β A v y).trans (le_of_le_of_eq (measure_mono fun ω hω => ?_)
          (conn_shift L β v y))
        exact cluster_mono (fun e => by simp only [closeAt]; split_ifs <;> simp) v hω.2
    _ = _ := by
        rw [tE, ← ENNReal.tsum_mul_left, ← (Equiv.addRight v).tsum_eq]
        refine tsum_congr fun y => ?_
        simp only [Equiv.coe_addRight, add_sub_cancel_right, wE_add]
        ring

/-- The unnormalised row of `X_-`. -/
def row (L : ℕ) (β : ℝ≥0) (i : Fin 6) (b : ℝ) (C : Finset Pt) : ℝ≥0∞ :=
  ∑' B, edge L β C B * xS i b B

/-- `D_- ≤ G⁻¹ J_b m X_-` in unnormalised form. Source: `tp:exit`, step 1. -/
theorem row_le (L : ℕ) (β : ℝ≥0) (i : Fin 6) (b : ℝ) (C : Finset Pt) :
    row L β i b C ≤ sS i b C * jE L i b * tE L β i b := by
  calc _ = ∑' v, ENNReal.ofReal (attachWeight L C v) *
        ∑' B, percolationMeasure L β (Auxiliary108.exitEvent C v B v) * sS i b B := by
        rw [group_ends]
        refine tsum_congr fun B => ?_
        rw [← card_mul_xS, edge]
        ring
    _ ≤ ∑' v, ENNReal.ofReal (attachWeight L C v) * (wE i b v * tE L β i b) := by
        gcongr with v
        exact exterior_tilt L β i b C v
    _ = _ := by simp_rw [← mul_assoc]; rw [ENNReal.tsum_mul_right, attach_tilt]

/-- `E|K| X_- X_+ = χ m`. -/
theorem mass_XX {L : ℕ} {β : ℝ≥0} (hs : Subcritical L β) (i : Fin 6) (b : ℝ) :
    (∑' A, rootedMass L β A * (xS i (-b) A * xS i b A)) = tE L β i b := by
  have h := root_free L β i b (sS i b) (sS_shift i b)
  refine Eq.trans h.symm ?_
  have h2 := lintegral_comp_cluster_eq_tsum hs (fun K => ∑' y : K, wE i b y)
  calc _ = ∫⁻ ω, ∑' y : cluster ω 0, wE i b y ∂percolationMeasure L β := by
        rw [h2]
        refine tsum_congr fun A => ?_
        rw [rootProb, sS, Finset.tsum_subtype' A (fun u => wE i b u)]
    _ = ∫⁻ ω, ∑' y, wE i b y * {ω : Config | y ∈ cluster ω 0}.indicator 1 ω
          ∂percolationMeasure L β := by
        refine lintegral_congr fun ω => ?_
        rw [tsum_subtype (cluster ω 0) (wE i b)]
        refine tsum_congr fun y => ?_
        by_cases hy : y ∈ cluster ω 0 <;> simp [hy]
    _ = _ := by
        rw [lintegral_tsum fun y => ((measurable_one.indicator
          (measurableSet_mem_cluster y)).const_mul _).aemeasurable, tE]
        refine tsum_congr fun y => ?_
        rw [lintegral_const_mul _ (measurable_one.indicator (measurableSet_mem_cluster y)),
          lintegral_indicator_one (measurableSet_mem_cluster y), twoPoint]

end Z6.TwoPoint.Exit
end
