module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Common.PairBracket
import Z6.Evolution.DeficitPositivityAux
import Z6.Foundations.Rerooting
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Fixed-set integrability of the second attachment moment

The fixed-set sums are controlled by the subcritical volume moments of orders one and two.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6

namespace Auxiliary910

private abbrev Site := Fin 6 → ℤ

private theorem full_moment_at (L : ℕ) (β : ℝ≥0) (k : ℕ) (x : Site) :
    (∫⁻ ω, ((cluster ω x).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) =
      volumeMoment L β k := by
  have h := lintegral_cluster_add L β 0 x (fun K => ((K.encard : ℝ≥0∞) ^ k))
  simpa only [zero_add, (add_left_injective x).encard_image, volumeMoment] using h

private theorem attachment_bound {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) (A : Finset Site) (k : ℕ) :
    attachMoment L β A k ≤ (A.card : ℝ≥0∞) * volumeMoment L β k := by
  have hoff (x : Site) : offMoment L β A k x ≤ volumeMoment L β k := by
    rw [← full_moment_at L β k x]
    apply lintegral_mono
    intro ω
    exact pow_le_pow_left' (ENat.toENNReal_le.mpr
      (Set.encard_le_encard (Auxiliary47.clusterOff_subset_cluster A ω x))) k
  unfold attachMoment
  calc
    _ ≤ ∑' x : {x : Site // x ∉ A},
        ENNReal.ofReal (attachWeight L A x) * volumeMoment L β k :=
      tsum_le_tsum fun x => mul_le_mul_right (hoff x) _
    _ ≤ ∑' x : Site, ENNReal.ofReal (attachWeight L A x) * volumeMoment L β k :=
      tsum_comp_le_tsum_of_injective
        (Subtype.val_injective (p := fun x : Site => x ∉ A))
        (fun x => ENNReal.ofReal (attachWeight L A x) * volumeMoment L β k)
    _ = _ := by rw [ENNReal.tsum_mul_right, Auxiliary243.weight_sum hL A]

private theorem real_attachment_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (k : ℕ) :
    (attachMoment L β A k).toReal ≤ (A.card : ℝ) * (volumeMoment L β k).toReal := by
  simpa only [ENNReal.toReal_mul, ENNReal.toReal_natCast] using
    ENNReal.toReal_mono (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (volumeMoment_lt_top hβ k).ne) (attachment_bound hL β A k)

private theorem deletion_loss_le_attachment {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A C : Finset Site) {k : ℕ} (hk : k ≠ 0) :
    (∑' x, ENNReal.ofReal (attachWeight L A x) *
      (offMoment L β A k x - offMoment L β (A ∪ C) k x)).toReal ≤
      (attachMoment L β A k).toReal := by
  classical
  apply ENNReal.toReal_mono (Auxiliary867.attachMoment_lt_top hβ A k).ne
  calc
    _ ≤ ∑' x, ENNReal.ofReal (attachWeight L A x) * offMoment L β A k x :=
      tsum_le_tsum fun x => mul_le_mul_right tsub_le_self _
    _ = ∑' x : Site, {y : Site | y ∉ A}.indicator
        (fun y => ENNReal.ofReal (attachWeight L A y) * offMoment L β A k y) x := by
      apply tsum_congr
      intro x
      by_cases hx : x ∈ A
      · simp [hx, offMoment_of_mem L β hx hk]
      · simp [hx]
    _ = _ := (tsum_subtype {x : Site | x ∉ A}
      (fun x => ENNReal.ofReal (attachWeight L A x) * offMoment L β A k x)).symm

-- Distribute the merger rate over its endpoint sites. The only exterior cluster
-- containing a given site is its closed-configuration cluster.
open Classical in
private theorem exterior_sum_eq_site_sum (L : ℕ) (A : Finset Site) (ω : Bond → Bool)
    (F : Set Site → ℝ≥0∞) :
    (∑' C : clustersOff A ω, mergeRate L A C * F C) =
      ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
        if cluster (closeAt A ω) x ∈ clustersOff A ω then F (cluster (closeAt A ω) x) else 0 := by
  classical
  have hrow (C : clustersOff A ω) :
      mergeRate L A C * F C =
        ∑' x : Site, C.val.indicator (fun x => ENNReal.ofReal (attachWeight L A x) * F C) x := by
    rw [← tsum_subtype]
    unfold mergeRate
    rw [tsum_comm, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro x
    rw [tsum_fintype, attachWeight,
      ENNReal.ofReal_sum_of_nonneg (fun _ _ => Bridge.interaction_nonneg L _)]
    congr 1
    exact Finset.sum_coe_sort A (fun a : Site => ENNReal.ofReal (interaction L (x - a)))
  simp_rw [hrow]
  rw [tsum_comm]
  apply tsum_congr
  intro x
  have hcluster (C : clustersOff A ω) (hx : x ∈ C.val) :
      cluster (closeAt A ω) x = C.val := by
    rcases C with ⟨C, ⟨y, _, rfl⟩⟩
    exact cluster_eq_of_mem hx
  by_cases hx : cluster (closeAt A ω) x ∈ clustersOff A ω
  · rw [ite_eq_left hx, tsum_eq_single ⟨_, hx⟩]
    · exact Set.indicator_of_mem (mem_cluster_self _ _) _
    · intro C hC
      exact Set.indicator_of_notMem (fun h => hC (Subtype.ext (hcluster C h).symm)) _
  · rw [ite_eq_right hx, mul_zero]
    have hz (C : clustersOff A ω) : x ∉ C.val := by
      intro h
      apply hx
      rw [hcluster C h]
      exact C.property
    simp only [Set.indicator_of_notMem (hz _), tsum_zero]

private theorem integrable_exterior_sum {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (f : Finset Site → ℝ)
    (k : ℕ) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ C, 0 ≤ f C)
    (hbound : ∀ C, f C ≤ M * (C.card : ℝ) ^ k) :
    Integrable (fun ω => ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C)
      (percolationMeasure L β) := by
  classical
  let μ := percolationMeasure L β
  let F := fun C : Set Site => ENNReal.ofReal (finLift f C)
  let K := fun ω x => cluster (closeAt A ω) x
  let term := fun ω x => ENNReal.ofReal (attachWeight L A x) *
    if K ω x ∈ clustersOff A ω then F (K ω x) else 0
  have hF : Measurable F := by
    apply (measurable_const (a := (0 : ℝ≥0∞))).measurable_of_countable_ne
    apply Set.Countable.ofPred_finite.mono
    intro C hC
    by_contra hfin
    change ¬ C.Finite at hfin
    exact hC (by simp [F, finLift, hfin])
  have hmK (x : Site) : Measurable (fun ω => K ω x) := measurable_clusterOff A x
  have hmeas_eq (x y : Site) : MeasurableSet {ω | K ω x = K ω y} := by
    rw [show {ω | K ω x = K ω y} =
        ⋂ z : Site, {ω | z ∈ K ω x ↔ z ∈ K ω y} by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      exact Set.ext_iff]
    exact MeasurableSet.iInter fun z =>
      ((hmK x) (measurableSet_mem z)).iff ((hmK y) (measurableSet_mem z))
  have hterm (x : Site) : Measurable (fun ω => term ω x) := by
    have he : {ω | K ω x ∈ clustersOff A ω} =
        ⋃ y : {y : Site // y ∉ A}, {ω | K ω x = K ω y} := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
      exact ⟨fun ⟨y, hy, heq⟩ => ⟨⟨y, hy⟩, heq⟩,
        fun ⟨y, heq⟩ => ⟨y, y.property, heq⟩⟩
    have hext : MeasurableSet {ω | K ω x ∈ clustersOff A ω} := by
      rw [he]
      exact MeasurableSet.iUnion fun y => hmeas_eq x y
    exact measurable_const.mul ((hF.comp (hmK x)).ite hext measurable_const)
  have hcard (C : Set Site) : F C ≤ ENNReal.ofReal M * (C.encard : ℝ≥0∞) ^ k := by
    by_cases hC : C.Finite
    · rw [hC.encard_eq_coe_toFinset_card, ENat.toENNReal_coe]
      apply (ENNReal.ofReal_le_iff_le_toReal
        (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by simp))).mpr
      simpa only [F, finLift, dite_eq_left hC, ENNReal.toReal_mul, ENNReal.toReal_ofReal hM,
        ENNReal.toReal_pow, ENNReal.toReal_natCast] using hbound hC.toFinset
    · simp [F, finLift, hC]
  have hclose (ω : Bond → Bool) : closeAt A ω ≤ ω := by
    intro e
    simp only [closeAt]
    split_ifs <;> simp
  have hmajor (x : Site) (ω : Bond → Bool) :
      term ω x ≤ (ENNReal.ofReal (attachWeight L A x) * ENNReal.ofReal M) *
        ((cluster ω x).encard : ℝ≥0∞) ^ k := by
    rw [mul_assoc]
    apply mul_le_mul_right
    split_ifs with hx
    · exact (hcard _).trans (mul_le_mul_right (pow_le_pow_left'
        (ENat.toENNReal_le.mpr (Set.encard_le_encard (cluster_mono (hclose ω) x))) k) _)
    · exact zero_le
  have hmoment :
      (∫⁻ ω, ∑' x, term ω x ∂μ) ≤
        (A.card : ℝ≥0∞) * (ENNReal.ofReal M * volumeMoment L β k) := by
    rw [lintegral_tsum fun x => (hterm x).aemeasurable]
    calc
      _ ≤ ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
          (ENNReal.ofReal M * volumeMoment L β k) := by
        apply tsum_le_tsum
        intro x
        refine (lintegral_mono (hmajor x)).trans_eq ?_
        have hm : Measurable fun ω => ((cluster ω x).encard : ℝ≥0∞) ^ k :=
          (Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster x)).pow_const k
        rw [lintegral_const_mul _ hm, full_moment_at L β k x, mul_assoc]
      _ = _ := by rw [ENNReal.tsum_mul_right, Auxiliary243.weight_sum hL A]
  have heq (ω : Bond → Bool) :
      (∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C) =
        (∑' x, term ω x).toReal := by
    rw [← exterior_sum_eq_site_sum L A ω F]
    rw [ENNReal.tsum_toReal_eq fun C : clustersOff A ω => ENNReal.mul_ne_top
      ((Auxiliary243.mergeRate_le_card hL A C).trans_lt (ENNReal.natCast_lt_top _)).ne
      ENNReal.ofReal_ne_top]
    refine tsum_congr fun C => ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal]
    by_cases hC : C.val.Finite
    · simp only [finLift, dite_eq_left hC]
      exact hf _
    · simp [finLift, hC]
  simp_rw [heq]
  apply integrable_toReal_of_lintegral_ne_top (Measurable.tsum hterm).aemeasurable
  exact (hmoment.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _)
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volumeMoment_lt_top hβ k)))).ne

end Auxiliary910

/-- The five integrability and finiteness facts below criticality, from the moment bounds below
criticality. -/
theorem second_attachment_fixed_set_integrability {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let Site := Fin 6 → ℤ
    let μ := percolationMeasure L β
    let S := fun (b : ℝ≥0) (m : ℕ) (A : Finset Site) => (attachMoment L b A m).toReal
    let ℓ := fun (m : ℕ) (A C : Finset Site) =>
      (∑' x, ENNReal.ofReal (attachWeight L A x) *
        (offMoment L β A m x - offMoment L β (A ∪ C) m x)).toReal
    let Tint := fun (A : Finset Site) (f : Finset Site → ℝ) (ω : Bond → Bool) =>
      ∑' C : clustersOff A ω, (mergeRate L A C).toReal * finLift f C
    ∀ A : Finset Site,
      attachMoment L β A 1 < ⊤ ∧ attachMoment L β A 2 < ⊤ ∧
      Integrable (Tint A (S β 2)) μ ∧
      Integrable (Tint A (fun C => (C.card : ℝ) * S β 1 C)) μ ∧
      Integrable (Tint A (fun C => ℓ 2 C A + 2 * (C.card : ℝ) * ℓ 1 C A)) μ := by
  dsimp only
  intro A
  have hS (C : Finset (Fin 6 → ℤ)) (m : ℕ) :=
    Auxiliary910.real_attachment_bound hL hβ C m
  have hℓ (C : Finset (Fin 6 → ℤ)) {m : ℕ} (hm : m ≠ 0) :=
    (Auxiliary910.deletion_loss_le_attachment hβ C A hm).trans (hS C m)
  refine ⟨Auxiliary867.attachMoment_lt_top hβ A 1, Auxiliary867.attachMoment_lt_top hβ A 2, ?_, ?_, ?_⟩
  · apply Auxiliary910.integrable_exterior_sum hL hβ A _ 1 (volumeMoment L β 2).toReal ENNReal.toReal_nonneg
    · exact fun _ => ENNReal.toReal_nonneg
    · intro C
      simpa only [pow_one, mul_comm] using hS C 2
  · apply Auxiliary910.integrable_exterior_sum hL hβ A _ 2 (volumeMoment L β 1).toReal ENNReal.toReal_nonneg
    · intro C
      exact mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
    · intro C
      calc
        _ ≤ (C.card : ℝ) * ((C.card : ℝ) * (volumeMoment L β 1).toReal) :=
          mul_le_mul_of_nonneg_left (hS C 1) (Nat.cast_nonneg _)
        _ = _ := by ring
  · apply Auxiliary910.integrable_exterior_sum hL hβ A _ 2
      ((volumeMoment L β 2).toReal + 2 * (volumeMoment L β 1).toReal) (by positivity)
    · intro C
      exact add_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
    · intro C
      have hcard : (C.card : ℝ) ≤ (C.card : ℝ) ^ 2 := by
        exact_mod_cast (Nat.le_pow (by decide : 0 < 2) : C.card ≤ C.card ^ 2)
      calc
        _ ≤ (C.card : ℝ) * (volumeMoment L β 2).toReal + 2 * (C.card : ℝ) *
            ((C.card : ℝ) * (volumeMoment L β 1).toReal) :=
          add_le_add (hℓ C (by decide : 2 ≠ 0))
            (mul_le_mul_of_nonneg_left (hℓ C one_ne_zero) (by positivity))
        _ ≤ (C.card : ℝ) ^ 2 * (volumeMoment L β 2).toReal + 2 * (C.card : ℝ) *
            ((C.card : ℝ) * (volumeMoment L β 1).toReal) :=
          add_le_add (mul_le_mul_of_nonneg_right hcard ENNReal.toReal_nonneg) le_rfl
        _ = _ := by ring

end Z6
