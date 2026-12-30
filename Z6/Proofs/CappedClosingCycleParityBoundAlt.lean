module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.PathDeficitsLeClosingCycleAux
import Z6.Proofs.CappedClosingCycleParityBoundAux

/-! # Capped closing-cycle weights -/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators RealInnerProductSpace

namespace Z6

open Auxiliary576

namespace Auxiliary2991.CappedClosingCycleParityBound

private theorem volume_eq (L : ℕ) (β : ℝ≥0) (A : Shape) :
    normalizedVolume L β A = (A.card : ℝ) / zetaReal L β := by
  simp [normalizedVolume, Set.encard_coe_eq_coe_finsetCard]
private theorem zeta_pos {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < zetaReal L β :=
  zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
private theorem volume_mono {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    Monotone (fun A : Shape => normalizedVolume L β A) := by
  intro A B h
  simp only [volume_eq]
  exact div_le_div_of_nonneg_right (by exact_mod_cast Finset.card_le_card h) (zeta_pos hb).le
private theorem volume_nonneg (L : ℕ) (β : ℝ≥0) (A : Shape) :
    0 ≤ normalizedVolume L β A := by
  unfold normalizedVolume zetaReal chiReal
  positivity
private theorem xiSq_nonneg (L : ℕ) (β : ℝ≥0) : 0 ≤ xiSqReal L β := by
  unfold xiSqReal chiReal
  positivity
private theorem volume_sq_spread (L : ℕ) (β : ℝ≥0) (A : Shape) :
    normalizedVolume L β A ^ 2 * shapeSpread L β A =
      (∑ x ∈ A, ∑ y ∈ A, ‖latticeEuclid (x - y)‖ ^ 2) /
        (zetaReal L β ^ 2 * xiSqReal L β) := by
  rw [volume_eq, shapeSpread]
  by_cases hA : A.card = 0
  · simp [Finset.card_eq_zero.mp hA]
  · have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA
    rw [div_pow, div_mul_div_comm, mul_comm (zetaReal L β ^ 2), mul_assoc,
      mul_div_mul_left _ _ (pow_ne_zero 2 hn), mul_comm (xiSqReal L β)]
private theorem phi_mono {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (Φ : Shape → ℝ)
    (hΦ : Φ ∈ ({(fun A : Shape => normalizedVolume L β A ^ 2), (fun A : Shape => normalizedVolume L β A ^ 3),
      (fun A : Shape => normalizedVolume L β A ^ 2 * shapeSpread L β A)} : Set (Shape → ℝ))) :
    Monotone Φ := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hΦ
  rcases hΦ with rfl | rfl | rfl
  · exact fun A B h => pow_le_pow_left₀ (volume_nonneg L β A) (volume_mono hb h) 2
  · exact fun A B h => pow_le_pow_left₀ (volume_nonneg L β A) (volume_mono hb h) 3
  · intro A B h
    simp only [volume_sq_spread]
    refine div_le_div_of_nonneg_right ?_ (mul_nonneg (sq_nonneg _) (xiSq_nonneg L β))
    refine (Finset.sum_le_sum fun _ _ =>
      Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => sq_nonneg _)).trans ?_
    exact Finset.sum_le_sum_of_subset_of_nonneg h (fun _ _ _ => by positivity)
private theorem root_spread (L : ℕ) (β : ℝ≥0) (A : Shape) :
    normalizedVolume L β A ^ 2 * shapeSpread L β A / A.card =
      2 * clusterInertia A / (zetaReal L β ^ 2 * xiSqReal L β) := by
  rw [volume_sq_spread, pair_energy]
  rcases A.eq_empty_or_nonempty with rfl | ha
  · simp [clusterInertia]
  have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast ha.card_ne_zero
  rw [div_div, mul_comm _ (A.card : ℝ), mul_div_mul_left _ _ hn]
private theorem root_phi_mono (L : ℕ) (β : ℝ≥0)
    (Φ : Shape → ℝ)
    (hΦ : Φ ∈ ({(fun A : Shape => normalizedVolume L β A ^ 2),
      (fun A : Shape => normalizedVolume L β A ^ 3),
      (fun A : Shape => normalizedVolume L β A ^ 2 * shapeSpread L β A)} : Set (Shape → ℝ))) :
    Monotone (fun A => Φ A / A.card) := by
  have hp (n : ℕ) (A : Shape) :
      normalizedVolume L β A ^ (n + 2) / (A.card : ℝ) =
        (A.card : ℝ) ^ (n + 1) / zetaReal L β ^ (n + 2) := by
    rw [volume_eq, div_pow, div_div, pow_succ, mul_comm _ (A.card : ℝ)]
    rcases A.eq_empty_or_nonempty with rfl | ha
    · simp
    · have hn : (A.card : ℝ) ≠ 0 := by exact_mod_cast ha.card_ne_zero
      rw [mul_comm _ (A.card : ℝ), mul_div_mul_left _ _ hn]
  have hm (n : ℕ) : Monotone (fun A : Shape => normalizedVolume L β A ^ (n + 2) / A.card) := by
    intro A B h
    simp only [hp]
    refine div_le_div_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ _) ?_
    · exact_mod_cast Finset.card_le_card h
    · unfold zetaReal chiReal
      positivity
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hΦ
  rcases hΦ with rfl | rfl | rfl
  · exact hm 0
  · exact hm 1
  · intro A B h
    simp only [root_spread]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left (inertia_mono h) (by norm_num))
      (mul_nonneg (sq_nonneg _) (xiSq_nonneg L β))

section Exposure

variable {m : ℕ} [NeZero m]
private abbrev cycle (m : ℕ) := ContactGraph.cycle m
private abbrev Index (m : ℕ) := Fin (cycle m).n
private abbrev Tuple (m : ℕ) := Index m → Shape
private abbrev Contacts (m : ℕ) := Index m → Site × Site
private abbrev root : Index m := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
private abbrev marks (m : ℕ) [NeZero m] : Index m → ℕ := markVector [root, root]
private abbrev Odd (i : Index m) : Prop := (cycle m).odd i = true
private theorem markProduct (A : Tuple m) :
    (∏ i, ((A i).card : ℝ≥0∞) ^ marks m i) = ((A root).card : ℝ≥0∞) ^ 2 := by
  rw [Finset.prod_eq_single (root : Index m)]
  · simp [marks, markVector]
  · intro i _ hi
    have he : marks m i = 0 := List.count_eq_zero.mpr (by
      change i ∉ [root, root]
      simpa only [List.mem_cons, List.mem_nil_iff, or_false, or_self] using hi)
    rw [he, pow_zero]
  · simp
private theorem unit_eq (L : ℕ) (β : ℝ≥0) :
    exposureUnit L β (cycle m) (marks m) = cycleUnitU L β (2*m) := by
  unfold exposureUnit
  change (if (cycle m).cyclic then cycleUnitU L β (2 * m) else cycleUnitT L β (2 * m)) *
    zetaReal L β ^ (((∑ i, markVector [root, root] i : ℕ) : ℤ) - 2) = _
  rw [sum_markVector]
  simp [ContactGraph.cycle]
private noncomputable def coefficient (f : Tuple m → ℝ≥0∞) (A : Tuple m) : ℝ≥0∞ :=
  if (0 : Site) ∈ A root then ((A root).card : ℝ≥0∞) ^ 2 * f A / (A root).card else 0
private noncomputable def contactWeight (L : ℕ) (s : Tuple m → ℝ≥0∞) (ℓ : Contacts m)
    (A : Tuple m) : ℝ≥0∞ :=
  (∏ j, if (ℓ j).1 ∈ A j ∧ (ℓ j).2 ∈ A (finRotate (2*m) j) then
    ENNReal.ofReal (interaction L ((ℓ j).2 - (ℓ j).1)) else 0) * s A
omit [NeZero m] in
private theorem contact_mono (L : ℕ) {s : Tuple m → ℝ≥0∞}
    (hs : Monotone s) (ℓ : Contacts m) : Monotone (contactWeight L s ℓ) := by
  intro A B h
  apply mul_le_mul' _ (hs h)
  refine Finset.prod_le_prod fun j _ => ?_
  split_ifs with ha hb hb
  · rfl
  · exact (hb ⟨h j ha.1, h _ ha.2⟩).elim
  · exact zero_le
  · rfl
omit [NeZero m] in
private theorem contact_root (L : ℕ) (s : Tuple m → ℝ≥0∞) (ℓ : Contacts m)
    (A : Tuple m) (hA : contactWeight L s ℓ A ≠ 0) (i : Index m) : (ℓ i).1 ∈ A i := by
  by_contra hi
  apply hA
  unfold contactWeight
  rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), zero_mul]
omit [NeZero m] in
private theorem contact_sum (L : ℕ) (A : Tuple m) (s : Tuple m → ℝ≥0∞) :
    (∑' ℓ, contactWeight L s ℓ A) = cycleWeight L (fun i => (A i : Set Site)) * s A := by
  have h := Auxiliary164.label_identity L (cycle m) (fun _ => 0) (fun _ _ => false) A (fun _ => 1)
  simp only [labelledWeight, Finset.univ_eq_empty, Finset.prod_empty, Finset.prod_const_one,
    mul_one, tsum_fintype, Fintype.sum_unique, pow_zero] at h
  simp only [contactWeight, ENNReal.tsum_mul_right]
  exact congrArg (· * s A) h
private noncomputable abbrev raw (L : ℕ) (β : ℝ≥0) (law : Law (Index m))
    (η : Sample (Index m) → Tuple m → Index m → Config)
    (f : Tuple m → ℝ≥0∞) : ℝ≥0∞ :=
  exposureSum L β (cycle m) root law η (marks m) (fun _ A _ _ => f A)
private theorem raw_eq (L : ℕ) (β : ℝ≥0) (law : Law (Index m))
    (hlaw : ∀ A, MeasurableSet {ω | law ω A}) (η) (f : Tuple m → ℝ≥0∞) :
    raw L β law η f =
      atomSum L β law (fun A => cycleWeight L (fun i => (A i : Set Site)) * coefficient f A) := by
  unfold raw exposureSum atomSum
  have h (A : Tuple m) (ω : Sample (Index m)) :
      (if law ω A ∧ (0 : Site) ∈ A root then
        labelledWeight L (cycle m) (marks m) (fun _ B _ _ => f B) (η ω A) A /
          ((A root).card : ℝ≥0∞) else 0) =
        {ω | law ω A}.indicator
          (fun _ => cycleWeight L (fun i => (A i : Set Site)) * coefficient f A) ω := by
    by_cases h' : law ω A
    · simp only [h', true_and, Set.indicator_of_mem (show ω ∈ {ω | law ω A} from h'),
        coefficient, Auxiliary164.label_identity, markProduct]
      have hc : (∏ e, mergeRate L (A ((cycle m).ends e).1) (A ((cycle m).ends e).2)) =
          cycleWeight L (fun i => (A i : Set Site)) := rfl
      rw [hc]
      split_ifs <;> simp [mul_assoc, div_eq_mul_inv]
    · simp [h']
  simp_rw [h]
  rw [lintegral_tsum fun A => (measurable_const.indicator (hlaw A)).aemeasurable]
  refine tsum_congr fun A => ?_
  rw [lintegral_indicator_const (hlaw A), mul_comm]
private theorem raw_labels (L : ℕ) (β : ℝ≥0) (law : Law (Index m))
    (hlaw : ∀ A, MeasurableSet {ω | law ω A}) (η) (f : Tuple m → ℝ≥0∞) :
    raw L β law η f = ∑' ℓ, atomSum L β law (contactWeight L (coefficient f) ℓ) := by
  rw [raw_eq L β law hlaw]
  unfold atomSum
  rw [tsum_comm]
  refine tsum_congr fun A => ?_
  rw [ENNReal.tsum_mul_left, contact_sum]
private theorem raw_split (L : ℕ) (β : ℝ≥0) (law : Law (Index m))
    (hlaw : ∀ A, MeasurableSet {ω | law ω A}) (η) (f t s : Tuple m → ℝ≥0∞)
    (h : ∀ A, t A + s A = 1) :
    raw L β law η f =
      raw L β law η (fun A => f A * t A) + raw L β law η (fun A => f A * s A) := by
  simp only [raw_eq L β law hlaw]
  unfold atomSum
  rw [← tsum_add]
  refine tsum_congr fun A => ?_
  simp only [coefficient]
  split_ifs
  · have hf : f A = f A * t A + f A * s A := by rw [← mul_add, h, mul_one]
    nth_rw 1 [hf]
    simp only [div_eq_mul_inv, mul_add, add_mul]
  · simp
private theorem raw_scale (L : ℕ) (β : ℝ≥0) (law : Law (Index m))
    (hlaw : ∀ A, MeasurableSet {ω | law ω A}) (η) (f : Tuple m → ℝ≥0∞) (b : ℝ≥0∞) :
    raw L β law η (fun A => b * f A) = b * raw L β law η f := by
  simp only [raw_eq L β law hlaw]
  unfold atomSum
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun A => ?_
  simp only [coefficient]
  split_ifs
  · simp only [div_eq_mul_inv]; ac_rfl
  · simp
private theorem raw_le_scaled {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (law : Law (Index m))
    (hlaw : ∀ A, MeasurableSet {ω | law ω A}) (η) (f t : Tuple m → ℝ≥0∞)
    (b : ℝ) (hb : 0 ≤ b) (hft : ∀ A, f A ≤ ENNReal.ofReal b * t A)
    (hfin : raw L β law η t < ⊤) :
    raw L β law η f < ⊤ ∧
      (raw L β law η f).toReal / exposureUnit L β (cycle m) (marks m) ≤
        b * ((raw L β law η t).toReal / exposureUnit L β (cycle m) (marks m)) := by
  have hle := Auxiliary164.exposure_mono L β (cycle m) root law η (marks m)
    (fun _ A _ _ => f A) (fun _ A _ _ => ENNReal.ofReal b * t A) (fun _ A _ _ => hft A)
  change raw L β law η f ≤ raw L β law η (fun A => ENNReal.ofReal b * t A) at hle
  rw [raw_scale L β law hlaw] at hle
  have htop : ENNReal.ofReal b * raw L β law η t < ⊤ :=
    ENNReal.mul_lt_top ENNReal.ofReal_lt_top hfin
  refine ⟨hle.trans_lt htop, ?_⟩
  have hreal := ENNReal.toReal_mono htop.ne hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hb] at hreal
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right hreal (Auxiliary164.exposureUnit_nonneg hβ _ _)
private theorem genuine_finite {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    raw (m := m) L β genuineLaw (fun ω _ _ => ω none) (fun _ => 1) < ⊤ := by
  apply Auxiliary164.raw_finite hb _ _ _ (Auxiliary164.conn_of_hg _ (.inl ⟨m, rfl⟩)) _ _ .univ
  exact fun _ _ h => ⟨fun j _ => h.1 j, fun j hj => (hj (Finset.mem_univ j)).elim⟩
private theorem separate_finite {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    raw (m := m) L β (separateLaw (fun _ _ => ∅)) (fun ω _ i => ω (some i)) (fun _ => 1) < ⊤ := by
  apply Auxiliary164.raw_finite hb _ _ _ (Auxiliary164.conn_of_hg _ (.inl ⟨m, rfl⟩)) _ _ ∅
  intro ω A h
  refine ⟨fun i hi => (Finset.notMem_empty i hi).elim, fun i _ => ?_⟩
  simpa only [Finset.biUnion_empty] using h i
private theorem coefficient_cap {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (cap : Shape → ℝ) (t : Tuple m → ℝ≥0∞) (A : Tuple m) :
    coefficient (fun B => t B * ENNReal.ofReal
      (cap (B root) / normalizedVolume L β (B root) ^ 2)) A =
      if (0 : Site) ∈ A root then ENNReal.ofReal (zetaReal L β ^ 2) *
        ENNReal.ofReal (cap (A root) / (A root).card) * t A else 0 := by
  unfold coefficient
  split_ifs with ha
  · have hc : 0 < ((A root).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0, ha⟩
    have hz := zeta_pos hb
    have hco : ENNReal.ofReal ((A root).card : ℝ) = ((A root).card : ℝ≥0∞) := by simp
    have he :
        ((A root).card : ℝ) ^ 2 * (cap (A root) / normalizedVolume L β (A root) ^ 2) /
          ((A root).card : ℝ) = zetaReal L β ^ 2 * (cap (A root) / (A root).card) := by
      rw [volume_eq]
      field_simp
    apply_fun ENNReal.ofReal at he
    rw [ENNReal.ofReal_div_of_pos hc, ENNReal.ofReal_mul (sq_nonneg _),
      ENNReal.ofReal_pow hc.le, hco, ENNReal.ofReal_mul (sq_nonneg _)] at he
    rw [← he]
    simp only [div_eq_mul_inv]
    ac_rfl
  · rfl
private theorem coefficient_mono {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (cap : Shape → ℝ) (hcap : Monotone (fun A => cap A / (A.card : ℝ)))
    (t : Tuple m → ℝ≥0∞) (ht : Monotone t) :
    Monotone (coefficient (fun B => t B * ENNReal.ofReal (cap (B root) /
      normalizedVolume L β (B root) ^ 2))) := by
  intro A B h
  simp only [coefficient_cap hb]
  split_ifs with ha hb' hb'
  · exact mul_le_mul' (mul_le_mul_right (ENNReal.ofReal_le_ofReal (hcap (h root))) _) (ht h)
  · exact (hb' (h root ha)).elim
  · exact zero_le
  · rfl
omit [NeZero m] in
private theorem cutoff_mono {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) :
    Monotone (cutoffWeight L β (cycle m) γ) := by
  intro A B h
  unfold cutoffWeight
  refine Finset.prod_le_prod fun i _ => ?_
  split_ifs with hA hB hB
  · rfl
  · exact (hB (hA.trans (volume_mono hb (h i)))).elim
  · simp
  · rfl
omit [NeZero m] in
private theorem oddUnion_eq (A : Tuple m) :
    (letI : DecidablePred (@Odd m) := fun _ => Classical.propDecidable _
     unionShapes (fun i : Subtype (@Odd m) => A i.val)) = (cycle m).oddUnion A := by
  ext x
  rw [ContactGraph.oddUnion, Finset.mem_biUnion, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and, Subtype.exists, Finset.mem_filter, Odd, exists_prop]
omit [NeZero m] in
private theorem evenUnion_eq (A : Tuple m) :
    unionShapes (fun i : {i : Index m // ¬ Odd i} => A i.val) = (cycle m).evenUnion A := by
  ext x
  rw [ContactGraph.evenUnion, Finset.mem_biUnion, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and, Subtype.exists, Finset.mem_filter, Odd, Bool.eq_false_iff, exists_prop]
private noncomputable def neighbours (B : {i : Index m // ¬ Odd i} → Shape)
    (i : Index m) : Shape :=
  (Finset.univ.filter fun j : {i : Index m // ¬ Odd i} =>
    ∃ e, (cycle m).ends e = (i, j.val) ∨ (cycle m).ends e = (j.val, i)).biUnion B
omit [NeZero m] in
private theorem neighbours_eq (A : Tuple m) (i : Index m) :
    neighbours (fun j => A j.val) i = (cycle m).evenNeighbourUnion A i := by
  ext x
  rw [neighbours, ContactGraph.evenNeighbourUnion, Finset.mem_biUnion, Finset.mem_biUnion]
  simp only [Finset.mem_univ, true_and, Subtype.exists, Finset.mem_filter, Odd, Bool.eq_false_iff,
    and_assoc, exists_prop]
private noncomputable abbrev deletion (A : Tuple m) (i : Index m) : Shape :=
  if Odd i then (cycle m).evenNeighbourUnion A i else ∅
private abbrev lawI : Law (Index m) :=
  hybridLaw Odd (cycle m).evenUnion (fun _ _ => ∅)
private noncomputable abbrev lawIe : Law (Index m) := separateLaw deletion
omit [NeZero m] in
private theorem joLaw_eq :
    Auxiliary164.joLaw (cycle m) =
      hybridLaw Odd (fun _ => ∅) (fun A _ => (cycle m).oddUnion A) := by
  funext ω A
  apply propext
  simp only [Auxiliary164.joLaw, hybridLaw, distinctEvent, Set.mem_ofPred_eq, off_empty]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨fun i => h1 i.val i.2, fun i j h => Subtype.ext (h2 _ _ i.2 j.2 h)⟩,
      fun i => h3 i.val (Bool.eq_false_iff.mpr i.2)⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨fun i hi => h1 ⟨i, hi⟩,
      fun i j hi hj h => congrArg Subtype.val (h2 (a₁ := ⟨i, hi⟩) (a₂ := ⟨j, hj⟩) h),
      fun i hi => h3 ⟨i, Bool.eq_false_iff.mp hi⟩⟩
omit [NeZero m] in
private theorem meas_jo (A : Tuple m) : MeasurableSet {ω | Auxiliary164.joLaw (cycle m) ω A} := by
  rw [joLaw_eq]
  exact meas_hybrid _ _ _ _
private theorem expI_eq (L : ℕ) (β : ℝ≥0) (t : Tuple m → ℝ≥0∞) :
    exposureI L β (cycle m) root (marks m) (fun _ A _ _ => t A) =
      (raw L β lawI (fun ω _ i => ω (some i)) t).toReal / exposureUnit L β (cycle m) (marks m) := by
  have hLaw : (fun (ω : Sample (Index m)) (A : Tuple m) =>
      (∀ i, (cycle m).odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
      (∀ i, (cycle m).odd i = true → (A i : Set Site) ∈ clustersOff ((cycle m).evenUnion A) (ω none)) ∧
      ∀ i j, (cycle m).odd i = true → (cycle m).odd j = true → A i = A j → i = j) = lawI := by
    funext ω A
    apply propext
    simp only [lawI, hybridLaw, distinctEvent, Set.mem_ofPred_eq, off_empty]
    constructor
    · rintro ⟨he, ho, hi⟩
      exact ⟨⟨fun i => ho i.val i.2, fun i j h => Subtype.ext (hi i.val j.val i.2 j.2 h)⟩,
        fun i => he i.val (Bool.eq_false_iff.mpr i.2)⟩
    · rintro ⟨⟨ho, hi⟩, he⟩
      exact ⟨fun i h => he ⟨i, Bool.eq_false_iff.mp h⟩, fun i h => ho ⟨i, h⟩,
        fun i j hi' hj' h => congrArg Subtype.val (hi (a₁ := ⟨i, hi'⟩) (a₂ := ⟨j, hj'⟩) h)⟩
  unfold exposureI
  rw [hLaw]
  change (raw L β lawI _ t).toReal / _ = _
  simp only [raw_eq (m := m) L β lawI (meas_hybrid _ _ _)]
private theorem expIe_eq (L : ℕ) (β : ℝ≥0) (t : Tuple m → ℝ≥0∞) :
    exposureIe L β (cycle m) root (marks m) (fun _ A _ _ => t A) =
      (raw L β lawIe (fun ω _ i => ω (some i)) t).toReal / exposureUnit L β (cycle m) (marks m) := by
  have hLaw : (fun (ω : Sample (Index m)) (A : Tuple m) =>
      (∀ i, (cycle m).odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
      ∀ i, (cycle m).odd i = true →
        (A i : Set Site) ∈ clustersOff ((cycle m).evenNeighbourUnion A i) (ω (some i))) = lawIe := by
    funext ω A
    apply propext
    simp only [lawIe, separateLaw, deletion]
    constructor
    · rintro ⟨he, ho⟩ i
      split_ifs with hi
      · exact ho i hi
      · exact (off_empty _ _).mpr (he i (Bool.eq_false_iff.mpr hi))
    · intro h
      exact ⟨fun i hi => (off_empty _ _).mp
        (by simpa only [ite_eq_right (show ¬ Odd i from Bool.eq_false_iff.mp hi)] using h i),
        fun i hi => by simpa only [ite_eq_left (show Odd i from hi)] using h i⟩
  unfold exposureIe
  rw [hLaw]
  change (raw L β lawIe _ t).toReal / _ = _
  simp only [raw_eq (m := m) L β lawIe (meas_separate _)]
private theorem genuine_le_jo {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hs : Sequential L β) (f : Tuple m → ℝ≥0∞) (h : Monotone (coefficient f)) :
    raw L β genuineLaw (fun ω _ _ => ω none) f ≤
      raw L β (Auxiliary164.joLaw (cycle m)) (Auxiliary164.joEta (cycle m)) f := by
  rw [raw_labels L β genuineLaw meas_genuine, raw_labels L β (Auxiliary164.joLaw (cycle m)) meas_jo]
  simp only [joLaw_eq]
  simp_rw [← oddUnion_eq]
  exact tsum_le_tsum fun ℓ => genuine_le_hybrid hb hs Odd (fun i => (ℓ i).1) _
    (contact_mono L h ℓ) (fun A hA i => contact_root L _ _ A hA i)
private theorem alternating_le_neighbours {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hs : Sequential L β)
    (f : Tuple m → ℝ≥0∞) (h : Monotone (coefficient f)) :
    raw L β lawI (fun ω _ i => ω (some i)) f ≤ raw L β lawIe (fun ω _ i => ω (some i)) f := by
  rw [raw_labels L β lawI (meas_hybrid _ _ _), raw_labels L β lawIe (meas_separate _)]
  refine tsum_le_tsum fun ℓ => ?_
  have hh := hybrid_le_separate hb hs Odd (fun i => (ℓ i).1) unionShapes (fun B i => neighbours B i)
    (fun B i x hx => by
      obtain ⟨j, -, hj⟩ := Finset.mem_biUnion.mp hx
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hj⟩)
    deletion (fun A i => by rw [deletion, ite_eq_left i.2, neighbours_eq])
    (fun _ i => ite_eq_right i.2) _ (contact_mono L h ℓ) (fun A hA i => contact_root L _ _ A hA i)
  have hU : (fun A : Tuple m => unionShapes (fun i : {i : Index m // ¬ Odd i} => A i.val)) =
      (cycle m).evenUnion := funext evenUnion_eq
  rw [hU] at hh
  exact hh
private theorem neighbours_finite {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    raw (m := m) L β lawIe (fun ω _ i => ω (some i)) (fun _ => 1) < ⊤ := by
  refine lt_of_le_of_lt ?_ (separate_finite (m := m) hb)
  rw [raw_labels L β lawIe (meas_separate _), raw_labels L β (separateLaw (fun _ _ => ∅)) (meas_separate _)]
  have h : Monotone (coefficient (m := m) (fun _ => 1)) := by
    have he (A : Tuple m) : coefficient (fun _ => 1) A =
        if (0 : Site) ∈ A root then ((A root).card : ℝ≥0∞) else 0 := by
      unfold coefficient
      split_ifs with ha
      · have hc : ((A root).card : ℝ≥0∞) ≠ 0 := by
          exact_mod_cast (Finset.card_pos.mpr ⟨0, ha⟩).ne'
        rw [mul_one, pow_two, div_eq_mul_inv, mul_assoc,
          ENNReal.mul_inv_cancel hc (ENNReal.natCast_ne_top _), mul_one]
      · rfl
    intro A B hAB
    rw [he, he]
    split_ifs with ha hb' hb'
    · exact_mod_cast Finset.card_le_card (hAB root)
    · exact (hb' (hAB root ha)).elim
    · exact zero_le
    · rfl
  exact tsum_le_tsum fun ℓ =>
    separate_le_full hb (fun i => ¬ Odd i) (fun i => (ℓ i).1)
      (fun B i => neighbours B i) deletion (fun _ i => ite_eq_right i.2)
      (fun _ i => by rw [deletion, ite_eq_left (show Odd i.val from not_not.mp i.2), neighbours_eq]) _
      (contact_mono L h ℓ) (fun A hA i => contact_root L _ _ A hA i)
private theorem bracket_anchored {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] (W : (Fin n → Set Site) → ℝ≥0∞) :
    rootBracket L β (fun ω A => ∑' p : cycleTuples n ω A, W p.1) =
      Auxiliary574.anchored L β 0 (fun A => W (Auxiliary574.shapes A)) := by
  cases n with
  | zero => exact (NeZero.ne 0 rfl).elim
  | succ n => exact Auxiliary574.rootBracket_anchored hb W
private theorem closing_raw {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (cap : Shape → ℝ) :
    closingCycleFunctional L β (2*m) (fun A => ENNReal.ofReal (cap A)) =
      raw (m := m) L β genuineLaw (fun ω _ _ => ω none)
        (fun B => ENNReal.ofReal (cap (B root) / normalizedVolume L β (B root) ^ 2)) := by
  let W (A : Fin (2*m) → Set Site) :=
    cycleWeight L A * ENNReal.ofReal (zetaReal L β ^ 2) *
      finLift (fun B => ENNReal.ofReal (cap B)) (A 0)
  change rootBracket L β (fun ω A => ∑' p : cycleTuples (2*m) ω A, W p.1) = _
  rw [bracket_anchored hb (2*m) W, raw_eq L β genuineLaw meas_genuine]
  unfold Auxiliary574.anchored atomSum
  refine tsum_congr fun A => ?_
  have hmeas (B : Tuple m) : ensemble L β (Index m) {ω | genuineLaw ω B} =
      percolationMeasure L β (Auxiliary574.tupleEvent B) := by
    change ensemble L β (Index m) (Function.eval none ⁻¹' Auxiliary574.tupleEvent B) = _
    exact (measurePreserving_eval (fun _ : Option (Index m) => percolationMeasure L β) none).measure_preimage
      (Auxiliary574.tupleEvent_meas B).nullMeasurableSet
  rw [hmeas A, Auxiliary574.rootFactor]
  simp only [W, Auxiliary574.shapes, finLift_coe]
  have hc := coefficient_cap hb cap (fun _ : Tuple m => 1) A
  simp only [one_mul] at hc
  rw [hc]
  by_cases ha : (0 : Site) ∈ A root
  · have hn : 0 < ((A root).card : ℝ) := by exact_mod_cast Finset.card_pos.mpr ⟨0, ha⟩
    rw [Set.indicator_of_mem (show (0 : Site) ∈ (A 0 : Set Site) from ha), ite_eq_left ha,
      ENNReal.ofReal_div_of_pos hn, div_eq_mul_inv]
    simp only [ENNReal.ofReal_natCast]
    ac_rfl
  · rw [Set.indicator_of_notMem (show (0 : Site) ∉ (A 0 : Set Site) from ha), ite_eq_right ha]
    simp

end Exposure

end Auxiliary2991.CappedClosingCycleParityBound

set_option linter.unusedVariables false in
open Auxiliary2991.CappedClosingCycleParityBound in
theorem capped_closing_cycle_parity_bound_of_inputs
    (h_finite_decorated_cycle_catalogue_bounds : ∀ (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ γ₀ > (0 : ℝ), γ₀ ≤ γstar ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        ∀ (k : ℕ) (hk : k ∈ ranks),
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by exact Nat.mul_pos two_pos (by have := hranks k hk; omega)⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
        let one : LabelledTest g a := fun _ _ _ _ => 1
        let small : LabelledTest g a :=
          fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
        exposureG L β g root a small ≤ C * lam ^ c ∧
        exposureIe L β g root a small ≤ C * lam ^ c ∧
        identificationError L β g root a γ ≤ C * lam ^ c ∧
        boundaryError L β g root a γ ≤ C * lam ^ c ∧
        deletionError L β g root a γ ≤ C * lam ^ c ∧
        exposureIe L β g root a one - C * lam ^ c ≤ exposureG L β g root a one ∧
        ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
          (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
          (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * k) (finRotate (2 * k) (testPos i))) →
        ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
        ∀ b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) →
            ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞,
          (∀ ℓ v, b ℓ v ≤ 1) →
        let test : LabelledTest g a := fun η _ ℓ v =>
          b ℓ v * F (fun j => pivotalDist (η (testPos j))
            (ℓ ((finRotate (2 * k)).symm (testPos j))).2 (ℓ (testPos j)).1)
        exposureG L β g root a test ≤ exposureIe L β g root a test + C * lam ^ c)
    (h_increasing_distinct_cluster_comparison : ∀ (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (m : ℕ)
    (D : Set (Fin 6 → ℤ)) (r : Fin m → Fin 6 → ℤ) (hr : ∀ j, r j ∈ D),
      let μ := percolationMeasure L β
      let shape := fun (ω : Bond → Bool) (j : Fin m) =>
        let σ := fun e : Bond => if ∀ x ∈ e.1, x ∈ D then ω e else false
        let A := cluster σ (r j)
        (A, {e : Bond | σ e = true ∧ ∀ x ∈ e.1, x ∈ A})
      let distinct := fun ω => Function.Injective (fun j => (shape ω j).1)
      let independent := fun (ω : Fin m → Bond → Bool) j => shape (ω j) j
      (∀ f : (Fin m → Set (Fin 6 → ℤ) × Set Bond) → ℝ≥0∞, Monotone f →
        Measurable f →
        (∫⁻ ω in {ω | distinct ω}, f (shape ω) ∂μ) ≤
          ∫⁻ ω, f (independent ω) ∂Measure.pi (fun _ : Fin m => μ)) ∧
      (∀ f : Fin m → Set (Fin 6 → ℤ) × Set Bond → ℝ≥0∞,
        (∀ j, Monotone (f j)) → (∀ j, Measurable (f j)) →
        (∏ j, ∫⁻ ω, f j (shape ω j) ∂μ) ≤ ∫⁻ ω, ∏ j, f j (shape ω j) ∂μ))
    (h_labelled_parity_exchange : ∀ (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) (F : LabelledTest g a)
    (hF : ∀ η η' A ℓ v, (∀ i e, (∀ x ∈ e.1, x ∈ A i) → η i e = η' i e) →
      F η A ℓ v = F η' A ℓ v),
      let tilted : LabelledTest g a := fun η A ℓ v => F η A ℓ v *
        ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))
      exposureI L β g root a F = exposureJo L β g root a tilted ∧
        (exposureSum L β g root
          (fun ω A => (∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))) ∧
            (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenUnion A) (ω none)) ∧
            Set.InjOn A (g.parityClass true : Set (Fin g.n)))
          (fun ω A i => if g.odd i then closeAt (g.evenUnion A) (ω none) else ω (some i)) a F =
        exposureSum L β g root
          (fun ω A => (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            Set.InjOn A (g.parityClass true : Set (Fin g.n)) ∧
            ∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i)))
          (fun ω A i => if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))) a tilted))
    (m : ℕ) [NeZero m] (hm : 2700 ≤ 2 * m) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ γ₀ > (0 : ℝ), ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ Λ ≥ (1 : ℝ),
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let g := ContactGraph.cycle m
        let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let marks := markVector [root, root]
        ∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
            (fun A => Z A ^ 2 * shapeSpread L β A)} : Set ((Finset (Fin 6 → ℤ)) → ℝ)),
          let cap := fun A => min (Φ A) (Λ * Z A ^ 2)
          let F : LabelledTest g marks := fun _ A _ _ =>
            ENNReal.ofReal (cap (A root) / Z (A root) ^ 2)
          let S := closingCycleFunctional L β (2 * m) (fun A => ENNReal.ofReal (cap A))
          let Ie := exposureIe L β g root marks F
          Monotone cap ∧
          exposureG L β g root marks (withCutoff L β g marks γ F) ≤ Ie +
            exposureJo L β g root marks (withCutoff L β g marks γ fun η A ℓ v =>
              F η A ℓ v * ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * sharedBoundary L g A)))) ∧
          S < ⊤ ∧ S.toReal / cycleUnitU L β (2 * m) ≤ Ie + C * Λ * flowLambda L β ^ c := by
  classical
  have hm' : ∀ k ∈ ({m} : Finset ℕ), 2700 ≤ 2 * k := by simpa
  obtain ⟨γ₀, hγ₀, _, hcat⟩ := h_finite_decorated_cycle_catalogue_bounds
    {m} hm' Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ hγ hγle
  obtain ⟨c, hc, hcat⟩ := hcat γ hγ hγle
  refine ⟨c, hc, ?_⟩
  intro M
  obtain ⟨τe₀, hτe₀, hcat⟩ := hcat M
  refine ⟨τe₀, hτe₀, ?_⟩
  intro τe hτe hτele Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hprofile
  obtain ⟨C, hC, L₀, hcat⟩ := hcat τe hτe hτele Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hprofile
  refine ⟨2 * C, by positivity, L₀, ?_⟩
  intro L hL T hst β hb hs hT Λ hΛ Z g root marks Φ hΦ cap F S Ie
  have hz : Monotone Z := Auxiliary2991.CappedClosingCycleParityBound.volume_mono hb
  have hcap : Monotone cap :=
    (Auxiliary2991.CappedClosingCycleParityBound.phi_mono hb Φ hΦ).min (fun A B h =>
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Auxiliary2991.CappedClosingCycleParityBound.volume_nonneg L β A) (hz h) 2)
        (zero_le_one.trans hΛ))
  refine ⟨hcap, ?_⟩
  have hseq : Sequential L β := by
    intro n U r hr f hf hfm
    exact (h_increasing_distinct_cluster_comparison L β hb n ((U : Set Site)ᶜ) r hr).1
      (fun S => f (fun i => (S i).1)) (hf.comp fun _ _ h i => (h i).1)
      (hfm.comp (Measurable.of_eval fun i => measurable_fst.comp (measurable_pi_apply i)))
  let f : Tuple m → ℝ≥0∞ := fun A => F (fun _ _ => false) A (fun _ => (0, 0)) (fun _ _ => 0)
  let t := cutoffWeight L β g γ
  let b (A : Tuple m) := ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))
  let d (A : Tuple m) := ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * sharedBoundary L g A)))
  let small (A : Tuple m) : ℝ≥0∞ := if t A = 0 then 1 else 0
  let G := raw (m := m) L β genuineLaw (fun ω _ _ => ω none)
  let J := raw (m := m) L β (Auxiliary164.joLaw g) (Auxiliary164.joEta g)
  let I := raw (m := m) L β lawI (fun ω _ i => ω (some i))
  let E := raw (m := m) L β lawIe (fun ω _ i => ω (some i))
  let u := exposureUnit L β g marks
  let n (x : ℝ≥0∞) := x.toReal / u
  let fc (A : Tuple m) := t A * f A
  let fb (A : Tuple m) := fc A * d A
  have hΛ' : 0 ≤ Λ := zero_le_one.trans hΛ
  have hf (A : Tuple m) : f A ≤ ENNReal.ofReal Λ := by
    apply ENNReal.ofReal_le_ofReal
    by_cases hZ : Z (A root) ^ 2 = 0
    · simp [hZ, hΛ']
    · exact (div_le_iff₀ (lt_of_le_of_ne (sq_nonneg _) (Ne.symm hZ))).2 (min_le_right _ _)
  have hb1 A : b A ≤ 1 := ENNReal.ofReal_le_one.mpr (Auxiliary164.tilt_le_one L β g A)
  have hd1 A : d A ≤ 1 := ENNReal.ofReal_le_one.mpr
    (sub_le_self _ (Real.exp_nonneg _))
  have ht1 A := Auxiliary164.cutoffWeight_le_one L β g γ A
  have hfc A : fc A ≤ ENNReal.ofReal Λ := (mul_le_of_le_one_left' (ht1 A)).trans (hf A)
  have hfb A : fb A ≤ ENNReal.ofReal Λ := (mul_le_of_le_one_right' (hd1 A)).trans (hfc A)
  have hcoef : Monotone (coefficient fc) := by
    have hroot := root_phi_mono L β Φ hΦ
    have hsq := root_phi_mono L β (fun A => Z A ^ 2) (Or.inl rfl)
    refine coefficient_mono hb cap ?_ t (cutoff_mono hb γ)
    have h' := hroot.min (fun A B h => mul_le_mul_of_nonneg_left (hsq h) hΛ')
    intro A B hAB
    simp only [cap, ← min_div_div_right (by positivity : 0 ≤ (A.card : ℝ)),
      ← min_div_div_right (by positivity : 0 ≤ (B.card : ℝ)), mul_div_assoc]
    exact h' hAB
  have hGfin := genuine_finite (m := m) hb
  have hJfin := Auxiliary164.jo_finite hb g (.inl ⟨m, rfl⟩) root marks (fun _ _ _ _ => 1) (by simp)
  have eG (q) (hq : ∀ A, q A ≤ ENNReal.ofReal Λ) : G q < ⊤ :=
    (raw_le_scaled (m := m) hb _ meas_genuine _ q (fun _ => 1) Λ hΛ' (by simpa using hq) hGfin).1
  have eJ (q) (hq : ∀ A, q A ≤ ENNReal.ofReal Λ) : J q < ⊤ :=
    (raw_le_scaled (m := m) hb _ meas_jo _ q (fun _ => 1) Λ hΛ' (by simpa using hq) hJfin).1
  have eE : E f < ⊤ :=
    (raw_le_scaled (m := m) hb _ (meas_separate _) _ f (fun _ => 1) Λ hΛ'
      (by simpa using hf) (neighbours_finite (m := m) hb)).1
  have hn := fun {x y : ℝ≥0∞} (hy : y < ⊤) (h : x ≤ y) =>
    div_le_div_of_nonneg_right (ENNReal.toReal_mono hy.ne h) (Auxiliary164.exposureUnit_nonneg hb g marks)
  have hGJ : n (G fc) ≤ n (J fc) := hn (eJ fc hfc) (genuine_le_jo hb hseq fc hcoef)
  have hIE : n (I fc) ≤ Ie := by
    rw [show Ie = n (E f) from expIe_eq L β f]
    exact hn eE ((alternating_le_neighbours hb hseq fc hcoef).trans
      (Auxiliary164.exposure_mono L β g root _ _ marks _ _ fun _ A _ _ => mul_le_of_le_one_left' (ht1 A)))
  have hpar : n (I fc) = n (J (fun A => fc A * b A)) := by
    change (I fc).toReal / u = _
    rw [show (I fc).toReal / u = _ from (expI_eq L β fc).symm]
    exact (h_labelled_parity_exchange L β hb g (.inl ⟨m, rfl⟩) root marks
      (fun _ A _ _ => fc A) (by intros; rfl)).1
  have hJsplit : n (J fc) = n (J (fun A => fc A * b A)) + n (J fb) := by
    have he A : b A + d A = 1 := by
      change ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A)) +
        ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * sharedBoundary L g A))) = 1
      have hex := Auxiliary164.tilt_le_one L β g A
      rw [neg_mul] at hex ⊢
      rw [← ENNReal.ofReal_add (Real.exp_nonneg _) (sub_nonneg.mpr hex), add_sub_cancel,
        ENNReal.ofReal_one]
    have h := raw_split L β (Auxiliary164.joLaw g) meas_jo (Auxiliary164.joEta g) fc b d he
    change J fc = J (fun A => fc A * b A) + J fb at h
    change (J fc).toReal / u = (J (fun A => fc A * b A)).toReal / u + (J fb).toReal / u
    rw [h, ENNReal.toReal_add (eJ _ (fun A => (mul_le_of_le_one_right' (hb1 A)).trans (hfc A))).ne
      (eJ _ hfb).ne, add_div]
  have hmain : n (G fc) ≤ Ie + n (J fb) := by
    rw [← hpar] at hJsplit
    exact hGJ.trans (hJsplit.le.trans (add_le_add_left hIE _))
  refine ⟨?_, ?_⟩
  · change n (G fc) ≤ Ie + n (J (fun A => t A * (f A * d A)))
    simpa only [fc, fb, mul_assoc] using hmain
  rw [show S = G f from closing_raw hb cap]
  refine ⟨eG _ hf, ?_⟩
  rw [← unit_eq (m := m) L β]
  have hcat' := hcat L hL T hst β hb hs hT m (Finset.mem_singleton_self m) marks
    (fun i => by simp [marks, markVector, List.count_cons]; split_ifs <;> omega)
    (by simp [marks, sum_markVector]) (by simp [marks, sum_markVector])
  have htail := raw_le_scaled (m := m) hb _ meas_genuine _ (fun A => f A * small A) small Λ hΛ'
    (fun A => mul_le_mul_left (hf A) _) (lt_of_le_of_lt
      (Auxiliary164.exposure_mono L β g root _ _ marks _ _ (fun _ A _ _ => by
        dsimp only [small]; split_ifs <;> simp)) hGfin)
  have hbd := raw_le_scaled (m := m) hb _ meas_jo _ fb (fun A => t A * d A) Λ hΛ'
    (fun A => by
      dsimp only [fb, fc]
      rw [mul_comm (t A) (f A)]
      simpa only [mul_assoc] using mul_le_mul_left (hf A) (t A * d A))
    (lt_of_le_of_lt (Auxiliary164.exposure_mono L β g root _ _ marks _ _ (fun _ A _ _ =>
      mul_le_one' (ht1 A) (hd1 A))) hJfin)
  have hGsplit : n (G f) = n (G fc) + n (G (fun A => f A * small A)) := by
    have he A : t A + small A = 1 := by
      by_cases h : ∀ i, flowLambda L β ^ γ ≤ Z (A i)
      · have ht : t A = 1 := by
          unfold t cutoffWeight
          exact Finset.prod_eq_one fun i _ => ite_eq_left (h i)
        simp [small, ht]
      · push Not at h
        obtain ⟨i, hi⟩ := h
        have ht : t A = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi.not_ge, Z])
        simp [small, ht]
    have h := raw_split L β genuineLaw meas_genuine (fun ω _ _ => ω none) f t small he
    have heq : G f = G fc + G (fun A => f A * small A) := by
      simpa only [G, fc, mul_comm] using h
    change (G f).toReal / u = (G fc).toReal / u + (G (fun A => f A * small A)).toReal / u
    rw [heq, ENNReal.toReal_add (eG fc hfc).ne htail.1.ne, add_div]
  change n (G f) ≤ Ie + 2 * C * Λ * flowLambda L β ^ c
  rw [hGsplit]
  have h1 : n (G (fun A => f A * small A)) ≤ Λ * (C * flowLambda L β ^ c) :=
    htail.2.trans (mul_le_mul_of_nonneg_left hcat'.1 hΛ')
  have h2 : n (J fb) ≤ Λ * (C * flowLambda L β ^ c) := by
    apply hbd.2.trans (mul_le_mul_of_nonneg_left ?_ hΛ')
    exact hcat'.2.2.2.1
  linarith only [hmain, h1, h2]
end Z6
