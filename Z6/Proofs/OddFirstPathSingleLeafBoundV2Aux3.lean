module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux
public import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux2
public import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Evolution.ContactoperatorSelfAdjointAux

/-! cyc:pruning -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace V2
namespace OddFirstPathSingleLeafBound

section Setup

variable (s u : ℕ) (b : Bool) (hu : u + s ≤ s + 1)
  (embed : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n → Fin (ContactGraph.path (s + 1) b).n)
  (hembed : ∀ i, (embed i).val = u + i.val)
  (edge : Fin (ContactGraph.path s ((u % 2 == 1) != b)).m → Fin (ContactGraph.path (s + 1) b).m)
  (hedge : ∀ e, (edge e).val = u + e.val)

include hu hembed in
theorem par_embed (j : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n) :
    (ContactGraph.path s ((u % 2 == 1) != b)).odd j = (ContactGraph.path (s + 1) b).odd (embed j) := by
  simp only [ContactGraph.path, hembed]
  have hu1 : u = 0 ∨ u = 1 := by omega
  rcases hu1 with rfl | rfl <;> rcases Nat.mod_two_eq_zero_or_one j.val with h | h <;>
    cases b <;> simp [h, Nat.add_mod]

/-- The omitted leaf. -/
def leafPos : Fin (ContactGraph.path (s + 1) b).n :=
  if u = 0 then Fin.last (s + 1) else ⟨0, Nat.zero_lt_succ _⟩

/-- The omitted contact. -/
def leafEdge : Fin (ContactGraph.path (s + 1) b).m :=
  if u = 0 then Fin.last s else ⟨0, Nat.zero_lt_succ _⟩

theorem leafPos_val : (leafPos s u b).val = if u = 0 then s + 1 else 0 := by
  by_cases h : u = 0 <;> simp [leafPos, h]

theorem leafEdge_val : (leafEdge s u b).val = if u = 0 then s else 0 := by
  by_cases h : u = 0 <;> simp [leafEdge, h]

include hembed in
theorem embed_injective : Function.Injective embed := by
  intro i j h
  have := congrArg Fin.val h
  rw [hembed, hembed] at this
  exact Fin.ext (by omega)

include hedge in
theorem edge_injective : Function.Injective edge := by
  intro i j h
  have := congrArg Fin.val h
  rw [hedge, hedge] at this
  exact Fin.ext (by omega)

include hu hembed in
theorem leaf_not_mem : leafPos s u b ∉ Set.range embed := by
  rintro ⟨j, hj⟩
  have h1 := congrArg Fin.val hj
  have hj' := j.isLt
  change j.val < s + 1 at hj'
  rw [hembed, leafPos_val] at h1
  split_ifs at h1 <;> omega

include hu hembed in
theorem leaf_cover (i : Fin (ContactGraph.path (s + 1) b).n) (hi : i ≠ leafPos s u b) :
    i ∈ Set.range embed := by
  have hi' := i.isLt
  change i.val < s + 1 + 1 at hi'
  have hne : i.val ≠ (leafPos s u b).val := fun h => hi (Fin.ext h)
  rw [leafPos_val] at hne
  by_cases h0 : u = 0
  · rw [ite_eq_left h0] at hne
    refine ⟨⟨i.val, by change i.val < s + 1; omega⟩, Fin.ext ?_⟩
    rw [hembed, h0, zero_add]
  · rw [ite_eq_right h0] at hne
    refine ⟨⟨i.val - 1, by change i.val - 1 < s + 1; omega⟩, Fin.ext ?_⟩
    rw [hembed]
    change u + (i.val - 1) = i.val
    omega

include hu hedge in
theorem leafEdge_not_mem : leafEdge s u b ∉ Set.range edge := by
  rintro ⟨j, hj⟩
  have h1 := congrArg Fin.val hj
  have hj' := j.isLt
  change j.val < s at hj'
  rw [hedge, leafEdge_val] at h1
  split_ifs at h1 <;> omega

include hu hedge in
theorem leafEdge_cover (i : Fin (ContactGraph.path (s + 1) b).m) (hi : i ≠ leafEdge s u b) :
    i ∈ Set.range edge := by
  have hi' := i.isLt
  change i.val < s + 1 at hi'
  have hne : i.val ≠ (leafEdge s u b).val := fun h => hi (Fin.ext h)
  rw [leafEdge_val] at hne
  by_cases h0 : u = 0
  · rw [ite_eq_left h0] at hne
    refine ⟨⟨i.val, by change i.val < s; omega⟩, Fin.ext ?_⟩
    rw [hedge, h0, zero_add]
  · rw [ite_eq_right h0] at hne
    refine ⟨⟨i.val - 1, by change i.val - 1 < s; omega⟩, Fin.ext ?_⟩
    rw [hedge]
    change u + (i.val - 1) = i.val
    omega

include hembed hedge in
theorem ends_edge (j : Fin (ContactGraph.path s ((u % 2 == 1) != b)).m) :
    (ContactGraph.path (s + 1) b).ends (edge j) =
      (embed ((ContactGraph.path s ((u % 2 == 1) != b)).ends j).1,
        embed ((ContactGraph.path s ((u % 2 == 1) != b)).ends j).2) := by
  simp only [ContactGraph.path]
  refine Prod.ext (Fin.ext ?_) (Fin.ext ?_)
  · show (edge j).val = (embed _).val
    rw [hedge]
    exact (hembed (Fin.castSucc (show Fin s from j))).symm
  · show (edge j).val + 1 = (embed _).val
    rw [hedge]
    exact (hembed (Fin.succ (show Fin s from j))).symm

include hu hembed hedge in
/-- The coefficient of a lifted capped test splits off the leaf contact. -/
theorem coeff_le (L : ℕ) (β : ℝ≥0) (Γ : ℝ) (r : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n)
    (a : Fin (ContactGraph.path (s + 1) b).n → ℕ)
    (aQ : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n → ℕ)
    (hz : ∀ i, i ∉ Set.range embed → a i = 0) (ha : ∀ j, a (embed j) = aQ j)
    (test : LabelledTest (ContactGraph.path s ((u % 2 == 1) != b)) aQ)
    (cap : (Fin (ContactGraph.path (s + 1) b).n → Finset (Fin 6 → ℤ)) → Prop)
    [DecidablePred cap]
    (A : Auxiliary164.Ex.Shapes (ContactGraph.path (s + 1) b))
    (B : Auxiliary164.Ex.Marks (ContactGraph.path (s + 1) b)) :
    Auxiliary164.Ex.coeff L (embed r) (withCutoff L β _ a Γ fun η A ℓ v =>
        if cap A then test (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
          (fun j t => v (embed j) (Fin.cast (ha j).symm t)) else 0) A B ≤
      mergeRate L (A ((ContactGraph.path (s + 1) b).ends (leafEdge s u b)).1)
          (A ((ContactGraph.path (s + 1) b).ends (leafEdge s u b)).2) *
        (((if flowLambda L β ^ Γ ≤ normalizedVolume L β (A (leafPos s u b)) then 1 else 0) *
          (if cap A then 1 else 0)) *
        Auxiliary164.Ex.coeff L r (withCutoff L β _ aQ Γ test) (A ∘ embed) (B ∘ embed)) := by
  have hi := embed_injective s u b embed hembed
  have hcut : cutoffWeight L β (ContactGraph.path (s + 1) b) Γ A =
      (if flowLambda L β ^ Γ ≤ normalizedVolume L β (A (leafPos s u b)) then 1 else 0) *
        cutoffWeight L β (ContactGraph.path s ((u % 2 == 1) != b)) Γ (A ∘ embed) := by
    unfold cutoffWeight
    exact split_prod embed (leafPos s u b) hi (leaf_not_mem s u b hu embed hembed)
      (leaf_cover s u b hu embed hembed) _
  have hrem := fun η => labelled_remove L _ _ embed edge (leafEdge s u b) hi
    (edge_injective s u b edge hedge) (leafEdge_not_mem s u b hu edge hedge)
    (leafEdge_cover s u b hu edge hedge) (ends_edge s u b embed hembed edge hedge) a aQ hz ha A η
    (withCutoff L β _ a Γ fun η A ℓ v =>
        if cap A then test (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
          (fun j t => v (embed j) (Fin.cast (ha j).symm t)) else 0)
    (withCutoff L β _ aQ Γ test)
    ((if flowLambda L β ^ Γ ≤ normalizedVolume L β (A (leafPos s u b)) then 1 else 0) *
      (if cap A then 1 else 0)) (fun ℓ v => by
        simp only [withCutoff, hcut]
        by_cases hc : cap A
        · simp only [hc, ite_true, mul_one]
          ac_rfl
        · simp only [hc, ite_false, mul_zero, zero_mul])
  unfold Auxiliary164.Ex.coeff
  have hroot : (A ∘ embed) r = A (embed r) := rfl
  rw [hroot]
  by_cases h0 : (0 : Fin 6 → ℤ) ∈ A (embed r)
  · simp only [h0, ↓reduceIte]
    rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]
    refine (mul_le_mul_right (hrem _) _).trans (le_of_eq ?_)
    change _ = _ * (_ * (_ * labelledWeight L _ aQ _ (Auxiliary164.Ex.readMarks B ∘ embed) (A ∘ embed)))
    ring
  · simp [h0]

include hu hembed in
theorem oddUnion_split (A : Fin (ContactGraph.path (s + 1) b).n → Finset (Fin 6 → ℤ)) :
    (ContactGraph.path (s + 1) b).oddUnion A =
      (ContactGraph.path s ((u % 2 == 1) != b)).oddUnion (A ∘ embed) ∪
        (if (ContactGraph.path (s + 1) b).odd (leafPos s u b) = true then A (leafPos s u b)
          else ∅) := by
  ext x
  simp only [Finset.mem_union, Auxiliary2412.mem_oddUnion, Function.comp_apply]
  constructor
  · rintro ⟨i, hi, hx⟩
    by_cases hl : i = leafPos s u b
    · subst hl
      right
      simp only [hi, ite_true]
      exact hx
    · obtain ⟨j, rfl⟩ := leaf_cover s u b hu embed hembed i hl
      left
      exact ⟨j, (par_embed s u b hu embed hembed j).trans hi, hx⟩
  · rintro (⟨j, hj, hx⟩ | hx)
    · exact ⟨embed j, (par_embed s u b hu embed hembed j).symm.trans hj, hx⟩
    · by_cases hl : (ContactGraph.path (s + 1) b).odd (leafPos s u b) = true
      · simp only [hl, ite_true] at hx
        exact ⟨_, hl, hx⟩
      · simp only [hl, Bool.false_eq_true, ite_false, Finset.notMem_empty] at hx

include hu hembed in
/-- With an even leaf, the odd cluster event is that of the retained subpath. -/
theorem joint_even_leaf (hl : (ContactGraph.path (s + 1) b).odd (leafPos s u b) = false)
    (D : Set (Fin 6 → ℤ)) (A : Auxiliary164.Ex.Shapes (ContactGraph.path (s + 1) b))
    (B : Auxiliary164.Ex.Marks (ContactGraph.path (s + 1) b)) :
    Auxiliary164.Ex.joint (ContactGraph.path (s + 1) b) D A B =
      Auxiliary164.Ex.joint (ContactGraph.path s ((u % 2 == 1) != b)) D (A ∘ embed) (B ∘ embed) := by
  have hpar := par_embed s u b hu embed hembed
  have hcov (i : Fin (ContactGraph.path (s + 1) b).n) (hi : (ContactGraph.path (s + 1) b).odd i = true) :
      ∃ j, embed j = i := by
    refine leaf_cover s u b hu embed hembed i fun h => ?_
    rw [h, hl] at hi
    exact Bool.false_ne_true hi
  ext ω
  simp only [Auxiliary164.Ex.joint, Set.mem_ofPred_eq, Auxiliary164.Ex.inj, Auxiliary2412.mem_parity,
    Function.comp_apply]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hi hj he => embed_injective s u b embed hembed
      (h1 _ _ ((hpar i).symm.trans hi) ((hpar j).symm.trans hj) he), fun j hj => ?_⟩
    exact h2 _ ((hpar j).symm.trans hj)
  · rintro ⟨h1, h2⟩
    refine ⟨fun i j hi hj he => ?_, fun i hi => ?_⟩
    · obtain ⟨i', rfl⟩ := hcov i hi
      obtain ⟨j', rfl⟩ := hcov j hj
      rw [h1 i' j' ((hpar i').trans hi) ((hpar j').trans hj) he]
    · obtain ⟨i', rfl⟩ := hcov i hi
      exact h2 i' ((hpar i').trans hi)

/-- The neighbour of the leaf, as a position of the retained subpath. -/
def nbQ : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n :=
  if u = 0 then Fin.last s else ⟨0, Nat.zero_lt_succ s⟩

theorem nbQ_val : (nbQ s u b).val = if u = 0 then s else 0 := by
  by_cases h : u = 0 <;> simp [nbQ, h]

include hu hembed in
theorem leaf_merge (L : ℕ) (A : Fin (ContactGraph.path (s + 1) b).n → Finset (Fin 6 → ℤ)) :
    mergeRate L (A ((ContactGraph.path (s + 1) b).ends (leafEdge s u b)).1)
        (A ((ContactGraph.path (s + 1) b).ends (leafEdge s u b)).2) =
      mergeRate L (A (embed (nbQ s u b))) (A (leafPos s u b)) := by
  have h1 := hembed (nbQ s u b)
  rw [nbQ_val] at h1
  have hl := leafPos_val s u b
  have he := leafEdge_val s u b
  by_cases h0 : u = 0
  · rw [ite_eq_left h0] at h1 hl he
    have e1 : ((ContactGraph.path (s + 1) b).ends (leafEdge s u b)).1 = embed (nbQ s u b) :=
      Fin.ext (by
        change (leafEdge s u b).val = _
        rw [he, h1, h0, zero_add])
    have e2 : ((ContactGraph.path (s + 1) b).ends (leafEdge s u b)).2 = leafPos s u b :=
      Fin.ext (by
        change (leafEdge s u b).val + 1 = _
        rw [he, hl])
    rw [e1, e2]
  · rw [ite_eq_right h0] at h1 hl he
    have e1 : ((ContactGraph.path (s + 1) b).ends (leafEdge s u b)).1 = leafPos s u b :=
      Fin.ext (by
        change (leafEdge s u b).val = _
        rw [he, hl])
    have e2 : ((ContactGraph.path (s + 1) b).ends (leafEdge s u b)).2 = embed (nbQ s u b) :=
      Fin.ext (by
        change (leafEdge s u b).val + 1 = _
        rw [he, h1]
        omega)
    rw [e1, e2, Auxiliary45.mergeRate_symm]

include hu hembed in
theorem leaf_parity :
    (ContactGraph.path (s + 1) b).odd (leafPos s u b) =
      ! (ContactGraph.path (s + 1) b).odd (embed (nbQ s u b)) := by
  have h1 := hembed (nbQ s u b)
  rw [nbQ_val] at h1
  have hl := leafPos_val s u b
  simp only [ContactGraph.path]
  rw [h1, hl]
  by_cases h0 : u = 0
  · simp only [h0, ite_true, zero_add]
    rcases Nat.mod_two_eq_zero_or_one s with h | h <;> cases b <;> simp [h, Nat.add_mod]
  · have h1' : u = 1 := by omega
    simp only [h1']
    cases b <;> simp

include hu hembed in
/-- With an even leaf, the even factors split off the leaf factor. -/
theorem ev_split_even_leaf (L : ℕ) (β : ℝ≥0)
    (hl : (ContactGraph.path (s + 1) b).odd (leafPos s u b) = false)
    (A : Auxiliary164.Ex.Shapes (ContactGraph.path (s + 1) b))
    (B : Auxiliary164.Ex.Marks (ContactGraph.path (s + 1) b)) :
    (∏ i, if (ContactGraph.path (s + 1) b).odd i = false then percolationMeasure L β
        (Auxiliary164.Ex.cell (Set.univ \ ((ContactGraph.path (s + 1) b).oddUnion A : Set (Fin 6 → ℤ)))
          (A i) (B i)) else 1) =
      percolationMeasure L β (Auxiliary164.Ex.cell (Set.univ \
        ((ContactGraph.path s ((u % 2 == 1) != b)).oddUnion (A ∘ embed) : Set (Fin 6 → ℤ)))
          (A (leafPos s u b)) (B (leafPos s u b))) *
        ∏ j, if (ContactGraph.path s ((u % 2 == 1) != b)).odd j = false then percolationMeasure L β
          (Auxiliary164.Ex.cell (Set.univ \ ((ContactGraph.path s ((u % 2 == 1) != b)).oddUnion
            (A ∘ embed) : Set (Fin 6 → ℤ))) ((A ∘ embed) j) ((B ∘ embed) j)) else 1 := by
  have hU : (ContactGraph.path (s + 1) b).oddUnion A =
      (ContactGraph.path s ((u % 2 == 1) != b)).oddUnion (A ∘ embed) := by
    rw [oddUnion_split s u b hu embed hembed, hl]
    simp
  rw [split_prod embed (leafPos s u b) (embed_injective s u b embed hembed)
    (leaf_not_mem s u b hu embed hembed) (leaf_cover s u b hu embed hembed), hU]
  simp only [hl, ite_true, par_embed s u b hu embed hembed, Function.comp_apply]

end Setup

theorem meas_hit (D : Set (Fin 6 → ℤ)) (A : Finset (Fin 6 → ℤ)) :
    MeasurableSet {ω | Auxiliary164.Ex.hit D A ω} := by
  have hm : Measurable (Auxiliary164.Ex.cut D) := by
    refine measurable_pi_iff.mpr fun e => ?_
    unfold Auxiliary164.Ex.cut
    split_ifs
    · exact measurable_pi_apply e
    · exact measurable_const
  simp only [Auxiliary164.Ex.hit, Set.ofPred_and]
  exact (MeasurableSet.const _).inter
    ((measurableSet_cluster_eq (Auxiliary164.Ex.pick A) A).preimage hm)

/-- Summing a cell over its internal open bonds gives the shape event. -/
theorem cells_sum (L : ℕ) (β : ℝ≥0) (J : Set (Bond → Bool)) (hJ : MeasurableSet J)
    (D : Set (Fin 6 → ℤ)) (A : Finset (Fin 6 → ℤ)) :
    ∑' B : Finset Bond, percolationMeasure L β (J ∩ Auxiliary164.Ex.cell D A B) =
      percolationMeasure L β (J ∩ {ω | Auxiliary164.Ex.hit D A ω}) := by
  have hm (B : Finset Bond) : MeasurableSet (J ∩ Auxiliary164.Ex.cell D A B) :=
    hJ.inter (Auxiliary164.Ex.meas_cell D A B)
  have hpt (ω : Bond → Bool) : ∑' B, (J ∩ Auxiliary164.Ex.cell D A B).indicator 1 ω =
      (J ∩ {ω | Auxiliary164.Ex.hit D A ω}).indicator (1 : (Bond → Bool) → ℝ≥0∞) ω := by
    obtain ⟨B0, hB0⟩ := Auxiliary164.Ex.exists_records A (Auxiliary164.Ex.cut D ω)
    rw [tsum_eq_single B0]
    · by_cases h : ω ∈ J ∧ Auxiliary164.Ex.hit D A ω
      · rw [Set.indicator_of_mem, Set.indicator_of_mem]
        · exact h
        · exact ⟨h.1, (Auxiliary164.Ex.mem_cell D A B0 ω).mpr ⟨h.2, hB0⟩⟩
      · rw [Set.indicator_of_notMem, Set.indicator_of_notMem]
        · exact h
        · rintro ⟨h1, h2⟩
          exact h ⟨h1, ((Auxiliary164.Ex.mem_cell D A B0 ω).mp h2).1⟩
    · intro B hB
      apply Set.indicator_of_notMem
      rintro ⟨-, hc⟩
      apply hB
      ext e
      exact (((Auxiliary164.Ex.mem_cell D A B ω).mp hc).2 e).trans (hB0 e).symm
  calc ∑' B, percolationMeasure L β (J ∩ Auxiliary164.Ex.cell D A B)
      = ∑' B, ∫⁻ ω, (J ∩ Auxiliary164.Ex.cell D A B).indicator 1 ω ∂percolationMeasure L β :=
        tsum_congr fun B => (lintegral_indicator_one (hm B)).symm
    _ = ∫⁻ ω, ∑' B, (J ∩ Auxiliary164.Ex.cell D A B).indicator 1 ω ∂percolationMeasure L β :=
        (lintegral_tsum fun B => (measurable_one.indicator (hm B)).aemeasurable).symm
    _ = _ := by
        rw [lintegral_congr hpt, lintegral_indicator_one (hJ.inter (meas_hit D A))]

/-- Summing a cell off `U` over its internal open bonds gives the shape probability. -/
theorem cells_sum_off (L : ℕ) (β : ℝ≥0) (U A : Finset (Fin 6 → ℤ)) :
    ∑' B : Finset Bond, percolationMeasure L β
        (Auxiliary164.Ex.cell (Set.univ \ (U : Set (Fin 6 → ℤ))) A B) = Auxiliary93.shapeProb L β U A := by
  have h := cells_sum L β Set.univ MeasurableSet.univ (Set.univ \ (U : Set (Fin 6 → ℤ))) A
  simp only [Set.univ_inter] at h
  rw [h, Auxiliary93.shapeProb]
  congr 1
  ext ω
  exact Auxiliary164.Ex.hit_off U A ω

/-- The leaf sum at a capped neighbour `B0 ⊆ U`. -/
theorem leaf_sum_bound {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hl : 0 < flowLambda L β) (Γ : ℝ) (U B0 : Finset (Fin 6 → ℤ))
    (hB : B0 ⊆ U) (capP : Prop) [Decidable capP]
    (hcap : capP → normalizedVolume L β B0 ≤ flowLambda L β ^ (-Γ) ∧
      attachRate L β 1 B0 ≤ flowLambda L β ^ (-3 * Γ)) :
    (∑' y : Finset (Fin 6 → ℤ) × Finset Bond, mergeRate L B0 y.1 *
      (((if flowLambda L β ^ Γ ≤ normalizedVolume L β y.1 then 1 else 0) *
        (if capP then 1 else 0)) *
        percolationMeasure L β (Auxiliary164.Ex.cell (Set.univ \ (U : Set (Fin 6 → ℤ))) y.1 y.2))) ≤
      ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * Γ)) := by
  by_cases hc : capP
  · obtain ⟨hv, hd⟩ := hcap hc
    simp only [hc, ite_true, mul_one]
    rw [tsum_prod (f := fun (D : Finset (Fin 6 → ℤ)) (BD : Finset Bond) => mergeRate L B0 D *
        ((if flowLambda L β ^ Γ ≤ normalizedVolume L β D then 1 else 0) *
          percolationMeasure L β (Auxiliary164.Ex.cell (Set.univ \ (U : Set (Fin 6 → ℤ))) D BD)))]
    have hsum : (∑' D : Finset (Fin 6 → ℤ), ∑' BD : Finset Bond, mergeRate L B0 D *
        ((if flowLambda L β ^ Γ ≤ normalizedVolume L β D then 1 else 0) *
          percolationMeasure L β (Auxiliary164.Ex.cell (Set.univ \ (U : Set (Fin 6 → ℤ))) D BD))) =
        ∑' D : Finset (Fin 6 → ℤ), Auxiliary93.shapeProb L β U D *
          (if flowLambda L β ^ Γ ≤ normalizedVolume L β D then mergeRate L B0 D else 0) := by
      refine tsum_congr fun D => ?_
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, cells_sum_off]
      split_ifs <;> ring
    rw [hsum]
    refine (leaf_shape_mass hβ B0 U hB _ (Real.rpow_pos_of_pos hl Γ)).trans ?_
    rw [leaf_ratio hL hβ hG hl Γ B0]
    exact ENNReal.ofReal_le_ofReal (leaf_cost hL hβ hG hl Γ B0 U hB hv hd).2
  · simp [hc]

theorem masked_internal {g : ContactGraph} {a : Fin g.n → ℕ} (Φ : LabelledTest g a) :
    Auxiliary164.Ex.Internal (g := g) (a := a) (fun η A ℓ v => Φ (fun j e =>
      if g.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v) := by
  intro η η' A ℓ v h
  simp only
  congr 1
  funext j e
  split_ifs with hc
  · exact h j e hc.2
  · rfl

section Setup2

variable (s u : ℕ) (b : Bool) (hu : u + s ≤ s + 1)
  (embed : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n → Fin (ContactGraph.path (s + 1) b).n)
  (hembed : ∀ i, (embed i).val = u + i.val)
  (edge : Fin (ContactGraph.path s ((u % 2 == 1) != b)).m → Fin (ContactGraph.path (s + 1) b).m)
  (hedge : ∀ e, (edge e).val = u + e.val)

theorem lifted_internal (a : Fin (ContactGraph.path (s + 1) b).n → ℕ)
    (aQ : Fin (ContactGraph.path s ((u % 2 == 1) != b)).n → ℕ) (ha : ∀ j, a (embed j) = aQ j)
    (test : LabelledTest (ContactGraph.path s ((u % 2 == 1) != b)) aQ)
    (ht : Auxiliary164.Ex.Internal test)
    (cap : (Fin (ContactGraph.path (s + 1) b).n → Finset (Fin 6 → ℤ)) → Prop)
    [DecidablePred cap] :
    Auxiliary164.Ex.Internal (g := ContactGraph.path (s + 1) b) (a := a) (fun η A ℓ v =>
        if cap A then test (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
          (fun j t => v (embed j) (Fin.cast (ha j).symm t)) else 0) := by
  intro η η' A ℓ v h
  simp only
  split_ifs
  · exact ht _ _ _ _ _ fun i e he => h (embed i) e he
  · rfl

end Setup2

end OddFirstPathSingleLeafBound
end V2
end Z6
