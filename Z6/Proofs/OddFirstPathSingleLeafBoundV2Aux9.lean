module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Proofs.OddFirstPathSingleLeafBoundV2Aux8
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3

/-! # The odd leaf removed: restoring the even domains and the exchange -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace V2
namespace OddFirstPathSingleLeafBound

theorem U_upd (q : ContactGraph) (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) (k : Fin q.n)
    (hk : q.odd k = false) (y : Finset (Fin 6 → ℤ) × Finset Bond) :
    q.oddUnion (fun i => (Function.update t k y i).1) = q.oddUnion (fun i => (t i).1) := by
  unfold ContactGraph.oddUnion
  refine Finset.biUnion_congr rfl fun i hi => ?_
  have hik : i ≠ k := fun h => by
    rw [Finset.mem_filter, h, hk] at hi
    exact absurd hi.2 (by decide)
  simp [Function.update_of_ne hik]

theorem J_upd (q : ContactGraph) (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) (k : Fin q.n)
    (hk : q.odd k = false) (y : Finset (Fin 6 → ℤ) × Finset Bond) :
    Auxiliary164.Ex.joint q univ (fun i => (Function.update t k y i).1)
        (fun i => (Function.update t k y i).2) =
      Auxiliary164.Ex.joint q univ (fun i => (t i).1) (fun i => (t i).2) := by
  have hodd : ∀ i ∈ q.parityClass true, Function.update t k y i = t i := by
    intro i hi
    have hik : i ≠ k := fun h => by
      rw [ContactGraph.parityClass, Finset.mem_filter, h, hk] at hi
      exact absurd hi.2 (by decide)
    exact Function.update_of_ne hik _ _
  have he : Set.EqOn (fun i => (Function.update t k y i).1) (fun i => (t i).1)
      (q.parityClass true : Set (Fin q.n)) := fun i hi => by
    simp only [hodd i (Finset.mem_coe.mp hi)]
  unfold Auxiliary164.Ex.joint
  ext ω
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1.congr he, fun i hi => ?_⟩
    have := h2 i hi
    rwa [hodd i hi] at this
  · rintro ⟨h1, h2⟩
    refine ⟨h1.congr he.symm, fun i hi => ?_⟩
    rw [hodd i hi]
    exact h2 i hi

/-- At fixed contact labels: the omitted odd cluster is restored in the even domains other than
the neighbour, the neighbour marks are summed, and the exchange leaves the contact cost. -/
theorem fixed_bound
    (h_odd_tuple_single_cluster_exposure_exchange : ∀ (L : ℕ) (β : ℝ≥0)
    (D : Set (Fin 6 → ℤ)) (m : ℕ) (O : Fin m → Finset (Fin 6 → ℤ))
    (r : Fin m → Fin 6 → ℤ) (E : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ)
    (_hr : ∀ i, r i ∈ O i) (_hv : v ∈ E) (_hO : ∀ i, (O i : Set (Fin 6 → ℤ)) ⊆ D)
    (_hE : (E : Set (Fin 6 → ℤ)) ⊆ D) (_hd : Pairwise (fun i j => Disjoint (O i) (O j)))
    (_hOE : ∀ i, Disjoint (O i) E),
    let U := Finset.univ.biUnion O
    let config := fun (S : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (e : Bond) =>
      if ∀ x ∈ e.1, x ∈ S then ω e else false
    let odd := fun S => {ω | ∀ i, cluster (config S ω) (r i) = (O i : Set (Fin 6 → ℤ))}
    let even := fun S => {ω | cluster (config S ω) v = (E : Set (Fin 6 → ℤ))}
    let μ := percolationMeasure L β
    μ (odd D) * μ (even (D \ U)) = μ (odd D ∩ even D) ∧
      μ (odd D ∩ even D) = μ (even D) * μ (odd (D \ E)))
    {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hl : 0 < flowLambda L β) (Γ : ℝ)
    (q : ContactGraph) (r nb : Fin q.n) (hnb : q.odd nb = false)
    (hr : q.odd r = true ∨ r = nb)
    (κ : (Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) → ℝ≥0∞)
    (hκm : ∀ t k, q.odd k = false → ∀ A B B',
      κ (Function.update t k (A, B)) = κ (Function.update t k (A, B')))
    (hκs : ∀ t k, ∃ x0, ∀ A B, x0 ∉ A → κ (Function.update t k (A, B)) = 0)
    (hκo : ∀ t k, q.odd k = false → r ≠ k → ∀ A A' B B', A ⊆ A' →
      κ (Function.update t k (A, B)) ≤ κ (Function.update t k (A', B'))) :
    ∑' t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond, ∑' D : Finset (Fin 6 → ℤ),
      mergeRate L ((t nb).1 : Set (Fin 6 → ℤ)) (D : Set (Fin 6 → ℤ)) *
        (((if flowLambda L β ^ Γ ≤ normalizedVolume L β D then 1 else 0) *
          (if normalizedVolume L β (t nb).1 ≤ flowLambda L β ^ (-Γ) ∧
              attachRate L β 1 (t nb).1 ≤ flowLambda L β ^ (-3 * Γ) then 1 else 0)) * κ t) *
      ((if Disjoint D (q.oddUnion (fun i => (t i).1)) then
          percolationMeasure L β (Auxiliary164.Ex.joint q univ (fun i => (t i).1) (fun i => (t i).2)) *
            Auxiliary93.shapeProb L β (q.oddUnion (fun i => (t i).1)) D else 0) *
        ∏ j, if q.odd j = false then percolationMeasure L β (Auxiliary164.Ex.cell (univ \
          ((q.oddUnion (fun i => (t i).1) ∪ D : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)))
          (t j).1 (t j).2) else 1) ≤
    ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * Γ)) *
      ∑' t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond, κ t *
        (percolationMeasure L β (Auxiliary164.Ex.joint q univ (fun i => (t i).1) (fun i => (t i).2)) *
          ∏ j, if q.odd j = false then percolationMeasure L β (Auxiliary164.Ex.cell (univ \
            (q.oddUnion (fun i => (t i).1) : Set (Fin 6 → ℤ))) (t j).1 (t j).2) else 1) := by
  let U := fun (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) =>
    q.oddUnion (fun i => (t i).1)
  let J := fun (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) =>
    percolationMeasure L β (Auxiliary164.Ex.joint q univ (fun i => (t i).1) (fun i => (t i).2))
  let cap := fun (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) =>
    if normalizedVolume L β (t nb).1 ≤ flowLambda L β ^ (-Γ) ∧
      attachRate L β 1 (t nb).1 ≤ flowLambda L β ^ (-3 * Γ) then (1 : ℝ≥0∞) else 0
  let F := fun (D : Finset (Fin 6 → ℤ)) (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) =>
    mergeRate L ((t nb).1 : Set (Fin 6 → ℤ)) (D : Set (Fin 6 → ℤ)) *
      (((if flowLambda L β ^ Γ ≤ normalizedVolume L β D then 1 else 0) * cap t) * κ t) *
      (if Disjoint D (U t) then J t * Auxiliary93.shapeProb L β (U t) D else 0)
  let w := fun (D : Finset (Fin 6 → ℤ)) (i : Fin q.n) (x : Finset (Fin 6 → ℤ) × Finset Bond)
      (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) =>
    if q.odd i = false then percolationMeasure L β (Auxiliary164.Ex.cell (univ \
      ((U t ∪ D : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ))) x.1 x.2) else 1
  let w' := fun (i : Fin q.n) (x : Finset (Fin 6 → ℤ) × Finset Bond)
      (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) =>
    if q.odd i = false then percolationMeasure L β (Auxiliary164.Ex.cell (univ \
      (U t : Set (Fin 6 → ℤ))) x.1 x.2) else 1
  let S := Finset.univ.filter fun i => q.odd i = false ∧ i ≠ nb
  let Pi' := fun (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) =>
    ∏ i ∈ Finset.univ.erase nb, w' i (t i) t
  have hS (i : Fin q.n) (hi : i ∈ S) : q.odd i = false ∧ i ≠ nb := (Finset.mem_filter.mp hi).2
  have hU (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) (k : Fin q.n) (hk : q.odd k = false)
      (y : Finset (Fin 6 → ℤ) × Finset Bond) : U (Function.update t k y) = U t :=
    U_upd q t k hk y
  have hJ (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) (k : Fin q.n) (hk : q.odd k = false)
      (y : Finset (Fin 6 → ℤ) × Finset Bond) : J (Function.update t k y) = J t :=
    congrArg (percolationMeasure L β) (J_upd q t k hk y)
  -- restore the even domains other than the neighbour, then sum the neighbour marks
  have step2 (D : Finset (Fin 6 → ℤ)) :
      ∑' t, (∏ j, w D j (t j) t) * F D t ≤
        ∑' t, (if (t nb).2 = ∅ then Auxiliary93.shapeProb L β (U t ∪ D) (t nb).1 else 0) *
          (Pi' t * F D t) := by
    have hrep := replace_multi S (fun i => w D i) (fun i => w' i)
      (fun i x k hk y t => by simp only [w, hU t k (hS k hk).1 y])
      (fun i x k hk y t => by simp only [w', hU t k (hS k hk).1 y])
      (F D) (fun _ _ f => ∃ x0, (∀ A B, x0 ∉ A → f (A, B) = 0) ∧
        ∀ A A' B B', A ⊆ A' → f (A, B) ≤ f (A', B'))
      (fun i hi t f ⟨x0, hx, hm⟩ => by
        simp only [w, w', (hS i hi).1]
        exact restore_cells hβ (U t) D f x0 hx hm)
      (fun i _ t c f ⟨x0, hx, hm⟩ => ⟨x0, fun A B h => by simp [hx A B h],
        fun A A' B B' h => mul_le_mul_right (hm A A' B B' h) c⟩)
      (fun i hi t => by
        obtain ⟨hie, hin⟩ := hS i hi
        have hir : r ≠ i := by
          rcases hr with h | h
          · intro e
            rw [e, hie] at h
            exact absurd h (by decide)
          · rw [h]
            exact hin.symm
        obtain ⟨x0, hx0⟩ := hκs t i
        refine ⟨x0, fun A B h => ?_, fun A A' B B' h => ?_⟩
        · simp only [F, cap, Function.update_of_ne hin.symm, hU t i hie, hJ t i hie, hx0 A B h]
          simp
        · simp only [F, cap, Function.update_of_ne hin.symm, hU t i hie, hJ t i hie]
          gcongr
          exact hκo t i hie hir A A' B B' h)
    refine hrep.trans ?_
    have hsplit (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) :
        (∏ i, if i ∈ S then w' i (t i) t else w D i (t i) t) * F D t =
          w D nb (t nb) t * (Pi' t * F D t) := by
      rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ nb)]
      have hnS : nb ∉ S := fun h => (hS nb h).2 rfl
      simp only [hnS, ite_false, Pi', mul_assoc]
      congr 2
      refine Finset.prod_congr rfl fun i hi => ?_
      have hin : i ≠ nb := Finset.ne_of_mem_erase hi
      by_cases hie : q.odd i = false
      · have hiS : i ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hie, hin⟩
        simp only [hiS, ite_true]
      · have hiS : i ∉ S := fun h => hie (hS i h).1
        simp only [hiS, ite_false, w, w', hie, Bool.true_eq_false]
    simp only [hsplit]
    rw [collapse_one nb (w D nb) (fun x y t => by simp only [w, hU t nb hnb y])
      (fun t => Pi' t * F D t) (fun t A B => by
        simp only [Pi', F, cap, Function.update_self, hU t nb hnb, hJ t nb hnb,
          hκm t nb hnb A B ∅]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hin : i ≠ nb := Finset.ne_of_mem_erase hi
        simp only [w', Function.update_of_ne hin, hU t nb hnb])]
    refine tsum_le_tsum fun t => le_of_eq ?_
    congr 1
    split_ifs
    · simp only [w, hnb, ite_true]
      exact cells_sum_off L β _ _
    · rfl
  -- the exchange at the neighbour
  have step3 (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) :
      ∑' D, (if (t nb).2 = ∅ then Auxiliary93.shapeProb L β (U t ∪ D) (t nb).1 else 0) *
          (Pi' t * F D t) ≤
        ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * Γ)) *
          ((if (t nb).2 = ∅ then Auxiliary93.shapeProb L β (U t) (t nb).1 else 0) *
            (Pi' t * (κ t * J t))) := by
    by_cases hB : (t nb).2 = ∅
    swap
    · simp [hB]
    simp only [hB, ite_true]
    by_cases hc : normalizedVolume L β (t nb).1 ≤ flowLambda L β ^ (-Γ) ∧
        attachRate L β 1 (t nb).1 ≤ flowLambda L β ^ (-3 * Γ)
    swap
    · have h0 : cap t = 0 := ite_eq_right hc
      simp only [F, h0]
      simp
    have h1 : cap t = 1 := ite_eq_left hc
    have hex := exchanged_cost hL hβ hG hl Γ (U t) (t nb).1 hc.1 hc.2
      (fun D h1 h2 h3 => exchange h_odd_tuple_single_cluster_exposure_exchange L β _ _ D h1 h2 h3)
    calc _ ≤ ∑' D, (Pi' t * (κ t * J t)) * (Auxiliary93.shapeProb L β (U t) D *
            Auxiliary93.shapeProb L β (U t ∪ D) (t nb).1 *
            (if flowLambda L β ^ Γ ≤ normalizedVolume L β D then
              mergeRate L ((t nb).1 : Set (Fin 6 → ℤ)) (D : Set (Fin 6 → ℤ)) else 0)) := by
          refine tsum_le_tsum fun D => ?_
          simp only [F, h1, mul_one]
          split_ifs <;> first | (simp; done) | exact le_of_eq (by ring)
      _ = (Pi' t * (κ t * J t)) * ∑' D, (Auxiliary93.shapeProb L β (U t) D *
            Auxiliary93.shapeProb L β (U t ∪ D) (t nb).1 *
            (if flowLambda L β ^ Γ ≤ normalizedVolume L β D then
              mergeRate L ((t nb).1 : Set (Fin 6 → ℤ)) (D : Set (Fin 6 → ℤ)) else 0)) :=
          ENNReal.tsum_mul_left
      _ ≤ (Pi' t * (κ t * J t)) * (Auxiliary93.shapeProb L β (U t) (t nb).1 *
            ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * Γ))) := by
          gcongr
      _ = _ := by ring
  -- the neighbour marks restored off the retained odd clusters
  have step4 : ∑' t, ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * Γ)) *
      ((if (t nb).2 = ∅ then Auxiliary93.shapeProb L β (U t) (t nb).1 else 0) *
        (Pi' t * (κ t * J t))) =
      ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * Γ)) *
        ∑' t, κ t * (J t * ∏ j, w' j (t j) t) := by
    rw [ENNReal.tsum_mul_left]
    congr 1
    have h4 := collapse_one nb (fun x t => percolationMeasure L β
        (Auxiliary164.Ex.cell (univ \ (U t : Set (Fin 6 → ℤ))) x.1 x.2))
      (fun x y t => by simp only [hU t nb hnb y])
      (fun t => Pi' t * (κ t * J t)) (fun t A B => by
        simp only [Pi', hJ t nb hnb, hκm t nb hnb A B ∅]
        congr 1
        refine Finset.prod_congr rfl fun i hi => ?_
        have hin : i ≠ nb := Finset.ne_of_mem_erase hi
        simp only [w', Function.update_of_ne hin, hU t nb hnb])
    simp only [cells_sum_off] at h4
    rw [← h4]
    refine tsum_congr fun t => ?_
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ nb)]
    simp only [hnb, ite_true, Pi', w']
    ring
  rw [tsum_comm]
  calc _ = ∑' D, ∑' t, (∏ j, w D j (t j) t) * F D t := by
        refine tsum_congr fun D => tsum_congr fun t => ?_
        simp only [F, w, U, J, cap]
        ring
    _ ≤ ∑' D, ∑' t, (if (t nb).2 = ∅ then Auxiliary93.shapeProb L β (U t ∪ D) (t nb).1 else 0) *
          (Pi' t * F D t) := tsum_le_tsum step2
    _ = ∑' t, ∑' D, (if (t nb).2 = ∅ then Auxiliary93.shapeProb L β (U t ∪ D) (t nb).1 else 0) *
          (Pi' t * F D t) := tsum_comm
    _ ≤ _ := tsum_le_tsum step3
    _ = _ := step4

theorem sum_split {T Dt I1 I2 : Type*} (f g : T → Dt → ℝ≥0∞) (H c : T → ℝ≥0∞)
    (κ : I1 → I2 → T → ℝ≥0∞) (hc : ∀ t, c t = ∑' i, ∑' j, κ i j t) (C : ℝ≥0∞)
    (h : ∀ i j, ∑' t, ∑' D, f t D * κ i j t * g t D ≤ C * ∑' t, κ i j t * H t) :
    ∑' t, ∑' D, f t D * c t * g t D ≤ C * ∑' t, c t * H t := by
  have e1 (t : T) (D : Dt) :
      f t D * c t * g t D = ∑' i, ∑' j, f t D * κ i j t * g t D := by
    rw [hc, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun i => ?_
    rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
  have e2 (t : T) : c t * H t = ∑' i, ∑' j, κ i j t * H t := by
    rw [hc, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun i => ?_
    rw [← ENNReal.tsum_mul_right]
  calc _ = ∑' t, ∑' D, ∑' i, ∑' j, f t D * κ i j t * g t D :=
        tsum_congr fun t => tsum_congr fun D => e1 t D
    _ = ∑' t, ∑' i, ∑' D, ∑' j, f t D * κ i j t * g t D := tsum_congr fun t => tsum_comm
    _ = ∑' t, ∑' i, ∑' j, ∑' D, f t D * κ i j t * g t D :=
        tsum_congr fun t => tsum_congr fun i => tsum_comm
    _ = ∑' i, ∑' t, ∑' j, ∑' D, f t D * κ i j t * g t D := tsum_comm
    _ = ∑' i, ∑' j, ∑' t, ∑' D, f t D * κ i j t * g t D := tsum_congr fun i => tsum_comm
    _ ≤ ∑' i, ∑' j, C * ∑' t, κ i j t * H t :=
        tsum_le_tsum fun i => tsum_le_tsum fun j => h i j
    _ = C * ∑' i, ∑' j, ∑' t, κ i j t * H t := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun i => ?_
        rw [← ENNReal.tsum_mul_left]
    _ = C * ∑' t, c t * H t := by
        congr 1
        calc _ = ∑' i, ∑' t, ∑' j, κ i j t * H t := tsum_congr fun i => tsum_comm
          _ = ∑' t, ∑' i, ∑' j, κ i j t * H t := tsum_comm
          _ = _ := tsum_congr fun t => (e2 t).symm

/-- The odd leaf after its marks are summed: the bound for the masked test. -/
theorem odd_glue
    (h_odd_tuple_single_cluster_exposure_exchange : ∀ (L : ℕ) (β : ℝ≥0)
    (D : Set (Fin 6 → ℤ)) (m : ℕ) (O : Fin m → Finset (Fin 6 → ℤ))
    (r : Fin m → Fin 6 → ℤ) (E : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ)
    (_hr : ∀ i, r i ∈ O i) (_hv : v ∈ E) (_hO : ∀ i, (O i : Set (Fin 6 → ℤ)) ⊆ D)
    (_hE : (E : Set (Fin 6 → ℤ)) ⊆ D) (_hd : Pairwise (fun i j => Disjoint (O i) (O j)))
    (_hOE : ∀ i, Disjoint (O i) E),
    let U := Finset.univ.biUnion O
    let config := fun (S : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (e : Bond) =>
      if ∀ x ∈ e.1, x ∈ S then ω e else false
    let odd := fun S => {ω | ∀ i, cluster (config S ω) (r i) = (O i : Set (Fin 6 → ℤ))}
    let even := fun S => {ω | cluster (config S ω) v = (E : Set (Fin 6 → ℤ))}
    let μ := percolationMeasure L β
    μ (odd D) * μ (even (D \ U)) = μ (odd D ∩ even D) ∧
      μ (odd D ∩ even D) = μ (even D) * μ (odd (D \ E)))
    {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hl : 0 < flowLambda L β) (Γ : ℝ)
    (q : ContactGraph) (a : Fin q.n → ℕ) (r nb : Fin q.n) (hnb : q.odd nb = false)
    (hr : q.odd r = true ∨ r = nb)
    (hinc : ∀ i, ∃ e, (q.ends e).1 = i ∨ (q.ends e).2 = i)
    (Φ : LabelledTest q a)
    (hmono : ∀ η A A' ℓ v, (∀ j, q.odd j = true → A j = A' j) →
      (∀ j, q.odd j = false → A j ⊆ A' j) → Φ η A ℓ v ≤ Φ η A' ℓ v) :
    ∑' t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond, ∑' D : Finset (Fin 6 → ℤ),
      mergeRate L ((t nb).1 : Set (Fin 6 → ℤ)) (D : Set (Fin 6 → ℤ)) *
        (((if flowLambda L β ^ Γ ≤ normalizedVolume L β D then 1 else 0) *
          (if normalizedVolume L β (t nb).1 ≤ flowLambda L β ^ (-Γ) ∧
              attachRate L β 1 (t nb).1 ≤ flowLambda L β ^ (-3 * Γ) then 1 else 0)) *
          Auxiliary164.Ex.coeff L r (withCutoff L β q a Γ (fun η A ℓ v => Φ (fun j e =>
            if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v))
            (fun i => (t i).1) (fun i => (t i).2)) *
      ((if Disjoint D (q.oddUnion (fun i => (t i).1)) then
          percolationMeasure L β (Auxiliary164.Ex.joint q univ (fun i => (t i).1) (fun i => (t i).2)) *
            Auxiliary93.shapeProb L β (q.oddUnion (fun i => (t i).1)) D else 0) *
        ∏ j, if q.odd j = false then percolationMeasure L β (Auxiliary164.Ex.cell (univ \
          ((q.oddUnion (fun i => (t i).1) ∪ D : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)))
          (t j).1 (t j).2) else 1) ≤
    ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * Γ)) *
      ∑' t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond,
        Auxiliary164.Ex.coeff L r (withCutoff L β q a Γ (fun η A ℓ v => Φ (fun j e =>
            if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v))
            (fun i => (t i).1) (fun i => (t i).2) *
        (percolationMeasure L β (Auxiliary164.Ex.joint q univ (fun i => (t i).1) (fun i => (t i).2)) *
          ∏ j, if q.odd j = false then percolationMeasure L β (Auxiliary164.Ex.cell (univ \
            (q.oddUnion (fun i => (t i).1) : Set (Fin 6 → ℤ))) (t j).1 (t j).2) else 1) := by
  have key := sum_split
    (fun (t : Fin q.n → Finset (Fin 6 → ℤ) × Finset Bond) (D : Finset (Fin 6 → ℤ)) =>
      mergeRate L ((t nb).1 : Set (Fin 6 → ℤ)) (D : Set (Fin 6 → ℤ)) *
        ((if flowLambda L β ^ Γ ≤ normalizedVolume L β D then 1 else 0) *
          (if normalizedVolume L β (t nb).1 ≤ flowLambda L β ^ (-Γ) ∧
              attachRate L β 1 (t nb).1 ≤ flowLambda L β ^ (-3 * Γ) then 1 else 0)))
    (fun t D =>
      (if Disjoint D (q.oddUnion (fun i => (t i).1)) then
          percolationMeasure L β (Auxiliary164.Ex.joint q univ (fun i => (t i).1) (fun i => (t i).2)) *
            Auxiliary93.shapeProb L β (q.oddUnion (fun i => (t i).1)) D else 0) *
        ∏ j, if q.odd j = false then percolationMeasure L β (Auxiliary164.Ex.cell (univ \
          ((q.oddUnion (fun i => (t i).1) ∪ D : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)))
          (t j).1 (t j).2) else 1)
    (fun t => percolationMeasure L β (Auxiliary164.Ex.joint q univ (fun i => (t i).1) (fun i => (t i).2)) *
          ∏ j, if q.odd j = false then percolationMeasure L β (Auxiliary164.Ex.cell (univ \
            (q.oddUnion (fun i => (t i).1) : Set (Fin 6 → ℤ))) (t j).1 (t j).2) else 1)
    (fun t => Auxiliary164.Ex.coeff L r (withCutoff L β q a Γ (fun η A ℓ v => Φ (fun j e =>
            if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v))
            (fun i => (t i).1) (fun i => (t i).2))
    (fun ℓ v t => kap L β q a Γ (fun η A ℓ v => Φ (fun j e =>
            if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v) r ℓ v t)
    (fun t => coeff_split L β q a Γ _ r t)
    (ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-5 * Γ)))
    (fun ℓ v => by
      refine le_trans (le_of_eq (tsum_congr fun t => tsum_congr fun D => by ring))
        (fixed_bound h_odd_tuple_single_cluster_exposure_exchange hL hβ hG hl Γ q r nb hnb hr
          (fun t => kap L β q a Γ (fun η A ℓ v => Φ (fun j e =>
            if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v) r ℓ v t)
          (fun t k hk A B B' => kap_marks Φ r ℓ v t k hk A B B')
          (fun t k => kap_supp r ℓ v hinc _ t k)
          (fun t k hk hrk A A' B B' h => kap_mono Φ r ℓ v hβ hmono t k hk hrk A A' B B' h)))
  refine le_trans (le_of_eq (tsum_congr fun t => tsum_congr fun D => by ring)) key

end OddFirstPathSingleLeafBound
end V2
end Z6
