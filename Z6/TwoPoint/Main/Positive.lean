module

public import Z6.TwoPoint.Defs
public import Z6.Bridge.Law
public import PercLib.Percolation.Bond.RootIndependence

/-!
# Every site is connected to the origin with positive probability

Source: proof of `main:two-point`, step 2 (the finitely many remaining sites).
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint.Main

/-- The graph of pairs with positive opening probability. -/
def support (L : ℕ) (β : ℝ≥0) : SimpleGraph Pt :=
  SimpleGraph.fromEdgeSet
    {e | 0 < PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) β e}

theorem interaction_unit_pos {L : ℕ} (hL : 1 ≤ L) (i : Fin 6) :
    0 < interaction L (Pi.single i 1) := by
  have hc : (Pi.single i 1 : Pt) ≠ 0 ∧ ∀ k, |(Pi.single i 1 : Pt) k| ≤ (L : ℤ) :=
    ⟨fun h => by simpa using congrFun h i, fun k => by
      rcases eq_or_ne k i with rfl | hk
      · simpa using hL
      · simp [hk]⟩
  unfold interaction
  rw [ite_eq_left_of_eq_true _ _ (eq_true hc)]
  have : 1 < (2 * L + 1) ^ 6 := Nat.one_lt_pow (by norm_num) (by omega)
  have h' : 0 < (2 * L + 1) ^ 6 - 1 := by omega
  positivity

theorem adj_unit {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β) (x : Pt) (i : Fin 6) :
    (support L β).Adj x (x + Pi.single i 1) := by
  rw [support, SimpleGraph.fromEdgeSet_adj]
  constructor
  · change 0 < PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) β _
    rw [PercLib.Percolation.Bond.intensityProfile_pos_iff _ hβ, Bridge.boxKernel_mk,
      add_sub_cancel_left]
    exact Real.toNNReal_pos.2 (interaction_unit_pos hL i)
  · intro h
    have := congrFun h i
    simp at this

theorem reach_line {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β) (i : Fin 6) (n : ℤ) :
    ∀ x : Pt, (support L β).Reachable x (x + n • Pi.single i 1) := by
  induction n using Int.induction_on with
  | zero => intro x; simp
  | succ n ih =>
    intro x
    have h := (ih x).trans (adj_unit hL hβ _ i).reachable
    rwa [add_assoc, ← add_one_zsmul] at h
  | pred n ih =>
    intro x
    have h1 := (adj_unit hL hβ (x + (-(n : ℤ) - 1) • Pi.single i 1) i).reachable
    rw [add_assoc, ← add_one_zsmul, sub_add_cancel] at h1
    exact (ih x).trans h1.symm

theorem reach_all {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β) (x : Pt) :
    (support L β).Reachable 0 x := by
  have h : ∀ s : Finset (Fin 6),
      (support L β).Reachable 0 (∑ i ∈ s, x i • (Pi.single i 1 : Pt)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm]
      exact ih.trans (reach_line hL hβ i (x i) _)
  have h1 := h Finset.univ
  have h2 : ∑ i, x i • (Pi.single i 1 : Pt) = x := by
    ext k
    simp [Finset.sum_apply, Pi.single_apply]
  rwa [h2] at h1

theorem tau_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : 0 < β) (x : Pt) : 0 < tau L β x := by
  have h := PercLib.Percolation.Bond.tau_pos_of_reachable
    (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) β) (reach_all hL hβ x)
  have hm : MeasurableSet {η : Config | x ∈ Z6.cluster η 0} :=
    Bridge.measurable_cluster 0 (measurableSet_mem x)
  have he : PercLib.Percolation.Bond.tau
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) β) 0 x =
      twoPoint L β x := by
    rw [twoPoint, PercLib.Percolation.Bond.tau, Bridge.percolationMeasure_eq_map,
      Measure.map_apply Bridge.measurable_toBondConfig hm]
    congr 1
    ext ω
    simp [PercLib.Percolation.Bond.conn, Bridge.cluster_toBondConfig,
      PercLib.Percolation.Bond.cluster]
  rw [he] at h
  exact ENNReal.toReal_pos h.ne' (twoPoint_ne_top L β x)

end Z6.TwoPoint.Main
end
