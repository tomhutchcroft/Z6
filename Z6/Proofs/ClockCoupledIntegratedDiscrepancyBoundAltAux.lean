module

public import Z6.Proofs.ClockCoupledIntegratedDiscrepancyBoundAux
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-! # Fixed error shapes on the stopped clock window -/

public section

open scoped NNReal ENNReal

namespace Z6

open Auxiliary708

lemma aux36_unit_error_mono (S : List ErrorShape) (m : ℕ) {x y : ℝ}
    (hx : 0 ≤ x) (hxy : x ≤ y) :
    clockAdmissibleError (S.map unitError) m x ≤
      clockAdmissibleError (S.map unitError) m y := by
  induction S with
  | nil => simp [clockAdmissibleError]
  | cons p S ih =>
    simp only [List.map_cons, clockAdmissibleError, List.sum_cons] at ih ⊢
    apply add_le_add _ ih
    have hbase : 0 ≤ (p.2.1 : ℝ) := zero_le_one.trans p.2.1.property
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hx hxy p.2.2.property.le) (by dsimp [unitError]; positivity)

lemma aux36_unit_error_nonneg (S : List ErrorShape) (m : ℕ) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ clockAdmissibleError (S.map unitError) m x := by
  apply List.sum_nonneg
  intro r hr
  obtain ⟨e, he, rfl⟩ := List.mem_map.mp hr
  obtain ⟨p, _, rfl⟩ := List.mem_map.mp he
  have hbase : 0 ≤ (p.2.1 : ℝ) := zero_le_one.trans p.2.1.property
  change 0 ≤ 1 * (m : ℝ) ^ (p.1 : ℝ) * (p.2.1 : ℝ) ^ m * x ^ (p.2.2 : ℝ)
  positivity

lemma aux36_lambda_antitone {L : ℕ} (hL : 1 ≤ L) {δ M T a b : ℝ}
    (hδ : δ ≤ 1e-8) (hStopped : ClockStoppedBounds L δ M (entryS0 L) T)
    (ha : 0 ≤ a) (hab : a ≤ b) (hbcrit : ENNReal.ofReal b < criticalIntensity L)
    (hpos : ∀ x ∈ Set.Icc a b, 0 < flowLambda L x)
    (hwindow : ∀ x ∈ Set.Icc a b, entryS0 L ≤ flowTime L x ∧ flowTime L x ≤ T) :
    AntitoneOn (flowLambda L) (Set.Icc a b) := by
  refine (Auxiliary774.lam_window hL ha hab hbcrit hpos ?_).1.antitoneOn
  intro x hx
  have hxcrit := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hbcrit
  obtain ⟨hlo, hhi⟩ := hwindow x hx
  have hd := (abs_le.mp (hStopped.1.2.2.2 x (ha.trans hx.1) hxcrit hlo hhi).2.2.1).2
  have hp : 0 < flowLambda L x ^ 2 := pow_pos (hpos x hx) 2
  have hquot : timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 ≤ -10 := by
    linarith only [hd, hδ]
  have := (div_le_iff₀ hp).mp hquot
  linarith

end Z6
