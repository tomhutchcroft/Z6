module

public import Z6.TwoPoint.Defs
public import Z6.Evolution.AttachmentNormalizationAux

/-!
# Elementary facts on the lattice

Euclidean lengths of sites and of allowed steps, total mass of the interaction, and measurability of
connection events. They are shared by all files of this directory.
-/

public section
open MeasureTheory
open scoped NNReal ENNReal

namespace Z6.TwoPoint

/-- The embedding of the lattice in Euclidean space respects differences. -/
theorem latticeEuclid_sub (x y : Pt) :
    latticeEuclid (x - y) = latticeEuclid x - latticeEuclid y := by
  ext i
  simp [latticeEuclid]

/-- The Euclidean length is nonnegative. -/
theorem rad_nonneg (x : Pt) : 0 ≤ rad x := norm_nonneg _

/-- The squared Euclidean length in coordinates. -/
theorem rad_sq (x : Pt) : rad x ^ 2 = ∑ i, ((x i : ℤ) : ℝ) ^ 2 := by
  rw [rad, EuclideanSpace.norm_sq_eq]
  simp [latticeEuclid]

/-- The triangle inequality for the Euclidean length. -/
theorem rad_le_add (y u : Pt) : rad y ≤ rad u + rad (y - u) := by
  rw [rad, rad, rad, latticeEuclid_sub]
  exact norm_le_norm_add_norm_sub' _ _

/-- The reverse triangle inequality for the Euclidean length. -/
theorem rad_sub_ge (x v : Pt) : rad x - rad v ≤ rad (x - v) := by
  linarith [rad_le_add x v]

/-- Each coordinate of an allowed step is at most `L`. -/
theorem abs_le_of_interaction_ne {L : ℕ} {y : Pt} (h : interaction L y ≠ 0) (i : Fin 6) :
    |y i| ≤ (L : ℤ) := by
  unfold interaction at h
  split_ifs at h with hc
  · exact hc.2 i
  · exact absurd rfl h

/-- An allowed step has length at most `√6 L`. -/
theorem rad_step {L : ℕ} {v : Pt} (hv : interaction L v ≠ 0) : rad v ≤ Real.sqrt 6 * L := by
  have h2 : rad v ^ 2 ≤ (Real.sqrt 6 * L) ^ 2 := by
    rw [rad_sq, mul_pow, Real.sq_sqrt (by norm_num)]
    calc ∑ i, ((v i : ℤ) : ℝ) ^ 2 ≤ ∑ _i : Fin 6, (L : ℝ) ^ 2 := by
          refine Finset.sum_le_sum fun i _ => ?_
          have h3 : |((v i : ℤ) : ℝ)| ≤ (L : ℝ) := by
            exact_mod_cast abs_le_of_interaction_ne hv i
          exact sq_le_sq' (abs_le.1 h3).1 (abs_le.1 h3).2
      _ = 6 * (L : ℝ) ^ 2 := by simp
  exact le_of_sq_le_sq h2 (by positivity)

/-- The interaction has total mass one, as an extended sum. -/
theorem tsum_interaction {L : ℕ} (hL : 1 ≤ L) :
    ∑' y : Pt, ENNReal.ofReal (interaction L y) = 1 := by
  have h := Auxiliary2965.rate_row L 0 hL
  simpa only [Auxiliary2965.rate, sub_zero] using h

/-- The interaction has total mass one. -/
theorem tsum_interaction_real {L : ℕ} (hL : 1 ≤ L) : ∑' y : Pt, interaction L y = 1 := by
  have h := tsum_interaction hL
  rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
    (Bridge.summable_interaction L)] at h
  exact ENNReal.ofReal_eq_one.1 h

/-- Connection of two sites is a measurable event. -/
theorem measurableSet_connected (x y : Pt) : MeasurableSet {ω : Config | y ∈ cluster ω x} :=
  Bridge.measurable_cluster x (measurableSet_mem y)

end Z6.TwoPoint
end
