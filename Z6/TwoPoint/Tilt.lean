module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Tilt.Moment

/-!
# Tilt: exponential moments of the two-point function

The two-point function has a uniform exponential moment on the scale of the correlation length. The
proof iterates a row estimate, obtained by interpolation in the complex disk, over time steps.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint

-- Use an L¹ space for E, so the polynomial estimate is deterministic.
/-- Source: `tp:interp`. -/
theorem diskBound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] :
    ∃ K : ℝ, 0 < K ∧ ∀ (s b C : ℝ), Real.exp 50 ≤ s → 0 < b → 0 < C →
      ∀ (g : ℂ → E) (a : ℕ → E),
      (∀ z : ℂ, ‖z‖ ≤ b → HasSum (fun n => z^n • a n) (g z)) →
      Summable (fun n => ‖a n‖ * b^n) →
      (∑' n, ‖a n‖ * b^n) ≤ C * s ^ (2 / 7 : ℝ) →
      (∀ x : ℝ, |x| ≤ b * Real.exp (-100) → ‖g x‖ ≤ C * s ^ (-(45/100) : ℝ)) →
      ∀ z : ℂ, ‖z‖ ≤ b * Real.exp (-100) →
        ‖g z‖ ≤ K * C * s ^ (-(40/100) : ℝ) := by
  refine ⟨3, by norm_num, fun s b C hs hb hC g a hg ha hM hreal z hz => ?_⟩
  exact Tilt.disk_bound hs hb hC hg ha hM hreal hz

/-- Source: `tp:row`. -/
theorem tiltedRow :
    ∀ᶠ L : ℕ in atTop, ∃ C : ℝ, 0 < C ∧ ∀ᶠ s : ℝ in atTop,
      let β := intAt L s
      let ξ := len L s
      ∀ (i : Fin 6) (A v : ℝ), A ∈ Ioc (0 : ℝ) 1 →
      v ∈ Icc (0 : ℝ) (A * Real.exp (-100) / 4) →
      Summable (tilted L β i (A / ξ)) → (∑' x, tilted L β i (A / ξ) x) ≤ 2 →
      let err := fun K => expMean i (v/ξ) K *
        |Drow L β i (-(v/ξ)) K - (1 - v^2 / 12)⁻¹ * expMean i (-(v/ξ)) K|
      volumeBiased L β (fun K => ENNReal.ofReal (err K)) ≤
        ENNReal.ofReal (C * s ^ (-(40/100) : ℝ)) := by
  filter_upwards [Tilt.tilted_row] with L ⟨C, hC, h⟩
  exact ⟨C, hC, h⟩

/-- Source: `tp:tilt`. -/
theorem expMoment :
    ∀ᶠ L : ℕ in atTop, ∃ a C : ℝ, 0 < a ∧ 0 < C ∧ ∀ᶠ t : ℝ in atTop,
      let f := fun x => normalizedTwoPoint L (intAt L t) x *
        Real.exp (a * rad x / len L t)
      Summable f ∧ (∑' x, f x) ≤ C := by
  filter_upwards [Tilt.late_data, Tilt.good_step] with L ⟨hL, _, hlen, _⟩ hstep
  obtain ⟨s₀, hs₀⟩ := eventually_atTop.1 ((hlen.and hstep).and (eventually_ge_atTop 0))
  have hlen' (t : ℝ) (ht : s₀ ≤ t) : 1 ≤ len L t := (hs₀ t ht).1.1
  obtain ⟨A, hA, hinit⟩ := Tilt.good_initial hL (hs₀ s₀ le_rfl).2 hlen'
    (by linarith : s₀ ≤ s₀ + 240)
  refine ⟨A / 3, 24, div_pos hA.1 (by norm_num), by norm_num, ?_⟩
  filter_upwards [eventually_ge_atTop s₀] with t ht
  have hgood : Tilt.Good L A t := Tilt.iterate_step (by norm_num) hinit
    (fun s hs h => (hs₀ s hs).1.2 A hA h) ht
  exact Tilt.radial_sum hA.1 (zero_lt_one.trans_le (hlen' t ht)) hgood

end Z6.TwoPoint
end
