module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Lower.Tails
public import Z6.TwoPoint.Lower.Loss
public import Z6.TwoPoint.Lower.Late

/-!
# Lower: the lower bound on the merger law, and two integral bounds

Harris positivity and the total mass of the pair loss, the lower bound by the independent smoothing,
and the elementary bounds used in the integration in time.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint

/-- Source: `tp:loss`. -/
theorem totalLoss (L : ℕ) (β : ℝ≥0) (hs : Subcritical L β)
    (x : Pt) :
    (∀ z, 0 ≤ pairLoss L β x z) ∧ Summable (pairLoss L β x) ∧
    ∀ Y : ℝ, 0 < Y → (∑' z, pairLoss L β x z) ≤
      1 / (2 * Y) + Y^2 * (zetaReal L β / chiReal L β)^2 * tau L β x :=
  ⟨Lower.pairLoss_nonneg L β x, Lower.summable_pairLoss hs x,
    fun _ hY => Lower.tsum_pairLoss_le hs x hY⟩

/-- Source: `tp:lower`. -/
theorem smoothLower :
    EventuallyThin fun L α C t =>
      let β := intAt L t
      let d := t ^ (-α)
      ∀ x, 3 * Real.sqrt 6 * L < rad x → Real.sqrt d ≤ rad x / len L t →
        ∀ D : ℝ, 0 < D → (∀ u, rad x / 3 ≤ rad u → scaledMu L β u ≤ D) →
        gaussSmoothing L β d x - C * t^(-(α/128)) * (1+D) ≤ scaledSigma L β x :=
          Lower.smoothLower_proof

/-- Source: `tp:tails`. -/
theorem integrateBounds :
    (∀ b c : ℝ, 0 < b → 0 < c →
      let η := b / (2*(4+b))
      ∃ C k : ℝ, 0 < C ∧ 0 < k ∧ ∀ t ≥ (1 : ℝ), ∀ z : ℝ, 0 < z →
        min (t^4*z*Real.exp (-c*z)) (t^(-b)*(1+z^4)) ≤
          C * t^(-(b/2)) * envelope η k z) ∧
    (∀ η k : ℝ, 0 < η → 0 < k → ∃ C : ℝ, 0 < C ∧
      ∀ (a u : ℝ) (ρ : ℝ → ℝ), a ≤ u →
      (∀ t ∈ Icc a u, 0 < ρ t ∧ ContDiffAt ℝ 1 ρ t ∧
        deriv (fun s => Real.log (ρ s)) t ≤ -(1/3 : ℝ)) →
      (∫ t in a..u, envelope η k (ρ t)) ≤
        C * min ((ρ a)^η) (Real.exp (-k * ρ u / 2))) :=
  ⟨Lower.min_le_envelope, Lower.integral_envelope_le⟩

end Z6.TwoPoint
end
