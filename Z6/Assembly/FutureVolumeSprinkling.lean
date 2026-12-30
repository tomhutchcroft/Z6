module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Evolution.FutureVolumeSprinkling
import Z6.Assembly.ChiBijection
import Z6.Assembly.FlowGFlowVBounds

/-! # Sprinkling bound for future volume -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The norms use the cluster marginal of rootedLaw, which is the volume-biased law. -/
theorem future_volume_sprinkling
    (κ : ℝ) (hκ : κ < 1) :
  ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
    (∀ b : ℝ≥0, βs ≤ b → b ≤ βt → |gRate L b| ≤ κ) →
      let Site := Fin 6 → ℤ
      let D := fun b c A => (seedSpatialMoment L b c 0 A).toReal
      let Dinf := eLpNorm (fun p => finLift (D βs βt) p.1) ⊤ (rootedLaw L βs)
      (∀ A : Finset Site, A.Nonempty → ∀ v : Site,
        let term := fun w : Site =>
          (∑ a ∈ A, interaction L (w - a)) * (twoPoint L βt (v - w)).toReal
        Summable term ∧
        futureJoinProb L βs βt A v ≤
          (if v ∈ A then 1 else 0) + ENNReal.ofReal (((βt : ℝ) - βs) * ∑' w, term w)) ∧
      (∀ A : Finset Site, A.Nonempty →
        seedSpatialMoment L βs βt 0 A < ⊤ ∧
        D βs βt A ≤ chiReal L βs / chiReal L βt +
          chiReal L βs * ((βt : ℝ) - βs)) ∧
      chiReal L βs / chiReal L βt + chiReal L βs * ((βt : ℝ) - βs) ≤ C / flowG L βs ∧
      Dinf ≤ ENNReal.ofReal (C / flowG L βs) := by
  exact future_volume_sprinkling_of_inputs @chi_bijection @flowG_flowV_bounds κ hκ

end Z6
