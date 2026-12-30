module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Exit.BoxReal
public import Z6.TwoPoint.Exit.Criterion

/-!
# Exit: exposure of a cluster and its last exit

A connection at a later intensity is decomposed at the last fresh bond leaving the earlier cluster.
This bounds the later exponential moment by the earlier one.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint

/-- Source: `tp:boxexit`. -/
theorem boxExit (L : ℕ) (hL : 1 ≤ L) (β γ : ℝ≥0)
    (hs : Subcritical L β) (hle : β ≤ γ) (A : Finset Pt) (R : ℕ)
    (x y : Pt) (hx : x ∉ A) :
    let f := fun ω => exitCharge L β γ R y (clusterOff A ω x)
    Integrable f (percolationMeasure L β) ∧
    boxTau L γ R A x y ≤ ∫ ω, f ω ∂percolationMeasure L β := by
  exact Exit.boxExit_real hL hs hle A R x y hx

-- No implicit hypothesis about γ being subcritical, or about the later sum.
/-- Source: `tp:exit`. -/
theorem tiltCriterion (L : ℕ) (hL : 1 ≤ L) (β γ : ℝ≥0)
    (hs : Subcritical L β) (hle : β ≤ γ) (i : Fin 6)
    (b g : ℝ) (hg : 0 ≤ g) (hM : Summable (tilted L β i b)) :
    let χ := chiReal L β
    let κ := kappa L β γ
    let p := κ * flowG L β * χ
    let η := positiveError L β i b g
    let d₀ := 1 - p*g - p*κ*stepTilt L i b*χ*η.toReal
    let later := fun x => expWeight i b x * tau L γ x
    η < ⊤ ∧ (0 < d₀ → Summable later ∧
      (∑' x, later x) ≤ χ * ((∑' x, tilted L β i b x) + p*η.toReal) / d₀) := by
  exact ⟨Exit.error_finite hL hs i b hg hM, fun hpos =>
    Exit.criterion hL hs hle i b hg hM rfl rfl hpos⟩

end Z6.TwoPoint
end
