module

public import Z6.TwoPoint.Defs
public import Z6.TwoPoint.Contact.Final

/-!
# Contact: the contact between two clusters against its Gaussian smoothing

The mean square error of the smoothing is `O(d²)` at late times, with `d = t^{-α}`. This gives the
pinned test and the upper bound on the merger law by two independent displacements.
-/

@[expose] public noncomputable section
open MeasureTheory Filter Asymptotics Set UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate Classical

namespace Z6.TwoPoint

/-- Source: `tp:square`. -/
theorem contactSquare :
    EventuallyThin fun L α C t =>
      let d := t ^ (-α)
      contactSqErr L (intAt L t) d ≤ ENNReal.ofReal (C * d^2) := by
  exact Contact.contactSquare_proof

/-- Source: `tp:pin`. -/
theorem pinTest :
    EventuallyThin fun L α C t =>
      let β := intAt L t
      let d := t ^ (-α)
      let h := d ^ (1/4 : ℝ)
      ∀ x, len L t ^ 6 / (contactMult L β * chiReal L β) *
        pinnedMean L β x (fun A B => if BothLarge L β h A B then
          |rescaledContact L β A B - approxContact L β d A B| else 0) ≤ C * d / h^2 := by
  exact Contact.pinTest_proof

/-- Source: `tp:smooth`. -/
theorem smoothUpper :
    EventuallyThin fun L α C t =>
      let β := intAt L t
      let d := t ^ (-α)
      ∀ x, |gaussSmoothing L β d x - smoothKernelH d (rad x / len L t)| ≤
        C / d^6 * t ^ (-(1/40) : ℝ) ∧
      (3 * Real.sqrt 6 * L < rad x → ∀ D : ℝ, 0 < D →
        (∀ u, rad x / 3 ≤ rad u → scaledMu L β u ≤ D) →
        scaledSigma L β x ≤ gaussSmoothing L β d x + C * t^(-(α/16)) * (1+D)) := by
  exact Contact.smoothUpper_proof

end Z6.TwoPoint
end
