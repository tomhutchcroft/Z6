module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Evolution.MarkedAttachmentMeans
import Z6.Assembly.MomentGenerator
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.SpatialMassIdentities

/-! # Means of the attachment rates under the marked laws -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Means of `D₁`, `D₂` under the marked laws.** Below `β_c`, `Ê^[2] D₁ = Ê D₂ = 1 + γ_V/3` and `Ê
D₁ = 1`. -/
theorem marked_attachment_means {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    secondBiasedMean L β (attachRate L β 1) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 2)) = 1 + vRate L β / 3 ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 := by
  exact marked_attachment_means_of_inputs
    @moment_generator @cluster_conditioning_indep @spatial_mass_identities hL hβ

end Z6
