module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Evolution.SpatialMassIdentities
import Z6.Assembly.MomentGenerator

/-! # Assembly of the spatial mass identities -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **The spatial mass.** Below `β_c`, `𝔰₂ = 𝔼∑_(x ∈ K)|x|² = χ ξ² = χ² S`.
The display is a definition; its only assertion is the identity `𝔰₂ = χξ² = χ²S` stated here. -/
theorem spatial_mass_identities {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (spatialSecondMoment L β).toReal = chiReal L β * xiSqReal L β ∧
    chiReal L β * xiSqReal L β = chiReal L β ^ 2 * flowS L β := by
  exact spatial_mass_identities_of_inputs @moment_generator hβ

end Z6
