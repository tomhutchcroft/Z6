module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.RootedLaw
public import Z6.Spatial.SpatialReroot
public import Z6.Assembly.FutureVolumeTransport

/-! # Assembly of the spatial rerooting identities -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Rerooting identities.** For intensities `βs < βt < β_c` (times `s < t`), with `p_A(v)` the
chance that `v` joins the wired seed `A` by the later time (`futureJoinProb`): `H_0 = D_(s,t)`,
where `D_(s,t)(A) = e^s/(e^t |A|) 𝔼[|A_t| | A_s = A]` and the later cluster `A_t` of the seed is
read under the explicit conditional law of `futureJoinProb`; `Ê_s L_p = M_p(s)` and `Ê_s H_p =
M_p(t)`. -/
theorem spatial_reroot {L : ℕ} {βs βt : ℝ≥0} (hst : βs < βt)
    (hβ : (βt : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
      seedSpatialMoment L βs βt 0 A =
        susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞)) *
          ∫⁻ q, ((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a).encard : ℝ≥0∞)
            ∂((percolationMeasure L βt).prod (percolationMeasure L (βt - βs)))) ∧
    volumeBiased L βs (finLift fun A =>
        ((A.card : ℝ≥0∞) ^ 2)⁻¹ *
          ∑ u ∈ A, ∑ u' ∈ A, ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p)) =
      ENNReal.ofReal (twoPointMoment L βs p) ∧
    volumeBiased L βs (finLift (seedSpatialMoment L βs βt p)) =
      ENNReal.ofReal (twoPointMoment L βt p) := by
  exact spatial_reroot_of_inputs (fun κ hκ => future_volume_transport κ hκ) hst hβ p

end Z6
