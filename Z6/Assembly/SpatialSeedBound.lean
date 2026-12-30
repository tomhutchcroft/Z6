module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Spatial.SpatialSeedBound
public import Z6.Assembly.RangeLeCorrLengthHistory
public import Z6.Assembly.SpatialReroot
public import Z6.Assembly.FutureVolumeSprinkling
public import Z6.Assembly.StoppedScaleWindow

/-! # Assembly of the spatial seed bound -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Seed bound.** Under SH, for `p ≥ 2` there is `C_p` such that for times `s < t` of the history
(the stopped history `[s₀, T]` with its entry part `[s₀/2, s₀]`) and every seed `A`, `H_p(A) ≤ C_p
G(s)⁻¹ [M_p(t) + L_p(A)]`. -/
theorem spatial_seed_bound (p : ℕ) (hp : 2 ≤ p)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βs βt : ℝ≥0, βs < βt → (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L βs → flowTime L βt ≤ T →
      ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
        seedSpatialMoment L βs βt p A ≤
          ENNReal.ofReal (C / flowG L βs) * (ENNReal.ofReal (twoPointMoment L βt p) +
            (((A.card : ℝ≥0∞) ^ 2)⁻¹ * ∑ u ∈ A, ∑ u' ∈ A,
            ENNReal.ofReal (‖latticeEuclid (u - u')‖ ^ p))) := by
  exact spatial_seed_bound_of_inputs
    (fun δ M c₀ K K' hc₀ hc₀1 => range_le_corrLength_history δ M c₀ K K' hc₀ hc₀1)
    (fun _L _βs _βt hst hβ p => spatial_reroot hst hβ p)
    (fun κ hκ => future_volume_sprinkling κ hκ)
    (fun W a hW ha δ M c₀ K K' hc₀ hc₀1 =>
      stopped_scale_window W a hW ha δ M c₀ K K' hc₀ hc₀1)
    p hp δ M c₀ K K' hc₀ hc₀1

end Z6
