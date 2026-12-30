module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Foundations.FlowVariables
import Z6.Bridge.Critical
import PercLib.Percolation.Bond.SubcriticalAnalyticity

/-!
# Definition of the spatial forcing

The identity characterizing the scalar `F_S` by the second derivative it represents; the needed
positivity of `G` comes from PercLib's strict monotonicity of the susceptibility with positive
derivative.
-/

public section

open Filter MeasureTheory Set UnitAddTorus
open scoped ENNReal NNReal Topology

namespace Z6
namespace Auxiliary864

private theorem deriv_chiReal_pos {L : ℕ} (hL : 1 ≤ L) {β : ℝ}
    (hβ0 : 0 < β) (hβ : ENNReal.ofReal β < criticalIntensity L) :
    0 < deriv (chiReal L) β := by
  have hdiag : ∀ x, Bridge.boxKernel L s(x, x) = 0 := by
    intro x
    rw [Bridge.boxKernel_mk, sub_self]
    have : interaction L 0 = 0 := by simp [interaction]
    simp [this]
  have hJ0 : Bridge.boxKernel L ≠ 0 := by
    intro h
    have h1 : Bridge.boxKernel L s(0, Pi.single 0 1) = 0 := by rw [h]; rfl
    rw [Bridge.boxKernel_mk, sub_zero] at h1
    have h3 := Foundations.interaction_single_pos hL
    rw [Real.toNNReal_eq_zero] at h1
    exact absurd h3 (not_lt.2 h1)
  have key := PercLib.Percolation.Bond.strictMonoOn_and_deriv_pos_toReal_chi_of_transitive
    (Bridge.boxKernel L) hdiag hJ0 (Bridge.boxKernel_transitive L)
    (Bridge.boxKernel_summable L) (0 : Fin 6 → ℤ)
  have hfun : chiReal L = fun b : ℝ => (PercLib.Percolation.Bond.chi
      (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) 0).toReal := by
    funext b
    rw [chiReal, Bridge.susceptibility_eq_chi]
  rw [hfun]
  refine key.2 β ⟨hβ0, ?_⟩
  rw [← Bridge.criticalIntensity_eq_rootCriticalIntensity]
  simpa [ENNReal.ofReal] using hβ

end Auxiliary864

/-- Use positive subcritical intensity, since the spatial mass and S vanish at zero.
Characterize the scalar F_S by the second derivative it represents. -/
theorem spatial_forcing_definition_identity {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
    let denom := flowG L β ^ 2 * chiReal L β ^ 2 * s₂ β
    (∀ᶠ b in 𝓝[Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Ici 0) b) →
    DifferentiableWithinAt ℝ (derivWithin s₂ (Ici 0)) (Ici 0) β →
    spatialSecondMoment L β < ⊤ ∧ susceptibility L β < ⊤ ∧
    0 < denom ∧ 0 < flowS L β ∧
    s₂ β = chiReal L β * corrLength L β ^ 2 ∧
    s₂ β = chiReal L β ^ 2 * flowS L β ∧
    HasDerivWithinAt (flowTime L) (flowG L β * chiReal L β) (Ici 0) β ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Ici 0) β ∧
    uRate L β = timeDeriv L (fun b => Real.log (flowS L b)) β ∧
    ∀ F_S : ℝ,
      F_S = derivWithin (derivWithin s₂ (Ici 0)) (Ici 0) β / denom - 6 - 4 * uRate L β ↔
        HasDerivWithinAt (derivWithin s₂ (Ici 0))
          ((F_S + 6 + 4 * uRate L β) * denom) (Ici 0) β := by
  intro s₂ denom hev hd2
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hβr : (0 : ℝ) < β := NNReal.coe_pos.2 hβ0
  have hχpos : 0 < chiReal L β := chiReal_pos hβ'
  have hGd : 0 < deriv (chiReal L) (β : ℝ) := Auxiliary864.deriv_chiReal_pos hL hβr hβ'
  have hχdiff : DifferentiableAt ℝ (chiReal L) (β : ℝ) :=
    differentiableAt_of_deriv_ne_zero hGd.ne'
  have hGpos : 0 < flowG L β := by
    rw [flowG_eq_deriv L hβr]
    positivity
  have hs2pos : 0 < s₂ β := by
    have : 0 < (spatialSecondMoment L (β : ℝ).toNNReal).toReal := by
      rw [Real.toNNReal_coe]
      exact ENNReal.toReal_pos (spatialSecondMoment_pos hL hβ0).ne'
        (spatialSecondMoment_lt_top hβ).ne
    exact this
  have hden : 0 < denom := by positivity
  have hS : 0 < flowS L β := flowS_pos hL hβr hβ'
  have hs2d : DifferentiableWithinAt ℝ s₂ (Ici 0) β :=
    hev.self_of_nhdsWithin (show (β : ℝ) ∈ Ici (0 : ℝ) from hβr.le)
  have hU : UniqueDiffWithinAt ℝ (Ici (0 : ℝ)) β := uniqueDiffOn_Ici 0 β hβr.le
  have hflowS : flowS L = fun b => s₂ b / chiReal L b / chiReal L b := rfl
  have hSd : DifferentiableWithinAt ℝ (flowS L) (Ici 0) β := by
    rw [hflowS]
    exact (hs2d.div hχdiff.differentiableWithinAt hχpos.ne').div
      hχdiff.differentiableWithinAt hχpos.ne'
  refine ⟨spatialSecondMoment_lt_top hβ, susceptibility_lt_top hβ, hden, hS, ?_, ?_, ?_, ?_,
    rfl, ?_⟩
  · have hxi : 0 ≤ xiSqReal L β := div_nonneg ENNReal.toReal_nonneg hχpos.le
    rw [corrLength, Real.sq_sqrt hxi]
    have : xiSqReal L β = s₂ β / chiReal L β := rfl
    rw [this]
    field_simp
  · have : flowS L β = s₂ β / chiReal L β / chiReal L β := rfl
    rw [this]
    field_simp
  · have h := (hχdiff.hasDerivAt.log hχpos.ne').hasDerivWithinAt (s := Ici 0)
    have hG : flowG L β * chiReal L β = deriv (chiReal L) (β : ℝ) / chiReal L β := by
      rw [flowG_eq_deriv L hβr]
      field_simp
    rw [hG]
    exact h
  · exact (hSd.log hS.ne')
  · intro F
    have hd : HasDerivWithinAt (derivWithin s₂ (Ici 0))
        (derivWithin (derivWithin s₂ (Ici 0)) (Ici 0) β) (Ici 0) β := hd2.hasDerivWithinAt
    constructor
    · intro hF
      have : (F + 6 + 4 * uRate L β) * denom =
          derivWithin (derivWithin s₂ (Ici 0)) (Ici 0) β := by
        rw [hF]
        field_simp
        ring
      rw [this]
      exact hd
    · intro hF
      have := hF.derivWithin hU
      have h2 := hd.derivWithin hU
      have h3 : (F + 6 + 4 * uRate L β) * denom =
          derivWithin (derivWithin s₂ (Ici 0)) (Ici 0) β := by
        rw [← this, h2]
      field_simp at h3 ⊢
      linarith

end Z6

end
