module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.FlowVariables
import Z6.Foundations.TwoPoint
import Z6.Proofs.EntryInitialSpatialScale

/-! # Comparison of derivatives for the pivotal difference -/

public section

open MeasureTheory Filter Set
open scoped NNReal ENNReal Topology

namespace Z6
namespace Auxiliary501

/-- Comparison of two functions by their derivatives. -/
theorem ode_compare {Φ Θ : ℝ → ℝ} {y x : ℝ} (hxy : y ≤ x)
    (hΦ : ∀ b ∈ Icc y x, DifferentiableAt ℝ Φ b) (hΘ : ∀ b ∈ Icc y x, DifferentiableAt ℝ Θ b)
    (hd : ∀ b ∈ Icc y x, deriv Φ b ≤ deriv Θ b) : Φ x - Φ y ≤ Θ x - Θ y := by
  have hm : MonotoneOn (fun b => Θ b - Φ b) (Icc y x) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) ?_ ?_ ?_
    · exact fun b hb => ((hΘ b hb).sub (hΦ b hb)).continuousAt.continuousWithinAt
    · intro b hb
      rw [interior_Icc] at hb
      exact ((hΘ b ⟨hb.1.le, hb.2.le⟩).sub (hΦ b ⟨hb.1.le, hb.2.le⟩)).differentiableWithinAt
    · intro b hb
      rw [interior_Icc] at hb
      have hb' : b ∈ Icc y x := ⟨hb.1.le, hb.2.le⟩
      rw [show deriv (fun b => Θ b - Φ b) b = deriv Θ b - deriv Φ b from deriv_sub (hΘ b hb') (hΦ b hb')]
      linarith [hd b hb']
  have := hm ⟨le_rfl, hxy⟩ ⟨hxy, le_rfl⟩ hxy
  simp only at this
  linarith

/-- The derivative of `χ^(-1/2)` in the intensity. -/
theorem hasDerivAt_inv_sqrt_chi {L : ℕ} {b : ℝ} (hb0 : 0 < b)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (hd : DifferentiableWithinAt ℝ (chiReal L) (Ici 0) b) :
    HasDerivAt (fun c => (Real.sqrt (chiReal L c))⁻¹)
      (-(flowG L b * Real.sqrt (chiReal L b)) / 2) b := by
  have hχ := chiReal_pos hb
  have hda : DifferentiableAt ℝ (chiReal L) b := hd.differentiableAt (Ici_mem_nhds hb0)
  have hder : deriv (chiReal L) b = flowG L b * chiReal L b ^ 2 := by
    rw [flowG, derivWithin_of_mem_nhds (Ici_mem_nhds hb0)]
    field_simp
  have h1 := hda.hasDerivAt.sqrt hχ.ne'
  have h2 := h1.inv (Real.sqrt_pos.2 hχ).ne'
  convert h2 using 1
  have hs := Real.sq_sqrt hχ.le
  have hs0 := (Real.sqrt_pos.2 hχ).ne'
  rw [hder]
  set s := Real.sqrt (chiReal L b)
  have : chiReal L b = s ^ 2 := hs.symm
  rw [this]
  field_simp

end Auxiliary501
end Z6
