module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Assembly.PhiBounds
import Z6.Proofs.PhiTimeDerivativeRayleighAux

/-!
# Positivity and logarithmic differentiability for the labelled lattice clock

The subcritical Fourier lower bound works at every frequency. For differentiability, cancel the
normalization locally to identify the product with the real Fourier sum of the two-point function,
then differentiate that sum with a bounded mark.
-/

public section

open Filter MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace
open Z6.TreeWitnesses (Site)

namespace Z6

-- Both theorems below are stated in the same context, whose last `let` they do not use.
set_option linter.unusedVariables false in
theorem labelled_clock_lattice_integral_and_derivative_c1_1
    {L : ℕ} (hL : 1 ≤ L) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6))
    (hk : ∀ β ∈ Set.Icc β₁ β₂, ‖k‖ * corrLength L β ≤ 1)
    (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖)) :
    let θ := F19.rescaledTorusFrequency 1 k
    let phase : Site → ℂ := fun d => mFourier d θ
    let μ (b : ℝ) := labelledPhasedClockH L b.toNNReal θ φ
    let logTau (b : ℝ) := Real.log (chiReal L b * phi L b.toNNReal θ)
    let Λ (b : ℝ) := derivWithin logTau (Set.Ici 0) b
    let R (b : ℝ) :=
      let β := b.toNNReal
      labelledAttachmentX L β phase φ + labelledAttachmentY L β phase φ -
        (2 * Λ b : ℝ) * clockLabelledH L β phase φ -
        labelledDomainLoss L β phase φ + labelledInternalOpening L β phase φ
    let rhs (b : ℝ) :=
      let β := b.toNNReal
      (2 * Λ b : ℝ) * μ b + (switchingFactor L β : ℂ) *
        labelledPhasedClockH L β θ (clockGeneratorTest φ) +
        (cycleUnitU L β 3 : ℂ) * clockPhasedSource L β φ k + R b
    (∀ β ∈ Set.Icc β₁ β₂,
      0 < chiReal L β * phi L β θ) := by
  intro θ _ _ _ _ _ _ β hβ
  have hb := (ENNReal.coe_le_coe.mpr hβ.2).trans_lt hβ₂
  obtain ⟨_, _, hpos, hle⟩ := phi_bounds hL hb θ
  exact mul_pos (chiReal_pos (by simpa using hb)) (hpos.trans_le hle)

set_option linter.unusedVariables false in
theorem labelled_clock_lattice_integral_and_derivative_c1_2
    {L : ℕ} (hL : 1 ≤ L) {β₁ β₂ : ℝ≥0}
    (hβ₁ : 0 < β₁) (hβ₁₂ : β₁ ≤ β₂) (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6))
    (hk : ∀ β ∈ Set.Icc β₁ β₂, ‖k‖ * corrLength L β ≤ 1)
    (φ : ℕ → ℂ) (hφ : BddAbove (Set.range fun N => ‖φ N‖)) :
    let θ := F19.rescaledTorusFrequency 1 k
    let phase : Site → ℂ := fun d => mFourier d θ
    let μ (b : ℝ) := labelledPhasedClockH L b.toNNReal θ φ
    let logTau (b : ℝ) := Real.log (chiReal L b * phi L b.toNNReal θ)
    let Λ (b : ℝ) := derivWithin logTau (Set.Ici 0) b
    let R (b : ℝ) :=
      let β := b.toNNReal
      labelledAttachmentX L β phase φ + labelledAttachmentY L β phase φ -
        (2 * Λ b : ℝ) * clockLabelledH L β phase φ -
        labelledDomainLoss L β phase φ + labelledInternalOpening L β phase φ
    let rhs (b : ℝ) :=
      let β := b.toNNReal
      (2 * Λ b : ℝ) * μ b + (switchingFactor L β : ℂ) *
        labelledPhasedClockH L β θ (clockGeneratorTest φ) +
        (cycleUnitU L β 3 : ℂ) * clockPhasedSource L β φ k + R b
    (∀ β ∈ Set.Icc β₁ β₂,
      DifferentiableWithinAt ℝ logTau (Set.Ici 0) β) := by
  intro θ _ _ _ _ _ _ β hβ
  have hb := (ENNReal.coe_le_coe.mpr hβ.2).trans_lt hβ₂
  have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hg (z : Site) : ‖(mFourier z θ).re‖ ≤ 1 := Auxiliary23.abs_re_mFourier_le θ z
  have hd := (Auxiliary825.hasDerivWithinAt_marked hL hb hg).differentiableWithinAt
  have ht : DifferentiableWithinAt ℝ (fun b : ℝ => chiReal L b * phi L b.toNNReal θ)
      (Set.Ici 0) (β : ℝ) := by
    refine hd.congr_of_eventuallyEq_of_mem ?_ β.coe_nonneg
    filter_upwards [mem_nhdsWithin_of_mem_nhds
      ((ENNReal.continuous_ofReal.tendsto (β : ℝ)).eventually (gt_mem_nhds hb'))] with b h
    rw [Auxiliary23.phi_eq_tsum h θ, chiReal_coe]
    exact mul_div_cancel₀ _ (chiReal_pos h).ne'
  have hpos := labelled_clock_lattice_integral_and_derivative_c1_1 hL hβ₁ hβ₁₂ hβ₂ k hk φ hφ β hβ
  exact ht.log (by simpa only [Real.toNNReal_coe] using hpos.ne')

end Z6
