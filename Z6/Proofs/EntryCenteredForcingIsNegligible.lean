module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8

/-!
# The centered forcing terms are negligible at entry

Conditional form: the two inputs `entry_centered_second_bias_variance_and_covariance` and
`entry_centered_spatial_curvature_gain` are premises. The bound on the additional term 2η₁ follows
from the input chain `C R η₁ + C j³ ≤ C² j² R`, since `R ≥ 1`.
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6
namespace Auxiliary602

/-- `R = 1 + log(1/j) ≥ 1`. -/
theorem one_le_entryR (L : ℕ) : 1 ≤ entryR L := by
  unfold entryR entryJ
  rw [inv_inv]
  have := Real.log_natCast_nonneg (rangeCount L)
  linarith

/-- `j ≥ 0`. -/
theorem entryJ_nonneg (L : ℕ) : 0 ≤ entryJ L := by
  unfold entryJ
  positivity

end Auxiliary602

set_option linter.unusedVariables false in
/-- Conditional on the inputs `entry_centered_second_bias_variance_and_covariance` and
`entry_centered_spatial_curvature_gain`. -/
theorem entry_centered_forcing_is_negligible_of_inputs
    (h_entry_centered_second_bias_variance_and_covariance :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let D₁ := finLift (attachRate L β 1)
      let D₂ := finLift (attachRate L β 2)
      let Z := normalizedVolume L β
      let var := secondBiasedVar L β (attachRate L β 1)
      let cov := vbCov L β (attachRate L β 1) (attachRate L β 2)
      let EZ := volumeBiasedReal L β (fun A => Z A * (D₁ A - 1) ^ 2)
      let j := entryJ L
      let R := entryR L
      eta1 L β < ⊤ ∧ eta2 L β < ⊤ ∧
      volumeMoment L β 2 < ⊤ ∧ 0 < zetaReal L β ∧
      Integrable (fun p => Z p.1 * (D₁ p.1 - 1) ^ 2) (rootedLaw L β) ∧
      Integrable (fun p => (D₁ p.1 - volumeBiasedReal L β D₁) *
        (D₂ p.1 - volumeBiasedReal L β D₂)) (rootedLaw L β) ∧
      var ≤ EZ ∧ EZ ≤ C * R * (eta1 L β).toReal + C * j ^ 3 ∧
      C * R * (eta1 L β).toReal + C * j ^ 3 ≤ C ^ 2 * j ^ 2 * R ∧
      |cov| ≤ Real.sqrt ((eta1 L β).toReal * (eta2 L β).toReal) ∧
      Real.sqrt ((eta1 L β).toReal * (eta2 L β).toReal) ≤ C * j ^ 2 * R ∧
      var + |cov| ≤ C ^ 3 * j ^ 2 * R)
    (h_entry_centered_spatial_curvature_gain :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let G := flowG L β
      let χ := chiReal L β
      let ξ2 := xiSqReal L β
      let gammaTerm := finLift fun A =>
        ((attachMoment L β A 1).toReal - G * χ * A.card) *
          ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
            ‖attachFirstMoment L β A‖ ^ 2
      let Γ := 4 * clusterAverageReal L β gammaTerm
      let F := markProfileF L β
      let J := fun z => ENNReal.ofReal (interaction L z)
      let μ := fun z => ENNReal.ofReal (normalizedTwoPoint L β z)
      let μ2 := μ ⋆ᵣ₊ μ
      let dom := (J ⋆ᵣ₊ J) ⋆ᵣ₊ (μ2 ⋆ᵣ₊ μ2)
      0 < G ∧ 0 < χ ∧ spatialSecondMoment L β < ⊤ ∧ 0 < ξ2 ∧
      Integrable (fun ω => gammaTerm (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      (∃ signed : (Fin 6 → ℤ) → ℝ, Summable signed ∧
        (∀ z, ENNReal.ofReal |signed z| ≤ ENNReal.ofReal (2 / G ^ 2) * dom z) ∧
        ∀ w, F w = (∑' z, (signed z : ℂ) * mFourier z (axisFrequency L β w)).re) ∧
      ContDiff ℝ 6 F ∧ (∀ w, |iteratedDeriv 6 F w| ≤ C) ∧
      (∀ w, |F w| ≤ C * entryJ L ^ 2) ∧
      |iteratedDeriv 2 F 0| ≤ C * entryJ L ^ (4 / 3 : ℝ) ∧
      |Γ| / (G ^ 2 * χ ^ 3 * ξ2) ≤ C * entryJ L ^ (4 / 3 : ℝ)) :
    ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧ ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let D₁ := finLift (attachRate L β 1)
      let D₂ := finLift (attachRate L β 2)
      let Z := normalizedVolume L β
      let var := secondBiasedVar L β (attachRate L β 1)
      let cov := vbCov L β (attachRate L β 1) (attachRate L β 2)
      let G := flowG L β
      let χ := chiReal L β
      let ξ2 := xiSqReal L β
      let gammaTerm := finLift fun A =>
        ((attachMoment L β A 1).toReal - G * χ * A.card) *
          ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
            ‖attachFirstMoment L β A‖ ^ 2
      let Γ := 4 * clusterAverageReal L β gammaTerm
      let j := entryJ L
      eta1 L β < ⊤ ∧ eta2 L β < ⊤ ∧
      volumeMoment L β 2 < ⊤ ∧ 0 < zetaReal L β ∧
      Integrable (fun p => Z p.1 * (D₁ p.1 - 1) ^ 2) (rootedLaw L β) ∧
      Integrable (fun p => (D₁ p.1 - volumeBiasedReal L β D₁) *
        (D₂ p.1 - volumeBiasedReal L β D₂)) (rootedLaw L β) ∧
      0 < G ∧ 0 < χ ∧ spatialSecondMoment L β < ⊤ ∧ 0 < ξ2 ∧
      Integrable (fun ω => gammaTerm (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
        (percolationMeasure L β) ∧
      var + |cov| ≤ C * j ^ 2 * entryR L ∧
      |Γ| / (G ^ 2 * χ ^ 3 * ξ2) ≤ C * j ^ (4 / 3 : ℝ) ∧
      2 * (eta1 L β).toReal ≤ C * j ^ 2 := by
  obtain ⟨Cb1, C1, hCb1, hC1, L1, hL1, H1⟩ :=
    h_entry_centered_second_bias_variance_and_covariance
  obtain ⟨Cb2, C2, hCb2, hC2, L2, -, H2⟩ := h_entry_centered_spatial_curvature_gain
  refine ⟨max Cb1 Cb2, max (C1 ^ 3) (max C2 (2 * C1)), lt_max_of_lt_left hCb1,
    lt_max_of_lt_right (lt_max_of_lt_left hC2), max L1 L2, le_max_of_le_left hL1, ?_⟩
  intro L hL β hβ hlow hhigh
  have hR := Auxiliary602.one_le_entryR L
  have hj := Auxiliary602.entryJ_nonneg L
  have hRpos : 0 < entryR L := by linarith
  have hlow1 : Cb1 * entryR L ≤ flowTime L β :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hRpos.le) hlow
  have hlow2 : Cb2 * entryR L ≤ flowTime L β :=
    le_trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hRpos.le) hlow
  have A := H1 L (le_of_max_le_left hL) β hβ hlow1 hhigh
  have B := H2 L (le_of_max_le_right hL) β hβ hlow2 hhigh
  dsimp only at A B ⊢
  obtain ⟨he1, he2, hv, hz, hI1, hI2, -, -, hEZ2, -, -, hsum⟩ := A
  obtain ⟨hG, hχ, hs, hξ, hIΓ, -, -, -, -, -, hΓ⟩ := B
  have hC1max : C1 ^ 3 ≤ max (C1 ^ 3) (max C2 (2 * C1)) := le_max_left _ _
  have hC2max : C2 ≤ max (C1 ^ 3) (max C2 (2 * C1)) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hC3max : 2 * C1 ≤ max (C1 ^ 3) (max C2 (2 * C1)) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have he : (eta1 L β).toReal ≤ C1 * entryJ L ^ 2 := by
    have h0 : 0 ≤ C1 * entryJ L ^ 3 := by positivity
    have h1 : (C1 * entryR L) * (eta1 L β).toReal ≤ (C1 * entryR L) * (C1 * entryJ L ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_left h1 (mul_pos hC1 hRpos)
  refine ⟨he1, he2, hv, hz, hI1, hI2, hG, hχ, hs, hξ, hIΓ, ?_, ?_, ?_⟩
  · refine le_trans hsum ?_
    gcongr
  · refine le_trans hΓ ?_
    gcongr
  · have hj2 : 0 ≤ entryJ L ^ 2 := by positivity
    nlinarith
end Z6
