module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters

import Z6.Assembly.BoxTruncation
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.FlowVariables
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.PathDeficitsLeClosingCycle
import all Z6.Proofs.RankOnePathDeficitLossIdentities
import Z6.Proofs.SpatialForcingDefinitionIdentity
import Z6.Proofs.SpatialForcingIdentity
import Z6.Proofs.SpatialMassFirstDerivative
import Z6.Proofs.StoppedOneLoopCoefficientsAndForcings

/-!
# Stopped one-loop loss coefficients

Combine the rank-two cycle laws with the rank-one path deficit estimates. The Fourier identity
converts the second displacement moment to two curvatures.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open scoped RealInnerProductSpace

namespace Z6

private abbrev Site := Fin 6 → ℤ

private abbrev Wave := EuclideanSpace ℝ (Fin 6)

-- Take the summability projection of the spatial forcing estimate.
private theorem displacement_summable {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) :=
  (spatial_forcing_identity_of_inputs.{0}
    (fun _ _ _ J hJ f _ hb => merger_generator_deriv J hJ f hb)
    (fun l b A x _ hE => cluster_conditioning_indep l b A x hE)
    (fun _ hl _ hb₀ hb => spatial_forcing_definition_identity hl hb₀ hb)
    box_truncation (fun _ hl _ hb => subcritical_uniform_integrability hl hb)
    (fun _ hl _ hb => spatial_mass_first_derivative_of_inputs.{0}
      (fun _ _ _ J hJ f _ hb' => merger_generator_deriv J hJ f hb')
      (fun l b A x _ hE => cluster_conditioning_indep l b A x hE)
      box_truncation (fun _ hl' _ hb' => subcritical_uniform_integrability hl' hb') hl hb)
    hL hβ₀ hβ).2.2.2.1

-- The displacement measure is atomic, so its squared-norm integral is the weighted series.
private theorem fourier_curvature {f : Site → ℝ} {F : Wave → ℂ} (hf : ∀ z, 0 ≤ f z)
    (hm : Summable f) (hs : Summable (fun z => ‖latticeEuclid z‖ ^ 2 * f z))
    (hF : ∀ k, F k = ∑' z, (f z : ℂ) * F16.latticePhase k z) :
    ContDiffAt ℝ 2 F 0 ∧
      -(Laplacian.laplacian F 0).re = ∑' z, ‖latticeEuclid z‖ ^ 2 * f z := by
  let μ : Measure Wave := Measure.sum fun z => ENNReal.ofReal (f z) • Measure.dirac (latticeEuclid z)
  have hmass : μ univ < ⊤ := by
    simp only [μ, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hf hm]
    exact ENNReal.ofReal_lt_top
  have hmoment : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ) =
      ENNReal.ofReal (∑' z, ‖latticeEuclid z‖ ^ 2 * f z) := by
    simp only [μ, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac]
    simp_rw [mul_comm (ENNReal.ofReal (f _)), ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (sq_nonneg _) (hf z)) hs).symm
  have hchar : F = charFun μ := by
    let : IsFiniteMeasure μ := ⟨hmass⟩
    funext k
    rw [hF, charFun_apply]
    unfold μ
    rw [integral_sum_measure]
    · refine tsum_congr fun z => ?_
      rw [integral_smul_measure, integral_dirac, Complex.real_smul, real_inner_comm,
        ENNReal.toReal_ofReal (hf z), F16.latticePhase, mul_comm Complex.I]
    · refine (integrable_const (μ := μ) (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      simp
  obtain ⟨hC, hΔ⟩ := Auxiliary574.curvature hmass (hmoment ▸ ENNReal.ofReal_lt_top)
  rw [hchar, hΔ, hmoment, ENNReal.toReal_ofReal (tsum_nonneg fun z => mul_nonneg (sq_nonneg _) (hf z))]
  exact ⟨hC, rfl⟩

end Z6
