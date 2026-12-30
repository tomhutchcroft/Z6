module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
import Z6.Proofs.ClockPairBridgePolynomialCycleCoefficientsAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.ClockHMassDominatesPairBridgeClosure

/-!
# Polynomial coefficients of the pair bridge clock

Extend the finite polynomial identity to all real parameters. Combine the fixed-rank estimates by
taking minima before the late data and maxima afterwards. The auxiliary module proves the exact
identity by contact switching.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary711
noncomputable section

private theorem radial (i : ℕ) : Integrable (fun r : ℝ => r ^ i) clockRadialMeasure ∧
    (∫ r, r ^ i ∂clockRadialMeasure) = cycleConst (i+2) := by
  constructor
  · unfold clockRadialMeasure
    rw [integrable_withDensity_iff_integrable_smul' (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
    simp (disch := positivity) only [ENNReal.toReal_ofReal, smul_eq_mul]
    exact (show Continuous (fun r : ℝ => 3 * (1-r)^2 * r^i) by fun_prop).integrableOn_Icc.mono_set
      Set.Ioo_subset_Icc_self
  · unfold clockRadialMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (ae_of_all _ fun _ => ENNReal.ofReal_lt_top) _]
    calc
      _ = ∫ r in (0 : ℝ)..1, 3 * r ^ i - 6 * r ^ (i+1) + 3 * r ^ (i+2) := by
        rw [intervalIntegral.integral_of_le zero_le_one, integral_Ioc_eq_integral_Ioo]
        refine setIntegral_congr_fun measurableSet_Ioo fun r _ => ?_
        simp only [smul_eq_mul, ENNReal.toReal_ofReal (by positivity : 0 ≤ 3 * (1-r)^2)]
        ring
      _ = _ := by
        simp (disch := apply Continuous.intervalIntegrable; fun_prop)
          [intervalIntegral.integral_add, intervalIntegral.integral_sub,
            intervalIntegral.integral_const_mul, integral_pow, cycleConst]
        ring_nf
        field_simp
        ring

-- H5 includes two simultaneous bounds that cannot both have zero right side.
private theorem early_positive {R L : ℕ} {β : ℝ≥0} {c C : ℝ} (hR : 2 ≤ R)
    (h : F20b.EarlyCycleSystem R (1/2) c 1 C L β) : 0 < C := by
  have m := (h.2 2 le_rfl hR).2.2.1 1 (by decide)
  have hm := m.2.2.2.2.1
  have he := m.2.2.2.2.2.1
  by_contra! hC
  have hj : 0 ≤ entryJ L := by unfold entryJ; positivity
  have hz (s : ℝ) : C * entryJ L ^ s ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg hC (Real.rpow_nonneg hj _)
  have hh := (le_add_of_nonneg_right (abs_nonneg _)).trans (hm.trans (hz _))
  have he' := (le_add_of_nonneg_right (abs_nonneg _)).trans (he.trans (hz _))
  rw [abs_nonpos_iff] at hh he'
  rw [hh, zero_sub, neg_eq_zero] at he'
  norm_num [cycleConst] at he'

end
end Auxiliary711

-- The seed closure gives positivity, and the finite cut gives the polynomial on the clock

-- rate identity directly, and for the radial moment we integrate the density directly.

end Z6
