module

public import Mathlib
public import Z6.Defs.Sec10
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.External.Prokhorov
public import Z6.Statements.IsISELaw
import Z6.Assembly.ChiBijection
import Z6.Proofs.CriticalWindowTestEqVolumeUnbiasedIntegral

open MeasureTheory ProbabilityTheory Filter Asymptotics
open scoped NNReal ENNReal Topology BoundedContinuousFunction Nat Classical

/-! # Exact representation of the critical-window test integral -/

public section

namespace Z6

/-- At n ≥ 2 and positive correlation length the normalizations are defined. The integral is
restricted to Z ≥ sn/ζ before taking its reciprocal. -/
theorem critical_window_test_eq_volume_unbiased_integral
    (L : ℕ) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (n : ℕ) (hn : 2 ≤ n)
    (cV cS : ℝ) (hcV : 0 < cV) (hcS : 0 < cS) (s : ℝ) (hs : 0 < s)
    (F : FiniteMeasure (EuclideanSpace ℝ (Fin 6)) →ᵇ ℝ) :
    let E := EuclideanSpace ℝ (Fin 6)
    let r := (cS / Real.sqrt cV) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (1 / 4 : ℝ) *
      (Real.log n / 2) ^ (5 / 42 : ℝ)
    let η := (Real.log n / 2) ^ (2 / 7 : ℝ) / Real.sqrt (cV * n)
    let emp := fun (S : Set (Fin 6 → ℤ)) (hS : S.Finite) =>
      ((n : ℝ)⁻¹).toNNReal • (∑ x ∈ hS.toFinset,
        show FiniteMeasure E from
          ⟨Measure.dirac (r⁻¹ • WithLp.toLp 2 (fun i => ((x i : ℤ) : ℝ))), inferInstance⟩ :
          FiniteMeasure E)
    let test := fun m : FiniteMeasure E =>
      ((m.mass : ℝ)⁻¹) * F ((zetaReal L β / n).toNNReal •
        m.map (fun x => (corrLength L β / r) • x))
    let event := {m : FiniteMeasure E | s * n / zetaReal L β ≤ (m.mass : ℝ)}
    IntegrableOn test event (biasedClusterLaw L β hξ) ∧
    η⁻¹ * (∫ ω in {ω | (cluster ω 0).Finite ∧ s * n ≤ (cluster ω 0).ncard},
      (if h : (cluster ω 0).Finite then F (emp (cluster ω 0) h) else 0)
        ∂percolationMeasure L β) =
      chiReal L β / (zetaReal L β * η) *
        ∫ m in event, test m ∂biasedClusterLaw L β hξ := by
  exact critical_window_test_eq_volume_unbiased_integral_of_inputs
    (fun L hL => chi_bijection (L := L) hL)
    L β hβ hξ n hn cV cS hcV hcS s hs F

end Z6
