module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Proofs.SigmaOffLeInteractionMuConvolution
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Assembly.TwoPointDerivPivotal
import Z6.Foundations.ClusterConditioning

/-! # Assembly of the deleted-set convolution bound -/

public section

open scoped NNReal ENNReal

namespace Z6

theorem sigmaOff_le_interaction_mu_convolution (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) :
    Summable (fun x : (Fin 6 → ℤ) => (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y)) * normalizedTwoPoint L β (v - u - x)) ∧
    sigmaOff L β U u v ≤ (flowG L β)⁻¹ *
      (∑' x : (Fin 6 → ℤ), (∑' y : Fin 6 → ℤ, interaction L y * normalizedTwoPoint L β (x - y)) * normalizedTwoPoint L β (v - u - x)) := by
  exact sigmaOff_le_interaction_mu_convolution_of_inputs
    (fun L hL β hβ => entry_pivotal_pointwise_inequalities (L := L) (β := β) hL hβ)
    (fun L hL β hβ x => twoPoint_deriv_pivotal (L := L) (β := β) hL hβ x)
    (fun L β A x E hE => cluster_conditioning_indep L β A x hE)
    L hL β hβ U u v

end Z6
