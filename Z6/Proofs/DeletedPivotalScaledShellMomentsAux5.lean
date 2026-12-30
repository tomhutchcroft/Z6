module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Bridge.Moments
public import Z6.Evolution.DeficitPositivity
public import Z6.Evolution.DeficitPositivityAux
public import Z6.Evolution.MarkedAttachmentMeansAux
public import Z6.Proofs.DeletedPivotalScaledShellMomentsAux4

/-! # Integral moment bounds for the deleted pivotal scaled shell moments -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6.Auxiliary529

theorem measurable_encard_clusterOff' (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) :
    Measurable (fun ω : Bond → Bool => ((clusterOff S ω u).encard : ℝ≥0∞)) :=
  Z6.Bridge.measurable_coe_encard.comp (Z6.Auxiliary47.measurable_clusterOff' S u)

theorem moment_mul_le (L : ℕ) (β : ℝ≥0) (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ)
    (p : ℕ) (zt : ℝ) (hzt : 0 < zt) :
    (∫⁻ ω, ((clusterOff S ω u).encard : ℝ≥0∞) *
        ENNReal.ofReal ((1 + ((clusterOff S ω u).encard : ℝ≥0∞).toReal / zt) ^ p)
        ∂percolationMeasure L β) ≤
      ENNReal.ofReal (2 ^ p) *
        (Z6.offMoment L β S 1 u + ENNReal.ofReal ((zt ^ p)⁻¹) * Z6.offMoment L β S (p + 1) u) := by
  have hm := measurable_encard_clusterOff' S u
  calc (∫⁻ ω, ((clusterOff S ω u).encard : ℝ≥0∞) *
        ENNReal.ofReal ((1 + ((clusterOff S ω u).encard : ℝ≥0∞).toReal / zt) ^ p)
        ∂percolationMeasure L β)
      ≤ (∫⁻ ω, ENNReal.ofReal (2 ^ p) *
          (((clusterOff S ω u).encard : ℝ≥0∞) +
            ENNReal.ofReal ((zt ^ p)⁻¹) * ((clusterOff S ω u).encard : ℝ≥0∞) ^ (p + 1))
          ∂percolationMeasure L β) :=
        lintegral_mono fun ω => mul_ofReal_pow_le _ p zt hzt
    _ = ENNReal.ofReal (2 ^ p) *
          ((∫⁻ ω, ((clusterOff S ω u).encard : ℝ≥0∞) ∂percolationMeasure L β) +
            ENNReal.ofReal ((zt ^ p)⁻¹) *
              (∫⁻ ω, ((clusterOff S ω u).encard : ℝ≥0∞) ^ (p + 1)
                ∂percolationMeasure L β)) := by
        rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
          lintegral_add_left hm, lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (2 ^ p) *
        (Z6.offMoment L β S 1 u + ENNReal.ofReal ((zt ^ p)⁻¹) * Z6.offMoment L β S (p + 1) u) := by
        unfold Z6.offMoment
        simp only [pow_one]

end Z6.Auxiliary529

end
