module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.Defs.Entry
import Z6.Proofs.RootedTestInterpolatedTreeNormAux

/-!
# Measure-level lemmas for the earlier exploration rate assembly

The normalised exploration rate is a constant multiple of the unnormalised one, and the mass-one
pairing bound for a test below a height.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1930

theorem rateNorm_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (βy : ℝ≥0)
    (g : (Fin 6 → ℤ) → ℝ≥0∞) (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    explorationRateNorm L βy β g C w =
      ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 3) * explorationRate L βy g C w := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hχenn : ENNReal.ofReal (chiReal L β) = susceptibility L β := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  unfold explorationRateNorm
  rw [← hχenn, ← ENNReal.ofReal_pow hχ.le,
    ← ENNReal.ofReal_div_of_pos (pow_pos hχ 3)]

theorem eLpNorm_rateNorm_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (βy : ℝ≥0) (g : (Fin 6 → ℤ) → ℝ≥0∞) (p Z : ℝ≥0∞)
    (hU : eLpNorm (fun z : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => explorationRate L βy g z.1 z.2) p
        (rootedLaw L β) ≤ Z) :
    eLpNorm (fun z : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => explorationRateNorm L βy β g z.1 z.2) p
        (rootedLaw L β) ≤
      ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 3) * Z := by
  have h : (fun z : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => explorationRateNorm L βy β g z.1 z.2) =
      fun z => ENNReal.ofReal (corrLength L β ^ 6 / chiReal L β ^ 3) *
        explorationRate L βy g z.1 z.2 := funext fun z => rateNorm_eq hβ βy g z.1 z.2
  rw [h, eLpNorm_const_mul_ennreal (Auxiliary343.aestronglyMeasurable_rootedLaw L β _)]
  exact mul_le_mul' le_rfl hU

theorem pairing_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : (Fin 6 → ℤ) → ℝ≥0∞) (h : ℝ) (hg : ∀ x, g x ≤ ENNReal.ofReal h) :
    ∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v ≤ ENNReal.ofReal h := by
  calc ∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v
      ≤ ∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * ENNReal.ofReal h :=
        tsum_le_tsum fun v => mul_le_mul' le_rfl (hg v)
    _ = (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v)) * ENNReal.ofReal h :=
        ENNReal.tsum_mul_right
    _ = ENNReal.ofReal h := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L β)
          (summable_normalizedTwoPoint hβ), tsum_normalizedTwoPoint hβ]
        simp

theorem pairing_le' {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : (Fin 6 → ℤ) → ℝ≥0∞) (M : ℝ≥0∞) (hg : ∀ x, g x ≤ M) :
    ∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v ≤ M := by
  calc ∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v
      ≤ ∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * M :=
        tsum_le_tsum fun v => mul_le_mul' le_rfl (hg v)
    _ = (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v)) * M :=
        ENNReal.tsum_mul_right
    _ = M := by
        rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L β)
          (summable_normalizedTwoPoint hβ), tsum_normalizedTwoPoint hβ]
        simp

theorem le_eLpNorm_top_count (g : (Fin 6 → ℤ) → ℝ≥0∞) (x : Fin 6 → ℤ) :
    g x ≤ eLpNorm g ⊤ Measure.count := by
  rw [eLpNorm_exponent_top (measurable_of_countable g).aestronglyMeasurable, eLpNormEssSup_count]
  exact le_iSup (fun a => ‖g a‖ₑ) x

theorem lt_top_of_eLpNorm_one (g : (Fin 6 → ℤ) → ℝ≥0∞) (hg : eLpNorm g 1 Measure.count < ⊤)
    (x : Fin 6 → ℤ) : g x < ⊤ := by
  refine lt_of_le_of_lt ?_ hg
  rw [eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable g).aestronglyMeasurable, lintegral_count]
  exact le_tsum (fun v => ‖g v‖ₑ) x

theorem eLpNorm_toReal_eq (g : (Fin 6 → ℤ) → ℝ≥0∞) (hg : ∀ x, g x < ⊤) (p : ℝ≥0∞) :
    eLpNorm (fun x => (g x).toReal) p Measure.count = eLpNorm g p Measure.count := by
  refine eLpNorm_congr_eNorm_ae (measurable_of_countable _).aestronglyMeasurable
    (measurable_of_countable _).aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hg x).ne, eNorm_eq_self]

end Auxiliary1930
end Z6
