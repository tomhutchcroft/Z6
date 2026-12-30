module

public import Z6.Statements.Susceptibility
import Z6.Bridge.Law
import Z6.Bridge.Moments
import PercLib.Percolation.Bond.Susceptibility
import PercLib.Percolation.Bond.Intensity
import PercLib.Percolation.Bond.IntensityMonotone
import PercLib.Probability.Coupling.Monotone
import Mathlib.MeasureTheory.MeasurableSpace.NCard

/-!
# Monotonicity in the intensity

* `P_β(|K| ≥ m) ≤ P_β'(|K| ≥ m)` (the event includes `|K| = ∞`), and
* `E_β(|K| ∧ m) ≤ E_β'(|K| ∧ m)`.

Route: the bridge transports expectations of functionals of the cluster to PercLib's law, where
the monotone coupling of Bernoulli product measures (`lintegral_prodBernoulli_mono`) applies,
since the open probabilities increase with `β` and the cluster increases with the open set.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

open PercLib.Percolation.Bond

/-- Expectations of monotone measurable functionals of the cluster of the origin are
nondecreasing in the intensity. -/
theorem lintegral_cluster_mono (L : ℕ) {β β' : ℝ≥0} (h : β ≤ β')
    {Φ : Set (Fin 6 → ℤ) → ℝ≥0∞} (hΦ : Measurable Φ) (hmono : Monotone Φ) :
    ∫⁻ ω, Φ (cluster ω 0) ∂percolationMeasure L β ≤
      ∫⁻ ω, Φ (cluster ω 0) ∂percolationMeasure L β' := by
  rw [Bridge.lintegral_cluster_eq L β 0 hΦ, Bridge.lintegral_cluster_eq L β' 0 hΦ]
  exact PercLib.Probability.lintegral_prodBernoulli_mono _ _
    (fun e => intensityProfile_mono _ h e)
    (hΦ.comp (PercLib.Percolation.Bond.measurable_cluster 0))
    (fun _ _ hab => hmono (cluster_mono hab 0))

/-- For `β ≤ β'` and every `m`, `P_β(|K| ≥ m) ≤ P_β'(|K| ≥ m)`; the event `|K| ≥ m` includes `|K| =
∞`. -/
theorem percolationMeasure_tail_mono (L : ℕ) {β β' : ℝ≥0} (h : β ≤ β') (m : ℕ) :
    percolationMeasure L β {ω | (m : ℕ∞) ≤ (cluster ω 0).encard} ≤
      percolationMeasure L β' {ω | (m : ℕ∞) ≤ (cluster ω 0).encard} := by
  have hA : MeasurableSet {K : Set (Fin 6 → ℤ) | (m : ℕ∞) ≤ K.encard} :=
    measurable_encard (MeasurableSet.of_discrete : MeasurableSet (Set.Ici (m : ℕ∞)))
  have hev : ∀ μ : Measure (Bond → Bool),
      μ {ω | (m : ℕ∞) ≤ (cluster ω 0).encard} =
        ∫⁻ ω, ({K : Set (Fin 6 → ℤ) | (m : ℕ∞) ≤ K.encard}.indicator 1 : _ → ℝ≥0∞)
          (cluster ω 0) ∂μ := by
    intro μ
    exact (lintegral_indicator_one (μ := μ) (Bridge.measurable_cluster 0 hA)).symm
  rw [hev, hev]
  refine lintegral_cluster_mono L h (measurable_one.indicator hA) fun K K' hKK' => ?_
  by_cases hK : (m : ℕ∞) ≤ K.encard
  · have hK' : (m : ℕ∞) ≤ K'.encard := hK.trans (Set.encard_le_encard hKK')
    simp [Set.indicator, hK, hK']
  · simp [Set.indicator, hK]

end Z6

end
