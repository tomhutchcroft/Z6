module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Proofs.DoubleMarkedCycleSeededRegionV2
public import Z6.Assembly.SmallClusterSeededCycleAndPath

/-! # Assembly of the seeded-region bound for the doubly marked cycle -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- Resolving one mark into the cut pieces gives one summand for each position different from the
doubly marked position.
δ ≤ 10⁻⁸, the Sec. 5 standing hypothesis, as its inputs carry it. -/
theorem double_marked_cycle_seeded_region (r : ℕ) [NeZero r] (hr : 6 ≤ r) (he : Even r) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let cycle := fun (a : Fin r → ℕ) (test : (Fin r → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              rootBracket L β (fun ω K =>
                ∑' q : cycleTuples r ω K, cycleWeight L q.val *
                  (∏ j, ((q.val j).encard : ℝ≥0∞) ^ a j) * test q.val) /
                ENNReal.ofReal (cycleUnitU L β r * zetaReal L β ^ (((∑ j, a j : ℕ) : ℤ) - 2))
        let lam := flowLambda L β
        let ν := γ / 64
        let H := fun q : Fin r → Set (Fin 6 → ℤ) => ⋃ j : {j : Fin r // j ≠ 0}, q j
        let region := fun q : Fin r → Set (Fin 6 → ℤ) =>
          lam ^ ν ≤ normalizedVolume L β (H q) ∧ normalizedVolume L β (q 0) ≤ lam ^ (-ν)
        let small := fun q : Fin r → Set (Fin 6 → ℤ) => ∃ j, normalizedVolume L β (q j) < lam ^ γ
        let seeded := ∑ j : {j : Fin r // j ≠ 0},
          cycle (markVector [0, j.val])
            (fun q => if small q then 1 else 0)
        (∀ q, region q → ((q 0).encard : ℝ≥0∞) ^ 2 ≤ ENNReal.ofReal (lam ^ (-ν - ν)) *
          ((q 0).encard : ℝ≥0∞) * ((H q).encard : ℝ≥0∞)) ∧
        cycle (markVector [0, 0]) (fun q => if small q ∧ region q then 1 else 0) ≤
          ENNReal.ofReal (lam ^ (-ν - ν)) * seeded ∧
        ENNReal.ofReal (lam ^ (-ν - ν)) * seeded ≤ ENNReal.ofReal (C * lam ^ (γ / 32)) := by
  exact double_marked_cycle_seeded_region_of_inputs_v2
    @small_cluster_seeded_cycle_and_path r hr he γ hγ hγ₁ δ M c₀ K K' hδ hc₀ hc₁

end Z6
