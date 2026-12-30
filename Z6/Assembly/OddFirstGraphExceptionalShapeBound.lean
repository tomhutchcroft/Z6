module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputs
public import Z6.Assembly.GenuineGraphLeafSumsAndTruncation
public import Z6.Assembly.CutoffCyclePositiveSandwich
public import Z6.Assembly.StoppedNormalizedVolumeMoments

/-! # Odd first graph exceptional shape bound -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

set_option linter.unusedVariables false in
/-- The label count at a position includes its contact ends and its volume labels. The exceptional
test can be any nonnegative shape test. -/
theorem odd_first_graph_exceptional_shape_bound (v s : ℕ) (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v)
    (loopless : ∀ j, u j ≠ w j)
    (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (hd' : (∑ i, a i) ≤ 4)
    (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, lam ^ (-γ) < Z (A i)) ∨
          (∃ i, lam ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ j, ENNReal.ofReal (Gχ * lam ^ (-γ)) < mergeRate L (A (u j)) (A (w j))
        let event := fun odd => withCutoff L β (graph odd) a γ
          (fun _ A _ _ => if bad A then 1 else 0)
        let degree := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
        ∀ odd, (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) →
          exposureJo L β (graph odd) root a (event odd) ≤ C * lam ^ P ∧
          ((∃ i, degree i = 1) →
            ∀ (i : Fin v) (g : Finset (Fin 6 → ℤ) → ℝ≥0∞),
              (∀ (z : Fin 6 → ℤ) A, g (A.image (· + z)) = g A) →
              let moment := fun (j : Fin v) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞) =>
                volumeBiased L β (finLift fun A => ENNReal.ofReal
                  (Z A ^ ((degree j + a j : ℕ) - (2 : ℤ))) * f A)
              exposureSum L β (graph odd) root
                (fun ω A => (∀ j ∈ (graph odd).parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
                  Set.InjOn A ((graph odd).parityClass true : Set (Fin v)) ∧
                  ∀ j ∈ (graph odd).parityClass false,
                    (A j : Set (Fin 6 → ℤ)) ∈ clustersOff ((graph odd).oddUnion A) (ω (some j)))
                (fun ω A j => if odd j then ω none else closeAt ((graph odd).oddUnion A) (ω (some j))) a
                (withCutoff L β (graph odd) a γ fun _ A _ _ => g (A i)) ≤
                  ENNReal.ofReal (exposureUnit L β (graph odd) a) *
                ENNReal.ofReal (flowG L β ^ (-(s : ℤ))) * moment i g *
                  ∏ j ∈ Finset.univ.erase i, moment j (fun A => if lam ^ γ ≤ Z A then 1 else 0)) ∧
          ((∀ i, degree i = 2) → ∀ (k : Fin s) (A : Fin v → Finset (Fin 6 → ℤ)),
            mergeRate L (A (u k)) (A (w k)) ≤ ENNReal.ofReal (Gχ * lam ^ (-γ)) →
            (∏ j, mergeRate L (A (u j)) (A (w j))) ≤ ENNReal.ofReal (Gχ * lam ^ (-γ)) *
              ∏ j ∈ Finset.univ.erase k, mergeRate L (A (u j)) (A (w j))) := by
  exact Z6.odd_first_graph_exceptional_shape_bound_of_inputs
    Z6.genuine_graph_leaf_sums_and_truncation Z6.cutoff_cycle_positive_sandwich
    Z6.stopped_normalized_volume_moments v s hs u w root loopless connected a hd hd' γ P hγ hP δ M
    c₀ K K' hc₀ hc₁

end Z6
