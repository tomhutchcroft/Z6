module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
import Z6.Evolution.Generator
import Z6.Proofs.ClockOrderedContactSwitchingAlt
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.ClockGeneratorSeedMergerTerms

open MeasureTheory
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal

/-! # Clock generator seed merger terms -/

public section

namespace Z6

/-- Orient the predecessor pair from the cluster of the first contact to the cluster of the second.
This counts each ordered opposite-side contact pair once. The same-side term uses the old seed and
sums its mergers with exterior clusters. -/
theorem clock_generator_seed_merger_terms {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (φ : ℕ → ℝ) (hφ : BddAbove (Set.range fun N => |φ N|)) :
    open Classical in
    let opposite (ω : Bond → Bool) (A : Set Site) :=
      finLift (fun F =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, finLift (fun C =>
          ∑ b ∈ F, ∑ c ∈ C, ∑ e ∈ (TreeWitnesses.toBonds (F ∪ C).sym2).filter (fun e =>
            ω e = false ∧ ∃ u ∈ F, ∃ v ∈ C, e.val = s(u, v)),
            bondRate L e * clockDeficit L β (F ∪ C) 1 1 b c *
              φ (pivotalDist (Function.update ω e true) b c)) B.val) A
    let same (ω : Bond → Bool) (A : Set Site) :=
      finLift (fun F =>
        ∑ b ∈ F, ∑ c ∈ F, φ (pivotalDist ω b c) *
          (∫ η, ∑' C : clustersOff F η, (mergeRate L F C).toReal *
            finLift (fun C' => clockDeficit L β F 1 1 b c -
              clockDeficit L β (F ∪ C') 1 1 b c) C ∂percolationMeasure L β)) A
    let sameBound := clusterAverageReal L β (finLift fun F =>
      ∑ b ∈ F, ∑ c ∈ F, F18.mergerError L β F
        (fun C => F18.deficitChange L β F C 1 b c))
    let w (f : (Bond → Bool) → Set Site → ℝ) (ω : Bond → Bool) :=
      f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal
    Integrable (w opposite) (percolationMeasure L β) ∧
    Integrable (w same) (percolationMeasure L β) ∧
    Integrable (fun N : ℕ => (N : ℝ) * φ N) (clockMuH L β) ∧
    rootBracketReal L β opposite =
      switchingFactor L β * (∫ N, (N : ℝ) * φ N ∂clockMuH L β) ∧
    |-rootBracketReal L β same| ≤ (⨆ N, |φ N|) * sameBound := by
  exact clock_generator_seed_merger_terms_of_inputs.{0}
    (fun _Λ _ _ J hJ f _β hβ => merger_generator_deriv J hJ f hβ)
    (fun _L hL _β hβ0 allowed hvol j r hr x y =>
      clock_ordered_contact_switching hL hβ0 allowed hvol j r hr x y)
    (fun L β A x _E hE => cluster_conditioning_indep L β A x hE)
    hL hβ0 hβ φ hφ

end Z6
