module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
public import Z6.Proofs.ClockClosureCutCycleSeedExposureAux2

/-! # Seed exposure form of the closure functional -/

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators
open Z6.TreeWitnesses (Site)

namespace Z6
namespace ClockClosureCutCycleIdentification

set_option linter.unusedVariables false in
/-- Domain Markov form of the closure functional: one configuration, the seed `F` and the closing
cluster as two distinct clusters, rooted at the seed (position 1 of the rank-2 cycle). -/
theorem closure_seed_exposure {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (G : Finset Site → Finset Bond → Site → Site → ℕ → ℝ≥0∞) :
    let weight (F : Finset Site) (b c : Site) : ℝ≥0∞ :=
      ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
        ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
          ∫⁻ w in {w | y.val ∈ clusterOff F w x}, ((clusterOff F w x).encard : ℝ≥0∞) ^ 2
            ∂percolationMeasure L β
    let g₁ := ContactGraph.cycle 1
    let law₁ : (Option (Fin g₁.n) → Bond → Bool) → (Fin g₁.n → Finset Site) → Prop :=
      fun w A => (∀ l, (A l : Set Site) ∈ clusters (w none)) ∧ Function.Injective A
    let a₂ : Fin g₁.n → ℕ := fun l => if l.val = 0 then 2 else 0
    let i0 : Fin g₁.n := ⟨0, show 0 < 2 * 1 by norm_num⟩
    let i1 : Fin g₁.n := ⟨1, show 1 < 2 * 1 by norm_num⟩
    let c0 : Fin g₁.m := ⟨0, show 0 < 2 * 1 by norm_num⟩
    let c1 : Fin g₁.m := ⟨1, show 1 < 2 * 1 by norm_num⟩
    let T : LabelledTest g₁ a₂ := fun η A ℓ _ =>
      G (A i1) ((TreeWitnesses.toBonds (A i1).sym2).filter fun e => η i1 e = true)
        (ℓ c0).2 (ℓ c1).1 (pivotalDist (η i1) (ℓ c0).2 (ℓ c1).1)
    (∑' F : Finset Site, ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
        ∑' N : ℕ, F18.seedClockMass L β F E b c N * weight F b c * G F E b c N) =
      exposureSum L β g₁ i1 law₁ (fun w _ _ => w none) a₂ T := by
  intro weight g₁ law₁ a₂ _ i1 _ _ T
  exact (b1a_lhs L β G).trans (b1a_rhs L hβ G).symm

end ClockClosureCutCycleIdentification
end Z6
