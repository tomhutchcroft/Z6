module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters

/-!
# Clock exterior deficits are nonnegative

The nonnegativity and summability statements follow from the foundations deficit positivity.
-/

public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem clock_exterior_deficits_nonnegative_of_inputs
    (h_deficit_positivity : ∀ {L : ℕ}, 1 ≤ L → ∀ {β : ℝ≥0},
    (β : ℝ≥0∞) < criticalIntensity L →
    (∀ (U : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y : Fin 6 → ℤ,
      0 ≤ offDeficit L β U k l x y) ∧
    (∀ (U : Finset (Fin 6 → ℤ)) (x x' y y' : Fin 6 → ℤ), 0 ≤ vertexDeficit L β U x x' y y') ∧
    (∀ (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ),
      Summable (fun p : (Fin 6 → ℤ) × (Fin 6 → ℤ) => vertexDeficit L β U x p.1 y p.2) ∧
      offDeficit L β U 1 1 x y =
        ∑' p : (Fin 6 → ℤ) × (Fin 6 → ℤ), vertexDeficit L β U x p.1 y p.2) ∧
    (∀ (A : Finset (Fin 6 → ℤ)) (k l : ℕ), 1 ≤ k → 1 ≤ l → 0 ≤ boundaryDeficit L β A k l) ∧
    (∀ z : Fin 6 → ℤ, 0 ≤ lossQDisp L β z) ∧
    ∑' z, lossPDisp L β z = lossP L β ∧
    Summable (lossQDisp L β) ∧ ∑' z, lossQDisp L β z = lossQ L β ∧
    0 ≤ lossQ L β)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∀ (U : Finset Site) (k l : ℕ), 1 ≤ k → 1 ≤ l → ∀ x y : Site,
      0 ≤ offDeficit L β U k l x y) ∧
    (∀ (U : Finset Site) (x x' y y' : Site), 0 ≤ vertexDeficit L β U x x' y y') ∧
    ∀ (U : Finset Site) (x y : Site),
      Summable (fun p : Site × Site => vertexDeficit L β U x p.1 y p.2) ∧
      offDeficit L β U 1 1 x y = ∑' p : Site × Site, vertexDeficit L β U x p.1 y p.2 := by
  obtain ⟨h1, h2, h3, -⟩ := h_deficit_positivity hL hβ
  exact ⟨h1, h2, h3⟩

end Z6
