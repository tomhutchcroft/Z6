module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Evolution.DeficitPositivity
public import Z6.Foundations.ClusterConditioning

/-! # Assembly: nonnegativity of the deficits -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Nonnegativity of the deficits (BK).** Below `β_c`: for every finite deleted set `U`, positive
integers `k, l` and roots, `q_kl^U(x,y) ≥ 0`; `D^U(x,x';y,y') ≥ 0`; `q₁₁^U(x,y) = ∑_(x',y')
D^U(x,x';y,y')` (summable); `q_kl(A) ≥ 0` for every finite `A`; the displacement deficit `𝒬(z) ≥
0` (`𝒫(z) ≥ 0` is automatic in `ℝ≥0∞`); the masses are `∑_z 𝒫(z) = P` and `∑_z 𝒬(z) = Q`
(summable); hence `Q ≥ 0` (`P, P₂ ≥ 0` are automatic). -/
theorem deficit_positivity {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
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
    0 ≤ lossQ L β :=
  deficit_positivity_of_inputs
    (fun L β A x _ hE => cluster_conditioning_indep L β A x hE) hL hβ

end Z6

end
