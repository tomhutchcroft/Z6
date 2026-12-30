module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Spatial.PivotalPathSwitching
import Z6.Assembly.SwitchingLemma
import Z6.Combinatorics.PivotalOrder

/-!
# Assembly of the pivotal switching identity

The switching lemma supplies the subcritical first moment, and pivotal path order supplies the
path property used in the chain sum.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

-- The conditional theorem takes L and β explicitly in its switching premise.
private theorem switching_input (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let j : ℝ := entryJ L
    let aβ : ℝ := j / (Real.exp (β * j) - 1)
    (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
      ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β ∧
          ENNReal.ofReal (j ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (aβ ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
    (∀ x : Fin 6 → ℤ,
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
    ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β = flowG L β * chiReal L β / aβ := by
  exact switching_lemma hL hβ0 hβ

/-- **Pivotal switching identity.** For `L ≥ 1`, `β > 0`, a finite deleted set `U`, sites `u, v` and
`j ≥ 0`, with `a_β = D_L⁻¹/(e^(β/D_L) - 1)` and `N(u, v)` the number of open pivotal bonds
(`pivotalDist` of percolation off `U`): `P^([j],U)(u, v) = a_β^j 𝔼^U[1(u ↔ v) C(N(u,v), j)]`,
where `P^([j],U)(u,v) = ∑_((x_i, y_i)) ∏ J(y_i - x_i) P^U(u ↔ x_1, y_1 ↔ x_2, …, y_j ↔ v, and the
`j + 1` clusters `K_u^U, K_(y_1)^U, …, K_(y_j)^U` pairwise distinct)`; the roots are `(u, y_1, …,
y_j)` and the targets `(x_1, …, x_j, v)`. In particular, below `β_c`, `∑_v 𝔼[1(0 ↔ v) N(0, v)] = χ
n_χ`, `n_χ = G χ/a_β`. -/
theorem pivotal_path_switching {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β) :
    (∀ (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) (j : ℕ),
      ∑' (x : Fin j → Fin 6 → ℤ) (y : Fin j → Fin 6 → ℤ),
          ENNReal.ofReal (∏ i, interaction L (y i - x i)) *
            percolationMeasure L β {ω |
              (∀ i : Fin (j + 1), (Fin.snoc x v : Fin (j + 1) → Fin 6 → ℤ) i ∈ clusterOff U ω ((Fin.cons u y : Fin (j + 1) → Fin 6 → ℤ) i)) ∧
              ∀ i i' : Fin (j + 1), i ≠ i' →
                clusterOff U ω ((Fin.cons u y : Fin (j + 1) → Fin 6 → ℤ) i) ≠ clusterOff U ω ((Fin.cons u y : Fin (j + 1) → Fin 6 → ℤ) i')} =
        ENNReal.ofReal ((entryJ L / (Real.exp (β * entryJ L) - 1)) ^ j) *
          ∫⁻ ω in {ω | v ∈ clusterOff U ω u},
            ((pivotalDist (closeAt U ω) u v).choose j : ℝ≥0∞) ∂percolationMeasure L β) ∧
    ((β : ℝ≥0∞) < criticalIntensity L →
      ∑' v : Fin 6 → ℤ, ∫⁻ ω in {ω | v ∈ cluster ω 0}, (pivotalDist ω 0 v : ℝ≥0∞)
          ∂percolationMeasure L β =
        ENNReal.ofReal (chiReal L β * (flowG L β * chiReal L β / (entryJ L / (Real.exp (β * entryJ L) - 1))))) := by
  exact pivotal_path_switching_of_inputs switching_input @pivotal_path_order hL hβ0

end Z6
