module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Evolution.SwitchingLemma
import Z6.Assembly.TwoPointDerivPivotal

/-!
# Assembly of the switching lemma

The pivotal formula for the two-point function supplies the derivative premise.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Switching.** Let `j = D_L⁻¹`, `a_β = j/(e^(βj) - 1)`, `n_χ = Gχ/a_β`, `0 < β < β_c`. For a
finite set `R` of `r` distinct bonds of rate `j` and a nonnegative measurable `G`: opening the
bonds of `R` changes the weight by `[(1 - e^(-βj))/e^(-βj)]^r`, i.e. `𝔼[G; R open] = [(1 -
e^(-βj))/e^(-βj)]^r 𝔼[G(ω with R opened); R closed]`, so `j^r 𝔼[G(ω with R opened); R closed] =
a_β^r 𝔼[G; R open]`. In particular, with `N(0,x)` the number of open bonds separating `0` from `x`
(`pivotalDist`), `∂_β τ(x) = a_β 𝔼[N(0,x) 1(x ∈ K)]` and `𝖯N = χ⁻¹ 𝔼∑_(x ∈ K) N(0,x) = n_χ` (both
finite). -/
theorem switching_lemma {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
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
  exact switching_lemma_of_inputs
    (fun L hL β hβ x => twoPoint_deriv_pivotal (L := L) (β := β) hL hβ x) hL hβ0 hβ

end Z6
