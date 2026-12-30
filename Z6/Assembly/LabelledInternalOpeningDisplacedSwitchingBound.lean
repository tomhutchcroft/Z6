module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.LabelledInternalOpeningDisplacedSwitchingBound
public import Z6.Proofs.ClockGeneratorInternalBondBoundAlt
public import Z6.Proofs.ClockOrderedContactSwitchingAlt

open MeasureTheory
open scoped NNReal ENNReal
open Z6.TreeWitnesses (Site)

/-! # Labelled internal opening displaced switching bound -/

public section

namespace Z6

/-- An internal opening lowers the clock by the number of joined separating bonds, so the test
changes by at most `Lip_d(φ)` times that number. Close each such bond and switch it, at factor
`a_β⁻¹`. The configuration is an ordered pair `A ≠ A'` of clusters with two closed contacts, both
counted in `W(A,A')²`. Distinctness is dropped, and the seed deficit `D^F` becomes `D^(A∪A')` with
`F = A ∪ A'`. The display in the paper is the case `f = w_j`, `φ = e_z`, where `a_β⁻¹ Lip_d(e_z) ≤
z/(Gχ)` because `n Lip_d(e_z) ≤ z`. The exterior sites `x, y` range outside `A ∪ A'`: the sum in the
paper is unrestricted, but `D^(A∪A')` vanishes on deleted labels. The root cluster of the right side
is the side of `b`. -/
theorem labelled_internal_opening_displaced_switching_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Site → ℝ≥0) (φ : ℕ → ℂ) :
    let g (U : Finset Site) (b c : Site) : ℝ≥0∞ :=
      ∑' x : {v : Site // v ∉ U}, ∑' y : {v : Site // v ∉ U},
        ENNReal.ofReal (interaction L ((x : Site) - b)) *
          ENNReal.ofReal (interaction L ((y : Site) - c)) *
          ∑' x' : Site, ∑' y' : Site,
            (f (y' - x') : ℝ≥0∞) * ‖vertexDeficit L β U x x' y y'‖ₑ
    let internal := rootBracket L β fun ω => finLift fun F =>
      ∑ b ∈ F, ∑ c ∈ F,
        (∑' e : {e : Bond // ω e = false ∧ ∀ x ∈ e.1, x ∈ F},
          ENNReal.ofReal (bondRate L e) *
            ‖φ (pivotalDist (Function.update ω e true) b c) - φ (pivotalDist ω b c)‖ₑ) *
          g F b c
    let pairSum := rootBracket L β fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        mergeRate L A B.val ^ 2 * finLift (fun A₀ => finLift (fun B₀ =>
          ∑' x : {v : Site // v ∉ A₀ ∪ B₀}, ∑' y : {v : Site // v ∉ A₀ ∪ B₀},
            ENNReal.ofReal (attachWeight L A₀ x) * ENNReal.ofReal (attachWeight L B₀ y) *
              ∑' x' : Site, ∑' y' : Site,
                (f (y' - x') : ℝ≥0∞) * ‖vertexDeficit L β (A₀ ∪ B₀) x x' y y'‖ₑ) B.val) A
    internal ≤ clockDiscreteLip φ * (ENNReal.ofReal (switchingFactor L β))⁻¹ * pairSum := by
  exact labelled_internal_opening_displaced_switching_bound_of_inputs
    (fun L hL β hβ0 hβ φ hφ =>
      clock_generator_internal_bond_bound (L := L) (β := β) hL hβ0 hβ φ hφ)
    (fun L hL β hβ0 allowed hvol j r hr x y =>
      clock_ordered_contact_switching (L := L) (β := β) hL hβ0 allowed hvol j r hr x y)
    hL hβ0 hβ f φ

end Z6
