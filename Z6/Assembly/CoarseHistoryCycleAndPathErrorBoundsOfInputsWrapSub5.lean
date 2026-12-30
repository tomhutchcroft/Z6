module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo

/-! # Closing-cycle clause at one even rank -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6.Auxiliary2673

theorem sub5_closing (L : ℕ) (β : ℝ≥0) (R : ℕ) [NeZero R] (j Clead Ccl dcl C c : ℝ)
    (hj : 0 < j) (hj1 : j < 1) (hCcl : 0 < Ccl) (hCclC : Ccl ≤ C) (hc : c ≤ dcl)
    (hcl :
      let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
      ∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
          (fun A => Z A ^ 2 * shapeSpread L β A)} : Set ((Finset (Fin 6 → ℤ)) → ℝ)),
        let E := volumeBiased L β (finLift fun A => ENNReal.ofReal (Φ A))
        let S := closingCycleFunctional L β R (fun A => ENNReal.ofReal (Φ A))
        E ≤ ENNReal.ofReal Clead ∧ S < ⊤ ∧
        S.toReal / cycleUnitU L β R ≤
          2 * E.toReal * cycleConst (R - 3) + Ccl * j ^ dcl
      ) :
    let Site := Fin 6 → ℤ
    let Z := fun A : Finset Site => normalizedVolume L β A
    ∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
        (fun A => Z A ^ 2 * shapeSpread L β A)} : Set (Finset Site → ℝ)),
      let S := closingCycleFunctional L β R (fun A => ENNReal.ofReal (Φ A))
      let E := volumeBiased L β (finLift fun A => ENNReal.ofReal (Φ A))
      S < ⊤ ∧ E < ⊤ ∧ S.toReal / cycleUnitU L β R ≤
        2 * E.toReal * cycleConst (R - 3) + C * j ^ c := by
  intro Site Z Φ hΦ
  obtain ⟨hE, hS, hle⟩ := hcl Φ hΦ
  refine ⟨hS, hE.trans_lt ENNReal.ofReal_lt_top, ?_⟩
  have h1 : j ^ dcl ≤ j ^ c := Real.rpow_le_rpow_of_exponent_ge hj hj1.le hc
  have h2 : Ccl * j ^ dcl ≤ C * j ^ c :=
    mul_le_mul hCclC h1 (Real.rpow_nonneg hj.le _) (hCcl.le.trans hCclC)
  exact hle.trans (by linarith only [h2])

end Z6.Auxiliary2673
