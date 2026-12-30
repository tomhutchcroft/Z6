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
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.PathDeficitsLeClosingCycle
import Z6.Assembly.PathDeficitFamiliesNonnegAndReflection

/-! # Boundary clause of the coarse-history parameter substitution -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2673

private theorem cycle_bound {N r : ℕ} (hN : 2701 ≤ N) (hr : N ≤ r + 2) :
    cycleConst r ≤ 48 * (N : ℝ) ^ (-(3 : ℤ)) := by
  have hn : (2701 : ℝ) ≤ N := by exact_mod_cast hN
  have hnr : (N : ℝ) ≤ r + 2 := by exact_mod_cast hr
  have hp : (0 : ℝ) < N / 2 := by linarith
  have h₁ : (N : ℝ) / 2 ≤ r - 1 := by linarith
  have h₂ : (N : ℝ) / 2 ≤ r := by linarith
  have h₃ : (N : ℝ) / 2 ≤ r + 1 := by linarith
  calc
    cycleConst r ≤ 6 / ((N : ℝ) / 2) ^ 3 := by
      apply div_le_div_of_nonneg_left (by norm_num) (pow_pos hp _)
      rw [pow_succ, sq]
      exact mul_le_mul (mul_le_mul h₁ h₂ hp.le (hp.le.trans h₁)) h₃ hp.le
        (mul_nonneg (hp.le.trans h₁) (hp.le.trans h₂))
    _ = 48 * (N : ℝ) ^ (-(3 : ℤ)) := by
      rw [zpow_neg, zpow_ofNat]
      ring

private theorem shape_leading {N : ℕ} (hN : 2701 ≤ N) {B : ℝ} (hB : 0 < B)
    {E : ℝ≥0∞} (hE : E ≤ ENNReal.ofReal B) :
    2 * E.toReal * cycleConst (N + 1 - 3) ≤
      max (2 * B * 48) 144 * (N : ℝ) ^ (-(3 : ℤ)) := by
  have he := ENNReal.toReal_mono ENNReal.ofReal_ne_top hE
  rw [ENNReal.toReal_ofReal hB.le] at he
  calc
    _ ≤ 2 * E.toReal * (48 * (N : ℝ) ^ (-(3 : ℤ))) :=
      mul_le_mul_of_nonneg_left (cycle_bound hN (by omega)) (by positivity)
    _ ≤ 2 * B * 48 * (N : ℝ) ^ (-(3 : ℤ)) := by
      rw [← mul_assoc]
      gcongr
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

private theorem doubled_leading {N : ℕ} (hN : 2701 ≤ N) (B : ℝ) :
    threeMarkConstDoubled (N + 1) ≤
      max (2 * B * 48) 144 * (N : ℝ) ^ (-(3 : ℤ)) := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_right _ _) (by positivity))
  unfold threeMarkConstDoubled
  linarith only [cycle_bound (r := N + 1) hN (by omega),
    cycle_bound (r := N + 1 + 1) hN (by omega)]

private theorem cancel_unit {x y U z D : ℝ} (hu : 0 < U) (hz : 0 < z)
    (hx : x ≤ z * y) (hy : y / U ≤ D) : x / (U * z) ≤ D := by
  rw [div_le_iff₀ (mul_pos hu hz)]
  rw [div_le_iff₀ hu] at hy
  exact hx.trans ((mul_le_mul_of_nonneg_left hy hz.le).trans_eq (by ring))

/-- Use the three-mark estimate with two copies of position zero and the shifted path mark. -/
private theorem marked_bound {N L : ℕ} [NeZero N] {β : ℝ≥0} {err : ℝ}
    (hu : 0 < cycleUnitU L β (N + 1)) (hz : 0 < zetaReal L β)
    (hlaw : ∀ (j : Fin (N + 1)), j ≠ 0 → ∀ m : Fin 3 → Fin (N + 1),
      2 ≤ (Finset.univ.image m).card →
      |normalizedCycleSum L (β : ℝ).toNNReal (N + 1) (markVector [0, j]) - cycleConst (N + 1)| +
      |normalizedCycleSum L (β : ℝ).toNNReal (N + 1) (markVector (List.ofFn m)) -
        (if Function.Injective m then threeMarkConstDistinct (N + 1)
          else threeMarkConstDoubled (N + 1))| ≤ err)
    (i : Fin N)
    (hi : markedPathDeficit L β N i ≤
      (cycleSum L β (N + 1) (markVector [0, 0, i.succ])).toReal) :
    normalizedMarkedPathDeficit L β N i ≤ threeMarkConstDoubled (N + 1) + err := by
  let m : Fin 3 → Fin (N + 1) := ![0, 0, i.succ]
  have hm : 2 ≤ (Finset.univ.image m).card := by
    refine Finset.one_lt_card.mpr ⟨0, Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩,
      i.succ, Finset.mem_image.mpr ⟨2, Finset.mem_univ _, rfl⟩, (Fin.succ_ne_zero i).symm⟩
  have hdup : ¬ Function.Injective m :=
    fun h => zero_ne_one (h (show m 0 = m 1 from rfl))
  have hlist : List.ofFn m = [0, 0, i.succ] := by
    simp [List.ofFn_succ, m]
  have h := (le_add_of_nonneg_left (abs_nonneg _)).trans (hlaw i.succ (Fin.succ_ne_zero i) m hm)
  rw [ite_eq_right hdup, hlist, Real.toNNReal_coe] at h
  rw [add_comm]
  refine le_trans ?_ (sub_le_iff_le_add.mp (abs_le.mp h).2)
  unfold normalizedCycleSum normalizedMarkedPathDeficit
  rw [sum_markVector]
  norm_num
  exact div_le_div_of_nonneg_right hi (mul_pos hu hz).le

theorem sub8_boundary (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβ0 : 0 < (β : ℝ))
    (n : ℕ) [NeZero n] (hn : 2701 ≤ n) (hodd : Odd n)
    (j Clead Ccl dcl Csc csc C c : ℝ) (hj : 0 < j) (hj1 : j < 1)
    (hClead : 0 < Clead) (hCcl : 0 < Ccl) (hCsc : 0 < Csc) (hCclC : Ccl ≤ C) (hCscC : Csc ≤ C)
    (hcd : c ≤ dcl) (hcs : c ≤ csc)
    (hcl :
      let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
      ∀ Φ ∈ ({(fun A => Z A ^ 2), (fun A => Z A ^ 3),
          (fun A => Z A ^ 2 * shapeSpread L β A)} : Set ((Finset (Fin 6 → ℤ)) → ℝ)),
        let E := volumeBiased L β (finLift fun A => ENNReal.ofReal (Φ A))
        let S := closingCycleFunctional L β (n + 1) (fun A => ENNReal.ofReal (Φ A))
        E ≤ ENNReal.ofReal Clead ∧ S < ⊤ ∧
        S.toReal / cycleUnitU L β (n + 1) ≤
          2 * E.toReal * cycleConst (n + 1 - 3) + Ccl * j ^ dcl
      )
    (hsc :
      let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
        normalizedCycleSum L b.toNNReal r (markVector [0, i])
      let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
        normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
      let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
        if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
      (∀ (i : Fin (n + 1)), i ≠ 0 → ∀ m : Fin 3 → Fin (n + 1), 2 ≤ (Finset.univ.image m).card →
        |c₂ β (n + 1) i - cycleConst (n + 1)| + |c₃ β (n + 1) m - target (n + 1) m| ≤ Csc * j ^ csc) ∧
      (2700 ≤ (n + 1) → Even (n + 1) →
        |c₂ β (n + 1) 0 - (cycleConst ((n + 1) - 1) + 2 * cycleConst (n + 1))| ≤ Csc * j ^ csc)
      ) :
    ∀ i : Fin n,
      max (max (normalizedPathDeficit L β n) (normalizedSecondMomentPathDeficit L β n))
        (max (normalizedMarkedPathDeficit L β n i) (spatialPathDeficitCoeff L β n)) ≤
        max (2 * Clead * 48) 144 * (n : ℝ) ^ (-(3 : ℤ)) + C * j ^ c := by
  intro i
  have _ := hodd
  have hb : 0 < β := NNReal.coe_pos.mp hβ0
  obtain ⟨_, _, _, _, _, _, _, hpos⟩ := path_deficit_families_nonneg_and_reflection L hL β hβ n
  obtain ⟨hu, hz, hx, _, _, _, _⟩ := hpos hb
  obtain ⟨_, _, _, _, hp, hk, hξ, hmark⟩ := path_deficits_le_closing_cycle L β hβ n
  have herrS : Ccl * j ^ dcl ≤ C * j ^ c :=
    mul_le_mul hCclC (Real.rpow_le_rpow_of_exponent_ge hj hj1.le hcd)
      (Real.rpow_nonneg hj.le _) (hCcl.le.trans hCclC)
  have herrA : Csc * j ^ csc ≤ C * j ^ c :=
    mul_le_mul hCscC (Real.rpow_le_rpow_of_exponent_ge hj hj1.le hcs)
      (Real.rpow_nonneg hj.le _) (hCsc.le.trans hCscC)
  refine max_le (max_le ?_ ?_) (max_le ?_ ?_)
  · have hs₂ := hcl (fun A => normalizedVolume L β A ^ 2) (Or.inl rfl)
    exact (div_le_div_of_nonneg_right hp hu.le).trans
      (hs₂.2.2.trans (add_le_add (shape_leading hn hClead hs₂.1) herrS))
  · have hs₃ := hcl (fun A => normalizedVolume L β A ^ 3) (Or.inr (Or.inl rfl))
    exact cancel_unit hu hz hk
      (hs₃.2.2.trans (add_le_add (shape_leading hn hClead hs₃.1) herrS))
  · exact (marked_bound hu hz hsc.1 i (hmark i).2).trans
      (add_le_add (doubled_leading hn Clead) herrA)
  · have hsξ := hcl (fun A => normalizedVolume L β A ^ 2 * shapeSpread L β A)
      (Or.inr (Or.inr rfl))
    exact cancel_unit hu hx hξ
      (hsξ.2.2.trans (add_le_add (shape_leading hn hClead hsξ.1) herrS))

end Auxiliary2673
end Z6
