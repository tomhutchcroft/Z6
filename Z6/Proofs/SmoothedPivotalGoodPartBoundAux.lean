module

public import Mathlib
public import Z6.Defs.Frontier
import Z6.External.WeakLp

/-!
# Auxiliary lemmas for the smoothed good pivotal part

A weak-times-strong Hölder inequality for the normed weak quantity `weakN`: if `f` is in weak
`L^(3/2)` and `g` in `L²` then `√(f g)` is in weak `L^(12/7)` with norm at most `2 ‖f‖^(1/2)
‖g‖₂^(1/2)`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary426

variable {X : Type*} [MeasurableSpace X]

/-- The power `2/3` maps weak `3/2` into weak `9/4`. -/
lemma weakK_rpow_le (m : Measure X) (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) :
    weakK m (9 / 4) (fun x => f x ^ (2 / 3 : ℝ)) ≤ weakK m (3 / 2) f ^ (2 / 3 : ℝ) := by
  refine iSup_le fun h => iSup_le fun hh => ?_
  have hset : {x | h < |f x ^ (2 / 3 : ℝ)|} = {x | h ^ (3 / 2 : ℝ) < |f x|} := by
    ext x
    simp only [mem_ofPred_eq, abs_of_nonneg (Real.rpow_nonneg (hf0 x) _), abs_of_nonneg (hf0 x)]
    constructor
    · intro hx
      calc h ^ (3 / 2 : ℝ) < (f x ^ (2 / 3 : ℝ)) ^ (3 / 2 : ℝ) :=
            Real.rpow_lt_rpow hh.le hx (by norm_num)
        _ = f x := by rw [← Real.rpow_mul (hf0 x)]; norm_num
    · intro hx
      calc h = (h ^ (3 / 2 : ℝ)) ^ (2 / 3 : ℝ) := by rw [← Real.rpow_mul hh.le]; norm_num
        _ < f x ^ (2 / 3 : ℝ) := Real.rpow_lt_rpow (by positivity) hx (by norm_num)
  have hh' : 0 < h ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hh _
  have key := Auxiliary24.le_weakK (m := m) (p := 3 / 2) (f := f) hh'
  have key2 := ENNReal.rpow_le_rpow key (show (0 : ℝ) ≤ 2 / 3 by norm_num)
  rw [hset]
  refine le_trans (le_of_eq ?_) key2
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
    ENNReal.ofReal_rpow_of_pos hh', ← Real.rpow_mul hh.le]
  norm_num

lemma holder_core (m : Measure X) (f g : X → ℝ) (hf0 : ∀ x, 0 ≤ f x) (hg0 : ∀ x, 0 ≤ g x)
    (hfm : Measurable f) (hgm : Measurable g) (E : Set X) :
    ∫⁻ x in E, ‖Real.sqrt (f x * g x)‖ₑ ∂m ≤
      (∫⁻ x in E, ‖f x ^ (2 / 3 : ℝ)‖ₑ ∂m) ^ (3 / 4 : ℝ) *
        (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂m) ^ (1 / 4 : ℝ) := by
  have hpq : (4 / 3 : ℝ).HolderConjugate 4 := by
    rw [Real.holderConjugate_iff]; norm_num
  have h1 : AEMeasurable (fun x => ENNReal.ofReal (Real.sqrt (f x))) (m.restrict E) := by
    fun_prop
  have h2 : AEMeasurable (fun x => ENNReal.ofReal (Real.sqrt (g x))) (m.restrict E) := by
    fun_prop
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq (m.restrict E) hpq h1 h2
  have e0 : ∀ x, ‖Real.sqrt (f x * g x)‖ₑ =
      ENNReal.ofReal (Real.sqrt (f x)) * ENNReal.ofReal (Real.sqrt (g x)) := by
    intro x
    rw [Real.sqrt_mul (hf0 x), Real.eNorm_eq_ofReal (mul_nonneg (Real.sqrt_nonneg _)
      (Real.sqrt_nonneg _)), ENNReal.ofReal_mul (Real.sqrt_nonneg _)]
  have e1 : ∀ x, ENNReal.ofReal (Real.sqrt (f x)) ^ (4 / 3 : ℝ) = ‖f x ^ (2 / 3 : ℝ)‖ₑ := by
    intro x
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
      Real.eNorm_eq_ofReal (Real.rpow_nonneg (hf0 x) _), Real.sqrt_eq_rpow, ← Real.rpow_mul (hf0 x)]
    norm_num
  have e2 : ∀ x, ENNReal.ofReal (Real.sqrt (g x)) ^ (4 : ℝ) = ENNReal.ofReal (g x ^ 2) := by
    intro x
    rw [ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num)]
    congr 1
    rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast,
      show (4 : ℕ) = 2 * 2 by norm_num, pow_mul, Real.sq_sqrt (hg0 x)]
  simp only [Pi.mul_apply, e1, e2] at key
  simp only [e0]
  calc _ ≤ _ := key
    _ ≤ _ := by
      rw [show (1 / (4 / 3 : ℝ)) = 3 / 4 by norm_num]
      exact mul_le_mul_right (ENNReal.rpow_le_rpow (setLIntegral_le_lintegral _ _)
        (by norm_num)) _

/-- The scaled bound `mE^(-5/12) (∫_E f^(2/3))^(3/4) ≤ 2 A^(1/2)` from weak `3/2`. -/
lemma power_bound (m : Measure X) [SigmaFinite m] (f : X → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hfm : Measurable f) {A : ℝ≥0∞} (hA : weakN m (3 / 2) f ≤ A) (E : Set X)
    (h0 : 0 < m E) (htop : m E < ⊤) :
    m E ^ (-(1 - 1 / (12 / 7 : ℝ))) * (∫⁻ x in E, ‖f x ^ (2 / 3 : ℝ)‖ₑ ∂m) ^ (3 / 4 : ℝ) ≤
      ENNReal.ofReal 2 * A ^ (1 / 2 : ℝ) := by
  by_cases hAt : A = ⊤
  · rw [hAt, ENNReal.top_rpow_of_pos (by norm_num), ENNReal.mul_top (by simp)]
    exact le_top
  have hK : weakK m (3 / 2) f ≤ A := (Auxiliary24.weakK_le_weakN (by norm_num) hfm).trans hA
  have hK' : weakK m (9 / 4) (fun x => f x ^ (2 / 3 : ℝ)) ≤ A ^ (2 / 3 : ℝ) :=
    (weakK_rpow_le m f hf0).trans (ENNReal.rpow_le_rpow hK (by norm_num))
  have hAr : A ^ (2 / 3 : ℝ) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by norm_num) hAt
  have hKne : weakK m (9 / 4) (fun x => f x ^ (2 / 3 : ℝ)) ≠ ⊤ := ne_top_of_le_ne_top hAr hK'
  set a := A.toReal with ha
  set k := (weakK m (9 / 4) (fun x => f x ^ (2 / 3 : ℝ))).toReal with hk
  have ha0 : 0 ≤ a := ENNReal.toReal_nonneg
  have hk0 : 0 ≤ k := ENNReal.toReal_nonneg
  have hka : k ≤ a ^ (2 / 3 : ℝ) := by
    have := ENNReal.toReal_mono hAr hK'
    exact this.trans (le_of_eq (ENNReal.toReal_rpow A _).symm)
  set α := (m E).toReal with hα
  have hα0 : 0 < α := ENNReal.toReal_pos h0.ne' htop.ne
  have hmE : m E = ENNReal.ofReal α := (ENNReal.ofReal_toReal htop.ne).symm
  have hfm' : Measurable fun x => f x ^ (2 / 3 : ℝ) := by fun_prop
  have hR := Auxiliary24.setLIntegral_le_of_weakK (m := m) (p := 9 / 4) (f := fun x => f x ^ (2 / 3 : ℝ))
    (by norm_num) hfm' hKne h0 htop
  rw [← hk, ← hα] at hR
  have hR2 := ENNReal.rpow_le_rpow hR (show (0 : ℝ) ≤ 3 / 4 by norm_num)
  have hnum : ((9 / 4 : ℝ) / (9 / 4 - 1) * k * α ^ (1 - 1 / (9 / 4 : ℝ))) ^ (3 / 4 : ℝ) ≤
      2 * a ^ (1 / 2 : ℝ) * α ^ (5 / 12 : ℝ) := by
    have e1 : (9 / 4 : ℝ) / (9 / 4 - 1) = 9 / 5 := by norm_num
    have e2 : (1 - 1 / (9 / 4 : ℝ)) = 5 / 9 := by norm_num
    rw [e1, e2, Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hα0.le]
    have c1 : (9 / 5 : ℝ) ^ (3 / 4 : ℝ) ≤ 2 := by
      calc (9 / 5 : ℝ) ^ (3 / 4 : ℝ) ≤ (9 / 5 : ℝ) ^ (1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
        _ ≤ 2 := by norm_num
    have c2 : k ^ (3 / 4 : ℝ) ≤ a ^ (1 / 2 : ℝ) := by
      calc k ^ (3 / 4 : ℝ) ≤ (a ^ (2 / 3 : ℝ)) ^ (3 / 4 : ℝ) :=
            Real.rpow_le_rpow hk0 hka (by norm_num)
        _ = a ^ (1 / 2 : ℝ) := by rw [← Real.rpow_mul ha0]; norm_num
    rw [show (5 / 9 : ℝ) * (3 / 4) = 5 / 12 by norm_num]
    gcongr
  rw [hmE, ENNReal.ofReal_rpow_of_pos hα0]
  calc ENNReal.ofReal (α ^ (-(1 - 1 / (12 / 7 : ℝ)))) *
        (∫⁻ x in E, ‖f x ^ (2 / 3 : ℝ)‖ₑ ∂m) ^ (3 / 4 : ℝ)
      ≤ ENNReal.ofReal (α ^ (-(1 - 1 / (12 / 7 : ℝ)))) *
        ENNReal.ofReal (2 * a ^ (1 / 2 : ℝ) * α ^ (5 / 12 : ℝ)) := by
        gcongr
        refine hR2.trans ?_
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
        exact ENNReal.ofReal_le_ofReal hnum
    _ = ENNReal.ofReal 2 * A ^ (1 / 2 : ℝ) := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        have : α ^ (-(1 - 1 / (12 / 7 : ℝ))) * (2 * a ^ (1 / 2 : ℝ) * α ^ (5 / 12 : ℝ)) =
            2 * a ^ (1 / 2 : ℝ) := by
          have e : α ^ (-(1 - 1 / (12 / 7 : ℝ))) * α ^ (5 / 12 : ℝ) = 1 := by
            rw [← Real.rpow_add hα0]; norm_num
          calc _ = (α ^ (-(1 - 1 / (12 / 7 : ℝ))) * α ^ (5 / 12 : ℝ)) * (2 * a ^ (1 / 2 : ℝ)) := by
                ring
            _ = _ := by rw [e, one_mul]
        rw [this, ENNReal.ofReal_mul (by norm_num), ha, ← ENNReal.ofReal_rpow_of_nonneg
          ENNReal.toReal_nonneg (by norm_num), ENNReal.ofReal_toReal hAt]

/-- Weak `3/2` times strong `2` gives weak `12/7` for the geometric mean. -/
lemma weak_holder (m : Measure X) [SigmaFinite m] (f g : X → ℝ) (hf0 : ∀ x, 0 ≤ f x)
    (hg0 : ∀ x, 0 ≤ g x) (hfm : Measurable f) (hgm : Measurable g) {A I : ℝ≥0∞}
    (hA : weakN m (3 / 2) f ≤ A) (hI : ∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂m ≤ I) :
    weakN m (12 / 7) (fun x => Real.sqrt (f x * g x)) ≤
      ENNReal.ofReal 2 * A ^ (1 / 2 : ℝ) * I ^ (1 / 4 : ℝ) := by
  refine Auxiliary24.weakN_le fun E hE h0 htop => ?_
  calc m E ^ (-(1 - 1 / (12 / 7 : ℝ))) * ∫⁻ x in E, ‖Real.sqrt (f x * g x)‖ₑ ∂m
      ≤ m E ^ (-(1 - 1 / (12 / 7 : ℝ))) *
        ((∫⁻ x in E, ‖f x ^ (2 / 3 : ℝ)‖ₑ ∂m) ^ (3 / 4 : ℝ) *
          (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂m) ^ (1 / 4 : ℝ)) := by
        gcongr
        exact holder_core m f g hf0 hg0 hfm hgm E
    _ = (m E ^ (-(1 - 1 / (12 / 7 : ℝ))) * (∫⁻ x in E, ‖f x ^ (2 / 3 : ℝ)‖ₑ ∂m) ^ (3 / 4 : ℝ)) *
        (∫⁻ x, ENNReal.ofReal (g x ^ 2) ∂m) ^ (1 / 4 : ℝ) := by ring
    _ ≤ ENNReal.ofReal 2 * A ^ (1 / 2 : ℝ) * I ^ (1 / 4 : ℝ) := by
        exact mul_le_mul' (power_bound m f hf0 hfm hA E h0 htop)
          (ENNReal.rpow_le_rpow hI (by norm_num))

end Auxiliary426
end Z6
