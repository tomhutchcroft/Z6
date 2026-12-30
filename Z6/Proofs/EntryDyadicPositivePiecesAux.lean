module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8

/-! # Convolution algebra for the positive dyadic pieces -/

@[expose] public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6

namespace Auxiliary523

noncomputable def atm : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0

/-- Convolution powers. -/
noncomputable def cp (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
  | 0 => atm
  | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K

/-- The weight `|z|^(2p)`. -/
noncomputable def wt (p : ℕ) (z : Fin 6 → ℤ) : ℝ≥0∞ := ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * p))

/-- The weighted moment of order `2p`. -/
noncomputable def mom (p : ℕ) (f : (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ := ∑' z, wt p z * f z

/-- Convolution as an unrestricted series. -/
theorem conv_eq {R : Type*} [NonUnitalNonAssocSemiring R] [TopologicalSpace R]
    (f g : (Fin 6 → ℤ) → R) (z : Fin 6 → ℤ) :
    (f ⋆ᵣ₊ g) z = ∑' y, f y * g (z - y) := by
  rw [DiscreteConvolution.addRingConvolution_apply]
  let e : (Fin 6 → ℤ) ≃ DiscreteConvolution.addFiber z :=
    { toFun := fun y => ⟨(y, z - y), by simp [DiscreteConvolution.mem_addFiber]⟩
      invFun := fun ab => ab.1.1
      left_inv := fun y => rfl
      right_inv := fun ab => by
        obtain ⟨⟨a, b⟩, h⟩ := ab
        have h' : a + b = z := DiscreteConvolution.mem_addFiber.mp h
        apply Subtype.ext
        simp only
        rw [← h']
        simp }
  rw [← e.tsum_eq]
  rfl

theorem conv_eq' (f g : (Fin 6 → ℤ) → ℝ≥0∞) (z : Fin 6 → ℤ) :
    (f ⋆ᵣ₊ g) z = ∑' x, f (z - x) * g x := by
  rw [conv_eq]
  exact ((Equiv.subLeft z).tsum_eq (fun y => f y * g (z - y))).symm.trans
    (tsum_congr fun x => by simp)

theorem conv_assoc (f g h : (Fin 6 → ℤ) → ℝ≥0∞) : (f ⋆ᵣ₊ g) ⋆ᵣ₊ h = f ⋆ᵣ₊ (g ⋆ᵣ₊ h) := by
  funext x
  simp only [conv_eq]
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  rw [← (Equiv.addLeft y).tsum_eq]
  refine tsum_congr fun w => ?_
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, mul_assoc, sub_sub]

theorem atm_conv (f : (Fin 6 → ℤ) → ℝ≥0∞) : atm ⋆ᵣ₊ f = f := by
  funext x
  rw [conv_eq, tsum_eq_single 0]
  · simp [atm]
  · intro y hy
    simp [atm, hy]

theorem conv_atm (f : (Fin 6 → ℤ) → ℝ≥0∞) : f ⋆ᵣ₊ atm = f := by
  funext x
  rw [conv_eq, tsum_eq_single x]
  · simp [atm]
  · intro y hy
    have : x - y ≠ 0 := sub_ne_zero.mpr (Ne.symm hy)
    simp [atm, this]

theorem cp_succ (K : (Fin 6 → ℤ) → ℝ≥0∞) (n : ℕ) : cp K (n + 1) = K ⋆ᵣ₊ cp K n := by
  cases n with
  | zero => simp only [cp, Function.iterate_zero, id_eq, conv_atm]
  | succ n => simp only [cp, Function.iterate_succ_apply']

theorem cp_one (K : (Fin 6 → ℤ) → ℝ≥0∞) : cp K 1 = K := rfl

theorem cp_add (K : (Fin 6 → ℤ) → ℝ≥0∞) (n m : ℕ) : cp K n ⋆ᵣ₊ cp K m = cp K (n + m) := by
  induction n with
  | zero => simp only [cp, zero_add, atm_conv]
  | succ n ih =>
    rw [cp_succ, conv_assoc, ih, show n + 1 + m = (n + m) + 1 by omega, cp_succ]

theorem conv_mono {f f' g g' : (Fin 6 → ℤ) → ℝ≥0∞} (hf : ∀ z, f z ≤ f' z) (hg : ∀ z, g z ≤ g' z)
    (z : Fin 6 → ℤ) : (f ⋆ᵣ₊ g) z ≤ (f' ⋆ᵣ₊ g') z := by
  rw [conv_eq, conv_eq]
  exact tsum_le_tsum fun y => mul_le_mul' (hf _) (hg _)

theorem cp_mono {K K' : (Fin 6 → ℤ) → ℝ≥0∞} (h : ∀ z, K z ≤ K' z) (n : ℕ) (z : Fin 6 → ℤ) :
    cp K n z ≤ cp K' n z := by
  induction n generalizing z with
  | zero => exact le_rfl
  | succ n ih =>
    rw [cp_succ, cp_succ]
    exact conv_mono h ih z

/-- Total mass of a convolution. -/
theorem tsum_conv (f g : (Fin 6 → ℤ) → ℝ≥0∞) :
    ∑' z, (f ⋆ᵣ₊ g) z = (∑' z, f z) * ∑' z, g z := by
  simp_rw [conv_eq]
  rw [tsum_comm, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [ENNReal.tsum_mul_left]
  congr 1
  exact (Equiv.subRight y).tsum_eq g

theorem tsum_atm : ∑' z, atm z = 1 := by
  rw [tsum_eq_single 0]
  · simp [atm]
  · intro y hy; simp [atm, hy]

theorem tsum_cp (K : (Fin 6 → ℤ) → ℝ≥0∞) (n : ℕ) : ∑' z, cp K n z = (∑' z, K z) ^ n := by
  induction n with
  | zero => simp [cp, tsum_atm]
  | succ n ih => rw [cp_succ, tsum_conv, ih, pow_succ']

/-- Height of a convolution. -/
theorem iSup_conv_le (f g : (Fin 6 → ℤ) → ℝ≥0∞) (z : Fin 6 → ℤ) :
    (f ⋆ᵣ₊ g) z ≤ (∑' y, f y) * ⨆ x, g x := by
  rw [conv_eq, ← ENNReal.tsum_mul_right]
  exact tsum_le_tsum fun y => mul_le_mul_right (le_iSup g (z - y)) _

theorem norm_add_pow_le (u v : EuclideanSpace ℝ (Fin 6)) (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) :
    ‖u + v‖ ^ (2 * p) ≤ 8 * (‖u‖ ^ (2 * p) + ‖v‖ ^ (2 * p)) := by
  have h := norm_add_le u v
  have h0 := norm_nonneg (u + v)
  have ha := norm_nonneg u
  have hb := norm_nonneg v
  have h2 : ‖u + v‖ ^ 2 ≤ 2 * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
    nlinarith [sq_nonneg (‖u‖ - ‖v‖), pow_le_pow_left₀ h0 h 2]
  interval_cases p
  · simp only [mul_one]; nlinarith [sq_nonneg ‖u‖, sq_nonneg ‖v‖]
  · have h4 : ‖u + v‖ ^ 4 ≤ (2 * (‖u‖ ^ 2 + ‖v‖ ^ 2)) ^ 2 := by
      calc ‖u + v‖ ^ 4 = (‖u + v‖ ^ 2) ^ 2 := by ring
        _ ≤ _ := pow_le_pow_left₀ (by positivity) h2 2
    norm_num
    nlinarith [sq_nonneg (‖u‖ ^ 2 - ‖v‖ ^ 2)]

theorem latticeEuclid_add (x y : Fin 6 → ℤ) :
    latticeEuclid (x + y) = latticeEuclid x + latticeEuclid y := by
  ext i; simp [latticeEuclid]

theorem wt_add_le (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (x y : Fin 6 → ℤ) :
    wt p (x + y) ≤ 8 * (wt p x + wt p y) := by
  unfold wt
  rw [latticeEuclid_add]
  calc _ ≤ ENNReal.ofReal (8 * (‖latticeEuclid x‖ ^ (2 * p) + ‖latticeEuclid y‖ ^ (2 * p))) :=
        ENNReal.ofReal_le_ofReal (norm_add_pow_le _ _ p hp1 hp2)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (by positivity) (by positivity)]
        norm_num

/-- Weighted moment of a convolution. -/
theorem mom_conv_le (p : ℕ) (hp1 : 1 ≤ p) (hp2 : p ≤ 2) (f g : (Fin 6 → ℤ) → ℝ≥0∞) :
    mom p (f ⋆ᵣ₊ g) ≤ 8 * (mom p f * ∑' z, g z + (∑' z, f z) * mom p g) := by
  unfold mom
  simp_rw [conv_eq, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  have : ∀ y : Fin 6 → ℤ, ∑' z, wt p z * (f y * g (z - y)) =
      ∑' x, wt p (y + x) * (f y * g x) := fun y => by
    rw [← (Equiv.addLeft y).tsum_eq]
    exact tsum_congr fun x => by simp
  simp_rw [this]
  calc _ ≤ ∑' y, ∑' x, 8 * ((wt p y * f y) * g x + f y * (wt p x * g x)) :=
        tsum_le_tsum fun y => tsum_le_tsum fun x => by
          calc wt p (y + x) * (f y * g x) ≤ (8 * (wt p y + wt p x)) * (f y * g x) :=
                mul_le_mul_left (wt_add_le p hp1 hp2 y x) _
            _ = _ := by ring
    _ = _ := by
        simp_rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left,
          ENNReal.tsum_mul_right]

end Auxiliary523

end Z6

end
