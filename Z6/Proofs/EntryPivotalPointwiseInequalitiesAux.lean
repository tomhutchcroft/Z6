module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8

/-! # Convolution algebra for the pivotal pointwise inequalities -/

@[expose] public section

open Filter MeasureTheory UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology

namespace Z6
namespace Auxiliary527

open DiscreteConvolution

abbrev Pt := Fin 6 → ℤ

/-- The convolution as a sum over the first factor. -/
theorem conv_eq_tsum {R : Type*} [NonUnitalNonAssocSemiring R] [TopologicalSpace R]
    (f g : Pt → R) (x : Pt) :
    (f ⋆ᵣ₊ g) x = ∑' y, f y * g (x - y) := by
  rw [DiscreteConvolution.addRingConvolution_apply]
  let e : Pt ≃ DiscreteConvolution.addFiber x :=
    { toFun := fun y => ⟨(y, x - y), by simp [DiscreteConvolution.mem_addFiber]⟩
      invFun := fun ab => ab.1.1
      left_inv := fun y => rfl
      right_inv := fun ab => by
        obtain ⟨⟨a, b⟩, hab⟩ := ab
        have h : a + b = x := DiscreteConvolution.mem_addFiber.1 hab
        subst h
        simp }
  exact (e.tsum_eq fun ab => f ab.1.1 * g ab.1.2).symm

theorem conv_comm (f g : Pt → ℝ≥0∞) : f ⋆ᵣ₊ g = g ⋆ᵣ₊ f :=
  DiscreteConvolution.addRingConvolution_comm f g

theorem conv_eq_tsum' (f g : Pt → ℝ≥0∞) (z : Pt) :
    (f ⋆ᵣ₊ g) z = ∑' x, f (z - x) * g x := by
  rw [conv_eq_tsum]
  exact ((Equiv.subLeft z).tsum_eq (fun y => f y * g (z - y))).symm.trans
    (tsum_congr fun x => by simp)

theorem conv_assoc (f g h : Pt → ℝ≥0∞) : (f ⋆ᵣ₊ g) ⋆ᵣ₊ h = f ⋆ᵣ₊ (g ⋆ᵣ₊ h) := by
  funext x
  simp only [conv_eq_tsum]
  simp_rw [← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  rw [← (Equiv.addLeft y).tsum_eq]
  refine tsum_congr fun w => ?_
  simp only [Equiv.coe_addLeft, add_sub_cancel_left, mul_assoc, sub_sub]

/-- The convolution unit. -/
noncomputable def atomE : Pt → ℝ≥0∞ := fun z => if z = 0 then 1 else 0

theorem atomE_conv (f : Pt → ℝ≥0∞) : atomE ⋆ᵣ₊ f = f := by
  funext x
  rw [conv_eq_tsum, tsum_eq_single 0]
  · simp [atomE]
  · intro y hy
    simp [atomE, hy]

theorem conv_atomE (f : Pt → ℝ≥0∞) : f ⋆ᵣ₊ atomE = f := by
  rw [conv_comm, atomE_conv]

theorem tsum_conv (f g : Pt → ℝ≥0∞) : ∑' z, (f ⋆ᵣ₊ g) z = (∑' x, f x) * ∑' x, g x := by
  simp only [conv_eq_tsum]
  rw [ENNReal.tsum_mul_right.symm]
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  refine tsum_congr fun y => ?_
  rw [← (Equiv.addLeft y).tsum_eq]
  refine tsum_congr fun w => ?_
  simp

theorem conv_mono {f f' g g' : Pt → ℝ≥0∞} (hf : ∀ x, f x ≤ f' x) (hg : ∀ x, g x ≤ g' x)
    (z : Pt) : (f ⋆ᵣ₊ g) z ≤ (f' ⋆ᵣ₊ g') z := by
  simp only [conv_eq_tsum]
  exact tsum_le_tsum fun y => mul_le_mul' (hf y) (hg _)

theorem conv_smul_right (c : ℝ≥0∞) (f g : Pt → ℝ≥0∞) (z : Pt) :
    (f ⋆ᵣ₊ (fun x => c * g x)) z = c * (f ⋆ᵣ₊ g) z := by
  simp only [conv_eq_tsum, ← ENNReal.tsum_mul_left]
  exact tsum_congr fun y => by ring

theorem conv_ne_top {f g : Pt → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤) (hg : ∑' x, g x ≠ ⊤) (z : Pt) :
    (f ⋆ᵣ₊ g) z ≠ ⊤ := by
  refine ne_top_of_le_ne_top ?_ (le_tsum (fun z => (f ⋆ᵣ₊ g) z) z)
  rw [tsum_conv]
  exact ENNReal.mul_ne_top hf hg

theorem tsum_conv_ne_top {f g : Pt → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤) (hg : ∑' x, g x ≠ ⊤) :
    ∑' x, (f ⋆ᵣ₊ g) x ≠ ⊤ := by
  rw [tsum_conv]
  exact ENNReal.mul_ne_top hf hg

/-- Real convolution is the real part of the `ℝ≥0∞` convolution of finite functions. -/
theorem conv_toReal {f g : Pt → ℝ≥0∞} (hf : ∀ x, f x ≠ ⊤) (hg : ∀ x, g x ≠ ⊤) (z : Pt) :
    ((f ⋆ᵣ₊ g) z).toReal =
      ((fun x => (f x).toReal) ⋆ᵣ₊ (fun x => (g x).toReal)) z := by
  rw [conv_eq_tsum, conv_eq_tsum, ENNReal.tsum_toReal_eq (fun y => ENNReal.mul_ne_top (hf _) (hg _))]
  exact tsum_congr fun y => ENNReal.toReal_mul

theorem ne_top_of_tsum {f : Pt → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤) (x : Pt) : f x ≠ ⊤ :=
  ne_top_of_le_ne_top hf (le_tsum _ x)

/-- The real convolution of finite functions, as a real series. -/
theorem conv_toReal_tsum {f g : Pt → ℝ≥0∞} (hf : ∀ x, f x ≠ ⊤) (hg : ∀ x, g x ≠ ⊤) (z : Pt) :
    ((f ⋆ᵣ₊ g) z).toReal = ∑' w, (f w).toReal * (g (z - w)).toReal := by
  rw [conv_eq_tsum, ENNReal.tsum_toReal_eq (fun y => ENNReal.mul_ne_top (hf _) (hg _))]
  exact tsum_congr fun y => ENNReal.toReal_mul

theorem summable_conv_term {f g : Pt → ℝ≥0∞} (hf : ∑' x, f x ≠ ⊤) (hg : ∑' x, g x ≠ ⊤)
    (z : Pt) : Summable fun w => (f w).toReal * (g (z - w)).toReal := by
  have h : ∑' w, f w * g (z - w) ≠ ⊤ := by
    rw [← conv_eq_tsum]; exact conv_ne_top hf hg z
  have := ENNReal.summable_toReal h
  simpa only [ENNReal.toReal_mul] using this

/-- The `ℝ≥0∞` convolution powers, in the shape of the real ones. -/
noncomputable def cpE (K : Pt → ℝ≥0∞) : ℕ → Pt → ℝ≥0∞
  | 0 => atomE
  | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K

/-- The real convolution powers, in the shape of the statement. -/
noncomputable def cpR (K : Pt → ℝ) : ℕ → Pt → ℝ
  | 0 => fun z => if z = 0 then 1 else 0
  | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K

theorem cpE_succ_succ (K : Pt → ℝ≥0∞) (n : ℕ) : cpE K (n + 2) = K ⋆ᵣ₊ cpE K (n + 1) := by
  simp only [cpE]
  rw [Function.iterate_succ_apply']

theorem cpR_succ_succ (K : Pt → ℝ) (n : ℕ) : cpR K (n + 2) = K ⋆ᵣ₊ cpR K (n + 1) := by
  simp only [cpR]
  rw [Function.iterate_succ_apply']

theorem cpE_zero (K : Pt → ℝ≥0∞) : cpE K 0 = atomE := by simp [cpE]

theorem cpE_one (K : Pt → ℝ≥0∞) : cpE K 1 = K := by simp [cpE]

theorem cpE_succ (K : Pt → ℝ≥0∞) (n : ℕ) : cpE K (n + 1) = K ⋆ᵣ₊ cpE K n := by
  cases n with
  | zero => simp [cpE, conv_atomE]
  | succ n => exact cpE_succ_succ K n

theorem tsum_cpE (K : Pt → ℝ≥0∞) (n : ℕ) :
    ∑' x, cpE K n x = (∑' x, K x) ^ n := by
  induction n with
  | zero => simp [cpE, atomE]
  | succ n ih => rw [cpE_succ]; simp only [tsum_conv]; rw [ih, pow_succ']

theorem cpE_ne_top {K : Pt → ℝ≥0∞} (hK : ∑' x, K x ≠ ⊤) (n : ℕ) (x : Pt) : cpE K n x ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.pow_ne_top hK) ((le_tsum _ x).trans_eq (tsum_cpE K n))

theorem cpR_eq {K : Pt → ℝ≥0∞} (hK : ∑' x, K x ≠ ⊤) (n : ℕ) :
    cpR (fun x => (K x).toReal) n = fun x => (cpE K n x).toReal := by
  have hKx : ∀ x, K x ≠ ⊤ := fun x => ne_top_of_le_ne_top hK (le_tsum _ x)
  induction n with
  | zero => funext x; by_cases hx : x = 0 <;> simp [cpR, cpE, atomE, hx]
  | succ n ih =>
    cases n with
    | zero => simp [cpR, cpE]
    | succ n =>
      rw [cpR_succ_succ, ih, cpE_succ_succ]
      funext z
      rw [conv_toReal hKx (cpE_ne_top hK _)]

theorem cpE_mono {K K' : Pt → ℝ≥0∞} (h : ∀ x, K x ≤ K' x) (n : ℕ) (x : Pt) :
    cpE K n x ≤ cpE K' n x := by
  induction n generalizing x with
  | zero => exact le_rfl
  | succ n ih => rw [cpE_succ, cpE_succ]; exact conv_mono h ih x

end Auxiliary527
end Z6
