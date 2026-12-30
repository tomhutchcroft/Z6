module

public import Mathlib
public import Z6.External.YoungConvolution
public import Z6.Defs.Sec5
import Z6.Bridge.Law

/-!
# Series estimates for the entry and exceptional rows

Hölder and Young estimates for nonnegative series on the lattice, the reduction of a row
functional to a tested cluster sum of a translation-invariant test, and the Cauchy-Schwarz bound
for a square-summable family of integrals.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2525

/-- Two-factor Hölder for nonnegative series with exponents `α + β = 1`. -/
theorem tsum_holder_two (a b : (Fin 6 → ℤ) → ℝ≥0∞) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (h : α + β = 1) :
    ∑' i, a i ^ α * b i ^ β ≤ (∑' i, a i) ^ α * (∑' i, b i) ^ β := by
  have := tsum_mul_rpow_three_le a b (fun _ => (1 : ℝ≥0∞)) hα hβ le_rfl (by linarith)
  simpa using this

/-- Interpolation of a series between the exponents `1` and `3/2`. -/
theorem tsum_rpow_interp (K : (Fin 6 → ℤ) → ℝ≥0∞) {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) :
    ∑' y, K y ^ (θ + 3 / 2 * (1 - θ)) ≤
      (∑' y, K y) ^ θ * (∑' y, K y ^ (3 / 2 : ℝ)) ^ (1 - θ) := by
  have h := tsum_holder_two K (fun y => K y ^ (3 / 2 : ℝ)) (α := θ) (β := 1 - θ) h0
    (by linarith) (by ring)
  refine le_trans (le_of_eq (tsum_congr fun y => ?_)) h
  rw [← ENNReal.rpow_mul, ← ENNReal.rpow_add_of_nonneg _ _ h0 (by nlinarith)]

/-- From a bound on a root to a bound on the power. -/
theorem le_ofReal_rpow_of_rpow_le {X : ℝ≥0∞} {b p : ℝ} (hb : 0 ≤ b) (hp : 0 < p)
    (h : X ^ (1 / p) ≤ ENNReal.ofReal b) : X ≤ ENNReal.ofReal (b ^ p) := by
  have h2 := ENNReal.rpow_le_rpow h hp.le
  rwa [← ENNReal.rpow_mul, one_div_mul_cancel hp.ne', ENNReal.rpow_one,
    ENNReal.ofReal_rpow_of_nonneg hb hp.le] at h2

/-- The `6/5` norm is at most the geometric mean of the `1` and `3/2` norms. -/
theorem norm65_le (K : (Fin 6 → ℤ) → ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∑' y, K y ≤ ENNReal.ofReal a)
    (h32 : (∑' y, K y ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) ≤ ENNReal.ofReal b) :
    (∑' y, K y ^ (6 / 5 : ℝ)) ^ (1 / (6 / 5) : ℝ) ≤
      ENNReal.ofReal (a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ)) := by
  have hS := le_ofReal_rpow_of_rpow_le hb (by norm_num) h32
  have hi := tsum_rpow_interp K (θ := 3 / 5) (by norm_num) (by norm_num)
  rw [show (3 / 5 : ℝ) + 3 / 2 * (1 - 3 / 5) = 6 / 5 by norm_num] at hi
  have hi2 : ∑' y, K y ^ (6 / 5 : ℝ) ≤
      ENNReal.ofReal a ^ (3 / 5 : ℝ) * ENNReal.ofReal (b ^ (3 / 2 : ℝ)) ^ (1 - 3 / 5 : ℝ) :=
    hi.trans (mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num))
      (ENNReal.rpow_le_rpow hS (by norm_num)))
  refine (ENNReal.rpow_le_rpow hi2 (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  congr 1
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hb]
  norm_num

/-- The `4/3` norm is at most `‖K‖₁^(1/4) ‖K‖_(3/2)^(3/4)`. -/
theorem norm43_le (K : (Fin 6 → ℤ) → ℝ≥0∞) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h1 : ∑' y, K y ≤ ENNReal.ofReal a)
    (h32 : (∑' y, K y ^ (3 / 2 : ℝ)) ^ (1 / (3 / 2) : ℝ) ≤ ENNReal.ofReal b) :
    (∑' y, K y ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) ≤
      ENNReal.ofReal (a ^ (1 / 4 : ℝ) * b ^ (3 / 4 : ℝ)) := by
  have hS := le_ofReal_rpow_of_rpow_le hb (by norm_num) h32
  have hi := tsum_rpow_interp K (θ := 1 / 3) (by norm_num) (by norm_num)
  rw [show (1 / 3 : ℝ) + 3 / 2 * (1 - 1 / 3) = 4 / 3 by norm_num] at hi
  have hi2 : ∑' y, K y ^ (4 / 3 : ℝ) ≤
      ENNReal.ofReal a ^ (1 / 3 : ℝ) * ENNReal.ofReal (b ^ (3 / 2 : ℝ)) ^ (1 - 1 / 3 : ℝ) :=
    hi.trans (mul_le_mul' (ENNReal.rpow_le_rpow h1 (by norm_num))
      (ENNReal.rpow_le_rpow hS (by norm_num)))
  refine (ENNReal.rpow_le_rpow hi2 (by norm_num)).trans (le_of_eq ?_)
  rw [ENNReal.ofReal_rpow_of_nonneg ha (by norm_num),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    ← ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num)]
  congr 1
  rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul ha,
    ← Real.rpow_mul (by positivity), ← Real.rpow_mul hb]
  norm_num

/-- Reflection of a correlation into a convolution. -/
theorem corr_eq_conv (K g : (Fin 6 → ℤ) → ℝ≥0∞) (y : Fin 6 → ℤ) :
    ∑' u, K u * g (u + y) = ∑' u, K (-u) * g (y - u) := by
  rw [← (Equiv.neg (Fin 6 → ℤ)).tsum_eq (fun u => K u * g (u + y))]
  refine tsum_congr fun u => ?_
  simp only [Equiv.neg_apply]
  congr 2
  abel

/-- Reflection leaves a power series unchanged. -/
theorem tsum_neg_rpow (K : (Fin 6 → ℤ) → ℝ≥0∞) (p : ℝ) :
    ∑' u, K (-u) ^ p = ∑' u, K u ^ p :=
  (Equiv.neg (Fin 6 → ℤ)).tsum_eq (fun u => K u ^ p)

/-- Young for a correlation: `‖K ⋆ g‖_r ≤ ‖K‖_p ‖g‖_q`. -/
theorem corr_young (K g : (Fin 6 → ℤ) → ℝ≥0∞) {p q r : ℝ} (hp : 1 ≤ p) (hq : 1 ≤ q)
    (hr : 1 ≤ r) (h : 1 / p + 1 / q = 1 + 1 / r) :
    (∑' y, (∑' u, K u * g (u + y)) ^ r) ^ (1 / r) ≤
      (∑' u, K u ^ p) ^ (1 / p) * (∑' u, g u ^ q) ^ (1 / q) := by
  have hy := young_tsum_le hp hq hr h (fun u => K (-u)) g
  rw [tsum_neg_rpow] at hy
  refine le_trans (le_of_eq ?_) hy
  congr 1
  exact tsum_congr fun y => by rw [corr_eq_conv]

/-- Young for a convolution with the interaction-type kernel in `ℓ¹`. -/
theorem conv_young_one (J K : (Fin 6 → ℤ) → ℝ≥0∞) {q : ℝ} (hq : 1 ≤ q) :
    (∑' z, (∑' x, J x * K (z - x)) ^ q) ^ (1 / q) ≤
      (∑' x, J x) * (∑' u, K u ^ q) ^ (1 / q) := by
  have hy := young_tsum_le le_rfl hq hq (by ring) J K
  simpa using hy

/-- Hölder with exponents `4` and `4/3` for the error rows. -/
theorem tsum_sqrt_holder (K E g : (Fin 6 → ℤ) → ℝ≥0∞) :
    ∑' x, K x ^ (1 / 2 : ℝ) * E x ^ (1 / 2 : ℝ) * g x ≤
      (∑' x, E x ^ (2 : ℝ)) ^ (1 / 4 : ℝ) *
        (∑' x, K x ^ (2 / 3 : ℝ) * g x ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
  have h := tsum_holder_two (fun x => E x ^ (2 : ℝ))
    (fun x => K x ^ (2 / 3 : ℝ) * g x ^ (4 / 3 : ℝ)) (α := 1 / 4) (β := 3 / 4)
    (by norm_num) (by norm_num) (by norm_num)
  refine le_trans (le_of_eq (tsum_congr fun x => ?_)) h
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 3 / 4), ← ENNReal.rpow_mul,
    ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
  norm_num
  ring

/-- The square norm of an error-row test `y ↦ (∑ u, K u^(2/3) g(u+y)^(4/3))^(3/4)`. -/
theorem err_test_norm (K g : (Fin 6 → ℤ) → ℝ≥0∞) :
    (∑' y, ((∑' u, K u ^ (2 / 3 : ℝ) * g (u + y) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)) ^ (2 : ℝ)) ^
        (1 / 2 : ℝ) ≤
      (∑' u, K u) ^ (1 / 2 : ℝ) * (∑' u, g u ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ) := by
  have hy := corr_young (fun u => K u ^ (2 / 3 : ℝ)) (fun u => g u ^ (4 / 3 : ℝ))
    (p := 3 / 2) (q := 1) (r := 3 / 2) (by norm_num) le_rfl (by norm_num) (by norm_num)
  simp only [← ENNReal.rpow_mul, ENNReal.rpow_one, div_one] at hy
  norm_num at hy
  set S := ∑' y, (∑' u, K u ^ (2 / 3 : ℝ) * g (u + y) ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ)
  have hS : S ≤ ((∑' u, K u) ^ (2 / 3 : ℝ) * ∑' u, g u ^ (4 / 3 : ℝ)) ^ (3 / 2 : ℝ) := by
    have := ENNReal.rpow_le_rpow hy (by norm_num : (0 : ℝ) ≤ 3 / 2)
    rwa [← ENNReal.rpow_mul, show (2 / 3 : ℝ) * (3 / 2) = 1 by norm_num,
      ENNReal.rpow_one] at this
  have hc : ∑' y, ((∑' u, K u ^ (2 / 3 : ℝ) * g (u + y) ^ (4 / 3 : ℝ)) ^ (3 / 4 : ℝ)) ^
      (2 : ℝ) = S := by
    refine tsum_congr fun y => ?_
    rw [← ENNReal.rpow_mul]
    norm_num
  rw [hc]
  refine (ENNReal.rpow_le_rpow hS (by norm_num)).trans (le_of_eq ?_)
  rw [← ENNReal.rpow_mul, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul]
  norm_num

/-- The test built from a row bound `F`: `z ↦ ∑ a, J(a) F(a + z)`. -/
noncomputable def rowTest (L : ℕ) (F : (Fin 6 → ℤ) → ℝ≥0∞) (z : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' a, ENNReal.ofReal (interaction L a) * F (a + z)

theorem rowTest_apply (L : ℕ) (F : (Fin 6 → ℤ) → ℝ≥0∞) (z : Fin 6 → ℤ) :
    rowTest L F z = ∑' a, ENNReal.ofReal (interaction L a) * F (a + z) := by
  rw [rowTest]

/-- A row functional is at most the tested cluster sum of a translation-invariant test, once
each row tested against the shifted test is bounded by a function of the displacement. -/
theorem sourceRowRate_le_testedSum (L : ℕ) (β : ℝ≥0)
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) (g F : (Fin 6 → ℤ) → ℝ≥0∞)
    (hF : ∀ (C : Finset (Fin 6 → ℤ)) (a w : Fin 6 → ℤ), ∑' x, ρ C a x * g (x - w) ≤ F (a - w))
    (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    sourceRowRate L β ρ g C w ≤
      ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 *
        testedSum (rowTest L F) C w := by
  classical
  unfold sourceRowRate finLift
  split_ifs with hC
  swap
  · exact zero_le
  set Cf := hC.toFinset
  have hCe : C = (Cf : Set (Fin 6 → ℤ)) := (Set.Finite.coe_toFinset hC).symm
  refine mul_le_mul' le_rfl ?_
  have hJ : ∀ a, ENNReal.ofReal (attachWeight L Cf a) =
      ∑ c ∈ Cf, ENNReal.ofReal (interaction L (a - c)) := fun a =>
    ENNReal.ofReal_sum_of_nonneg fun c _ => Bridge.interaction_nonneg L _
  calc ∑' a, ∑' x, ENNReal.ofReal (attachWeight L Cf a) * ρ Cf a x * g (x - w)
      = ∑' a, ENNReal.ofReal (attachWeight L Cf a) * ∑' x, ρ Cf a x * g (x - w) := by
        refine tsum_congr fun a => ?_
        rw [← ENNReal.tsum_mul_left]
        exact tsum_congr fun x => by ring
    _ ≤ ∑' a, ENNReal.ofReal (attachWeight L Cf a) * F (a - w) :=
        tsum_le_tsum fun a => mul_le_mul' le_rfl (hF Cf a w)
    _ = ∑ c ∈ Cf, ∑' a, ENNReal.ofReal (interaction L (a - c)) * F (a - w) := by
        simp_rw [hJ, Finset.sum_mul]
        exact Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)
    _ = ∑ c ∈ Cf, rowTest L F (c - w) := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [rowTest, ← (Equiv.addRight c).tsum_eq]
        refine tsum_congr fun a => ?_
        simp only [Equiv.coe_addRight, add_sub_cancel_right]
        congr 2
        abel
    _ = testedSum (rowTest L F) C w := by
        rw [testedSum, hCe, Finset.tsum_subtype' Cf (fun v => rowTest L F (v - w))]

/-- Cauchy-Schwarz in the time variable for a square-summable family of integrals. -/
theorem tsum_lintegral_sq_le {ν : Measure ℝ} (f : (Fin 6 → ℤ) → ℝ → ℝ≥0∞)
    (hf : ∀ y, AEMeasurable (f y) ν) (M : ℝ≥0∞)
    (hM : ∀ᵐ s ∂ν, ∑' y, f y s ^ (2 : ℝ) ≤ M) :
    ∑' y, (∫⁻ s, f y s ∂ν) ^ (2 : ℝ) ≤ ν Set.univ ^ (2 : ℝ) * M := by
  have hcs : ∀ y, (∫⁻ s, f y s ∂ν) ^ (2 : ℝ) ≤ ν Set.univ * ∫⁻ s, f y s ^ (2 : ℝ) ∂ν := by
    intro y
    have h := ENNReal.lintegral_mul_le_Lp_mul_Lq ν (p := 2) (q := 2) Real.HolderConjugate.two_two
      (hf y) (aemeasurable_const (b := (1 : ℝ≥0∞)))
    simp only [Pi.mul_apply, mul_one, ENNReal.one_rpow, lintegral_const, one_mul] at h
    have h2 := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 2)
    rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
      show (1 / 2 : ℝ) * 2 = 1 by norm_num, ENNReal.rpow_one, ENNReal.rpow_one] at h2
    rw [mul_comm]
    exact h2
  calc ∑' y, (∫⁻ s, f y s ∂ν) ^ (2 : ℝ)
      ≤ ∑' y, ν Set.univ * ∫⁻ s, f y s ^ (2 : ℝ) ∂ν := tsum_le_tsum hcs
    _ = ν Set.univ * ∫⁻ s, ∑' y, f y s ^ (2 : ℝ) ∂ν := by
        rw [ENNReal.tsum_mul_left, lintegral_tsum fun y => (hf y).pow_const _]
    _ ≤ ν Set.univ * ∫⁻ _, M ∂ν := mul_le_mul' le_rfl (lintegral_mono_ae hM)
    _ = ν Set.univ ^ (2 : ℝ) * M := by
        rw [lintegral_const, ENNReal.rpow_two, sq]
        ring

/-- A finite constant factor comes out of an `L^m` mean. -/
theorem lintegral_const_mul_pow_root {α : Type*} [MeasurableSpace α] (μ : Measure α) (m : ℕ)
    (hm : 1 ≤ m) {κ : ℝ≥0∞} (hκ : κ ≠ ⊤) (f : α → ℝ≥0∞) :
    (∫⁻ p, (κ * f p) ^ m ∂μ) ^ (1 / (m : ℝ)) = κ * (∫⁻ p, f p ^ m ∂μ) ^ (1 / (m : ℝ)) := by
  have hm0 : (0 : ℝ) < m := by exact_mod_cast hm
  simp_rw [mul_pow]
  rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hκ),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    mul_one_div_cancel hm0.ne', ENNReal.rpow_one]

end Auxiliary2525
end Z6
