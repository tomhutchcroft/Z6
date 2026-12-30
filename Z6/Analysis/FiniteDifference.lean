module

public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.Data.Matrix.Mul
import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Defs

/-!
# Symmetric finite-difference stencil and Taylor bound

Taylor estimates (first part of the file) for a `C^(n+1)` function on `[-1, 1]`.
-/

public section

open Set Nat
open scoped Pointwise Matrix BigOperators

universe u

namespace Z6

namespace FiniteDifference

private lemma exists_weights (q : ℕ) :
    ∃ c : Fin q → ℝ, ∀ l : ℕ, 1 ≤ l → l ≤ q →
      ∑ i : Fin q, c i * (((i : ℕ) : ℝ) + 1) ^ (2 * l) = if l = 1 then 1 else 0 := by
  classical
  set x : Fin q → ℝ := fun i => (((i : ℕ) : ℝ) + 1) ^ 2 with hx
  have hxpos : ∀ i, 0 < x i := fun i => by simp only [hx]; positivity
  have hinj : Function.Injective x := by
    intro i j hij
    simp only [hx] at hij
    have h1 : (((i : ℕ) : ℝ) + 1) = (((j : ℕ) : ℝ) + 1) := by
      have := (sq_eq_sq₀ (by positivity) (by positivity)).1 hij
      exact this
    exact Fin.ext (by exact_mod_cast (add_right_cancel h1))
  have hdet : (Matrix.vandermonde x).transpose.det ≠ 0 := by
    rw [Matrix.det_transpose]; exact Matrix.det_vandermonde_ne_zero_iff.2 hinj
  set M := (Matrix.vandermonde x).transpose with hM
  have hu : IsUnit M.det := (isUnit_iff_ne_zero).2 hdet
  set e : Fin q → ℝ := fun l => if (l : ℕ) = 0 then 1 else 0 with he
  set d : Fin q → ℝ := M⁻¹ *ᵥ e with hd
  have hMd : M *ᵥ d = e := by
    rw [hd, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hu, Matrix.one_mulVec]
  refine ⟨fun i => d i / x i, fun l hl1 hlq => ?_⟩
  have key := congrFun hMd ⟨l - 1, by omega⟩
  simp only [Matrix.mulVec, dotProduct, hM, Matrix.transpose_apply, Matrix.vandermonde_apply,
    he] at key
  have e1 : (if (l - 1 = 0) then (1:ℝ) else 0) = if l = 1 then 1 else 0 := by
    by_cases h : l = 1
    · simp [h]
    · have : l - 1 ≠ 0 := by omega
      simp [h, this]
  rw [← e1, ← key]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hxi := (hxpos i).ne'
  have : (((i : ℕ) : ℝ) + 1) ^ (2 * l) = x i ^ (l - 1) * x i := by
    rw [← pow_succ, show l - 1 + 1 = l by omega, hx, ← pow_mul, mul_comm]
  rw [this]
  field_simp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private lemma iDW_subset {f : ℝ → E} {N : ℕ} (hf : ContDiffOn ℝ (N : WithTop ℕ∞) f (Icc (-1) 1))
    {x : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) {k : ℕ} (hk : k ≤ N) {y : ℝ} (hy : y ∈ Icc 0 x) :
    iteratedDerivWithin k f (Icc 0 x) y = iteratedDerivWithin k f (Icc (-1) 1) y := by
  unfold iteratedDerivWithin
  rw [iteratedFDerivWithin_subset (Icc_subset_Icc (by norm_num) hx1) (uniqueDiffOn_Icc hx)
    (uniqueDiffOn_Icc (by norm_num)) (hf.of_le (by exact_mod_cast hk)) hy]

/-- Taylor estimate to the right of the origin. -/
private lemma taylor_pos {f : ℝ → E} {n : ℕ} {K : ℝ}
    (hf : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f (Icc (-1) 1))
    (hK : ∀ y ∈ Icc (-1 : ℝ) 1, ‖iteratedDerivWithin (n + 1) f (Icc (-1) 1) y‖ ≤ K)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ‖f x - ∑ k ∈ Finset.range (n + 1), (((k ! : ℝ)⁻¹ * x ^ k) •
      iteratedDerivWithin k f (Icc (-1) 1) 0)‖ ≤ K * x ^ (n + 1) / n ! := by
  have hsub : Icc 0 x ⊆ Icc (-1 : ℝ) 1 := Icc_subset_Icc (by norm_num) hx1
  have hf' : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) f (Icc 0 x) := by
    have := hf.mono hsub
    simpa using this
  have h1 := taylor_mean_remainder_bound (f := f) (a := 0) (b := x) (C := K) (x := x) (n := n)
    hf' ⟨hx0.le, le_rfl⟩ (fun y hy => by
      rw [iDW_subset hf hx0 hx1 le_rfl hy]; exact hK y (hsub hy))
  rw [taylor_within_apply] at h1
  have h2 : ∑ k ∈ Finset.range (n + 1), (((k ! : ℝ)⁻¹ * (x - 0) ^ k) •
      iteratedDerivWithin k f (Icc 0 x) 0) = ∑ k ∈ Finset.range (n + 1), (((k ! : ℝ)⁻¹ * x ^ k) •
      iteratedDerivWithin k f (Icc (-1) 1) 0) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [iDW_subset hf hx0 hx1 (by have := Finset.mem_range.1 hk; omega) ⟨le_rfl, hx0.le⟩, sub_zero]
  rw [h2, sub_zero] at h1
  exact h1

/-- Two-sided Taylor estimate for the even part. -/
private lemma taylor_sym {f : ℝ → E} {n : ℕ} {K : ℝ}
    (hf : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) f (Icc (-1) 1))
    (hK : ∀ y ∈ Icc (-1 : ℝ) 1, ‖iteratedDerivWithin (n + 1) f (Icc (-1) 1) y‖ ≤ K)
    {x : ℝ} (hx0 : 0 < x) (hx1 : x ≤ 1) :
    ‖f x + f (-x) - ∑ k ∈ Finset.range (n + 1), (((k ! : ℝ)⁻¹ * (x ^ k + (-x) ^ k)) •
      iteratedDerivWithin k f (Icc (-1) 1) 0)‖ ≤ 2 * (K * x ^ (n + 1) / n !) := by
  have hI : (-(Icc (-1 : ℝ) 1)) = Icc (-1) 1 := by simp [Set.neg_Icc]
  have hneg : ∀ y ∈ Icc (-1 : ℝ) 1, -y ∈ Icc (-1 : ℝ) 1 := fun y hy => by
    simpa [Set.neg_Icc] using (Set.neg_mem_neg.2 hy)
  have hg : ContDiffOn ℝ ((n + 1 : ℕ) : WithTop ℕ∞) (fun t => f (-t)) (Icc (-1) 1) :=
    hf.comp contDiff_neg.contDiffOn (fun y hy => hneg y hy)
  have hder : ∀ k (y : ℝ), iteratedDerivWithin k (fun t => f (-t)) (Icc (-1) 1) y =
      (-1 : ℝ) ^ k • iteratedDerivWithin k f (Icc (-1) 1) (-y) := by
    intro k y
    rw [iteratedDerivWithin_comp_neg, hI]
  have hgK : ∀ y ∈ Icc (-1 : ℝ) 1,
      ‖iteratedDerivWithin (n + 1) (fun t => f (-t)) (Icc (-1) 1) y‖ ≤ K := by
    intro y hy
    rw [hder, norm_smul]
    simpa using hK (-y) (hneg y hy)
  have h1 := taylor_pos hf hK hx0 hx1
  have h2 := taylor_pos hg hgK hx0 hx1
  have e : ∀ k, (((k ! : ℝ)⁻¹ * x ^ k) •
      iteratedDerivWithin k (fun t => f (-t)) (Icc (-1) 1) 0) =
      (((k ! : ℝ)⁻¹ * (-x) ^ k) • iteratedDerivWithin k f (Icc (-1) 1) 0) := by
    intro k
    rw [hder, neg_zero, smul_smul, neg_pow x k]
    congr 1
    ring
  simp only [e] at h2
  have h3 := norm_add_le (f x - ∑ k ∈ Finset.range (n + 1), (((k ! : ℝ)⁻¹ * x ^ k) •
      iteratedDerivWithin k f (Icc (-1) 1) 0))
    (f (-x) - ∑ k ∈ Finset.range (n + 1), (((k ! : ℝ)⁻¹ * (-x) ^ k) •
      iteratedDerivWithin k f (Icc (-1) 1) 0))
  have h4 : f x + f (-x) - ∑ k ∈ Finset.range (n + 1), (((k ! : ℝ)⁻¹ * (x ^ k + (-x) ^ k)) •
      iteratedDerivWithin k f (Icc (-1) 1) 0) =
      (f x - ∑ k ∈ Finset.range (n + 1), (((k ! : ℝ)⁻¹ * x ^ k) •
        iteratedDerivWithin k f (Icc (-1) 1) 0)) +
      (f (-x) - ∑ k ∈ Finset.range (n + 1), (((k ! : ℝ)⁻¹ * (-x) ^ k) •
        iteratedDerivWithin k f (Icc (-1) 1) 0)) := by
    simp only [mul_add, add_smul, Finset.sum_add_distrib]
    abel
  rw [h4]
  linarith

/-- The stencil weights of the symmetric finite difference with `q` nonzero nodes. -/
noncomputable def weights (q : ℕ) : Fin q → ℝ := Classical.choose (exists_weights q)

private lemma weights_spec (q : ℕ) {l : ℕ} (h1 : 1 ≤ l) (h2 : l ≤ q) :
    ∑ i : Fin q, weights q i * (((i : ℕ) : ℝ) + 1) ^ (2 * l) = if l = 1 then 1 else 0 :=
  Classical.choose_spec (exists_weights q) l h1 h2

/-- First constant of the stencil bound. -/
noncomputable def constA (q : ℕ) : ℝ := 4 * ∑ i : Fin q, |weights q i|

/-- Second constant of the stencil bound. -/
noncomputable def constB (q : ℕ) : ℝ :=
  ∑ i : Fin q, |weights q i| * (2 * (((i : ℕ) : ℝ) + 1) ^ (2 * q + 2) / ((2 * q + 1).factorial : ℝ))

lemma stencil_bound_aux {q : ℕ} (hq : 1 ≤ q) {f : ℝ → E} {ε K h : ℝ}
    (hf : ContDiffOn ℝ ((2 * (q + 1) : ℕ) : WithTop ℕ∞) f (Icc (-1) 1))
    (hε : ∀ t ∈ Icc (-1 : ℝ) 1, ‖f t‖ ≤ ε)
    (hK : ∀ t ∈ Icc (-1 : ℝ) 1, ‖iteratedDerivWithin (2 * (q + 1)) f (Icc (-1) 1) t‖ ≤ K)
    (hh : 0 < h) (hh1 : h * q ≤ 1) :
    ‖iteratedDerivWithin 2 f (Icc (-1) 1) 0‖ ≤ constA q * ε * (h ^ 2)⁻¹ + constB q * K * h ^ (2 * q) := by
  have e2 : 2 * (q + 1) = 2 * q + 1 + 1 := by ring
  rw [e2] at hf hK
  set c := weights q with hcdef
  set d : ℕ → E := fun k => iteratedDerivWithin k f (Icc (-1) 1) 0 with hd
  set x : Fin q → ℝ := fun i => (((i : ℕ) : ℝ) + 1) * h with hx
  have hx0 : ∀ i, 0 < x i := fun i => by simp only [hx]; positivity
  have hx1 : ∀ i, x i ≤ 1 := fun i => by
    simp only [hx]
    have : (((i : ℕ) : ℝ) + 1) ≤ q := by exact_mod_cast i.2
    nlinarith
  set T : ℝ → E := fun y => ∑ k ∈ Finset.range (2 * q + 1 + 1),
    (((k ! : ℝ)⁻¹ * (y ^ k + (-y) ^ k)) • d k) with hT
  have hR : ∀ i, ‖f (x i) + f (-x i) - T (x i)‖ ≤ 2 * (K * x i ^ (2 * q + 1 + 1) / (2 * q + 1) !) :=
    fun i => taylor_sym hf hK (hx0 i) (hx1 i)
  have hT0 : ∀ y, T y - (2 : ℝ) • d 0 = ∑ k ∈ Finset.range (2 * q + 1),
      (((k + 1) ! : ℝ)⁻¹ * (y ^ (k + 1) + (-y) ^ (k + 1))) • d (k + 1) := by
    intro y
    simp only [hT]
    rw [Finset.sum_range_succ']
    norm_num
  have hw : ∀ l, 1 ≤ l → l ≤ q → ∑ i, c i * x i ^ (2 * l) = h ^ (2 * l) * (if l = 1 then 1 else 0) := by
    intro l h1 h2
    rw [← weights_spec q h1 h2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hx, mul_pow]
    ring
  have hS : ∑ i, c i • (T (x i) - (2 : ℝ) • d 0) = h ^ 2 • d 2 := by
    simp_rw [hT0, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    simp_rw [← Finset.sum_smul]
    rw [Finset.sum_eq_single 1]
    · have := hw 1 le_rfl hq
      have h2 : ∑ i, c i * (((1 + 1) ! : ℝ)⁻¹ * (x i ^ (1 + 1) + (-x i) ^ (1 + 1))) =
          ∑ i, c i * x i ^ (2 * 1) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        simp [Nat.factorial]
        left
        ring
      rw [h2, this]
      simp
    · intro k hk hk1
      have hk' := Finset.mem_range.1 hk
      rw [show ∑ i, c i * (((k + 1) ! : ℝ)⁻¹ * (x i ^ (k + 1) + (-x i) ^ (k + 1))) = 0 from ?_,
        zero_smul]
      rcases Nat.even_or_odd (k + 1) with ⟨l, hl⟩ | hodd
      · have hl1 : 1 ≤ l := by omega
        have hlq : l ≤ q := by omega
        have hl2 : l ≠ 1 := by omega
        have e : ∀ i, c i * (((k + 1) ! : ℝ)⁻¹ * (x i ^ (k + 1) + (-x i) ^ (k + 1))) =
            (2 * ((k + 1) ! : ℝ)⁻¹) * (c i * x i ^ (2 * l)) := by
          intro i
          have h1 : x i ^ (k + 1) = x i ^ (2 * l) := by rw [hl]; ring_nf
          have h2 : (-x i) ^ (k + 1) = x i ^ (2 * l) := by
            rw [show k + 1 = 2 * l by omega, pow_mul, pow_mul, neg_sq]
          rw [h1, h2]; ring
        simp_rw [e]
        rw [← Finset.mul_sum, hw l hl1 hlq]
        simp [hl2]
      · refine Finset.sum_eq_zero fun i _ => ?_
        rw [hodd.neg_pow]; ring
    · intro h1; exfalso; apply h1; rw [Finset.mem_range]; omega
  have hd0 : d 0 = f 0 := by simp [hd]
  have hD : ∀ i, ‖f (x i) + f (-x i) - (2 : ℝ) • d 0‖ ≤ 4 * ε := by
    intro i
    have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have a1 := hε (x i) ⟨by linarith [hx0 i], hx1 i⟩
    have a2 := hε (-x i) ⟨by linarith [hx1 i], by linarith [hx0 i]⟩
    have a3 := hε 0 h0
    rw [hd0]
    calc ‖f (x i) + f (-x i) - (2 : ℝ) • f 0‖ ≤ ‖f (x i) + f (-x i)‖ + ‖(2 : ℝ) • f 0‖ :=
          norm_sub_le _ _
      _ ≤ ‖f (x i)‖ + ‖f (-x i)‖ + ‖(2 : ℝ) • f 0‖ := by gcongr; exact norm_add_le _ _
      _ ≤ 4 * ε := by
          rw [norm_smul]; norm_num; linarith
  have hid : ∀ i, T (x i) - (2 : ℝ) • d 0 =
      (f (x i) + f (-x i) - (2 : ℝ) • d 0) - (f (x i) + f (-x i) - T (x i)) := fun i => by abel
  have hnorm : h ^ 2 * ‖d 2‖ ≤ ∑ i, |c i| * (4 * ε + 2 * (K * x i ^ (2 * q + 1 + 1) / (2 * q + 1) !)) := by
    have : ‖h ^ 2 • d 2‖ = h ^ 2 * ‖d 2‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    rw [← this, ← hS]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    rw [norm_smul, Real.norm_eq_abs, hid]
    gcongr
    exact (norm_sub_le _ _).trans (add_le_add (hD i) (hR i))
  have hxp : ∀ i, x i ^ (2 * q + 1 + 1) = (((i : ℕ) : ℝ) + 1) ^ (2 * q + 2) * h ^ (2 * q + 2) := by
    intro i; simp only [hx, mul_pow]
  have hfin : h ^ 2 * ‖d 2‖ ≤ constA q * ε + constB q * K * h ^ (2 * q) * h ^ 2 := by
    refine hnorm.trans (le_of_eq ?_)
    simp only [constA, constB, hxp, Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have : h ^ (2 * q + 2) = h ^ (2 * q) * h ^ 2 := pow_add _ _ _
    rw [this]
    ring
  have hh2 : 0 < h ^ 2 := by positivity
  have : h ^ 2 * ‖d 2‖ ≤ h ^ 2 * (constA q * ε * (h ^ 2)⁻¹ + constB q * K * h ^ (2 * q)) := by
    have e : h ^ 2 * (constA q * ε * (h ^ 2)⁻¹ + constB q * K * h ^ (2 * q)) =
        constA q * ε + constB q * K * h ^ (2 * q) * h ^ 2 := by
      field_simp
    rw [e]; exact hfin
  exact le_of_mul_le_mul_left this hh2

end FiniteDifference

/-- Symmetric finite-difference stencil and Taylor bound (source `base:interpolation`, proof of the
finite-difference bound).

For `m ≥ 2` there is a constant `C` depending only on `m` (it is `constA (m - 1) + constB (m -
1)`), not on the space, such that for every normed real space `E` and every `f ∈ C^(2m)([-1,1];
E)` with `‖f‖ ≤ ε` and `‖f^((2m))‖ ≤ K` on `[-1,1]` and every `0 < h ≤ 1/(m-1)`, `‖f''(0)‖ ≤ C (ε
h⁻² + K h^(2m-2))`. The space `E` is any normed space over `ℝ` (completeness is not needed) and is
quantified after `C`. -/
theorem finite_difference_bound {m : ℕ} (hm : 2 ≤ m) :
    ∃ C : ℝ, ∀ (E : Type u) [NormedAddCommGroup E] [NormedSpace ℝ E] (f : ℝ → E) (ε K : ℝ),
      ContDiffOn ℝ ((2 * m : ℕ) : WithTop ℕ∞) f (Set.Icc (-1) 1) →
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖f t‖ ≤ ε) →
      (∀ t ∈ Set.Icc (-1 : ℝ) 1, ‖iteratedDerivWithin (2 * m) f (Set.Icc (-1) 1) t‖ ≤ K) →
      ∀ h : ℝ, 0 < h → h ≤ 1 / ((m : ℝ) - 1) →
        ‖iteratedDerivWithin 2 f (Set.Icc (-1) 1) 0‖ ≤ C * (ε * (h ^ 2)⁻¹ + K * h ^ (2 * m - 2)) := by
  obtain ⟨q, rfl⟩ : ∃ q, m = q + 1 := ⟨m - 1, by omega⟩
  have hq : 1 ≤ q := by omega
  refine ⟨FiniteDifference.constA q + FiniteDifference.constB q, fun E _ _ f ε K hf hε hK h hh hh1 => ?_⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hε0 : 0 ≤ ε := (norm_nonneg _).trans (hε 0 h0)
  have hK0 : 0 ≤ K := (norm_nonneg _).trans (hK 0 h0)
  have hqpos : (0 : ℝ) < q := by exact_mod_cast hq
  have hh2 : h * q ≤ 1 := by
    have e : ((q + 1 : ℕ) : ℝ) - 1 = q := by push_cast; ring
    rw [e, le_div_iff₀ hqpos] at hh1
    exact hh1
  have key := FiniteDifference.stencil_bound_aux hq hf hε hK hh hh2
  have hA : 0 ≤ FiniteDifference.constA q := by
    unfold FiniteDifference.constA; positivity
  have hB : 0 ≤ FiniteDifference.constB q := by
    unfold FiniteDifference.constB
    exact Finset.sum_nonneg fun i _ => by positivity
  have e : 2 * (q + 1) - 2 = 2 * q := by omega
  rw [e]
  have h1 : 0 ≤ ε * (h ^ 2)⁻¹ := by positivity
  have h2 : 0 ≤ K * h ^ (2 * q) := by positivity
  nlinarith [mul_nonneg hA h1, mul_nonneg hB h2, mul_nonneg hA h2, mul_nonneg hB h1]

end Z6
