module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Proofs.MarkedTransformFactorizedEquationAux2

/-!
# Marked transform factorized equation: frequency norms and covariance
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
open scoped Pointwise

namespace Auxiliary807

theorem torusFreqNorm_neg (θ : UnitAddTorus (Fin 6)) : torusFreqNorm (-θ) = torusFreqNorm θ := by
  unfold torusFreqNorm
  simp only [Pi.neg_apply, norm_neg]

theorem torusFreqNorm_zero : torusFreqNorm (0 : UnitAddTorus (Fin 6)) = 0 := by
  unfold torusFreqNorm
  simp

theorem torusFreqNorm_add_le (θ θ' : UnitAddTorus (Fin 6)) :
    torusFreqNorm (θ + θ') ≤ torusFreqNorm θ + torusFreqNorm θ' := by
  unfold torusFreqNorm
  have key : Real.sqrt (∑ i, ‖(θ + θ') i‖ ^ 2) ≤
      Real.sqrt (∑ i, ‖θ i‖ ^ 2) + Real.sqrt (∑ i, ‖θ' i‖ ^ 2) := by
    let va : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 (fun i => ‖θ i‖)
    let vb : EuclideanSpace ℝ (Fin 6) := WithLp.toLp 2 (fun i => ‖θ' i‖)
    have h1 := norm_add_le va vb
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, EuclideanSpace.norm_eq] at h1
    simp only [va, vb, PiLp.add_apply, Real.norm_eq_abs, abs_norm, sq_abs] at h1
    refine le_trans (Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)) h1
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_add_le _ _) 2
  nlinarith [Real.pi_pos]

theorem torusFreqNorm_sum_le {ι : Type*} (h : ι → UnitAddTorus (Fin 6)) (J : Finset ι) :
    torusFreqNorm (∑ i ∈ J, h i) ≤ ∑ i ∈ J, torusFreqNorm (h i) := by
  classical
  induction J using Finset.induction_on with
  | empty => simp [torusFreqNorm_zero]
  | insert a J ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (torusFreqNorm_add_le _ _).trans (by linarith)

theorem vadd_set_eq_image (x : Site) (A : Set Site) : x +ᵥ A = (· + x) '' A := by
  ext y
  simp only [Set.mem_vadd_set, vadd_eq_add, Set.mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, add_comm _ _⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, add_comm _ _⟩

theorem isCovariant_mt (L : ℕ) (β : ℝ≥0) {ι : Type*} (h : ι → UnitAddTorus (Fin 6))
    (J : Finset ι) (θ : UnitAddTorus (Fin 6)) (hθ : θ = ∑ i ∈ J, h i) :
    IsCovariant θ (mt L β h J) := by
  intro A _ x
  rw [vadd_set_eq_image, mt_cov, hθ]

theorem isCovariant_conj_mt (L : ℕ) (β : ℝ≥0) {ι : Type*} (h : ι → UnitAddTorus (Fin 6))
    (J : Finset ι) (θ : UnitAddTorus (Fin 6)) (hθ : θ = -(∑ i ∈ J, h i)) :
    IsCovariant θ (fun A => conj (mt L β h J A)) := by
  intro A _ x
  simp only
  rw [vadd_set_eq_image, mt_cov, hθ, map_mul, mFourier_torus_neg]

theorem pow_le_one_add_pow {Z : ℝ} (hZ : 0 ≤ Z) {k m : ℕ} (hk : k ≤ m) : Z ^ k ≤ 1 + Z ^ m := by
  rcases le_total Z 1 with h | h
  · have := pow_le_one₀ hZ h (n := k)
    have : 0 ≤ Z ^ m := pow_nonneg hZ _
    linarith
  · have := pow_le_pow_right₀ h hk
    have : (0 : ℝ) ≤ 1 := zero_le_one
    linarith

end Auxiliary807
end Z6

end
