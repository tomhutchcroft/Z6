module

public import Mathlib
public import Z6.Defs.Sec9
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems

/-!
# Variance coefficient of the finite clock resolvent

clk:variance-cancellation
-/

public section

open MeasureTheory
open scoped NNReal ENNReal BigOperators ContDiff
open Z6.TreeWitnesses (Site)

namespace Z6
namespace Auxiliary720

open MvPolynomial in
private lemma trunc_hom (p : MvPolynomial (Fin 2) ℝ) (k : ℕ) (hp : p.IsHomogeneous k)
    (hk : k < 3) : MvPowerSeries.truncTotal 3 (p : MvPowerSeries (Fin 2) ℝ) = p := by
  ext x
  rw [MvPowerSeries.coeff_truncTotal_eq_ite]
  by_cases hx : x.degree < 3
  · simp [hx]
  · simp only [hx, ↓reduceIte]
    exact (hp.coeff_eq_zero (by omega)).symm

private lemma trunc_inv_mul (F H : MvPowerSeries (Fin 2) ℝ)
    (h : MvPowerSeries.truncTotal 3 H = 0) :
    MvPowerSeries.truncTotal 3 (F * H) = 0 := by
  ext x
  rw [MvPowerSeries.coeff_truncTotal_eq_ite]
  by_cases hx : x.degree < 3
  · simp only [hx, ↓reduceIte]
    rw [MvPowerSeries.coeff_mul]
    apply Finset.sum_eq_zero
    intro p hp
    rw [Finset.HasAntidiagonal.mem_antidiagonal] at hp
    have hj : p.2.degree < 3 := by
      have := congrArg Finsupp.degree hp
      rw [map_add] at this
      omega
    have := congrArg (fun q : MvPolynomial (Fin 2) ℝ => q.coeff p.2) h
    simp [MvPowerSeries.coeff_truncTotal _ hj] at this
    simp [this]
  · simp [hx]

open MvPolynomial in
private lemma inv_trunc (F : MvPowerSeries (Fin 2) ℝ) (c p : ℝ) (L q : MvPolynomial (Fin 2) ℝ)
    (hL : L.IsHomogeneous 1) (hq : q.IsHomogeneous 2) (hcp : c * p = 1)
    (hc0 : MvPowerSeries.constantCoeff F = c)
    (hF : MvPowerSeries.truncTotal 3 F = C c + L + q) :
    MvPowerSeries.truncTotal 3 F⁻¹ =
      C p - C (p ^ 2) * L + (C (p ^ 3) * L ^ 2 - C (p ^ 2) * q) := by
  have hc : c ≠ 0 := by rintro rfl; simp at hcp
  set Q : MvPolynomial (Fin 2) ℝ :=
    C p - C (p ^ 2) * L + (C (p ^ 3) * L ^ 2 - C (p ^ 2) * q) with hQdef
  have h0 : (C p : MvPolynomial (Fin 2) ℝ).IsHomogeneous 0 := isHomogeneous_C _ _
  have h1 : (C (p ^ 2) * L : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 := hL.C_mul _
  have h2 : (C (p ^ 3) * L ^ 2 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 2 :=
    (hL.pow 2).C_mul (p ^ 3)
  have h3 : (C (p ^ 2) * q : MvPolynomial (Fin 2) ℝ).IsHomogeneous 2 := hq.C_mul _
  have hsubc : ∀ a b : MvPolynomial (Fin 2) ℝ,
      ((a - b : MvPolynomial (Fin 2) ℝ) : MvPowerSeries (Fin 2) ℝ) = a - b := fun a b => by
    simpa using map_sub (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin 2) (R := ℝ)) a b
  have hQ : MvPowerSeries.truncTotal 3 (Q : MvPowerSeries (Fin 2) ℝ) = Q := by
    have e : (Q : MvPowerSeries (Fin 2) ℝ) =
        (C p : MvPolynomial (Fin 2) ℝ) - ((C (p ^ 2) * L : MvPolynomial (Fin 2) ℝ) :
          MvPowerSeries (Fin 2) ℝ) + (((C (p ^ 3) * L ^ 2 : MvPolynomial (Fin 2) ℝ) :
          MvPowerSeries (Fin 2) ℝ) - ((C (p ^ 2) * q : MvPolynomial (Fin 2) ℝ) :
          MvPowerSeries (Fin 2) ℝ)) := by
      simp only [hQdef, MvPolynomial.coe_add, hsubc]
    rw [e, map_add, map_sub, map_sub, trunc_hom _ _ h0 (by norm_num),
      trunc_hom _ _ h1 (by norm_num), trunc_hom _ _ h2 (by norm_num),
      trunc_hom _ _ h3 (by norm_num)]
  have hcc : (C c : MvPolynomial (Fin 2) ℝ) * C p = 1 := by
    rw [← map_mul, hcp, map_one]
  have hC2 : (C (p ^ 2) : MvPolynomial (Fin 2) ℝ) = C p ^ 2 := map_pow _ _ _
  have hC3 : (C (p ^ 3) : MvPolynomial (Fin 2) ℝ) = C p ^ 3 := map_pow _ _ _
  have hPQ : (C c + L + q) * Q = 1 + ((C p ^ 3 * L ^ 3 - 2 * C p ^ 2 * (L * q)) +
      (C p ^ 3 * (q * L ^ 2) - C p ^ 2 * q ^ 2)) := by
    rw [hQdef, hC2, hC3]
    linear_combination (1 - C p * L + C p ^ 2 * L ^ 2 - C p * q) * hcc
  have hR : ∀ x : Fin 2 →₀ ℕ, x.degree < 3 →
      (1 + ((C p ^ 3 * L ^ 3 - 2 * C p ^ 2 * (L * q)) +
      (C p ^ 3 * (q * L ^ 2) - C p ^ 2 * q ^ 2)) : MvPolynomial (Fin 2) ℝ).coeff x =
        (1 : MvPolynomial (Fin 2) ℝ).coeff x := by
    intro x hx
    have a1 : (C p ^ 3 * L ^ 3 : MvPolynomial (Fin 2) ℝ).IsHomogeneous (0 * 3 + 1 * 3) :=
      (((isHomogeneous_C (σ := Fin 2) p).pow 3).mul (hL.pow 3))
    have a2 : (C p ^ 2 * (L * q) : MvPolynomial (Fin 2) ℝ).IsHomogeneous (0 * 2 + (1 + 2)) :=
      (((isHomogeneous_C (σ := Fin 2) p).pow 2).mul (hL.mul hq))
    have a3 : (C p ^ 3 * (q * L ^ 2) : MvPolynomial (Fin 2) ℝ).IsHomogeneous
        (0 * 3 + (2 + 1 * 2)) :=
      (((isHomogeneous_C (σ := Fin 2) p).pow 3).mul (hq.mul (hL.pow 2)))
    have a4 : (C p ^ 2 * q ^ 2 : MvPolynomial (Fin 2) ℝ).IsHomogeneous (0 * 2 + 2 * 2) :=
      (((isHomogeneous_C (σ := Fin 2) p).pow 2).mul (hq.pow 2))
    have z1 := a1.coeff_eq_zero (d := x) (by omega)
    have z2 := a2.coeff_eq_zero (d := x) (by omega)
    have z3 := a3.coeff_eq_zero (d := x) (by omega)
    have z4 := a4.coeff_eq_zero (d := x) (by omega)
    have e2 : (2 * C p ^ 2 * (L * q) : MvPolynomial (Fin 2) ℝ) =
        C 2 * (C p ^ 2 * (L * q)) := by
      rw [map_ofNat]; ring
    rw [e2]
    simp [z1, z2, z3, z4, MvPolynomial.coeff_C_mul]
  have key : MvPowerSeries.truncTotal 3 (F * (Q : MvPowerSeries (Fin 2) ℝ)) = 1 := by
    ext x
    rw [MvPowerSeries.coeff_truncTotal_eq_ite]
    by_cases hx : x.degree < 3
    · simp only [hx, ↓reduceIte]
      have := MvPowerSeries.coeff_truncTotal_mul_truncTotal_eq_coeff_mul F
        (Q : MvPowerSeries (Fin 2) ℝ) hx
      rw [← this, hF, hQ, hPQ]
      exact hR x hx
    · simp only [hx, ↓reduceIte]
      rw [MvPolynomial.coeff_one]
      split_ifs with h
      · subst h; simp at hx
      · rfl
  have hinv : F⁻¹ * F = 1 := MvPowerSeries.inv_mul_cancel F (by rw [hc0]; exact hc)
  have hsub : F⁻¹ - (Q : MvPowerSeries (Fin 2) ℝ) = F⁻¹ * (1 - F * (Q : MvPowerSeries (Fin 2) ℝ)) := by
    rw [mul_sub, mul_one, ← mul_assoc, hinv, one_mul]
  have h0' : MvPowerSeries.truncTotal 3 (F⁻¹ - (Q : MvPowerSeries (Fin 2) ℝ)) = 0 := by
    rw [hsub]
    apply trunc_inv_mul
    rw [map_sub, key, MvPowerSeries.truncTotal_one (by norm_num)]
    simp
  rw [map_sub, hQ, sub_eq_zero] at h0'
  exact h0'

open MvPolynomial in
private lemma trunc_quad (c : ℝ) (L q : MvPolynomial (Fin 2) ℝ)
    (hL : L.IsHomogeneous 1) (hq : q.IsHomogeneous 2) :
    MvPowerSeries.truncTotal 3 ((C c + L + q : MvPolynomial (Fin 2) ℝ) : MvPowerSeries (Fin 2) ℝ)
      = C c + L + q := by
  rw [MvPolynomial.coe_add, MvPolynomial.coe_add, map_add, map_add,
    trunc_hom _ _ (isHomogeneous_C _ c) (by norm_num), trunc_hom _ _ hL (by norm_num),
    trunc_hom _ _ hq (by norm_num)]

end Auxiliary720

open MvPolynomial in
/-- Specializing σ = −θ sends the degree-two coefficients to the θ² coefficient minus the θσ
coefficient plus the σ² coefficient. The constant of the inverted series is assumed nonzero. -/
theorem clock_finite_resolvent_variance_coefficient (n r z : ℝ)
    (hn : n ≠ 0) (hden : 1 + z * r ≠ 0) :
    let θ := MvPolynomial.X (R := ℝ) (0 : Fin 2)
    let spec := MvPolynomial.eval₂ (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)
      (fun i : Fin 2 => if i = 0 then θ else -θ)
    let A : MvPowerSeries (Fin 2) ℝ := clockMarkingSeries r
    let g := clockRadialKernel z r
    MvPowerSeries.truncTotal 3 A⁻¹ =
      1 - MvPolynomial.C r * θ - MvPolynomial.C (r / 2) * θ ^ 2 ∧
    spec (MvPowerSeries.truncTotal 3 (A⁻¹ + MvPowerSeries.C r * clockShiftSeries n z)) =
      MvPolynomial.C (1 + r * z) - MvPolynomial.C (r * z / n) * θ -
        MvPolynomial.C (r / 2 * (1 + (1 - z / n) / n)) * θ ^ 2 ∧
    2 * (spec (clockFiniteResolvent n z r)).coeff (Finsupp.single (0 : Fin 2) 2) =
      r * g ^ 2 * (1 + (1 - z / n) / n) + 2 * r ^ 2 * (z / n) ^ 2 * g ^ 3 := by
  intro θ spec A g
  have _ := hn
  have hh : (C (2⁻¹ : ℝ) : MvPolynomial (Fin 2) ℝ) * 2 = 1 := by
    rw [← map_ofNat C 2, ← map_mul, inv_mul_cancel₀ (by norm_num), map_one]
  -- the marking series as a polynomial
  have hLr : (C r * X 0 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
    isHomogeneous_C_mul_X r 0
  have hqr : (C ((r + 2 * r ^ 2) / 2) * X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 2 :=
    isHomogeneous_C_mul_X_pow _ _ _
  have hAe : A = ((C 1 + C r * X 0 + C ((r + 2 * r ^ 2) / 2) * X 0 ^ 2 :
      MvPolynomial (Fin 2) ℝ) : MvPowerSeries (Fin 2) ℝ) := by
    simp [A, clockMarkingSeries, clockMarkWeight]
  have hAt : MvPowerSeries.truncTotal 3 A = C 1 + C r * X 0 + C ((r + 2 * r ^ 2) / 2) * X 0 ^ 2 := by
    rw [hAe]; exact Auxiliary720.trunc_quad 1 _ _ hLr hqr
  have hAinv := Auxiliary720.inv_trunc A 1 1 _ _ hLr hqr (by norm_num)
    (by rw [hAe]; simp) hAt
  have p1 : MvPowerSeries.truncTotal 3 A⁻¹ =
      1 - C r * θ - C (r / 2) * θ ^ 2 := by
    rw [hAinv]
    simp only [θ, div_eq_mul_inv, map_mul, map_add, map_one, map_pow, map_ofNat, one_pow]
    linear_combination (-(C r ^ 2 * X 0 ^ 2)) * hh
  -- the shift series as a polynomial
  have hSL : (C (-(1 - z / n)) * X 1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
    isHomogeneous_C_mul_X _ 1
  have hSq : (C (-((1 - z / n) / (2 * n))) * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 2 :=
    isHomogeneous_C_mul_X_pow _ _ _
  have hSe : clockShiftSeries n z = ((C z + C (-(1 - z / n)) * X 1 +
      C (-((1 - z / n) / (2 * n))) * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) :
      MvPowerSeries (Fin 2) ℝ) := by
    have hnegc : ∀ a : MvPolynomial (Fin 2) ℝ,
        ((-a : MvPolynomial (Fin 2) ℝ) : MvPowerSeries (Fin 2) ℝ) = -a := fun a => by
      simpa using map_neg (MvPolynomial.coeToMvPowerSeries.ringHom (σ := Fin 2) (R := ℝ)) a
    simp only [clockShiftSeries, hnegc, MvPolynomial.coe_add, MvPolynomial.coe_mul, MvPolynomial.coe_C,
      MvPolynomial.coe_X, MvPolynomial.coe_pow, map_neg, RCLike.ofReal_real_eq_id, id_eq]
    ring
  have hCT : (C r * (C z + C (-(1 - z / n)) * X 1 + C (-((1 - z / n) / (2 * n))) * X 1 ^ 2) :
      MvPolynomial (Fin 2) ℝ) = C (r * z) + C (r * -(1 - z / n)) * X 1 +
        C (r * -((1 - z / n) / (2 * n))) * X 1 ^ 2 := by
    simp only [map_mul]; ring
  have hTL : (C (r * -(1 - z / n)) * X 1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
    isHomogeneous_C_mul_X _ 1
  have hTq : (C (r * -((1 - z / n) / (2 * n))) * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 2 :=
    isHomogeneous_C_mul_X_pow _ _ _
  have hF2 : MvPowerSeries.truncTotal 3 (A⁻¹ + MvPowerSeries.C r * clockShiftSeries n z) =
      (1 - C r * θ - C (r / 2) * θ ^ 2) + (C (r * z) + C (r * -(1 - z / n)) * X 1 +
        C (r * -((1 - z / n) / (2 * n))) * X 1 ^ 2) := by
    have e : MvPowerSeries.C r * clockShiftSeries n z =
        ((C (r * z) + C (r * -(1 - z / n)) * X 1 +
        C (r * -((1 - z / n) / (2 * n))) * X 1 ^ 2 : MvPolynomial (Fin 2) ℝ) :
        MvPowerSeries (Fin 2) ℝ) := by
      rw [hSe, ← hCT, MvPolynomial.coe_mul, MvPolynomial.coe_C]
    rw [e, map_add, p1, Auxiliary720.trunc_quad _ _ _ hTL hTq]
  have hs : ∀ p, spec p = (MvPolynomial.eval₂Hom (MvPolynomial.C : ℝ →+* MvPolynomial (Fin 2) ℝ)
      (fun i : Fin 2 => if i = 0 then θ else -θ)) p := fun p => rfl
  refine ⟨p1, ?_, ?_⟩
  · rw [hF2]
    simp only [hs, θ, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', map_one]
    simp only [div_eq_mul_inv, mul_inv, map_mul, map_one, map_sub, map_neg, Fin.isValue,
      one_ne_zero, ↓reduceIte]
    ring
  -- the third identity
  set u : ℝ := 1 - z / n with hu
  have hL2 : (C (-r) * X 0 + C (r * -u) * X 1 : MvPolynomial (Fin 2) ℝ).IsHomogeneous 1 :=
    (isHomogeneous_C_mul_X _ 0).add (isHomogeneous_C_mul_X _ 1)
  have hq2 : (C (-(r / 2)) * X 0 ^ 2 + C (r * -(u / (2 * n))) * X 1 ^ 2 :
      MvPolynomial (Fin 2) ℝ).IsHomogeneous 2 :=
    (isHomogeneous_C_mul_X_pow _ _ _).add (isHomogeneous_C_mul_X_pow _ _ _)
  have hF3 : MvPowerSeries.truncTotal 3 (A⁻¹ + MvPowerSeries.C r * clockShiftSeries n z) =
      C (1 + r * z) + (C (-r) * X 0 + C (r * -u) * X 1) +
        (C (-(r / 2)) * X 0 ^ 2 + C (r * -(u / (2 * n))) * X 1 ^ 2) := by
    rw [hF2]
    simp only [θ, map_mul, map_add, map_neg, map_one, div_eq_mul_inv]
    ring
  have hFR : clockFiniteResolvent n z r =
      MvPowerSeries.truncTotal 3 (A⁻¹ + MvPowerSeries.C r * clockShiftSeries n z)⁻¹ := by
    simp [clockFiniteResolvent, A]
  have hg : (1 + r * z) * g = 1 := by
    simp only [g, clockRadialKernel, RCLike.ofReal_real_eq_id, id_eq]
    rw [mul_comm r z]; exact mul_inv_cancel₀ hden
  have hc0 : MvPowerSeries.constantCoeff (A⁻¹ + MvPowerSeries.C r * clockShiftSeries n z) =
      1 + r * z := by
    have := MvPowerSeries.constantCoeff_truncTotal_eq_ite (n := 3)
      (A⁻¹ + MvPowerSeries.C r * clockShiftSeries n z)
    rw [hF3] at this
    simpa using this.symm
  have p3 := Auxiliary720.inv_trunc _ (1 + r * z) g _ _ hL2 hq2 hg hc0 hF3
  have hspec : spec (C g - C (g ^ 2) * (C (-r) * X 0 + C (r * -u) * X 1) +
      (C (g ^ 3) * (C (-r) * X 0 + C (r * -u) * X 1) ^ 2 - C (g ^ 2) *
        (C (-(r / 2)) * X 0 ^ 2 + C (r * -(u / (2 * n))) * X 1 ^ 2))) =
      C g + C (-(g ^ 2) * (-r + r * u)) * X 0 +
        C (g ^ 3 * (-r + r * u) ^ 2 - g ^ 2 * (-(r / 2) - r * (u / (2 * n)))) * X 0 ^ 2 := by
    simp only [hs, θ, map_add, map_sub, map_mul, map_pow, MvPolynomial.eval₂Hom_C,
      MvPolynomial.eval₂Hom_X', map_neg, Fin.isValue, one_ne_zero, ↓reduceIte]
    ring
  have hcoef : ∀ α β γ : ℝ, (C α + C β * X 0 + C γ * X 0 ^ 2 : MvPolynomial (Fin 2) ℝ).coeff
      (Finsupp.single (0 : Fin 2) 2) = γ := by
    intro α β γ
    have h0 : (0 : Fin 2 →₀ ℕ) ≠ Finsupp.single 0 2 := fun h => by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simp at this
    have h1 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single 0 2 := fun h => by
      have := congrArg (fun f : Fin 2 →₀ ℕ => f 0) h
      simp at this
    simp [MvPolynomial.coeff_C, MvPolynomial.coeff_X, MvPolynomial.coeff_X_pow,
      MvPolynomial.coeff_C_mul, h0, h1]
  rw [hFR, p3, hspec, hcoef]
  simp only [g, clockRadialKernel, RCLike.ofReal_real_eq_id, id_eq] at *
  rw [hu]
  ring

end Z6
