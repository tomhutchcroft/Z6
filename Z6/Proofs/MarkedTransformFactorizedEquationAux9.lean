module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec10
public import Z6.Foundations.Rerooting
public import Z6.Proofs.MarkedTransformFactorizedEquationAux2
public import Z6.Proofs.MarkedTransformFactorizedEquationAux3
public import Z6.Proofs.MarkedTransformFactorizedEquationAux6
import Z6.Proofs.MarkedRowCrudeSquareBound

/-!
# Marked transform factorized equation: moment bounds for the tests
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary807

theorem measurable_cluster_comp' {R : Type*} [MeasurableSpace R] [Zero R] (H : Set Site → R)
    (hH : ∀ A, ¬A.Finite → H A = 0) (x : Site) :
    Measurable fun ω : Bond → Bool => H (cluster ω x) := by
  classical
  have := Auxiliary45.measurable_pair_of_zero_infinite (R := R)
    (fun A B => if A = B then H A else 0) (fun A B hA => by
      by_cases h : A = B
      · subst h; simp [hH A hA]
      · simp [h])
    (fun A B hB => by
      by_cases h : A = B
      · subst h; simp [hH A hB]
      · simp [h]) x x
  simpa using this

theorem normalizedVolume_infinite (L : ℕ) (β : ℝ≥0) {A : Set Site} (hA : ¬A.Finite) :
    normalizedVolume L β A = 0 := by
  have h1 : A.encard = ⊤ := Set.encard_eq_top_iff.mpr hA
  simp [normalizedVolume, h1]

theorem hint_of_moment {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {ι : Type*} (h : ι → UnitAddTorus (Fin 6)) (J : Finset ι) (m : ℕ) (hm1 : 1 ≤ m)
    (hJ : J.card ≤ m + 1) (C : ℝ)
    (hC : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ m) ≤
      ENNReal.ofReal C) :
    (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * ‖mt L β h J (cluster ω 0)‖ₑ
      ∂percolationMeasure L β) < ⊤ := by
  set G : Set Site → ℝ≥0∞ := fun A => ENNReal.ofReal (normalizedVolume L β A) ^ m with hG
  have hG0 : ∀ A, ¬A.Finite → G A = 0 := fun A hA => by
    simp [hG, normalizedVolume_infinite L β hA, zero_pow (by omega : m ≠ 0)]
  have hpt : ∀ A : Set Site, ‖mt L β h J A‖ₑ ≤ 1 + G A := by
    intro A
    have h1 : ‖mt L β h J A‖ ≤ 1 + normalizedVolume L β A ^ m :=
      (norm_mt_le hβ h J A).trans (pow_le_one_add_pow (normalizedVolume_nonneg hβ A) (by omega))
    rw [← ofReal_norm]
    calc ENNReal.ofReal ‖mt L β h J A‖ ≤ ENNReal.ofReal (1 + normalizedVolume L β A ^ m) :=
          ENNReal.ofReal_le_ofReal h1
      _ = 1 + G A := by
          rw [ENNReal.ofReal_add zero_le_one (pow_nonneg (normalizedVolume_nonneg hβ A) _),
            ENNReal.ofReal_one, ENNReal.ofReal_pow (normalizedVolume_nonneg hβ A)]
  have hmeas : Measurable fun ω : Bond → Bool => G (cluster ω 0) :=
    measurable_cluster_comp' G hG0 0
  have hsus := susceptibility_lt_top hβ
  have hbound : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * ‖mt L β h J (cluster ω 0)‖ₑ
      ∂percolationMeasure L β) ≤
      susceptibility L β + (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * G (cluster ω 0)
        ∂percolationMeasure L β) := by
    calc _ ≤ ∫⁻ ω, (((cluster ω 0).encard : ℝ≥0∞) +
          ((cluster ω 0).encard : ℝ≥0∞) * G (cluster ω 0)) ∂percolationMeasure L β := by
          refine lintegral_mono fun ω => ?_
          calc _ ≤ ((cluster ω 0).encard : ℝ≥0∞) * (1 + G (cluster ω 0)) := by
                gcongr; exact hpt _
            _ = _ := by ring
      _ = _ := by
          exact lintegral_add_right _ (by exact measurable_encard_cluster.mul hmeas :
            Measurable fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞) * G (cluster ω 0))
  refine lt_of_le_of_lt hbound (ENNReal.add_lt_top.mpr ⟨hsus, ?_⟩)
  have hvb : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * G (cluster ω 0) ∂percolationMeasure L β) =
      volumeBiased L β G * susceptibility L β := by
    unfold volumeBiased
    rw [ENNReal.div_mul_cancel (zero_lt_one.trans_le (one_le_susceptibility L β)).ne' hsus.ne]
  rw [hvb]
  exact ENNReal.mul_lt_top (lt_of_le_of_lt hC ENNReal.ofReal_lt_top) hsus

theorem norm_em_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {ι : Type*} (h : ι → UnitAddTorus (Fin 6)) (J : Finset ι) (C : ℝ) (hC0 : 0 ≤ C)
    (hC : volumeBiased L β
      (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (J.card - 1)) ≤ ENNReal.ofReal C) :
    ‖Em L β h J‖ ≤ C := by
  have h1 := Auxiliary214.ofReal_norm_volumeBiasedComplex_le hβ (mt L β h J)
  have h2 : volumeBiased L β (fun A => ENNReal.ofReal ‖mt L β h J A‖) ≤
      volumeBiased L β
        (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (J.card - 1)) := by
    refine Auxiliary214.volumeBiased_mono _ _ fun A => ?_
    rw [← ENNReal.ofReal_pow (normalizedVolume_nonneg hβ A)]
    exact ENNReal.ofReal_le_ofReal (norm_mt_le hβ h J A)
  exact (ENNReal.ofReal_le_ofReal_iff hC0).mp (h1.trans (h2.trans hC))

theorem phi_psi_close {φ ρ E C : ℝ} (hρ : 0 ≤ ρ) (hφ : 0 < φ) (hC : 0 < C)
    (h1 : |φ⁻¹ - 1 - ρ| ≤ E) (h2 : φ ≤ C * (1 + ρ)⁻¹) : |φ - (1 + ρ)⁻¹| ≤ C * E := by
  have ha : 1 ≤ 1 + ρ := by linarith
  have ha0 : 0 < 1 + ρ := by linarith
  have hE : 0 ≤ E := (abs_nonneg _).trans h1
  have e : φ - (1 + ρ)⁻¹ = φ * (1 + ρ)⁻¹ * ((1 + ρ) - φ⁻¹) := by
    field_simp
  have hinv : (1 + ρ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ ha
  have hinv0 : 0 < (1 + ρ)⁻¹ := inv_pos.mpr ha0
  have hφ' : φ * (1 + ρ)⁻¹ ≤ C := by
    calc φ * (1 + ρ)⁻¹ ≤ C * (1 + ρ)⁻¹ * (1 + ρ)⁻¹ := by gcongr
      _ ≤ C * 1 * 1 := by gcongr
      _ = C := by ring
  rw [e, abs_mul, abs_of_pos (mul_pos hφ hinv0)]
  have : |(1 + ρ) - φ⁻¹| ≤ E := by rw [abs_sub_comm]; convert h1 using 2; ring
  calc φ * (1 + ρ)⁻¹ * |(1 + ρ) - φ⁻¹| ≤ C * E := by gcongr

theorem le_four_rpow {R₀ d : ℝ} (hR : 1 ≤ R₀) (hd : 0 < d) (h : d ≤ (4 / R₀) ^ 128) :
    R₀ ≤ 4 * d ^ (-(1 / 128 : ℝ)) := by
  have hR0 : 0 < R₀ := by linarith
  have h4 : 0 ≤ 4 / R₀ := by positivity
  have h1 : d ^ (1 / 128 : ℝ) ≤ 4 / R₀ := by
    calc d ^ (1 / 128 : ℝ) ≤ ((4 / R₀) ^ 128) ^ (1 / 128 : ℝ) :=
          Real.rpow_le_rpow hd.le h (by norm_num)
      _ = 4 / R₀ := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul h4]
          norm_num
  have hpos : 0 < d ^ (1 / 128 : ℝ) := Real.rpow_pos_of_pos hd _
  rw [Real.rpow_neg hd.le, ← one_div, mul_one_div, le_div_iff₀ hpos]
  calc R₀ * d ^ (1 / 128 : ℝ) ≤ R₀ * (4 / R₀) := by gcongr
    _ = 4 := by field_simp

end Auxiliary807
end Z6

end
