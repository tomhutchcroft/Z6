module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9

/-!
# Eventual bounded volume-biased moments (conditional on the damped induction)

The target follows from `eventual_damped_volume_moment_induction`: the biased moment `Ê Z^n` is
the normalized volume moment `z (n+1)`, which is `1` for `n ≤ 1` and is bounded by the
variation-of-constants estimate for `n ≥ 2`.
-/

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

namespace Auxiliary802

theorem biased_pow_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) :
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) =
      ENNReal.ofReal ((volumeMoment L β (n + 1)).toReal /
        (chiReal L β * zetaReal L β ^ n)) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hm : volumeMoment L β (n + 1) ≠ ⊤ := (volumeMoment_lt_top hβ _).ne
  have hint : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) ^ n ∂percolationMeasure L β) =
      volumeMoment L β (n + 1) * ENNReal.ofReal (zetaReal L β)⁻¹ ^ n := by
    rw [volumeMoment, ← lintegral_mul_const _
      ((measurable_encard_cluster.pow_const _))]
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
    simp only
    have ha : ((cluster ω 0).encard : ℝ≥0∞) = ENNReal.ofReal ((cluster ω 0).encard : ℝ≥0∞).toReal :=
      (ENNReal.ofReal_toReal h).symm
    rw [normalizedVolume, div_eq_mul_inv, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ← ha, mul_pow, pow_succ, ← mul_assoc, mul_comm _ (((cluster ω 0).encard : ℝ≥0∞) ^ n),
      mul_assoc]
  rw [volumeBiased, hint]
  have hχe : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  rw [hχe, ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_mul hχ.le,
    ENNReal.ofReal_pow hζ.le, ENNReal.ofReal_toReal hm,
    ENNReal.ofReal_inv_of_pos hζ]
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inl (by simpa using hχ)) (Or.inl ENNReal.ofReal_ne_top),
    ENNReal.inv_pow]
  ring

theorem z_small {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {n : ℕ} (hn : n < 2) :
    (volumeMoment L β (n + 1)).toReal / (chiReal L β * zetaReal L β ^ n) = 1 := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχ := chiReal_pos hβ'
  have hζ := zero_lt_one.trans_le (one_le_zetaReal hβ')
  interval_cases n
  · rw [volumeMoment_one, ← chiReal_coe]
    field_simp
  · rw [volumeMoment_two, volumeSecondMoment_toReal_eq hβ]
    field_simp

end Auxiliary802

theorem eventually_bounded_volume_biased_moments_of_inputs
    (h_eventual_damped_volume_moment_induction :
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, ∃ t₃ : ℝ, ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧
        let z (b : ℝ≥0) (k : ℕ) :=
          (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₃ ≤ flowTime L βt →
          ∀ k : ℕ, 3 ≤ k → k ≤ n + 1 →
            volumeMoment L βt k < ⊤ ∧
            DifferentiableWithinAt ℝ (fun b : ℝ => z b.toNNReal k) (Set.Ici 0) βt ∧
            timeDeriv L (fun b : ℝ => z b.toNNReal k) βt + ((k : ℝ) - 2) / 2 * z βt k ≤
              C k * z βt (k - 1)) ∧
        ∃ β₃ : ℝ≥0, (β₃ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₃ = t₃ ∧
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₃ ≤ flowTime L βt →
            ∀ k : ℕ, 3 ≤ k → k ≤ n + 1 →
              z βt k ≤ C k + Real.exp (-(((k : ℝ) - 2) / 2) * (flowTime L βt - t₃)) * z β₃ k) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, ∃ (t₀ C : ℝ), 0 < C ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
        volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) ≤
          ENNReal.ofReal C := by
  obtain ⟨L₀, hL₀⟩ := h_eventual_damped_volume_moment_induction
  refine ⟨L₀, fun L hL n => ?_⟩
  obtain ⟨t₃, C, hC, -, β₃, hβ₃, hβ₃t, hbd⟩ := hL₀ L hL n
  by_cases hn : n < 2
  · refine ⟨t₃, 1, one_pos, fun β hβ _ => ?_⟩
    rw [Auxiliary802.biased_pow_eq hβ, Auxiliary802.z_small hβ hn, ENNReal.ofReal_one]
  · have hn2 : 3 ≤ n + 1 := by omega
    have hz0 : 0 ≤ (volumeMoment L β₃ (n + 1)).toReal /
        (chiReal L β₃ * zetaReal L β₃ ^ (n + 1 - 1)) := by
      have hβ' : ENNReal.ofReal (β₃ : ℝ) < criticalIntensity L := by
        rwa [ENNReal.ofReal_coe_nnreal]
      have hχ := chiReal_pos hβ'
      have hζ := zero_lt_one.trans_le (one_le_zetaReal hβ')
      positivity
    refine ⟨t₃, C (n + 1) + (volumeMoment L β₃ (n + 1)).toReal /
        (chiReal L β₃ * zetaReal L β₃ ^ (n + 1 - 1)), add_pos_of_pos_of_nonneg (hC _) hz0,
      fun β hβ ht => ?_⟩
    rw [Auxiliary802.biased_pow_eq hβ]
    refine ENNReal.ofReal_le_ofReal ?_
    have h := hbd β hβ ht (n + 1) hn2 le_rfl
    have hexp : Real.exp (-(((↑(n + 1) : ℝ) - 2) / 2) * (flowTime L β - t₃)) ≤ 1 := by
      apply Real.exp_le_one_iff.2
      have : (3 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) := by exact_mod_cast hn2
      nlinarith [sub_nonneg.2 ht]
    have := mul_le_of_le_one_left hz0 hexp
    simp only [Nat.add_sub_cancel] at h hz0 this ⊢
    linarith

end Z6
