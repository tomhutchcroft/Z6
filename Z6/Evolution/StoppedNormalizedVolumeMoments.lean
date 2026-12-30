module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry

/-! # Stopped normalized volume moments -/

public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

private theorem volumeBiased_normalizedVolume_pow {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (j : ℕ) :
    volumeBiased L b (fun A => ENNReal.ofReal (normalizedVolume L b A) ^ j) =
      ENNReal.ofReal ((volumeMoment L b (j + 1)).toReal / (chiReal L b * zetaReal L b ^ j)) := by
  have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hζ : 0 < zetaReal L b := zero_lt_one.trans_le (one_le_zetaReal hb')
  have hχ := chiReal_pos hb'
  let Z := ENNReal.ofReal (zetaReal L b) ^ j
  have hZ : Z ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hζ).ne'
  have hint : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      ENNReal.ofReal (normalizedVolume L b (cluster ω 0)) ^ j ∂percolationMeasure L b) =
      volumeMoment L b (j + 1) / Z := by
    unfold volumeMoment
    rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hZ)]
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hb).mono fun ω hω => ?_)
    simp only [normalizedVolume]
    rw [← ENNReal.ofReal_pow (div_nonneg ENNReal.toReal_nonneg hζ.le), div_pow,
      ENNReal.ofReal_div_of_pos (pow_pos hζ j), ENNReal.ofReal_pow ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hω, ENNReal.ofReal_pow hζ.le, div_eq_mul_inv, ← mul_assoc, pow_succ']
  rw [volumeBiased, hint, ENNReal.ofReal_div_of_pos (mul_pos hχ (pow_pos hζ j)),
    ENNReal.ofReal_mul hχ.le, ENNReal.ofReal_pow hζ.le, chiReal_coe,
    ENNReal.ofReal_toReal (volumeMoment_lt_top hb _).ne,
    ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have hZf : Z ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  change volumeMoment L b (j + 1) / Z / susceptibility L b =
    volumeMoment L b (j + 1) / (susceptibility L b * Z)
  simp only [div_eq_mul_inv]
  rw [ENNReal.mul_inv (Or.inr hZf) (Or.inr hZ)]
  ac_rfl

set_option linter.unusedVariables false in
/-- The normalized volume orders start at k = 1. -/
theorem stopped_normalized_volume_moments_of_inputs
    (h_stopped_volume_moment_final_induction : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let Site := Fin 6 → ℤ
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
        rootBracket L b (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
          ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
      let moment := fun b i j =>
        E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
          (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
      ∀ k : ℕ, 3 ≤ k → k ≤ n →
        (∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i + j = k - 1 →
          moment βt i j ≤ max (moment βt (k - 2) 1) (moment βt 1 (k - 2))) ∧
        timeDeriv L (fun b : ℝ => z b.toNNReal k) βt + ((k : ℝ) - 2) / 2 * z βt k ≤
          C * z βt (k - 1) ∧
        z βt k ≤ C)
    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k) := by
  obtain ⟨C, hC, L₀, hbound⟩ :=
    h_stopped_volume_moment_final_induction n δ M c₀ K K' hc₀ hc₀1
  refine ⟨max 1 C, hC.trans_le (le_max_right _ _), L₀, ?_⟩
  intro L hL T hT b hb hs ht z k hk hkn
  refine ⟨volumeMoment_lt_top hb k, ?_, ?_⟩
  · by_cases h3 : 3 ≤ k
    · exact ((hbound L hL T hT b hb hs ht k h3 hkn).2.2).trans (le_max_right _ _)
    · have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
      have hχ := chiReal_pos hb'
      have hζ : 0 < zetaReal L b := zero_lt_one.trans_le (one_le_zetaReal hb')
      apply le_trans _ (le_max_left 1 C)
      rcases (by omega : k = 1 ∨ k = 2) with rfl | rfl
      · simp [z, volumeMoment_one, ← chiReal_coe, hχ.ne']
      · simp [z, volumeMoment_two, volumeSecondMoment_toReal_eq hb, hχ.ne', hζ.ne']
  · obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
    exact volumeBiased_normalizedVolume_pow hb j

end Z6
