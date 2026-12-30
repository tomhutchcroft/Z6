module

public import Mathlib
public import Z6.Defs.Sec2
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.JoiningPairVolumeMoment
import Z6.Proofs.MarkedRowCrudeSquareBound

/-!
# Removing the contact score cutoff

A power of the volume in the denominator makes the resulting geometric sum convergent.
-/

public section

open MeasureTheory Set Filter
open scoped NNReal ENNReal

namespace Z6.Auxiliary84

private theorem dyadic_upper (t : ℝ≥0∞) (ht : t ≠ ⊤) :
    ∃ n : ℕ, t ≤ 2 ^ (n + 1) := by
  obtain ⟨n, hn⟩ := pow_unbounded_of_one_lt t.toReal (by norm_num : (1 : ℝ) < 2)
  refine ⟨n, ?_⟩
  calc
    t ≤ (2 : ℝ≥0∞) ^ n := by
      rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_ofNat 2,
        ← ENNReal.ofReal_pow (by norm_num)]
      exact ENNReal.ofReal_le_ofReal hn.le
    _ ≤ _ := pow_le_pow_right' (by norm_num) (Nat.le_succ n)

private theorem dyadic_coefficient (j n : ℕ) (hj : 1 ≤ j) :
    (((2 : ℝ≥0∞) ^ n) ^ (3 * j))⁻¹ * ((2 : ℝ≥0∞) ^ (n + 1)) ^ (2 * j) ≤
      (2 : ℝ≥0∞) ^ (2 * j) * (2⁻¹ : ℝ≥0∞) ^ n := by
  let b := (2 : ℝ≥0∞) ^ n
  have hb : 1 ≤ b := one_le_pow₀ (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hbfin : b ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have hbj : b ^ (2 * j) ≠ 0 := pow_ne_zero _ (zero_lt_one.trans_le hb).ne'
  have hbjfin : b ^ (2 * j) ≠ ⊤ := ENNReal.pow_ne_top hbfin
  have hexp : 3 * j = 2 * j + j := by omega
  change (b ^ (3 * j))⁻¹ * ((2 : ℝ≥0∞) ^ (n + 1)) ^ (2 * j) ≤ _
  rw [hexp, pow_add, ENNReal.mul_inv (Or.inl hbj) (Or.inl hbjfin), pow_succ, mul_pow]
  change (b ^ (2 * j))⁻¹ * (b ^ j)⁻¹ * (b ^ (2 * j) * 2 ^ (2 * j)) ≤ _
  calc
    _ = (b ^ (2 * j) * (b ^ (2 * j))⁻¹) * (2 ^ (2 * j) * (b ^ j)⁻¹) := by ac_rfl
    _ ≤ _ := by
      rw [ENNReal.mul_inv_cancel hbj hbjfin, one_mul]
      apply mul_le_mul_right
      rw [← ENNReal.inv_pow]
      exact ENNReal.inv_le_inv.mpr (by simpa using pow_le_pow_right' hb hj)

theorem lintegral_div_max_pow_le {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (j : ℕ) (hj : 1 ≤ j) {t f : Ω → ℝ≥0∞} (ht : Measurable t)
    (htop : ∀ᵐ ω ∂μ, t ω ≠ ⊤) (hf : AEMeasurable f μ) (D : ℝ≥0∞)
    (hcut : ∀ n : ℕ, (∫⁻ ω in {ω | t ω ≤ 2 ^ (n + 1)}, f ω ∂μ) ≤
      D * ((2 : ℝ≥0∞) ^ (n + 1)) ^ (2 * j)) :
    (∫⁻ ω, f ω / max 1 (t ω) ^ (3 * j) ∂μ) ≤ (2 : ℝ≥0∞) ^ (2 * j + 1) * D := by
  let E (n : ℕ) := {ω | t ω ≤ (2 : ℝ≥0∞) ^ (n + 1)}
  let b (n : ℕ) := (((2 : ℝ≥0∞) ^ n) ^ (3 * j))⁻¹
  have hE (n : ℕ) : MeasurableSet (E n) := measurableSet_le ht measurable_const
  calc
    _ ≤ ∫⁻ ω, ∑' n, (E n).indicator (fun ω => b n * f ω) ω ∂μ := by
      apply lintegral_mono_ae
      filter_upwards [htop] with ω hω
      let n := Nat.find (dyadic_upper (t ω) hω)
      have hmem : ω ∈ E n := Nat.find_spec (dyadic_upper (t ω) hω)
      have hlo : (2 : ℝ≥0∞) ^ n ≤ max 1 (t ω) := by
        cases hn : n with
        | zero => simp
        | succ m =>
          have hm : m < n := by omega
          exact (lt_of_not_ge (Nat.find_min (dyadic_upper (t ω) hω) hm)).le.trans
            (le_max_right _ _)
      refine le_trans ?_ (le_tsum (fun k => (E k).indicator (fun ω => b k * f ω) ω) n)
      rw [Set.indicator_of_mem hmem, div_eq_mul_inv, mul_comm]
      exact mul_le_mul_left (ENNReal.inv_le_inv.mpr (pow_le_pow_left' hlo _)) _
    _ = ∑' n, b n * (∫⁻ ω in E n, f ω ∂μ) := by
      have hm (n : ℕ) : AEMeasurable ((E n).indicator (fun ω => b n * f ω)) μ :=
        (aemeasurable_const.mul hf).indicator (hE n)
      rw [lintegral_tsum hm]
      exact tsum_congr fun n => by
        rw [lintegral_indicator (hE n), lintegral_const_mul'' _ hf.restrict]
    _ ≤ ∑' n : ℕ, (D * (2 : ℝ≥0∞) ^ (2 * j)) * (2⁻¹ : ℝ≥0∞) ^ n := by
      refine tsum_le_tsum fun n => ?_
      calc
        _ ≤ b n * (D * ((2 : ℝ≥0∞) ^ (n + 1)) ^ (2 * j)) :=
          mul_le_mul_right (hcut n) _
        _ = D * (b n * ((2 : ℝ≥0∞) ^ (n + 1)) ^ (2 * j)) := by ac_rfl
        _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_right (dyadic_coefficient j n hj) _
    _ = _ := by rw [ENNReal.tsum_mul_left, ENNReal.tsum_geometric_two, pow_succ]; ac_rfl

theorem le_add_div_cube (a b : ℝ≥0∞) (hb : b ≠ 0) (hbt : b ≠ ⊤) :
    a ≤ b + a ^ 4 / b ^ 3 := by
  rcases le_total a b with h | h
  · exact h.trans le_self_add
  · refine le_add_self.trans' ?_
    apply (ENNReal.le_div_iff_mul_le (Or.inl (pow_ne_zero _ hb))
      (Or.inl (ENNReal.pow_ne_top hbt))).2
    rw [show (4 : ℕ) = 1 + 3 by decide, pow_add, pow_one]
    exact mul_le_mul_right (pow_le_pow_left' h _) _

private theorem volumeBiased_relativeVolume_one {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L β (fun A => (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) = 1 := by
  have h := Auxiliary253.volumeBiased_Z_eq hβ 1
  simp only [pow_one] at h
  rw [h, ← ENNReal.ofReal_toReal (Auxiliary214.volumeBiased_normalizedVolume_lt_top hβ).ne,
    ← Auxiliary49.volumeBiasedReal_eq_toReal hβ _ (Auxiliary214.normalizedVolume_nonneg hβ),
    volumeBiasedReal_normalizedVolume hβ, ENNReal.ofReal_one]

private theorem volumeBiased_relativeVolume_pow {L : ℕ} {β : ℝ≥0} {k : ℕ} (hk : 1 ≤ k)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (k - 1)) =
      ENNReal.ofReal (zetaReal L β) *
        (volumeMoment L β k / ENNReal.ofReal (zetaReal L β) ^ k) / susceptibility L β := by
  let ζ := ENNReal.ofReal (zetaReal L β)
  have hζ : ζ ≠ 0 := (ENNReal.ofReal_pos.mpr (Auxiliary214.zetaReal_pos' hβ)).ne'
  have hζt : ζ ≠ ⊤ := ENNReal.ofReal_ne_top
  have h (v : ℝ≥0∞) : v * (v / ζ) ^ (k - 1) = ζ * (v / ζ) ^ k := by
    calc
      _ = (ζ * (v / ζ)) * (v / ζ) ^ (k - 1) := by
        rw [ENNReal.mul_div_cancel hζ hζt]
      _ = _ := by rw [mul_assoc, ← pow_succ', Nat.sub_add_cancel hk]
  unfold volumeBiased volumeMoment
  change (∫⁻ ω, ↑(cluster ω 0).encard * (↑(cluster ω 0).encard / ζ) ^ (k - 1)
    ∂percolationMeasure L β) / _ = _
  simp_rw [h, div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow]
  rw [lintegral_const_mul' ζ _ hζt,
    lintegral_mul_const _ (measurable_encard_cluster.pow_const k)]

theorem volumeBiased_scaled_score_sq {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (j : ℕ) (hj : 1 ≤ j)
    (s : Set (Fin 6 → ℤ) → ℝ≥0∞) (D : ℝ≥0∞)
    (hs : (∫⁻ ω, s (cluster ω 0) ^ (4 * j) ∂percolationMeasure L β) ≤
      D * (volumeMoment L β (2 * j) / ENNReal.ofReal (zetaReal L β) ^ (2 * j))) :
    volumeBiased L β (fun A => (s A ^ j) ^ 2) ≤
      (1 + D) * (1 + volumeBiased L β (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (2 * j))) := by
  let ζ := ENNReal.ofReal (zetaReal L β)
  let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ζ
  let v (ω : Bond → Bool) : ℝ≥0∞ := (cluster ω 0).encard
  let χ := susceptibility L β
  let z := volumeBiased L β (fun A => Z A ^ (2 * j))
  have hζ : ζ ≠ 0 := (ENNReal.ofReal_pos.mpr (Auxiliary214.zetaReal_pos' hβ)).ne'
  have hζt : ζ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hZ (A : Set (Fin 6 → ℤ)) : ζ * Z A = (A.encard : ℝ≥0∞) :=
    ENNReal.mul_div_cancel hζ hζt
  have hm : Measurable (fun ω => v ω * Z (cluster ω 0)) :=
    measurable_encard_cluster.mul (measurable_encard_cluster.div_const _)
  have hpt (ω : Bond → Bool) :
      v ω * (s (cluster ω 0) ^ j) ^ 2 ≤ v ω * Z (cluster ω 0) +
        ζ * s (cluster ω 0) ^ (4 * j) := by
    have h := mul_le_mul_right (Auxiliary416.mul_le_sq_add_sq (Z (cluster ω 0))
      ((s (cluster ω 0) ^ j) ^ 2)) ζ
    rw [mul_add, ← pow_mul, ← pow_mul, show j * 2 * 2 = 4 * j by omega,
      ← mul_assoc, hZ, pow_two (Z (cluster ω 0)), ← mul_assoc, hZ] at h
    simpa only [← pow_mul] using h
  have hprev : volumeBiased L β (fun A => Z A ^ (2 * j - 1)) ≤ 1 + z := by
    have hk : ((2 * j - 1 : ℕ) : ℝ) ≤ (2 * j : ℕ) := by exact_mod_cast (Nat.sub_le (2 * j) 1)
    calc
      _ ≤ volumeBiased L β (fun A => 1 + Z A ^ (2 * j)) := by
        apply Auxiliary416.volumeBiased_mono_pt
        intro A
        simpa only [ENNReal.rpow_natCast] using
          Auxiliary416.rpow_le_one_add_pow (Z A) (↑(2 * j - 1 : ℕ)) (Nat.cast_nonneg _) (2 * j) hk
      _ = _ := by rw [Auxiliary416.volumeBiased_add hβ, Auxiliary265.volumeBiased_one hβ]
  calc
    _ ≤ (∫⁻ ω, v ω * Z (cluster ω 0) + ζ * s (cluster ω 0) ^ (4 * j)
        ∂percolationMeasure L β) / χ :=
      ENNReal.div_le_div_right (lintegral_mono hpt) _
    _ = 1 + ζ * (∫⁻ ω, s (cluster ω 0) ^ (4 * j) ∂percolationMeasure L β) / χ := by
      rw [lintegral_add_left hm, lintegral_const_mul' ζ _ hζt, ENNReal.add_div]
      rw [show (∫⁻ ω, v ω * Z (cluster ω 0) ∂percolationMeasure L β) / χ =
        volumeBiased L β Z from rfl, volumeBiased_relativeVolume_one hβ]
    _ ≤ 1 + ζ * (D * (volumeMoment L β (2 * j) / ζ ^ (2 * j))) / χ := by
      exact add_le_add_right (ENNReal.div_le_div_right (mul_le_mul_right hs ζ) χ) 1
    _ = 1 + D * volumeBiased L β (fun A => Z A ^ (2 * j - 1)) := by
      rw [volumeBiased_relativeVolume_pow (by omega : 1 ≤ 2 * j) hβ]
      change 1 + ζ * (D * (volumeMoment L β (2 * j) / ζ ^ (2 * j))) / χ =
        1 + D * (ζ * (volumeMoment L β (2 * j) / ζ ^ (2 * j)) / χ)
      simp only [div_eq_mul_inv]
      ac_rfl
    _ ≤ (1 + D) * (1 + z) := by
      rw [add_mul, one_mul]
      exact add_le_add le_self_add (mul_le_mul_right hprev D)

private theorem attachmentMean_enorm {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hL : 1 ≤ L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    volumeBiased L β (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A)) = 1 := by
  have hs := Auxiliary49.volumeBiasedReal_eq_toReal hβ (finLift (attachRate L β 1))
    (fun A => (Auxiliary49.finLift_attachRate_one_bounds hL hβ hG A).1)
  rw [hmean] at hs
  have hf : volumeBiased L β (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A)) ≠ ⊤ := by
    intro ht
    rw [ht, ENNReal.toReal_top] at hs
    exact one_ne_zero hs
  rw [← ENNReal.ofReal_toReal hf, ← hs, ENNReal.ofReal_one]

private theorem attachmentSquare_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hL : 1 ≤ L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    volumeBiased L β (fun A => ENNReal.ofReal (finLift (attachRate L β 1) A) ^ 2) ≤
      2 * (1 + eta1 L β) := by
  let F := finLift (fun A => ENNReal.ofReal ((attachRate L β 1 A -
    volumeBiasedReal L β (finLift (attachRate L β 1))) ^ 2))
  have hχ := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have hone : volumeBiased L β (fun _ => 1) = 1 := by
    unfold volumeBiased
    simp only [mul_one]
    exact ENNReal.div_self hχ (susceptibility_lt_top hβ).ne
  calc
    _ ≤ volumeBiased L β (fun A => 2 * (1 + F A)) := by
      apply Auxiliary416.volumeBiased_mono_pt
      intro A
      by_cases hA : A.Finite
      · obtain ⟨A, rfl⟩ := hA.exists_finset_coe
        have hn := (Auxiliary49.finLift_attachRate_one_bounds hL hβ hG (A : Set (Fin 6 → ℤ))).1
        rw [finLift_coe] at hn
        simp only [F, finLift_coe, hmean]
        rw [← ENNReal.ofReal_pow hn]
        calc
          _ ≤ ENNReal.ofReal (2 * (1 + (attachRate L β 1 A - 1) ^ 2)) := by
            apply ENNReal.ofReal_le_ofReal
            nlinarith only [sq_nonneg (attachRate L β 1 A - 2)]
          _ = _ := by
            rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add zero_le_one (sq_nonneg _)]
            norm_num
      · simp [finLift, hA]
    _ = _ := by
      rw [Auxiliary214.volumeBiased_const_mul' _ _ _ (by simp), Auxiliary416.volumeBiased_add hβ, hone]
      rfl

private theorem volumeBiased_cs_half {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f g : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun A => f A * g A) ≤
      (volumeBiased L β (fun A => f A ^ 2)) ^ (1 / 2 : ℝ) *
      (volumeBiased L β (fun A => g A ^ 2)) ^ (1 / 2 : ℝ) := by
  have h := ENNReal.rpow_le_rpow (Auxiliary214.volumeBiased_cs hβ f g) (by norm_num : (0 : ℝ) ≤ 1 / 2)
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_natCast,
    ← ENNReal.rpow_mul] at h
  norm_num at h
  exact h

theorem beta_factor_le {b : ℝ} (hb : 1 / 2 ≤ b) : 1 + (b ^ 2)⁻¹ ≤ 5 := by
  have hb0 : 0 < b := by linarith
  have hsq : (1 / 2 : ℝ) ^ 2 ≤ b ^ 2 := pow_le_pow_left₀ (by norm_num) hb 2
  have hi := inv_le_inv₀ (by positivity : 0 < b ^ 2)
    (by norm_num : 0 < (1 / 2 : ℝ) ^ 2)
  have h := hi.mpr hsq
  norm_num at h
  linarith

theorem attachment_marginal_bounds {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 0 < flowG L β) (hL : 1 ≤ L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    let d := fun A => ENNReal.ofReal (finLift (attachRate L β 1) A)
    volumeBiased L β d = 1 ∧
    ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      volumeBiased L β (fun A => d A * f A) ≤ (2 * (1 + eta1 L β)) ^ (1 / 2 : ℝ) *
        (volumeBiased L β (fun A => f A ^ 2)) ^ (1 / 2 : ℝ) := by
  refine ⟨attachmentMean_enorm hβ hG hL hmean, fun f => ?_⟩
  refine (volumeBiased_cs_half hβ _ f).trans ?_
  exact mul_le_mul_left (ENNReal.rpow_le_rpow (attachmentSquare_le hβ hG hL hmean)
    (by norm_num)) _

end Z6.Auxiliary84

end
