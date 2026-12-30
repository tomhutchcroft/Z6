module

public import Mathlib
public import Z6.Proofs.DeletedPivotalScaledShellMomentsAux4
public import Z6.Proofs.DeletedPivotalScaledShellMomentsAux

/-! # Pointwise bounds for the deleted pivotal scaled shell moments -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6.Auxiliary529

theorem real_pointwise (j j' : ℕ) (Z B x : ℝ) (hZ : 0 ≤ Z) (hB : 0 ≤ B) (hx : 0 ≤ x) :
    (1 + Z) ^ j' * (1 + B * x) ^ j ≤
      2 ^ j * (1 + Z) ^ j' + 2 ^ j * B ^ j * ((1 + Z) ^ j' * x ^ j) := by
  have hpow : (1 + B * x) ^ j ≤ 2 ^ j * (1 + B ^ j * x ^ j) := by
    have h := one_add_pow_le (B * x) (by positivity) j
    rwa [mul_pow] at h
  have hZp : (0 : ℝ) ≤ (1 + Z) ^ j' := by positivity
  have h2 := mul_le_mul_of_nonneg_left hpow hZp
  calc (1 + Z) ^ j' * (1 + B * x) ^ j ≤ (1 + Z) ^ j' * (2 ^ j * (1 + B ^ j * x ^ j)) := h2
    _ = 2 ^ j * (1 + Z) ^ j' + 2 ^ j * B ^ j * ((1 + Z) ^ j' * x ^ j) := by ring

theorem tsum_amgm {ι : Type*} (s : Set ι) (c g : ℝ) (x : ι → ℝ) (hc : 0 ≤ c) :
    ∑' y : s, ENNReal.ofReal (c * (g * x y)) ≤
      ENNReal.ofReal (c / 2) * (s.encard * ENNReal.ofReal (g ^ 2) +
        ∑' y : s, ENNReal.ofReal (x y ^ 2)) := by
  have hpt : ∀ y : s, ENNReal.ofReal (c * (g * x y)) ≤
      ENNReal.ofReal (c / 2) * (ENNReal.ofReal (g ^ 2) + ENNReal.ofReal (x y ^ 2)) := by
    intro y
    rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (g - x y), mul_nonneg hc (sq_nonneg (g - x y))]
  calc ∑' y : s, ENNReal.ofReal (c * (g * x y))
      ≤ ∑' y : s, ENNReal.ofReal (c / 2) * (ENNReal.ofReal (g ^ 2) + ENNReal.ofReal (x y ^ 2)) :=
        tsum_le_tsum hpt
    _ = ENNReal.ofReal (c / 2) * ∑' y : s, (ENNReal.ofReal (g ^ 2) + ENNReal.ofReal (x y ^ 2)) :=
        ENNReal.tsum_mul_left
    _ = ENNReal.ofReal (c / 2) * (∑' y : s, ENNReal.ofReal (g ^ 2) +
          ∑' y : s, ENNReal.ofReal (x y ^ 2)) := by
        rw [tsum_add]
    _ = ENNReal.ofReal (c / 2) * (s.encard * ENNReal.ofReal (g ^ 2) +
          ∑' y : s, ENNReal.ofReal (x y ^ 2)) := by
        rw [ENNReal.tsum_set_const]

theorem sq_pow_identity (a d mr : ℝ) (hmr : 0 ≤ mr) (j : ℕ) :
    ((a * d / Real.sqrt mr) ^ j) ^ 2 = (a * d) ^ (2 * j) * (1 / mr) ^ j := by
  have hx2 : (a * d / Real.sqrt mr) ^ 2 = (a * d) ^ 2 * (1 / mr) := by
    rw [div_pow, Real.sq_sqrt hmr]
    ring
  calc ((a * d / Real.sqrt mr) ^ j) ^ 2 = ((a * d / Real.sqrt mr) ^ 2) ^ j := by
        rw [← pow_mul, ← pow_mul, Nat.mul_comm]
    _ = ((a * d) ^ 2 * (1 / mr)) ^ j := by rw [hx2]
    _ = (a * d) ^ (2 * j) * (1 / mr) ^ j := by rw [mul_pow, ← pow_mul]

theorem pt_bound (L : ℕ) (β : ℝ≥0) (hL : 1 ≤ L) (hβ0 : 0 < (β : ℝ))
    (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (hu : u ∉ S) (ω : Bond → Bool)
    (j j' : ℕ)
    (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β) (hG : 0 < flowG L β) :
    ∑' y : clusterOff S ω u,
        ENNReal.ofReal ((1 + normalizedVolume L β (clusterOff S ω u)) ^ j' *
          (1 + scaledPivotalRatio L β (closeAt S ω) u ⟨y.val, y.property.2⟩) ^ j) ≤
      ((clusterOff S ω u).encard : ℝ≥0∞) *
          ENNReal.ofReal (2 ^ j * (1 + normalizedVolume L β (clusterOff S ω u)) ^ j') +
        ENNReal.ofReal (2 ^ j * flowB L β ^ j / 2) *
          (((clusterOff S ω u).encard : ℝ≥0∞) *
              ENNReal.ofReal ((1 + normalizedVolume L β (clusterOff S ω u)) ^ (2 * j')) +
            ENNReal.ofReal ((1 / ((clusterOff S ω u).encard : ℝ≥0∞).toReal) ^ j) *
              ∑' y : clusterOff S ω u,
                ENNReal.ofReal ((switchingFactor L β * (pivotalDist (closeAt S ω) u y : ℝ)) ^
                  (2 * j))) := by
  have ha : 0 < switchingFactor L β := switchingFactor_pos L β hL hβ0
  have hmr0 : 0 ≤ ((clusterOff S ω u).encard : ℝ≥0∞).toReal := ENNReal.toReal_nonneg
  have hB0 : 0 ≤ flowB L β := by
    unfold flowB
    exact div_nonneg (Real.sqrt_nonneg _) hG.le
  have hZ0 : 0 ≤ normalizedVolume L β (clusterOff S ω u) := by
    unfold normalizedVolume
    exact div_nonneg ENNReal.toReal_nonneg hζ.le
  set Z : ℝ := normalizedVolume L β (clusterOff S ω u) with hZ
  set c : ℝ := 2 ^ j * flowB L β ^ j with hc
  have hc0 : 0 ≤ c := by positivity
  set g : ℝ := (1 + Z) ^ j' with hg
  have hg0 : 0 ≤ g := by positivity
  set xf : (Fin 6 → ℤ) → ℝ := fun y =>
    (switchingFactor L β * (pivotalDist (closeAt S ω) u y : ℝ) /
      Real.sqrt (((clusterOff S ω u).encard : ℝ≥0∞).toReal)) ^ j with hxf
  have hxf0 : ∀ y, 0 ≤ xf y := by
    intro y
    rw [hxf]
    apply pow_nonneg
    apply div_nonneg (by positivity) (Real.sqrt_nonneg _)
  -- pointwise term bound
  have hterm : ∀ y : clusterOff S ω u,
      ENNReal.ofReal ((1 + Z) ^ j' *
          (1 + scaledPivotalRatio L β (closeAt S ω) u ⟨y.val, y.property.2⟩) ^ j) ≤
        ENNReal.ofReal (2 ^ j * (1 + Z) ^ j') + ENNReal.ofReal (c * (g * xf y)) := by
    intro y
    rw [ratio_pointwise L β hL hβ0 S u hu ω y.val y.property.2 hχ hζ hG]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hx0 : 0 ≤ switchingFactor L β * (pivotalDist (closeAt S ω) u y.val : ℝ) /
        Real.sqrt (((clusterOff S ω u).encard : ℝ≥0∞).toReal) := by
      apply div_nonneg (by positivity) (Real.sqrt_nonneg _)
    have key := real_pointwise j j' Z (flowB L β) _ hZ0 hB0 hx0
    rw [hc, hg, hxf]
    simp only
    linarith [key]
  have hsq : ∑' y : clusterOff S ω u, ENNReal.ofReal (xf y ^ 2) =
      ENNReal.ofReal ((1 / ((clusterOff S ω u).encard : ℝ≥0∞).toReal) ^ j) *
        ∑' y : clusterOff S ω u,
          ENNReal.ofReal ((switchingFactor L β * (pivotalDist (closeAt S ω) u y : ℝ)) ^
            (2 * j)) := by
    rw [← ENNReal.tsum_mul_left]
    apply tsum_congr
    intro y
    rw [hxf]
    simp only
    rw [sq_pow_identity _ _ _ hmr0 j, ENNReal.ofReal_mul (by positivity), mul_comm]
  have hg2 : g ^ 2 = (1 + Z) ^ (2 * j') := by
    rw [hg, ← pow_mul, mul_comm]
  calc ∑' y : clusterOff S ω u,
          ENNReal.ofReal ((1 + Z) ^ j' * (1 + scaledPivotalRatio L β (closeAt S ω) u
            ⟨y.val, y.property.2⟩) ^ j)
      ≤ ∑' y : clusterOff S ω u, (ENNReal.ofReal (2 ^ j * (1 + Z) ^ j') +
          ENNReal.ofReal (c * (g * xf y))) := tsum_le_tsum hterm
    _ = ((clusterOff S ω u).encard : ℝ≥0∞) * ENNReal.ofReal (2 ^ j * (1 + Z) ^ j') +
          ∑' y : clusterOff S ω u, ENNReal.ofReal (c * (g * xf y)) := by
        rw [tsum_add]; simp
    _ ≤ ((clusterOff S ω u).encard : ℝ≥0∞) * ENNReal.ofReal (2 ^ j * (1 + Z) ^ j') +
          ENNReal.ofReal (c / 2) * (((clusterOff S ω u).encard : ℝ≥0∞) *
            ENNReal.ofReal (g ^ 2) + ∑' y : clusterOff S ω u, ENNReal.ofReal (xf y ^ 2)) := by
        gcongr
        exact tsum_amgm (clusterOff S ω u : Set (Fin 6 → ℤ)) c g xf hc0
    _ = ((clusterOff S ω u).encard : ℝ≥0∞) *
          ENNReal.ofReal (2 ^ j * (1 + normalizedVolume L β (clusterOff S ω u)) ^ j') +
        ENNReal.ofReal (2 ^ j * flowB L β ^ j / 2) *
          (((clusterOff S ω u).encard : ℝ≥0∞) *
              ENNReal.ofReal ((1 + normalizedVolume L β (clusterOff S ω u)) ^ (2 * j')) +
            ENNReal.ofReal ((1 / ((clusterOff S ω u).encard : ℝ≥0∞).toReal) ^ j) *
              ∑' y : clusterOff S ω u,
                ENNReal.ofReal ((switchingFactor L β * (pivotalDist (closeAt S ω) u y : ℝ)) ^
                  (2 * j))) := by
        rw [hsq, hg2]

end Z6.Auxiliary529

end
