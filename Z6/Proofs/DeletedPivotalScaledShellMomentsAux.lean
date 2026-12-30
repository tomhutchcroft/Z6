module

public import Mathlib
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.Rerooting
public import Z6.Bridge.Moments
public import Z6.Defs.Sec7
public import Z6.Defs.Sec2
public import Z6.Foundations.CovarianceSign

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6.Auxiliary529

/-- The scaled pivotal ratio on a cluster of volume `m` is `B a d / √m`, where
`B = √(ζ/χ²)/G`, `a` is the switching factor and `clockScale = G χ / a`. -/
theorem ratio_eq_B_mul (G χ ζ a d m : ℝ) (hG : 0 < G) (hχ : 0 < χ) (hζ : 0 < ζ)
    (ha : 0 < a) (hm : 0 < m) :
    d / ((G * χ / a) * Real.sqrt (m / ζ)) =
      (Real.sqrt (ζ / χ ^ 2) / G) * (a * d / Real.sqrt m) := by
  have hsqζ : 0 < Real.sqrt ζ := Real.sqrt_pos.2 hζ
  have hsqm : 0 < Real.sqrt m := Real.sqrt_pos.2 hm
  have h1 : Real.sqrt (ζ / χ ^ 2) = Real.sqrt ζ / χ := by
    rw [Real.sqrt_div' ζ (by positivity : (0 : ℝ) ≤ χ ^ 2), Real.sqrt_sq hχ.le]
  have h2 : Real.sqrt (m / ζ) = Real.sqrt m / Real.sqrt ζ := Real.sqrt_div' m hζ.le
  rw [h1, h2]
  field_simp

/-- A power is dominated by an exponential: `x ^ p ≤ p! (4/β)^p exp(β x / 4)`. -/
theorem pow_le_factorial_mul_exp (β x : ℝ) (hβ : 0 < β) (hx : 0 ≤ x) (p : ℕ) :
    x ^ p ≤ (p.factorial : ℝ) * (4 / β) ^ p * Real.exp (β * x / 4) := by
  have hy : 0 ≤ β * x / 4 := by positivity
  have h1 : (β * x / 4) ^ p / (p.factorial : ℝ) ≤ Real.exp (β * x / 4) :=
    Real.pow_div_factorial_le_exp (β * x / 4) hy p
  have hfac : (0 : ℝ) < p.factorial := by exact_mod_cast Nat.factorial_pos p
  have hx' : x ^ p = (4 / β) ^ p * (β * x / 4) ^ p := by
    rw [← mul_pow]
    congr 1
    field_simp
  rw [hx']
  have h4 : (0 : ℝ) ≤ (4 / β) ^ p := by positivity
  calc (4 / β) ^ p * (β * x / 4) ^ p
      = (p.factorial : ℝ) * (4 / β) ^ p * ((β * x / 4) ^ p / (p.factorial : ℝ)) := by
        field_simp
    _ ≤ (p.factorial : ℝ) * (4 / β) ^ p * Real.exp (β * x / 4) := by
        apply mul_le_mul_of_nonneg_left h1
        positivity

theorem ratio_eq_B_mul' (G χ ζ a d m : ℝ) (hG : 0 < G) (hχ : 0 < χ) (hζ : 0 < ζ)
    (ha : 0 < a) (hm : 0 ≤ m) :
    d / ((G * χ / a) * Real.sqrt (m / ζ)) =
      (Real.sqrt (ζ / χ ^ 2) / G) * (a * d / Real.sqrt m) := by
  rcases hm.eq_or_lt with h0 | hpos
  · subst h0
    simp
  · exact ratio_eq_B_mul G χ ζ a d m hG hχ hζ ha hpos

/-- The volume-biased bound `z ≤ Cv` from the volume moment of order `p + 2`. -/
theorem volumeBiased_pow_le (L : ℕ) (β : ℝ≥0) (hβc : (β : ℝ≥0∞) < criticalIntensity L)
    (zt Cv : ℝ) (hzt : 0 < zt) (hCv : 0 ≤ Cv) (p : ℕ)
    (hV : Z6.volumeMoment L β (p + 2) ≤
      ENNReal.ofReal (Cv * Z6.chiReal L β * zt ^ (p + 1))) :
    Z6.volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal zt) ^ (p + 1)) ≤
      ENNReal.ofReal Cv := by
  have hχ : 0 < Z6.chiReal L β := Z6.chiReal_pos (by rw [ENNReal.ofReal_coe_nnreal]; exact hβc)
  have hS : Z6.susceptibility L β = ENNReal.ofReal (Z6.chiReal L β) := by
    unfold Z6.chiReal
    rw [Real.toNNReal_coe, ENNReal.ofReal_toReal (Z6.susceptibility_lt_top hβc).ne]
  have hinv : ENNReal.ofReal (zt ^ (p + 1)) ≠ ⊤ := by simp
  have hint : ∀ ω : Bond → Bool,
      ((Z6.cluster ω 0).encard : ℝ≥0∞) *
        (((Z6.cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal zt) ^ (p + 1) =
      ((Z6.cluster ω 0).encard : ℝ≥0∞) ^ (p + 2) * (ENNReal.ofReal (zt ^ (p + 1)))⁻¹ := by
    intro ω
    rw [div_eq_mul_inv, mul_pow, ← ENNReal.inv_pow, ← ENNReal.ofReal_pow hzt.le]
    ring
  have hI : (∫⁻ ω, ((Z6.cluster ω 0).encard : ℝ≥0∞) *
        (((Z6.cluster ω 0).encard : ℝ≥0∞) / ENNReal.ofReal zt) ^ (p + 1)
        ∂percolationMeasure L β) =
      (∫⁻ ω, ((Z6.cluster ω 0).encard : ℝ≥0∞) ^ (p + 2) ∂percolationMeasure L β) *
        (ENNReal.ofReal (zt ^ (p + 1)))⁻¹ := by
    rw [← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.2 (by
      exact (ENNReal.ofReal_pos.2 (by positivity)).ne'))]
    exact lintegral_congr fun ω => hint ω
  unfold Z6.volumeBiased
  rw [hI, hS]
  apply ENNReal.div_le_of_le_mul
  have hV' : (∫⁻ ω, ((Z6.cluster ω 0).encard : ℝ≥0∞) ^ (p + 2) ∂percolationMeasure L β) ≤
      ENNReal.ofReal (Cv * Z6.chiReal L β * zt ^ (p + 1)) := hV
  calc (∫⁻ ω, ((Z6.cluster ω 0).encard : ℝ≥0∞) ^ (p + 2) ∂percolationMeasure L β) *
        (ENNReal.ofReal (zt ^ (p + 1)))⁻¹
      ≤ ENNReal.ofReal (Cv * Z6.chiReal L β * zt ^ (p + 1)) *
          (ENNReal.ofReal (zt ^ (p + 1)))⁻¹ := by gcongr
    _ = ENNReal.ofReal (Cv * Z6.chiReal L β) := by
        rw [← ENNReal.ofReal_inv_of_pos (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        congr 1
        field_simp
    _ = ENNReal.ofReal Cv * ENNReal.ofReal (Z6.chiReal L β) := by
        rw [ENNReal.ofReal_mul hCv]

theorem switchingFactor_pos (L : ℕ) (β : ℝ≥0) (hL : 1 ≤ L) (hβ0 : 0 < (β : ℝ)) :
    0 < switchingFactor L β := by
  unfold switchingFactor
  apply div_pos (entryJ_pos hL)
  have hx : 0 < (β : ℝ) * entryJ L := mul_pos hβ0 (entryJ_pos hL)
  have := Real.add_one_lt_exp hx.ne'
  linarith

theorem ratio_pointwise (L : ℕ) (β : ℝ≥0) (hL : 1 ≤ L) (hβ0 : 0 < (β : ℝ))
    (S : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (hu : u ∉ S) (ω : Bond → Bool)
    (y : Fin 6 → ℤ) (hy : y ∈ cluster (closeAt S ω) u)
    (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β) (hG : 0 < flowG L β) :
    scaledPivotalRatio L β (closeAt S ω) u ⟨y, hy⟩ =
      flowB L β * (switchingFactor L β * (pivotalDist (closeAt S ω) u y : ℝ) /
        Real.sqrt (((clusterOff S ω u).encard : ℝ≥0∞).toReal)) := by
  have ha : 0 < switchingFactor L β := switchingFactor_pos L β hL hβ0
  have hd : (0 : ℝ) ≤ (pivotalDist (closeAt S ω) u y : ℝ) := by positivity
  have hm : (0 : ℝ) ≤ ((clusterOff S ω u).encard : ℝ≥0∞).toReal := ENNReal.toReal_nonneg
  rw [clusterOff_of_notMem hu ω] at hm ⊢
  unfold scaledPivotalRatio normalizedVolume clockScale flowB flowV
  rw [ratio_eq_B_mul' (flowG L β) (chiReal L β) (zetaReal L β) (switchingFactor L β)
    (pivotalDist (closeAt S ω) u y : ℝ) _ hG hχ hζ ha hm]

end Z6.Auxiliary529

end
