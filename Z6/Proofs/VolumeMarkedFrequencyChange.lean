module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
import Z6.Proofs.TripleContactPairMoments
import Z6.Assembly.PhiBounds

/-!
# Frequency change through a volume-marked vertex

eq:mixed-frequency-vertex
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2977.VolumeMarkedFrequencyChange

theorem conj_fourierMark (θ : UnitAddTorus (Fin 6)) (A : Set (Fin 6 → ℤ)) :
    conj (fourierMark θ A) = fourierMark (-θ) A := by
  unfold fourierMark
  rw [map_mul, map_inv₀, Complex.conj_ofReal, Complex.conj_tsum]
  congr 2
  funext x
  rw [← mFourier_neg]
  simp [mFourier]

theorem vbc_const_mul (L : ℕ) (β : ℝ≥0) (c : ℂ)
    (F : (Bond → Bool) → Set (Fin 6 → ℤ) → ℂ) :
    volumeBiasedComplex L β (fun ω A => c * F ω A) = c * volumeBiasedComplex L β F := by
  unfold volumeBiasedComplex
  rw [← mul_div_assoc, ← integral_const_mul]
  congr 2
  funext ω
  ring

theorem abs_sqrt_sub_sqrt_le {x y : ℝ} (hx : 0 ≤ x) (hy : 1 ≤ y) :
    |Real.sqrt x - Real.sqrt y| ≤ |x - y| := by
  have hs : 1 ≤ Real.sqrt y := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hy
  have h1 : (Real.sqrt x - Real.sqrt y) * (Real.sqrt x + Real.sqrt y) = x - y := by
    have := Real.sq_sqrt hx
    have := Real.sq_sqrt (zero_le_one.trans hy)
    nlinarith
  have h2 : 1 ≤ Real.sqrt x + Real.sqrt y := by
    have := Real.sqrt_nonneg x
    linarith
  calc |Real.sqrt x - Real.sqrt y| = |Real.sqrt x - Real.sqrt y| * 1 := (mul_one _).symm
    _ ≤ |Real.sqrt x - Real.sqrt y| * |Real.sqrt x + Real.sqrt y| := by
        gcongr
        rw [abs_of_nonneg (by linarith)]
        exact h2
    _ = |x - y| := by rw [← abs_mul, h1]

theorem core_real (Q : ℂ) (P E sx sy sx0 sy0 ε B : ℝ) (hP0 : 0 ≤ P) (hP1 : P ≤ 1)
    (hQ : ‖Q - (P : ℂ)‖ ≤ E) (hE : 0 ≤ E) (hε : 0 ≤ ε)
    (hsx : 0 ≤ sx) (hsy : 0 ≤ sy) (hsx0 : sx0 ≤ B) (hsy0 : sy0 ≤ B) (hs0 : 0 ≤ sx0)
    (hx : |sx - sx0| ≤ ε) (hy : |sy - sy0| ≤ ε) :
    ‖Q * ((sx * sy : ℝ) : ℂ) - ((P * (sx0 * sy0) : ℝ) : ℂ)‖ ≤ E * (B + ε) ^ 2 + 2 * ε * (B + ε) := by
  have hsx' : sx ≤ B + ε := by
    have := (abs_le.mp hx).2; linarith
  have hsy' : sy ≤ B + ε := by
    have := (abs_le.mp hy).2; linarith
  have hB : 0 ≤ B := hs0.trans hsx0
  have e1 : Q * ((sx * sy : ℝ) : ℂ) - ((P * (sx0 * sy0) : ℝ) : ℂ) =
      (Q - (P : ℂ)) * ((sx * sy : ℝ) : ℂ) + ((P * (sx * sy - sx0 * sy0) : ℝ) : ℂ) := by
    push_cast; ring
  rw [e1]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsx hsy)]
    calc ‖Q - (P : ℂ)‖ * (sx * sy) ≤ E * ((B + ε) * (B + ε)) := by
          gcongr
      _ = E * (B + ε) ^ 2 := by ring
  · rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg hP0]
    have h3 : |sx * sy - sx0 * sy0| ≤ 2 * ε * (B + ε) := by
      have : sx * sy - sx0 * sy0 = (sx - sx0) * sy + sx0 * (sy - sy0) := by ring
      rw [this]
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_nonneg hsy, abs_of_nonneg hs0]
      have h4 : |sx - sx0| * sy ≤ ε * (B + ε) := by gcongr
      have h5 : sx0 * |sy - sy0| ≤ (B + ε) * ε := by
        gcongr
        linarith
      linarith
    calc P * |sx * sy - sx0 * sy0| ≤ 1 * (2 * ε * (B + ε)) := by gcongr
      _ = _ := one_mul _

theorem psi_eq (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β))) =
      (1 + (torusFreqNorm θ * corrLength L β) ^ 2 / 12)⁻¹ := by
  have h : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)) :
      EuclideanSpace ℝ (Fin 6))‖ = |torusFreqNorm θ * corrLength L β| := by
    rw [EuclideanSpace.norm_eq]
    simp [Pi.single_apply]
    rw [Real.sqrt_sq_eq_abs, abs_mul]
  rw [profilePsi, h, sq_abs, one_div]

theorem freq_bound {φ r Ω ε : ℝ} (hφ : 0 < φ) (hΩ : 1 ≤ Ω) (hr : 0 ≤ r) (hrΩ : r ≤ 2 * Ω)
    (h : |φ⁻¹ - 1 - r ^ 2 / 12| ≤ ε) :
    |Real.sqrt φ⁻¹ - Real.sqrt (1 + r ^ 2 / 12)| ≤ ε ∧ Real.sqrt (1 + r ^ 2 / 12) ≤ 2 * Ω := by
  constructor
  · refine (abs_sqrt_sub_sqrt_le (inv_nonneg.mpr hφ.le) (by nlinarith [sq_nonneg r])).trans ?_
    convert h using 2
    ring
  · rw [Real.sqrt_le_left (by linarith)]
    nlinarith [sq_nonneg r]

theorem final_ident (xp xq ψk : ℝ) (hxp : 0 < xp) (hxq : 0 < xq) :
    ψk * Real.sqrt (xp⁻¹ * xq⁻¹) = (ψk * xp⁻¹ * xq⁻¹) * (Real.sqrt xp * Real.sqrt xq) := by
  rw [Real.sqrt_mul (inv_nonneg.mpr hxp.le), Real.sqrt_inv, Real.sqrt_inv]
  have h1 := Real.sq_sqrt hxp.le
  have h2 := Real.sq_sqrt hxq.le
  have h3 : 0 < Real.sqrt xp := Real.sqrt_pos.mpr hxp
  have h4 : 0 < Real.sqrt xq := Real.sqrt_pos.mpr hxq
  rw [← h1, ← h2]
  field_simp
  simp only [Real.sqrt_sq h3.le, Real.sqrt_sq h4.le]

theorem torusFreqNorm_nonneg' (θ : UnitAddTorus (Fin 6)) : 0 ≤ torusFreqNorm θ := by
  unfold torusFreqNorm
  positivity

theorem torusFreqNorm_neg' (θ : UnitAddTorus (Fin 6)) : torusFreqNorm (-θ) = torusFreqNorm θ := by
  unfold torusFreqNorm
  simp only [Pi.neg_apply, norm_neg]

theorem psi_mem (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) :
    0 ≤ profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β))) ∧
    profilePsi (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β))) ≤ 1 := by
  rw [psi_eq]
  exact ⟨inv_nonneg.mpr (by positivity), inv_le_one_of_one_le₀ (by nlinarith [sq_nonneg (torusFreqNorm θ * corrLength L β)])⟩

theorem mul_le_one_aux {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (_hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    a * b ≤ 1 := by nlinarith

theorem final_bound {C₃ CU D Ω : ℝ} (hC₃ : 0 < C₃) (hCU : 0 < CU) (hD0 : 0 ≤ D) (hD1 : D ≤ 1)
    (hΩ : 1 ≤ Ω) :
    C₃ * D * (2 * Ω + CU * D) ^ 2 + 2 * (CU * D) * (2 * Ω + CU * D) ≤
      (C₃ * (2 + CU) ^ 2 + 2 * CU * (2 + CU)) * Ω ^ 2 * D := by
  have hCD : CU * D ≤ CU * Ω := mul_le_mul_of_nonneg_left (hD1.trans hΩ) hCU.le
  have h1 : 2 * Ω + CU * D ≤ (2 + CU) * Ω := by linarith
  have h0 : 0 ≤ 2 * Ω + CU * D := by positivity
  have hΩ0 : 0 ≤ Ω := zero_le_one.trans hΩ
  have hΩ2 : Ω ≤ Ω ^ 2 := by nlinarith
  have h2 : C₃ * D * (2 * Ω + CU * D) ^ 2 ≤ C₃ * D * ((2 + CU) * Ω) ^ 2 := by gcongr
  have h3 : 2 * (CU * D) * (2 * Ω + CU * D) ≤ 2 * (CU * D) * ((2 + CU) * Ω ^ 2) := by
    gcongr
    calc 2 * Ω + CU * D ≤ (2 + CU) * Ω := h1
      _ ≤ (2 + CU) * Ω ^ 2 := by gcongr
  calc _ ≤ C₃ * D * ((2 + CU) * Ω) ^ 2 + 2 * (CU * D) * ((2 + CU) * Ω ^ 2) := add_le_add h2 h3
    _ = _ := by ring

end Auxiliary2977.VolumeMarkedFrequencyChange

open Auxiliary2977.VolumeMarkedFrequencyChange

end Z6
