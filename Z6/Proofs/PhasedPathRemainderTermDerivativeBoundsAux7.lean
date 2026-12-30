module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec10
import all Z6.Proofs.PhasedPathRemainderSpatialBoundsOnHistoryAux

/-!
# Scale bookkeeping for the phased path remainder terms

The Rayleigh product jet in physical frequency, and the elementary comparisons of the term budgets
with the common scale `χ^(n+3) G^(n-1) B^n` and of that scale with the cycle unit over `λ²`, using
`G ≤ 1`, `B ≥ 1/2`, `B ≤ M`, `λ ≤ c₀⁻¹` and the lower bound `G ≥ c λ^0.287` of the stopped window.
-/

public section

open Classical MeasureTheory Filter Set
open scoped NNReal ENNReal Topology BigOperators

namespace Z6.Auxiliary655

open Auxiliary2991.PhasedPathRemainderSpatialBoundsOnHistory

/-- The Rayleigh product jet with the physical-frequency Rayleigh quotient. -/
private theorem rayleigh_mul' {L m : ℕ} {β : ℝ≥0} {C B : ℝ} {k : Space} {f : Space → ℂ}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hξ : 0 < corrLength L β) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hk : ‖k‖ * corrLength L β ≤ 1)
    (hmom : twoPointMoment L β m + sigmaMoment L β m ≤ C * corrLength L β ^ m)
    (hf : Jet m (corrLength L β) k f B) :
    Jet m (corrLength L β) k (fun x => markRayleigh L β
        (fun i => ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle)) * f x)
      (amp m (1 + C) ^ (m + 1) * B) := by
  have h := rayleigh_mul hL hb hG hξ hB hC hk hmom hf
  have hfun : (fun x : Space => markRayleigh L β (F19.rescaledTorusFrequency 1 x) * f x) =
      fun x => markRayleigh L β (fun i => ((x i / (2 * Real.pi) : ℝ) : UnitAddCircle)) * f x := by
    funext x
    congr 2
    funext i
    simp [F19.rescaledTorusFrequency]
  rwa [hfun] at h

private theorem pow_le_two_mul {n : ℕ} [NeZero n] {B : ℝ} (hB : 1 / 2 ≤ B) :
    B ^ (n - 1) ≤ 2 * B ^ n := by
  have hn : n = (n - 1) + 1 := (Nat.sub_add_cancel NeZero.one_le).symm
  have h0 : 0 ≤ B ^ (n - 1) := pow_nonneg (by linarith) _
  calc
    B ^ (n - 1) ≤ B ^ (n - 1) * (2 * B) := le_mul_of_one_le_right h0 (by linarith)
    _ = 2 * B ^ ((n - 1) + 1) := by ring
    _ = _ := by rw [← hn]

private theorem chi_split {n : ℕ} [NeZero n] (χ : ℝ) (q : ℕ) :
    χ ^ (n + q) = χ ^ (n - 1) * χ ^ (q + 1) := by
  rw [← pow_add]
  congr 1
  have := NeZero.one_le (n := n)
  omega

/-- The attachment budget against the common scale. -/
private theorem attach_scale {n : ℕ} [NeZero n] {S0 d G χ B Cpa : ℝ} (hS0 : 0 ≤ S0)
    (hd : 0 ≤ d) (hG : 0 < G) (hχ : 0 < χ) (hB : 1 / 2 ≤ B) (hCpa : 0 ≤ Cpa) :
    (S0 * χ) ^ 3 * d * d ^ 2 * ((G * χ) ^ (n - 1) * (Cpa * χ * B ^ (n - 1))) ≤
      (2 * S0 ^ 3 * d ^ 3 * Cpa) * (χ ^ (n + 3) * G ^ (n - 1) * B ^ n) := by
  have hK : 0 ≤ S0 ^ 3 * d ^ 3 * Cpa * χ ^ (n + 3) * G ^ (n - 1) := by positivity
  calc
    _ = S0 ^ 3 * d ^ 3 * Cpa * χ ^ (n + 3) * G ^ (n - 1) * B ^ (n - 1) := by
      rw [chi_split χ 3, mul_pow]
      ring
    _ ≤ S0 ^ 3 * d ^ 3 * Cpa * χ ^ (n + 3) * G ^ (n - 1) * (2 * B ^ n) :=
      mul_le_mul_of_nonneg_left (pow_le_two_mul hB) hK
    _ = _ := by ring

/-- The Rayleigh path budget against the common scale. -/
private theorem rayleigh_scale {n : ℕ} [NeZero n] {Ar S0 d G χ B Cpa : ℝ} (hAr : 0 ≤ Ar)
    (hG : 0 < G) (hG1 : G ≤ 1) (hχ : 0 < χ) (hB : 1 / 2 ≤ B)
    (hCpa : 0 ≤ Cpa) :
    ‖(((2 * G * χ : ℝ)) : ℂ)‖ * (Ar * ((S0 * χ) ^ 2 * d ^ 2 *
      ((G * χ) ^ (n - 1) * (Cpa * χ * B ^ (n - 1))))) ≤
      (4 * Ar * S0 ^ 2 * d ^ 2 * Cpa) * (χ ^ (n + 3) * G ^ (n - 1) * B ^ n) := by
  rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
  have hK : 0 ≤ 2 * Ar * S0 ^ 2 * d ^ 2 * Cpa * χ ^ (n + 3) := by positivity
  have hGB : G * G ^ (n - 1) * B ^ (n - 1) ≤ G ^ (n - 1) * (2 * B ^ n) := by
    calc
      G * G ^ (n - 1) * B ^ (n - 1) ≤ 1 * G ^ (n - 1) * B ^ (n - 1) := by
        gcongr
      _ ≤ G ^ (n - 1) * (2 * B ^ n) := by
        rw [one_mul]
        exact mul_le_mul_of_nonneg_left (pow_le_two_mul hB) (by positivity)
  calc
    _ = 2 * Ar * S0 ^ 2 * d ^ 2 * Cpa * χ ^ (n + 3) * (G * G ^ (n - 1) * B ^ (n - 1)) := by
      rw [chi_split χ 3, mul_pow]
      ring
    _ ≤ 2 * Ar * S0 ^ 2 * d ^ 2 * Cpa * χ ^ (n + 3) * (G ^ (n - 1) * (2 * B ^ n)) :=
      mul_le_mul_of_nonneg_left hGB hK
    _ = _ := by ring

/-- The chord budget against the common scale. -/
private theorem chord_scale {n : ℕ} [NeZero n] {G χ B Ccd : ℝ} (hG : 0 < G) (hG1 : G ≤ 1)
    (hχ : 0 < χ) (hB : 1 / 2 ≤ B) (hCcd : 0 ≤ Ccd) :
    Ccd * χ ^ (n + 3) * G ^ ((n : ℝ) - 1 / 2) * B ^ (n - 1) ≤
      (2 * Ccd) * (χ ^ (n + 3) * G ^ (n - 1) * B ^ n) := by
  have hg : G ^ ((n : ℝ) - 1 / 2) ≤ G ^ (n - 1) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hG hG1
    rw [Nat.cast_sub NeZero.one_le]
    push_cast
    linarith
  calc
    _ ≤ Ccd * χ ^ (n + 3) * G ^ (n - 1) * (2 * B ^ n) := by
      gcongr
      · exact pow_le_two_mul hB
    _ = _ := by ring

/-- The domain budget against the common scale. -/
private theorem domain_scale {n : ℕ} [NeZero n] {G χ B Ccd : ℝ} (hG : 0 < G) (hG1 : G ≤ 1)
    (hχ : 0 < χ) (hB : 0 ≤ B) (hCcd : 0 ≤ Ccd) :
    Ccd * χ ^ (n + 3) * G ^ ((n : ℝ) + 1 / 2) * B ^ n ≤
      Ccd * (χ ^ (n + 3) * G ^ (n - 1) * B ^ n) := by
  have hg : G ^ ((n : ℝ) + 1 / 2) ≤ G ^ (n - 1) := by
    rw [← Real.rpow_natCast]
    apply Real.rpow_le_rpow_of_exponent_ge hG hG1
    rw [Nat.cast_sub NeZero.one_le]
    push_cast
    linarith
  calc
    _ ≤ Ccd * χ ^ (n + 3) * G ^ (n - 1) * B ^ n := by gcongr
    _ = _ := by ring

/-- The common scale against the cycle unit over `λ²`. -/
private theorem unit_scale {n : ℕ} [NeZero n] {G χ B M lam c₀ cw : ℝ} (hG : 0 < G)
    (hχ : 0 < χ) (hB : 0 ≤ B) (hBM : B ≤ M) (hlam : 0 < lam) (hc₀ : 0 < c₀) (hcw : 0 < cw)
    (hlG : lam ≤ c₀⁻¹ * cw⁻¹ ^ 3 * G ^ 3) :
    χ ^ (n + 3) * G ^ (n - 1) * B ^ n ≤
      (|M| ^ n * c₀⁻¹ * cw⁻¹ ^ 3) * (lam * (G ^ (n + 2) * χ ^ (n + 3))) * lam ^ (-(2 : ℤ)) := by
  have hBn : B ^ n ≤ |M| ^ n := pow_le_pow_left₀ hB (hBM.trans (le_abs_self M)) n
  have hG3 : G ^ (n + 2) = G ^ (n - 1) * G ^ 3 := by
    rw [← pow_add]
    congr 1
    have := NeZero.one_le (n := n)
    omega
  have key : lam * (χ ^ (n + 3) * G ^ (n - 1) * B ^ n) ≤
      (|M| ^ n * c₀⁻¹ * cw⁻¹ ^ 3) * (G ^ (n + 2) * χ ^ (n + 3)) := by
    calc
      _ = (lam * G ^ (n - 1)) * χ ^ (n + 3) * B ^ n := by ring
      _ ≤ (c₀⁻¹ * cw⁻¹ ^ 3 * G ^ 3 * G ^ (n - 1)) * χ ^ (n + 3) * |M| ^ n := by
        gcongr
      _ = _ := by rw [hG3]; ring
  rw [zpow_neg, zpow_ofNat]
  have hl2 : 0 < lam ^ 2 := by positivity
  calc
    _ = (lam * (χ ^ (n + 3) * G ^ (n - 1) * B ^ n)) * lam * (lam ^ 2)⁻¹ := by
      field_simp
    _ ≤ ((|M| ^ n * c₀⁻¹ * cw⁻¹ ^ 3) * (G ^ (n + 2) * χ ^ (n + 3))) * lam * (lam ^ 2)⁻¹ := by
      gcongr
    _ = _ := by ring

end Z6.Auxiliary655
