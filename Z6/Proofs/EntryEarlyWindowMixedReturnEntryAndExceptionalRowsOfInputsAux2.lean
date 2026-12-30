module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.EntryEarlyWindowMixedReturnEntryAndExceptionalRowsOfInputsAux
public import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux5
import Z6.Bridge.Law
import Z6.Bridge.Critical
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux3
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux4
import Z6.Proofs.DeletedTwoPointPositiveVariationAux
import Z6.Assembly.DeletedTwoPointIntensityDerivative

/-!
# Early-window entry and exceptional rows at one time

At one intensity of the early window, from the instantiated inputs (the chart and source signs of
the early source bounds, the early late-Fourier bounds at the time and at the history scale `j^48
χ`, the early tree norm and the coarse correlation-length comparison) the eight rows other than
bulk-bulk are bounded by a constant times `j³`. `H = log (1/j)` is constant, so the propagator is
at most `exp (48/H) ≤ 2` once `H ≥ 70`.
-/

public section

open MeasureTheory Set
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2618

/-- The cross term `ξ³ a b` with `a = 2 d⁴⁸ Q₀ ξ₀^(-3/2)`, `b = Q₁ ξ^(-3/2)`. -/
theorem cross_term {ξ ξ₀ d Q₀ Q₁ : ℝ} (hξ : 0 < ξ) (hξ₀ : 0 < ξ₀) (hd : 0 < d)
    (hQ₀ : 0 ≤ Q₀) (hQ₁ : 0 ≤ Q₁) (hr : ξ ^ 2 * d ^ (48 : ℝ) / 2 ≤ ξ₀ ^ 2) :
    ξ ^ (3 : ℝ) * ((2 * d ^ (48 : ℝ) * Q₀ / ξ₀ ^ (3 / 2 : ℝ)) * (Q₁ / ξ ^ (3 / 2 : ℝ))) ≤
      2 ^ (7 / 4 : ℝ) * Q₀ * Q₁ * d ^ (12 : ℝ) := by
  have hlow : ξ ^ (3 / 2 : ℝ) * d ^ (36 : ℝ) / 2 ^ (3 / 4 : ℝ) ≤ ξ₀ ^ (3 / 2 : ℝ) := by
    have h1 := Real.rpow_le_rpow (by positivity) hr (by norm_num : (0 : ℝ) ≤ 3 / 4)
    have e1 : (ξ₀ ^ 2) ^ (3 / 4 : ℝ) = ξ₀ ^ (3 / 2 : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hξ₀.le]; norm_num
    have e2 : (ξ ^ 2 * d ^ (48 : ℝ) / 2) ^ (3 / 4 : ℝ) =
        ξ ^ (3 / 2 : ℝ) * d ^ (36 : ℝ) / 2 ^ (3 / 4 : ℝ) := by
      rw [Real.div_rpow (by positivity) (by norm_num), Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_natCast, ← Real.rpow_mul hξ.le, ← Real.rpow_mul hd.le]
      norm_num
    rw [e1, e2] at h1
    exact h1
  have hx32 : 0 < ξ ^ (3 / 2 : ℝ) := by positivity
  have hx3 : ξ ^ (3 : ℝ) = ξ ^ (3 / 2 : ℝ) * ξ ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hξ]; norm_num
  have hd36 : 0 < d ^ (36 : ℝ) := by positivity
  have h2 : (0 : ℝ) < 2 ^ (3 / 4 : ℝ) := by positivity
  have hpos : 0 < ξ ^ (3 / 2 : ℝ) * d ^ (36 : ℝ) / 2 ^ (3 / 4 : ℝ) := by positivity
  have hd48 : d ^ (48 : ℝ) = d ^ (36 : ℝ) * d ^ (12 : ℝ) := by
    rw [← Real.rpow_add hd]; norm_num
  have h74 : (2 : ℝ) ^ (7 / 4 : ℝ) = 2 * 2 ^ (3 / 4 : ℝ) := by
    rw [show (7 / 4 : ℝ) = 1 + 3 / 4 by norm_num, Real.rpow_add (by norm_num), Real.rpow_one]
  calc ξ ^ (3 : ℝ) * ((2 * d ^ (48 : ℝ) * Q₀ / ξ₀ ^ (3 / 2 : ℝ)) * (Q₁ / ξ ^ (3 / 2 : ℝ)))
      = 2 * d ^ (48 : ℝ) * Q₀ * Q₁ * ξ ^ (3 / 2 : ℝ) / ξ₀ ^ (3 / 2 : ℝ) := by
        rw [hx3]; field_simp
    _ ≤ 2 * d ^ (48 : ℝ) * Q₀ * Q₁ * ξ ^ (3 / 2 : ℝ) /
          (ξ ^ (3 / 2 : ℝ) * d ^ (36 : ℝ) / 2 ^ (3 / 4 : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) hpos hlow
    _ = 2 ^ (7 / 4 : ℝ) * Q₀ * Q₁ * d ^ (12 : ℝ) := by
        rw [hd48, h74]; field_simp

/-- Moving the scale factor `ξ³` into the three terms. -/
theorem scale_id43 {ξ a b e : ℝ} (hξ : 0 < ξ) (he : 0 ≤ e) :
    ξ ^ (3 : ℝ) * (3 * (a * b) + 2 * e + 3 * (e ^ (1 / 2 : ℝ) * b)) =
      3 * (ξ ^ (3 : ℝ) * (a * b)) + 2 * (ξ ^ (3 : ℝ) * e) +
        3 * ((ξ ^ (3 : ℝ) * e) ^ (1 / 2 : ℝ) * (ξ ^ (3 / 2 : ℝ) * b)) := by
  rw [Real.mul_rpow (by positivity) he, ← Real.rpow_mul hξ.le]
  have hx3 : ξ ^ (3 : ℝ) = ξ ^ ((3 : ℝ) * (1 / 2)) * ξ ^ (3 / 2 : ℝ) := by
    rw [← Real.rpow_add hξ]; norm_num
  rw [hx3]
  ring

/-- The weak-norm constant on `(0, 1]`. -/
theorem weakConst_le {CW d : ℝ} (hCW : 0 ≤ CW) (hd : 0 < d) (hd1 : d ≤ 1) :
    (4 / 3 * (3 + 6 * ((CW * (1 + Real.log (1 / d) ^ 4)) ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ))) ^
        (3 / 4 : ℝ) ≤
      (4 + 8 * (2 * CW) ^ (1 / 2 : ℝ)) ^ (3 / 4 : ℝ) * d ^ (-(3 / 2) : ℝ) := by
  have hX := Auxiliary2525.one_add_log_pow_le hd hd1
  have hX0 : 0 ≤ 1 + Real.log (1 / d) ^ 4 := by positivity
  have e1 : ((CW * (1 + Real.log (1 / d) ^ 4)) ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ) =
      (CW * (1 + Real.log (1 / d) ^ 4)) ^ (1 / 2 : ℝ) := by
    rw [← Real.rpow_mul (by positivity)]; norm_num
  have hdm2 : 1 ≤ d ^ (-2 : ℝ) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by norm_num)
  have h2 : (CW * (1 + Real.log (1 / d) ^ 4)) ^ (1 / 2 : ℝ) ≤ (2 * CW) ^ (1 / 2 : ℝ) * d ^ (-2 : ℝ) := by
    calc (CW * (1 + Real.log (1 / d) ^ 4)) ^ (1 / 2 : ℝ)
        ≤ (CW * (2 * d ^ (-4 : ℝ))) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow (by positivity) (mul_le_mul_of_nonneg_left hX hCW) (by norm_num)
      _ = (2 * CW) ^ (1 / 2 : ℝ) * d ^ (-2 : ℝ) := by
          rw [show CW * (2 * d ^ (-4 : ℝ)) = (2 * CW) * d ^ (-4 : ℝ) by ring,
            Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd.le]
          norm_num
  have h3 : 4 / 3 * (3 + 6 * ((CW * (1 + Real.log (1 / d) ^ 4)) ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ)) ≤
      (4 + 8 * (2 * CW) ^ (1 / 2 : ℝ)) * d ^ (-2 : ℝ) := by
    rw [e1]
    have h0 : 0 ≤ (2 * CW) ^ (1 / 2 : ℝ) := by positivity
    nlinarith
  calc (4 / 3 * (3 + 6 * ((CW * (1 + Real.log (1 / d) ^ 4)) ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ))) ^
        (3 / 4 : ℝ)
      ≤ ((4 + 8 * (2 * CW) ^ (1 / 2 : ℝ)) * d ^ (-2 : ℝ)) ^ (3 / 4 : ℝ) :=
        Real.rpow_le_rpow (by positivity) h3 (by norm_num)
    _ = (4 + 8 * (2 * CW) ^ (1 / 2 : ℝ)) ^ (3 / 4 : ℝ) * d ^ (-(3 / 2) : ℝ) := by
        rw [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hd.le]
        norm_num

/-- The final count of powers of `j`. -/
theorem final43 {d CT Cφ KW Ke Φ2 A Q₁ eh : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hCT : 0 ≤ CT)
    (hCφ : 0 ≤ Cφ) (hKW : 0 ≤ KW) (hKe : 0 ≤ Ke)
    (hΦ : Φ2 ≤ Cφ * d ^ (-2 : ℝ)) (hA0 : 0 ≤ A) (hA : A ≤ 2 ^ (7 / 4 : ℝ) * KW ^ 2 * d ^ (9 : ℝ))
    (hQ0 : 0 ≤ Q₁) (hQ : Q₁ ≤ KW * d ^ (-(3 / 2) : ℝ)) (heh0 : 0 ≤ eh)
    (heh : eh ≤ Ke * d ^ (28 : ℝ)) :
    CT * Φ2 * (3 * A + 2 * eh + 3 * (eh ^ (1 / 2 : ℝ) * Q₁)) ≤
      CT * Cφ * (3 * 2 ^ (7 / 4 : ℝ) * KW ^ 2 + 2 * Ke + 3 * (Ke ^ (1 / 2 : ℝ) * KW)) * d ^ 3 := by
  have hd5 : ∀ α : ℝ, 5 ≤ α → d ^ α ≤ d ^ (5 : ℝ) := fun α hα =>
    Real.rpow_le_rpow_of_exponent_ge hd hd1 hα
  have hA5 : A ≤ 2 ^ (7 / 4 : ℝ) * KW ^ 2 * d ^ (5 : ℝ) :=
    hA.trans (mul_le_mul_of_nonneg_left (hd5 9 (by norm_num)) (by positivity))
  have heh5 : eh ≤ Ke * d ^ (5 : ℝ) :=
    heh.trans (mul_le_mul_of_nonneg_left (hd5 28 (by norm_num)) hKe)
  have hsq : eh ^ (1 / 2 : ℝ) ≤ Ke ^ (1 / 2 : ℝ) * d ^ (14 : ℝ) := by
    calc eh ^ (1 / 2 : ℝ) ≤ (Ke * d ^ (28 : ℝ)) ^ (1 / 2 : ℝ) :=
          Real.rpow_le_rpow heh0 heh (by norm_num)
      _ = Ke ^ (1 / 2 : ℝ) * d ^ (14 : ℝ) := by
          rw [Real.mul_rpow hKe (by positivity), ← Real.rpow_mul hd.le]; norm_num
  have hEQ : eh ^ (1 / 2 : ℝ) * Q₁ ≤ Ke ^ (1 / 2 : ℝ) * KW * d ^ (5 : ℝ) := by
    calc eh ^ (1 / 2 : ℝ) * Q₁ ≤ (Ke ^ (1 / 2 : ℝ) * d ^ (14 : ℝ)) * (KW * d ^ (-(3 / 2) : ℝ)) :=
          mul_le_mul hsq hQ hQ0 (by positivity)
      _ = Ke ^ (1 / 2 : ℝ) * KW * (d ^ (14 : ℝ) * d ^ (-(3 / 2) : ℝ)) := by ring
      _ = Ke ^ (1 / 2 : ℝ) * KW * d ^ ((25 / 2 : ℝ)) := by
          rw [← Real.rpow_add hd]; norm_num
      _ ≤ Ke ^ (1 / 2 : ℝ) * KW * d ^ (5 : ℝ) :=
          mul_le_mul_of_nonneg_left (hd5 _ (by norm_num)) (by positivity)
  set S := 3 * 2 ^ (7 / 4 : ℝ) * KW ^ 2 + 2 * Ke + 3 * (Ke ^ (1 / 2 : ℝ) * KW) with hS
  have hin : 3 * A + 2 * eh + 3 * (eh ^ (1 / 2 : ℝ) * Q₁) ≤ S * d ^ (5 : ℝ) := by
    rw [hS]; nlinarith
  have hin0 : 0 ≤ 3 * A + 2 * eh + 3 * (eh ^ (1 / 2 : ℝ) * Q₁) := by positivity
  calc CT * Φ2 * (3 * A + 2 * eh + 3 * (eh ^ (1 / 2 : ℝ) * Q₁))
      ≤ CT * (Cφ * d ^ (-2 : ℝ)) * (S * d ^ (5 : ℝ)) := by
        gcongr
    _ = CT * Cφ * S * (d ^ (-2 : ℝ) * d ^ (5 : ℝ)) := by ring
    _ = CT * Cφ * S * d ^ 3 := by
        rw [← Real.rpow_add hd]
        norm_num

/-- The clipped source is nonnegative. -/
theorem clip_source_nonneg {σ τ c s : ℝ} (hσ : 0 ≤ σ) (hτ : 0 ≤ τ) (hs : 0 < s) :
    0 ≤ σ - (if τ = 0 then 0 else min c (s * σ / τ)) * τ / s := by
  split_ifs with h
  · simpa using hσ
  · have hτ' : 0 < τ := lt_of_le_of_ne hτ (Ne.symm h)
    have h1 : min c (s * σ / τ) * τ / s ≤ s * σ / τ * τ / s := by
      gcongr
      exact min_le_right _ _
    have h2 : s * σ / τ * τ / s = σ := by field_simp
    linarith

/-- The entry kernel at the history scale, rescaled to its own susceptibility. -/
theorem two_div_eq {t : ℝ≥0∞} (ht : t ≠ ⊤) {χ w : ℝ} (hχ : 0 < χ) (hw : 0 < w) :
    2 * t / ENNReal.ofReal χ = ENNReal.ofReal (2 * w) * (t / ENNReal.ofReal (w * χ)) := by
  rw [← ENNReal.ofReal_toReal ht, ← ENNReal.ofReal_div_of_pos (mul_pos hw hχ),
    ← ENNReal.ofReal_mul (by positivity),
    show (2 : ℝ≥0∞) * ENNReal.ofReal t.toReal = ENNReal.ofReal (2 * t.toReal) by
      rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat],
    ← ENNReal.ofReal_div_of_pos hχ]
  congr 1
  field_simp

/-- The rows at one time of the early window. -/
theorem early_rows {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {P cSrc Cerr CT C4 CW C : ℝ} (hP : 100 ≤ P) (hcSrc : 0 < cSrc) (hCerr : 0 < Cerr)
    (hCT : 0 < CT) (hC4 : 0 < C4) (hCW : 0 < CW)
    (hd1 : entryJ L ≤ 1) (hH : 70 ≤ Real.log (1 / entryJ L))
    (hC : CT * (2 * C4) ^ (1 / 2 : ℝ) *
      (3 * 2 ^ (7 / 4 : ℝ) * ((4 + 8 * (2 * CW) ^ (1 / 2 : ℝ)) ^ (3 / 4 : ℝ)) ^ 2 +
        2 * (2 * Cerr * 2 ^ P * 2 ^ (3 / 2 : ℝ)) +
        3 * ((2 * Cerr * 2 ^ P * 2 ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
          (4 + 8 * (2 * CW) ^ (1 / 2 : ℝ)) ^ (3 / 4 : ℝ))) ≤ C)
    (hξ : 0 < corrLength L β)
    (hxi : ∀ b : ℝ≥0, b ≤ β → entryJ L ^ (48 : ℝ) * chiReal L β ≤ chiReal L b →
      chiReal L b ≤ chiReal L β →
      xiSqReal L β * (chiReal L b / chiReal L β) / 2 ≤ xiSqReal L b)
    (hweak : ∀ b : ℝ≥0, b ≤ β → entryJ L ^ (48 : ℝ) * chiReal L β ≤ chiReal L b →
      chiReal L b ≤ chiReal L β →
      (latticeWeakNorm L b (3 / 2)
        (fun x => ∑' y, interaction L y * normalizedTwoPoint L b (x - y))) ^ 3 ≤
        ENNReal.ofReal (CW * (1 + (Real.log (1 / entryJ L)) ^ 4)))
    (htree : ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
          (ENNReal.ofReal 100000) (rootedLaw L β) ≤
        ENNReal.ofReal (CT * chiReal L β ^ 2 / corrLength L β ^ 6) *
          (eLpNorm (phi L β) (ENNReal.ofReal 4) (nuMeasure L β)) ^ 2 *
            scaledNorm L β (ENNReal.ofReal (4 / 2)) (fun x => (g x).toReal))
    (hLFi : Integrable (fun θ => phi L β θ ^ (4 : ℝ)) (nuMeasure L β))
    (hLF : (∫ θ, phi L β θ ^ (4 : ℝ) ∂nuMeasure L β) ≤
      C4 * (1 + (Real.log (1 / entryJ L)) ^ 4))
    (B : ℝ → ℝ≥0) (hBχ : B (chiReal L β) = β)
    (hBc : ContinuousOn B (Set.Icc (entryJ L ^ (48 : ℝ) * chiReal L β) (chiReal L β)))
    (hBw : ∀ y ∈ Set.Icc (entryJ L ^ (48 : ℝ) * chiReal L β) (chiReal L β),
      B y ≤ β ∧ chiReal L (B y) = y ∧ 0 < B y)
    (hσ : ∀ (A : Finset (Fin 6 → ℤ)) x y,
      ∀ s ∈ Set.Icc (entryJ L ^ (48 : ℝ) * chiReal L β) (chiReal L β),
      0 ≤ sigmaOff L (B s) A x y) :
    let χ := chiReal L β
    let d := entryJ L
    let k : ℝ := 48
    let m : ℕ := 100000
    let x₀ := d ^ k * χ
    ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
    let H := Real.log (1 / d)
    let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      (twoPointOff L (atχ s) A x y).toReal
    let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      if τ s A x y = 0 then 0 else min ((H ^ 2)⁻¹)
        (s * sigmaOff L (atχ s) A x y / τ s A x y)
    let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
    let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      Real.exp (∫ r in s..χ, coeff r A x y / r)
    ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
      (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
      (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
        source s A x y ≤ cSrc * H ^ 4 * markedKernel L (atχ s) (y-x) + err s A x y) →
      (∀ s ∈ Set.Icc x₀ χ, ∀ A x, scaledNorm L (atχ s) 2 (err s A x) ≤
        ENNReal.ofReal (Cerr * d ^ P)) →
      let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
        if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
        else ∫⁻ s in Set.Icc x₀ χ,
          let g := cSrc * H ^ 4 * markedKernel L (atχ s) (y-x)
          let e := err s A x y
          ENNReal.ofReal (factor s A x y * source s A x y *
            (if i = 1 then g else e) / ((g+e) * χ))
      let tested (i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
        sourceRowRate L β (arm i)
          (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm j ∅ 0 (z-x)) p.1 p.2
      (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else
        (∫⁻ p, (tested i j p) ^ m ∂rootedLaw L β) ^ (1/(m : ℝ))) ≤
          ENNReal.ofReal (C * d ^ 3) := by
  intro χ d k m x₀ atχ hatχ H τ coeff source factor err hmeas herr herrN arm tested
  have hχ : 0 < χ := Auxiliary2525.chiReal_pos' hβ
  have hd : 0 < d := entryJ_pos hL
  have hH0 : 0 < H := lt_of_lt_of_le (by norm_num) hH
  have hdk : 0 < d ^ k := by positivity
  have hdk1 : d ^ k ≤ 1 := Real.rpow_le_one hd.le hd1 (by norm_num)
  have hx₀ : 0 < x₀ := mul_pos hdk hχ
  have hx₀χ : x₀ ≤ χ := mul_le_of_le_one_left hχ.le hdk1
  have hmem0 : x₀ ∈ Set.Icc x₀ χ := ⟨le_rfl, hx₀χ⟩
  have hAB : ∀ s ∈ Set.Icc x₀ χ, atχ s = B s := by
    intro s hs
    refine Auxiliary2525.chiReal_inj hL (lt_of_le_of_lt (by exact_mod_cast (hatχ s hs).1) hβ)
      (lt_of_le_of_lt (by exact_mod_cast (hBw s hs).1) hβ) ?_
    rw [(hatχ s hs).2, (hBw s hs).2.1]
  have hcrit : ∀ s ∈ Set.Icc x₀ χ, ((atχ s : ℝ≥0) : ℝ≥0∞) < criticalIntensity L :=
    fun s hs => lt_of_le_of_lt (by exact_mod_cast (hatχ s hs).1) hβ
  -- correlation lengths on the window
  have hxis : ∀ s ∈ Set.Icc x₀ χ,
      corrLength L β ^ 2 * d ^ (48 : ℝ) / 2 ≤ corrLength L (atχ s) ^ 2 := by
    intro s hs
    have h1 := hxi (atχ s) (hatχ s hs).1 (by rw [(hatχ s hs).2]; exact hs.1)
      (by rw [(hatχ s hs).2]; exact hs.2)
    rw [(hatχ s hs).2] at h1
    have hsχ : d ^ (48 : ℝ) ≤ s / χ := by rw [le_div_iff₀ hχ]; exact hs.1
    rw [corrLength_sq, corrLength_sq]
    have := mul_le_mul_of_nonneg_left hsχ (xiSqReal_nonneg L β)
    linarith
  have hξs : ∀ s ∈ Set.Icc x₀ χ, 0 < corrLength L (atχ s) := by
    intro s hs
    have h1 : 0 < corrLength L (atχ s) ^ 2 := lt_of_lt_of_le (by positivity) (hxis s hs)
    rcases (corrLength_nonneg L (atχ s)).eq_or_lt with h | h
    · rw [← h] at h1; simp at h1
    · exact h
  -- the cross-scale bound of the error
  set Bs := Cerr * (2 * d) ^ P / (corrLength L β ^ 2 * d ^ (48 : ℝ) / 2) ^ (3 / 2 : ℝ)
    with hBsdef
  have hBs0 : 0 ≤ Bs := by positivity
  have hcross : ∀ s ∈ Set.Icc x₀ χ, ∀ A x,
      (∑' y, ENNReal.ofReal (err s A x y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal Bs := by
    intro s hs A x
    have hl2 := Auxiliary2525.l2_of_scaled (hξs s hs) (err s A x) (fun y => (herr s hs A x y).1)
      (herrN s hs A x)
    refine hl2.trans (ENNReal.ofReal_le_ofReal ?_)
    exact Auxiliary2525.cross_scale_real hd (by linarith) (hξs s hs) hξ (by positivity) hd hCerr.le
      (by linarith) (hxis s hs)
  have nE : ∀ A x, (∑' y, (∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (2 * err s A x y / χ)) ^
      (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (2 * Bs) := fun A x =>
    Auxiliary2525.errE_bound hχ hx₀.le hx₀χ hBs0 (fun s y => err s A x y) (fun y => hmeas A x y)
      (fun s hs => hcross s hs A x)
  -- variation of constants on the chart
  have hBlt : ∀ y ∈ Set.Icc x₀ χ, (B y : ℝ≥0∞) < criticalIntensity L :=
    fun y hy => lt_of_le_of_lt (by exact_mod_cast (hBw y hy).1) hβ
  have hder := fun (γ : ℝ≥0) (h0 : 0 < γ) (hl : (γ : ℝ≥0∞) < criticalIntensity L)
      (U : Finset (Fin 6 → ℤ)) (u v : Fin 6 → ℤ) =>
    (deleted_two_point_intensity_derivative hL h0 hl U u v).1
  have hlogr : Real.log (χ / x₀) = 48 * H := by
    have e1 : χ / x₀ = (1 / d) ^ (48 : ℝ) := by
      rw [Real.div_rpow zero_le_one hd.le, Real.one_rpow]
      show χ / (d ^ (48 : ℝ) * χ) = 1 / d ^ (48 : ℝ)
      field_simp
    rw [e1, Real.log_rpow (by positivity)]
  have hE2 : Real.exp ((H ^ 2)⁻¹ * Real.log (χ / x₀)) ≤ 2 := by
    rw [hlogr]
    have h1 : (H ^ 2)⁻¹ * (48 * H) = 48 / H := by field_simp
    rw [h1]
    calc Real.exp (48 / H) ≤ Real.exp (Real.log 2) := by
          refine Real.exp_le_exp.mpr ?_
          have := Real.log_two_gt_d9
          rw [div_le_iff₀ hH0]
          nlinarith
      _ = 2 := Real.exp_log (by norm_num)
  set E : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → ℝ := fun A x y s =>
    Real.exp (∫ z in s..χ, (if (twoPointOff L (B z) A x y).toReal = 0 then 0 else
      min ((H ^ 2)⁻¹) (z * sigmaOff L (B z) A x y / (twoPointOff L (B z) A x y).toReal)) / z)
    with hEdef
  set b : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → ℝ := fun A x y s =>
    sigmaOff L (B s) A x y - (if (twoPointOff L (B s) A x y).toReal = 0 then 0 else
      min ((H ^ 2)⁻¹) (s * sigmaOff L (B s) A x y / (twoPointOff L (B s) A x y).toReal)) *
        (twoPointOff L (B s) A x y).toReal / s with hbdef
  have hduh : ∀ (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ),
      IntervalIntegrable (fun s => E A x y s * b A x y s) volume x₀ χ ∧
      (twoPointOff L (B χ) A x y).toReal =
        E A x y x₀ * (twoPointOff L (B x₀) A x y).toReal + ∫ s in x₀..χ, E A x y s * b A x y s ∧
      ∀ s ∈ Set.Icc x₀ χ, 1 ≤ E A x y s ∧
        E A x y s ≤ Real.exp ((H ^ 2)⁻¹ * Real.log (χ / x₀)) := by
    intro A x y
    have key := Auxiliary2433.duhamel (k := (H ^ 2)⁻¹) hx₀ hx₀χ
      (g := fun s => (twoPointOff L (B s) A x y).toReal)
      (s := fun s => sigmaOff L (B s) A x y) (h := fun _ => H)
      (Auxiliary2433.comp_continuousOn hder hBc (fun s hs => (hBw s hs).2.2) hBlt A x y)
      (fun s hs => Auxiliary2433.comp_hasDerivAt hL hder (Icc_mem_nhds hs.1 hs.2) hBc
        (fun z hz => (hBw z hz).2.1) ((hBw s (Ioo_subset_Icc_self hs)).2.2)
        (hBlt s (Ioo_subset_Icc_self hs)) A x y)
      (fun s hs => hσ A x y s hs) (fun _ _ => ENNReal.toReal_nonneg)
      aemeasurable_const (fun _ _ => le_rfl)
    obtain ⟨-, hint, hd', hE⟩ := key
    exact ⟨hint, hd', hE⟩
  have hfac : ∀ A x y, ∀ s ∈ Set.Icc x₀ χ, factor s A x y = E A x y s := by
    intro A x y s hs
    show Real.exp _ = Real.exp _
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr' : r ∈ Set.Icc x₀ χ := by
      rw [Set.uIcc_of_le hs.2] at hr
      exact ⟨hs.1.trans hr.1, hr.2⟩
    simp only [coeff, τ, hAB r hr']
  have hsrc : ∀ A x y, ∀ s ∈ Set.Icc x₀ χ, source s A x y = b A x y s := by
    intro A x y s hs
    simp only [source, coeff, τ, hbdef, hAB s hs]
  have hbnn : ∀ A x y, ∀ s ∈ Set.Icc x₀ χ, 0 ≤ b A x y s := fun A x y s hs =>
    clip_source_nonneg (hσ A x y s hs) ENNReal.toReal_nonneg (hx₀.trans_le hs.1)
  have hdecβ : ∀ A x y, (twoPointOff L β A x y).toReal =
      E A x y x₀ * (twoPointOff L (atχ x₀) A x y).toReal +
        ∫ s in x₀..χ, E A x y s * b A x y s := by
    intro A x y
    have h := (hduh A x y).2.1
    rw [hBχ] at h
    rw [hAB x₀ hmem0]
    exact h
  have hmk : ∀ (s : ℝ) (x y : Fin 6 → ℤ),
      0 ≤ cSrc * H ^ 4 * markedKernel L (atχ s) (y - x) := by
    intro s x y
    refine mul_nonneg (by positivity) ?_
    unfold markedKernel
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hab := fun (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) =>
    Auxiliary2525.arm_bounds (L := L) (β := β) (b₀ := atχ x₀) hχ hx₀χ A x y
    (E A x y) (b A x y) (fun s => factor s A x y) (fun s => source s A x y)
    (fun s => cSrc * H ^ 4 * markedKernel L (atχ s) (y - x)) (fun s => err s A x y)
    (hduh A x y).1 (hdecβ A x y)
    (fun s hs => ⟨((hduh A x y).2.2 s hs).1, ((hduh A x y).2.2 s hs).2.trans hE2⟩)
    (hbnn A x y) (hfac A x y) (hsrc A x y)
    (fun s _ => hmk s x y) (fun s hs => (herr s hs A x y).1) (fun s hs => (herr s hs A x y).2)
  -- the kernels
  set K₁ : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => twoPoint L β z / ENNReal.ofReal χ with hK₁
  set K₀ : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (2 * d ^ (48 : ℝ)) *
    (twoPoint L (atχ x₀) z / ENNReal.ofReal (chiReal L (atχ x₀))) with hK₀
  have hcx₀ : chiReal L (atχ x₀) = d ^ (48 : ℝ) * χ := (hatχ x₀ hmem0).2
  have h0 : ∀ A x y, arm 0 A x y ≤ K₀ (y - x) := by
    intro A x y
    refine (hab A x y).1.trans ((min_le_left _ _).trans (le_of_eq ?_))
    rw [hK₀]
    dsimp only
    rw [hcx₀]
    exact two_div_eq (w := d ^ (48 : ℝ)) (twoPoint_ne_top L _ _) hχ (by positivity)
  have h1 : ∀ i A x y, arm i A x y ≤ K₁ (y - x) := by
    intro i A x y
    fin_cases i
    · exact (hab A x y).1.trans (min_le_right _ _)
    · exact (hab A x y).2.1
    · exact (hab A x y).2.2.1
  have h2 : ∀ A x y, arm 2 A x y ≤
      (fun A x y => ∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (2 * err s A x y / χ)) A x y :=
    fun A x y => (hab A x y).2.2.2
  have n1K1 : ∑' z, K₁ z ≤ 1 := by
    show ∑' z, twoPoint L β z / ENNReal.ofReal χ ≤ 1
    rw [Auxiliary2525.tsum_twoPoint_div hβ hχ, div_self hχ.ne', ENNReal.ofReal_one]
  -- the `L^(4/3)` norms of the smoothed kernels
  set N₁ := (CW * (1 + Real.log (1 / d) ^ 4)) ^ (1 / 3 : ℝ) with hN₁
  set Q := (4 / 3 * (3 + 6 * N₁ ^ (3 / 2 : ℝ))) ^ (3 / 4 : ℝ) with hQ
  set KW := (4 + 8 * (2 * CW) ^ (1 / 2 : ℝ)) ^ (3 / 4 : ℝ) with hKW
  have hQ0 : 0 ≤ Q := by positivity
  have hQle : Q ≤ KW * d ^ (-(3 / 2) : ℝ) := weakConst_le hCW.le hd hd1
  have hweak' : ∀ b : ℝ≥0, b ≤ β → d ^ (48 : ℝ) * χ ≤ chiReal L b → chiReal L b ≤ χ →
      latticeWeakNorm L b (3 / 2)
        (fun x => ∑' y, interaction L y * normalizedTwoPoint L b (x - y)) ≤ ENNReal.ofReal N₁ :=
    fun b h1 h2 h3 => Auxiliary2525.le_of_pow_three_le (by positivity) (hweak b h1 h2 h3)
  have nc1 : (∑' z, Auxiliary2525.colTest L K₁ z ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) ≤
      ENNReal.ofReal (Q / corrLength L β ^ (3 / 2 : ℝ)) :=
    colTest_norm43 hL hβ hξ (by positivity) (hweak' β le_rfl hx₀χ le_rfl)
  have hb0crit := hcrit x₀ hmem0
  have hξ0 := hξs x₀ hmem0
  have nc0' := colTest_norm43 hL hb0crit hξ0 (by positivity)
    (hweak' (atχ x₀) (hatχ x₀ hmem0).1 (le_of_eq hcx₀.symm) (by rw [hcx₀]; exact hx₀χ))
  have hcolK0 : ∀ z, Auxiliary2525.colTest L K₀ z = ENNReal.ofReal (2 * d ^ (48 : ℝ)) *
      Auxiliary2525.colTest L (fun z => twoPoint L (atχ x₀) z / ENNReal.ofReal (chiReal L (atχ x₀))) z := by
    intro z
    simp only [Auxiliary2525.colTest_apply, hK₀]
    rw [← ENNReal.tsum_mul_left]
    exact tsum_congr fun x => by ring
  have nc0 : (∑' z, Auxiliary2525.colTest L K₀ z ^ (4 / 3 : ℝ)) ^ (1 / (4 / 3) : ℝ) ≤
      ENNReal.ofReal (2 * d ^ (48 : ℝ) * Q / corrLength L (atχ x₀) ^ (3 / 2 : ℝ)) := by
    simp_rw [hcolK0, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4 / 3)]
    rw [ENNReal.tsum_mul_left, ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul,
      show (4 / 3 : ℝ) * (1 / (4 / 3)) = 1 by norm_num, ENNReal.rpow_one, mul_div_assoc,
      ENNReal.ofReal_mul (by positivity : (0 : ℝ) ≤ 2 * d ^ (48 : ℝ))]
    exact mul_le_mul' le_rfl nc0'
  -- the tree norm
  set Φ := (C4 * (2 * d ^ (-4 : ℝ))) ^ (1 / 4 : ℝ) with hΦdef
  have hphi : eLpNorm (phi L β) (ENNReal.ofReal 4) (nuMeasure L β) ≤ ENNReal.ofReal Φ :=
    Auxiliary2525.eLpNorm_phi_four_le hβ hLFi
      (hLF.trans (mul_le_mul_of_nonneg_left (Auxiliary2525.one_add_log_pow_le hd hd1) hC4.le))
  have tree : ∀ G : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, G x < ⊤) →
      ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 *
        (∫⁻ p, testedSum G p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
      ENNReal.ofReal (CT * Φ ^ 2 * corrLength L β ^ (3 : ℝ)) *
        (∑' z, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro G hG
    have hT' := htree G hG
    exact Auxiliary2525.tree_to_square hβ hξ (m := 100000) (by norm_num) hCT.le (by positivity) hphi G
      (by rw [Nat.cast_ofNat]; exact hT')
  have hκ : ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top
      (pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_susceptibility L β))))
  have main := rows_sum43 (L := L) (β := β) (m := 100000) (by norm_num) hκ
    (cT := CT * Φ ^ 2 * corrLength L β ^ (3 : ℝ)) (by positivity) (by positivity)
    (by positivity : (0 : ℝ) ≤ Q / corrLength L β ^ (3 / 2 : ℝ))
    (by positivity : (0 : ℝ) ≤ 2 * Bs) rfl tree (Auxiliary2525.tsum_ofReal_interaction_le hL) arm K₀ K₁ _
    h0 h1 h2 n1K1 nc0 nc1 nE
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  -- the real count
  set ξ := corrLength L β with hξdef
  set ξ₀ := corrLength L (atχ x₀) with hξ₀def
  have hA := cross_term hξ hξ0 hd hQ0 hQ0 (hxis x₀ hmem0)
  have hQQ : Q * Q * d ^ (12 : ℝ) ≤ KW ^ 2 * d ^ (9 : ℝ) := by
    have hKW0 : 0 ≤ KW := by positivity
    calc Q * Q * d ^ (12 : ℝ) ≤ (KW * d ^ (-(3 / 2) : ℝ)) * (KW * d ^ (-(3 / 2) : ℝ)) *
          d ^ (12 : ℝ) := by gcongr
      _ = KW ^ 2 * (d ^ (-(3 / 2) : ℝ) * d ^ (-(3 / 2) : ℝ) * d ^ (12 : ℝ)) := by ring
      _ = KW ^ 2 * d ^ (9 : ℝ) := by
          rw [← Real.rpow_add hd, ← Real.rpow_add hd]; norm_num
  have hA' : ξ ^ (3 : ℝ) * ((2 * d ^ (48 : ℝ) * Q / ξ₀ ^ (3 / 2 : ℝ)) *
      (Q / ξ ^ (3 / 2 : ℝ))) ≤ 2 ^ (7 / 4 : ℝ) * KW ^ 2 * d ^ (9 : ℝ) := by
    refine hA.trans ?_
    calc 2 ^ (7 / 4 : ℝ) * Q * Q * d ^ (12 : ℝ) = 2 ^ (7 / 4 : ℝ) * (Q * Q * d ^ (12 : ℝ)) := by
          ring
      _ ≤ 2 ^ (7 / 4 : ℝ) * (KW ^ 2 * d ^ (9 : ℝ)) := by gcongr
      _ = _ := by ring
  have heh := Auxiliary2525.eh_le hCerr.le hd hd1 hξ hP
  have hξQ : ξ ^ (3 / 2 : ℝ) * (Q / ξ ^ (3 / 2 : ℝ)) = Q := by
    have : 0 < ξ ^ (3 / 2 : ℝ) := by positivity
    field_simp
  have hfin := final43 (CT := CT) (Cφ := (2 * C4) ^ (1 / 2 : ℝ)) (KW := KW)
    (Ke := 2 * Cerr * 2 ^ P * 2 ^ (3 / 2 : ℝ)) (Φ2 := Φ ^ 2) hd hd1 hCT.le (by positivity)
    (by positivity) (by positivity) (le_of_eq (Auxiliary2525.phi2_eq hC4.le hd)) (by positivity) hA'
    hQ0 hQle (by positivity) heh
  calc CT * Φ ^ 2 * ξ ^ (3 : ℝ) * (3 * ((2 * d ^ (48 : ℝ) * Q / ξ₀ ^ (3 / 2 : ℝ)) *
        (Q / ξ ^ (3 / 2 : ℝ))) + 2 * (2 * Bs) +
        3 * ((2 * Bs) ^ (1 / 2 : ℝ) * (Q / ξ ^ (3 / 2 : ℝ))))
      = CT * Φ ^ 2 * (ξ ^ (3 : ℝ) * (3 * ((2 * d ^ (48 : ℝ) * Q / ξ₀ ^ (3 / 2 : ℝ)) *
        (Q / ξ ^ (3 / 2 : ℝ))) + 2 * (2 * Bs) +
        3 * ((2 * Bs) ^ (1 / 2 : ℝ) * (Q / ξ ^ (3 / 2 : ℝ))))) := by ring
    _ = CT * Φ ^ 2 * (3 * (ξ ^ (3 : ℝ) * ((2 * d ^ (48 : ℝ) * Q / ξ₀ ^ (3 / 2 : ℝ)) *
        (Q / ξ ^ (3 / 2 : ℝ)))) + 2 * (ξ ^ (3 : ℝ) * (2 * Bs)) +
        3 * ((ξ ^ (3 : ℝ) * (2 * Bs)) ^ (1 / 2 : ℝ) * Q)) := by
        rw [scale_id43 hξ (by positivity), hξQ]
    _ ≤ _ := hfin
    _ ≤ C * d ^ 3 := mul_le_mul_of_nonneg_right hC (by positivity)

/-- The time margins on the early window once `R = 1 + H ≥ 32 (K + 49 + Cb)`. -/
theorem window_arith {K Cb H : ℝ} (hK : 0 ≤ K) (hCb : 0 ≤ Cb) (hH : 0 ≤ H)
    (hbig : 32 * (K + 49 + Cb) ≤ 1 + H) :
    Cb * (1 + H) ≤ (1 + H) ^ 2 / 32 - (K + 48) * H ∧ 49 * H ≤ (1 + H) ^ 2 / 32 - K * H := by
  have h1 : 0 ≤ 1 + H := by linarith
  have h2 := mul_le_mul_of_nonneg_left hbig h1
  constructor <;> nlinarith

end Auxiliary2618
end Z6
