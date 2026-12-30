module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Proofs.DyadicTwoSourceMajorantsAux3

/-!
# Dyadic two-source majorants: assembly of the block estimates

ana:two-source-norms
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2527

theorem num_coeff {cSrc H Λ χ : ℝ} (hc : 0 < cSrc) (hχ : 0 < χ) (hH : 0 ≤ H)
    (hHΛ : H ≤ 2 * Λ) : 2 * cSrc * H ^ 4 / χ ≤ 32 * cSrc * Λ ^ 4 / χ := by
  have h4 : H ^ 4 ≤ (2 * Λ) ^ 4 := pow_le_pow_left₀ hH hHΛ 4
  rw [div_le_div_iff_of_pos_right hχ]
  nlinarith

theorem vol_block {x₀ z : ℝ} : volume (Icc (max x₀ (z / 2)) z) ≤ ENNReal.ofReal (z / 2) := by
  rw [Real.volume_Icc]
  apply ENNReal.ofReal_le_ofReal
  have := le_max_right x₀ (z / 2)
  linarith

theorem ratio_le {χ s z : ℝ} (hχ : 0 < χ) (hz : 0 < z) (hs : z / 2 ≤ s) :
    2 * (χ / s) ≤ 4 / (z / χ) := by
  have hs0 : 0 < s := by linarith
  rw [div_div_eq_mul_div, mul_div_assoc', div_le_div_iff₀ hs0 hz]
  have : 2 * χ * z ≤ 4 * χ * s := by nlinarith
  linarith

theorem lam_rpow_neg {c₀ d lam ς : ℝ} (hc₀ : 0 < c₀) (hd : 0 < d) (hς : 0 < ς)
    (hl : c₀ ^ 2 * d ≤ lam) :
    lam ^ (-ς / 8) ≤ c₀ ^ (-ς / 4) * d ^ (-ς / 8) := by
  calc lam ^ (-ς / 8) ≤ (c₀ ^ 2 * d) ^ (-ς / 8) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hl (by linarith)
    _ = c₀ ^ (-ς / 4) * d ^ (-ς / 8) := by
        rw [Real.mul_rpow (by positivity) hd.le, ← Real.rpow_natCast, ← Real.rpow_mul hc₀.le]
        congr 2
        push_cast
        ring

theorem lam_rpow_pos {d lam : ℝ} (hd : 0 < d) (hl0 : 0 ≤ lam) (hl : lam ≤ 2 * d) :
    lam ^ (7 / 100 : ℝ) ≤ 2 * d ^ (7 / 100 : ℝ) := by
  calc lam ^ (7 / 100 : ℝ) ≤ (2 * d) ^ (7 / 100 : ℝ) := Real.rpow_le_rpow hl0 hl (by norm_num)
    _ = 2 ^ (7 / 100 : ℝ) * d ^ (7 / 100 : ℝ) := Real.mul_rpow (by norm_num) hd.le
    _ ≤ 2 * d ^ (7 / 100 : ℝ) := by
        gcongr
        calc (2 : ℝ) ^ (7 / 100 : ℝ) ≤ 2 ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
          _ = 2 := Real.rpow_one 2

theorem num5 {cSrc H Λ χ s z A0 c₀ d lam ς : ℝ} (hc : 0 < cSrc) (hχ : 0 < χ) (hz : 0 < z)
    (hs : z / 2 ≤ s) (hH : 0 ≤ H) (hHΛ : H ≤ 2 * Λ) (hA0 : 0 ≤ A0) (hc₀ : 0 < c₀) (hd : 0 < d)
    (hς : 0 < ς) (hl : c₀ ^ 2 * d ≤ lam) :
    2 * cSrc * H ^ 4 / χ * (2 * (χ / s)) ^ (2 : ℝ) * (A0 * lam ^ (-ς / 8)) ≤
      32 * cSrc * Λ ^ 4 / χ * (4 / (z / χ)) ^ (2 : ℝ) * (A0 * (c₀ ^ (-ς / 4) * d ^ (-ς / 8))) := by
  have hs0 : 0 < s := by linarith
  have hlam : 0 < lam := lt_of_lt_of_le (by positivity) hl
  exact mul_le_mul (mul_le_mul (num_coeff hc hχ hH hHΛ)
    (Real.rpow_le_rpow (by positivity) (ratio_le hχ hz hs) (by norm_num)) (by positivity)
    (by positivity)) (mul_le_mul_of_nonneg_left (lam_rpow_neg hc₀ hd hς hl) hA0)
    (by positivity) (by positivity)

theorem num5b {cSrc Λ χ z A0 A1 c₀ d ς : ℝ} (hc : 0 < cSrc) (hχ : 0 < χ) (hz : 0 < z)
    (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1) (hc₀ : 0 < c₀) (hd : 0 < d) :
    32 * cSrc * Λ ^ 4 / χ * (4 / (z / χ)) ^ (2 : ℝ) * (A0 * (c₀ ^ (-ς / 4) * d ^ (-ς / 8))) *
        (z / 2) ≤
      256 * cSrc * (1 + A0 * c₀ ^ (-ς / 4) + A1) * Λ ^ 4 * d ^ (-ς / 8) / (z / χ) := by
  have hc' : 0 < c₀ ^ (-ς / 4) := Real.rpow_pos_of_pos hc₀ _
  have hd' : 0 < d ^ (-ς / 8) := Real.rpow_pos_of_pos hd _
  have e1 : 32 * cSrc * Λ ^ 4 / χ * (4 / (z / χ)) ^ (2 : ℝ) *
      (A0 * (c₀ ^ (-ς / 4) * d ^ (-ς / 8))) * (z / 2) =
      256 * cSrc * Λ ^ 4 * (A0 * c₀ ^ (-ς / 4)) * d ^ (-ς / 8) * (χ / z) := by
    rw [Real.rpow_two]
    field_simp
    ring
  have e2 : 256 * cSrc * (1 + A0 * c₀ ^ (-ς / 4) + A1) * Λ ^ 4 * d ^ (-ς / 8) / (z / χ) =
      256 * cSrc * (1 + A0 * c₀ ^ (-ς / 4) + A1) * Λ ^ 4 * d ^ (-ς / 8) * (χ / z) := by
    field_simp
  rw [e1, e2]
  have hle : A0 * c₀ ^ (-ς / 4) ≤ 1 + A0 * c₀ ^ (-ς / 4) + A1 := by linarith
  have hP : 0 ≤ 256 * cSrc * Λ ^ 4 * d ^ (-ς / 8) * (χ / z) := by positivity
  calc 256 * cSrc * Λ ^ 4 * (A0 * c₀ ^ (-ς / 4)) * d ^ (-ς / 8) * (χ / z) =
        (A0 * c₀ ^ (-ς / 4)) * (256 * cSrc * Λ ^ 4 * d ^ (-ς / 8) * (χ / z)) := by ring
    _ ≤ (1 + A0 * c₀ ^ (-ς / 4) + A1) * (256 * cSrc * Λ ^ 4 * d ^ (-ς / 8) * (χ / z)) :=
        mul_le_mul_of_nonneg_right hle hP
    _ = _ := by ring

theorem four_div_rpow {u : ℝ} (hu : 0 < u) :
    (4 / u) ^ (3 / 2 : ℝ) = 8 / (u * Real.sqrt u) := by
  have h4u : 0 < 4 / u := by positivity
  rw [show (3 / 2 : ℝ) = 1 + 1 / 2 by norm_num, Real.rpow_add h4u, Real.rpow_one,
    ← Real.sqrt_eq_rpow, Real.sqrt_div' 4 hu.le]
  have : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]
  have := Real.sqrt_pos.mpr hu
  field_simp
  ring

theorem num6 {cSrc H Λ χ s z A1 d lam : ℝ} (hc : 0 < cSrc) (hχ : 0 < χ) (hz : 0 < z)
    (hs : z / 2 ≤ s) (hH : 0 ≤ H) (hHΛ : H ≤ 2 * Λ) (hA1 : 0 ≤ A1) (hd : 0 < d)
    (hl0 : 0 ≤ lam) (hl : lam ≤ 2 * d) :
    2 * cSrc * H ^ 4 / χ * (2 * (χ / s)) ^ (3 / 2 : ℝ) * (A1 * lam ^ (7 / 100 : ℝ)) ≤
      32 * cSrc * Λ ^ 4 / χ * (4 / (z / χ)) ^ (3 / 2 : ℝ) * (A1 * (2 * d ^ (7 / 100 : ℝ))) := by
  have hs0 : 0 < s := by linarith
  exact mul_le_mul (mul_le_mul (num_coeff hc hχ hH hHΛ)
    (Real.rpow_le_rpow (by positivity) (ratio_le hχ hz hs) (by norm_num)) (by positivity)
    (by positivity)) (mul_le_mul_of_nonneg_left (lam_rpow_pos hd hl0 hl) hA1)
    (by positivity) (by positivity)

theorem num6b {cSrc Λ χ z A0 A1 c₀ d ς : ℝ} (hc : 0 < cSrc) (hχ : 0 < χ) (hz : 0 < z)
    (hA0 : 0 ≤ A0) (hc₀ : 0 < c₀) (hd : 0 < d) :
    32 * cSrc * Λ ^ 4 / χ * (4 / (z / χ)) ^ (3 / 2 : ℝ) * (A1 * (2 * d ^ (7 / 100 : ℝ))) *
        (z / 2) ≤
      256 * cSrc * (1 + A0 * c₀ ^ (-ς / 4) + A1) * Λ ^ 4 * d ^ (7 / 100 : ℝ) /
        Real.sqrt (z / χ) := by
  have hu : 0 < z / χ := by positivity
  have hsu := Real.sqrt_pos.mpr hu
  have hc' : 0 < c₀ ^ (-ς / 4) := Real.rpow_pos_of_pos hc₀ _
  have hd' : 0 < d ^ (7 / 100 : ℝ) := Real.rpow_pos_of_pos hd _
  rw [four_div_rpow hu]
  have e1 : 32 * cSrc * Λ ^ 4 / χ * (8 / (z / χ * Real.sqrt (z / χ))) *
      (A1 * (2 * d ^ (7 / 100 : ℝ))) * (z / 2) =
      256 * cSrc * Λ ^ 4 * A1 * d ^ (7 / 100 : ℝ) / Real.sqrt (z / χ) := by
    field_simp
    ring
  rw [e1]
  have hle : A1 ≤ 1 + A0 * c₀ ^ (-ς / 4) + A1 := by
    have : 0 ≤ A0 * c₀ ^ (-ς / 4) := by positivity
    linarith
  have hP : 0 ≤ 256 * cSrc * Λ ^ 4 * d ^ (7 / 100 : ℝ) / Real.sqrt (z / χ) := by positivity
  calc 256 * cSrc * Λ ^ 4 * A1 * d ^ (7 / 100 : ℝ) / Real.sqrt (z / χ) =
        A1 * (256 * cSrc * Λ ^ 4 * d ^ (7 / 100 : ℝ) / Real.sqrt (z / χ)) := by ring
    _ ≤ (1 + A0 * c₀ ^ (-ς / 4) + A1) *
        (256 * cSrc * Λ ^ 4 * d ^ (7 / 100 : ℝ) / Real.sqrt (z / χ)) :=
        mul_le_mul_of_nonneg_right hle hP
    _ = _ := by ring

/-- The six block statements of the two-source majorants, from the per-scale facts on the
history. -/
theorem core {L : ℕ} {β : ℝ≥0} {cSrc ς c₀ A0 A1 χ d x₀ : ℝ}
    (hc : 0 < cSrc) (hς : 0 < ς) (hc₀ : 0 < c₀) (hA0 : 0 ≤ A0) (hA1 : 0 ≤ A1)
    (hχ0 : 0 < χ) (hx0 : 0 < x₀) (hd0 : 0 < d)
    {atχ : ℝ → ℝ≥0} {qPart : Fin 2 → ℝ≥0 → (Fin 6 → ℤ) → ℝ} {H : ℝ → ℝ}
    {τ source factor : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ}
    (hb : ∀ s ∈ Icc x₀ χ, (atχ s : ℝ≥0∞) < criticalIntensity L)
    (hH : ∀ s ∈ Icc x₀ χ, 0 ≤ H s ∧ H s ≤ 2 * Real.log (1 / d))
    (hq : ∀ i s x, s ∈ Icc x₀ χ →
      0 ≤ qPart i (atχ s) x ∧ qPart i (atχ s) x ≤ markedKernel L (atχ s) x)
    (hlam : ∀ s ∈ Icc x₀ χ, c₀ ^ 2 * d ≤ flowLambda L (atχ s) ∧ flowLambda L (atχ s) ≤ 2 * d)
    (hξ : ∀ s ∈ Icc x₀ χ, 0 < corrLength L (atχ s) ∧
      corrLength L β ^ 2 ≤ 2 * (χ / s) * corrLength L (atχ s) ^ 2)
    (hn0 : ∀ s ∈ Icc x₀ χ, scaledNorm L (atχ s) 3 (qPart 0 (atχ s)) ≤
      ENNReal.ofReal (A0 * flowLambda L (atχ s) ^ (-ς / 8)))
    (hn1 : ∀ s ∈ Icc x₀ χ, scaledNorm L (atχ s) 2 (qPart 1 (atχ s)) ≤
      ENNReal.ofReal (A1 * flowLambda L (atχ s) ^ (7 / 100 : ℝ)))
    (hmQ : ∀ i x, AEMeasurable (fun s => qPart i (atχ s) x) (volume.restrict (Icc x₀ χ)))
    (hmH : AEMeasurable H (volume.restrict (Icc x₀ χ)))
    (hmS : ∀ A x y, AEMeasurable (fun s => source s A x y) (volume.restrict (Icc x₀ χ)))
    (hmF : ∀ A x y, AEMeasurable (fun s => factor s A x y) (volume.restrict (Icc x₀ χ)))
    (hF : ∀ s ∈ Icc x₀ χ, ∀ A x y, 0 < factor s A x y ∧ factor s A x y ≤ 2)
    (hS0 : ∀ s ∈ Icc x₀ χ, ∀ A x y, 0 ≤ source s A x y)
    (hblk : ∀ z ∈ Icc x₀ χ, ∀ A x y,
      IntervalIntegrable (fun s => factor s A x y * source s A x y) volume (max x₀ (z / 2)) z ∧
      (∫ s in (max x₀ (z / 2))..z, factor s A x y * source s A x y) ≤ 2 * τ z A x y) :
        let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H s ^ 4 * qPart i (atχ s) x
        ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
          (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
            source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) →
          ∀ z ∈ Set.Icc x₀ χ,
          let u := z/χ
          let block := Set.Icc (max x₀ (z/2)) z
          let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
            factor s A x y * source s A x y / χ
          let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
              good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          let major (i : Fin 2) (x : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (2 * good i s x / χ)
          let errRow (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s * err s A x y /
              (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
          (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y =
            ∫⁻ s in block, ENNReal.ofReal (mass A x y s)) ∧
          (∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y ≤
            ENNReal.ofReal (2 * τ z A x y / χ)) ∧
          (∀ i A x y, ρ i A x y ≤ major i (y-x)) ∧
          (∀ i, (∑' x, major i x) ≤ ENNReal.ofReal
            ((256 * cSrc * (1 + A0 * c₀ ^ (-ς / 4) + A1)) * Real.log (1/d) ^ 4 * u)) ∧
          scaledNorm L β 3 (fun x => (major 0 x).toReal) ≤
            ENNReal.ofReal ((256 * cSrc * (1 + A0 * c₀ ^ (-ς / 4) + A1)) *
              Real.log (1/d) ^ 4 * d ^ (-ς/8) / u) ∧
          scaledNorm L β 2 (fun x => (major 1 x).toReal) ≤
            ENNReal.ofReal ((256 * cSrc * (1 + A0 * c₀ ^ (-ς / 4) + A1)) *
              Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u) := by
  intro good err herrm herr z hz u block mass ρ major errRow
  set Λ := Real.log (1 / d) with hΛ
  set C := 256 * cSrc * (1 + A0 * c₀ ^ (-ς / 4) + A1) with hC
  have hz0 : 0 < z := hx0.trans_le hz.1
  have hblock : block ⊆ Icc x₀ χ := fun s hs => ⟨(le_max_left _ _).trans hs.1, hs.2.trans hz.2⟩
  have hhalf : ∀ s ∈ block, z / 2 ≤ s := fun s hs => (le_max_right _ _).trans hs.1
  have hl : max x₀ (z / 2) ≤ z := max_le hz.1 (by linarith)
  have hmono : volume.restrict block ≤ volume.restrict (Icc x₀ χ) :=
    Measure.restrict_mono hblock le_rfl
  have hgood : ∀ i s x, s ∈ Icc x₀ χ → 0 ≤ good i s x := fun i s x hs =>
    mul_nonneg (mul_nonneg hc.le (pow_nonneg (hH s hs).1 4)) (hq i s x hs).1
  have hmG : ∀ i x, AEMeasurable (fun s => good i s x) (volume.restrict (Icc x₀ χ)) :=
    fun i x => (aemeasurable_const.mul (hmH.pow_const 4)).mul (hmQ i x)
  have hmM : ∀ A x y, AEMeasurable (fun s => mass A x y s) (volume.restrict (Icc x₀ χ)) :=
    fun A x y => ((hmF A x y).mul (hmS A x y)).div_const χ
  have hD0 : ∀ s ∈ Icc x₀ χ, ∀ A x y,
      0 ≤ good 0 s (y - x) + good 1 s (y - x) + err s A x y := fun s hs A x y =>
    add_nonneg (add_nonneg (hgood 0 s _ hs) (hgood 1 s _ hs)) (herr s hs A x y).1
  have hc1 : ∀ A x y, ρ 0 A x y + ρ 1 A x y + errRow A x y =
      ∫⁻ s in block, ENNReal.ofReal (mass A x y s) := by
    intro A x y
    have hDm := ((hmG 0 (y - x)).add (hmG 1 (y - x))).add (herrm A x y)
    exact conj1 measurableSet_Icc
      ((((hmM A x y).mul (hmG 0 (y - x))).div hDm).ennreal_ofReal.mono_measure hmono)
      ((((hmM A x y).mul (hmG 1 (y - x))).div hDm).ennreal_ofReal.mono_measure hmono)
      (fun s hs => ⟨hgood 0 s _ (hblock hs), hgood 1 s _ (hblock hs),
        (herr s (hblock hs) A x y).1, fun h0 => div_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (hF s (hblock hs) A x y).1.le
            (h0 ▸ (herr s (hblock hs) A x y).2)) hχ0.le⟩)
  -- the summed majorants
  have hsum : ∀ i, (∑' x, major i x) ≤ ENNReal.ofReal (32 * cSrc * Λ ^ 4 / χ) * volume block := by
    intro i
    refine tsum_lint_le measurableSet_Icc
      (fun x => (((hmG i x).const_mul 2).div_const χ).ennreal_ofReal.mono_measure hmono)
      (fun s hs => ?_)
    have hsI := hblock hs
    have hcoef : 0 ≤ 2 * cSrc * H s ^ 4 / χ := by
      have := (hH s hsI).1
      positivity
    calc ∑' x, ENNReal.ofReal (2 * good i s x / χ) =
          ∑' x, ENNReal.ofReal (2 * cSrc * H s ^ 4 / χ * qPart i (atχ s) x) := by
          refine tsum_congr fun x => ?_
          congr 1
          simp only [good]
          ring
      _ ≤ ENNReal.ofReal (2 * cSrc * H s ^ 4 / χ) :=
          tsum_ofReal_le (hb s hsI) hcoef (fun x => hq i s x hsI)
      _ ≤ _ := ENNReal.ofReal_le_ofReal (num_coeff hc hχ0 (hH s hsI).1 (hH s hsI).2)
  have hfin : ∀ i, (∑' x, major i x) < ⊤ := fun i =>
    lt_of_le_of_lt (hsum i) (ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (lt_of_le_of_lt vol_block ENNReal.ofReal_lt_top))
  refine ⟨hc1, fun A x y => ?_, fun i A x y => ?_, fun i => ?_, ?_, ?_⟩
  · -- the block input
    rw [hc1 A x y]
    exact lint_le hl hχ0 (hblk z hz A x y).1
      (fun s hs => mul_nonneg (hF s (hblock hs) A x y).1.le (hS0 s (hblock hs) A x y))
      (hblk z hz A x y).2
  · -- the proportional piece and its majorant
    refine lintegral_mono_ae ((ae_restrict_mem measurableSet_Icc).mono fun s hs =>
      ENNReal.ofReal_le_ofReal ?_)
    have hsI := hblock hs
    exact pt3 (hF s hsI A x y).1 (hF s hsI A x y).2 hχ0 (hgood i s _ hsI) (herr s hsI A x y).2
      (hD0 s hsI A x y)
  · -- the summed bound
    refine (hsum i).trans ((mul_le_mul_right vol_block _).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hCc : 16 * cSrc ≤ C := by
      have : 0 ≤ A0 * c₀ ^ (-ς / 4) := by positivity
      rw [hC]
      nlinarith
    have hu : u = z / χ := rfl
    rw [hu]
    calc 32 * cSrc * Λ ^ 4 / χ * (z / 2) = 16 * cSrc * Λ ^ 4 * (z / χ) := by
          field_simp; ring
      _ ≤ C * Λ ^ 4 * (z / χ) := by gcongr
  · -- the scaled three-norm of the low majorant
    have h := scaled_major (L := L) (β := β) (p := 3) (by norm_num) (by norm_num)
      measurableSet_Icc
      (fun x => (((hmG 0 x).const_mul 2).div_const χ).ennreal_ofReal.mono_measure hmono)
      (hfin 0)
      (M := 32 * cSrc * Λ ^ 4 / χ * (4 / (z / χ)) ^ (2 : ℝ) *
        (A0 * (c₀ ^ (-ς / 4) * d ^ (-ς / 8)))) (fun s hs => ?_)
    · refine h.trans ((mul_le_mul_right vol_block _).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (num5b hc hχ0 hz0 hA0 hA1 hc₀ hd0)
    · have hsI := hblock hs
      obtain ⟨hξb, hξr⟩ := hξ s hsI
      have hs0 : 0 < s := hx0.trans_le hsI.1
      have hcoef : 0 ≤ 2 * cSrc * H s ^ 4 / χ := by
        have := (hH s hsI).1
        positivity
      have hp := pt_norm (L := L) (β := β) (b := atχ s) (p := 3) (by norm_num) (by norm_num)
        hcoef (by positivity : (0 : ℝ) ≤ 2 * (χ / s)) hξb hξr (by norm_num)
        (fun x => (hq 0 s x hsI).1) (hn0 s hsI)
      have he : (6 * (1 - (3 : ℝ≥0∞).toReal⁻¹) / 2) = (2 : ℝ) := by norm_num
      rw [he] at hp
      have hg : ∀ x, 2 * good 0 s x / χ = 2 * cSrc * H s ^ 4 / χ * qPart 0 (atχ s) x := by
        intro x
        simp only [good]
        ring
      rw [show (∑' x, ENNReal.ofReal (2 * good 0 s x / χ) ^ (3 : ℝ≥0∞).toReal) =
          ∑' x, ENNReal.ofReal (2 * cSrc * H s ^ 4 / χ * qPart 0 (atχ s) x) ^
            (3 : ℝ≥0∞).toReal from tsum_congr fun x => by rw [hg x]]
      refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
      exact num5 hc hχ0 hz0 (hhalf s hs) (hH s hsI).1 (hH s hsI).2 hA0 hc₀ hd0 hς
        (hlam s hsI).1
  · -- the scaled two-norm of the high majorant
    have h := scaled_major (L := L) (β := β) (p := 2) (by norm_num) (by norm_num)
      measurableSet_Icc
      (fun x => (((hmG 1 x).const_mul 2).div_const χ).ennreal_ofReal.mono_measure hmono)
      (hfin 1)
      (M := 32 * cSrc * Λ ^ 4 / χ * (4 / (z / χ)) ^ (3 / 2 : ℝ) *
        (A1 * (2 * d ^ (7 / 100 : ℝ)))) (fun s hs => ?_)
    · refine h.trans ((mul_le_mul_right vol_block _).trans ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal (num6b (A1 := A1) hc hχ0 hz0 hA0 hc₀ hd0)
    · have hsI := hblock hs
      obtain ⟨hξb, hξr⟩ := hξ s hsI
      have hs0 : 0 < s := hx0.trans_le hsI.1
      have hcoef : 0 ≤ 2 * cSrc * H s ^ 4 / χ := by
        have := (hH s hsI).1
        positivity
      have hp := pt_norm (L := L) (β := β) (b := atχ s) (p := 2) (by norm_num) (by norm_num)
        hcoef (by positivity : (0 : ℝ) ≤ 2 * (χ / s)) hξb hξr (by norm_num)
        (fun x => (hq 1 s x hsI).1) (hn1 s hsI)
      have he : (6 * (1 - (2 : ℝ≥0∞).toReal⁻¹) / 2) = (3 / 2 : ℝ) := by norm_num
      rw [he] at hp
      have hg : ∀ x, 2 * good 1 s x / χ = 2 * cSrc * H s ^ 4 / χ * qPart 1 (atχ s) x := by
        intro x
        simp only [good]
        ring
      rw [show (∑' x, ENNReal.ofReal (2 * good 1 s x / χ) ^ (2 : ℝ≥0∞).toReal) =
          ∑' x, ENNReal.ofReal (2 * cSrc * H s ^ 4 / χ * qPart 1 (atχ s) x) ^
            (2 : ℝ≥0∞).toReal from tsum_congr fun x => by rw [hg x]]
      refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
      have hl0 : 0 ≤ flowLambda L (atχ s) :=
        le_trans (by positivity) (hlam s hsI).1
      exact num6 hc hχ0 hz0 (hhalf s hs) (hH s hsI).1 (hH s hsI).2 hA1 hd0 hl0 (hlam s hsI).2

end Auxiliary2527
end Z6
