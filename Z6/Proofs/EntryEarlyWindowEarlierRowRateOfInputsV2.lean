module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Assembly.ChiBijection

/-!
# Early-window earlier-intensity rates for the two positive source rows

Its refined branch needs the variance bound on the whole history, which follows from the coarse
intensity comparison (relative bounds for the coupling and for the spread).
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

namespace Auxiliary2625

private abbrev Site := Fin 6 → ℤ

/-- With the susceptibility normalizations canceled, the row is at most twice
the exploration rate. -/
private theorem row_le_exploration {L : ℕ} {β βy : ℝ≥0}
    {ρ : Finset Site → Site → Site → ℝ≥0∞}
    (hρ : ∀ A a x, ρ A a x ≤ 2 * twoPointOff L βy A a x / susceptibility L β)
    (g : Site → ℝ≥0∞) (A : Set Site) (w : Site) :
    sourceRowRate L β ρ g A w ≤ 2 * explorationRateNorm L βy β g A w := by
  by_cases hA : A.Finite
  · rw [← hA.coe_toFinset]
    simp only [sourceRowRate, explorationRateNorm, explorationRate, finLift_coe]
    let U := hA.toFinset
    let χ := susceptibility L β
    let F := fun a : Site =>
      ENNReal.ofReal (attachWeight L U a) * ∑' x, twoPointOff L βy U a x * g (x - w)
    have hsum : (∑' a : {a : Site // a ∉ U}, F a) = ∑' a, F a := by
      let S : Set Site := {a | a ∉ U}
      change (∑' a : S, F a) = _
      rw [tsum_subtype S F]
      apply tsum_congr
      intro a
      by_cases ha : a ∈ U
      · have hzero (x : Site) : twoPointOff L βy U a x = 0 := by
          simp [twoPointOff, clusterOff, ha]
        simp [F, hzero]
      · simp [S, ha]
    change ENNReal.ofReal (corrLength L β ^ 6) / χ ^ 2 *
        (∑' a, ∑' x, ENNReal.ofReal (attachWeight L U a) * ρ U a x * g (x - w)) ≤
      2 * (ENNReal.ofReal (corrLength L β ^ 6) / χ ^ 3 * ∑' a : {a : Site // a ∉ U}, F a)
    rw [hsum]
    have hχ : χ ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
    calc
      _ ≤ ENNReal.ofReal (corrLength L β ^ 6) / χ ^ 2 *
          (∑' a, ∑' x, ENNReal.ofReal (attachWeight L U a) *
            (2 * twoPointOff L βy U a x / χ) * g (x - w)) := by
        gcongr with a x
        exact hρ U a x
      _ = _ := by
        have hsum' (a : Site) : (∑' x, ENNReal.ofReal (attachWeight L U a) *
            (2 * twoPointOff L βy U a x / χ) * g (x - w)) = (2 / χ) * F a := by
          unfold F
          rw [← mul_assoc, ← ENNReal.tsum_mul_left]
          apply tsum_congr
          intro x
          simp only [div_eq_mul_inv]
          ac_rfl
        rw [show (∑' a, ∑' x, ENNReal.ofReal (attachWeight L U a) *
          (2 * twoPointOff L βy U a x / χ) * g (x - w)) =
          ∑' a, (2 / χ) * F a from tsum_congr hsum', ENNReal.tsum_mul_left]
        simp only [div_eq_mul_inv, pow_succ χ 2,
          ENNReal.mul_inv (Or.inl (pow_ne_zero 2 hχ)) (Or.inr hχ)]
        ac_rfl
  · simp [sourceRowRate, finLift, hA]

private theorem norm_row_le {L : ℕ} {β βy : ℝ≥0} {m : ℕ} (hm : 1 ≤ m)
    {ρ : Finset Site → Site → Site → ℝ≥0∞}
    (hρ : ∀ A a x, ρ A a x ≤ 2 * twoPointOff L βy A a x / susceptibility L β)
    (g : Site → ℝ≥0∞) :
    (∫⁻ p, sourceRowRate L β ρ g p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
      2 * eLpNorm (fun p => explorationRateNorm L βy β g p.1 p.2)
        (ENNReal.ofReal (m : ℝ)) (rootedLaw L β) := by
  let rate := fun p : Set Site × Site => explorationRateNorm L βy β g p.1 p.2
  let μ := rootedLaw L β
  have hp : 0 < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
  change _ ≤ 2 * eLpNorm rate (ENNReal.ofReal (m : ℝ)) μ
  by_cases hf : AEStronglyMeasurable rate μ
  · rw [← eLpNorm_const_mul_ennreal_of_pos (ENNReal.ofReal_pos.mpr hp),
      eLpNorm_eq_lintegral_rpow_eNorm_toReal (ENNReal.ofReal_pos.mpr hp).ne'
        ENNReal.ofReal_ne_top ((hf.aemeasurable.const_mul (2 : ℝ≥0∞)).aestronglyMeasurable)]
    simp only [eNorm_eq_self, ENNReal.toReal_ofReal hp.le, ENNReal.rpow_natCast]
    apply ENNReal.rpow_le_rpow _ (by positivity)
    exact lintegral_mono fun p => pow_le_pow_left' (row_le_exploration hρ g p.1 p.2) m
  · rw [eLpNorm_of_not_aestronglyMeasurable hf, ENNReal.mul_top (by norm_num)]
    exact le_top

private theorem test_norms {L : ℕ} {β : ℝ≥0} {g : Site → ℝ} (hg : ∀ x, 0 ≤ g x) :
    let ge := fun x => ENNReal.ofReal (g x)
    eLpNorm ge 1 Measure.count + eLpNorm ge 2 Measure.count +
        (∑' v, ENNReal.ofReal (normalizedTwoPoint L β v) * ge v) =
      (∑' x, ENNReal.ofReal (g x)) + eLpNorm g 2 Measure.count +
        (∑' x, ENNReal.ofReal (normalizedTwoPoint L β x * g x)) := by
  dsimp only
  rw [eLpNorm_one_eq_lintegral_eNorm .of_discrete, lintegral_count]
  have h₂ : eLpNorm (fun x => ENNReal.ofReal (g x)) 2 Measure.count =
      eLpNorm g 2 Measure.count := by
    apply eLpNorm_congr_eNorm_ae .of_discrete .of_discrete
    exact Eventually.of_forall fun x => by rw [eNorm_eq_self, Real.eNorm_of_nonneg (hg x)]
  simp only [h₂, eNorm_eq_self]
  congr 1
  exact tsum_congr fun x => (ENNReal.ofReal_mul (normalizedTwoPoint_nonneg L β x)).symm

private theorem log_window {d x y W : ℝ} (hd : 0 < d) (hx : 0 < x)
    (hy : d ^ W * x ≤ y) :
    Real.log x - Real.log y ≤ W * Real.log (1 / d) := by
  have h := Real.log_le_log (mul_pos (Real.rpow_pos_of_pos hd W) hx) hy
  rw [Real.log_mul (Real.rpow_pos_of_pos hd W).ne' hx.ne', Real.log_rpow hd] at h
  rw [one_div, Real.log_inv]
  linarith

private theorem mul_log_inv_le_one {d : ℝ} (hd : 0 < d) : d * Real.log (1 / d) ≤ 1 := by
  calc
    _ ≤ d * (1 / d - 1) := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos one_pos hd)) hd.le
    _ = 1 - d := by rw [mul_sub, mul_one, mul_one_div_cancel hd.ne']
    _ ≤ 1 := sub_le_self _ hd.le

/-- The coarse relative bounds for the coupling `λ = C₄ V² / S³` and for the spread
`S = ξ² / χ` bound the variance at an earlier intensity of the history. -/
private theorem flowV_le_of_coarse {L : ℕ} {b β : ℝ≥0} {c C j H : ℝ} (hc : 0 < c)
    (hC : 0 < C) (hj : 0 < j) (hjH : j * H ≤ 1)
    (hχβ : 0 < chiReal L β) (hχb : 0 < chiReal L b) (hξ : 0 < xiSqReal L β)
    (hVβ : 0 ≤ flowV L β)
    (hlb : c * j ≤ flowLambda L b) (hlb' : flowLambda L b ≤ C * j)
    (hlβ : c * j ≤ flowLambda L β)
    (hS : |(xiSqReal L b / xiSqReal L β) / (chiReal L b / chiReal L β) - 1| ≤ C * j * H) :
    flowV L b ≤ Real.sqrt (C / c * (1 + C) ^ 3) * flowV L β := by
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hSβ : 0 < flowS L β := div_pos hξ hχβ
  have hSb_eq : flowS L b = flowS L β *
      ((xiSqReal L b / xiSqReal L β) / (chiReal L b / chiReal L β)) := by
    simp only [flowS]
    field_simp
  have hρ : (xiSqReal L b / xiSqReal L β) / (chiReal L b / chiReal L β) ≤ 1 + C := by
    have h1 := (le_abs_self _).trans hS
    have h2 : C * j * H ≤ C := by
      rw [mul_assoc]
      exact mul_le_of_le_one_right hC.le hjH
    linarith
  have hlamb : flowLambda L b = continuumC4 * (flowV L b ^ 2 / flowS L b ^ 3) := rfl
  have hlamβ : flowLambda L β = continuumC4 * (flowV L β ^ 2 / flowS L β ^ 3) := rfl
  have hSb : 0 < flowS L b := by
    by_contra hneg
    have h3 : flowS L b ^ 3 ≤ 0 := Odd.pow_nonpos (by decide) (not_lt.mp hneg)
    have h5 : flowV L b ^ 2 / flowS L b ^ 3 ≤ 0 :=
      div_nonpos_of_nonneg_of_nonpos (sq_nonneg _) h3
    have h6 : flowLambda L b ≤ 0 := by
      rw [hlamb]
      exact mul_nonpos_of_nonneg_of_nonpos h4.le h5
    nlinarith [mul_pos hc hj]
  have hSb_le : flowS L b ≤ (1 + C) * flowS L β := by
    rw [hSb_eq, mul_comm (1 + C)]
    exact mul_le_mul_of_nonneg_left hρ hSβ.le
  have hVb2 : flowV L b ^ 2 = flowLambda L b * flowS L b ^ 3 / continuumC4 := by
    rw [hlamb]
    field_simp
  have hVβ2 : flowV L β ^ 2 = flowLambda L β * flowS L β ^ 3 / continuumC4 := by
    rw [hlamβ]
    field_simp
  have key : flowV L b ^ 2 ≤ C / c * (1 + C) ^ 3 * flowV L β ^ 2 := by
    rw [hVb2, hVβ2, ← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ h4.le
    have hS3 : flowS L b ^ 3 ≤ ((1 + C) * flowS L β) ^ 3 :=
      pow_le_pow_left₀ hSb.le hSb_le 3
    have hCj : C * j ≤ C / c * flowLambda L β := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hc]
      nlinarith
    calc
      flowLambda L b * flowS L b ^ 3 ≤ (C * j) * ((1 + C) * flowS L β) ^ 3 :=
        mul_le_mul hlb' hS3 (pow_nonneg hSb.le 3) (by positivity)
      _ = (C * j) * ((1 + C) ^ 3 * flowS L β ^ 3) := by ring
      _ ≤ (C / c * flowLambda L β) * ((1 + C) ^ 3 * flowS L β ^ 3) :=
        mul_le_mul_of_nonneg_right hCj (by positivity)
      _ = _ := by ring
  calc
    flowV L b ≤ |flowV L b| := le_abs_self _
    _ ≤ Real.sqrt (C / c * (1 + C) ^ 3 * flowV L β ^ 2) := Real.abs_le_sqrt key
    _ = _ := by rw [Real.sqrt_mul (by positivity), Real.sqrt_sq hVβ]

private theorem scale_rate_bound {N Q : ℝ≥0∞} {c C F E h H : ℝ}
    (hC : 0 ≤ C) (hF : 0 ≤ F) (hE : 0 ≤ E)
    (hmain : 2 * c * h ≤ C * H) (herr : 2 * c ≤ C)
    (hbound : N ≤ 2 * (ENNReal.ofReal (c * F * h) * Q + ENNReal.ofReal (c * E))) :
    N ≤ ENNReal.ofReal (C * F) * Q * ENNReal.ofReal H + ENNReal.ofReal (C * E) := by
  have hm : 2 * ENNReal.ofReal (c * F * h) ≤ ENNReal.ofReal (C * F) * ENNReal.ofReal H := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
      ← ENNReal.ofReal_mul (mul_nonneg hC hF)]
    apply ENNReal.ofReal_le_ofReal
    calc
      2 * (c * F * h) = (2 * c * h) * F := by ring
      _ ≤ (C * H) * F := mul_le_mul_of_nonneg_right hmain hF
      _ = C * F * H := by ring
  have he : 2 * ENNReal.ofReal (c * E) ≤ ENNReal.ofReal (C * E) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
      ← ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)), ← mul_assoc]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right herr hE)
  calc
    N ≤ _ := hbound
    _ = (2 * ENNReal.ofReal (c * F * h)) * Q + 2 * ENNReal.ofReal (c * E) := by
      rw [mul_add, ← mul_assoc (2 : ℝ≥0∞)]
    _ ≤ (ENNReal.ofReal (C * F) * ENNReal.ofReal H) * Q + ENNReal.ofReal (C * E) :=
      add_le_add (mul_le_mul_left hm Q) he
    _ = _ := by rw [mul_right_comm (ENNReal.ofReal (C * F))]

end Auxiliary2625

open Auxiliary2625 in
set_option linter.unusedVariables false in
theorem entry_early_window_earlier_row_rate_of_inputs
    (h_entry_early_window_rows_and_height :
      ∀ (W cSrc ς Klook : ℝ)
      (hW : 0 < W) (hcSrc : 0 < cSrc) (hς : 0 < ς) (hKlook : 0 ≤ Klook),
      ∃ Cb C : ℝ, 0 < Cb ∧ 0 < C ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let j := entryJ L
        let w (θ : UnitAddTorus (Fin 6)) := torusFreqNorm θ * corrLength L β
        let row (θ : UnitAddTorus (Fin 6)) :=
          volumeBiased L β (fun A => ENNReal.ofReal
            (((A.encard : ℝ≥0∞).toReal / zetaReal L β) * ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
        let tail (cut : ℝ) := ∫⁻ θ in {θ | cut < w θ},
          ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β
        let ball := {θ | w θ ≤ j ^ (-(1 / 8) : ℝ)}
        let low (z : Fin 6 → ℤ) := min (markedKernel L β z)
          ‖∫ θ in ball, markedKernelHat L β θ * star (mFourier z θ)‖
        (∫⁻ θ, row θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C * j ^ (-(1 / 1000) : ℝ) *
          flowG L β ^ (-(3 / 2) : ℝ)) ∧
        tail (2 * j ^ (-(3 / 20) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
        tail (j ^ (-(1 / 8) : ℝ)) ≤ ENNReal.ofReal (C * j ^ (14 / 100 : ℝ)) ∧
        (∀ z, IntegrableOn (fun θ => markedKernelHat L β θ * star (mFourier z θ)) ball ∧
          0 ≤ low z ∧ low z ≤ markedKernel L β z) ∧
        scaledNorm L β 3 low ≤ ENNReal.ofReal (C * j ^ (-ς / 8)) ∧
        scaledNorm L β 2 (fun z => markedKernel L β z - low z) ≤
          ENNReal.ofReal (C * j ^ (7 / 100 : ℝ)) ∧
        (
        let χ := chiReal L β
        let d := entryJ L
        let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
          let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
            d ^ (-(1/8) : ℝ)}
          let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
          if i = 0 then low else markedKernel L b x - low
        let x₀ := d ^ W * χ
        ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s ∧
          Cb * entryR L ≤ flowTime L (atχ s)) →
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
        (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, IntervalIntegrable (fun r => coeff r A x y / r) volume s χ) ∧
        (∀ s ∈ Set.Icc x₀ χ, ∀ x : Fin 6 → ℤ,
          IntegrableOn (fun θ => markedKernelHat L (atχ s) θ * conj (mFourier x θ))
            {θ | torusFreqNorm θ * corrLength L (atχ s) ≤ d ^ (-(1/8) : ℝ)}) ∧
        let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H ^ 4 * qPart i (atχ s) x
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
          (∀ i, (∑' x, major i x) ≤ ENNReal.ofReal (C * Real.log (1/d) ^ 4 * u)) ∧
          scaledNorm L β 3 (fun x => (major 0 x).toReal) ≤
            ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (-ς/8) / u) ∧
          scaledNorm L β 2 (fun x => (major 1 x).toReal) ≤
            ENNReal.ofReal (C * Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u)))
    (h_entry_coarse_inputs_for_early_analytic_estimates :
      ∃ Cb c Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Cabs ∧
      ∀ (Klook A : ℝ) (order : ℕ), 0 ≤ Klook → 0 < A →
      ∃ Cmom : ℕ → ℝ, ∃ C Cσ : ℝ, 0 < C ∧ 0 < Cσ ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
        EntrySigmaFourthMoment Cσ L ∧
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          let H := Real.log (1 / entryJ L)
          ∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
            Cb * entryR L ≤ flowTime L γ → flowTime L γ ≤ entryS0 L →
            |flowTime L β - flowTime L γ| ≤ Klook * H →
            let r := chiReal L γ / chiReal L β
            0 < flowG L β ∧ 0 < chiReal L β ∧ 0 < chiReal L γ ∧ 0 < xiSqReal L β ∧
            c * entryJ L ≤ flowLambda L γ ∧ flowLambda L γ ≤ C * entryJ L ∧
            |(xiSqReal L γ / xiSqReal L β) / r - 1| ≤ C * entryJ L * H ∧
            |flowG L γ / flowG L β - 1| ≤ C * entryJ L * H) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let j := entryJ L
        let H := Real.log (1 / j)
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        Cb * entryR L ≤ flowTime L β - Klook * H ∧
        c ≤ G ∧ c ≤ flowV L β ∧ flowB L β ≤ Cabs ∧ 0 < ξ ∧ 0 < ζ ∧ 0 < lam ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        |gRate L β| + |vRate L β| + |uRate L β| +
          |timeDeriv L (flowLambda L) β / lam| ≤ Cabs * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cabs * j) ∧
        lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ Cabs * j ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ order →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k) ∧
          volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ k)) ≤
            ENNReal.ofReal (Cmom k)) ∧
        j ^ (-A) ≤ χ ∧ 0 < clockScale L β ∧
        (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ min (j ^ A) (j ^ (20 : ℕ)) ∧
        ∀ γ : ℝ≥0, γ ≤ β → flowTime L β - Klook * H ≤ flowTime L γ →
          let r := chiReal L γ / χ
          let scale := (1 - r) / (G * r * χ)
          0 < r ∧ scale / 2 ≤ (β : ℝ) - γ ∧ (β : ℝ) - γ ≤ 2 * scale ∧
          |((β : ℝ) - γ) - scale| ≤ C * j * H * scale)
    (h_entry_early_window_source_block_bounds :
      ∀ (W P Klook : ℝ) (hW : 0 < W) (hP : 0 < P)
      (hKlook : 0 ≤ Klook),
      ∃ Csrc : ℝ, 0 < Csrc ∧
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let x := chiReal L β
        let v₀ := entryJ L ^ W
        let x₀ := v₀ * x
        ∃ B : ℝ → ℝ≥0, B x = β ∧ ContinuousOn B (Set.Icc x₀ x) ∧
          (∀ y ∈ Set.Icc x₀ x, B y ≤ β ∧ chiReal L (B y) = y) ∧
          let τ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y =>
            (twoPointOff L (B y) U u v).toReal
          let σ := fun (U : Finset (Fin 6 → ℤ)) (u v : (Fin 6 → ℤ)) y => sigmaOff L (B y) U u v
          let H := Real.log (1 / entryJ L)
          let a := fun U u v y => if τ U u v y = 0 then 0
            else min ((H ^ 2)⁻¹) (y * σ U u v y / τ U u v y)
          let b := fun U u v y => σ U u v y - a U u v y * τ U u v y / y
          let E := fun U u v y => Real.exp (∫ z in y..x, a U u v z / z)
          ∃ err : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ,
          let major := fun u v y => Csrc * H ^ 4 * markedKernel L (B y) (v - u)
          (∀ (U : Finset (Fin 6 → ℤ)) u y, y ∈ Set.Icc x₀ x →
            (∀ v, 0 ≤ err U u y v) ∧ scaledNorm L (B y) 2 (err U u y) ≤
              ENNReal.ofReal (Csrc * entryJ L ^ P)) ∧
          (∀ (U : Finset (Fin 6 → ℤ)) u v,
            AEMeasurable (fun y => err U u y v) (volume.restrict (Icc x₀ x))) ∧
          (∀ (U : Finset (Fin 6 → ℤ)) u v y, y ∈ Set.Icc x₀ x →
            0 ≤ b U u v y ∧ b U u v y ≤ σ U u v y ∧
            b U u v y ≤ major u v y + err U u y v ∧
            σ U u v y ≤ τ U u v y / (y * H ^ 2) + major u v y + err U u y v) ∧
          (∀ z ∈ Set.Icc x₀ x,
            ∃ k : (Fin 6 → ℤ) → ℝ, (∀ v, 0 ≤ k v) ∧
              eLpNorm k 1 Measure.count + scaledNorm L (B z) 2 k ≤
                ENNReal.ofReal (Csrc * H ^ 4 * z) ∧
              ∀ l ∈ Set.Icc (max x₀ (z / 2)) z, ∀ (U : Finset (Fin 6 → ℤ)) u v,
              let good := fun y => b U u v y * (major u v y / (major u v y + err U u y v))
              let block := ∫ y in l..z, E U u v y * b U u v y
              IntervalIntegrable (fun y => E U u v y * b U u v y) volume l z ∧
              IntervalIntegrable (fun y => E U u v y * good y) volume l z ∧
              0 ≤ block ∧ block ≤ 2 * (τ U u v z - τ U u v l) ∧
              2 * (τ U u v z - τ U u v l) ≤ 2 * τ U u v z ∧
              (∫ y in l..z, E U u v y * good y) ≤ k (v - u)))
    (h_entry_early_window_exploration_rate_and_refinement :
      ∀ (W : ℝ) (hW : 0 < W) (m : ℝ)
      (hm : 1 ≤ m) (η P A : ℝ) (hη : 0 < η) (hP : 0 < P) (hA : 0 < A)
      (Klook : ℝ) (hKlook : 0 ≤ Klook),
      ∃ Cb : ℝ, 0 < Cb ∧
      ∀ q₀ : ℝ, 3 < q₀ → q₀ ≤ 4 →
      (∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          ∀ βy : ℝ≥0, βy ≤ β → Cb * entryR L ≤ flowTime L βy →
            entryJ L ^ W * chiReal L β ≤ chiReal L βy →
            chiReal L βy ≤ chiReal L β / 2 →
          ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
            eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (entryJ L ^ (-A)) →
            let rate := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
              explorationRateNorm L βy β g p.1 p.2
            eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β) ≤
              ENNReal.ofReal (C * entryJ L ^ (-η) * flowG L β * (chiReal L βy / chiReal L β)) *
                scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) +
              ENNReal.ofReal (C * entryJ L ^ P)) ∧
      (∀ ε : ℝ, 0 < ε → 6 < q₀ * (2 - ε) →
        ∃ n : ℕ, m ≤ (n : ℝ) ∧
        ∀ Cₑ : ℝ, 0 < Cₑ →
        ∃ Cr > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
          ∀ βy : ℝ≥0, βy ≤ β → Cb * entryR L ≤ flowTime L βy →
            entryJ L ^ W * chiReal L β ≤ chiReal L βy →
            chiReal L βy ≤ chiReal L β / 2 →
          ∀ R : ℝ, 1 ≤ R →
          (∀ b : ℝ≥0, βy ≤ b → b ≤ β → flowV L b * R ^ 2 ≤ 1 ∧
            (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L b ≤ (n : ℝ) * R →
              phi L b θ ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-2 + ε) ∧
              (markedKernelHat L b θ).re ≤ Cₑ * (1 + torusFreqNorm θ * corrLength L b) ^ (-4 + 2 * ε))) →
          ∀ g : (Fin 6 → ℤ) → ℝ≥0∞,
            eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count + (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ ENNReal.ofReal (entryJ L ^ (-A)) →
            (∀ θ : UnitAddTorus (Fin 6), R < torusFreqNorm θ * corrLength L β → (∑' x : Fin 6 → ℤ, ((g x).toReal : ℂ) • mFourier x θ) = 0) →
            let rate := fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
              explorationRateNorm L βy β g p.1 p.2
            eLpNorm rate (ENNReal.ofReal m) (rootedLaw L β) ≤
              ENNReal.ofReal (Cr * entryJ L ^ (-η) * flowG L β * (chiReal L βy / chiReal L β) *
                Real.sqrt (flowV L β * R ^ 2)) * scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g x).toReal) +
              ENNReal.ofReal (Cr * entryJ L ^ P)))
    (W cSrc : ℝ) (hW : 0 < W) (hcSrc : 0 < cSrc)
    (m : ℕ) (hm : 1 ≤ m) (ε : ℝ) (hε : 0 < ε) (P kg : ℝ) (hP : 0 < P) (hkg : 0 < kg)
    (Klook : ℝ) (hKlook : 0 ≤ Klook) :
    ∃ Cb : ℝ, 0 < Cb ∧
    ∃ η : ℝ, 0 < η ∧ ∀ q₀ : ℝ, 3 < q₀ → q₀ < 3+η →
    ∀ ς : ℝ, 0 < ς →
    ∃ n : ℕ, m ≤ n ∧
    ∀ Cenv : ℝ, 0 < Cenv →
    ∃ C : ℝ, 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ flowTime L β → flowTime L β ≤ entryS0 L →
      let G := flowG L β
      let χ := chiReal L β
      let V := flowV L β
      let d := entryJ L
      let ξ := corrLength L β
      let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
        let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
          d ^ (-(1/8) : ℝ)}
        let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
        if i = 0 then low else markedKernel L b x - low
      let x₀ := d ^ W * χ
      ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s ∧
        Cb * entryR L ≤ flowTime L (atχ s)) →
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
      let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H ^ 4 * qPart i (atχ s) x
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
        let normRow (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ) :=
          (∫⁻ p, (sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) p.1 p.2) ^ m
            ∂rootedLaw L β) ^ (1 / (m : ℝ))
        u ≤ 1/2 → ∀ (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ), (∀ x, 0 ≤ g x) →
        ((∑' x, ENNReal.ofReal (g x)) + eLpNorm g 2 Measure.count +
          (∑' x, ENNReal.ofReal (normalizedTwoPoint L β x * g x))) ≤ ENNReal.ofReal (d ^ (-kg)) →
        let main := ENNReal.ofReal (C * d ^ (-ε) * G * u) *
          scaledNorm L β (ENNReal.ofReal (q₀/2)) g
        normRow i g ≤ main + ENNReal.ofReal (C * d ^ P) ∧
        ∀ R : ℝ, 1 ≤ R → q₀*(2-ς) > 6 →
          V * R ^ 2 ≤ 1 →
          (∀ θ, R < torusFreqNorm θ * ξ → ∑' x, (g x : ℂ) • mFourier x θ = 0) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ θ, let w := torusFreqNorm θ * corrLength L (atχ s)
            w ≤ n * R →
              phi L (atχ s) θ ≤ Cenv * (1+w) ^ (-2+ς) ∧
              (markedKernelHat L (atχ s) θ).re ≤ Cenv * (1+w) ^ (-4+2*ς)) →
          normRow i g ≤ main * ENNReal.ofReal (Real.sqrt (V * R ^ 2)) + ENNReal.ofReal (C * d ^ P) := by
  clear h_entry_early_window_source_block_bounds
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  obtain ⟨Cbh, Ch, hCbh, -, Lh, -, hrows⟩ :=
    h_entry_early_window_rows_and_height W cSrc 1 Klook hW hcSrc one_pos hKlook
  obtain ⟨Cbc, cc, Cabs, hCbc, hcc, -, hcoarse⟩ :=
    h_entry_coarse_inputs_for_early_analytic_estimates
  obtain ⟨Cbe, hCbe, hexplore⟩ :=
    h_entry_early_window_exploration_rate_and_refinement W hW m hm' ε P kg hε hP hkg
      Klook hKlook
  obtain ⟨_Cmom, Cw, _Cσ, hCw, -, Lw, -, hwin⟩ := hcoarse W 1 0 hW.le one_pos
  refine ⟨max Cbh (max Cbc Cbe), lt_max_of_lt_left hCbh, 1, one_pos, ?_⟩
  intro q₀ hq₀ hq₄ ς hς
  have hq₄' : q₀ ≤ 4 := by linarith
  obtain ⟨⟨Cc, hCc, Lc, -, hcrude⟩, hrefined⟩ := hexplore q₀ hq₀ hq₄'
  let σe := if 6 < q₀ * (2 - ς) then ς else (2 - 6 / q₀) / 2
  have hσe : 0 < σe ∧ 6 < q₀ * (2 - σe) := by
    dsimp only [σe]
    split_ifs with h
    · exact ⟨hς, h⟩
    · have hq : 0 < q₀ := by linarith
      have hdq : 6 / q₀ < 2 := (div_lt_iff₀ hq).2 (by linarith)
      constructor
      · linarith
      · have he : q₀ * (6 / q₀) = 6 := mul_div_cancel₀ _ hq.ne'
        linarith only [hq₀, he, show q₀ * (2 - (2 - 6 / q₀) / 2) =
          q₀ + q₀ * (6 / q₀) / 2 by ring]
  obtain ⟨n, hn, hfine⟩ := hrefined σe hσe.1 hσe.2
  refine ⟨n, by exact_mod_cast hn, ?_⟩
  intro Cenv hCenv
  obtain ⟨Cr, hCr, Lr, -, hfine⟩ := hfine Cenv hCenv
  let D := 1 + Real.sqrt (Cw / cc * (1 + Cw) ^ 3)
  let C := 2 * (Cc + Cr) * (1 + Real.sqrt D)
  have hD : 0 < D := by dsimp only [D]; positivity
  have hC : 0 < C := by dsimp only [C]; positivity
  have hCcC : 2 * Cc ≤ C := by
    dsimp only [C]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right hCr.le) (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.sqrt_nonneg D)))
  have hCrC : 2 * Cr ≤ C := by
    dsimp only [C]
    exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left hCc.le) (by norm_num)).trans
      (le_mul_of_one_le_right (by positivity) (le_add_of_nonneg_right (Real.sqrt_nonneg D)))
  have hCcD : 2 * Cc * Real.sqrt D ≤ C := by
    dsimp only [C]
    gcongr
    · exact le_add_of_nonneg_right hCr.le
    · exact le_add_of_nonneg_left zero_le_one
  let L₀ := max (max 1 Lw) (max Lh (max Lc Lr))
  refine ⟨C, hC, L₀, le_max_of_le_left (le_max_left _ _), ?_⟩
  intro L hL β hβ hs hT G χ V d ξ qPart x₀ atχ hatχ
    H τ coeff source factor good err herrMeas herr z hz u block mass ρ normRow
    hu i g hg hgPoly main
  have hL1 : 1 ≤ L := by dsimp only [L₀] at hL; omega
  have hLw : Lw ≤ L := by dsimp only [L₀] at hL; omega
  have hLh : Lh ≤ L := by dsimp only [L₀] at hL; omega
  have hLc : Lc ≤ L := by dsimp only [L₀] at hL; omega
  have hLr : Lr ≤ L := by dsimp only [L₀] at hL; omega
  have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < χ := chiReal_pos hβr
  have hd : 0 < d := entryJ_pos hL1
  have hR0 : 0 ≤ entryR L := zero_le_one.trans (one_le_entryR hL1)
  have hsub {b : ℝ≥0} (hb : b ≤ β) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hb).trans_lt hβ
  have hsubr {b : ℝ≥0} (hb : b ≤ β) : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
    simpa using hsub hb
  have hχmono := (chi_bijection hL1).1
  have hCbR {c' : ℝ} (hc' : c' ≤ max Cbh (max Cbc Cbe)) (s : ℝ) (hs' : s ∈ Set.Icc x₀ χ) :
      c' * entryR L ≤ flowTime L (atχ s) :=
    (mul_le_mul_of_nonneg_right hc' hR0).trans (hatχ s hs').2.2
  have hrowsβ := (hrows L hLh β hβ hs hT).2.2.2.2.2.2 atχ fun s hs' =>
    ⟨(hatχ s hs').1, (hatχ s hs').2.1, hCbR (le_max_left _ _) s hs'⟩
  have hblk := hrowsβ.2.2 err herrMeas herr z hz
  have hρ (A : Finset Site) (x y : Site) :
      ρ i A x y ≤ 2 * twoPointOff L (atχ z) A x y / susceptibility L β := by
    have h := hblk.2.1 A x y
    calc
      ρ i A x y ≤ ENNReal.ofReal (2 * τ z A x y / χ) := by
        refine le_trans ?_ h
        have hcases : i = 0 ∨ i = 1 := by fin_cases i <;> simp
        rcases hcases with rfl | rfl
        · exact le_add_right (le_add_right le_rfl)
        · exact le_add_right (le_add_left le_rfl)
      _ = _ := by
        have hfin : twoPointOff L (atχ z) A x y ≠ ⊤ := measure_ne_top _ _
        rw [ENNReal.ofReal_div_of_pos hχ, ENNReal.ofReal_mul (by norm_num : 0 ≤ (2 : ℝ)),
          show (ENNReal.ofReal (2 : ℝ)) = 2 by norm_num,
          show χ = (susceptibility L β).toReal from chiReal_coe L β,
          ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
        dsimp only [τ]
        rw [ENNReal.ofReal_toReal hfin]
  let ge := fun x : Site => ENNReal.ofReal (g x)
  have htest : eLpNorm ge 1 Measure.count + eLpNorm ge 2 Measure.count +
      (∑' v, ENNReal.ofReal (normalizedTwoPoint L β v) * ge v) ≤ ENNReal.ofReal (d ^ (-kg)) :=
    (test_norms (L := L) (β := β) hg).le.trans hgPoly
  have hge : (fun x => (ge x).toReal) = g :=
    funext fun x => ENNReal.toReal_ofReal (hg x)
  have hzχ := (hatχ z hz).2.1
  have hzhalf : chiReal L (atχ z) ≤ χ / 2 := by
    rw [hzχ]
    linarith [(div_le_iff₀ hχ).1 hu]
  have hzlow : x₀ ≤ chiReal L (atχ z) := by rw [hzχ]; exact hz.1
  have hztime : Cbe * entryR L ≤ flowTime L (atχ z) :=
    hCbR (le_max_of_le_right (le_max_right _ _)) z hz
  -- The history `[atχ z, β]`: every intensity there is `atχ` of its susceptibility.
  have hhist (b : ℝ≥0) (hbz : atχ z ≤ b) (hbβ : b ≤ β) :
      chiReal L b ∈ Set.Icc x₀ χ ∧ atχ (chiReal L b) = b := by
    have hy : chiReal L b ∈ Set.Icc x₀ χ := by
      refine ⟨hz.1.trans ?_, ?_⟩
      · rw [← hzχ]
        exact hχmono.monotoneOn ⟨(atχ z).coe_nonneg, hsubr (hatχ z hz).1⟩
          ⟨b.coe_nonneg, hsubr hbβ⟩ hbz
      · exact hχmono.monotoneOn ⟨b.coe_nonneg, hsubr hbβ⟩ ⟨β.coe_nonneg, hβr⟩ hbβ
    refine ⟨hy, ?_⟩
    apply NNReal.eq
    exact hχmono.injOn ⟨(atχ _).coe_nonneg, hsubr (hatχ _ hy).1⟩
      ⟨b.coe_nonneg, hsubr hbβ⟩ (hatχ _ hy).2.1
  have hbtime (b : ℝ≥0) (hbz : atχ z ≤ b) (hbβ : b ≤ β) :
      Cbc * entryR L ≤ flowTime L b := by
    obtain ⟨hy, haty⟩ := hhist b hbz hbβ
    have h := hCbR (le_max_of_le_right (le_max_left _ _)) _ hy
    rwa [haty] at h
  have hβz : atχ z ≤ β := (hatχ z hz).1
  -- The coarse comparison at the endpoint.
  have hcmp := (hwin L hLw).2.2.2.2.1 β hβ (hbtime β hβz le_rfl) hT
  have hcmpβ := hcmp β hβ (hbtime β hβz le_rfl) hT (by
    rw [sub_self, abs_zero]
    exact mul_nonneg hW.le (by
      rw [one_div, Real.log_inv, neg_nonneg]
      exact Real.log_nonpos hd.le (by
        unfold entryJ
        exact inv_le_one_of_one_le₀ (by exact_mod_cast rangeCount_pos hL1))))
  have hG : 0 < G := hcmpβ.1
  let F := d ^ (-ε) * G * u
  let Q := scaledNorm L β (ENNReal.ofReal (q₀ / 2)) g
  let N := normRow i g
  have hF : 0 ≤ F := by
    have hz₀ : 0 < z := (mul_pos (Real.rpow_pos_of_pos hd W) hχ).trans_le hz.1
    dsimp only [F, u]
    positivity
  have hE : 0 ≤ d ^ P := Real.rpow_nonneg hd.le _
  have hdom := norm_row_le hm hρ ge
  have hcr := hcrude L hLc β hβ hs hT (atχ z) hβz hztime hzlow hzhalf ge htest
  rw [hge, hzχ] at hcr
  have hcrudeN : N ≤ 2 * (ENNReal.ofReal (Cc * F * 1) * Q + ENNReal.ofReal (Cc * d ^ P)) :=
    hdom.trans (mul_le_mul_right (by simpa only [F, Q, u, mul_one, mul_assoc] using hcr) 2)
  have hmain : main = ENNReal.ofReal (C * F) * Q := by
    simp only [main, F, Q, mul_assoc]
  constructor
  · rw [hmain]
    simpa only [ENNReal.ofReal_one, mul_one] using
      scale_rate_bound hC.le hF hE
        (show 2 * Cc * 1 ≤ C * 1 by simpa only [mul_one] using hCcC) hCcC hcrudeN
  intro R hR hςq _hVR hgFourier hEnv
  rw [hmain]
  by_cases hsmall : D * (V * R ^ 2) ≤ 1
  · have hσeq : σe = ς := ite_eq_left hςq
    have hVβ : 0 ≤ V := (flowV_pos hβr).le
    have hwindowR (b : ℝ≥0) (hbz : atχ z ≤ b) (hbβ : b ≤ β) :
        flowV L b * R ^ 2 ≤ 1 ∧
        (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L b ≤ (n : ℝ) * R →
          phi L b θ ≤ Cenv * (1 + torusFreqNorm θ * corrLength L b) ^ (-2 + σe) ∧
          (markedKernelHat L b θ).re ≤ Cenv *
            (1 + torusFreqNorm θ * corrLength L b) ^ (-4 + 2 * σe)) := by
      obtain ⟨hy, haty⟩ := hhist b hbz hbβ
      have hχb : 0 < chiReal L b := chiReal_pos (hsubr hbβ)
      have hbT : flowTime L b ≤ entryS0 L := by
        refine le_trans ?_ hT
        exact Real.log_le_log hχb hy.2
      have htime : |flowTime L β - flowTime L b| ≤ W * Real.log (1 / entryJ L) := by
        have h1 : flowTime L b ≤ flowTime L β := Real.log_le_log hχb hy.2
        rw [abs_of_nonneg (sub_nonneg.mpr h1)]
        exact log_window hd hχ hy.1
      have hb := hcmp b (hsub hbβ) (hbtime b hbz hbβ) hbT htime
      have hVb : flowV L b ≤ D * V := by
        refine (flowV_le_of_coarse hcc hCw hd (mul_log_inv_le_one hd) hχ hχb hb.2.2.2.1 hVβ
          hb.2.2.2.2.1 hb.2.2.2.2.2.1 hcmpβ.2.2.2.2.1 hb.2.2.2.2.2.2.1).trans ?_
        exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) hVβ
      refine ⟨(mul_le_mul_of_nonneg_right hVb (sq_nonneg R)).trans ?_, ?_⟩
      · simpa only [mul_assoc] using hsmall
      · simpa only [hσeq, haty] using hEnv _ hy
    have hrf := hfine L hLr β hβ hs hT (atχ z) hβz hztime hzlow hzhalf R hR hwindowR ge htest
      (by simpa only [ge, ENNReal.toReal_ofReal (hg _)] using hgFourier)
    rw [hge, hzχ] at hrf
    exact scale_rate_bound hC.le hF hE
      (mul_le_mul_of_nonneg_right hCrC (Real.sqrt_nonneg _)) hCrC
      (hdom.trans (mul_le_mul_right (by simpa only [F, Q, u, mul_assoc] using hrf) 2))
  · have hgain : 1 ≤ Real.sqrt D * Real.sqrt (V * R ^ 2) := by
      rw [← Real.sqrt_mul hD.le]
      exact Real.one_le_sqrt.mpr (le_of_not_ge hsmall)
    apply scale_rate_bound hC.le hF hE _ hCcC hcrudeN
    calc
      2 * Cc * 1 ≤ 2 * Cc * (Real.sqrt D * Real.sqrt (V * R ^ 2)) :=
        mul_le_mul_of_nonneg_left hgain (by positivity)
      _ = (2 * Cc * Real.sqrt D) * Real.sqrt (V * R ^ 2) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hCcD (Real.sqrt_nonneg _)

end Z6
