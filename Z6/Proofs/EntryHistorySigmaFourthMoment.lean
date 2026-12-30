module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Bridge.Law
import Z6.Foundations.TwoPoint
import Z6.Proofs.EntryDyadicPositivePiecesAux4
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3
import Z6.Proofs.SigmaTransformEqRayleigh
import Z6.Spatial.MarkProfileDerivativeBoundsAux

/-!
# Joining-pair fourth moment on the entry history

The pivotal inequality bounds the joining-pair law by twice the convolution of the interaction with
two copies of the normalized two-point law. We use nonnegative series to control its fourth moment
before passing to real sums. The four entry assertions are hypotheses but are not used: the range,
moment and lower G bounds already in the history suffice here.
-/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6

open Auxiliary523

private theorem real_fourth (f : (Fin 6 → ℤ) → ℝ≥0∞) (hf : mom 2 f ≠ ⊤) :
    Summable (fun z => ‖latticeEuclid z‖ ^ 4 * (f z).toReal) ∧
    (∑' z, ‖latticeEuclid z‖ ^ 4 * (f z).toReal) = (mom 2 f).toReal := by
  unfold mom at hf ⊢
  have hw (z) : (wt 2 z * f z).toReal = ‖latticeEuclid z‖ ^ 4 * (f z).toReal := by
    rw [ENNReal.toReal_mul, wt, ENNReal.toReal_ofReal (by positivity)]
  constructor
  · simpa only [hw] using ENNReal.summable_toReal hf
  · rw [ENNReal.tsum_toReal_eq (Auxiliary527.ne_top_of_tsum hf)]
    exact tsum_congr fun z => (hw z).symm

private theorem triple_fourth (J μ : (Fin 6 → ℤ) → ℝ≥0∞)
    (hJ : ∑' z, J z = 1) (hμ : ∑' z, μ z = 1)
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hJ4 : mom 2 J ≤ ENNReal.ofReal R) (hμ4 : mom 2 μ ≤ ENNReal.ofReal (B * R)) :
    mom 2 (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) ≤ ENNReal.ofReal ((8 + 128 * B) * R) := by
  have hinner := mom_conv_le 2 (by decide) le_rfl μ μ
  have houter := mom_conv_le 2 (by decide) le_rfl J (μ ⋆ᵣ₊ μ)
  rw [hμ, mul_one, one_mul] at hinner
  rw [tsum_conv, hμ, hJ, mul_one, mul_one, one_mul] at houter
  calc
    _ ≤ 8 * (ENNReal.ofReal R + 8 * (ENNReal.ofReal (B * R) + ENNReal.ofReal (B * R))) := by
      refine houter.trans ?_
      gcongr
      exact hinner.trans (by gcongr)
    _ = ENNReal.ofReal (8 * (R + 8 * (B * R + B * R))) := by
      rw [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_add hR (by positivity),
        ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 8), ENNReal.ofReal_add (by positivity) (by positivity),
        ENNReal.ofReal_ofNat]
    _ = _ := by congr 1; ring

private theorem sigma_fourth_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 1 / 2 ≤ flowG L β)
    (hrange : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β)
    {B : ℝ} (hB : 0 ≤ B) (h4 : twoPointMoment L β 4 ≤ B * corrLength L β ^ 4) :
    Summable (fun z => ‖latticeEuclid z‖ ^ 4 * sigmaLaw L β z) ∧
      sigmaMoment L β 4 ≤ 2 * (8 + 128 * B) * corrLength L β ^ 4 := by
  let μ := fun z => ENNReal.ofReal (normalizedTwoPoint L β z)
  let F := JE L ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)
  have hμ (z) : (μ z).toReal = normalizedTwoPoint L β z :=
    ENNReal.toReal_ofReal (normalizedTwoPoint_nonneg L β z)
  have hmass : ∑' z, μ z = 1 := by
    unfold μ
    rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L β)
      (summable_normalizedTwoPoint hβ), tsum_normalizedTwoPoint hβ, ENNReal.ofReal_one]
  have hJ4 : mom 2 (JE L) ≤ ENNReal.ofReal (corrLength L β ^ 4) := by
    unfold mom
    rw [← mul_one (ENNReal.ofReal _), ← tsum_JE hL, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : 0 < interaction L z
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hrange z hz) 4)) _
    · simp only [JE, ENNReal.ofReal_of_nonpos (le_of_not_gt hz), mul_zero, le_refl]
  have hμ4 : mom 2 μ ≤ ENNReal.ofReal (B * corrLength L β ^ 4) := by
    have hfin : mom 2 μ ≠ ⊤ := (Auxiliary103.twoPoint_weighted hL hβ 4).ne
    have he := (real_fourth μ hfin).2
    simp_rw [hμ] at he
    calc
      _ = ENNReal.ofReal (twoPointMoment L β 4) := by
        unfold twoPointMoment
        rw [he, ENNReal.ofReal_toReal hfin]
      _ ≤ _ := ENNReal.ofReal_le_ofReal h4
  have hF := triple_fourth (JE L) μ (tsum_JE hL) hmass hB (by positivity) hJ4 hμ4
  obtain ⟨hs, he⟩ := real_fourth F (hF.trans_lt ENNReal.ofReal_lt_top).ne
  have hconv (z) : (F z).toReal =
      (interaction L ⋆ᵣ₊ (normalizedTwoPoint L β ⋆ᵣ₊ normalizedTwoPoint L β)) z := by
    have hf : ∀ z, μ z ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
    have ht : ∑' z, μ z ≠ ⊤ := hmass ▸ ENNReal.one_ne_top
    have hj : ∀ z, JE L z ≠ ⊤ := fun _ => ENNReal.ofReal_ne_top
    have hjr : (fun z => (JE L z).toReal) = interaction L := Auxiliary527.toReal_jE L
    unfold F
    rw [Auxiliary527.conv_toReal hj (Auxiliary527.conv_ne_top ht ht), hjr,
      funext (Auxiliary527.conv_toReal hf hf), funext hμ]
  have hGpos : 0 < flowG L β := lt_of_lt_of_le (by norm_num) hG
  have hGinv : (flowG L β)⁻¹ ≤ 2 := by
    simpa using inv_anti₀ (by norm_num : (0 : ℝ) < 1 / 2) hG
  have hpiv := (entry_pivotal_pointwise_inequalities hL hβ).2.2.2.2.1
  have hterm (z) : ‖latticeEuclid z‖ ^ 4 * sigmaLaw L β z ≤
      2 * (‖latticeEuclid z‖ ^ 4 * (F z).toReal) := by
    have hz := (hpiv z).2.2.2.2.2.2.2.1
    rw [← hconv z] at hz
    rw [mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (hz.trans (mul_le_mul_of_nonneg_right hGinv ENNReal.toReal_nonneg)) (by positivity)
  have hsσ := Summable.of_nonneg_of_le (fun z => mul_nonneg (by positivity)
    (Auxiliary383.sigmaLaw_nonneg' L β hGpos.le z)) hterm (hs.mul_left 2)
  refine ⟨hsσ, ?_⟩
  calc
    _ ≤ ∑' z, 2 * (‖latticeEuclid z‖ ^ 4 * (F z).toReal) :=
      hsσ.tsum_le_tsum hterm (hs.mul_left 2)
    _ = 2 * (mom 2 F).toReal := by rw [tsum_mul_left, he]
    _ ≤ 2 * ((8 + 128 * B) * corrLength L β ^ 4) :=
      mul_le_mul_of_nonneg_left (ENNReal.toReal_le_of_le_ofReal (by positivity) hF) (by norm_num)
    _ = _ := (mul_assoc _ _ _).symm

set_option linter.unusedVariables false in
/-- Its constant can be chosen from K 2 alone, before L. -/
theorem entry_history_sigma_fourth_moment_of_inputs
    (h_entry_calibrated_scalar_slopes :
      ∃ C > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 4 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let lam := flowLambda L β
        let eV (b : ℝ) := vRate L b + 6 * flowLambda L b
        let eS (b : ℝ) := uRate L b + flowLambda L b / 2
        let aV := gRate L β + vRate L β / 3
        let aS := gRate L β + uRate L β
        0 < lam ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ eV (Set.Ici 0) β ∧ DifferentiableWithinAt ℝ eS (Set.Ici 0) β ∧
        |aV| + |aS| ≤ C * entryJ L ∧
        |timeDeriv L eV β + (1 + aV) * eV β| +
          |timeDeriv L eS β + (1 + aS) * eS β| ≤ δ * lam / 4 + C * lam ^ 2 ∧
        timeDeriv L (flowLambda L) β = (2 * vRate L β - 3 * uRate L β) * lam ∧
        |gRate L β / lam + 3| + |vRate L β / lam + 6| + |uRate L β / lam + 1 / 2| +
          |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| ≤ δ / 4)
    (h_entry_quarter_window_positive_loss_bounds :
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → EntryPositiveLosses L)
    (h_entry_strict_variance_bounded_moments_and_quantitative_profiles :
      ∃ Cb c Ce Cabs : ℝ, 0 < Cb ∧ 0 < c ∧ 0 < Ce ∧ 0 < Cabs ∧
      ∀ (Klook : ℝ) (momentOrder profileOrder : ℕ), 0 ≤ Klook →
      ∃ Cprofile Cmark : ℝ, 0 < Cprofile ∧ 0 < Cmark ∧
      ∃ Cform Cmom : ℕ → ℝ,
      ∀ ε > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        Cb * entryR L ≤ entryS0 L / 32 ∧
        EntryStrictVariance Ce L ∧ EntryBoundedEnergy Cb Cabs L ∧ EntryWeakThreeHalves Cb Cabs L ∧
        EntryOperatorProfiles Cb Cabs Klook Cprofile L ∧
        EntryCycleProfiles Klook profileOrder Cprofile Cmark Cform L ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 4 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
        let lam := flowLambda L β
        let j := entryJ L
        let χ := chiReal L β
        let ζ := zetaReal L β
        let ξ := corrLength L β
        0 < lam ∧ 0 < χ ∧ 0 < ζ ∧ 0 < ξ ∧ 0 < entryQJ L ∧
        c * j ≤ lam ∧ lam ≤ Cabs * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (ε * lam) ∧
        |flowB L β - 1| ≤ ε ∧ |lam / (continuumC4 / entryQJ L ^ 3) - 1| ≤ ε ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * normalizedTwoPoint L β z) ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ (2 * k) * sigmaLaw L β z) ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
        (entryS0 L / 2 ≤ flowTime L β → entryS0 L / 4 ≤ flowTime L β - Klook * Real.log (1 / j)))
    (h_entry_provisional_bounds_start_strictly : ∀ (δ M : ℝ)
      (hδ : 0 < δ) (hδmax : δ ≤ 1e-5) (hM : 2 ≤ M),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        ProvisionalBounds L δ M (entryS0 L) (entryS0 L) ∧
        (∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = entryS0 L) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → flowTime L β = entryS0 L →
          let lam := flowLambda L β
          0 < lam ∧ DifferentiableWithinAt ℝ (flowLambda L) (Set.Ici 0) β ∧
          |gRate L β / lam + 3| < δ ∧
          |vRate L β / lam + 6| < δ ∧
          |timeDeriv L (flowLambda L) β / lam ^ 2 + 21 / 2| < δ ∧
          eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) < ENNReal.ofReal lam ∧
          flowB L β < M)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) :
    ∃ Cσ : ℝ, ∀ (L : ℕ) (T : ℝ), EntryHistory L δ M c₀ K K' T → EntrySigmaFourthMoment Cσ L := by
  refine ⟨2 * (8 + 128 * |K 2|), ?_⟩
  intro L T hist β hβ hlo hhi
  rcases Nat.eq_zero_or_pos L with rfl | hL
  · simp only [Auxiliary829.sigma_zero_left, mul_zero, summable_zero, sigmaMoment,
      tsum_zero, true_and]
    positivity
  obtain ⟨hG, -, -, -, -, hrange, hmom, -⟩ := hist.2 β hβ hlo hhi
  apply sigma_fourth_bound hL hβ hG hrange (abs_nonneg (K 2))
  exact (hmom 2).trans (mul_le_mul_of_nonneg_right (le_abs_self _)
    (by positivity : 0 ≤ corrLength L β ^ 4))

end Z6
