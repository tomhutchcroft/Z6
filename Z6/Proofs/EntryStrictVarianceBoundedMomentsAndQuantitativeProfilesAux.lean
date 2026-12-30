module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Defs.Sec7
import Z6.Assembly.EntryPivotalPointwiseInequalities
import Z6.Bridge.Law
import Z6.Foundations.TwoPoint
import Z6.Proofs.EntryDyadicPositivePiecesAux4
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3
import Z6.Proofs.SigmaTransformEqRayleigh
import Z6.Spatial.MarkProfileDerivativeBoundsAux

/-! # Entry strict variance, bounded moments and quantitative profiles: helper lemmas -/

public section

open Classical
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal DiscreteConvolution Topology ComplexConjugate

namespace Z6
namespace Auxiliary2227

open Auxiliary523

private theorem entryStrictVar_real_moment (p : ℕ) (f : (Fin 6 → ℤ) → ℝ≥0∞) (hf : mom p f ≠ ⊤) :
    Summable (fun z => ‖latticeEuclid z‖ ^ (2 * p) * (f z).toReal) ∧
    (∑' z, ‖latticeEuclid z‖ ^ (2 * p) * (f z).toReal) = (mom p f).toReal := by
  unfold mom at hf ⊢
  have hw (z) : (wt p z * f z).toReal = ‖latticeEuclid z‖ ^ (2 * p) * (f z).toReal := by
    rw [ENNReal.toReal_mul, wt, ENNReal.toReal_ofReal (by positivity)]
  constructor
  · simpa only [hw] using ENNReal.summable_toReal hf
  · rw [ENNReal.tsum_toReal_eq (Auxiliary527.ne_top_of_tsum hf)]
    exact tsum_congr fun z => (hw z).symm

private theorem entryStrictVar_norm_add_pow_le (u v : EuclideanSpace ℝ (Fin 6)) (p : ℕ) :
    ‖u + v‖ ^ (2 * p) ≤ 4 ^ p * (‖u‖ ^ (2 * p) + ‖v‖ ^ (2 * p)) := by
  have h := norm_add_le u v
  have h0 := norm_nonneg (u + v)
  have ha := norm_nonneg u
  have hb := norm_nonneg v
  have hm : ‖u + v‖ ≤ 2 * max ‖u‖ ‖v‖ := by
    have := le_max_left ‖u‖ ‖v‖
    have := le_max_right ‖u‖ ‖v‖
    linarith
  have h1 : ‖u + v‖ ^ (2 * p) ≤ (2 * max ‖u‖ ‖v‖) ^ (2 * p) :=
    pow_le_pow_left₀ h0 hm _
  have h2 : (2 * max ‖u‖ ‖v‖) ^ (2 * p) = 4 ^ p * max ‖u‖ ‖v‖ ^ (2 * p) := by
    rw [mul_pow, pow_mul, pow_mul]; norm_num
  have h3 : max ‖u‖ ‖v‖ ^ (2 * p) ≤ ‖u‖ ^ (2 * p) + ‖v‖ ^ (2 * p) := by
    rcases le_total ‖u‖ ‖v‖ with hh | hh
    · rw [max_eq_right hh]; have : 0 ≤ ‖u‖ ^ (2 * p) := by positivity
      linarith
    · rw [max_eq_left hh]; have : 0 ≤ ‖v‖ ^ (2 * p) := by positivity
      linarith
  calc _ ≤ _ := h1
    _ = _ := h2
    _ ≤ _ := mul_le_mul_of_nonneg_left h3 (by positivity)

private theorem entryStrictVar_wt_add_le (p : ℕ) (x y : Fin 6 → ℤ) :
    wt p (x + y) ≤ ENNReal.ofReal (4 ^ p) * (wt p x + wt p y) := by
  unfold wt
  rw [latticeEuclid_add]
  calc _ ≤ ENNReal.ofReal (4 ^ p * (‖latticeEuclid x‖ ^ (2 * p) + ‖latticeEuclid y‖ ^ (2 * p))) :=
        ENNReal.ofReal_le_ofReal (entryStrictVar_norm_add_pow_le _ _ p)
    _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by positivity) (by positivity)]

private theorem entryStrictVar_mom_conv_le (p : ℕ) (f g : (Fin 6 → ℤ) → ℝ≥0∞) :
    mom p (f ⋆ᵣ₊ g) ≤ ENNReal.ofReal (4 ^ p) * (mom p f * ∑' z, g z + (∑' z, f z) * mom p g) := by
  unfold mom
  simp_rw [conv_eq, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  have : ∀ y : Fin 6 → ℤ, ∑' z, wt p z * (f y * g (z - y)) =
      ∑' x, wt p (y + x) * (f y * g x) := fun y => by
    rw [← (Equiv.addLeft y).tsum_eq]
    exact tsum_congr fun x => by simp
  simp_rw [this]
  calc _ ≤ ∑' y, ∑' x, ENNReal.ofReal (4 ^ p) * ((wt p y * f y) * g x + f y * (wt p x * g x)) :=
        tsum_le_tsum fun y => tsum_le_tsum fun x => by
          calc wt p (y + x) * (f y * g x) ≤
                (ENNReal.ofReal (4 ^ p) * (wt p y + wt p x)) * (f y * g x) :=
                mul_le_mul_left (entryStrictVar_wt_add_le p y x) _
            _ = _ := by ring
    _ = _ := by
        simp_rw [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left,
          ENNReal.tsum_mul_right]

private theorem entryStrictVar_triple_moment (p : ℕ) (J μ : (Fin 6 → ℤ) → ℝ≥0∞)
    (hJ : ∑' z, J z = 1) (hμ : ∑' z, μ z = 1)
    {B R : ℝ} (hB : 0 ≤ B) (hR : 0 ≤ R)
    (hJ4 : mom p J ≤ ENNReal.ofReal R) (hμ4 : mom p μ ≤ ENNReal.ofReal (B * R)) :
    mom p (J ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)) ≤
      ENNReal.ofReal (4 ^ p * (R + 4 ^ p * (B * R + B * R))) := by
  have hinner := entryStrictVar_mom_conv_le p μ μ
  have houter := entryStrictVar_mom_conv_le p J (μ ⋆ᵣ₊ μ)
  rw [hμ, mul_one, one_mul] at hinner
  rw [tsum_conv, hμ, hJ, mul_one, mul_one, one_mul] at houter
  have h4 : (0 : ℝ) ≤ 4 ^ p := by positivity
  calc
    _ ≤ ENNReal.ofReal (4 ^ p) * (ENNReal.ofReal R + ENNReal.ofReal (4 ^ p) *
        (ENNReal.ofReal (B * R) + ENNReal.ofReal (B * R))) := by
      refine houter.trans ?_
      gcongr
      exact hinner.trans (by gcongr)
    _ = _ := by
      rw [← ENNReal.ofReal_add (by positivity) (by positivity),
        ← ENNReal.ofReal_mul h4, ← ENNReal.ofReal_add hR (by positivity),
        ← ENNReal.ofReal_mul h4]

theorem entryStrictVar_sigma_moment_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 1 / 2 ≤ flowG L β)
    (hrange : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β)
    (p : ℕ) {B : ℝ} (hB : 0 ≤ B)
    (h4 : twoPointMoment L β (2 * p) ≤ B * corrLength L β ^ (2 * p)) :
    Summable (fun z => ‖latticeEuclid z‖ ^ (2 * p) * sigmaLaw L β z) ∧
      sigmaMoment L β (2 * p) ≤
        2 * (4 ^ p * (1 + 4 ^ p * (B + B))) * corrLength L β ^ (2 * p) := by
  let μ := fun z => ENNReal.ofReal (normalizedTwoPoint L β z)
  let F := JE L ⋆ᵣ₊ (μ ⋆ᵣ₊ μ)
  have hμ (z) : (μ z).toReal = normalizedTwoPoint L β z :=
    ENNReal.toReal_ofReal (normalizedTwoPoint_nonneg L β z)
  have hmass : ∑' z, μ z = 1 := by
    unfold μ
    rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L β)
      (summable_normalizedTwoPoint hβ), tsum_normalizedTwoPoint hβ, ENNReal.ofReal_one]
  have hR : 0 ≤ corrLength L β ^ (2 * p) := (even_two_mul p).pow_nonneg _
  have hJ4 : mom p (JE L) ≤ ENNReal.ofReal (corrLength L β ^ (2 * p)) := by
    unfold mom
    rw [← mul_one (ENNReal.ofReal _), ← tsum_JE hL, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : 0 < interaction L z
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hrange z hz) _)) _
    · simp only [JE, ENNReal.ofReal_of_nonpos (le_of_not_gt hz), mul_zero, le_refl]
  have hμ4 : mom p μ ≤ ENNReal.ofReal (B * corrLength L β ^ (2 * p)) := by
    have hfin : mom p μ ≠ ⊤ := (Auxiliary103.twoPoint_weighted hL hβ (2 * p)).ne
    have he := (entryStrictVar_real_moment p μ hfin).2
    simp_rw [hμ] at he
    calc
      _ = ENNReal.ofReal (twoPointMoment L β (2 * p)) := by
        unfold twoPointMoment
        rw [he, ENNReal.ofReal_toReal hfin]
      _ ≤ _ := ENNReal.ofReal_le_ofReal h4
  have hF := entryStrictVar_triple_moment p (JE L) μ (tsum_JE hL) hmass hB hR hJ4 hμ4
  obtain ⟨hs, he⟩ := entryStrictVar_real_moment p F (hF.trans_lt ENNReal.ofReal_lt_top).ne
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
  have hterm (z) : ‖latticeEuclid z‖ ^ (2 * p) * sigmaLaw L β z ≤
      2 * (‖latticeEuclid z‖ ^ (2 * p) * (F z).toReal) := by
    have hz := (hpiv z).2.2.2.2.2.2.2.1
    rw [← hconv z] at hz
    rw [mul_left_comm (2 : ℝ)]
    exact mul_le_mul_of_nonneg_left
      (hz.trans (mul_le_mul_of_nonneg_right hGinv ENNReal.toReal_nonneg)) (by positivity)
  have hsσ := Summable.of_nonneg_of_le (fun z => mul_nonneg (by positivity)
    (Auxiliary383.sigmaLaw_nonneg' L β hGpos.le z)) hterm (hs.mul_left 2)
  refine ⟨hsσ, ?_⟩
  calc
    _ ≤ ∑' z, 2 * (‖latticeEuclid z‖ ^ (2 * p) * (F z).toReal) :=
      hsσ.tsum_le_tsum hterm (hs.mul_left 2)
    _ = 2 * (mom p F).toReal := by rw [tsum_mul_left, he]
    _ ≤ 2 * ((4 ^ p * (1 + 4 ^ p * (B + B))) * corrLength L β ^ (2 * p)) := by
        refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
        refine ENNReal.toReal_le_of_le_ofReal (mul_nonneg (by positivity) hR) (hF.trans (le_of_eq ?_))
        congr 1
        ring
    _ = _ := (mul_assoc _ _ _).symm

end Auxiliary2227
end Z6
