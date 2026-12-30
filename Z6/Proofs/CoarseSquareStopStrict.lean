module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.ExplorationScore
import Z6.Assembly.SpatialMomentFlow
import Z6.Assembly.StoppedHistoryAvailability
import Z6.Assembly.StoppedHistoryComparisons
import Z6.Assembly.StoppedPositiveLossBounds
import Z6.Assembly.StoppedRangeSmallness
import Z6.Assembly.StoppedScalarRatios
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.StoppedScaleWindow
import Z6.Foundations.FlowVariables
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.PhiTimeDerivativeRayleighAux
import Z6.Proofs.SquareDiagramProfileRateAux

/-!
# Strict improvement of the coarse square stop

Use a logarithmic window, the reciprocal profile on a slowly growing ball, and the primitive
boundary bound over the window.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate DiscreteConvolution

namespace Z6
namespace Auxiliary1192

-- On the entry interval the interaction range is bounded by ξ itself.
private theorem entry_sigma {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (hist : EntryHistory L δ M c₀ K K' T) :
    EntrySigmaFourthMoment (2 * (72 * (|K 2| + 1) + 64)) L := by
  intro β hβ hhalf hstart
  obtain ⟨hG, _, _, hb, _, hrange, hm, _⟩ := hist.2 β hβ hhalf hstart
  let ξ := corrLength L β
  let D := |K 2| + 1
  let S := 2 * (72 * D + 64)
  have hD : 0 < D := by dsimp [D]; positivity
  have hμ : twoPointMoment L β 4 ≤ D * ξ ^ 4 :=
    (hm 2).trans (mul_le_mul_of_nonneg_right
      ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
        (pow_nonneg (corrLength_nonneg L β) 4))
  have hβ₀ : 0 < β := by exact_mod_cast (show (0 : ℝ) < β by linarith)
  obtain ⟨hμsummable, hsum, _⟩ := spatial_moment_flow hL hβ₀ hβ 4
  let τ := twoPoint L β
  let J : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => ENNReal.ofReal (interaction L z)
  let χ := chiReal L β
  let G := flowG L β
  let X := ENNReal.ofReal χ
  have hβr : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hβr
  have hGpos : 0 < G := by linarith
  have hX : ∑' z, τ z = X := by
    change (∑' z, twoPoint L β z) = ENNReal.ofReal (chiReal L β)
    rw [tsum_twoPoint, chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have hJmass : ∑' z, J z = 1 := by
    dsimp only [J]
    rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
      (Bridge.summable_interaction L), Auxiliary269.tsum_interaction_eq_one hL, ENNReal.ofReal_one]

  have hJmom : Auxiliary523.mom 2 J ≤ ENNReal.ofReal (ξ ^ 4) := by
    unfold Auxiliary523.mom
    rw [← mul_one (a := ENNReal.ofReal (ξ ^ 4)), ← hJmass, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun z => ?_
    by_cases hz : 0 < interaction L z
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal
        (pow_le_pow_left₀ (norm_nonneg _) (hrange z hz) 4)) _
    · simp [J, ENNReal.ofReal_eq_zero.mpr (le_of_not_gt hz)]
  have hτμ (z) : τ z = X * ENNReal.ofReal (normalizedTwoPoint L β z) := by
    have hfin : τ z ≠ ⊤ := ne_top_of_le_ne_top (susceptibility_lt_top hβ).ne
      ((le_tsum τ z).trans_eq (tsum_twoPoint L β))
    rw [← ENNReal.ofReal_mul hχ.le]
    have he : χ * normalizedTwoPoint L β z = (τ z).toReal := by
      unfold normalizedTwoPoint
      exact mul_div_cancel₀ _ hχ.ne'
    rw [he, ENNReal.ofReal_toReal hfin]
  have hτmom : Auxiliary523.mom 2 τ ≤ ENNReal.ofReal (χ * (D * ξ ^ 4)) := by
    have he : Auxiliary523.mom 2 τ = X * ENNReal.ofReal (twoPointMoment L β 4) := by
      unfold Auxiliary523.mom Auxiliary523.wt twoPointMoment
      rw [ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (pow_nonneg (norm_nonneg _) _)
        (normalizedTwoPoint_nonneg L β z)) hμsummable, ← ENNReal.tsum_mul_left]
      apply tsum_congr
      intro z
      rw [hτμ, ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _)]
      ac_rfl
    rw [he, ENNReal.ofReal_mul hχ.le]
    exact mul_le_mul_right (ENNReal.ofReal_le_ofReal hμ) _
  let joined := (τ ⋆ᵣ₊ J) ⋆ᵣ₊ τ
  have hjoin (z) : joined z = ∑' a, ∑' d, τ a * J d * τ (z-a-d) := by
    rw [show joined = (τ ⋆ᵣ₊ J) ⋆ᵣ₊ τ from rfl, Auxiliary523.conv_assoc, Auxiliary523.conv_eq]
    apply tsum_congr
    intro x
    rw [Auxiliary523.conv_eq, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun d => by simp only [mul_assoc]
  have hconv := Auxiliary523.mom_conv_le 2 (by decide) le_rfl τ J
  rw [hX, hJmass, mul_one] at hconv
  have hconv' := Auxiliary523.mom_conv_le 2 (by decide) le_rfl (τ ⋆ᵣ₊ J) τ
  rw [Auxiliary523.tsum_conv, hX, hJmass, mul_one] at hconv'
  have hB : Auxiliary523.mom 2 joined ≤
      ENNReal.ofReal ((72 * D + 64) * ξ ^ 4 * χ ^ 2) := by
    calc
      _ ≤ 8 * (8 * (ENNReal.ofReal (χ * (D * ξ ^ 4)) *
        1 + X * ENNReal.ofReal (ξ ^ 4)) * X + X *
        ENNReal.ofReal (χ * (D * ξ ^ 4))) := by
          refine hconv'.trans ?_
          rw [mul_one]
          gcongr
          exact hconv.trans (by gcongr)
      _ = ENNReal.ofReal (8 * (8 * (χ * (D * ξ ^ 4) + χ * (ξ ^ 4)) *
        χ + χ * (χ * (D * ξ ^ 4)) )) := by
          rw [mul_one]
          dsimp only [X]
          repeat' first
          | rw [ENNReal.ofReal_mul (by positivity)]
          | rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          simp only [ENNReal.ofReal_ofNat]
      _ = _ := by congr 1; ring
  have hfin : Auxiliary523.mom 2 joined < ⊤ := hB.trans_lt ENNReal.ofReal_lt_top
  let f : (Fin 6 → ℤ) → ℝ := fun z => (Auxiliary523.wt 2 z * joined z).toReal
  have hfs : Summable f := ENNReal.summable_toReal hfin.ne
  have hχG : 0 ≤ G * χ ^ 2 := by positivity
  have hderiv (z) :
      0 ≤ derivWithin (fun b : ℝ => (twoPoint L b.toNNReal z).toReal) (Ici 0) β ∧
      derivWithin (fun b : ℝ => (twoPoint L b.toNNReal z).toReal) (Ici 0) β ≤ (joined z).toReal := by
    have hd := (Auxiliary825.twoPoint_derivative hL hβ z).derivWithin
      (uniqueDiffOn_Ici 0 β β.coe_nonneg)
    have hf : joined z < ⊤ := by
      have hm : (∑' x, (τ ⋆ᵣ₊ J) x) = X := by
        rw [Auxiliary523.tsum_conv, hX, hJmass, mul_one]
      refine (le_tsum joined z).trans_lt ?_
      change (∑' x, ((τ ⋆ᵣ₊ J) ⋆ᵣ₊ τ) x) < ⊤
      rw [Auxiliary523.tsum_conv, hm, hX]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top
    rw [hd]
    exact ⟨ENNReal.toReal_nonneg, ENNReal.toReal_mono hf.ne (by
      rw [hjoin]
      exact Auxiliary825.joining_upper hβ z)⟩
  have hterm (z) : ‖latticeEuclid z‖ ^ 4 * sigmaLaw L β z ≤ f z / (G * χ ^ 2) := by
    unfold sigmaLaw
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by
      simpa only [f, Auxiliary523.wt, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _)]
        using mul_le_mul_of_nonneg_left (hderiv z).2 (pow_nonneg (norm_nonneg _) 4)) hχG
  refine ⟨hsum, ?_⟩
  have hreal : ∑' z, f z ≤ (72 * D + 64) * ξ ^ 4 * χ ^ 2 := by
    rw [← ENNReal.tsum_toReal_eq (fun z =>
      ((le_tsum (fun z => Auxiliary523.wt 2 z * joined z) z).trans_lt hfin).ne)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hB
  calc
    _ ≤ (∑' z, f z) / (G * χ ^ 2) := by
      rw [← tsum_div_const]
      exact hsum.tsum_le_tsum hterm (hfs.div_const _)
    _ ≤ ((72 * D + 64) * ξ ^ 4 * χ ^ 2) / (G * χ ^ 2) :=
      div_le_div_of_nonneg_right hreal (by positivity)
    _ ≤ S * ξ ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      calc
        _ = (S * ξ ^ 4) * ((1/2) * χ ^ 2) := by dsimp only [S]; ring
        _ ≤ _ := by gcongr

private theorem entryTime_tendsto : Tendsto entryS0 atTop atTop := by
  refine tendsto_atTop_mono (fun L => ?_)
    (tendsto_log_rangeCount.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  rw [entryS0_eq]
  nlinarith [sq_nonneg (Real.log (rangeCount L) - 1)]

private theorem coupling_scales {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L) (hb : (1 / 2 : ℝ) ≤ β)
    {d t c₀ c A m : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hc₀ : 0 < c₀) (hc : 0 < c)
    (hdβ : d = flowLambda L β) (htβ : t = flowTime L β)
    (ht : entryS0 L ≤ t) (hrecip : d⁻¹ ≤ c₀⁻¹ * (rangeCount L : ℝ) + 11 * t)
    (hA : A = c₀⁻¹ + 44) (hm : m = min 1 (continuumC4 * (c ^ 2 / 4) ^ 2))
    (hlarge : A ^ 2 / m ≤ t / 2)
    (hg : c * d ^ (0.287 : ℝ) ≤ flowG L β) (hv : (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β) :
    Real.exp (entryS0 L / 2) / chiReal L β ≤ A * d ∧
    0 < corrLength L β ∧ d ^ (-(1 / 1000000 : ℝ)) ≤ Real.pi * corrLength L β := by
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hm0 : 0 < m := by rw [hm]; positivity
  have hA0 : 0 < A := by rw [hA]; positivity
  have hcR : 0 < (rangeCount L : ℝ) := by exact_mod_cast rangeCount_pos hL
  have hRange : (rangeCount L : ℝ) ≤ Real.exp (t / 4) := by
    rw [← Real.exp_log hcR, Real.exp_le_exp]
    rw [entryS0_eq] at ht
    nlinarith [sq_nonneg (Real.log (rangeCount L) - 1)]
  have htE : t ≤ 4 * Real.exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
  have hinv : d⁻¹ ≤ A * Real.exp (t / 4) := by
    refine hrecip.trans ?_
    rw [hA, add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left hRange (by positivity))
      (by linarith only [htE])
  have ht0 : 0 ≤ t := le_trans (by rw [entryS0_eq]; positivity) ht
  have hχ : chiReal L β = Real.exp t := by rw [htβ, exp_flowTime hβ]
  have hentry : Real.exp (entryS0 L / 2) / chiReal L β ≤ A * d := by
    rw [hχ, ← Real.exp_sub]
    have h := (inv_le_iff_one_le_mul₀ hd).1 hinv
    have h' : Real.exp (-(t / 4)) ≤ A * d := by
      rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
      convert h using 1
      ring
    exact (Real.exp_le_exp.2 (by linarith)).trans h'
  have hG : c * Real.sqrt d ≤ flowG L β := by
    rw [Real.sqrt_eq_rpow]
    exact (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) hc.le).trans hg
  have hV : c ^ 2 / 4 * d ≤ flowV L β := calc
    _ = (1 / 2 : ℝ) ^ 2 * (c * Real.sqrt d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hd.le]; ring
    _ ≤ _ := (by gcongr)
    _ ≤ _ := hv
  have hSpos : 0 < flowS L β := flowS_pos hL (by linarith) hβ
  have hS3 : continuumC4 * (c ^ 2 / 4) ^ 2 * d ≤ flowS L β ^ 3 := by
    have he : d * flowS L β ^ 3 = continuumC4 * flowV L β ^ 2 := by
      rw [hdβ, flowLambda]
      field_simp
    have hh := pow_le_pow_left₀ (by positivity : 0 ≤ c ^ 2 / 4 * d) hV 2
    rw [mul_pow] at hh
    apply le_of_mul_le_mul_left (a := d) _ hd
    rw [he]
    convert mul_le_mul_of_nonneg_left hh hC4.le using 1
    ring
  have hS : m * d ≤ flowS L β := by
    have hm1 : m ≤ 1 := hm ▸ min_le_left _ _
    have hmC : m ≤ continuumC4 * (c ^ 2 / 4) ^ 2 := hm ▸ min_le_right _ _
    have hbase : 0 ≤ m * d := by positivity
    have hmd : m * d ≤ 1 := (mul_le_mul hm1 hd1 hd.le zero_le_one).trans_eq (one_mul _)
    have hcube : (m * d) ^ 3 ≤ flowS L β ^ 3 := calc
      _ = (m * d) ^ 2 * (m * d) := by ring
      _ ≤ 1 * (m * d) := by gcongr; simpa using pow_le_pow_left₀ hbase hmd 2
      _ ≤ _ := by rw [one_mul]; exact (mul_le_mul_of_nonneg_right hmC hd.le).trans hS3
    exact (pow_le_pow_iff_left₀ hbase hSpos.le (by decide : 3 ≠ 0)).1 hcube
  have hχd : d⁻¹ ^ 2 ≤ m * chiReal L β := by
    have hExp : t / 2 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
    have hE : A ^ 2 ≤ m * Real.exp (t / 2) :=
      ((div_le_iff₀ hm0).1 (hlarge.trans hExp)).trans_eq (mul_comm _ _)
    calc
      _ ≤ (A * Real.exp (t / 4)) ^ 2 := pow_le_pow_left₀ (inv_nonneg.mpr hd.le) hinv 2
      _ = A ^ 2 * Real.exp (t / 4) ^ 2 := by ring
      _ ≤ (m * Real.exp (t / 2)) * Real.exp (t / 4) ^ 2 := by gcongr
      _ = _ := by
        rw [hχ, ← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
        congr 2
        push_cast
        ring
  have hξ2 : d⁻¹ ≤ corrLength L β ^ 2 := by
    rw [corrLength_sq, show xiSqReal L β = flowS L β * chiReal L β by
      rw [flowS]; exact (div_mul_cancel₀ _ (chiReal_pos hβ).ne').symm]
    calc
      _ = d * d⁻¹ ^ 2 := by field_simp
      _ ≤ d * (m * chiReal L β) := by gcongr
      _ ≤ _ := by
        rw [← mul_assoc, mul_comm d m]
        exact mul_le_mul_of_nonneg_right hS (chiReal_pos hβ).le
  have hξ0 := corrLength_nonneg L β
  have hξ : 0 < corrLength L β := by
    by_contra! hn
    rw [le_antisymm hn hξ0, zero_pow (by decide : 2 ≠ 0)] at hξ2
    exact (inv_pos.mpr hd).not_ge hξ2
  refine ⟨hentry, hξ, ?_⟩
  have hpow : d ^ (-(1 / 1000000 : ℝ)) ≤ corrLength L β := by
    apply (pow_le_pow_iff_left₀ (by positivity) hξ0 (by decide : 2 ≠ 0)).1
    rw [← Real.rpow_mul_natCast hd.le]
    refine le_trans ?_ hξ2
    rw [← Real.rpow_neg_one]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  exact hpow.trans (by nlinarith [Real.pi_gt_three])

private theorem small_powers {τ : ℝ} (hτ : 0 < τ) (R C : ℝ) :
    ∃ η > (0 : ℝ), ∀ d : ℝ, 0 < d → d < η → d < 1 ∧
      R ≤ d ^ (-(1 / 2000000 : ℝ)) ∧ C * d ^ (1 / 4000000 : ℝ) < τ := by
  have lim (q : ℝ) (hq : 0 < q) (B : ℝ) :
      Tendsto (fun d : ℝ => B * d ^ q) (𝓝 0) (𝓝 0) := by
    have h := (Real.continuousAt_rpow_const (0 : ℝ) q (Or.inr hq.le)).tendsto.const_mul B
    simpa only [Real.zero_rpow hq.ne', mul_zero] using h
  have hev := ((lim (1 / 2000000) (by norm_num) R).eventually (gt_mem_nhds zero_lt_one)).and
    ((lim (1 / 4000000) (by norm_num) C).eventually (gt_mem_nhds hτ))
  obtain ⟨r, hr, hr'⟩ := Metric.eventually_nhds_iff.mp hev
  refine ⟨min 1 r, lt_min zero_lt_one hr, fun d hd h => ?_⟩
  obtain ⟨hd1, hdr⟩ := lt_min_iff.mp h
  obtain ⟨hcut, hsmall⟩ := hr' (y := d) (by simpa [Real.dist_eq, abs_of_pos hd] using hdr)
  refine ⟨hd1, ?_, hsmall⟩
  rw [Real.rpow_neg hd.le, ← one_div, le_div_iff₀ (by positivity)]
  exact hcut.le

-- The scalar estimate applies on the whole cutoff ball.
private theorem ball_bound {d R C : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hC : 0 < C)
    (hR : R < d ^ (-(1 / 1000000 : ℝ))) :
    max 1 R ≤ 4 * d ^ (-(1 / 128 : ℝ)) ∧
    C * max 1 R ^ 4 * Real.sqrt d ≤ C * d ^ (2 / 100000 : ℝ) := by
  have hR' : max 1 R ≤ d ^ (-(1 / 1000000 : ℝ)) := by
    refine max_le ?_ hR.le
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hd hd1
      (by norm_num : -(1 / 1000000 : ℝ) ≤ 0)
  constructor
  · refine hR'.trans ((Real.rpow_le_rpow_of_exponent_ge hd hd1
      (by norm_num : -(1 / 128 : ℝ) ≤ -(1 / 1000000 : ℝ))).trans ?_)
    exact le_mul_of_one_le_left (by positivity) (by norm_num)
  · calc
      _ ≤ C * (d ^ (-(1 / 1000000 : ℝ))) ^ 4 * Real.sqrt d := by gcongr
      _ ≤ _ := by
        rw [mul_assoc, Real.sqrt_eq_rpow, ← Real.rpow_mul_natCast hd.le, ← Real.rpow_add hd]
        exact mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) hC.le

end Auxiliary1192

open Auxiliary1192

set_option linter.unusedVariables false in
theorem coarse_square_stop_strict_of_inputs
    (h_stopped_fourier_square_tail : ∀ (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      EntryOperatorProfiles Cb CopAbs Klook Cop L →
      ∀ βs β : ℝ≥0, βs < β → (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L βs → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      open Classical in
      let Mark := Set (Fin 6 → ℤ) → ℂ
      let op := F22.clusterOperatorNorm L
      let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
      let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
      let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
      let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
      let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
        twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
      let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
      let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
      let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
      let stopped (b : ℝ≥0) := |ratio b - 1| ≤ τ ∧ pstop b ≤ 1 / 16 ∧ fstop b ≤ 1 / 100
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L b → flowTime L b ≤ flowTime L β → stopped b) →
      let h := flowTime L β - flowTime L βs
      let ε := ⨆ b : Set.Icc βs β, boundaryMass L b
      ε < ⊤ ∧ (∫⁻ k in {k | R₀ * Real.exp (h / 2) ≤ torusFreqNorm k * corrLength L β},
        ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal
          (C * (Real.exp (-h / 3) + Real.exp (entryS0 L / 2) / chiReal L β + ε.toReal / flowG L β)))
    (h_scalar_fourier_profile_comparison : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (Cσ : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      EntrySigmaFourthMoment Cσ L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ θ : UnitAddTorus (Fin 6),
      let d := flowLambda L β
      let R := max 1 (torusFreqNorm θ * corrLength L β)
      R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
      let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
      let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
      let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
      let ψ (θ : UnitAddTorus (Fin 6)) := profilePsi
        (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)))
      Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
      |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d ∧
      |a β - 1| ≤ C * R ^ 4 * d * Real.log (1 / d) ∧
      ψ θ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ θ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ θ)
    (h_primitive_boundary_mass_estimates : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      EntryOperatorProfiles Cb CopAbs Klook Cop L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      let d := flowLambda L β
      boundaryMass L β ≤ ENNReal.ofReal (C * d ^ (3 / 5 : ℝ)) ∧
      boundaryMass L β ≤ ENNReal.ofReal (C * flowG L β * d ^ (1 / 8 : ℝ)))
    (τ R₀ : ℝ) (hτ : 0 < τ) (hR₀ : 0 < R₀)
    (hcut : (1 / (1 + R₀ ^ 2 / 12)) ^ 2 < 1 / 1000)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cb CopAbs Klook Cop : ℝ) :
  ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntryOperatorProfiles Cb CopAbs Klook Cop L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let op := F22.clusterOperatorNorm L
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let perp (b : ℝ≥0) k (f : Mark) := f - markProjection L b k f
    let left (b : ℝ≥0) k (f : Mark) := perp b k (B b f)
    let both (b : ℝ≥0) k (f : Mark) := left b k (perp b k f)
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let ratio (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b / flowLambda L b
    let pstop (b : ℝ≥0) := ⨆ k, op b k (both b k)
    let fstop (b : ℝ≥0) := ⨆ k, ⨆ (_ : R₀ ≤ torusFreqNorm k * corrLength L b), op b k (B b)
    let stopped (b : ℝ≥0) := |ratio b - 1| ≤ τ ∧ pstop b ≤ 1 / 16 ∧ fstop b ≤ 1 / 100
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L b → flowTime L b ≤ flowTime L β → stopped b) →
    |ratio β - 1| < τ := by
  obtain ⟨Ct, hCt, Lt, tail⟩ := h_stopped_fourier_square_tail τ R₀ hτ hR₀ hcut
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  obtain ⟨Cp, hCp, Lp, profile⟩ := h_scalar_fourier_profile_comparison
    δ M c₀ K K' hδ hc₀ hc₀₁ (2 * (72 * (|K 2| + 1) + 64))
  obtain ⟨Cbnd, hCbnd, Lb, boundary⟩ := h_primitive_boundary_mass_estimates
    δ M c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs Klook Cop
  obtain ⟨c, hc, Ctime, hCtime, Cw, hCw, _, _, Lw, window⟩ :=
    stopped_scale_window_of_inputs stopped_reciprocal_coupling stopped_scalar_ratios
      stopped_growth_lower_bound @exploration_score stopped_history_comparisons
      stopped_history_availability stopped_positive_loss_bounds stopped_range_smallness
      (1 / 1000000) 1 (by norm_num) (by norm_num) δ M c₀ K K' hc₀ hc₀₁
  let A := c₀⁻¹ + 44
  let m := min 1 (continuumC4 * (c ^ 2 / 4) ^ 2)
  let D := ∫ w : EuclideanSpace ℝ (Fin 6), profilePsi w ^ (7 / 2 : ℝ)
  have hD : 0 ≤ D := integral_nonneg fun w => by dsimp [profilePsi]; positivity
  let B := Ct * (1 + A + 2 * Cbnd * (1 + Cw))
  let C := ((4 * (Real.pi ^ 3 / 6) * Cp + 4 * D) / (2 * Real.pi) ^ 6 + B) / continuumC4
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 < B := by dsimp [B]; positivity
  have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
  -- Choose L after fixing every constant in the normalized error bound.
  obtain ⟨η, hη, hsmall⟩ := small_powers hτ R₀ C
  obtain ⟨L₁, hlargeL⟩ := eventually_atTop.1 (entryTime_tendsto.eventually_ge_atTop
    (max (1 + Ctime / η) (2 * (A ^ 2 / m))))
  refine ⟨max (max Lt Lp) (max (max Lb Lw) (max L₁ 1)), ?_⟩
  intro L hL T hist op β hβ ht hT Mark opNorm B₀ perp left both square ratio pstop fstop stopped hstop
  simp only [max_le_iff] at hL
  obtain ⟨⟨hLt, hLp⟩, ⟨hLb, hLw⟩, hL₁, hL1⟩ := hL
  have hbcrit : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hs₀ : 0 ≤ entryS0 L := by rw [entryS0_eq]; positivity
  have hhalf : entryS0 L / 2 ≤ flowTime L β := by linarith
  obtain ⟨recip, win, basic⟩ := window L hLw T hist
  obtain ⟨hb, -, htime, hg, hv, -⟩ := basic β hβ hhalf hT
  have βpos : 0 < β := by exact_mod_cast (show (0 : ℝ) < β by linarith)
  let d := flowLambda L β
  let Ω := d ^ (-(1 / 1000000 : ℝ))
  have hd : 0 < d := flowLambda_pos hL1 (by exact_mod_cast βpos) hbcrit
  have hdη : d < η := by
    have hlate := (le_max_left _ _).trans ((hlargeL L hL₁).trans ht)
    by_contra! hn
    have hw := div_le_div_of_nonneg_left hCtime.le hη hn
    change flowTime L β ≤ Ctime / d at htime
    linarith
  obtain ⟨hdlt, hp, hstrict⟩ := hsmall d hd hdη
  have hd1 := hdlt.le
  have hpows (r : ℝ) (hr : (1 / 4000000 : ℝ) ≤ r) :
      d ^ r ≤ d ^ (1 / 4000000 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hd hd1 hr
  obtain ⟨x, hx, hxb, hxTime⟩ := Auxiliary269.exists_entry_time hL1 hβ ht
  let β₀ : ℝ≥0 := ⟨x, by linarith⟩
  have hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.2 (show β₀ ≤ β from hxb)).trans_lt hβ
  have hβ₀time : flowTime L β₀ = entryS0 L := hxTime
  have hlower := (hist.2 β₀ hβ₀ (by rw [hβ₀time]; linarith) hβ₀time.le).2.1
  have hinv := (recip β₀ hβ₀ hβ₀time β hβ ht hT).1.2
  have hinv' : d⁻¹ ≤ c₀⁻¹ * (rangeCount L : ℝ) + 11 * flowTime L β := by
    have hj := entryJ_pos hL1
    have hcoup := (inv_le_inv₀ ((mul_pos hc₀ hj).trans_le hlower) (mul_pos hc₀ hj)).2 hlower
    rw [mul_inv, show (entryJ L)⁻¹ = (rangeCount L : ℝ) by simp [entryJ]] at hcoup
    have hslope := mul_le_mul_of_nonneg_right (show 21 / 2 + δ ≤ (11 : ℝ) by linarith)
      (sub_nonneg.mpr ht)
    have hle := mul_le_mul_of_nonneg_left (sub_le_self (flowTime L β) hs₀) (by norm_num : (0 : ℝ) ≤ 11)
    change d⁻¹ ≤ _ + _ at hinv
    exact hinv.trans (add_le_add hcoup (hslope.trans hle))
  have hlarge : A ^ 2 / m ≤ flowTime L β / 2 := by
    linarith [(le_max_right _ _).trans ((hlargeL L hL₁).trans ht)]
  obtain ⟨hentry, hξ, hΩξ⟩ := coupling_scales hL1 hbcrit hb hd hd1 hc₀ hc rfl rfl ht hinv'
    (A := A) (m := m) rfl rfl hlarge hg hv
  obtain ⟨-, -, -, compare, βs, hsb, hsTime, hsEq⟩ := win β hβ ht hT
  have hlog : Real.log (1 / d) = -Real.log d := by rw [one_div, Real.log_inv]
  have hlogpos : 0 < Real.log (1 / d) := Real.log_pos ((lt_div_iff₀ hd).2 (by linarith))
  have hslt : βs < β := hsb.lt_of_ne (by
    intro he; rw [he] at hsEq; linarith)
  -- Use the stops only in the tail estimate.
  have htBound := tail L hLt T hist op βs β hslt hβ hsTime ht hT hstop

  let h := flowTime L β - flowTime L βs
  let ε := ⨆ b : Icc βs β, boundaryMass L b
  have hh : h = (1 / 1000000 : ℝ) * Real.log (1 / d) := by dsimp [h]; linarith
  have hdecay : Real.exp (-h / 3) = d ^ (1 / 3000000 : ℝ) := by
    rw [hh, hlog, Real.rpow_def_of_pos hd]; congr 1; ring
  have hcutoff : R₀ * Real.exp (h / 2) ≤ Ω := by
    have he : Real.exp (h / 2) = d ^ (-(1 / 2000000 : ℝ)) := by
      rw [hh, hlog, Real.rpow_def_of_pos hd]; congr 1; ring
    rw [he, show Ω = d ^ (-(1 / 2000000 : ℝ) + -(1 / 2000000 : ℝ)) by
      dsimp only [Ω]; congr 1; norm_num, Real.rpow_add hd]
    gcongr
  have hdlog : d * Real.log (1 / d) ≤ 1 := by
    have hv := (mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos (by positivity : 0 < 1 / d)) hd.le)
    have he : d * (1 / d - 1) = 1 - d := by field_simp
    linarith
  have hgpos : 0 < flowG L β := (mul_pos hc (by positivity)).trans_le hg
  -- The primitive boundary estimate uses G at each earlier time.
  -- Compare it to the endpoint G before taking the supremum.
  have hε : ε.toReal / flowG L β ≤ 2 * Cbnd * (1 + Cw) * d ^ (1 / 8 : ℝ) := by
    apply (div_le_iff₀ hgpos).2
    have he : ε ≤ ENNReal.ofReal ((2 * Cbnd * (1 + Cw) * d ^ (1 / 8 : ℝ)) * flowG L β) := by
      refine iSup_le fun b => ?_
      have hbc := (ENNReal.coe_le_coe.2 b.2.2).trans_lt hβ
      have hbcr : ENNReal.ofReal (b.1 : ℝ) < criticalIntensity L := by simpa using hbc
      have hbelow := Auxiliary269.time_mono b.2.2 (susceptibility_lt_top hβ).ne
      have habove := Auxiliary269.time_mono b.2.1 (susceptibility_lt_top hbc).ne
      have hwind := compare b.1 b.2.2 (by linarith only [habove, hsEq])
      have hGb : flowG L b.1 ≤ (1 + Cw) * flowG L β := by
        have ht' := (abs_le.mp hwind.2.1).2
        have hle := mul_le_mul_of_nonneg_left hdlog hCw.le
        have hle' : flowG L b.1 / flowG L β ≤ 1 + Cw := by
          change flowG L b.1 / flowG L β - 1 ≤ Cw * d * Real.log (1 / d) at ht'
          rw [mul_assoc] at ht'
          linarith only [ht', hle]
        exact (div_le_iff₀ hgpos).1 hle'
      have bhalf := hsTime.trans habove
      obtain ⟨hb₁, -⟩ := basic b.1 hbc bhalf (hbelow.trans hT)
      have hdb := flowLambda_pos hL1 (by linarith only [hb₁]) hbcr
      have hDb : flowLambda L b.1 ^ (1 / 8 : ℝ) ≤ 2 * d ^ (1 / 8 : ℝ) := calc
        _ ≤ (2 * d) ^ (1 / 8 : ℝ) := Real.rpow_le_rpow hdb.le hwind.1 (by norm_num)
        _ = (2 : ℝ) ^ (1 / 8 : ℝ) * d ^ (1 / 8 : ℝ) := Real.mul_rpow (by norm_num) hd.le
        _ ≤ _ := by
          gcongr
          calc
            (2 : ℝ) ^ (1 / 8 : ℝ) ≤ (2 : ℝ) ^ (1 : ℝ) :=
              Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num)
            _ = 2 := Real.rpow_one _
      refine (boundary L hLb T hist op b.1 hbc (hsTime.trans habove) (hbelow.trans hT)).2.trans
        (ENNReal.ofReal_le_ofReal ?_)
      calc
        _ ≤ Cbnd * ((1 + Cw) * flowG L β) * (2 * d ^ (1 / 8 : ℝ)) := by
          exact mul_le_mul (mul_le_mul_of_nonneg_left hGb hCbnd.le) hDb
            (Real.rpow_nonneg hdb.le _) (mul_nonneg hCbnd.le (by positivity))
        _ = _ := by ring
    exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top he).trans
      (ENNReal.toReal_ofReal (by positivity)).le
  have htail : (∫⁻ k in {k | Ω ≤ torusFreqNorm k * corrLength L β},
      ENNReal.ofReal (phi L β k ^ 4) ∂nuMeasure L β) ≤
      ENNReal.ofReal (B * d ^ (1 / 4000000 : ℝ)) := by
    refine (lintegral_mono_set (fun k hk => hcutoff.trans hk)).trans
      (htBound.2.trans (ENNReal.ofReal_le_ofReal ?_))
    change Ct * (Real.exp (-h / 3) + Real.exp (entryS0 L / 2) / chiReal L β +
      ε.toReal / flowG L β) ≤ _
    rw [hdecay]
    have hsum := add_le_add (add_le_add (hpows (1 / 3000000) (by norm_num)) hentry) hε
    have hd' : d ≤ d ^ (1 / 4000000 : ℝ) := by simpa using hpows 1 (by norm_num)
    calc
      _ ≤ Ct * (d ^ (1 / 4000000 : ℝ) + A * d +
        2 * Cbnd * (1 + Cw) * d ^ (1 / 8 : ℝ)) := mul_le_mul_of_nonneg_left hsum hCt.le
      _ ≤ Ct * (d ^ (1 / 4000000 : ℝ) + A * d ^ (1 / 4000000 : ℝ) +
        2 * Cbnd * (1 + Cw) * d ^ (1 / 4000000 : ℝ)) :=
        mul_le_mul_of_nonneg_left
          (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left hd' hA.le))
            (mul_le_mul_of_nonneg_left (hpows (1 / 8) (by norm_num)) (by positivity))) hCt.le
      _ = _ := by unfold B; ring
  have hΩ : 0 < Ω := by dsimp [Ω]; positivity
  have hinterior (k : UnitAddTorus (Fin 6)) (hk : torusFreqNorm k * corrLength L β < Ω) :
      |(phi L β k)⁻¹ - 1 - (torusFreqNorm k * corrLength L β) ^ 2 / 12| ≤ Cp * d ^ (2 / 100000 : ℝ) := by
    obtain ⟨hball, hbound⟩ := ball_bound hd hd1 hCp hk
    exact (profile L hLp T hist (entry_sigma hL1 hist) β hβ ht hT k hball).2.1.trans hbound
  -- The volume cost of the ball still leaves a positive power of d.
  have htotal := Auxiliary434.fourier_integral_error hβ hL1 hξ hΩ hΩξ hinterior htail (by positivity)
  have he1 : Ω ^ 6 * d ^ (2 / 100000 : ℝ) ≤ d ^ (1 / 4000000 : ℝ) := by
    dsimp [Ω]
    rw [← Real.rpow_mul_natCast hd.le, ← Real.rpow_add hd]
    exact hpows _ (by norm_num)
  have he2 : 1 / Ω ≤ d ^ (1 / 4000000 : ℝ) := by
    change 1 / (d ^ (-(1 / 1000000 : ℝ))) ≤ _
    rw [Real.rpow_neg hd.le, one_div, inv_inv]
    exact hpows _ (by norm_num)
  have htotal' : |(∫ k, phi L β k ^ 4 ∂nuMeasure L β) - continuumC4| ≤
      ((4 * (Real.pi ^ 3 / 6) * Cp + 4 * D) / (2 * Real.pi) ^ 6 + B) * d ^ (1 / 4000000 : ℝ) :=
    htotal.trans (by
      have h₁ := mul_le_mul_of_nonneg_left he1 (show 0 ≤ 4 * (Real.pi ^ 3 / 6) * Cp by positivity)
      have h₂ := mul_le_mul_of_nonneg_left he2 (show 0 ≤ 4 * D by positivity)
      have h₃ := div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by positivity : 0 ≤ (2 * Real.pi) ^ 6)
      change (4 * (Real.pi ^ 3 / 6) * Ω ^ 6 * (Cp * d ^ (2 / 100000 : ℝ)) +
        4 / Ω * D) / (2 * Real.pi) ^ 6 + B * d ^ (1 / 4000000 : ℝ) ≤ _
      convert add_le_add_right h₃ (B * d ^ (1 / 4000000 : ℝ)) using 1 <;> ring)
  refine lt_of_le_of_lt ?_ hstrict
  change |(flowV L β ^ 2 * (square β).toReal / chiReal L β) / d - 1| ≤ _
  rw [show flowV L β ^ 2 * (square β).toReal / chiReal L β =
    d / continuumC4 * ∫ k, phi L β k ^ 4 ∂nuMeasure L β from square_diagram_normalization hL1 βpos hβ]
  rw [show ∀ x : ℝ, (d / continuumC4 * x) / d - 1 = (x - continuumC4) / continuumC4 by
    intro x; field_simp]
  rw [abs_div, abs_of_pos hC4]
  exact (div_le_div_of_nonneg_right htotal' hC4.le).trans_eq (by unfold C; ring)

end Z6
