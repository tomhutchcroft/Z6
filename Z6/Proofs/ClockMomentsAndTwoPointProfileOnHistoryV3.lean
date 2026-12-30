module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec10
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec8
import Z6.Proofs.ClockStoppedMMassBoundAux
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.BoxTruncation
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Evolution.StoppedHistoryAvailability
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.EntryCoarseScalarReciprocalAndAttachmentProfiles
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.LambdaFlow
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.PhiTimeDerivativeRayleighAux
import Z6.Proofs.ScalarProfileOnInitialHistoryAux
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux3
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.SpatialMomentFlow

/-!
# Clock moments and the two-point profile on the history, conditional form

The volume and spatial moments come from base:moments and base:spatial-moments. Below the entry
time the target's own entry history and cycle profiles are used.
-/

public section

open Filter MeasureTheory UnitAddTorus Set Classical
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2466

open Auxiliary447 Auxiliary383

private abbrev coarse_spatial_flow {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :=
  spatial_moment_flow_of_inputs box_truncation
    (fun _ hl _ hb => subcritical_uniform_integrability hl hb) hL hβ0 hβ p

-- The entry range hypothesis controls the fourth moment of J directly at scale ξ.
private theorem entry_fourth {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 1 / 2 ≤ flowG L β)
    (hr : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β)
    {M : ℝ} (hM : 0 ≤ M) (hμ : twoPointMoment L β 4 ≤ M * corrLength L β ^ 4) :
    sigmaMoment L β 4 ≤ 2 * (72 * M + 64) * corrLength L β ^ 4 := by
  let τ := twoPoint L β
  let J : Site → ℝ≥0∞ := fun z => ENNReal.ofReal (interaction L z)
  let χ := chiReal L β
  let ξ := corrLength L β
  let G := flowG L β
  let X := ENNReal.ofReal χ
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hGpos : 0 < G := by linarith
  have hξ : 0 ≤ ξ := Real.sqrt_nonneg _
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
    · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (pow_le_pow_left₀
        (norm_nonneg _) (hr z hz) 4)) _
    · simp [J, ENNReal.ofReal_eq_zero.mpr (not_lt.mp hz)]
  have hμsummable := (coarse_spatial_flow hL hβ0 hβ 4).1
  have hτμ (z) : τ z = X * ENNReal.ofReal (normalizedTwoPoint L β z) := by
    have hfin : τ z ≠ ⊤ := ne_top_of_le_ne_top (susceptibility_lt_top hβ).ne
      ((le_tsum τ z).trans_eq (tsum_twoPoint L β))
    rw [← ENNReal.ofReal_mul hχ.le]
    have he : χ * normalizedTwoPoint L β z = (τ z).toReal := by
      unfold normalizedTwoPoint
      exact mul_div_cancel₀ _ hχ.ne'
    rw [he, ENNReal.ofReal_toReal hfin]
  have hτmom : Auxiliary523.mom 2 τ ≤ ENNReal.ofReal (χ * (M * ξ ^ 4)) := by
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
      ENNReal.ofReal ((72 * M + 64) * ξ ^ 4 * χ ^ 2) := by
    calc
      _ ≤ 8 * (8 * (ENNReal.ofReal (χ * (M * ξ ^ 4)) *
        1 + X * ENNReal.ofReal (ξ ^ 4)) * X + X *
        ENNReal.ofReal (χ * (M * ξ ^ 4))) := by
          refine hconv'.trans ?_
          rw [mul_one]
          gcongr
          exact hconv.trans (by gcongr)
      _ = ENNReal.ofReal (8 * (8 * (χ * (M * ξ ^ 4) + χ * (ξ ^ 4)) *
        χ + χ * (χ * (M * ξ ^ 4)) )) := by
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
  have hsum := Summable.of_nonneg_of_le (fun z => mul_nonneg (by positivity)
    (div_nonneg (hderiv z).1 hχG : 0 ≤ sigmaLaw L β z))
    hterm (hfs.div_const _)
  have hreal : ∑' z, f z ≤ (72 * M + 64) * ξ ^ 4 * χ ^ 2 := by
    rw [← ENNReal.tsum_toReal_eq (fun z =>
      ((le_tsum (fun z => Auxiliary523.wt 2 z * joined z) z).trans_lt hfin).ne)]
    exact ENNReal.toReal_le_of_le_ofReal (by positivity) hB
  calc
    _ ≤ (∑' z, f z) / (G * χ ^ 2) := by
      rw [← tsum_div_const]
      exact hsum.tsum_le_tsum hterm (hfs.div_const _)
    _ ≤ ((72 * M + 64) * ξ ^ 4 * χ ^ 2) / (G * χ ^ 2) :=
      div_le_div_of_nonneg_right hreal (by positivity)
    _ ≤ 2 * (72 * M + 64) * ξ ^ 4 := by
      rw [div_le_iff₀ (by positivity)]
      calc
        _ = (2 * (72 * M + 64) * ξ ^ 4) * ((1/2) * χ ^ 2) := by ring
        _ ≤ _ := by gcongr

private theorem pos_of_inv_close {x r B : ℝ} (hB : B < 1)
    (h : |x⁻¹ - 1 - r ^ 2 / 12| ≤ B) : 0 < x := by
  by_contra hx
  have hx' : x⁻¹ ≤ 0 := inv_nonpos.mpr (not_lt.mp hx)
  have := neg_le_abs (x⁻¹ - 1 - r ^ 2 / 12)
  nlinarith [sq_nonneg r]

private theorem first_le {a b c d e B : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) (he : 0 ≤ e)
    (h : a + b + c + d + e ≤ B) : a ≤ B := by linarith

private theorem ball_entry {c₀ j lam x : ℝ} (hc₀ : 0 < c₀) (hj : 0 < j) (hjc : j ≤ c₀)
    (hl : c₀ * j ≤ lam) (hx : x ≤ lam ^ (-(1 / 2000000 : ℝ))) :
    x ≤ 2 * j ^ (-(1 / 1000000 : ℝ)) := by
  have h1 : lam ^ (-(1 / 2000000 : ℝ)) ≤ (c₀ * j) ^ (-(1 / 2000000 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos (mul_pos hc₀ hj) hl (by norm_num)
  have h2 : (c₀ * j) ^ (-(1 / 2000000 : ℝ)) =
      c₀ ^ (-(1 / 2000000 : ℝ)) * j ^ (-(1 / 2000000 : ℝ)) := Real.mul_rpow hc₀.le hj.le
  have h3 : c₀ ^ (-(1 / 2000000 : ℝ)) ≤ j ^ (-(1 / 2000000 : ℝ)) :=
    Real.rpow_le_rpow_of_nonpos hj hjc (by norm_num)
  have h4 : j ^ (-(1 / 1000000 : ℝ)) =
      j ^ (-(1 / 2000000 : ℝ)) * j ^ (-(1 / 2000000 : ℝ)) := by
    rw [← Real.rpow_add hj]
    norm_num
  have h5 : 0 ≤ j ^ (-(1 / 2000000 : ℝ)) := Real.rpow_nonneg hj.le _
  have h6 : 0 ≤ j ^ (-(1 / 1000000 : ℝ)) := Real.rpow_nonneg hj.le _
  calc x ≤ c₀ ^ (-(1 / 2000000 : ℝ)) * j ^ (-(1 / 2000000 : ℝ)) := by
        rw [← h2]; exact hx.trans h1
    _ ≤ j ^ (-(1 / 2000000 : ℝ)) * j ^ (-(1 / 2000000 : ℝ)) :=
        mul_le_mul_of_nonneg_right h3 h5
    _ = j ^ (-(1 / 1000000 : ℝ)) := h4.symm
    _ ≤ 2 * j ^ (-(1 / 1000000 : ℝ)) := by linarith

private theorem entry_const {Cprofile c₀ j lam : ℝ} (hc₀ : 0 < c₀) (hj : 0 ≤ j)
    (hl : c₀ * j ≤ lam) :
    Cprofile * j ^ (2 / 100000 : ℝ) ≤ |Cprofile| / c₀ ^ (2 / 100000 : ℝ) * lam ^ (2 / 100000 : ℝ) := by
  have hjl : j ≤ lam / c₀ := (le_div_iff₀ hc₀).2 (by linarith)
  have h1 : j ^ (2 / 100000 : ℝ) ≤ (lam / c₀) ^ (2 / 100000 : ℝ) :=
    Real.rpow_le_rpow hj hjl (by norm_num)
  have hlam : 0 ≤ lam := le_trans (mul_nonneg hc₀.le hj) hl
  rw [Real.div_rpow hlam hc₀.le] at h1
  have h2 : 0 ≤ j ^ (2 / 100000 : ℝ) := Real.rpow_nonneg hj _
  calc Cprofile * j ^ (2 / 100000 : ℝ) ≤ |Cprofile| * j ^ (2 / 100000 : ℝ) :=
        mul_le_mul_of_nonneg_right (le_abs_self _) h2
    _ ≤ |Cprofile| * (lam ^ (2 / 100000 : ℝ) / c₀ ^ (2 / 100000 : ℝ)) :=
        mul_le_mul_of_nonneg_left h1 (abs_nonneg _)
    _ = |Cprofile| / c₀ ^ (2 / 100000 : ℝ) * lam ^ (2 / 100000 : ℝ) := by ring

private theorem small_power {C x : ℝ} (hC : 0 < C) (hx : 0 < x)
    (hxη : x ≤ (1 / (2 * C)) ^ (1 / (2 / 100000 : ℝ))) :
    C * x ^ (2 / 100000 : ℝ) ≤ 1 / 2 := by
  have h0 : 0 ≤ 1 / (2 * C) := by positivity
  have h1 : x ^ (2 / 100000 : ℝ) ≤ ((1 / (2 * C)) ^ (1 / (2 / 100000 : ℝ))) ^ (2 / 100000 : ℝ) :=
    Real.rpow_le_rpow hx.le hxη (by norm_num)
  rw [← Real.rpow_mul h0] at h1
  have h2 : 1 / (2 / 100000 : ℝ) * (2 / 100000 : ℝ) = 1 := by norm_num
  rw [h2, Real.rpow_one] at h1
  calc C * x ^ (2 / 100000 : ℝ) ≤ C * (1 / (2 * C)) := mul_le_mul_of_nonneg_left h1 hC.le
    _ = 1 / 2 := by field_simp

-- Include order two even when the requested catalogue ends earlier.
set_option linter.unusedVariables false in
private theorem moments
    (h_vol : ∀ (n : ℕ)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
            volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
              ENNReal.ofReal (z βt k))
    (h_unif : ∀ (n : ℕ) (hn : 1 ≤ n)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
            flowTime L βt ≤ T →
            twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
                C * corrLength L βt ^ (2 * n) ∧
              volumeBiased L βt (finLift fun A => ENNReal.ofReal
                  ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                    ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
              ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
              ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
                |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt)
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (n : ℕ) :
    ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → 0 < β →
        entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
        (∀ k : ℕ, 1 ≤ k → k ≤ n →
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ C) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ n →
          twoPointMoment L β (2 * k) ≤ C * corrLength L β ^ (2 * k)) ∧
        twoPointMoment L β 4 + sigmaMoment L β 4 ≤ C * corrLength L β ^ 4 := by
  obtain ⟨Cv, hCv, L2, hvol⟩ := h_vol n δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  have hu : ∀ k : ℕ, ∃ (C : ℝ) (L₀ : ℕ), 1 ≤ k → ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        twoPointMoment L βt (2 * k) + sigmaMoment L βt (2 * k) ≤
          C * corrLength L βt ^ (2 * k) := by
    intro k
    by_cases hk : 1 ≤ k
    · obtain ⟨C, L₀, h⟩ := h_unif k hk δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
      exact ⟨C, L₀, fun _ L hL T hT βt hβt hs ht => (h L hL T hT βt hβt hs ht).1⟩
    · exact ⟨0, 0, fun h => absurd h hk⟩
  choose Cu Lu hu using hu
  have bnd : ∀ f : ℕ → ℝ, ∃ B : ℝ, 0 ≤ B ∧ ∀ k ≤ n + 2, f k ≤ B := fun f =>
    ⟨∑ k ∈ Finset.range (n + 3), |f k|, Finset.sum_nonneg fun _ _ => abs_nonneg _,
      fun k hk => (le_abs_self _).trans
        (Finset.single_le_sum (f := fun k => |f k|) (fun _ _ => abs_nonneg _)
          (Finset.mem_range.2 (by omega)))⟩
  obtain ⟨CU, hCU0, hCU⟩ := bnd Cu
  obtain ⟨KS, hKS0, hKS⟩ := bnd K
  obtain ⟨KS', hKS'0, hKS'⟩ := bnd K'
  obtain ⟨LU, hLU⟩ : ∃ LU : ℕ, ∀ k ≤ n + 2, Lu k ≤ LU :=
    ⟨∑ k ∈ Finset.range (n + 3), Lu k, fun k hk =>
      Finset.single_le_sum (f := Lu) (fun _ _ => Nat.zero_le _)
        (Finset.mem_range.2 (by omega))⟩
  let C := Cv + KS + KS' + CU + 2 * (72 * KS + 64)
  have hC : 0 < C := by unfold C; positivity
  have hCv' : Cv ≤ C := by unfold C; linarith
  have hCKS : KS ≤ C := by unfold C; linarith
  have hCKS' : KS' ≤ C := by unfold C; linarith
  have hCCU : CU ≤ C := by unfold C; linarith
  refine ⟨C, hC, L2 + LU + 1, ?_⟩
  intro L hL T hEH β hβ hβ0 h1 h2
  have hξ0 : 0 ≤ corrLength L β := Real.sqrt_nonneg _
  rcases le_total (flowTime L β) (entryS0 L) with hent | hst
  · obtain ⟨hG, -, -, -, -, hr, hK, hK'⟩ := hEH.2 β hβ h1 hent
    have htp (k : ℕ) (hk : k ≤ n + 2) : twoPointMoment L β (2 * k) ≤
        KS * corrLength L β ^ (2 * k) :=
      (hK k).trans (mul_le_mul_of_nonneg_right (hKS k hk) (pow_nonneg hξ0 _))
    have htp4 : twoPointMoment L β 4 ≤ KS * corrLength L β ^ 4 := htp 2 (by omega)
    have hs := entry_fourth (by omega) hβ0 hβ hG hr hKS0 htp4
    refine ⟨fun k hk hkn => ((hK' k hk).trans (hKS' k (by omega))).trans hCKS',
      fun k _ hkn => (htp k (by omega)).trans
        (mul_le_mul_of_nonneg_right hCKS (pow_nonneg hξ0 _)), ?_⟩
    refine (add_le_add htp4 hs).trans ?_
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (by unfold C; linarith) (by positivity)
  · have hv := hvol L (by omega) T hEH β hβ hst h2
    dsimp only at hv
    have hu' : ∀ k : ℕ, 1 ≤ k → k ≤ n + 2 →
        twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤
          C * corrLength L β ^ (2 * k) := fun k hk hkn =>
      (hu k hk L (by have := hLU k hkn; omega) T hEH β hβ hst h2).trans
        (mul_le_mul_of_nonneg_right ((hCU k hkn).trans hCCU) (pow_nonneg hξ0 _))
    refine ⟨fun k hk hkn => (hv k hk hkn).2.1.trans hCv', ?_, hu' 2 (by decide) (by omega)⟩
    intro k hk hkn
    exact (le_add_of_nonneg_right (Auxiliary383.sigmaMoment_nonneg' hβ (2 * k))).trans
      (hu' k hk (by omega))

end Auxiliary2466

open Auxiliary2466

set_option linter.unusedVariables false in
/-- base:profiles#unmarked, entry:coarse, entry:analytic and base:entry#remaining-assertions -/
theorem clock_moments_and_two_point_profile_on_history_of_inputs_v3
    (h_stopped_normalized_volume_moments :
      ∀ (n : ℕ)
          (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            let z := fun (b : ℝ≥0) k =>
              (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
            ∀ k : ℕ, 1 ≤ k → k ≤ n →
              volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
              volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
                ENNReal.ofReal (z βt k))
    (h_uniform_spatial_moments :
      ∀ (n : ℕ) (hn : 1 ≤ n)
          (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
            EntryHistory L δ M c₀ K K' T →
            ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
              flowTime L βt ≤ T →
              twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
                  C * corrLength L βt ^ (2 * n) ∧
                volumeBiased L βt (finLift fun A => ENNReal.ofReal
                    ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                      ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
                ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
                ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
                  |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt)
    (h_unmarked_cycle_attachment_profiles :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
          (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
          ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
            (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
            (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
              rowSplitConst rowEnvelopeConst : ℝ),
          ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
          EntryStanding L δ M c₀ K K' T
              Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
              rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
              rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
              rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          open Classical in
          let Mark := Set (Fin 6 → ℤ) → ℂ
          let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
          let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
            ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
          let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
          let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
            (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
          let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
          let d := flowLambda L β
          let Ω := d ^ (-(1 / 1000000 : ℝ))
          (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
          let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
          let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
          err β θ < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |a β - 1| + (err β θ).toReal ≤ C * d ^ (2 / 100000 : ℝ) ∧
          markVariance L β θ ≤ ENNReal.ofReal (C * d ^ (3 / 5 - 4 / 1000000 : ℝ))))
    (h_entry_coarse_early_regime :
      ∃ Cb C c : ℝ, 0 < Cb ∧ 0 < C ∧ 0 < c ∧
          ∃ L₀ : ℕ, 1 ≤ L₀ ∧
          (∀ L : ℕ, L₀ ≤ L →
            EntryEarlyG Cb L ∧ EntryBoundedEnergy Cb C L ∧ EntryWeakThreeHalves Cb C L ∧
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
              let J := fun z => ENNReal.ofReal (interaction L z)
              let τ := twoPoint L β
              let τ2 := τ ⋆ᵣ₊ τ
              let Jhat := fun θ : UnitAddTorus (Fin 6) => ∑' z, (interaction L z : ℂ) * mFourier z θ
              let d := fun θ => 1 - (Jhat θ).re
              0 < flowG L β ∧ 0 < flowV L β ∧ 0 < flowS L β ∧
              DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
              DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) β ∧
              DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
              DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) β ∧
              c * entryJ L ≤ flowLambda L β ∧ flowLambda L β ≤ C * entryJ L ∧
              |gRate L β| + |vRate L β| + |uRate L β| ≤ C * entryJ L ∧
              eta1 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C * entryJ L ^ 2) ∧
              eta2 L β ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
              (∀ θ, phi L β θ ≤ C / (1 + chiReal L β * d θ)) ∧
              (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) ≤ ENNReal.ofReal (C * entryJ L * chiReal L β)) ∧
          (∀ ε : ℝ, 0 < ε → ∃ Lε : ℕ, L₀ ≤ Lε ∧ ∀ L : ℕ, Lε ≤ L →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
              |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1| ≤ ε) ∧
          (∀ k : ℕ, 1 ≤ k → ∃ Ck : ℝ, 0 < Ck ∧ ∃ Lk : ℕ, L₀ ≤ Lk ∧ ∀ L : ℕ, Lk ≤ L →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
              volumeMoment L β k < ⊤ ∧
              (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Ck) ∧
          (∀ m : ℕ, ∃ Cm : ℝ, 0 < Cm ∧ ∃ Lm : ℕ, L₀ ≤ Lm ∧ ∀ L : ℕ, Lm ≤ L →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              Cb * entryR L ≤ flowTime L β → flowTime L β ≤ entryS0 L →
              Summable (fun z => ‖latticeEuclid z‖ ^ (2 * m) * normalizedTwoPoint L β z) ∧
              twoPointMoment L β (2 * m) ≤ Cm * corrLength L β ^ (2 * m)))
    (h_entry_early_analytic_estimates :
      ∃ Cabs > (0 : ℝ),
          ∀ (ε ς τ W P wide Klook C₀ : ℝ) (h r N order rankMax : ℕ),
            0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide → 0 ≤ Klook →
            0 ≤ C₀ → 1 ≤ h → 1 ≤ r →
          ∃ Cb C radius a cut A : ℝ,
            0 < Cb ∧ 0 < C ∧ 0 < radius ∧ 0 < a ∧ 0 < cut ∧ 0 < A ∧
          ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
            Cb * entryR L ≤ entryS0 L / 32 - max W Klook * Real.log (1 / entryJ L) ∧
            EntryEarlyRows ε ς τ W P wide h r N radius a cut C C C C C C C C L ∧
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L / 32 ≤ flowTime L β → flowTime L β ≤ entryS0 L →
            volumeBiased L β (fun A => boundaryOverlapWeight L β A ^ (100 : ℕ)) ^ (1 / 100 : ℝ) ≤
              ENNReal.ofReal (C * entryJ L ^ (1 / 20 : ℝ)) ∧
            let Site := Fin 6 → ℤ
            let G := flowG L β
            let χ := chiReal L β
            let ζ := zetaReal L β
            let j₀ := entryJ L
            let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
              rootBracket L β (fun ω A =>
                ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
                  (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
                ENNReal.ofReal (G * χ ^ 2)
            let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
            let ell (m : ℕ) (A D : Finset Site) :=
              ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
                (offMoment L β A m x - offMoment L β (A ∪ D) m x)
            let loss (m : ℕ) (A D : Set Site) := finLift (fun A' => finLift (fun D' =>
              ell m A' D' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) D) A
            (∀ i l : ℕ, i + l ≤ 4 → ∀ m : ℕ, m = 1 ∨ m = 2 →
              ∀ f : Set Site → ℝ≥0∞,
                (∀ (x : Site) A, f ((· + x) '' A) = f A) →
                (∀ A, f A ≤ ENNReal.ofReal (C₀ / G)) →
                volumeBiased L β (fun A => f A ^ 2) ≤ ENNReal.ofReal j₀ →
                E (fun A D => Z A ^ i * Z D ^ l * f D * loss m A D) ≤
                  ENNReal.ofReal (C * j₀ ^ (1 + 1 / 200 : ℝ))) ∧
            let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
            let D (m : ℕ) := finLift (attachRate L β m)
            let Dstar := fun A => 1 + D 1 A + D 2 A
            let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
              (∫⁻ ω, ∑' D : clustersOff A ω, ((D : Set Site).encard : ℝ≥0∞) *
                  mergeRate L A D * f D ∂percolationMeasure L β) /
                ENNReal.ofReal (G * χ * A.card)
            let ratio (A D : Set Site) := (A.encard : ℝ≥0∞) / (D.encard : ℝ≥0∞)
            let mark (i l : ℕ) (A D : Set Site) := Z A ^ i * Z D ^ l
            let κ : ℝ := (1 / 250 : ℝ) / 8
            let ca := κ / 4
            E (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (Cabs * j₀ ^ (1 + 1 / 250 : ℝ)) ∧
            (∀ q : ℕ, 2 ≤ q → q ≤ order → E (fun A D => Y A D ^ q) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + 1 / 500 : ℝ))) ∧
            (E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
                E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
            (volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + κ))) ∧
            (E (fun A C => Y A C * (ENNReal.ofReal |D 1 A - 1| + loss 1 A C)) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + κ / 2))) ∧
            (E (fun A C => Y A C * (ENNReal.ofReal |D 2 A - 1 - vRate L β / 3| + loss 2 A C)) ≤
              ENNReal.ofReal (C * j₀ ^ (1 + 3 * κ / 8))) ∧
            (∀ f : Finset Site → ℝ≥0∞,
              (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
              (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C₀ / G)) →
              volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j₀ →
              ∀ i j : ℕ, i + j ≤ 2 → ∀ m : ℕ, (m = 1 ∨ m = 2) → ∀ m' : ℕ, (m' = 1 ∨ m' = 2) →
                (E (fun A C => mark i j A C * Y A C * (finLift f A + loss m A C)) ≤
                  ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
                (E (fun A C => mark i j A C * finLift f C * loss m A C) ≤
                  ENNReal.ofReal (C * j₀ ^ (1 + (1 / 200 : ℝ)))) ∧
                (E (fun A C => mark i j A C * ratio A C * loss m A C ^ 2) ≤
                  ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
                (E (fun A C => mark i j A C * loss m C A * loss m' A C) ≤
                  ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
                (E (fun A C => mark i j A C * ratio A C * loss m A C * loss m' A C) ≤
                  ENNReal.ofReal (C * j₀ ^ (1 + ca)))) ∧
            (∀ i j : ℕ, i + j ≤ 2 → ∀ s p : ℕ, (s = 1 ∨ s = 2) → (p = 1 ∨ p = 2) →
              E (fun A C => mark i (j + s - 1) A C * Y A C * loss p A C) ≤
                ENNReal.ofReal (C * j₀ ^ (1 + ca)) ∧
              E (fun A C => mark i (j + p - 1) A C * Y A C * loss s A C) ≤
                ENNReal.ofReal (C * j₀ ^ (1 + ca))) ∧
            (flowTime L β = entryS0 L / 32 →
              let bound := entryJ L ^ (-A)
              (∀ (q : ℕ) [NeZero q], 2 ≤ q → q ≤ rankMax →
                (∀ i : Fin q, cycleSum L β q (markVector [0, i]) < ⊤ ∧
                  |normalizedCycleSum L β q (markVector [0, i])| + |spatialCycleCoeff L β q i| ≤ bound) ∧
                ∀ m : Fin 3 → Fin q, 2 ≤ (Finset.univ.image m).card →
                  cycleSum L β q (markVector (List.ofFn m)) < ⊤ ∧
                  |normalizedCycleSum L β q (markVector (List.ofFn m))| ≤ bound) ∧
              (∀ (n : ℕ) [NeZero n], n ≤ rankMax → ∀ i : Fin n,
                |normalizedPathDeficit L β n| + |normalizedMarkedPathDeficit L β n i| +
                  |normalizedSecondMomentPathDeficit L β n| + |spatialPathDeficitCoeff L β n| ≤ bound)))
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
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Klook : ℝ) (profileOrder : ℕ) (Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) (n : ℕ) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryCycleProfiles Klook profileOrder Cprofile Cmark Cform L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let ξ := corrLength L β
        (∀ k : ℕ, 1 ≤ k → k ≤ n →
          volumeMoment L β k < ⊤ ∧
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ C) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ n →
          Summable (fun x : Site => ‖latticeEuclid x‖ ^ (2 * k) * (twoPoint L β x).toReal) ∧
          twoPointMoment L β (2 * k) ≤ C * ξ ^ (2 * k)) ∧
        Summable (fun x : Site => ‖latticeEuclid x‖ ^ 4 * sigmaLaw L β x) ∧
        sigmaMoment L β 4 ≤ C * ξ ^ 4 ∧
        ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * ξ ≤ lam ^ (-(1 / 2000000 : ℝ)) →
          0 < phi L β θ ∧
          |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * ξ) ^ 2 / 12| ≤
            C * lam ^ (2 / 100000 : ℝ) := by
  
  obtain ⟨M, hM, Nm, hm⟩ := Auxiliary2466.moments h_stopped_normalized_volume_moments
    h_uniform_spatial_moments δ M_B c₀ K K' hc₀ hc₀₁ n
  obtain ⟨_, _, Nt, ht⟩ := stopped_history_availability_of_inputs
    stopped_reciprocal_coupling stopped_growth_lower_bound
    (fun _ hL => Auxiliary2967.chi_bijection_from_mean hL
      (fun _ hb => (attachment_normalization hL hb).2.2.2.1))
    (1 / 2) (by norm_num) δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  
  have hcoarse : ∃ B D c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryEarlyG B L ∧ EntryBoundedEnergy B D L ∧ EntryWeakThreeHalves B D L ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → B * entryR L ≤ flowTime L β →
        flowTime L β ≤ entryS0 L → c * entryJ L ≤ flowLambda L β := by
    obtain ⟨Cb, C, c, _, _, hc, L₀, _, hco, -⟩ := h_entry_coarse_early_regime
    refine ⟨Cb, C, c, hc, L₀, fun L hL => ?_⟩
    obtain ⟨hg, hi, hw, hbase⟩ := hco L hL
    exact ⟨hg, hi, hw, fun β hb ht hs => (hbase β hb ht hs).2.2.2.2.2.2.2.1⟩
  have hrows : ∀ τ > (0 : ℝ), ∃ R a cut D : ℝ, 0 < R ∧ 0 < a ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, EntryEarlyRows 1 1 τ 1 1 1 1 1 0 R a cut D D D D D D D D L := by
    intro τ hτ
    obtain ⟨Cabs, _, hA⟩ := h_entry_early_analytic_estimates
    obtain ⟨Cb, C, radius, a, cut, A, _, _, hrad, ha, _, _, L₀, _, hL⟩ :=
      hA 1 1 τ 1 1 1 0 0 1 1 0 0 0 one_pos one_pos hτ one_pos one_pos one_pos le_rfl le_rfl
        le_rfl le_rfl
    exact ⟨radius, a, cut, C, hrad, ha, L₀, fun L hL' => (hL L hL').2.1⟩
  have hprofiles : ∃ B Abs P Q : ℝ, ∃ F : ℕ → ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀,
      EntryOperatorProfiles B Abs 0 P L ∧ EntryCycleProfiles 0 0 P Q F L := by
    obtain ⟨Cb, c, Ce', Cabs, _, _, _, _, hS⟩ :=
      h_entry_strict_variance_bounded_moments_and_quantitative_profiles
    obtain ⟨Cprof, Cmark', _, _, Cform', Cmom, hε⟩ := hS 0 0 0 le_rfl
    obtain ⟨L₀, _, hL⟩ := hε 1 one_pos
    exact ⟨Cb, Cabs, Cprof, Cmark', Cform', L₀,
      fun L hL' => ⟨(hL L hL').2.2.2.2.1, (hL L hL').2.2.2.2.2.1⟩⟩
  obtain ⟨B, Abs, hsup⟩ := Auxiliary1401.supply hcoarse hrows hprofiles
  
  obtain ⟨τ, hτ, hprof⟩ := h_unmarked_cycle_attachment_profiles B Abs δ (max 2 M_B) c₀ K K'
    hδ hc₀ hc₀₁ 1 1 1 1 1
  obtain ⟨R, a, cut, I, W, P, S, m, F, D, Ls, hst⟩ := hsup τ hτ
  obtain ⟨Cq, hCq, Lq, hq⟩ :=
    hprof τ hτ le_rfl 0 0 1 1 0 R a R a cut I W P S m F D D D D D D D D
  let Ce := |Cprofile| / c₀ ^ (2 / 100000 : ℝ)
  let C := max M (max Cq Ce)
  have hMC : M ≤ C := le_max_left _ _
  have hCq' : Cq ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hCe : Ce ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hC := hM.trans_le hMC
  let η := min 1 ((1 / (2 * (4 * C))) ^ (1 / (2 / 100000 : ℝ)))
  have hη : 0 < η := by unfold η; positivity
  obtain ⟨Ns, hs⟩ := Auxiliary269.exists_entryJ_small hc₀ hη
  refine ⟨C, hC, Nm + Nt + Ns + Ls + Lq + 1, ?_⟩
  intro L hL T hEH _ hCP β hβ h1 h2 d ξ
  have hL1 : 1 ≤ L := by omega
  obtain ⟨-, hh⟩ := ht L (by omega) T hEH
  have hpos (x : ℝ≥0) (hx : (x : ℝ≥0∞) < criticalIntensity L)
      (hlo : entryS0 L / 2 ≤ flowTime L x) (hhi : flowTime L x ≤ T) : 0 < x :=
    NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num) (hh x hx hlo hhi).1)
  have hβ0 := hpos β hβ h1 h2
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hd : 0 < d := flowLambda_pos hL1 (NNReal.coe_pos.mpr hβ0) hβ'
  have hξ : 0 ≤ ξ := Real.sqrt_nonneg _
  have hmoment := hm L (by omega) T hEH
  obtain ⟨hv, hu, h4⟩ := hmoment β hβ hβ0 h1 h2
  refine ⟨?_, ?_, (coarse_spatial_flow hL1 hβ0 hβ 4).2.1, ?_, ?_⟩
  · intro k hk hkn
    exact ⟨volumeMoment_lt_top hβ k, (hv k hk hkn).trans hMC⟩
  · intro k hk hkn
    refine ⟨?_, (hu k hk hkn).trans (mul_le_mul_of_nonneg_right hMC (pow_nonneg hξ _))⟩
    have hχ := chiReal_pos hβ'
    refine ((coarse_spatial_flow hL1 hβ0 hβ (2 * k)).1.mul_left (chiReal L β)).congr fun x => ?_
    simp only [normalizedTwoPoint]
    field_simp
  · exact (le_add_of_nonneg_left (Auxiliary383.twoPointMoment_nonneg' L β 4)).trans
      (h4.trans (mul_le_mul_of_nonneg_right hMC (pow_nonneg hξ _)))
  intro θ hθ
  have hj := hs L (by omega) hL1
  have hdη : d ≤ η := by
    rcases le_total (flowTime L β) (entryS0 L) with he | he
    · exact (hEH.2 β hβ h1 he).2.2.1.trans hj
    · exact (Auxiliary269.lambda_le_of_stopped hL1 hEH hβ he h2).2.trans hj
  have hd1 := hdη.trans (min_le_left _ _)
  have herr : C * d ^ (2 / 100000 : ℝ) < 1 / 4 := by
    have h := small_power (C := 4 * C) (by positivity) hd (hdη.trans (min_le_right _ _))
    linarith only [h]
  refine (fun h => ⟨pos_of_inv_close (herr.trans (by norm_num)) h, h⟩) ?_
  have he0 := Real.rpow_nonneg hd.le (2 / 100000 : ℝ)
  rcases le_total (flowTime L β) (entryS0 L) with he | he
  · 
    have hl := (hEH.2 β hβ h1 he).2.1
    have hjc : entryJ L ≤ c₀ := by
      have h := hj.trans (min_le_left _ _)
      rw [inv_mul_le_iff₀ hc₀, mul_one] at h
      exact h
    have hball := ball_entry hc₀ (entryJ_pos hL1) hjc hl hθ
    have hq' := hCP β hβ h1 he
    dsimp only at hq'
    obtain ⟨-, -, -, key, -⟩ := hq'.2.2.2.2.1 θ hball
    have h := first_le (abs_nonneg _) (abs_nonneg _) (abs_nonneg _)
      ENNReal.toReal_nonneg key
    exact (h.trans (entry_const hc₀ (entryJ_pos hL1).le hl)).trans
      (mul_le_mul_of_nonneg_right hCe he0)
  · -- Stopped window: the stopped estimate with the supplied standing bundle.
    have hS := hst L (by omega) δ (max 2 M_B) c₀ K K' T hEH
    have hQ := hq L (by omega) T hS β hβ he h2
    have hexp : d ^ (-(1 / 2000000 : ℝ)) ≤ d ^ (-(1 / 1000000 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
    have hball : torusFreqNorm θ * corrLength L β ≤ 2 * flowLambda L β ^ (-(1 / 1000000 : ℝ)) := by
      have h0 := Real.rpow_nonneg hd.le (-(1 / 1000000 : ℝ))
      have h' : torusFreqNorm θ * ξ ≤ d ^ (-(1 / 1000000 : ℝ)) := hθ.trans hexp
      change torusFreqNorm θ * ξ ≤ 2 * d ^ (-(1 / 1000000 : ℝ))
      linarith
    obtain ⟨-, -, key, -⟩ := hQ θ hball
    have key' : |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| ≤
        Cq * flowLambda L β ^ (2 / 100000 : ℝ) :=
      (le_add_of_nonneg_right (abs_nonneg _)).trans
        ((le_add_of_nonneg_right ENNReal.toReal_nonneg).trans key)
    exact key'.trans (mul_le_mul_of_nonneg_right hCq' he0)

end Z6
