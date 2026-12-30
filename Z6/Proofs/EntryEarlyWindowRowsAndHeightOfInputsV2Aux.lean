module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.RootedTestRefinedTreeNormAux
import Z6.Assembly.MarkedRowCrudeSquareBound
import Z6.Assembly.AttachmentNormalization
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.MarkedEnergyHighFrequencyTailAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Proofs.DyadicTwoSourceMajorantsAux
import Z6.Proofs.DyadicTwoSourceMajorantsAux2
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-! # Early-window rows and height: helpers -/

public section

open MeasureTheory UnitAddTorus Filter Set
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2619

/-! ### The row trace -/

/-- The row trace at one intensity from bounded energy and a bound on the integral of the
fourth power of the two-point transform, with `G ≥ 1/2`. -/
theorem row_trace_of_phi_four {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {CI C4 : ℝ} (hCI : 0 ≤ CI) (hC4 : 0 ≤ C4)
    (hint : Integrable (fun θ => (markedKernelHat L β θ).re ^ 2) (nuMeasure L β))
    (hI : markedSquareIntegral L β ≤ CI)
    (hφ : (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 4) ∂nuMeasure L β) ≤ ENNReal.ofReal C4)
    (hG : 1 / 2 ≤ flowG L β) :
    (∫⁻ θ, volumeBiased L β (fun A => ENNReal.ofReal
        (((A.encard : ℝ≥0∞).toReal / zetaReal L β) *
          ‖contactOperator L β (fourierMark θ) A‖ ^ 2)) ∂nuMeasure L β) ≤
      ENNReal.ofReal (2 * Real.sqrt (CI * C4) * flowG L β ^ (-(3 / 2) : ℝ)) := by
  obtain ⟨-, hcrude⟩ := marked_row_crude_square_bound L hL β hβ0 hβ
  set G := flowG L β with hGdef
  have hG0 : 0 < G := lt_of_lt_of_le (by norm_num) hG
  have hqc : Continuous fun θ => (markedKernelHat L β θ).re := by
    have hsum := (Auxiliary75.marked_mass hβ).1
    have hc := (Auxiliary269.fourier_facts (markedKernel L β)
      (fun z => div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg) hsum).2.1
    have he : markedKernelHat L β =
        fun θ => ∑' z, (markedKernel L β z : ℂ) * mFourier z θ := by
      funext θ
      simp only [markedKernelHat, smul_eq_mul]
    rw [he]
    exact Complex.continuous_re.comp hc
  have hpc : Continuous fun θ => phi L β θ := Auxiliary214.continuous_phi hβ
  set f : UnitAddTorus (Fin 6) → ℝ≥0∞ := fun θ => ENNReal.ofReal |(markedKernelHat L β θ).re|
  set g : UnitAddTorus (Fin 6) → ℝ≥0∞ := fun θ => ENNReal.ofReal (phi L β θ ^ 2)
  have hfm : AEMeasurable f (nuMeasure L β) :=
    (ENNReal.continuous_ofReal.comp (continuous_abs.comp hqc)).measurable.aemeasurable
  have hgm : AEMeasurable g (nuMeasure L β) :=
    (ENNReal.continuous_ofReal.comp (hpc.pow 2)).measurable.aemeasurable
  have hpt : ∀ θ, ENNReal.ofReal ((markedKernelHat L β θ).re * phi L β θ ^ 2) ≤ (f * g) θ := by
    intro θ
    simp only [Pi.mul_apply, f, g]
    rw [← ENNReal.ofReal_mul (abs_nonneg _)]
    exact ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  have hcs := ENNReal.lintegral_mul_le_Lp_mul_Lq (nuMeasure L β) Real.HolderConjugate.two_two
    hfm hgm
  have hf2 : (∫⁻ θ, f θ ^ (2 : ℝ) ∂nuMeasure L β) ≤ ENNReal.ofReal CI := by
    have hfe : ∀ θ, f θ ^ (2 : ℝ) = ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) := by
      intro θ
      simp only [f]
      rw [ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
    simp_rw [hfe]
    rw [← ofReal_integral_eq_lintegral_ofReal hint
      (Eventually.of_forall fun θ => sq_nonneg _)]
    exact ENNReal.ofReal_le_ofReal hI
  have hg2 : (∫⁻ θ, g θ ^ (2 : ℝ) ∂nuMeasure L β) ≤ ENNReal.ofReal C4 := by
    have hge : ∀ θ, g θ ^ (2 : ℝ) = ENNReal.ofReal (phi L β θ ^ 4) := by
      intro θ
      simp only [g]
      rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by norm_num), Real.rpow_two, ← pow_mul]
    simp_rw [hge]
    exact hφ
  have hprod : (∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re * phi L β θ ^ 2)
      ∂nuMeasure L β) ≤ ENNReal.ofReal (Real.sqrt (CI * C4)) := by
    calc (∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re * phi L β θ ^ 2) ∂nuMeasure L β)
        ≤ ∫⁻ θ, (f * g) θ ∂nuMeasure L β := lintegral_mono hpt
      _ ≤ _ := hcs
      _ ≤ ENNReal.ofReal CI ^ (1 / (2 : ℝ)) * ENNReal.ofReal C4 ^ (1 / (2 : ℝ)) := by
          gcongr
      _ = ENNReal.ofReal (Real.sqrt (CI * C4)) := by
          rw [ENNReal.ofReal_rpow_of_nonneg hCI (by norm_num),
            ENNReal.ofReal_rpow_of_nonneg hC4 (by norm_num), ← ENNReal.ofReal_mul
              (Real.rpow_nonneg hCI _), Real.sqrt_eq_rpow, Real.mul_rpow hCI hC4]
  have hS : 0 ≤ Real.sqrt (CI * C4) := Real.sqrt_nonneg _
  have hpow : G⁻¹ ^ 2 ≤ 2 * G ^ (-(3 / 2) : ℝ) := by
    have hsplit : G⁻¹ ^ 2 = G ^ (-(3 / 2) : ℝ) * (Real.sqrt G)⁻¹ := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_neg hG0.le, ← Real.rpow_add hG0, inv_pow,
        show (-(3 / 2) + -(1 / 2) : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hG0.le,
        Real.rpow_natCast]
    have hsq : 1 / 2 ≤ Real.sqrt G := by
      rw [Real.le_sqrt (by norm_num) hG0.le]
      linarith
    have hinv : (Real.sqrt G)⁻¹ ≤ 2 := by
      rw [inv_le_comm₀ (lt_of_lt_of_le (by norm_num) hsq) (by norm_num)]
      linarith
    rw [hsplit, mul_comm 2]
    exact mul_le_mul_of_nonneg_left hinv (Real.rpow_nonneg hG0.le _)
  calc _ ≤ ENNReal.ofReal (G⁻¹ ^ 2) * ∫⁻ θ, ENNReal.ofReal
          ((markedKernelHat L β θ).re * phi L β θ ^ 2) ∂nuMeasure L β := hcrude
    _ ≤ ENNReal.ofReal (G⁻¹ ^ 2) * ENNReal.ofReal (Real.sqrt (CI * C4)) := by gcongr
    _ = ENNReal.ofReal (G⁻¹ ^ 2 * Real.sqrt (CI * C4)) :=
        (ENNReal.ofReal_mul (sq_nonneg _)).symm
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        calc G⁻¹ ^ 2 * Real.sqrt (CI * C4) ≤ 2 * G ^ (-(3 / 2) : ℝ) * Real.sqrt (CI * C4) :=
              mul_le_mul_of_nonneg_right hpow hS
          _ = 2 * Real.sqrt (CI * C4) * G ^ (-(3 / 2) : ℝ) := by ring

/-- The lookback window `[s₀/32 - K log(1/j), s₀]` lies in the coarse interval `[C_b R, s₀]` and above
time one, for all large ranges. -/
theorem window {Cb Klook : ℝ} (hK : 0 ≤ Klook) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ t : ℝ,
      entryS0 L / 32 - Klook * Real.log (1 / entryJ L) ≤ t → Cb * entryR L ≤ t ∧ 1 ≤ t := by
  set M : ℝ := 32 * (Klook + |Cb| + 1) with hM
  refine ⟨max 1 ⌈Real.exp M⌉₊, le_max_left _ _, ?_⟩
  intro L hL t ht
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hLe : ⌈Real.exp M⌉₊ ≤ L := (le_max_right _ _).trans hL
  have hrcN : L ≤ rangeCount L := by have := two_mul_le_rangeCount L; omega
  have hrc : (L : ℝ) ≤ rangeCount L := by exact_mod_cast hrcN
  have hLpos : (0 : ℝ) < L := by exact_mod_cast hL1
  have hX : M ≤ Real.log (rangeCount L : ℝ) := by
    calc M = Real.log (Real.exp M) := (Real.log_exp M).symm
      _ ≤ Real.log L := Real.log_le_log (Real.exp_pos M)
          ((Nat.le_ceil _).trans (by exact_mod_cast hLe))
      _ ≤ _ := Real.log_le_log hLpos hrc
  have hH : Real.log (1 / entryJ L) = Real.log (rangeCount L : ℝ) := by
    rw [one_div, entryJ, inv_inv]
  rw [hH, entryS0_eq] at ht
  rw [entryR_eq]
  set X := Real.log (rangeCount L : ℝ)
  have hCb : Cb ≤ |Cb| := le_abs_self Cb
  have hCb0 : 0 ≤ |Cb| := abs_nonneg Cb
  have hX0 : 32 ≤ X := by linarith
  have hp : (1 + X) * (32 * (Klook + |Cb| + 1)) ≤ (1 + X) * X :=
    mul_le_mul_of_nonneg_left (hM ▸ hX) (by linarith)
  have hc : Cb * (1 + X) ≤ |Cb| * (1 + X) := mul_le_mul_of_nonneg_right hCb (by linarith)
  constructor <;> nlinarith

/-- The logarithmic slack: `√(1 + H⁴) ≤ 2000² · j^(-1/1000)` for `0 < j ≤ 1`, `H = log(1/j)`. -/
theorem sqrt_log_slack {j : ℝ} (hj : 0 < j) (hj1 : j ≤ 1) :
    Real.sqrt (1 + Real.log (1 / j) ^ 4) ≤ 2 * 2000 ^ 2 * j ^ (-(1 / 1000) : ℝ) := by
  set H := Real.log (1 / j) with hH
  have hx : 1 ≤ 1 / j := by rw [le_div_iff₀ hj]; linarith
  have hH0 : 0 ≤ H := Real.log_nonneg hx
  have hlog := Real.log_le_rpow_div (x := 1 / j) (by positivity) (ε := 1 / 2000) (by norm_num)
  have hJ : (1 / j) ^ (1 / 2000 : ℝ) = j ^ (-(1 / 2000) : ℝ) := by
    rw [one_div, Real.inv_rpow hj.le, ← Real.rpow_neg hj.le]
  rw [hJ] at hlog
  have hH1 : H ≤ 2000 * j ^ (-(1 / 2000) : ℝ) := by
    rw [hH]; linarith [show j ^ (-(1 / 2000) : ℝ) / (1 / 2000) = 2000 * j ^ (-(1 / 2000) : ℝ) by
      field_simp]
  have hsq : H ^ 2 ≤ 2000 ^ 2 * j ^ (-(1 / 1000) : ℝ) := by
    have h2 : (j ^ (-(1 / 2000) : ℝ)) ^ 2 = j ^ (-(1 / 1000) : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hj.le]; norm_num
    calc H ^ 2 ≤ (2000 * j ^ (-(1 / 2000) : ℝ)) ^ 2 := pow_le_pow_left₀ hH0 hH1 2
      _ = _ := by rw [mul_pow, h2]
  have hJ1 : 1 ≤ j ^ (-(1 / 1000) : ℝ) :=
    Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj1 (by norm_num)
  have h1 : Real.sqrt (1 + H ^ 4) ≤ 1 + H ^ 2 := by
    rw [Real.sqrt_le_left (by positivity)]
    nlinarith [sq_nonneg H]
  nlinarith

/-! ### The concrete split with the cut `j^(-1/8)` -/

private theorem norm_hat {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : UnitAddTorus (Fin 6)) :
    ‖markedKernelHat L β k‖ = (markedKernelHat L β k).re := by
  have he := (mark_residual_and_kernel_identities_of_inputs
    (@attachment_normalization) (@fourier_mark_norm) hL hβ k).2.2.2.2.1
  rw [he, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg]
  unfold volumeBiasedReal
  refine div_nonneg (integral_nonneg fun ω => ?_) ENNReal.toReal_nonneg
  unfold normalizedVolume zetaReal chiReal
  positivity

private theorem coeff_split {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {s : Set (UnitAddTorus (Fin 6))} (hs : MeasurableSet s) (x : Fin 6 → ℤ) :
    (markedKernel L β x : ℂ) =
      mFourierCoeff (sᶜ.indicator (markedKernelHat L β)) x +
      mFourierCoeff (s.indicator (markedKernelHat L β)) x := by
  have hi : Integrable (markedKernelHat L β) volume :=
    (Auxiliary2527.continuous_hat hβ).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← mFourierCoeff_add (hi.indicator hs.compl) (hi.indicator hs)]
  have hsum : sᶜ.indicator (markedKernelHat L β) + s.indicator (markedKernelHat L β) =
      markedKernelHat L β := by
    funext k
    by_cases hk : k ∈ s <;> simp [hk]
  rw [hsum]
  have ha : Summable (fun n => ‖(markedKernel L β n : ℂ)‖) := by
    simp only [Complex.norm_real, Real.norm_of_nonneg (Auxiliary2527.kernel_nonneg L β _)]
    exact (Auxiliary75.marked_mass hβ).1
  exact (TauCeti.UnitAddTorus.mFourierCoeff_tsum_smul_mFourier ha x).symm

private theorem conjugate_three : (3 / 2 : ℝ≥0∞).HolderConjugate 3 := by
  have : (3 : ℝ≥0∞).HolderConjugate (3 / 2) := by
    rw [ENNReal.holderConjugate_iff, ENNReal.inv_div (by simp) (by simp), ← one_div,
      ENNReal.div_add_div_same, show (1 : ℝ≥0∞) + 2 = 3 by norm_num]
    exact ENNReal.div_self (by simp) (by simp)
  exact ENNReal.HolderConjugate.symm

private theorem scaled_domination {L : ℕ} {β : ℝ≥0}
    {p q : ℝ≥0∞} [p.HolderConjugate q] (hp : p ≤ 2)
    {g : UnitAddTorus (Fin 6) → ℂ} (hg : AEStronglyMeasurable g volume)
    {f : (Fin 6 → ℤ) → ℝ} (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ ‖mFourierCoeff g x‖) :
    scaledNorm L β q f ≤ eLpNorm g p (nuMeasure L β) := by
  refine le_trans ?_ (scaledNorm_mFourierCoeff_le (q := q) L β hg hp)
  unfold scaledNorm
  refine mul_le_mul_right (eLpNorm_mono (measurable_of_countable f).aestronglyMeasurable
    (fun x => ?_)) _
  rw [Real.norm_of_nonneg (hf x)]
  exact hfg x

private theorem tail_norm {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {s : Set (UnitAddTorus (Fin 6))}
    (hs : MeasurableSet s) {C t : ℝ} (hC : 0 < C) (ht : 0 < t)
    (h : (∫⁻ k in s, ENNReal.ofReal ((markedKernelHat L β k).re ^ 2) ∂nuMeasure L β) ≤
      ENNReal.ofReal (C * t ^ (14 / 100 : ℝ))) :
    eLpNorm (s.indicator (markedKernelHat L β)) 2 (nuMeasure L β) ≤
      ENNReal.ofReal (Real.sqrt C * t ^ (7 / 100 : ℝ)) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (Auxiliary2527.continuous_hat hβ).aestronglyMeasurable, ENNReal.toReal_ofNat]
  have he (k : UnitAddTorus (Fin 6)) : ‖markedKernelHat L β k‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ((markedKernelHat L β k).re ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      norm_hat hL hβ]
    norm_num
  simp_rw [he]
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul ht.le, Real.sqrt_eq_rpow,
    show (14 / 100 : ℝ) * (1 / 2) = 7 / 100 by norm_num]

private theorem floor_bound {t d u : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ 1 / 10) (hu : 1 ≤ u)
    (hur : u ≤ 2 * t ^ (-1 / 8 : ℝ)) :
    t ^ (min (3 / 5 : ℝ) 1 - d) ≤ 16 * u ^ (-4 + d) := by
  have hu0 : 0 < u := zero_lt_one.trans_le hu
  calc
    _ ≤ t ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge ht ht1 (by norm_num; linarith)
    _ = 16 * (2 * t ^ (-1 / 8 : ℝ)) ^ (-4 : ℝ) := by
      rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht.le,
        show (-1 / 8 : ℝ) * (-4) = 1 / 2 by norm_num, Real.rpow_neg (by norm_num)]
      norm_num
      ring
    _ ≤ 16 * u ^ (-4 : ℝ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_nonpos hu0 hur (by norm_num)) (by norm_num)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hu (by linarith)) (by norm_num)

private theorem low_powers {t ε d r : ℝ} (ht : 0 < t) (ht1 : t ≤ 1)
    (hd : 0 < d) (hd1 : d ≤ 1 / 10) (hde : 2 * d ≤ ε)
    (hr : 0 ≤ r) (hcut : r ≤ t ^ (-1 / 8 : ℝ)) :
    (1 + r) ^ (-4 + d) + t ^ (min (3 / 5 : ℝ) 1 - d) ≤
      (17 * 2 ^ (2 * d) * t ^ (-ε / 8)) * (1 + r) ^ (-2 + (-2 - d)) := by
  have hR : 1 ≤ t ^ (-1 / 8 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge ht ht1
      (show (-1 / 8 : ℝ) ≤ 0 by norm_num)
  have hur : 1 + r ≤ 2 * t ^ (-1 / 8 : ℝ) := by linarith
  have hfloor := floor_bound ht ht1 hd hd1 (le_add_of_nonneg_right hr) hur
  have hpow : (1 + r) ^ (2 * d) ≤ 2 ^ (2 * d) * t ^ (-ε / 8) := by
    refine (Real.rpow_le_rpow (by positivity) hur (show 0 ≤ 2 * d by positivity)).trans ?_
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul ht.le]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge ht ht1
      (by linarith)) (by positivity)
  calc
    _ ≤ 17 * (1 + r) ^ (-4 + d) := by linarith
    _ = 17 * (1 + r) ^ (2 * d) * (1 + r) ^ (-2 + (-2 - d)) := by
      rw [mul_assoc, ← Real.rpow_add (by positivity)]
      ring_nf
    _ ≤ _ := by rw [mul_assoc 17 (2 ^ _)]; gcongr

private theorem low_norm {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {t ε d C D : ℝ}
    (ht : 0 < t) (ht1 : t ≤ 1) (hd : 0 < d) (hd1 : d ≤ 1 / 10)
    (hde : 2 * d ≤ ε) (hC : 0 < C)
    (hD : eLpNorm (Auxiliary344.profile (corrLength L β) (-2 - d)) (3 / 2) (nuMeasure L β) ≤
      ENNReal.ofReal D)
    (henv : ∀ k : UnitAddTorus (Fin 6), (markedKernelHat L β k).re ≤ C *
      ((1 + torusFreqNorm k * corrLength L β) ^ (-4 + d) +
        t ^ (min (3 / 5 : ℝ) 1 - d)))
    {s : Set (UnitAddTorus (Fin 6))} (hs : MeasurableSet s)
    (hcut : ∀ k ∈ s, torusFreqNorm k * corrLength L β ≤ t ^ (-1 / 8 : ℝ)) :
    eLpNorm (s.indicator (markedKernelHat L β)) (3 / 2) (nuMeasure L β) ≤
      ENNReal.ofReal (C * (17 * 2 ^ (2 * d)) * D * t ^ (-ε / 8)) := by
  let ξ := corrLength L β
  have hξ : 0 ≤ ξ := corrLength_nonneg _ _
  let A := C * (17 * 2 ^ (2 * d) * t ^ (-ε / 8))
  have hA : 0 ≤ A := by unfold A; positivity
  calc
    _ ≤ eLpNorm (A • Auxiliary344.profile ξ (-2 - d)) (3 / 2) (nuMeasure L β) := by
      apply eLpNorm_mono ((Auxiliary2527.continuous_hat hβ).measurable.indicator hs).aestronglyMeasurable
      intro k
      by_cases hk : k ∈ s
      · rw [Set.indicator_of_mem hk, norm_hat hL hβ, Pi.smul_apply, smul_eq_mul,
          Real.norm_of_nonneg (mul_nonneg hA (Auxiliary344.profile_nonneg _ _ hξ k))]
        have hr : 0 ≤ torusFreqNorm k * ξ := by unfold torusFreqNorm; positivity
        refine (henv k).trans ?_
        unfold A
        rw [mul_assoc]
        exact mul_le_mul_of_nonneg_left ((low_powers ht ht1 hd hd1 hde hr (hcut k hk)).trans
          (mul_le_mul_of_nonneg_left (Auxiliary344.radial_le_profile ξ (-2 - d) hξ
            (by linarith) k) (by positivity))) hC.le
      · rw [Set.indicator_of_notMem hk, norm_zero]
        exact norm_nonneg _
    _ ≤ ENNReal.ofReal A * ENNReal.ofReal D := by
      rw [eLpNorm_const_smul, Real.eNorm_eq_ofReal hA]
      exact mul_le_mul_right hD _
    _ = _ := by
      rw [← ENNReal.ofReal_mul hA]
      unfold A
      congr 1
      ring

/-- The concrete split with the cut `j^(-1/8)` at one intensity, from the envelope with floor
`j^(1-d)` and the tail beyond the cut. -/
theorem split_j {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {ς d Cenv Crow D₁ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 10) (hde : 2 * d ≤ ς)
    (hCenv : 0 < Cenv) (hCrow : 0 < Crow) (hj : 0 < entryJ L) (hj1 : entryJ L ≤ 1)
    (henv : ∀ θ, (markedKernelHat L b θ).re ≤
      Cenv * ((1 + torusFreqNorm θ * corrLength L b) ^ (-4 + d) + entryJ L ^ (1 - d)))
    (htail : (∫⁻ θ in {θ | entryJ L ^ (-(1 / 8) : ℝ) < torusFreqNorm θ * corrLength L b},
      ENNReal.ofReal ((markedKernelHat L b θ).re ^ 2) ∂nuMeasure L b) ≤
        ENNReal.ofReal (Crow * entryJ L ^ (14 / 100 : ℝ)))
    (hD₁ : eLpNorm (Auxiliary344.profile (corrLength L b) (-2 - d)) (ENNReal.ofReal (3 / 2))
      (nuMeasure L b) ≤ ENNReal.ofReal D₁) :
    scaledNorm L b 3 (fun x => min (markedKernel L b x) ‖∫ θ in {θ : UnitAddTorus (Fin 6) |
        torusFreqNorm θ * corrLength L b ≤ entryJ L ^ (-(1/8) : ℝ)},
        markedKernelHat L b θ * conj (mFourier x θ)‖) ≤
      ENNReal.ofReal (Cenv * (17 * 2 ^ (2 * d)) * D₁ * entryJ L ^ (-ς / 8)) ∧
    scaledNorm L b 2 (fun x => markedKernel L b x - min (markedKernel L b x)
        ‖∫ θ in {θ : UnitAddTorus (Fin 6) |
        torusFreqNorm θ * corrLength L b ≤ entryJ L ^ (-(1/8) : ℝ)},
        markedKernelHat L b θ * conj (mFourier x θ)‖) ≤
      ENNReal.ofReal (Real.sqrt Crow * entryJ L ^ (7 / 100 : ℝ)) := by
  set j := entryJ L with hjdef
  set s := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
    j ^ (-(1/8) : ℝ)} with hsdef
  have hs : MeasurableSet s := Auxiliary2527.measurableSet_cut _ _
  have hm := (Auxiliary2527.continuous_hat hb).measurable
  have hD₁' := hD₁
  rw [Auxiliary2527.ofReal_three_halves] at hD₁'
  -- the two Fourier norms
  have hlo : eLpNorm (s.indicator (markedKernelHat L b)) (3 / 2) (nuMeasure L b) ≤
      ENNReal.ofReal (Cenv * (17 * 2 ^ (2 * d)) * D₁ * j ^ (-ς / 8)) := by
    have henv' : ∀ k : UnitAddTorus (Fin 6), (markedKernelHat L b k).re ≤ Cenv *
        ((1 + torusFreqNorm k * corrLength L b) ^ (-4 + d) +
          j ^ (min (3 / 5 : ℝ) 1 - d)) := by
      intro k
      have hfl : j ^ (1 - d) ≤ j ^ (min (3 / 5 : ℝ) 1 - d) :=
        Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num)
      exact (henv k).trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl hfl) hCenv.le)
    exact low_norm hL hb hj hj1 hd hd1 hde hCenv hD₁' henv' hs (fun k hk => by
      rw [show (-1 / 8 : ℝ) = -(1 / 8) by norm_num]
      exact hk)
  have hhi : eLpNorm (sᶜ.indicator (markedKernelHat L b)) 2 (nuMeasure L b) ≤
      ENNReal.ofReal (Real.sqrt Crow * j ^ (7 / 100 : ℝ)) := by
    have hcompl : sᶜ = {θ | j ^ (-(1 / 8) : ℝ) < torusFreqNorm θ * corrLength L b} := by
      ext θ
      simp [s, not_le]
    have hs' : MeasurableSet {θ | j ^ (-(1 / 8) : ℝ) < torusFreqNorm θ * corrLength L b} :=
      hcompl ▸ hs.compl
    rw [hcompl]
    exact tail_norm hL hb hs' hCrow hj htail
  have hlow : ∀ x, ‖∫ θ in s, markedKernelHat L b θ * conj (mFourier x θ)‖ =
      ‖mFourierCoeff (s.indicator (markedKernelHat L b)) x‖ := fun x => by
    rw [Auxiliary2527.cut_integral_eq hs]
  have h₀ : ∀ x, 0 ≤ min (markedKernel L b x)
      ‖∫ θ in s, markedKernelHat L b θ * conj (mFourier x θ)‖ :=
    fun x => le_min (Auxiliary2527.kernel_nonneg L b x) (norm_nonneg _)
  have hp : (3 / 2 : ℝ≥0∞) ≤ 2 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  have := conjugate_three
  refine ⟨?_, ?_⟩
  · refine (scaled_domination hp (hm.indicator hs).aestronglyMeasurable h₀
      (fun x => ?_)).trans hlo
    rw [← hlow]
    exact min_le_right _ _
  · refine (scaled_domination (p := 2) le_rfl (hm.indicator hs.compl).aestronglyMeasurable
      (fun x => sub_nonneg.mpr (min_le_left _ _)) (fun x => ?_)).trans hhi
    have h : markedKernel L b x ≤ ‖mFourierCoeff (s.indicator (markedKernelHat L b)) x‖ +
        ‖mFourierCoeff (sᶜ.indicator (markedKernelHat L b)) x‖ := by
      calc
        _ = ‖(markedKernel L b x : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (Auxiliary2527.kernel_nonneg L b x)]
        _ ≤ _ := by
          rw [coeff_split hb hs.compl x, compl_compl]
          exact norm_add_le _ _
    rw [hlow]
    apply sub_le_iff_le_add'.mpr
    rw [← min_add_add_right]
    exact le_min (le_add_of_nonneg_right (norm_nonneg _)) h

/-! ### Measurability along an intensity path -/

/-- The low part of the split with a fixed cut `R` is measurable in the intensity. -/
theorem meas_low (L : ℕ) (R : ℝ) (x : Fin 6 → ℤ) :
    Measurable fun b : ℝ≥0 => min (markedKernel L b x)
      ‖∫ θ in {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤ R},
        markedKernelHat L b θ * conj (mFourier x θ)‖ := by
  have hw : Measurable fun p : ℝ≥0 × UnitAddTorus (Fin 6) =>
      torusFreqNorm p.2 * corrLength L p.1 := by
    refine Measurable.mul ?_ ((Auxiliary2527.meas_corrLength L).comp measurable_fst)
    unfold torusFreqNorm
    fun_prop
  let F : ℝ≥0 × UnitAddTorus (Fin 6) → ℂ := fun p =>
    if torusFreqNorm p.2 * corrLength L p.1 ≤ R then
      markedKernelHat L p.1 p.2 * conj (mFourier x p.2) else 0
  have hF : Measurable F :=
    Measurable.ite (measurableSet_le hw measurable_const) ((Auxiliary2527.meas_hat L).mul
      ((Complex.continuous_conj.comp (mFourier x).continuous).measurable.comp measurable_snd))
      measurable_const
  have hI : Measurable fun b : ℝ≥0 => ∫ θ, F (b, θ) :=
    (hF.stronglyMeasurable.integral_prod_right'
      (ν := (volume : Measure (UnitAddTorus (Fin 6))))).measurable
  refine (Auxiliary2527.meas_markedKernel L x).min (Measurable.norm ?_)
  convert hI using 1
  funext b
  rw [← integral_indicator]
  · congr 1
  · apply measurableSet_le _ measurable_const
    unfold torusFreqNorm
    fun_prop

/-- The two parts of the split with a fixed cut are measurable in the intensity. -/
theorem meas_qPart (L : ℕ) (R : ℝ) (i : Fin 2) (x : Fin 6 → ℤ) :
    Measurable fun b : ℝ≥0 =>
      if i = 0 then min (markedKernel L b x)
        ‖∫ θ in {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤ R},
          markedKernelHat L b θ * conj (mFourier x θ)‖
      else markedKernel L b x - min (markedKernel L b x)
        ‖∫ θ in {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤ R},
          markedKernelHat L b θ * conj (mFourier x θ)‖ := by
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    exact meas_low L R x
  · simp only [hi, ↓reduceIte]
    exact (Auxiliary2527.meas_markedKernel L x).sub (meas_low L R x)

/-- The clipped coefficient along an intensity path, with a constant logarithm `H`. -/
theorem aemeas_coeff {L : ℕ} {μ : Measure ℝ} {φ : ℝ → ℝ≥0} (hφ : AEMeasurable φ μ) (H : ℝ)
    (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    AEMeasurable (fun r => if (twoPointOff L (φ r) A x y).toReal = 0 then 0 else
      min ((H ^ 2)⁻¹)
        (r * sigmaOff L (φ r) A x y / (twoPointOff L (φ r) A x y).toReal)) μ := by
  let τf : ℝ × ℝ≥0 → ℝ := fun p => (twoPointOff L p.2 A x y).toReal
  let σf : ℝ × ℝ≥0 → ℝ := fun p => sigmaOff L p.2 A x y
  have hτ : Measurable τf := (Auxiliary2527.meas_twoPointOff L A x y).comp measurable_snd
  have hσ : Measurable σf :=
    ((Auxiliary2527.meas_sigmaOff L A x y).comp NNReal.continuous_coe.measurable).comp measurable_snd
  let G : ℝ × ℝ≥0 → ℝ := fun p => if τf p = 0 then 0 else
    min ((H ^ 2)⁻¹) (p.1 * σf p / τf p)
  have hm2 : Measurable fun p : ℝ × ℝ≥0 => min ((H ^ 2)⁻¹) (p.1 * σf p / τf p) :=
    Measurable.min measurable_const ((measurable_fst.mul hσ).div hτ)
  have hG : Measurable G :=
    Measurable.ite (measurableSet_eq_fun hτ measurable_const) measurable_const hm2
  have h := hG.comp_aemeasurable (aemeasurable_id.prodMk hφ)
  exact h

/-- The source along an intensity path, with a constant logarithm `H`. -/
theorem aemeas_source {L : ℕ} {μ : Measure ℝ} {φ : ℝ → ℝ≥0} (hφ : AEMeasurable φ μ) (H : ℝ)
    (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    AEMeasurable (fun r => sigmaOff L (φ r) A x y -
      (if (twoPointOff L (φ r) A x y).toReal = 0 then 0 else
        min ((H ^ 2)⁻¹)
          (r * sigmaOff L (φ r) A x y / (twoPointOff L (φ r) A x y).toReal)) *
        (twoPointOff L (φ r) A x y).toReal / r) μ := by
  have hσ := ((Auxiliary2527.meas_sigmaOff L A x y).comp
    NNReal.continuous_coe.measurable).comp_aemeasurable hφ
  have hτ := (Auxiliary2527.meas_twoPointOff L A x y).comp_aemeasurable hφ
  exact hσ.sub (((aemeas_coeff hφ H A x y).mul hτ).div aemeasurable_id)

end Auxiliary2619
end Z6
