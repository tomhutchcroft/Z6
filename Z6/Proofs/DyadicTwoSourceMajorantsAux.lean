module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
import Z6.Assembly.AttachmentNormalization
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Foundations.FourierMarkNorm
public import Z6.Proofs.RootedTestRefinedTreeNormAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-! # Dyadic two-source majorants: helpers -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2527

def SplitBounds (L : ℕ) (b : ℝ≥0) (ς A0 A1 : ℝ) : Prop :=
  scaledNorm L b 3 (fun x => min (markedKernel L b x) ‖∫ θ in {θ : UnitAddTorus (Fin 6) |
      torusFreqNorm θ * corrLength L b ≤ flowLambda L b ^ (-(1/8) : ℝ)},
      markedKernelHat L b θ * conj (mFourier x θ)‖) ≤
    ENNReal.ofReal (A0 * flowLambda L b ^ (-ς / 8)) ∧
  scaledNorm L b 2 (fun x => markedKernel L b x - min (markedKernel L b x)
      ‖∫ θ in {θ : UnitAddTorus (Fin 6) |
      torusFreqNorm θ * corrLength L b ≤ flowLambda L b ^ (-(1/8) : ℝ)},
      markedKernelHat L b θ * conj (mFourier x θ)‖) ≤
    ENNReal.ofReal (A1 * flowLambda L b ^ (7 / 100 : ℝ))

/-- The split bounds, unfolded. -/
theorem splitBounds_iff {L : ℕ} {b : ℝ≥0} {ς A0 A1 : ℝ} :
    SplitBounds L b ς A0 A1 ↔
      scaledNorm L b 3 (fun x => min (markedKernel L b x) ‖∫ θ in {θ : UnitAddTorus (Fin 6) |
          torusFreqNorm θ * corrLength L b ≤ flowLambda L b ^ (-(1/8) : ℝ)},
          markedKernelHat L b θ * conj (mFourier x θ)‖) ≤
        ENNReal.ofReal (A0 * flowLambda L b ^ (-ς / 8)) ∧
      scaledNorm L b 2 (fun x => markedKernel L b x - min (markedKernel L b x)
          ‖∫ θ in {θ : UnitAddTorus (Fin 6) |
          torusFreqNorm θ * corrLength L b ≤ flowLambda L b ^ (-(1/8) : ℝ)},
          markedKernelHat L b θ * conj (mFourier x θ)‖) ≤
        ENNReal.ofReal (A1 * flowLambda L b ^ (7 / 100 : ℝ)) := Iff.rfl

/-- Enlarging the constants of the split bounds. -/
theorem splitBounds_mono {L : ℕ} {b : ℝ≥0} {ς a0 a1 A0 A1 : ℝ} (h0 : a0 ≤ A0) (h1 : a1 ≤ A1)
    (hl0 : 0 ≤ flowLambda L b) (h : SplitBounds L b ς a0 a1) : SplitBounds L b ς A0 A1 :=
  ⟨h.1.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h0 (Real.rpow_nonneg hl0 _))),
    h.2.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hl0 _)))⟩

/-- The proportional split of a real mass `m` between three nonnegative weights. -/
theorem split3 {m g₀ g₁ e : ℝ} (h₀ : 0 ≤ g₀) (h₁ : 0 ≤ g₁) (he : 0 ≤ e)
    (hD : g₀ + g₁ + e = 0 → m ≤ 0) :
    ENNReal.ofReal (m * g₀ / (g₀ + g₁ + e)) + ENNReal.ofReal (m * g₁ / (g₀ + g₁ + e)) +
      ENNReal.ofReal (m * e / (g₀ + g₁ + e)) = ENNReal.ofReal m := by
  rcases (add_nonneg (add_nonneg h₀ h₁) he).eq_or_lt with hD0 | hDp
  · simp only [← hD0, div_zero, ENNReal.ofReal_zero, add_zero]
    exact (ENNReal.ofReal_eq_zero.mpr (hD hD0.symm)).symm
  rcases le_or_gt 0 m with hm | hm
  · rw [← ENNReal.ofReal_add (by positivity) (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity)]
    congr 1
    field_simp
  · have z (g : ℝ) (hg : 0 ≤ g) : ENNReal.ofReal (m * g / (g₀ + g₁ + e)) = 0 :=
      ENNReal.ofReal_eq_zero.mpr (div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg hm.le hg) hDp.le)
    rw [z _ h₀, z _ h₁, z _ he, ENNReal.ofReal_eq_zero.mpr hm.le]
    simp

/-- Minkowski's integral inequality for the counting measure on the sites. -/
theorem mink {p : ℝ} (hp : 1 < p) {μ : Measure ℝ} (F : ℝ → (Fin 6 → ℤ) → ℝ≥0∞)
    (hF : ∀ x, AEMeasurable (fun s => F s x) μ)
    (hfin : ∑' x, ∫⁻ s, F s x ∂μ < ⊤) :
    (∑' x, (∫⁻ s, F s x ∂μ) ^ p) ^ (1 / p) ≤ ∫⁻ s, (∑' x, F s x ^ p) ^ (1 / p) ∂μ := by
  set G : (Fin 6 → ℤ) → ℝ≥0∞ := fun x => ∫⁻ s, F s x ∂μ with hGdef
  set S := ∑' x, G x
  have hp0 : 0 < p := by linarith
  have hp1 : 0 < p - 1 := by linarith
  let q := p / (p - 1)
  have hpq : p.HolderConjugate q := Real.HolderConjugate.conjExponent hp
  have hGS : ∀ x, G x ≤ S := fun x => le_tsum G x
  have hpow : ∀ y : ℝ≥0∞, y ^ p = y ^ (p - 1) * y := by
    intro y
    conv_lhs => rw [show p = (p - 1) + 1 by ring]
    rw [ENNReal.rpow_add_of_nonneg _ _ hp1.le zero_le_one, ENNReal.rpow_one]
  have hN : ∑' x, G x ^ p < ⊤ := by
    have hle : ∀ x, G x ^ p ≤ S ^ (p - 1) * G x := by
      intro x
      rw [hpow]
      gcongr
      exact hGS x
    calc ∑' x, G x ^ p ≤ ∑' x, S ^ (p - 1) * G x := tsum_le_tsum hle
      _ = S ^ (p - 1) * S := ENNReal.tsum_mul_left
      _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp1.le hfin.ne) hfin
  set N := ∑' x, G x ^ p
  set I := ∫⁻ s, (∑' x, F s x ^ p) ^ (1 / p) ∂μ
  have hkey : N ≤ N ^ (1 / q) * I := by
    have e1 : N = ∑' x, ∫⁻ s, G x ^ (p - 1) * F s x ∂μ := by
      refine tsum_congr fun x => ?_
      rw [lintegral_const_mul'' _ (hF x), hpow]
    have hNq : N ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by
      have : 0 < q := hpq.symm.pos
      positivity) hN.ne
    calc N = ∑' x, ∫⁻ s, G x ^ (p - 1) * F s x ∂μ := e1
      _ = ∫⁻ s, ∑' x, G x ^ (p - 1) * F s x ∂μ :=
          (lintegral_tsum (fun x => (hF x).const_mul _)).symm
      _ ≤ ∫⁻ s, N ^ (1 / q) * (∑' x, F s x ^ p) ^ (1 / p) ∂μ := lintegral_mono fun s => ?_
      _ = N ^ (1 / q) * I := lintegral_const_mul' _ _ hNq
    have hh := ENNReal.lintegral_mul_le_Lp_mul_Lq (Measure.count) hpq
      (f := fun x => F s x) (g := fun x => G x ^ (p - 1))
      (measurable_of_countable _).aemeasurable (measurable_of_countable _).aemeasurable
    simp only [lintegral_count, Pi.mul_apply] at hh
    have hq : (fun x => (G x ^ (p - 1)) ^ q) = fun x => G x ^ p := by
      funext x
      rw [← ENNReal.rpow_mul]
      congr 1
      simp only [q]
      field_simp
    rw [hq] at hh
    calc ∑' x, G x ^ (p - 1) * F s x = ∑' x, F s x * G x ^ (p - 1) :=
          tsum_congr fun x => mul_comm _ _
      _ ≤ _ := hh
      _ = _ := mul_comm _ _
  by_cases hN0 : N = 0
  · rw [hN0, ENNReal.zero_rpow_of_pos (by positivity)]
    exact zero_le
  have hsplit : N = N ^ (1 / q) * N ^ (1 / p) := by
    rw [← ENNReal.rpow_add _ _ hN0 hN.ne]
    have : 1 / q + 1 / p = 1 := by
      have := hpq.inv_add_inv_eq_one
      simpa [one_div, add_comm] using this
    rw [this, ENNReal.rpow_one]
  nth_rewrite 1 [hsplit] at hkey
  have hne : N ^ (1 / q) ≠ 0 := by
    intro h
    rcases ENNReal.rpow_eq_zero_iff.mp h with h | h
    · exact hN0 h.1
    · exact absurd h.1 hN.ne
  have hnt : N ^ (1 / q) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by
    have : 0 < q := hpq.symm.pos
    positivity) hN.ne
  exact (ENNReal.mul_le_mul_iff_right hne hnt).mp hkey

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

theorem kernel_nonneg (L : ℕ) (β : ℝ≥0) (x : Fin 6 → ℤ) :
    0 ≤ markedKernel L β x :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

theorem continuous_hat {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Continuous (markedKernelHat L β) :=
  (Auxiliary269.fourier_facts _ (kernel_nonneg L β) (Auxiliary75.marked_mass hβ).1).2.1

private theorem coeff_split {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {s : Set (UnitAddTorus (Fin 6))} (hs : MeasurableSet s) (x : Fin 6 → ℤ) :
    (markedKernel L β x : ℂ) =
      mFourierCoeff (sᶜ.indicator (markedKernelHat L β)) x +
      mFourierCoeff (s.indicator (markedKernelHat L β)) x := by
  have hi : Integrable (markedKernelHat L β) volume :=
    (continuous_hat hβ).integrable_of_hasCompactSupport (.of_compactSpace _)
  rw [← mFourierCoeff_add (hi.indicator hs.compl) (hi.indicator hs)]
  have hsum : sᶜ.indicator (markedKernelHat L β) + s.indicator (markedKernelHat L β) =
      markedKernelHat L β := by
    funext k
    by_cases hk : k ∈ s <;> simp [hk]
  rw [hsum]
  have ha : Summable (fun n => ‖(markedKernel L β n : ℂ)‖) := by
    simp only [Complex.norm_real, Real.norm_of_nonneg (kernel_nonneg L β _)]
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

theorem cut_integral_eq {L : ℕ} {β : ℝ≥0} {s : Set (UnitAddTorus (Fin 6))}
    (hs : MeasurableSet s) (x : Fin 6 → ℤ) :
    ∫ θ in s, markedKernelHat L β θ * conj (mFourier x θ) =
      mFourierCoeff (s.indicator (markedKernelHat L β)) x := by
  rw [mFourierCoeff, ← integral_indicator hs]
  have h : (s.indicator fun θ => markedKernelHat L β θ * conj (mFourier x θ)) =
      fun t => mFourier (-x) t • s.indicator (markedKernelHat L β) t := by
    funext θ
    by_cases hθ : θ ∈ s
    · simp [hθ, mFourier_neg, mul_comm]
    · simp [hθ]
  rw [h, TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle]
  rfl

theorem measurableSet_cut (ξ R : ℝ) :
    MeasurableSet {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * ξ ≤ R} := by
  apply measurableSet_le _ measurable_const
  unfold torusFreqNorm
  fun_prop

/-- The two split bounds from the Fourier norms of the clipped transform on the cut ball
and on its complement. -/
theorem splitBounds_of_norms {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {ς A0 A1 : ℝ}
    (hlo : eLpNorm ({θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
        flowLambda L b ^ (-(1/8) : ℝ)}.indicator (markedKernelHat L b)) (3 / 2)
        (nuMeasure L b) ≤ ENNReal.ofReal (A0 * flowLambda L b ^ (-ς / 8)))
    (hhi : eLpNorm ({θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
        flowLambda L b ^ (-(1/8) : ℝ)}ᶜ.indicator (markedKernelHat L b)) 2
        (nuMeasure L b) ≤ ENNReal.ofReal (A1 * flowLambda L b ^ (7 / 100 : ℝ))) :
    SplitBounds L b ς A0 A1 := by
  set s := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
    flowLambda L b ^ (-(1/8) : ℝ)} with hsdef
  have hs : MeasurableSet s := measurableSet_cut _ _
  have hm := (continuous_hat hb).measurable
  have hlow : ∀ x, ‖∫ θ in s, markedKernelHat L b θ * conj (mFourier x θ)‖ =
      ‖mFourierCoeff (s.indicator (markedKernelHat L b)) x‖ := fun x => by
    rw [cut_integral_eq hs]
  have h₀ : ∀ x, 0 ≤ min (markedKernel L b x)
      ‖∫ θ in s, markedKernelHat L b θ * conj (mFourier x θ)‖ :=
    fun x => le_min (kernel_nonneg L b x) (norm_nonneg _)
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
          rw [Complex.norm_real, Real.norm_of_nonneg (kernel_nonneg L b x)]
        _ ≤ _ := by
          rw [coeff_split hb hs.compl x, compl_compl]
          exact norm_add_le _ _
    rw [hlow]
    apply sub_le_iff_le_add'.mpr
    rw [← min_add_add_right]
    exact le_min (le_add_of_nonneg_right (norm_nonneg _)) h

private theorem tail_norm {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {s : Set (UnitAddTorus (Fin 6))}
    (hs : MeasurableSet s) {C t : ℝ} (hC : 0 < C) (ht : 0 < t)
    (h : (∫⁻ k in s, ENNReal.ofReal ((markedKernelHat L β k).re ^ 2) ∂nuMeasure L β) ≤
      ENNReal.ofReal (C * t ^ (14 / 100 : ℝ))) :
    eLpNorm (s.indicator (markedKernelHat L β)) 2 (nuMeasure L β) ≤
      ENNReal.ofReal (Real.sqrt C * t ^ (7 / 100 : ℝ)) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (continuous_hat hβ).aestronglyMeasurable, ENNReal.toReal_ofNat]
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

-- for a general exponent.
theorem profile_bound {e q : ℝ} (hq : 0 < q) (he : 6 < q * (2 - e)) :
    ∃ D > (0 : ℝ), ∀ (L : ℕ) (β : ℝ≥0), 0 < corrLength L β →
      eLpNorm (Auxiliary344.profile (corrLength L β) e) (ENNReal.ofReal q) (nuMeasure L β) ≤
        ENNReal.ofReal D := by
  let D := (2 / (q * (2 - e) / 6 - 1)) ^ (6 / q)
  have hD : 0 < D := by
    have : 0 < q * (2 - e) / 6 - 1 := by
      have : 1 < q * (2 - e) / 6 := by rw [lt_div_iff₀ (by norm_num)]; linarith
      linarith
    exact Real.rpow_pos_of_pos (div_pos (by norm_num) this) _
  refine ⟨D, hD, ?_⟩
  intro L β hξ
  let ξ := corrLength L β
  have h := Auxiliary344.profile_norm ξ e q hξ hq he
  rw [eLpNorm_nuMeasure hξ]
  refine (mul_le_mul_right h _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change ξ ^ (6 * (ENNReal.ofReal q).toReal⁻¹) * (D * ξ ^ (-6 / q)) ≤ D
  rw [ENNReal.toReal_ofReal hq.le, mul_left_comm, ← Real.rpow_add hξ]
  have : 6 * q⁻¹ + -6 / q = 0 := by field_simp; ring
  rw [this, Real.rpow_zero, mul_one]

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
      apply eLpNorm_mono ((continuous_hat hβ).measurable.indicator hs).aestronglyMeasurable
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

/-- The high part beyond `R`: the given tail beyond `J` plus the envelope on the annulus,
dominated by a profile with three fifths of a power to spare. -/
private theorem high_norm {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {R J C B D t d : ℝ} (hR : 0 < R)
    (hC : 0 < C) (hB : 0 < B) (ht : 0 < t)
    (henv : ∀ k : UnitAddTorus (Fin 6), R < torusFreqNorm k * corrLength L β →
      torusFreqNorm k * corrLength L β ≤ J →
      (markedKernelHat L β k).re ≤ C * (1 + torusFreqNorm k * corrLength L β) ^ (-4 + d))
    (hd2 : d ≤ 1)
    (htail : (∫⁻ k in {k | J < torusFreqNorm k * corrLength L β},
      ENNReal.ofReal ((markedKernelHat L β k).re ^ 2) ∂nuMeasure L β) ≤
      ENNReal.ofReal (B * t ^ (14 / 100 : ℝ)))
    (hD : eLpNorm (Auxiliary344.profile (corrLength L β) (-(7 / 5) + d)) (ENNReal.ofReal 2)
      (nuMeasure L β) ≤ ENNReal.ofReal D) :
    eLpNorm ({k | R < torusFreqNorm k * corrLength L β}.indicator (markedKernelHat L β)) 2
      (nuMeasure L β) ≤ ENNReal.ofReal (Real.sqrt B * t ^ (7 / 100 : ℝ)) +
        ENNReal.ofReal (C * R ^ (-(3 / 5) : ℝ) * D) := by
  let ξ := corrLength L β
  have hξ : 0 ≤ ξ := corrLength_nonneg _ _
  have hmJ : MeasurableSet {k : UnitAddTorus (Fin 6) | J < torusFreqNorm k * ξ} := by
    apply measurableSet_lt measurable_const
    unfold torusFreqNorm
    fun_prop
  have hmR : MeasurableSet {k : UnitAddTorus (Fin 6) | R < torusFreqNorm k * ξ} := by
    apply measurableSet_lt measurable_const
    unfold torusFreqNorm
    fun_prop
  have hm := (continuous_hat hβ).measurable
  let A := C * R ^ (-(3 / 5) : ℝ)
  have hA : 0 ≤ A := by positivity
  let f1 := {k : UnitAddTorus (Fin 6) | J < torusFreqNorm k * ξ}.indicator (markedKernelHat L β)
  let g : UnitAddTorus (Fin 6) → ℝ := fun k => ‖f1 k‖ + A * Auxiliary344.profile ξ (-(7 / 5) + d) k
  have hg1 : AEStronglyMeasurable (fun k => ‖f1 k‖) (nuMeasure L β) :=
    (hm.indicator hmJ).norm.aestronglyMeasurable
  have hg2 : AEStronglyMeasurable (fun k => A * Auxiliary344.profile ξ (-(7 / 5) + d) k)
      (nuMeasure L β) :=
    (continuous_const.mul (Auxiliary344.continuous_profile _ _ hξ)).aestronglyMeasurable
  calc
    _ ≤ eLpNorm g 2 (nuMeasure L β) := by
      refine eLpNorm_mono_real ((hm.indicator hmR).aestronglyMeasurable) (fun k => ?_)
      have hp0 := Auxiliary344.profile_nonneg ξ (-(7 / 5) + d) hξ k
      have hw : 0 ≤ torusFreqNorm k * ξ := by unfold torusFreqNorm; positivity
      by_cases hk : R < torusFreqNorm k * ξ
      · rw [Set.indicator_of_mem (show k ∈ {k | R < torusFreqNorm k * ξ} from hk)]
        by_cases hJ : J < torusFreqNorm k * ξ
        · have : f1 k = markedKernelHat L β k :=
            Set.indicator_of_mem (show k ∈ {k | J < torusFreqNorm k * ξ} from hJ) _
          simp only [g, this]
          linarith [mul_nonneg hA hp0]
        · have : f1 k = 0 :=
            Set.indicator_of_notMem (show k ∉ {k | J < torusFreqNorm k * ξ} from hJ) _
          simp only [g, this, norm_zero, zero_add]
          rw [norm_hat hL hβ]
          refine (henv k hk (le_of_not_gt hJ)).trans ?_
          have h1 : (1 + torusFreqNorm k * ξ) ^ (-4 + d) =
              (1 + torusFreqNorm k * ξ) ^ (-(3 / 5) : ℝ) *
                (1 + torusFreqNorm k * ξ) ^ (-2 + (-(7 / 5) + d)) := by
            rw [← Real.rpow_add (by positivity)]
            ring_nf
          rw [h1, ← mul_assoc]
          refine mul_le_mul (mul_le_mul_of_nonneg_left ?_ hC.le)
            (Auxiliary344.radial_le_profile ξ _ hξ (by linarith) k)
            (by positivity) hA
          · exact Real.rpow_le_rpow_of_nonpos hR (by linarith) (by norm_num)
      · rw [Set.indicator_of_notMem (show k ∉ {k | R < torusFreqNorm k * ξ} from hk),
          norm_zero]
        exact add_nonneg (norm_nonneg _) (mul_nonneg hA hp0)
    _ ≤ eLpNorm (fun k => ‖f1 k‖) 2 (nuMeasure L β) +
        eLpNorm (fun k => A * Auxiliary344.profile ξ (-(7 / 5) + d) k) 2 (nuMeasure L β) :=
      eLpNorm_add_le (f := fun k => ‖f1 k‖)
        (g := fun k => A * Auxiliary344.profile ξ (-(7 / 5) + d) k) (by norm_num)
    _ ≤ _ := by
      refine add_le_add ?_ ?_
      · rw [eLpNorm_norm]
        · exact tail_norm hL hβ hmJ hB ht htail
        · exact (hm.indicator hmJ).aestronglyMeasurable
      · rw [show (fun k => A * Auxiliary344.profile ξ (-(7 / 5) + d) k) =
          A • Auxiliary344.profile ξ (-(7 / 5) + d) from rfl, eLpNorm_const_smul,
          Real.eNorm_eq_ofReal hA, ENNReal.ofReal_mul hA]
        rw [ENNReal.ofReal_ofNat] at hD
        exact mul_le_mul_right hD _

theorem ofReal_three_halves : ENNReal.ofReal (3 / 2) = (3 / 2 : ℝ≥0∞) := by
  rw [ENNReal.ofReal_div_of_pos (by norm_num)]
  simp

/-- The concrete split bounds at an entry-window intensity, from the envelope and the
high-frequency tail of the early rows, with `c₀ j ≤ λ ≤ 1`. -/
theorem early_split {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    {ς d c₀ Cenv Crow D₁ D₂ : ℝ} (hd : 0 < d) (hd1 : d ≤ 1 / 10) (hde : 2 * d ≤ ς)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (hCenv : 0 < Cenv) (hCrow : 0 < Crow)
    (hj : 0 < entryJ L) (hj1 : entryJ L ≤ 1)
    (hlam : c₀ * entryJ L ≤ flowLambda L b) (hlam1 : flowLambda L b ≤ 1)
    (henv : ∀ θ, (markedKernelHat L b θ).re ≤
      Cenv * ((1 + torusFreqNorm θ * corrLength L b) ^ (-4 + d) + entryJ L ^ (1 - d)))
    (htail : (∫⁻ θ in {θ | entryJ L ^ (-(1 / 8) : ℝ) < torusFreqNorm θ * corrLength L b},
      ENNReal.ofReal ((markedKernelHat L b θ).re ^ 2) ∂nuMeasure L b) ≤
        ENNReal.ofReal (Crow * entryJ L ^ (14 / 100 : ℝ)))
    (hD₁ : eLpNorm (Auxiliary344.profile (corrLength L b) (-2 - d)) (ENNReal.ofReal (3 / 2))
      (nuMeasure L b) ≤ ENNReal.ofReal D₁)
    (hD₂ : eLpNorm (Auxiliary344.profile (corrLength L b) (-(7 / 5) + d)) (ENNReal.ofReal 2)
      (nuMeasure L b) ≤ ENNReal.ofReal D₂) (hD0 : 0 ≤ D₂) :
    SplitBounds L b ς (Cenv * c₀⁻¹ * (17 * 2 ^ (2 * d)) * D₁)
      (Real.sqrt Crow * c₀⁻¹ + 17 * Cenv * D₂) := by
  set j := entryJ L with hjdef
  set lam := flowLambda L b with hlamdef
  have hlam0 : 0 < lam := lt_of_lt_of_le (mul_pos hc₀ hj) hlam
  have hc₀i : 1 ≤ c₀⁻¹ := one_le_inv₀ hc₀ |>.mpr hc₀1
  have hjl : j ≤ lam * c₀⁻¹ := by
    rw [le_mul_inv_iff₀ hc₀]; linarith
  have hD₁' := hD₁
  rw [ofReal_three_halves] at hD₁'
  refine splitBounds_of_norms hb ?_ ?_
  · -- the low ball
    have hfloor : j ^ (1 - d) ≤ c₀⁻¹ * lam ^ (min (3 / 5 : ℝ) 1 - d) := by
      calc j ^ (1 - d) ≤ (lam * c₀⁻¹) ^ (1 - d) :=
            Real.rpow_le_rpow hj.le hjl (by linarith)
        _ = lam ^ (1 - d) * c₀⁻¹ ^ (1 - d) := Real.mul_rpow hlam0.le (by positivity)
        _ ≤ lam ^ (min (3 / 5 : ℝ) 1 - d) * c₀⁻¹ := by
            refine mul_le_mul (Real.rpow_le_rpow_of_exponent_ge hlam0 hlam1 (by norm_num)) ?_
              (by positivity) (by positivity)
            simpa using Real.rpow_le_rpow_of_exponent_le hc₀i (show 1 - d ≤ 1 by linarith)
        _ = _ := mul_comm _ _
    have henv' : ∀ k : UnitAddTorus (Fin 6), (markedKernelHat L b k).re ≤ Cenv * c₀⁻¹ *
        ((1 + torusFreqNorm k * corrLength L b) ^ (-4 + d) +
          lam ^ (min (3 / 5 : ℝ) 1 - d)) := by
      intro k
      have hw : 0 ≤ torusFreqNorm k * corrLength L b := by
        have := corrLength_nonneg L b
        unfold torusFreqNorm; positivity
      have hA : 0 ≤ (1 + torusFreqNorm k * corrLength L b) ^ (-4 + d) := by positivity
      refine (henv k).trans ?_
      rw [mul_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hCenv.le
      rw [mul_add]
      gcongr
      · exact le_mul_of_one_le_left hA hc₀i
    have h := low_norm hL hb hlam0 hlam1 hd hd1 hde (by positivity) hD₁' henv'
      (measurableSet_cut _ _) (fun k hk => by
        have : (-(1 / 8) : ℝ) = -1 / 8 := by norm_num
        rw [← this]; exact hk)
    refine h.trans (le_of_eq ?_)
    rfl
  · -- the high part
    have hcompl : {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
        lam ^ (-(1/8) : ℝ)}ᶜ =
        {θ | lam ^ (-(1/8) : ℝ) < torusFreqNorm θ * corrLength L b} := by
      ext θ
      simp [not_le]
    rw [hcompl]
    have hR : 0 < lam ^ (-(1/8) : ℝ) := Real.rpow_pos_of_pos hlam0 _
    have hJ1 : 1 ≤ j ^ (-(1/8) : ℝ) :=
      Real.one_le_rpow_of_pos_of_le_one_of_nonpos hj hj1 (by norm_num)
    have henv2 : ∀ k : UnitAddTorus (Fin 6), lam ^ (-(1/8) : ℝ) <
        torusFreqNorm k * corrLength L b →
        torusFreqNorm k * corrLength L b ≤ j ^ (-(1/8) : ℝ) →
        (markedKernelHat L b k).re ≤
          17 * Cenv * (1 + torusFreqNorm k * corrLength L b) ^ (-4 + d) := by
      intro k _ hk2
      have hw : 0 ≤ torusFreqNorm k * corrLength L b := by
        have := corrLength_nonneg L b
        unfold torusFreqNorm; positivity
      have hfl := floor_bound hj hj1 hd hd1 (le_add_of_nonneg_right hw)
        (show 1 + torusFreqNorm k * corrLength L b ≤ 2 * j ^ (-1 / 8 : ℝ) by
          have : (-(1 / 8) : ℝ) = -1 / 8 := by norm_num
          rw [← this]; linarith)
      have hjd : j ^ (1 - d) ≤ j ^ (min (3 / 5 : ℝ) 1 - d) :=
        Real.rpow_le_rpow_of_exponent_ge hj hj1 (by norm_num)
      refine (henv k).trans ?_
      nlinarith
    have h := high_norm hL hb hR (by positivity : (0 : ℝ) < 17 * Cenv) hCrow hj henv2
      (by linarith) htail hD₂
    refine h.trans ?_
    have h1 : j ^ (7 / 100 : ℝ) ≤ c₀⁻¹ * lam ^ (7 / 100 : ℝ) := by
      calc j ^ (7 / 100 : ℝ) ≤ (lam * c₀⁻¹) ^ (7 / 100 : ℝ) :=
            Real.rpow_le_rpow hj.le hjl (by norm_num)
        _ = lam ^ (7 / 100 : ℝ) * c₀⁻¹ ^ (7 / 100 : ℝ) := Real.mul_rpow hlam0.le (by positivity)
        _ ≤ lam ^ (7 / 100 : ℝ) * c₀⁻¹ := by
            gcongr
            simpa using Real.rpow_le_rpow_of_exponent_le hc₀i (show (7 / 100 : ℝ) ≤ 1 by norm_num)
        _ = _ := mul_comm _ _
    have h2 : (lam ^ (-(1/8) : ℝ)) ^ (-(3 / 5) : ℝ) ≤ lam ^ (7 / 100 : ℝ) := by
      rw [← Real.rpow_mul hlam0.le]
      exact Real.rpow_le_rpow_of_exponent_ge hlam0 hlam1 (by norm_num)
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := Real.sqrt_nonneg Crow
    calc Real.sqrt Crow * j ^ (7 / 100 : ℝ) + 17 * Cenv * (lam ^ (-(1/8) : ℝ)) ^ (-(3 / 5) : ℝ) * D₂
        ≤ Real.sqrt Crow * (c₀⁻¹ * lam ^ (7 / 100 : ℝ)) +
            17 * Cenv * lam ^ (7 / 100 : ℝ) * D₂ := by gcongr
      _ = _ := by ring

end Auxiliary2527
end Z6
