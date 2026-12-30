module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Assembly.AttachmentNormalization
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.RootedTestRefinedTreeNormAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import TauCeti.Analysis.Fourier.Torus.Decay
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Concrete positive norm split for the marked kernel

The low piece is the clip of the marked kernel at the modulus of the inverse transform of its
Fourier transform restricted to the cut ball of radius λ^(-1/8). The three-fifths Fourier envelope
bounds the cut transform in the 3/2 norm (Hausdorff-Young), and the high-frequency energy estimate
bounds the complement in the 2 norm.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2564

private abbrev Torus := UnitAddTorus (Fin 6)
private abbrev Site := Fin 6 → ℤ

private theorem norm_hat {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : Torus) :
    ‖markedKernelHat L β k‖ = (markedKernelHat L β k).re := by
  have he := (mark_residual_and_kernel_identities_of_inputs
    (@attachment_normalization) (@fourier_mark_norm) hL hβ k).2.2.2.2.1
  rw [he, Complex.ofReal_re, Complex.norm_real, Real.norm_of_nonneg]
  unfold volumeBiasedReal
  refine div_nonneg (integral_nonneg fun ω => ?_) ENNReal.toReal_nonneg
  unfold normalizedVolume zetaReal chiReal
  positivity

private theorem kernel_nonneg (L : ℕ) (β : ℝ≥0) (x : Site) :
    0 ≤ markedKernel L β x :=
  div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg

private theorem continuous_hat {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Continuous (markedKernelHat L β) :=
  (Auxiliary269.fourier_facts _ (kernel_nonneg L β) (Auxiliary75.marked_mass hβ).1).2.1

private theorem coeff_split {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {s : Set Torus} (hs : MeasurableSet s) (x : Site) :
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
    {g : Torus → ℂ} (hg : AEStronglyMeasurable g volume)
    {f : Site → ℝ} (hf : ∀ x, 0 ≤ f x) (hfg : ∀ x, f x ≤ ‖mFourierCoeff g x‖) :
    scaledNorm L β q f ≤ eLpNorm g p (nuMeasure L β) := by
  refine le_trans ?_ (scaledNorm_mFourierCoeff_le (q := q) L β hg hp)
  unfold scaledNorm
  refine mul_le_mul_right (eLpNorm_mono (measurable_of_countable f).aestronglyMeasurable
    (fun x => ?_)) _
  rw [Real.norm_of_nonneg (hf x)]
  exact hfg x

private theorem tail_norm {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) {s : Set Torus} (hs : MeasurableSet s)
    {C t : ℝ} (hC : 0 < C) (ht : 0 < t)
    (h : (∫⁻ k in s, ENNReal.ofReal ((markedKernelHat L β k).re ^ 2) ∂nuMeasure L β) ≤
      ENNReal.ofReal (C * t ^ (14 / 100 : ℝ))) :
    eLpNorm (s.indicator (markedKernelHat L β)) 2 (nuMeasure L β) ≤
      ENNReal.ofReal (Real.sqrt C * t ^ (7 / 100 : ℝ)) := by
  rw [eLpNorm_indicator_eq_eLpNorm_restrict hs.nullMeasurableSet,
    eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num) (by norm_num)
      (continuous_hat hβ).aestronglyMeasurable, ENNReal.toReal_ofNat]
  have he (k : Torus) : ‖markedKernelHat L β k‖ₑ ^ (2 : ℝ) =
      ENNReal.ofReal ((markedKernelHat L β k).re ^ 2) := by
    rw [← ofReal_norm, ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) (by norm_num),
      norm_hat hL hβ]
    norm_num
  simp_rw [he]
  refine (ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)).trans ?_
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.mul_rpow hC.le (by positivity), ← Real.rpow_mul ht.le, Real.sqrt_eq_rpow,
    show (14 / 100 : ℝ) * (1 / 2) = 7 / 100 by norm_num]

/-- Changing from Haar probability to ν cancels the correlation length in the
product profile estimate. A positive extra decay d makes the integral finite. -/
private theorem profile_bound {d : ℝ} (hd : 0 < d) :
    ∃ D > (0 : ℝ), ∀ (L : ℕ) (β : ℝ≥0), 0 < corrLength L β →
      eLpNorm (Auxiliary344.profile (corrLength L β) (-2 - d)) (3 / 2) (nuMeasure L β) ≤
        ENNReal.ofReal D := by
  let D := (2 / ((3 / 2 : ℝ) * (2 - (-2 - d)) / 6 - 1)) ^ (6 / (3 / 2 : ℝ))
  have hD : 0 < D := by
    have : 0 < (3 / 2 : ℝ) * (2 - (-2 - d)) / 6 - 1 := by linarith
    exact Real.rpow_pos_of_pos (div_pos (by norm_num) this) _
  refine ⟨D, hD, ?_⟩
  intro L β hξ
  let ξ := corrLength L β
  have h := Auxiliary344.profile_norm ξ (-2 - d) (3 / 2) hξ (by norm_num) (by linarith)
  rw [ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 2),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_ofNat] at h
  rw [eLpNorm_nuMeasure hξ]
  refine (mul_le_mul_right h _).trans ?_
  rw [← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  change ξ ^ (6 * (3 / 2 : ℝ≥0∞).toReal⁻¹) * (D * ξ ^ (-6 / (3 / 2 : ℝ))) ≤ D
  rw [ENNReal.toReal_div, ENNReal.toReal_ofNat, ENNReal.toReal_ofNat,
    mul_left_comm, ← Real.rpow_add hξ]
  norm_num

/-- At radius at most λ^(-1/8) the constant floor costs at most sixteen
times the polynomial part. -/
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

/-- Trade two powers of order d on the low ball for the allowed loss
λ^(-ε/8), leaving exponent -4-d for the integrable profile. -/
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
    (henv : ∀ k : Torus, (markedKernelHat L β k).re ≤ C *
      ((1 + torusFreqNorm k * corrLength L β) ^ (-4 + d) +
        t ^ (min (3 / 5 : ℝ) 1 - d)))
    {s : Set Torus} (hs : MeasurableSet s)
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

/-- The cut integral is the Fourier coefficient of the clipped transform. -/
private theorem cut_integral_eq {L : ℕ} {β : ℝ≥0} {s : Set Torus}
    (hs : MeasurableSet s) (x : Site) :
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

/-- The concrete split: clip at the modulus of the cut inverse transform. -/
private theorem positive_split {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {s : Set Torus} (hs : MeasurableSet s) {A B : ℝ≥0∞}
    (hlo : eLpNorm (s.indicator (markedKernelHat L β)) (3 / 2) (nuMeasure L β) ≤ A)
    (hhi : eLpNorm (sᶜ.indicator (markedKernelHat L β)) 2 (nuMeasure L β) ≤ B) :
    (∀ x : Site, IntegrableOn (fun θ => markedKernelHat L β θ * conj (mFourier x θ)) s ∧
      0 ≤ min (markedKernel L β x) ‖∫ θ in s, markedKernelHat L β θ * conj (mFourier x θ)‖ ∧
      min (markedKernel L β x) ‖∫ θ in s, markedKernelHat L β θ * conj (mFourier x θ)‖ ≤
        markedKernel L β x) ∧
      scaledNorm L β 3 (fun x => min (markedKernel L β x)
        ‖∫ θ in s, markedKernelHat L β θ * conj (mFourier x θ)‖) ≤ A ∧
      scaledNorm L β 2 (fun x => markedKernel L β x - min (markedKernel L β x)
        ‖∫ θ in s, markedKernelHat L β θ * conj (mFourier x θ)‖) ≤ B := by
  simp_rw [cut_integral_eq hs]
  let b := mFourierCoeff (s.indicator (markedKernelHat L β))
  let c := mFourierCoeff (sᶜ.indicator (markedKernelHat L β))
  have h₀ : ∀ x, 0 ≤ min (markedKernel L β x) ‖b x‖ :=
    fun x => le_min (kernel_nonneg L β x) (norm_nonneg _)
  have h₁ : ∀ x, 0 ≤ markedKernel L β x - min (markedKernel L β x) ‖b x‖ :=
    fun x => sub_nonneg.mpr (min_le_left _ _)
  have hbound : ∀ x, markedKernel L β x - min (markedKernel L β x) ‖b x‖ ≤ ‖c x‖ := by
    intro x
    have h : markedKernel L β x ≤ ‖b x‖ + ‖c x‖ := by
      calc
        _ = ‖(markedKernel L β x : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_of_nonneg (kernel_nonneg L β x)]
        _ ≤ ‖c x‖ + ‖b x‖ := by rw [coeff_split hβ hs x]; exact norm_add_le _ _
        _ = _ := add_comm _ _
    apply sub_le_iff_le_add'.mpr
    rw [← min_add_add_right]
    exact le_min (le_add_of_nonneg_right (norm_nonneg _)) h
  have := conjugate_three
  have hp : (3 / 2 : ℝ≥0∞) ≤ 2 := by
    rw [ENNReal.div_le_iff (by norm_num) (by norm_num)]
    norm_num
  have hc := continuous_hat hβ
  have hm := hc.measurable
  refine ⟨fun x => ⟨?_, h₀ x, min_le_left _ _⟩, ?_, ?_⟩
  · exact (hc.mul (Complex.continuous_conj.comp (mFourier x).continuous)).integrable_of_hasCompactSupport
      (.of_compactSpace _) |>.integrableOn
  · exact (scaled_domination hp (hm.indicator hs).aestronglyMeasurable h₀
      (fun _ => min_le_right _ _)).trans hlo
  · exact (scaled_domination (p := 2) le_rfl (hm.indicator hs.compl).aestronglyMeasurable h₁
      hbound).trans hhi

private theorem measurableSet_cut (ξ R : ℝ) :
    MeasurableSet {θ : Torus | torusFreqNorm θ * ξ ≤ R} := by
  apply measurableSet_le _ measurable_const
  unfold torusFreqNorm
  fun_prop

end Auxiliary2564

/-- The Hausdorff-Young inequality enters through `scaledNorm_mFourierCoeff_le`. -/
theorem marked_kernel_positive_norm_split_v2_of_inputs
    (h_marked_energy_high_frequency_tail : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    let tail := fun R : ℝ => ∫⁻ θ in {θ : UnitAddTorus (Fin 6) | R < torusFreqNorm θ * corrLength L β},
      ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β
    tail (2 * flowLambda L β ^ (-3 / 20 : ℝ)) ≤ ENNReal.ofReal (C * flowLambda L β ^ (14 / 100 : ℝ)) ∧
    tail (flowLambda L β ^ (-1 / 8 : ℝ)) ≤ ENNReal.ofReal (C * flowLambda L β ^ (14 / 100 : ℝ)))
    (h_marked_and_two_point_fourier_envelopes : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
    (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    (∀ ε > (0 : ℝ), ∃ τ₀ > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (κ R a : ℝ),
    0 < κ → 0 < R → 0 < a → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ →
    (∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6), ∀ s : ℝ≥0, s ≤ β →
      entryS0 L / 2 ≤ flowTime L s →
      flowTime L β - 2 * Real.log
        (max 1 (min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ)) / R)) ≤ flowTime L s →
      R ≤ torusFreqNorm θ * corrLength L s → a * flowLambda L s ^ κ ≤ phi L s θ →
          ‖markRayleigh L s θ‖ ≤ τ) →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      ((markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min κ 1 - ε))) ∧
      phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
          (-2 + ε) + flowLambda L β ^ κ)) ∧
    (∀ ε > (0 : ℝ), ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ θ : UnitAddTorus (Fin 6),
      ((markedKernelHat L β θ).re ≤ C * ((1 + torusFreqNorm θ * corrLength L β) ^ (-4 + ε) + flowLambda L β ^ (min (3 / 5 : ℝ) 1 - ε))) ∧
      phi L β θ ≤ C * ((1 + min (torusFreqNorm θ * corrLength L β) (flowLambda L β ^ (-1 / 4 : ℝ))) ^
          (-2 + ε) + flowLambda L β ^ (3 / 5 : ℝ))))
    (ε : ℝ) (hε : 0 < ε) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C₀ > (0 : ℝ), ∃ C₁ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L β ≤
        flowLambda L β ^ (-(1/8) : ℝ)}
      let low (x : Fin 6 → ℤ) :=
        min (markedKernel L β x) ‖∫ θ in cut, markedKernelHat L β θ * conj (mFourier x θ)‖
      (∀ x, IntegrableOn (fun θ => markedKernelHat L β θ * conj (mFourier x θ)) cut ∧
        0 ≤ low x ∧ low x ≤ markedKernel L β x) ∧
        scaledNorm L β 3 low ≤ ENNReal.ofReal (C₀ * flowLambda L β ^ (-ε / 8)) ∧
        scaledNorm L β 2 (fun x => markedKernel L β x - low x) ≤
          ENNReal.ofReal (C₁ * flowLambda L β ^ (7 / 100 : ℝ)) := by
  let d := min (ε / 2) (1 / 10)
  have hd : 0 < d := lt_min (by positivity) (by norm_num)
  have hd1 : d ≤ 1 / 10 := min_le_right _ _
  have hde : 2 * d ≤ ε := by linarith [show d ≤ ε / 2 from min_le_left _ _]
  obtain ⟨D, hD, hprof⟩ := Auxiliary2564.profile_bound hd
  -- The second envelope, with the unconditional three-fifths floor.
  obtain ⟨τl, hτl, hlo⟩ := (h_marked_and_two_point_fourier_envelopes Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth).2 d hd
  obtain ⟨τh, hτh, hhi⟩ := h_marked_energy_high_frequency_tail Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τl τh, lt_min hτl hτh, ?_⟩
  intro τe he he' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨C, hC, Ll, henv⟩ := hlo τe he (le_min_iff.mp he').1 Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨B, hB, Lh, htail⟩ := hhi τe he (le_min_iff.mp he').2 Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  refine ⟨C * (17 * 2 ^ (2 * d)) * D, by positivity, Real.sqrt B, by positivity,
    max (max Ll Lh) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hlarge T H β hβ hs hT
  obtain ⟨hLl, hLh⟩ := max_le_iff.mp (max_le_iff.mp hlarge).1
  obtain ⟨hL, hLc⟩ := max_le_iff.mp (max_le_iff.mp hlarge).2
  obtain ⟨ht, ht1⟩ := Auxiliary242.lambda_le_one hL hLc H.1 hβ hs hT
  have hb := (Auxiliary269.lambda_le_of_stopped hL H.1 hβ hs hT).1
  have hξ := Auxiliary92.corrLength_pos hL (by linarith) hβ
  have hexp : (-(1/8) : ℝ) = -1 / 8 := by norm_num
  have hm := Auxiliary2564.measurableSet_cut (corrLength L β) (flowLambda L β ^ (-(1/8) : ℝ))
  have hcompl : {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L β ≤
      flowLambda L β ^ (-(1/8) : ℝ)}ᶜ = {θ : UnitAddTorus (Fin 6) |
        flowLambda L β ^ (-1 / 8 : ℝ) < torusFreqNorm θ * corrLength L β} := by
    ext θ
    rw [hexp]
    exact not_le (α := ℝ)
  intro cut low
  refine Auxiliary2564.positive_split hβ hm ?_ ?_
  · exact Auxiliary2564.low_norm hL hβ ht ht1 hd hd1 hde hC (hprof L β hξ)
      (fun k => (henv L hLl T H β hβ hs hT k).1) hm (fun _ hk => hexp ▸ hk)
  · -- The enlarged tail region at λ^(-1/8).
    rw [hcompl]
    exact Auxiliary2564.tail_norm hL hβ (hcompl ▸ hm.compl) hB ht (htail L hLh T H β hβ hs hT).2

end Z6
