module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.VolumeMarkedEvolutionErrorBound
import all Z6.Proofs.PolynomialAttachmentOnInitialHistory
import all Z6.Proofs.MarkedKernelRatioProfile
import all Z6.Proofs.ThreeMarkProductProfileAux
import all Z6.Proofs.CycleProfilesOnInitialHistoryAux
import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZeroAux2
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import all Z6.Proofs.ScalarProfileOnInitialHistoryAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.SmallFrequency
import Z6.Foundations.FlowVariables
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.Brackets
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Assembly.PhiBounds
import Z6.Assembly.FlowGFlowVBounds

/-! # Marked profiles along the initial history -/

public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate
namespace Z6
namespace Auxiliary1336

abbrev S := Fin 6 → ℤ
abbrev T := UnitAddTorus (Fin 6)
variable {L : ℕ} {b : ℝ≥0}

-- Phase identities from Z6.Proofs.MarkedTransformFactorizedEquationAux2.
private theorem mFourier_torus_neg (x : Fin 6 → ℤ) (θ : UnitAddTorus (Fin 6)) :
    mFourier x (-θ) = conj (mFourier x θ) := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.neg_apply, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_apply, smul_neg, fourier_neg', fourier_apply]
private theorem mFourier_torus_add (x : Fin 6 → ℤ) (θ θ' : UnitAddTorus (Fin 6)) :
    mFourier x (θ + θ') = mFourier x θ * mFourier x θ' := by
  simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [fourier_apply, fourier_apply, fourier_apply, smul_add, AddCircle.toCircle_add]
  rfl

open Auxiliary853 Auxiliary214 Auxiliary265

private theorem scatter (A : Finset S) (θ : T) :
    ∑ x ∈ A, ‖mFourier x θ - fourierMark θ A‖ ^ 2 ≤
      A.card * (1 - ‖fourierMark θ A‖ ^ 2) := by
  let u := fourierMark θ A
  have hs : ∑ x ∈ A, mFourier x θ = (A.card : ℂ) * u := by
    rcases A.eq_empty_or_nonempty with rfl | hA
    · simp
    rw [show u = _ from Auxiliary853.fourierMark_coe θ A, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast hA.card_pos.ne'), one_mul]
  have h (x : S) : ‖mFourier x θ - u‖ ^ 2 ≤
      1 + ‖u‖ ^ 2 - 2 * (mFourier x θ * conj u).re := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_sub, Complex.normSq_eq_norm_sq,
      Complex.normSq_eq_norm_sq]
    linarith [pow_le_one₀ (norm_nonneg _) (Auxiliary23.norm_mFourier_apply_le θ x) (n := 2)]
  refine (Finset.sum_le_sum (s := A) (fun x _ => h x)).trans_eq ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    ← Complex.re_sum, ← Finset.sum_mul, hs, mul_assoc, Complex.mul_conj', ← Complex.ofReal_pow]
  change _ = (A.card : ℝ) * (1 - ‖u‖ ^ 2)
  simp only [Complex.mul_re, Complex.natCast_re, Complex.natCast_im, Complex.ofReal_re, zero_mul]
  ring

private theorem triple (A : Finset S) (k : Fin 3 → T) (hk : ∑ i, k i = 0) :
    ‖(∏ i, fourierMark (k i) A) - 1‖ ≤ ∑ i, (1 - ‖fourierMark (k i) A‖ ^ 2) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · norm_num [fourierMark, Fin.prod_univ_three]
  let u (i) := fourierMark (k i) A
  let v (i) x := mFourier x (k i)
  have hs (i) : ∑ x ∈ A, v i x = (A.card : ℂ) * u i := by
    rw [show u i = _ from Auxiliary853.fourierMark_coe (k i) A, ← mul_assoc,
      mul_inv_cancel₀ (by exact_mod_cast hA.card_pos.ne'), one_mul]
  have hp : ∑ x ∈ A, v 0 x * v 1 x = (A.card : ℂ) * conj (u 2) := by
    rw [Fin.sum_univ_three] at hk
    have he : k 0 + k 1 = -(k 2) := eq_neg_of_add_eq_zero_left hk
    simp_rw [v, ← mFourier_torus_add, he, mFourier_torus_neg, ← map_sum]
    rw [show ∑ x ∈ A, mFourier x (k 2) = _ from hs 2, map_mul, map_natCast]
  have hid : ∑ x ∈ A, (v 0 x - u 0) * (v 1 x - u 1) =
      (A.card : ℂ) * (conj (u 2) - u 0 * u 1) := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib, hp, ← Finset.sum_mul,
      ← Finset.mul_sum, hs, Finset.sum_const, nsmul_eq_mul]
    ring
  have H : ‖conj (u 2) - u 0 * u 1‖ ≤ (1 - ‖u 0‖ ^ 2) + (1 - ‖u 1‖ ^ 2) := by
    apply le_of_mul_le_mul_left _ (show (0 : ℝ) < A.card by exact_mod_cast hA.card_pos)
    rw [← Complex.norm_natCast, ← norm_mul, ← hid, Complex.norm_natCast, mul_add]
    refine (norm_sum_le _ _).trans (le_trans ?_ (add_le_add (scatter A (k 0)) (scatter A (k 1))))
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro x _
    rw [norm_mul]
    exact (show ∀ a b : ℝ, a * b ≤ a ^ 2 + b ^ 2 from fun a b => by
      nlinarith [sq_nonneg (a - b)]) _ _
  have hu := norm_fourierMark_le (k 2) A
  change ‖(∏ i, u i) - 1‖ ≤ ∑ i, (1 - ‖u i‖ ^ 2)
  rw [Fin.prod_univ_three, Fin.sum_univ_three, show u 0 * u 1 * u 2 - 1 =
    (u 0 * u 1 - conj (u 2)) * u 2 + (conj (u 2) * u 2 - 1) by ring]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_mul, norm_sub_rev]
    exact (mul_le_of_le_one_right (norm_nonneg _) hu).trans H
  · rw [Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_real, Real.norm_eq_abs, abs_sub_comm,
      abs_of_nonneg (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hu))]

theorem triple_mean (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (k : Fin 3 → T) (hk : ∑ i, k i = 0) :
    ‖volumeBiasedComplex L b (fun _ A =>
      (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A) - 1‖ ≤
      ∑ i, (1 - (markedKernelHat L b (k i)).re) := by
  let Z := normalizedVolume L b
  let G (A : Set S) := (Z A : ℂ) * ∏ i, fourierMark (k i) A
  let W (i : Fin 3) A := Z A * ‖fourierMark (k i) A‖ ^ 2
  let F i A := ENNReal.ofReal (Z A - W i A)
  have hZ := normalizedVolume_nonneg hb
  have hW (i A) : 0 ≤ W i A := mul_nonneg (hZ A) (sq_nonneg _)
  have hw (i A) : W i A ≤ Z A :=
    mul_le_of_le_one_right (hZ A) (pow_le_one₀ (norm_nonneg _) (norm_fourierMark_le _ _))
  have hF (i) : volumeBiased L b (F i) ≠ ⊤ ∧
      (volumeBiased L b (F i)).toReal = 1 - (markedKernelHat L b (k i)).re := by
    have he : volumeBiased L b (F i) + volumeBiased L b (fun A => ENNReal.ofReal (W i A)) =
        volumeBiased L b (fun A => ENNReal.ofReal (Z A)) := by
      rw [← Auxiliary2967.vb_add hb]
      congr 1
      funext A
      unfold F
      rw [← ENNReal.ofReal_add (sub_nonneg.mpr (hw i A)) (hW i A), sub_add_cancel]
    have hn := ENNReal.add_ne_top.mp (he.trans_ne (volumeBiased_normalizedVolume_lt_top hb).ne)
    refine ⟨hn.1, eq_sub_of_add_eq ?_⟩
    rw [Auxiliary138.markedKernelHat_re_eq hb, Auxiliary49.volumeBiasedReal_eq_toReal hb _ (hW i),
      ← ENNReal.toReal_add hn.1 hn.2, he, ← Auxiliary49.volumeBiasedReal_eq_toReal hb Z hZ,
      volumeBiasedReal_normalizedVolume hb]
  have he : volumeBiased L b (fun A => ∑ i, F i A) = ∑ i, volumeBiased L b (F i) := by
    simp only [Fin.sum_univ_three, Auxiliary2967.vb_add hb]
  have hg : Measurable G := by
    apply (measurable_const (a := (0 : ℂ))).measurable_of_countable_ne
    refine Set.Countable.ofPred_finite.mono fun A hA => ?_
    by_contra hn
    exact hA (by simp [G, Z, normalizedVolume_infinite L b hn])
  have hgb (A) : ‖G A‖ ≤ Z A := by
    unfold G
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hZ A), norm_prod]
    exact mul_le_of_le_one_right (hZ A) (Finset.prod_le_one₀ (fun _ _ => norm_nonneg _)
      (fun _ _ => norm_fourierMark_le _ _))
  refine (norm_vbc_sub_one_le hb G hg hgb (fun A => ∑ i, F i A)
    (by rw [he]; exact (ENNReal.sum_ne_top.mpr fun i _ => (hF i).1).lt_top) ?_).trans_eq ?_
  swap
  · rw [he, ENNReal.toReal_sum fun i _ => (hF i).1]
    exact Finset.sum_congr rfl fun i _ => (hF i).2
  intro A
  by_cases hA : A.Finite
  · obtain ⟨A, rfl⟩ := hA.exists_finset_coe
    unfold G
    change ENNReal.ofReal ‖(Z A : ℂ) * _ - (Z A : ℂ)‖ ≤ _
    rw [← mul_sub_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hZ _)]
    refine (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left (triple A k hk) (hZ _))).trans_eq ?_
    rw [Finset.mul_sum, ENNReal.ofReal_sum_of_nonneg (fun i _ =>
      mul_nonneg (hZ _) (sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) (norm_fourierMark_le _ _))))]
    simp only [F, W, Z, mul_sub, mul_one]
  · simp [G, Z, normalizedVolume_infinite L b hA]

-- Local version of the estimates in VolumeMarkedEvolutionErrorBound.
theorem errors {β : ℝ≥0} (hL₁ : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {B d : ℝ} (hB : 0 < B) (hd : 0 ≤ d)
    (hw₁ : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ≤ ENNReal.ofReal B)
    (hw : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 4) ≤ ENNReal.ofReal B)
    (hvar : eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal d) :
    ∀ θ : UnitAddTorus (Fin 6),
    let X := fourierMark θ
    let Z := normalizedVolume L β
    let D (j : ℕ) := finLift (attachRate L β j)
    let ZX (n : ℕ) (A : Set (Fin 6 → ℤ)) := (Z A ^ n : ℂ) * X A
    let inner := clusterInner L β
    let f₁ (A : Set (Fin 6 → ℤ)) := Z A * (D 1 A - 1) * ‖X A‖ ^ 2
    let e₁ := volumeBiasedReal L β f₁ + 2 * (inner (ZX 1) (markResidual L β θ)).re
    let f₂ (A : Set (Fin 6 → ℤ)) := Z A ^ 2 * (D 1 A - 1) * ‖X A‖ ^ 2
    let f₃ (A : Set (Fin 6 → ℤ)) := Z A * (D 2 A - 1 - vRate L β / 3) * ‖X A‖ ^ 2
    let e₂ := 2 * volumeBiasedReal L β f₂ + volumeBiasedReal L β f₃ +
      2 * (inner (ZX 2) (markResidual L β θ)).re
    Integrable (fun q => f₁ q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (ZX 1 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
    Integrable (fun q => f₂ q.1) (rootedLaw L β) ∧
    Integrable (fun q => f₃ q.1) (rootedLaw L β) ∧
    Integrable (fun q => conj (ZX 2 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
    |e₁| + |e₂| ≤ 8 * Real.sqrt B * Real.sqrt d := by
  intro θ X Z D ZX inner f₁ e₁ f₂ f₃ e₂
  have hZ := normalizedVolume_nonneg hβ
  have hw₂ : volumeBiased L β (fun A => ENNReal.ofReal (Z A ^ 2) ^ 2) ≤ ENNReal.ofReal B := by
    unfold Z
    simp_rw [ENNReal.ofReal_pow (hZ _), ← pow_mul]
    exact hw
  have hη₁ : eta1 L β ≤ ENNReal.ofReal d :=
    (le_add_right (le_add_right le_rfl)).trans hvar
  have hη₂ : eta2 L β ≤ ENNReal.ofReal d :=
    (le_add_right (le_add_left le_rfl)).trans hvar
  have hres : markVariance L β θ ≤ ENNReal.ofReal d :=
    (le_iSup (markVariance L β) θ).trans ((le_add_left le_rfl).trans hvar)
  obtain ⟨_, hD₂, hD₁⟩ := marked_attachment_means hL₁ hβ
  have hcent₁ : volumeBiased L β (fun A => ENNReal.ofReal ((D 1 A - 1) ^ 2)) ≤
      ENNReal.ofReal d :=
    (centred_attach_variance hβ 1 1 hD₁).le.trans hη₁
  have hcent₂ : volumeBiased L β (fun A => ENNReal.ofReal ((D 2 A - 1 - vRate L β / 3) ^ 2)) ≤
      ENNReal.ofReal d := by
    simp_rw [sub_sub]
    exact (centred_attach_variance hβ 2 (1 + vRate L β / 3) hD₂).le.trans hη₂
  obtain ⟨hf₁, hb₁⟩ :=
    attachment_error hβ θ Z (fun A => D 1 A - 1) hZ hB.le hd hw₁ hcent₁
  obtain ⟨hf₂, hb₂⟩ :=
    attachment_error hβ θ (fun A => Z A ^ 2) (fun A => D 1 A - 1)
      (fun _ => sq_nonneg _) hB.le hd hw₂ hcent₁
  obtain ⟨hf₃, hb₃⟩ :=
    attachment_error hβ θ Z (fun A => D 2 A - 1 - vRate L β / 3) hZ hB.le hd hw₁ hcent₂
  have hR₁ : Integrable (fun q => conj (ZX 1 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
      |(inner (ZX 1) (markResidual L β θ)).re| ≤ Real.sqrt B * Real.sqrt d := by
    simpa only [inner, ZX, pow_one] using residual_error hβ θ Z hZ hB.le hd hw₁ hres
  have hR₂ : Integrable (fun q => conj (ZX 2 q.1) * markResidual L β θ q.1) (rootedLaw L β) ∧
      |(inner (ZX 2) (markResidual L β θ)).re| ≤ Real.sqrt B * Real.sqrt d := by
    simpa only [inner, ZX, Complex.ofReal_pow] using
      residual_error hβ θ (fun A => Z A ^ 2) (fun _ => sq_nonneg _) hB.le hd hw₂ hres
  refine ⟨hf₁, hR₁.1, hf₂, hf₃, hR₂.1, ?_⟩
  have he₁ := abs_add_le (volumeBiasedReal L β f₁) (2 * (inner (ZX 1) (markResidual L β θ)).re)
  have he₂ := abs_add_le
    (2 * volumeBiasedReal L β f₂ + volumeBiasedReal L β f₃)
    (2 * (inner (ZX 2) (markResidual L β θ)).re)
  have he₂' := abs_add_le (2 * volumeBiasedReal L β f₂) (volumeBiasedReal L β f₃)
  simp only [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)] at he₁ he₂ he₂'
  change |e₁| ≤ _ at he₁
  change |e₂| ≤ _ at he₂
  change |volumeBiasedReal L β f₁| ≤ _ at hb₁
  change |volumeBiasedReal L β f₂| ≤ _ at hb₂
  change |volumeBiasedReal L β f₃| ≤ _ at hb₃
  change |e₁| + |e₂| ≤ 8 * Real.sqrt B * Real.sqrt d
  linarith only [he₁, he₂, he₂', hb₁, hb₂, hb₃, hR₁.2, hR₂.2]

theorem small_product {j : ℝ} (hj : 0 < j) (hj1 : j ≤ 1)
    (n : ℕ) {x y : ℝ} (h : y ≤ -(1 / 1000000 : ℝ) * n + x) :
    (j ^ (-(1 / 1000000 : ℝ))) ^ n * j ^ x ≤ j ^ y := by
  rw [← Real.rpow_mul_natCast hj.le, ← Real.rpow_add hj]
  exact Real.rpow_le_rpow_of_exponent_ge hj hj1 h

theorem normalize {Mv : ℕ → ℝ} {B : ℝ} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hB : 0 ≤ B) (n : ℕ) (hn : Mv (n+1) ≤ B)
    (hm : volumeMoment L b (n+1) ≤ ENNReal.ofReal (Mv (n+1) * chiReal L b * zetaReal L b ^ n)) :
    volumeBiased L b (fun A => ENNReal.ofReal (normalizedVolume L b A) ^ n) ≤ ENNReal.ofReal B := by
  have hχ := chiReal_pos' hb
  have hζ := Auxiliary214.zetaReal_pos' hb
  exact Auxiliary140.normalize_moment hb n B hB (hm.trans (ENNReal.ofReal_le_ofReal (by gcongr)))

open Set

private theorem clock {s : ℝ≥0} (hL : 1 ≤ L) (hs : 0 < s)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (f : ℝ → ℝ)
    (hf : ∀ y ∈ Icc s b, DifferentiableWithinAt ℝ f (Ici 0) y)
    (x : ℝ) (hx : x ∈ Icc (s : ℝ) b) :
    let w := flowG L x * chiReal L x
    0 < w ∧ HasDerivAt (flowTime L) w x ∧ HasDerivAt f (timeDeriv L f x * w) x := by
  have hx₀ := (show (0 : ℝ) < s from hs).trans_le hx.1
  let y : ℝ≥0 := ⟨x, hx₀.le⟩
  have hy : (y : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr
    (show y ≤ b from hx.2)).trans_lt hb
  have hc : ENNReal.ofReal x < criticalIntensity L := by
    change ENNReal.ofReal (y : ℝ) < _
    simpa using hy
  have hw : 0 < flowG L x * chiReal L x := mul_pos (flowG_flowV_bounds hL hy).1 (chiReal_pos hc)
  have ht := derivWithin_flowTime hx₀.le hc
  refine ⟨hw, ?_, ?_⟩
  · rw [← ht]
    exact (differentiableWithinAt_of_derivWithin_ne_zero
      (ht.trans_ne hw.ne')).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hx₀)
  · rw [timeDeriv_eq f hx₀.le hc, div_mul_cancel₀ _ hw.ne']
    exact (hf y hx).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hx₀)

theorem motion {s : ℝ≥0} (hL : 1 ≤ L) (hs : 0 < s) (hsb : s ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {f : ℝ → ℝ} {B : ℝ}
    (hf : ∀ y ∈ Icc s b, DifferentiableWithinAt ℝ f (Ici 0) y ∧ |timeDeriv L f y| ≤ B) :
    |f b - f s| ≤ (flowTime L b - flowTime L s) * B := by
  have hd := clock hL hs hb f (fun y hy => (hf y hy).1)
  let w x := flowG L x * chiReal L x
  rw [← abs_of_nonneg (sub_nonneg.mpr (Auxiliary269.time_mono hsb (susceptibility_lt_top hb).ne))]
  apply Auxiliary447.comparison (F' := fun x => timeDeriv L f x * w x) (E' := w)
    (NNReal.coe_le_coe.mpr hsb) (fun x hx => (hd x hx).2.2.continuousAt.continuousWithinAt)
    (fun x hx => (hd x hx).2.1.continuousAt.continuousWithinAt)
  intro x hx
  obtain ⟨hp, ht, hf'⟩ := hd x (Ioo_subset_Icc_self hx)
  refine ⟨hf', ht, hp.ne', ?_⟩
  rw [abs_mul, mul_comm]
  exact mul_le_mul_of_nonneg_left (hf ⟨x, s.coe_nonneg.trans hx.1.le⟩
    (Ioo_subset_Icc_self hx)).2 (abs_nonneg _)

theorem damp {s : ℝ≥0} (hL : 1 ≤ L) (hs : 0 < s) (hsb : s ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) {Y : ℝ → ℝ} {j B z : ℝ}
    (hz : 0 ≤ z) (hj : 0 < j) (hj1 : j ≤ 1) (hB : 0 ≤ B)
    (ht : flowTime L b - flowTime L s = Real.log (1 / j))
    (hf : ∀ y ∈ Icc s b, DifferentiableWithinAt ℝ Y (Ici 0) y ∧
      |timeDeriv L Y y + Y y - 1 -
        2 * ((1 + z * Real.exp (flowTime L y - flowTime L b))⁻¹) ^ 2| ≤ B) :
    |Y b - 1 - 2 * (1 + z)⁻¹| ≤ B + j * (|Y s| + 3) := by
  let E (x : ℝ) := Real.exp (flowTime L x - flowTime L b)
  let w x := flowG L x * chiReal L x
  let P x := (1 + z * E x)⁻¹
  let R x := timeDeriv L Y x + Y x - 1 - 2 * P x ^ 2
  let F x := E x * (Y x - 1) - 2 * (E x / (1 + z * E x))
  have hd (x : ℝ) (hx : x ∈ Icc (s : ℝ) b) :
      HasDerivAt F (R x * (E x * w x)) x ∧ HasDerivAt E (E x * w x) x ∧ 0 < E x * w x := by
    obtain ⟨hw, ht', hY⟩ := clock hL hs hb Y (fun y hy => (hf y hy).1) x hx
    have he : HasDerivAt E (E x * w x) x := (ht'.sub_const _).exp
    have hp : 0 < E x := Real.exp_pos _
    have hne : 0 < 1 + z * E x := by positivity
    refine ⟨?_, he, mul_pos hp hw⟩
    convert (he.mul (hY.sub_const 1)).sub
      ((he.div ((he.const_mul z).const_add 1) hne.ne').const_mul 2) using 1
    dsimp only [R, P, w]
    field_simp
    ring
  have cmp : |F b - F s| ≤ |E b - E s| * B := by
    apply Auxiliary447.comparison (F' := fun x => R x * (E x * w x)) (E' := fun x => E x * w x)
      (NNReal.coe_le_coe.mpr hsb) (fun x hx => (hd x hx).1.continuousAt.continuousWithinAt)
      (fun x hx => (hd x hx).2.1.continuousAt.continuousWithinAt)
    intro x hx
    obtain ⟨h1, h2, h3⟩ := hd x (Ioo_subset_Icc_self hx)
    refine ⟨h1, h2, h3.ne', ?_⟩
    rw [abs_mul, mul_comm]
    exact mul_le_mul_of_nonneg_left (hf ⟨x, s.coe_nonneg.trans hx.1.le⟩
      (Ioo_subset_Icc_self hx)).2 (abs_nonneg _)
  have es : E s = j := by
    unfold E
    rw [← neg_sub, ht, one_div, Real.log_inv, neg_neg, Real.exp_log hj]
  have eb : E b = 1 := by simp [E]
  rw [eb, es, abs_of_nonneg (sub_nonneg.mpr hj1)] at cmp
  have fs : |F s| ≤ j * (|Y s| + 3) := by
    have h : j / (1 + z * j) ≤ j := div_le_self hj.le (by simp [mul_nonneg hz hj.le])
    unfold F
    rw [es]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul, abs_of_pos hj, abs_of_nonneg (by positivity : 0 ≤ 2 * (j / (1 + z * j)))]
    have ha := abs_sub (Y s) 1
    rw [abs_one] at ha
    linarith only [h, mul_le_mul_of_nonneg_left ha hj.le]
  have fb : F b = Y b - 1 - 2 * (1 + z)⁻¹ := by simp [F, eb, one_div]
  rw [← fb]
  have h := (abs_sub_abs_le_abs_sub (F b) (F s)).trans cmp
  linarith [mul_nonneg hj.le hB]

theorem start (hL : 1 ≤ L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (θ : T) {Ω j : ℝ}
    (hr : (torusFreqNorm θ * corrLength L b) ^ 2 ≤ 8 * Ω ^ 2 * j)
    (hs : 8 * Ω ^ 2 * j ≤ 1)
    (hq : 0 ≤ 1 - (markedKernelHat L b θ).re)
    (hq' : 1 - (markedKernelHat L b θ).re ≤
      2 * torusFreqNorm θ ^ 2 * xiSqReal L b / flowV L b) :
    |(markedKernelHat L b θ).re / phi L b θ ^ 2 - 1| ≤ 1024 * Ω ^ 2 * j / flowV L b ∧
    1 - (markedKernelHat L b θ).re ≤ 16 * Ω ^ 2 * j / flowV L b ∧
    1 / 2 ≤ phi L b θ ∧ |phi L b θ - 1| ≤ 8 * Ω ^ 2 * j / flowV L b := by
  rw [mul_pow, corrLength_sq] at hr
  obtain ⟨_, _, hv, hv1⟩ := flowG_flowV_bounds hL hb
  have hp := one_sub_phi_le hL hb θ
  have hp1 := (phi_bounds hL hb θ).2.1
  have hz : 0 ≤ torusFreqNorm θ ^ 2 * xiSqReal L b := by rw [← corrLength_sq]; positivity
  rw [mul_assoc 2] at hq'
  refine ⟨?_, hq'.trans (div_le_div_of_nonneg_right (by linarith) hv.le), by linarith, ?_⟩
  · have h := Auxiliary1202.initial hv hv1 (Real.sqrt_pos.mpr hv) (b := 1) (g := Real.sqrt (flowV L b))
      (by norm_num) (by rw [div_self (Real.sqrt_pos.mpr hv).ne']; norm_num)
      (by simp [Real.sq_sqrt hv.le]) hz hr hs hp hp1 hq hq'
    rwa [Real.sq_sqrt hv.le] at h
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hp1)]
    exact le_trans (by linarith : 1 - phi L b θ ≤ 8 * Ω ^ 2 * j)
      (le_div_self (hz.trans hr) hv hv1)

theorem start_three (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (k : Fin 3 → T) (hk : ∑ i, k i = 0) {Ω j : ℝ} (hj : 0 < j)
    (hv : 0 < flowV L b)
    (h : ∀ i, 1 - (markedKernelHat L b (k i)).re ≤ 16 * Ω ^ 2 * j / flowV L b ∧
      1 / 2 ≤ phi L b (k i) ∧ |phi L b (k i) - 1| ≤ 8 * Ω ^ 2 * j / flowV L b)
    (hp : ∀ i, phi L b (k i) ≤ 1) :
    ‖volumeBiasedComplex L b (fun _ A => (normalizedVolume L b A : ℂ) *
      ∏ i, fourierMark (k i) A) / (∏ i, (phi L b (k i) : ℂ)) - 1‖ ≤
      1024 * Ω ^ 2 * j / flowV L b := by
  let p := ∏ i, phi L b (k i)
  have hp0 : (1:ℝ) / 8 ≤ p := by
    have h0 := Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => by norm_num : ∀ _ ∈
      (Finset.univ : Finset (Fin 3)), (0:ℝ) ≤ 1 / 2) (fun i _ => (h i).2.1)
    norm_num at h0
    exact h0
  have hp' : 0 < p := by linarith
  have he := Auxiliary1203.product_diff (p := fun i => phi L b (k i)) (q := fun _ => 1)
    (fun i => ⟨by linarith [(h i).2.1], hp i⟩) (fun _ => ⟨zero_le_one, le_rfl⟩)
    (fun i => (h i).2.2)
  rw [Finset.prod_const_one] at he
  have h1 : ‖(1 : ℂ) - p‖ ≤ 3 * (8 * Ω ^ 2 * j / flowV L b) := by
    rw [norm_sub_rev, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real]
    exact he
  have h2 := (triple_mean hb k hk).trans (Finset.sum_le_sum (fun i _ => (h i).1))
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at h2
  push_cast at h2
  rw [← Complex.ofReal_prod, div_sub_one (Complex.ofReal_ne_zero.mpr hp'.ne'),
    norm_div, Complex.norm_real, Real.norm_of_nonneg hp'.le, div_le_iff₀ hp']
  refine (norm_sub_le_norm_sub_add_norm_sub _ 1 _).trans ((add_le_add h2 h1).trans ?_)
  exact le_trans (by ring_nf; gcongr; norm_num :
    _ ≤ 1024 * Ω ^ 2 * j / flowV L b * (1 / 8)) (mul_le_mul_of_nonneg_left hp0 (by positivity))

structure Budget (j Ω δ η ε : ℝ) : Prop where
  hj : 0 < j
  hj1 : j ≤ 1
  ho : 1 ≤ Ω
  hl : Real.log (1 / j) ≤ Ω
  hjr : j ≤ Real.sqrt j
  hd : 0 ≤ δ
  he : 0 ≤ ε
  hn : 0 ≤ η
  hs : ∀ n : ℕ, n ≤ 15 → Ω ^ n * Real.sqrt j ≤ δ
  ht : ∀ n : ℕ, n ≤ 15 → Ω ^ n * δ ≤ ε
  hu : ∀ n : ℕ, n ≤ 15 → Ω ^ n * η ≤ ε

theorem budget {j Ω : ℝ} (hj : 0 < j) (hj1 : j ≤ 1) (ho : 1 ≤ Ω)
    (he : Ω = j ^ (-(1 / 1000000 : ℝ))) (hl : Real.log (1 / j) ≤ Ω) :
    Budget j Ω (j ^ (1 / 32 : ℝ)) (j ^ (1 / 600 : ℝ)) (j ^ (2 / 100000 : ℝ)) := by
  subst Ω
  refine ⟨hj, hj1, ho, hl, Real.le_sqrt_of_sq_le (by nlinarith),
    by positivity, by positivity, by positivity, ?_, ?_, ?_⟩
  · intro n hn
    rw [Real.sqrt_eq_rpow]
    apply small_product hj hj1 n
    have : (n:ℝ) ≤ 15 := by exact_mod_cast hn
    linarith
  all_goals
    intro n hn
    apply small_product hj hj1 n
    have : (n:ℝ) ≤ 15 := by exact_mod_cast hn
    linarith

variable {j Ω δ η ε : ℝ}

theorem Budget.de (h : Budget j Ω δ η ε) : δ ≤ ε := by simpa using h.ht 0 (by decide)

theorem Budget.start_bound (h : Budget j Ω δ η ε) {H V : ℝ} (hH : 0 < H)
    (hH' : H ≤ Ω) (hv : H⁻¹ ≤ V) :
    1024 * Ω ^ 2 * j / V ≤ 1024 * δ := by
  have ho := h.ho
  have hv0 := (inv_pos.mpr hH).trans_le hv
  have hi : V⁻¹ ≤ Ω := (inv_le_of_inv_le₀ hH hv).trans hH'
  rw [div_eq_mul_inv]
  calc
    _ ≤ 1024 * Ω ^ 2 * Real.sqrt j * Ω := by gcongr; exact h.hjr
    _ = 1024 * (Ω ^ 3 * Real.sqrt j) := by ring
    _ ≤ _ := by gcongr; exact h.hs 3 (by decide)

theorem Budget.scalar (h : Budget j Ω δ η ε) {A R r p a z t : ℝ}
    (ha : 0 < A) (hA : 256 * A ≤ Ω) (hr : r ^ 2 ≤ 8 * Ω ^ 2)
    (hR : R = max 1 r) (hp : 0 < p) (hp1 : p ≤ 1)
    (hinv : |p⁻¹ - 1 - r ^ 2 / 12| ≤ A * R ^ 4 * Real.sqrt j)
    (haa : |a - 1| ≤ A * R ^ 4 * j * Real.log (1 / j))
    (hlo : (1 + r ^ 2 / 12)⁻¹ / A ≤ p)
    (hz : 0 ≤ z) (hz' : z ≤ Ω ^ 2) (ht : t ≤ 0)
    (hscale : |r ^ 2 / 12 - z * Real.exp t| ≤ z * Real.exp t * (A * j * Real.log (1 / j))) :
    p⁻¹ ≤ Ω ^ 3 ∧ |a - 1| ≤ δ ∧ |p⁻¹ - 1 - r ^ 2 / 12| ≤ δ ∧
    |p ^ 2 - ((1 + z * Real.exp t)⁻¹) ^ 2| ≤ 4 * δ := by
  have ho := h.ho
  have hA' : A ≤ Ω := by linarith
  have hR' : 1 ≤ R ∧ R ≤ 4 * Ω := by rw [hR]; exact ⟨le_max_left _ _, max_le (by linarith) (by nlinarith)⟩
  have hAR : A * R ^ 4 ≤ Ω ^ 5 := calc
    _ ≤ A * (4 * Ω) ^ 4 := by gcongr; linarith [hR'.1]; exact hR'.2
    _ = 256 * A * Ω ^ 4 := by ring
    _ ≤ Ω * Ω ^ 4 := by gcongr
    _ = _ := by ring
  have hi := hinv.trans ((mul_le_mul_of_nonneg_right hAR (Real.sqrt_nonneg _)).trans
    (h.hs 5 (by decide)))
  have hj := h.hj
  have hl : 0 ≤ Real.log (1 / j) := Real.log_nonneg (one_le_div hj |>.mpr h.hj1)
  refine ⟨?_, ?_, hi, ?_⟩
  · rw [inv_le_iff_one_le_mul₀ hp]
    rw [div_le_iff₀ ha, inv_le_iff_one_le_mul₀ (by positivity : 0 < 1 + r ^ 2 / 12)] at hlo
    have hlow : (1 + r ^ 2 / 12) * A ≤ Ω ^ 3 := calc
      _ ≤ 2 * Ω ^ 2 * A := by gcongr; nlinarith
      _ = 2 * A * Ω ^ 2 := by ring
      _ ≤ Ω * Ω ^ 2 := by gcongr; linarith
      _ = _ := by ring
    refine hlo.trans ?_
    nlinarith only [mul_le_mul_of_nonneg_left hlow hp.le]
  · refine haa.trans (le_trans ?_ (h.hs 6 (by decide)))
    rw [show Ω ^ 6 * Real.sqrt j = Ω ^ 5 * Real.sqrt j * Ω by ring]
    exact mul_le_mul (mul_le_mul hAR h.hjr hj.le (by positivity)) h.hl hl (by positivity)
  have hs : |r ^ 2 / 12 - z * Real.exp t| ≤ δ := by
    refine hscale.trans (le_trans ?_ (h.hs 4 (by decide)))
    rw [show Ω ^ 4 * Real.sqrt j = Ω ^ 2 * 1 * (Ω * Real.sqrt j * Ω) by ring]
    gcongr
    · exact Real.exp_le_one_iff.mpr ht
    · exact h.hjr
    · exact h.hl
  let P := (1 + z * Real.exp t)⁻¹
  have hP : 0 < P := by unfold P; positivity
  have hP1 : P ≤ 1 := inv_le_one_of_one_le₀ (le_add_of_nonneg_right (by positivity))
  have hid : p ^ 2 - P ^ 2 = -(p * P * (p + P)) *
      ((p⁻¹ - 1 - r ^ 2 / 12) + (r ^ 2 / 12 - z * Real.exp t)) := by
    unfold P
    field_simp
    ring
  rw [hid, abs_mul, abs_neg, abs_of_pos (by positivity : 0 < p * P * (p + P))]
  have hm : p * P ≤ 1 := (mul_le_of_le_one_left hP.le hp1).trans hP1
  exact (mul_le_mul (show p * P * (p + P) ≤ 2 by nlinarith)
    ((abs_add_le ..).trans (add_le_add hi hs)) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem Budget.q_deriv (h : Budget j Ω δ η ε) {u v e q p : ℝ}
    (hp : 0 < p) (hi : p⁻¹ ≤ Ω ^ 3) (hq : |q| ≤ 1)
    (hv : |v| ≤ Ω * Real.sqrt j) (he : |e| ≤ Ω * Real.sqrt j)
    (hu : u = -v * (q / p ^ 2) + e / p ^ 2) : |u| ≤ 2 * Ω ^ 7 * Real.sqrt j := by
  have ho := h.ho
  rw [hu, ← mul_div_assoc, ← add_div, div_eq_mul_inv, ← inv_pow, abs_mul,
    abs_of_nonneg (sq_nonneg p⁻¹)]
  refine le_trans ?_ (show (Ω * Real.sqrt j + Ω * Real.sqrt j) * (Ω ^ 3) ^ 2 =
    2 * Ω ^ 7 * Real.sqrt j by ring).le
  refine mul_le_mul ((abs_add_le ..).trans (add_le_add ?_ he))
    (pow_le_pow_left₀ (by positivity) hi 2) (sq_nonneg _) (by positivity)
  rw [abs_mul, abs_neg]
  exact (mul_le_of_le_one_right (abs_nonneg _) hq).trans hv

theorem Budget.move (h : Budget j Ω δ η ε) {n : ℕ} (hn : n + 1 ≤ 15)
    {B t : ℝ} (hB : 0 ≤ B) (ht : t ≤ Real.log (1 / j)) :
    t * (B * Ω ^ n * Real.sqrt j) ≤ B * δ := by
  have ho := h.ho
  refine (mul_le_mul_of_nonneg_right (ht.trans h.hl) (by positivity :
    0 ≤ B * Ω ^ n * Real.sqrt j)).trans ?_
  rw [show Ω * (B * Ω ^ n * Real.sqrt j) = B * (Ω ^ (n + 1) * Real.sqrt j) by ring]
  exact mul_le_mul_of_nonneg_left (h.hs _ hn) hB

theorem radial_error {y : ℝ≥0} {k c : ℝ} (hx : 0 < xiSqReal L b)
    (h : |xiSqReal L y / xiSqReal L b / Real.exp (flowTime L y - flowTime L b) - 1| ≤ c) :
    let z := (k * corrLength L b) ^ 2 / 12
    let t := flowTime L y - flowTime L b
    |(k * corrLength L y) ^ 2 / 12 - z * Real.exp t| ≤ z * Real.exp t * c := by
  intro z t
  have hz : 0 ≤ z := by unfold z; positivity
  have he : 0 < Real.exp t := Real.exp_pos _
  have hid : (k * corrLength L y) ^ 2 / 12 - z * Real.exp t =
      z * Real.exp t * (xiSqReal L y / xiSqReal L b / Real.exp t - 1) := by
    unfold z
    rw [mul_pow, mul_pow, corrLength_sq, corrLength_sq]
    field_simp
  rw [hid, abs_mul, abs_of_nonneg (mul_nonneg hz he.le)]
  exact mul_le_mul_of_nonneg_left h (by positivity)

theorem contact (hb : (b : ℝ≥0∞) < criticalIntensity L) (θ : T) {a c : ℝ} :
    let X := fourierMark θ
    let F (A : Set S) := (normalizedVolume L b A ^ 1 : ℂ) * X A
    let I := clusterInner L b
    IsCovariant θ F ∧ (∀ A : Finset S, A.Nonempty →
      max ‖F A‖ ‖F A‖ ≤ 1 + normalizedVolume L b A ^ 1) ∧
    (‖I F (contactOperator L b F) - (a : ℂ) * I F X * I X F‖ ≤ c →
      |(I F (contactOperator L b F)).re - a * (markedKernelHat L b θ).re ^ 2| ≤ c) := by
  intro X F I
  refine ⟨Auxiliary138.normalized_volume_mark_covariant L b θ 1, ?_, ?_⟩
  · intro A _
    have hz := normalizedVolume_nonneg hb A
    simp only [F, pow_one, max_self, norm_mul, Complex.norm_real, Real.norm_of_nonneg hz]
    exact (mul_le_of_le_one_right hz (norm_fourierMark_le _ _)).trans
      (le_add_of_nonneg_left zero_le_one)
  have hi : I X F = ((markedKernelHat L b θ).re : ℂ) := by
    rw [Auxiliary138.markedKernelHat_re_eq hb, ← volumeBiasedComplex_ofReal]
    unfold I clusterInner
    congr 1
    funext _ A
    simp only [F, X, pow_one, Complex.ofReal_mul, Complex.ofReal_pow, ← Complex.conj_mul']
    ring
  have hi' : I F X = ((markedKernelHat L b θ).re : ℂ) := by
    rw [← Complex.conj_ofReal (markedKernelHat L b θ).re, ← hi]
    exact (Auxiliary140.inner_conj L b X F).symm
  intro h
  rw [hi, hi'] at h
  have hh := (Complex.abs_re_le_norm _).trans h
  rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.sub_re, Complex.ofReal_re,
    mul_assoc, ← sq] at hh
  exact hh

theorem Budget.y_bound (h : Budget j Ω δ η ε) {p f : ℝ}
    (hp : 0 < p) (hi : p⁻¹ ≤ Ω ^ 3) (hf : 0 ≤ f) (hf' : f ≤ Ω) :
    |f / p ^ 2| ≤ Ω ^ 7 := by
  have ho := h.ho
  rw [abs_of_nonneg (by positivity), div_eq_mul_inv, ← inv_pow,
    show Ω ^ 7 = Ω * (Ω ^ 3) ^ 2 by ring]
  gcongr

private theorem sq_diff {q p : ℝ} (hp : 0 < p) (hp1 : p ≤ 1) (hq : |q| ≤ 1)
    (hr : |q / p ^ 2 - 1| ≤ 1026 * δ) : |q ^ 2 - p ^ 4| ≤ 2052 * δ := by
  have h := pow_le_one₀ hp.le hp1 (n := 2)
  have he : |q - p ^ 2| ≤ 1026 * δ := by
    rw [← div_mul_cancel₀ (q - p ^ 2) (pow_pos hp 2).ne', ← div_sub_one (pow_pos hp 2).ne',
      abs_mul, abs_of_pos (pow_pos hp 2)]
    exact (mul_le_of_le_one_right (abs_nonneg _) h).trans hr
  have ha := (abs_add_le q (p ^ 2)).trans (add_le_add hq (by rwa [abs_of_pos (pow_pos hp 2)] : |p ^ 2| ≤ 1))
  rw [show q ^ 2 - p ^ 4 = (q - p ^ 2) * (q + p ^ 2) by ring, abs_mul]
  exact (mul_le_mul_of_nonneg_left ha (abs_nonneg _)).trans (by linarith only [he])

theorem Budget.y_deriv (h : Budget j Ω δ η ε) {u v Y q p P a I e : ℝ}
    (hp : 0 < p) (hp1 : p ≤ 1) (hi : p⁻¹ ≤ Ω ^ 3) (hq : |q| ≤ 1)
    (hr : |q / p ^ 2 - 1| ≤ 1026 * δ)
    (ha : |a - 1| ≤ δ) (hpP : |p ^ 2 - P ^ 2| ≤ 4 * δ)
    (hI : |I - a * q ^ 2| ≤ Ω ^ 4 * η) (hY : |Y| ≤ Ω ^ 7)
    (hv : |v| ≤ Ω * Real.sqrt j) (he : |e| ≤ Ω * Real.sqrt j)
    (hu : u + (1 + 2 * v) * Y = ((1 + v / 3) * q + 2 * I + e) / p ^ 2) :
    |u + Y - 1 - 2 * P ^ 2| ≤ 6000 * ε := by
  have ho := h.ho
  have hn := h.hn
  have hd := h.hd
  have hq2 : |q ^ 2| ≤ 1 := by rw [abs_pow]; exact pow_le_one₀ (abs_nonneg _) hq
  have hIq : |I - p ^ 4| ≤ Ω ^ 4 * η + 2053 * δ := by
    have hh : |a * q ^ 2 - q ^ 2| ≤ δ := by
      rw [← sub_one_mul, abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hq2).trans ha
    exact (abs_sub_le I (a * q ^ 2) _).trans (add_le_add hI
      ((abs_sub_le _ (q ^ 2) _).trans ((add_le_add hh (sq_diff hp hp1 hq hr)).trans_eq (by ring))))
  have hnum : |v * q / 3 + 2 * (I - p ^ 4) + e| ≤
      2 * (Ω * Real.sqrt j) + 2 * (Ω ^ 4 * η + 2053 * δ) := by
    refine (abs_add_le ..).trans ((add_le_add ((abs_add_le ..).trans ?_) he).trans_eq
      (show Ω * Real.sqrt j + 2 * (Ω ^ 4 * η + 2053 * δ) + Ω * Real.sqrt j = _ by ring))
    rw [abs_div, abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 3),
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    exact add_le_add ((div_le_self (by positivity) (by norm_num)).trans
      ((mul_le_of_le_one_right (abs_nonneg _) hq).trans hv)) (by gcongr)
  have hdv : |(v * q / 3 + 2 * (I - p ^ 4) + e) / p ^ 2| ≤ 4110 * ε := by
    rw [div_eq_mul_inv, ← inv_pow, abs_mul, abs_of_nonneg (sq_nonneg p⁻¹)]
    refine (mul_le_mul hnum (pow_le_pow_left₀ (by positivity) hi 2)
      (sq_nonneg _) (by positivity)).trans ?_
    linarith only [(h.hs 7 (by decide)).trans h.de, h.hu 10 (by decide), h.ht 6 (by decide)]
  have hvY : |2 * v * Y| ≤ 2 * ε := by
    rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hv (by norm_num : (0:ℝ) ≤ 2)) hY
      (abs_nonneg _) (by positivity)).trans ?_
    linarith only [(h.hs 8 (by decide)).trans h.de]
  have heq : u + Y - 1 - 2 * P ^ 2 = q / p ^ 2 - 1 +
      (v * q / 3 + 2 * (I - p ^ 4) + e) / p ^ 2 - 2 * v * Y + 2 * (p ^ 2 - P ^ 2) := by
    rw [eq_sub_of_add_eq hu]
    field_simp
    ring
  rw [heq]
  refine (abs_add_le ..).trans ((add_le_add ((abs_sub ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add hr hdv)) hvY)) ?_).trans
      (show 1026 * δ + 4110 * ε + 2 * ε + 2 * (4 * δ) ≤ 6000 * ε by linarith [h.de]))
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 2)]
  gcongr

theorem Budget.slope (h : Budget j Ω δ η ε) (k : Fin 3 → T)
    {D H : ℝ} (_hD : 0 < D) (hd : D ≤ Ω) (hH : 1 ≤ H) (hH' : H ≤ Ω)
    (hp : ∀ i, 0 < phi L b (k i)) (hi : ∀ i, (phi L b (k i))⁻¹ ≤ Ω ^ 3)
    (hv : |vRate L b| ≤ Ω * Real.sqrt j)
    (hr : ∀ θ, markVariance L b θ ≤ ENNReal.ofReal (H * j)) :
    D * (|vRate L b| + ∑ i, Real.sqrt (markVariance L b (k i)).toReal) /
      (∏ i, phi L b (k i)) ≤ 4 * Ω ^ 11 * Real.sqrt j := by
  have hj := h.hj
  have ho := h.ho
  have hm (i) : Real.sqrt (markVariance L b (k i)).toReal ≤ Ω * Real.sqrt j := by
    refine (Real.sqrt_le_sqrt (ENNReal.toReal_le_of_le_ofReal (by positivity) (hr (k i)))).trans ?_
    rw [Real.sqrt_mul (by linarith : 0 ≤ H)]
    exact mul_le_mul_of_nonneg_right ((Real.sqrt_le_iff.mpr ⟨by linarith, by nlinarith⟩ : Real.sqrt H ≤ H).trans hH') (by positivity)
  have hu : (∏ i, phi L b (k i))⁻¹ ≤ Ω ^ 9 := by
    rw [← Finset.prod_inv_distrib]
    refine (Finset.prod_le_prod₀ (fun i _ => (inv_pos.mpr (hp i)).le) (fun i _ => hi i)).trans_eq ?_
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← pow_mul]
  rw [div_eq_mul_inv, Fin.sum_univ_three]
  refine (mul_le_mul (mul_le_mul hd (add_le_add hv
    (add_le_add (add_le_add (hm 0) (hm 1)) (hm 2))) (by positivity) (by positivity))
    hu (inv_pos.mpr (Finset.prod_pos fun i _ => hp i)).le (by positivity)).trans_eq ?_
  ring

theorem Budget.last (h : Budget j Ω δ η ε) {X Y : ℂ} {p q r : ℝ}
    (hq : 0 < q) (hq1 : q ≤ 1)
    (hs : ‖X / (p : ℂ) - 1‖ ≤ 1024 * δ)
    (hm : ‖Y / (q : ℂ) - X / (p : ℂ)‖ ≤ 4 * δ)
    (hr : |q - r| ≤ 3 * δ) : ‖Y - (r : ℂ)‖ ≤ 1031 * ε := by
  have h1 : ‖Y / (q : ℂ) - 1‖ ≤ 4 * δ + 1024 * δ :=
    (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add hm hs)
  have hid : Y - (q : ℂ) = (Y / (q : ℂ) - 1) * q := by
    rw [sub_mul, div_mul_cancel₀ _ (Complex.ofReal_ne_zero.mpr hq.ne'), one_mul]
  refine (norm_sub_le_norm_sub_add_norm_sub _ (q : ℂ) _).trans ?_
  rw [hid, norm_mul, Complex.norm_real, Real.norm_of_nonneg hq.le, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs]
  exact (add_le_add ((mul_le_of_le_one_right (norm_nonneg _) hq1).trans h1) hr).trans
    (by linarith [h.de])

theorem Budget.finish (h : Budget j Ω δ η ε) {Y : ℝ} (hy : |Y| ≤ Ω ^ 7) :
    6000 * ε + j * (|Y| + 3) ≤ 6004 * ε := by
  have ho := h.ho
  have h1 := mul_le_mul h.hjr hy (abs_nonneg _) (Real.sqrt_nonneg _)
  have h2 : Real.sqrt j ≤ δ := by simpa using h.hs 0 (by decide)
  linarith only [h1, h2, h.hjr, h.de, h.hs 7 (by decide)]

theorem moment_sq (hb : (b : ℝ≥0∞) < criticalIntensity L) {B : ℝ}
    (hw : volumeBiased L b (fun A => ENNReal.ofReal (normalizedVolume L b A) ^ 2) ≤
      ENNReal.ofReal B) :
    volumeBiased L b (fun A => ENNReal.ofReal (normalizedVolume L b A ^ 2)) ≤ ENNReal.ofReal B ∧
    ∀ θ : T, volumeBiased L b (fun A => ENNReal.ofReal
      (normalizedVolume L b A ^ 2 * ‖fourierMark θ A‖ ^ 2)) ≤ ENNReal.ofReal B := by
  simp_rw [← ENNReal.ofReal_pow (normalizedVolume_nonneg hb _)] at hw
  refine ⟨hw, fun θ => (Auxiliary214.volumeBiased_mono _ _ ?_).trans hw⟩
  exact fun A => ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right (sq_nonneg _)
    (pow_le_one₀ (norm_nonneg _) (norm_fourierMark_le θ A)))

theorem choose_small (D A r : ℝ) (ha : 0 < A) (hr : 0 < r) :
    ∃ j₀ ∈ Set.Ioo (0:ℝ) 1, ∀ j ∈ Set.Ioo 0 j₀,
    let Ω := j ^ (-(1 / 1000000 : ℝ))
    j < r ∧ D ≤ Ω ∧ 2 ≤ Ω ∧ 2 * Ω ≤ j ^ (-(1 / 128 : ℝ)) ∧ 8 * Ω ^ 2 * j ≤ 1 ∧
    A * j * Real.log (1 / j) ≤ 1 / 2 ∧
    Budget j Ω (j ^ (1 / 32 : ℝ)) (j ^ (1 / 600 : ℝ)) (j ^ (2 / 100000 : ℝ)) := by
  have hn : -(1 / 1000000 : ℝ) < 0 := by norm_num
  have he := (tendsto_rpow_neg_nhdsGT_zero hn).eventually (eventually_ge_atTop (max D 2))
  have hl := (isLittleO_log_rpow_nhdsGT_zero hn).bound zero_lt_one
  obtain ⟨u, hu, hu'⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp (he.and hl)
  let v := min (1 / 64 : ℝ) (min ((1 / 1) ^ 2) ((1 / (4 * A)) ^ 2))
  have hv : 0 < v := by unfold v; positivity
  have hu0 : 0 < u := hu
  refine ⟨min (min u r) v, ⟨by positivity, lt_of_le_of_lt
    ((min_le_right _ _).trans (min_le_left _ _)) (by norm_num)⟩, ?_⟩
  intro j hj Ω
  obtain ⟨⟨hju, hjr⟩, hjv⟩ := (by simpa only [lt_min_iff] using hj.2 :
    (j < u ∧ j < r) ∧ j < v)
  obtain ⟨hd, hh⟩ := hu' (show j ∈ Ioo 0 u from ⟨hj.1, hju⟩)
  obtain ⟨hd, h2⟩ := max_le_iff.mp (show max D 2 ≤ Ω from hd)
  obtain ⟨h1, ho, hi, hs, _⟩ := Auxiliary1202.small_scales zero_lt_one ha hj.1 hjv.le
  refine ⟨hjr, hd, h2, ?_, hi, hs, budget hj.1 h1 ho rfl ?_⟩
  · refine (mul_le_mul_of_nonneg_right h2 (by linarith : 0 ≤ Ω)).trans ?_
    unfold Ω
    rw [← Real.rpow_add hj.1]
    exact Real.rpow_le_rpow_of_exponent_ge hj.1 h1 (by norm_num)
  · rw [one_div, Real.log_inv]
    change ‖Real.log j‖ ≤ 1 * ‖Ω‖ at hh
    rw [one_mul, Real.norm_of_nonneg (by linarith : 0 ≤ Ω), Real.norm_eq_abs] at hh
    exact (neg_le_abs _).trans hh

theorem scale_bound {y : ℝ≥0} {θ : T} {E : ℝ} (hx : 0 < xiSqReal L b)
    (hf : torusFreqNorm θ * corrLength L b ≤ 2 * Ω)
    (h : |xiSqReal L y / xiSqReal L b / Real.exp (flowTime L y - flowTime L b) - 1| ≤ E)
    (he : E ≤ 1 / 2) :
    (torusFreqNorm θ * corrLength L y) ^ 2 ≤
      8 * Ω ^ 2 * Real.exp (flowTime L y - flowTime L b) := by
  rw [← div_mul_eq_div_div, ← neg_neg (flowTime L y - flowTime L b)] at h
  simpa only [neg_neg] using Auxiliary1202.scale (β := b) (Real.sqrt_pos.mpr hx)
    (by unfold torusFreqNorm; positivity) hf h he

end Auxiliary1336
end Z6
end
