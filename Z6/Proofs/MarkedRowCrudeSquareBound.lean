module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.TwoPoint
import Z6.Foundations.Brackets
import Z6.Foundations.Rerooting
public import Z6.Proofs.MarkedRowCrudeSquareBoundAux

/-!
# The crude row bounds of the energy equation

The two cluster-conditioning and self-adjointness inputs are not needed on this route; finiteness
of `n_k` is the bound `‖T_k X_k‖ ≤ 1 / G` from the exterior rate bound.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary214

/-! ### The volume-biased law as a sum over finite clusters -/

/-- The weight of a finite cluster in the volume-biased law. -/
noncomputable def wt (L : ℕ) (β : ℝ≥0) (A : Finset Site) : ℝ≥0∞ :=
  percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)} * (A.card : ℝ≥0∞) /
    susceptibility L β

theorem volumeBiased_eq_tsum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℝ≥0∞) :
    volumeBiased L β F = ∑' A : Finset Site, wt L β A * F (A : Set Site) := by
  unfold volumeBiased
  rw [lintegral_comp_cluster_eq_tsum hβ (fun K => (K.encard : ℝ≥0∞) * F K), div_eq_mul_inv,
    ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  simp only [wt, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, div_eq_mul_inv]
  ring

/-! ### Cauchy–Schwarz for the volume-biased law -/

theorem cs_two {Z : Type*} [MeasurableSpace Z] (ν : Measure Z) {f g : Z → ℝ≥0∞}
    (hf : AEMeasurable f ν) (hg : AEMeasurable g ν) :
    (∫⁻ z, f z * g z ∂ν) ^ 2 ≤ (∫⁻ z, f z ^ 2 ∂ν) * ∫⁻ z, g z ^ 2 ∂ν := by
  have key := ENNReal.lintegral_mul_le_Lp_mul_Lq ν Real.HolderConjugate.two_two hf hg
  simp only [Pi.mul_apply, ENNReal.rpow_two] at key
  have hsq : ∀ x : ℝ≥0∞, (x ^ (1 / 2 : ℝ)) ^ 2 = x := fun x => by
    rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
    norm_num
  calc (∫⁻ z, f z * g z ∂ν) ^ 2
      ≤ ((∫⁻ z, f z ^ 2 ∂ν) ^ (1 / 2 : ℝ) * (∫⁻ z, g z ^ 2 ∂ν) ^ (1 / 2 : ℝ)) ^ 2 := by
        gcongr
    _ = _ := by rw [mul_pow, hsq, hsq]

theorem div_sq_le_mul_div' {a b c d : ℝ≥0∞} (h : a ^ 2 ≤ b * c) :
    (a / d) ^ 2 ≤ (b / d) * (c / d) := by
  simp only [div_eq_mul_inv]
  calc (a * d⁻¹) ^ 2 = a ^ 2 * d⁻¹ ^ 2 := by ring
    _ ≤ (b * c) * d⁻¹ ^ 2 := by gcongr
    _ = _ := by ring

theorem lintegral_encard_mul_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℝ≥0∞) :
    ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * F (cluster ω 0) ∂percolationMeasure L β =
      ∫⁻ ω, F (cluster ω 0)
        ∂(percolationMeasure L β).withDensity fun ω => ((cluster ω 0).encard : ℝ≥0∞) := by
  have hf : AEMeasurable (fun ω : Bond → Bool => ((cluster ω 0).encard : ℝ≥0∞))
      (percolationMeasure L β) := measurable_encard_cluster.aemeasurable
  exact (lintegral_withDensity_eq_lintegral_mul₀ hf (aemeasurable_comp_cluster' hβ F)).symm

theorem volumeBiased_cs {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (u v : Set Site → ℝ≥0∞) :
    volumeBiased L β (fun K => u K * v K) ^ 2 ≤
      volumeBiased L β (fun K => u K ^ 2) * volumeBiased L β (fun K => v K ^ 2) := by
  unfold volumeBiased
  refine div_sq_le_mul_div' ?_
  have h1 := lintegral_encard_mul_eq hβ (fun K => u K * v K)
  have h2 := lintegral_encard_mul_eq hβ (fun K => u K ^ 2)
  have h3 := lintegral_encard_mul_eq hβ (fun K => v K ^ 2)
  beta_reduce at h1 h2 h3 ⊢
  rw [h1, h2, h3]
  have hρ : ∀ F : Set Site → ℝ≥0∞, AEMeasurable (fun ω => F (cluster ω 0))
      ((percolationMeasure L β).withDensity fun ω => ((cluster ω 0).encard : ℝ≥0∞)) :=
    fun F => (aemeasurable_comp_cluster' hβ F).mono_ac (withDensity_absolutelyContinuous _ _)
  exact cs_two _ (hρ u) (hρ v)

/-! ### Conversions between the real, complex and extended-real brackets -/

theorem ofReal_chiReal {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    ENNReal.ofReal (chiReal L β) = susceptibility L β := by
  rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]

theorem chiReal_pos' {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < chiReal L β :=
  chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])

theorem zetaReal_pos' {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    0 < zetaReal L β :=
  zero_lt_one.trans_le (one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal]))

/-- For almost every configuration the root cluster has finite size, so the real size lifts
back to the extended-real size. -/
theorem ofReal_encard_toReal {a : ℝ≥0∞} (ha : a ≠ ⊤) : ENNReal.ofReal a.toReal = a :=
  ENNReal.ofReal_toReal ha

theorem ofReal_norm_volumeBiasedComplex_le {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → ℂ) :
    ENNReal.ofReal ‖volumeBiasedComplex L β (fun _ A => F A)‖ ≤
      volumeBiased L β (fun A => ENNReal.ofReal ‖F A‖) := by
  have hχ := chiReal_pos' hβ
  unfold volumeBiasedComplex volumeBiased
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg hχ.le,
    ENNReal.ofReal_div_of_pos hχ, ofReal_chiReal hβ]
  refine ENNReal.div_le_div_right ?_ _
  calc ENNReal.ofReal ‖∫ ω, (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)
          ∂percolationMeasure L β‖
      = ‖∫ ω, (((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)
          ∂percolationMeasure L β‖ₑ := (ofReal_norm _)
    _ ≤ ∫⁻ ω, ‖(((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ) * F (cluster ω 0)‖ₑ
          ∂percolationMeasure L β := eNorm_integral_le_lintegral_eNorm _
    _ = ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * ENNReal.ofReal ‖F (cluster ω 0)‖
          ∂percolationMeasure L β := by
        refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
        beta_reduce
        rw [eNorm_mul, ← ofReal_norm, ← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg
          ENNReal.toReal_nonneg, ofReal_encard_toReal h]

theorem volumeBiased_mono {L β} (F F' : Set Site → ℝ≥0∞) (h : ∀ K, F K ≤ F' K) :
    volumeBiased L β F ≤ volumeBiased L β F' := by
  unfold volumeBiased
  exact ENNReal.div_le_div_right (lintegral_mono fun ω => by gcongr; exact h _) _

theorem volumeBiased_const_mul' (L : ℕ) (β : ℝ≥0) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (F : Set Site → ℝ≥0∞) :
    volumeBiased L β (fun K => c * F K) = c * volumeBiased L β F := by
  unfold volumeBiased
  rw [div_eq_mul_inv, div_eq_mul_inv, ← mul_assoc, ← lintegral_const_mul' _ _ hc]
  congr 1
  refine lintegral_congr fun ω => ?_
  ring

/-- `Ê[Z]` is finite. -/
theorem volumeBiased_normalizedVolume_lt_top {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    volumeBiased L β (fun K => ENNReal.ofReal (normalizedVolume L β K)) < ⊤ := by
  have hζ := zetaReal_pos' hβ
  unfold volumeBiased
  refine ENNReal.div_lt_top ?_ (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  have : ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      ENNReal.ofReal (normalizedVolume L β (cluster ω 0)) ∂percolationMeasure L β =
      ENNReal.ofReal (zetaReal L β)⁻¹ * volumeMoment L β 2 := by
    rw [volumeMoment, ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
    simp only [normalizedVolume]
    rw [div_eq_inv_mul, ENNReal.ofReal_mul (inv_nonneg.2 hζ.le), ofReal_encard_toReal h]
    ring
  rw [this]
  exact (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volumeMoment_lt_top hβ 2)).ne

theorem normalizedVolume_nonneg {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (K : Set Site) : 0 ≤ normalizedVolume L β K :=
  div_nonneg ENNReal.toReal_nonneg (zetaReal_pos' hβ).le

/-- `q̂(θ)` is the volume-biased expectation of `Z |X_θ|²`. -/
theorem volumeBiased_mark_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6))
    (hint : Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal) *
      (normalizedVolume L β (cluster ω 0) * ‖fourierMark θ (cluster ω 0)‖ ^ 2))
      (percolationMeasure L β))
    (hq : markedKernelHat L β θ =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) : ℂ)) :
    volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2)) =
      ENNReal.ofReal ((markedKernelHat L β θ).re) := by
  have hχ := chiReal_pos' hβ
  rw [hq, Complex.ofReal_re]
  unfold volumeBiasedReal volumeBiased
  rw [ENNReal.ofReal_div_of_pos hχ, ofReal_chiReal hβ]
  congr 1
  rw [ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ fun ω =>
    mul_nonneg ENNReal.toReal_nonneg (mul_nonneg (normalizedVolume_nonneg hβ _) (sq_nonneg _)))]
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
  beta_reduce
  rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ofReal_encard_toReal h]

/-- Cauchy–Schwarz with the weight `Z` for `b_k`. -/
theorem b_sq_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    ENNReal.ofReal (‖volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) *
          contactOperator L β (fourierMark θ) A)‖ ^ 2) ≤
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2)) *
        volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
          ‖contactOperator L β (fourierMark θ) A‖ ^ 2)) := by
  have hζ := zetaReal_pos' hβ
  set u : Set Site → ℝ≥0∞ := fun K =>
    ENNReal.ofReal (Real.sqrt (normalizedVolume L β K) * ‖fourierMark θ K‖) with hu
  set v : Set Site → ℝ≥0∞ := fun K =>
    ENNReal.ofReal (Real.sqrt (normalizedVolume L β K) *
      ‖contactOperator L β (fourierMark θ) K‖) with hv
  have h1 := ofReal_norm_volumeBiasedComplex_le hβ (fun A =>
    ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) *
      contactOperator L β (fourierMark θ) A)
  have hlit : ∀ K : Set Site, (((((K.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ)) =
      ((normalizedVolume L β K : ℝ) : ℂ) := by
    intro K
    simp [normalizedVolume]
  have e1 : (fun A : Set Site => ENNReal.ofReal ‖((((A.encard : ℝ≥0∞).toReal) / zetaReal L β : ℂ)) *
      conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A‖) =
      fun K => u K * v K := by
    funext K
    have hZ := normalizedVolume_nonneg hβ K
    simp only [hu, hv]
    rw [← ENNReal.ofReal_mul (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    congr 1
    rw [hlit K, norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real,
      Real.norm_of_nonneg hZ]
    calc normalizedVolume L β K * ‖fourierMark θ K‖ * ‖contactOperator L β (fourierMark θ) K‖
        = (Real.sqrt (normalizedVolume L β K) * Real.sqrt (normalizedVolume L β K)) *
          ‖fourierMark θ K‖ * ‖contactOperator L β (fourierMark θ) K‖ := by
          rw [Real.mul_self_sqrt hZ]
      _ = _ := by ring
  have e2 : (fun K : Set Site => u K ^ 2) = fun A => ENNReal.ofReal
      (normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) := by
    funext K
    have hZ := normalizedVolume_nonneg hβ K
    simp only [hu]
    rw [← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    congr 1
    rw [mul_pow, Real.sq_sqrt hZ]
  have e3 : (fun K : Set Site => v K ^ 2) = fun A => ENNReal.ofReal
      ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
        ‖contactOperator L β (fourierMark θ) A‖ ^ 2) := by
    funext K
    have hZ := normalizedVolume_nonneg hβ K
    simp only [hv]
    rw [← ENNReal.ofReal_pow (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))]
    congr 1
    rw [mul_pow, Real.sq_sqrt hZ]
    rfl
  rw [← e2, ← e3]
  rw [e1] at h1
  calc ENNReal.ofReal (‖volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) *
          contactOperator L β (fourierMark θ) A)‖ ^ 2)
      = ENNReal.ofReal ‖volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) *
          contactOperator L β (fourierMark θ) A)‖ ^ 2 := ENNReal.ofReal_pow (norm_nonneg _) _
    _ ≤ (volumeBiased L β (fun K => u K * v K)) ^ 2 := by gcongr
    _ ≤ _ := volumeBiased_cs hβ u v

/-- `n_k` is finite: `‖T_k X_k‖ ≤ 1 / G` and `Ê[Z]` is finite. -/
theorem n_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
          ‖contactOperator L β (fourierMark θ) A‖ ^ 2)) < ⊤ := by
  refine lt_of_le_of_lt (volumeBiased_mono _
    (fun K => ENNReal.ofReal ((flowG L β)⁻¹ ^ 2) * ENNReal.ofReal (normalizedVolume L β K))
    (fun K => ?_)) ?_
  · rw [← ENNReal.ofReal_mul (sq_nonneg _)]
    refine ENNReal.ofReal_le_ofReal ?_
    rw [mul_comm ((flowG L β)⁻¹ ^ 2)]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _)
      (norm_contactOperator_fourierMark_le hL hβ θ K) 2) (normalizedVolume_nonneg hβ K)
  · rw [volumeBiased_const_mul' L β _ ENNReal.ofReal_ne_top]
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (volumeBiased_normalizedVolume_lt_top hβ)

/-! ### The integral bound -/

theorem continuous_T {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) :
    Continuous fun θ : UnitAddTorus (Fin 6) => contactOperator L β (fourierMark θ) (A : Set Site) := by
  simp_rw [contactOperator_fourierMark_eq hL hβ]
  exact (continuous_hat (fun y => (coef L β A y : ℂ))
    (summable_norm_ofReal (summable_coef hL hβ A) (coef_nonneg L β A))).const_mul _

theorem continuous_X (A : Finset Site) :
    Continuous fun θ : UnitAddTorus (Fin 6) => fourierMark θ (A : Set Site) := by
  simp_rw [fourierMark_coe]
  exact continuous_const.mul (continuous_finsetSum _ fun a _ => (mFourier a).continuous)

theorem continuous_phi {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Continuous fun θ : UnitAddTorus (Fin 6) => phi L β θ := by
  unfold phi phiHat
  exact Complex.continuous_re.comp (continuous_hat (fun x => (normalizedTwoPoint L β x : ℂ))
    (summable_norm_ofReal (summable_normalizedTwoPoint hβ) (normalizedTwoPoint_nonneg L β)))

theorem encard_toReal_coe (A : Finset Site) : ((A : Set Site).encard : ℝ≥0∞).toReal = A.card := by
  simp [Set.encard_coe_eq_coe_finsetCard]

theorem integral_bound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hQ : ∀ θ : UnitAddTorus (Fin 6),
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2)) =
        ENNReal.ofReal ((markedKernelHat L β θ).re))
    (hq0 : ∀ θ : UnitAddTorus (Fin 6), 0 ≤ (markedKernelHat L β θ).re) :
    ∫⁻ θ, volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
          ‖contactOperator L β (fourierMark θ) A‖ ^ 2)) ∂nuMeasure L β ≤
      ENNReal.ofReal ((flowG L β)⁻¹ ^ 2) *
        ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re * phi L β θ ^ 2) ∂nuMeasure L β := by
  set zA : Finset Site → ℝ := fun A => (A.card : ℝ) / zetaReal L β with hzA
  set cA : Finset Site → ℝ≥0∞ := fun A => wt L β A * ENNReal.ofReal (zA A) with hcA
  have hz0 : ∀ A, 0 ≤ zA A := fun A => div_nonneg (Nat.cast_nonneg _) (zetaReal_pos' hβ).le
  have key1 : ∀ θ : UnitAddTorus (Fin 6),
      volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
          ‖contactOperator L β (fourierMark θ) A‖ ^ 2)) =
        ∑' A : Finset Site, cA A * ENNReal.ofReal
          (‖contactOperator L β (fourierMark θ) (A : Set Site)‖ ^ 2) := by
    intro θ
    rw [volumeBiased_eq_tsum hβ]
    refine tsum_congr fun A => ?_
    simp only [hcA, hzA, encard_toReal_coe]
    rw [ENNReal.ofReal_mul (hz0 A), mul_assoc]
  have key2 : ∀ θ : UnitAddTorus (Fin 6),
      ENNReal.ofReal ((markedKernelHat L β θ).re * phi L β θ ^ 2) =
        ∑' A : Finset Site, cA A * ENNReal.ofReal
          (‖fourierMark θ (A : Set Site)‖ ^ 2 * phi L β θ ^ 2) := by
    intro θ
    rw [ENNReal.ofReal_mul (hq0 θ), ← hQ θ, volumeBiased_eq_tsum hβ, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun A => ?_
    have hN : normalizedVolume L β (A : Set Site) = zA A := by
      simp only [normalizedVolume, hzA, encard_toReal_coe]
    simp only [hcA]
    rw [hN, ENNReal.ofReal_mul (hz0 A), ENNReal.ofReal_mul (sq_nonneg _), mul_assoc,
      mul_assoc, mul_assoc]
  have hmT : ∀ A : Finset Site, Measurable fun θ : UnitAddTorus (Fin 6) =>
      ENNReal.ofReal (‖contactOperator L β (fourierMark θ) (A : Set Site)‖ ^ 2) := fun A =>
    ((continuous_T hL hβ A).norm.pow 2).measurable.ennreal_ofReal
  have hmX : ∀ A : Finset Site, Measurable fun θ : UnitAddTorus (Fin 6) =>
      ENNReal.ofReal (‖fourierMark θ (A : Set Site)‖ ^ 2 * phi L β θ ^ 2) := fun A =>
    (((continuous_X A).norm.pow 2).mul ((continuous_phi hβ).pow 2)).measurable.ennreal_ofReal
  have hν : ∀ f : UnitAddTorus (Fin 6) → ℝ≥0∞, ∫⁻ θ, f θ ∂nuMeasure L β =
      ENNReal.ofReal (corrLength L β ^ 6) * ∫⁻ θ, f θ := fun f => by
    unfold nuMeasure
    rw [lintegral_smul_measure, smul_eq_mul]
  simp_rw [key1, key2]
  have hL1 : ∫⁻ θ : UnitAddTorus (Fin 6), ∑' A : Finset Site, cA A * ENNReal.ofReal
      (‖contactOperator L β (fourierMark θ) (A : Set Site)‖ ^ 2) =
      ∑' A : Finset Site, cA A * ∫⁻ θ : UnitAddTorus (Fin 6), ENNReal.ofReal
        (‖contactOperator L β (fourierMark θ) (A : Set Site)‖ ^ 2) := by
    rw [lintegral_tsum fun A => ((hmT A).const_mul (cA A)).aemeasurable]
    exact tsum_congr fun A => lintegral_const_mul _ (hmT A)
  have hR1 : ∫⁻ θ : UnitAddTorus (Fin 6), ∑' A : Finset Site, cA A * ENNReal.ofReal
      (‖fourierMark θ (A : Set Site)‖ ^ 2 * phi L β θ ^ 2) =
      ∑' A : Finset Site, cA A * ∫⁻ θ : UnitAddTorus (Fin 6), ENNReal.ofReal
        (‖fourierMark θ (A : Set Site)‖ ^ 2 * phi L β θ ^ 2) := by
    rw [lintegral_tsum fun A => ((hmX A).const_mul (cA A)).aemeasurable]
    exact tsum_congr fun A => lintegral_const_mul _ (hmX A)
  rw [hν, hν, hL1, hR1]
  calc ENNReal.ofReal (corrLength L β ^ 6) * ∑' A : Finset Site, cA A * ∫⁻ θ : UnitAddTorus (Fin 6),
        ENNReal.ofReal (‖contactOperator L β (fourierMark θ) (A : Set Site)‖ ^ 2)
      ≤ ENNReal.ofReal (corrLength L β ^ 6) * ∑' A : Finset Site, ENNReal.ofReal ((flowG L β)⁻¹ ^ 2) *
          (cA A * ∫⁻ θ : UnitAddTorus (Fin 6), ENNReal.ofReal
            (‖fourierMark θ (A : Set Site)‖ ^ 2 * phi L β θ ^ 2)) := by
        refine mul_le_mul_right (tsum_le_tsum fun A => ?_) _
        calc cA A * ∫⁻ θ : UnitAddTorus (Fin 6), ENNReal.ofReal
              (‖contactOperator L β (fourierMark θ) (A : Set Site)‖ ^ 2)
            ≤ cA A * (ENNReal.ofReal ((flowG L β)⁻¹ ^ 2) * ∫⁻ θ : UnitAddTorus (Fin 6),
              ENNReal.ofReal (‖fourierMark θ (A : Set Site)‖ ^ 2 * phi L β θ ^ 2)) := by
              gcongr
              exact core hL hβ A
          _ = _ := by ring
    _ = _ := by
        rw [ENNReal.tsum_mul_left]
        ring

end Auxiliary214

set_option linter.unusedVariables false in
/-- The row inequalities are algebraic and subcritical; the provisional bounds are unused. The
nonnegative trace is a lower Lebesgue integral. -/
theorem marked_row_crude_square_bound_of_inputs
    (h_contactOperator_self_adjoint : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
      (f g : Set (Fin 6 → ℤ) → ℂ)
      (hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + x) '' A) = mFourier x θ * f A)
      (hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), g ((· + x) '' A) = mFourier x θ * g A)
      (hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
      (hg2 : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤),
      volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
          volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) * g K) ∧
      volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
        ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹ *
          rootBracketComplex L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (((A.encard : ℝ≥0∞).toReal : ℂ) *
                  ((((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ)) *
                  ((mergeRate L A B).toReal : ℂ)) *
                (conj (f A) * g B)))
    (h_cluster_conditioning_indep : ∀ (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ))
      (x : Fin 6 → ℤ) (E : Set (Bond → Bool)) (hE : MeasurableSet E),
      percolationMeasure L β ({ω | cluster ω x = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω x = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    (h_mark_residual_and_kernel_identities : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      let card : Set (Fin 6 → ℤ) → ℝ := fun A => (A.encard : ℝ≥0∞).toReal
      let X := fourierMark θ
      let N := markResidual L β θ
      let μ := percolationMeasure L β
      Integrable (fun ω => (card (cluster ω 0) : ℂ) *
        (conj (N (cluster ω 0)) * X (cluster ω 0))) μ ∧
      volumeBiasedComplex L β (fun _ A => conj (N A) * X A) = 0 ∧
      markVariance L β 0 = eta1 L β ∧
      Integrable (fun ω => card (cluster ω 0) *
        (normalizedVolume L β (cluster ω 0) * ‖X (cluster ω 0)‖ ^ 2)) μ ∧
      markedKernelHat L β θ =
        (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖X A‖ ^ 2) : ℂ) ∧
      Summable (normalizedTwoPoint L β) ∧ Summable (markedKernel L β) ∧
      Summable (fun x => (markedKernel L β x : ℂ) • mFourier x θ) ∧
      Integrable (fun k => (markedKernelHat L β k).re ^ 2) (nuMeasure L β) ∧
      (∑' x, normalizedTwoPoint L β x) = 1 ∧ (∑' x, markedKernel L β x) = 1)
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    let b := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiasedComplex L β (fun _ A =>
        ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) : ℂ) * conj (fourierMark θ A) * contactOperator L β (fourierMark θ) A)
      let n := fun θ : UnitAddTorus (Fin 6) =>
      volumeBiased L β (fun A => ENNReal.ofReal ((((A.encard : ℝ≥0∞).toReal) / zetaReal L β) *
        ‖contactOperator L β (fourierMark θ) A‖ ^ 2))
      (∀ θ, n θ < ⊤ ∧ ENNReal.ofReal (‖b θ‖ ^ 2) ≤ ENNReal.ofReal ((markedKernelHat L β θ).re) * n θ) ∧
      (∫⁻ θ, n θ ∂nuMeasure L β) ≤
        ENNReal.ofReal ((flowG L β)⁻¹ ^ 2) *
          ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re * phi L β θ ^ 2) ∂nuMeasure L β := by
  intro b n
  have hmark := fun θ => h_mark_residual_and_kernel_identities L hL β hβ θ
  have hint : ∀ θ : UnitAddTorus (Fin 6), Integrable (fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal) *
      (normalizedVolume L β (cluster ω 0) * ‖fourierMark θ (cluster ω 0)‖ ^ 2))
      (percolationMeasure L β) := fun θ => (hmark θ).2.2.2.1
  have hq : ∀ θ : UnitAddTorus (Fin 6), markedKernelHat L β θ =
      (volumeBiasedReal L β (fun A => normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2) : ℂ) :=
    fun θ => (hmark θ).2.2.2.2.1
  have hQ := fun θ => Auxiliary214.volumeBiased_mark_eq hβ θ (hint θ) (hq θ)
  have hq0 : ∀ θ : UnitAddTorus (Fin 6), 0 ≤ (markedKernelHat L β θ).re := by
    intro θ
    rw [hq θ, Complex.ofReal_re]
    unfold volumeBiasedReal
    exact div_nonneg (integral_nonneg fun ω => mul_nonneg ENNReal.toReal_nonneg
      (mul_nonneg (Auxiliary214.normalizedVolume_nonneg hβ _) (sq_nonneg _)))
      (Auxiliary214.chiReal_pos' hβ).le
  refine ⟨fun θ => ⟨Auxiliary214.n_lt_top hL hβ θ, ?_⟩, Auxiliary214.integral_bound hL hβ hQ hq0⟩
  have h := Auxiliary214.b_sq_le hβ θ
  rw [hQ θ] at h
  exact h

end Z6

end
