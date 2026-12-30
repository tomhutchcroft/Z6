module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
import Z6.Bridge.Moments
import Z6.Proofs.DyadicAttachmentRowMassOfInputsAux
import Z6.Proofs.FullAttachmentOperatorTransportAux

/-!
# Dyadic two-source majorants: measurability in the intensity

Measurability of the flow quantities, the deleted two-point function, its intensity derivative and
the concrete marked-kernel split as functions of the intensity, and hence along any almost
everywhere measurable intensity path.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2527

private theorem meas_expect (L : ℕ) (F : ℝ≥0 → (Bond → Bool) → ℝ≥0∞)
    (hF : Measurable (Function.uncurry F)) :
    Measurable fun b => ∫⁻ ω, F b ω ∂percolationMeasure L b := by
  open PercLib.Percolation.Bond in
  let q := intensityProfile (Bridge.boxKernel L)
  let cfg := fun (p : ℝ≥0 × (Sym2 (Fin 6 → ℤ) → unitInterval)) =>
    Bridge.toBondConfig {e | p.2 e ≤ q p.1 e}
  have hm : Measurable cfg := by
    apply Bridge.measurable_toBondConfig.comp
    apply measurable_set_iff.mpr
    intro e
    apply measurableSet_setOfPred.mp
    change MeasurableSet {p : ℝ≥0 × (Sym2 (Fin 6 → ℤ) → unitInterval) |
      (p.2 e : ℝ) ≤ (q p.1 e : ℝ)}
    exact measurableSet_le (measurable_subtype_coe.comp ((measurable_pi_apply e).comp
      measurable_snd))
      ((PercLib.Percolation.Bond.continuous_intensityProfile (Bridge.boxKernel L) e).measurable.comp
        measurable_fst)
  let ν := Measure.infinitePi fun _ : Sym2 (Fin 6 → ℤ) => (volume : Measure unitInterval)
  have hμ (b : ℝ≥0) : percolationMeasure L b = ν.map (fun u => cfg (b, u)) := by
    rw [Bridge.percolationMeasure_eq_map]
    change (PercLib.Probability.prodBernoulli (q b)).map _ = _
    rw [← PercLib.Probability.infinitePi_volume_map_setOf_le_eq_prodBernoulli,
      Measure.map_map Bridge.measurable_toBondConfig]
    · rfl
    · exact measurable_set_iff.mpr fun e => ((measurable_pi_apply e) measurableSet_Iic).mem
  convert (hF.comp (measurable_fst.prodMk hm)).lintegral_prod_right' (ν := ν) using 1
  funext b
  rw [hμ, lintegral_map (show Measurable (F b) from hF.comp measurable_prodMk_left)
    (show Measurable (fun u => cfg (b, u)) from hm.comp measurable_prodMk_left)]
  rfl

private theorem meas_lintegral (L : ℕ) {f : (Bond → Bool) → ℝ≥0∞} (hf : Measurable f) :
    Measurable fun β => ∫⁻ ω, f ω ∂percolationMeasure L β :=
  meas_expect L (fun _ => f) (hf.comp measurable_snd)

/-- The within-derivative on the half-line is measurable for any real function. -/
theorem meas_derivWithin (f : ℝ → ℝ) : Measurable fun b => derivWithin f (Ici 0) b := by
  have heq : (fun b => derivWithin f (Ici 0) b) =
      fun b => if b = 0 then derivWithin f (Ici 0) 0 else
        if 0 < b then deriv f b else 0 := by
    funext b
    split_ifs with h hp
    · subst b
      rfl
    · exact derivWithin_of_mem_nhds (Ici_mem_nhds hp)
    · exact derivWithin_zero_of_notMem_closure (by simpa using lt_of_le_of_ne (le_of_not_gt hp) h)
  rw [heq]
  exact Measurable.ite (measurableSet_singleton 0) measurable_const
    (Measurable.ite measurableSet_Ioi (measurable_deriv _) measurable_const)

theorem meas_twoPointOff (L : ℕ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    Measurable fun b : ℝ≥0 => (twoPointOff L b A x y).toReal := by
  have hm : Monotone fun b : ℝ≥0 => twoPointOff L b A x y :=
    fun _ _ h => Auxiliary2098.twoPointOff_mono L h A x y
  exact hm.measurable.ennreal_toReal

theorem meas_sigmaOff (L : ℕ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    Measurable fun b : ℝ => sigmaOff L b A x y := by
  unfold sigmaOff
  exact (meas_derivWithin _).div ((Auxiliary121.meas_G L).mul ((Auxiliary121.meas_chi L).pow_const 2))

theorem meas_xiSq (L : ℕ) : Measurable (xiSqReal L) := by
  have hm : Measurable (spatialSecondMoment L) := by
    unfold spatialSecondMoment
    simp_rw [Bridge.tsum_cluster_eq_indicator]
    exact meas_lintegral L
      (Bridge.measurable_tsum_indicator_sqLength.comp (Bridge.measurable_cluster 0))
  exact (hm.ennreal_toReal.comp measurable_real_toNNReal).div (Auxiliary121.meas_chi L)

theorem meas_lambda (L : ℕ) : Measurable (flowLambda L) := by
  have hχ := Auxiliary121.meas_chi L
  have hv : Measurable (volumeSecondMoment L) :=
    meas_lintegral L ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).pow_const 2)
  have hV : Measurable (flowV L) :=
    ((hv.ennreal_toReal.comp measurable_real_toNNReal).div hχ).div (hχ.pow_const 2)
  exact measurable_const.mul ((hV.pow_const 2).div (((meas_xiSq L).div hχ).pow_const 3))

theorem meas_corrLength (L : ℕ) : Measurable fun b : ℝ≥0 => corrLength L b :=
  Real.continuous_sqrt.measurable.comp ((meas_xiSq L).comp NNReal.continuous_coe.measurable)

theorem meas_markedKernel (L : ℕ) (x : Fin 6 → ℤ) :
    Measurable fun b : ℝ≥0 => markedKernel L b x := by
  have h1 : Measurable fun b : ℝ≥0 => volumeMarkedTwoPoint L b x := by
    have he : (fun b : ℝ≥0 => volumeMarkedTwoPoint L b x) = fun b =>
        ∫⁻ ω, {ω : Bond → Bool | x ∈ cluster ω 0}.indicator
          (fun ω => ((cluster ω 0).encard : ℝ≥0∞)) ω ∂percolationMeasure L b := by
      funext b
      rw [lintegral_indicator (measurableSet_mem_cluster x)]
      rfl
    rw [he]
    exact meas_lintegral L ((Bridge.measurable_coe_encard.comp
      (Bridge.measurable_cluster 0)).indicator (measurableSet_mem_cluster x))
  have h2 : Measurable fun b : ℝ≥0 => volumeMoment L b 2 :=
    meas_lintegral L ((Bridge.measurable_coe_encard.comp (Bridge.measurable_cluster 0)).pow_const 2)
  unfold markedKernel
  exact h1.ennreal_toReal.div h2.ennreal_toReal

theorem meas_hat (L : ℕ) :
    Measurable fun p : ℝ≥0 × UnitAddTorus (Fin 6) => markedKernelHat L p.1 p.2 := by
  unfold markedKernelHat
  refine Measurable.tsum fun x => ?_
  exact (Complex.measurable_ofReal.comp ((meas_markedKernel L x).comp measurable_fst)).smul
    ((mFourier x).continuous.measurable.comp measurable_snd)

/-- The low part of the concrete split is measurable in the intensity. -/
theorem meas_low (L : ℕ) (x : Fin 6 → ℤ) :
    Measurable fun b : ℝ≥0 => min (markedKernel L b x)
      ‖∫ θ in {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
        flowLambda L b ^ (-(1/8) : ℝ)}, markedKernelHat L b θ * conj (mFourier x θ)‖ := by
  have hw : Measurable fun p : ℝ≥0 × UnitAddTorus (Fin 6) =>
      torusFreqNorm p.2 * corrLength L p.1 := by
    refine Measurable.mul ?_ ((meas_corrLength L).comp measurable_fst)
    unfold torusFreqNorm
    fun_prop
  have hR : Measurable fun p : ℝ≥0 × UnitAddTorus (Fin 6) =>
      flowLambda L p.1 ^ (-(1/8) : ℝ) :=
    (((meas_lambda L).comp NNReal.continuous_coe.measurable).comp measurable_fst).pow_const _
  let F : ℝ≥0 × UnitAddTorus (Fin 6) → ℂ := fun p =>
    if torusFreqNorm p.2 * corrLength L p.1 ≤ flowLambda L p.1 ^ (-(1/8) : ℝ) then
      markedKernelHat L p.1 p.2 * conj (mFourier x p.2) else 0
  have hF : Measurable F :=
    Measurable.ite (measurableSet_le hw hR) ((meas_hat L).mul
      ((Complex.continuous_conj.comp (mFourier x).continuous).measurable.comp measurable_snd))
      measurable_const
  have hI : Measurable fun b : ℝ≥0 => ∫ θ, F (b, θ) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := (volume : Measure (UnitAddTorus (Fin 6))))).measurable
  refine (meas_markedKernel L x).min (Measurable.norm ?_)
  convert hI using 1
  funext b
  rw [← integral_indicator]
  · congr 1
  · apply measurableSet_le _ measurable_const
    unfold torusFreqNorm
    fun_prop

/-- The two parts of the concrete split are measurable in the intensity. -/
theorem meas_qPart (L : ℕ) (i : Fin 2) (x : Fin 6 → ℤ) :
    Measurable fun b : ℝ≥0 =>
      if i = 0 then min (markedKernel L b x)
        ‖∫ θ in {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
          flowLambda L b ^ (-(1/8) : ℝ)}, markedKernelHat L b θ * conj (mFourier x θ)‖
      else markedKernel L b x - min (markedKernel L b x)
        ‖∫ θ in {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
          flowLambda L b ^ (-(1/8) : ℝ)}, markedKernelHat L b θ * conj (mFourier x θ)‖ := by
  by_cases hi : i = 0
  · simp only [hi, ↓reduceIte]
    exact meas_low L x
  · simp only [hi, ↓reduceIte]
    exact (meas_markedKernel L x).sub (meas_low L x)

/-- The clipped coefficient along an intensity path. -/
theorem aemeas_coeff {L : ℕ} {μ : Measure ℝ} {φ : ℝ → ℝ≥0} (hφ : AEMeasurable φ μ)
    (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    AEMeasurable (fun r => if (twoPointOff L (φ r) A x y).toReal = 0 then 0 else
      min ((Real.log (1 / flowLambda L (φ r)) ^ 2)⁻¹)
        (r * sigmaOff L (φ r) A x y / (twoPointOff L (φ r) A x y).toReal)) μ := by
  let τf : ℝ × ℝ≥0 → ℝ := fun p => (twoPointOff L p.2 A x y).toReal
  let lf : ℝ × ℝ≥0 → ℝ := fun p => flowLambda L p.2
  let σf : ℝ × ℝ≥0 → ℝ := fun p => sigmaOff L p.2 A x y
  have hτ : Measurable τf := (meas_twoPointOff L A x y).comp measurable_snd
  have hl : Measurable lf :=
    ((meas_lambda L).comp NNReal.continuous_coe.measurable).comp measurable_snd
  have hσ : Measurable σf :=
    ((meas_sigmaOff L A x y).comp NNReal.continuous_coe.measurable).comp measurable_snd
  let G : ℝ × ℝ≥0 → ℝ := fun p => if τf p = 0 then 0 else
    min ((Real.log (1 / lf p) ^ 2)⁻¹) (p.1 * σf p / τf p)
  have hG : Measurable G :=
    Measurable.ite (measurableSet_eq_fun hτ measurable_const) measurable_const
      ((((Real.measurable_log.comp (measurable_const.div hl)).pow_const 2).inv).min
        ((measurable_fst.mul hσ).div hτ))
  have h := hG.comp_aemeasurable (aemeasurable_id.prodMk hφ)
  exact h

/-- The source along an intensity path. -/
theorem aemeas_source {L : ℕ} {μ : Measure ℝ} {φ : ℝ → ℝ≥0} (hφ : AEMeasurable φ μ)
    (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :
    AEMeasurable (fun r => sigmaOff L (φ r) A x y -
      (if (twoPointOff L (φ r) A x y).toReal = 0 then 0 else
        min ((Real.log (1 / flowLambda L (φ r)) ^ 2)⁻¹)
          (r * sigmaOff L (φ r) A x y / (twoPointOff L (φ r) A x y).toReal)) *
        (twoPointOff L (φ r) A x y).toReal / r) μ := by
  have hσ := ((meas_sigmaOff L A x y).comp NNReal.continuous_coe.measurable).comp_aemeasurable hφ
  have hτ := (meas_twoPointOff L A x y).comp_aemeasurable hφ
  exact hσ.sub (((aemeas_coeff hφ A x y).mul hτ).div aemeasurable_id)

end Auxiliary2527
end Z6
