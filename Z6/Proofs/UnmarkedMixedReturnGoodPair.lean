module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint
import all Z6.Proofs.DyadicDeletedSourceBlockBoundsAux
import all Z6.Proofs.ClockCorrectedBDerivativeAndError
import Z6.Defs.Sec2
import Z6.Bridge.Moments
import Z6.Model.Monotonicity
import Z6.Foundations.FlowVariables
import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux

/-!
# The good-good arm pair of the unmarked mixed return

The good arm of the incoming decomposition is at most `∫ (2 cSrc Hb⁴ / s) p_(s/χ) ds`, the
exterior good arm is covered by the dyadic blocks `[max(x₀, z/2), z]` and split into the two good
rows (this needs the measurability of the Fourier cut part `q⁽⁰⁾` along the chart), and the
integrated test is moved out of the `L^m(P̃)` norm by Jensen's inequality for the weight `2 cSrc
Hb⁴/s ds`.
-/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Aux4Split

/-! ### Measurability of the Fourier cut part -/

private theorem gpr_corrLength_meas (L : ℕ) : Measurable (corrLength L) := by
  have h : Monotone (spatialSecondMoment L) := by
    intro a b hab
    unfold spatialSecondMoment
    simp_rw [Bridge.tsum_cluster_eq_indicator]
    refine lintegral_cluster_mono L hab Bridge.measurable_tsum_indicator_sqLength ?_
    exact fun _ _ h => tsum_le_tsum fun x => indicator_le_indicator_of_subset h (fun _ => by simp) _
  have hc : Monotone (susceptibility L) := fun _ _ hab => susceptibility_mono L hab
  have e : corrLength L = fun b => Real.sqrt ((spatialSecondMoment L b).toReal /
      (susceptibility L b).toReal) := by
    funext b
    simp only [corrLength, xiSqReal, chiReal_coe, Real.toNNReal_coe]
  rw [e]
  exact (h.measurable.ennreal_toReal.div hc.measurable.ennreal_toReal).sqrt

private theorem gpr_tsum_meas {α : Type*} [MeasurableSpace α] {f : (Fin 6 → ℤ) → α → ℂ}
    (hf : ∀ x, Measurable (f x)) : Measurable (fun a => ∑' x, f x a) := by
  let S := {a | Summable (fun x => f x a)}
  have hS : MeasurableSet S := by
    have e : S = (fun a => ∑' x, (‖f x a‖₊ : ℝ≥0∞)) ⁻¹' {⊤}ᶜ := by
      ext a
      show Summable _ ↔ (∑' x, (‖f x a‖₊ : ℝ≥0∞)) ≠ ⊤
      rw [ENNReal.tsum_coe_ne_top_iff_summable, ← NNReal.summable_coe]
      simp only [coe_nnNorm]
      exact summable_norm_iff.symm
    rw [e]
    exact (Measurable.tsum fun x => (hf x).nnNorm.coe_nnreal_ennreal)
      (measurableSet_singleton ⊤).compl
  refine measurable_of_tendsto_metrizable' (atTop : Filter (Finset (Fin 6 → ℤ)))
    (f := fun s a => if a ∈ S then ∑ x ∈ s, f x a else 0)
    (fun s => Measurable.ite hS (Finset.measurable_sum s fun x _ => hf x) measurable_const) ?_
  rw [tendsto_pi_nhds]
  intro a
  by_cases ha : a ∈ S
  · simp only [ha, ite_true]
    exact (ha : Summable _).hasSum
  · simp only [ha, ite_false]
    rw [tsum_eq_zero_of_not_summable ha]
    exact tendsto_const_nhds

private theorem gpr_hat_meas (L : ℕ) :
    Measurable (fun p : ℝ≥0 × UnitAddTorus (Fin 6) => markedKernelHat L p.1 p.2) := by
  unfold markedKernelHat
  refine gpr_tsum_meas fun x => ?_
  exact (Complex.measurable_ofReal.comp ((Auxiliary349.marked_measurable L x).comp measurable_fst)).smul
    ((mFourier x).continuous.measurable.comp measurable_snd)

private theorem gpr_low_meas (L : ℕ) (w : Fin 6 → ℤ) :
    Measurable (fun b : ℝ≥0 => min (markedKernel L b w)
      ‖∫ θ in {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
        flowLambda L b ^ (-(1/8) : ℝ)}, markedKernelHat L b θ * conj (mFourier w θ)‖) := by
  have hl : Measurable (fun b : ℝ≥0 => flowLambda L b) :=
    (Auxiliary733.meas_lambda L).comp NNReal.continuous_coe.measurable
  have hn : Measurable torusFreqNorm := by
    unfold torusFreqNorm
    fun_prop
  let S : Set (ℝ≥0 × UnitAddTorus (Fin 6)) :=
    {p | torusFreqNorm p.2 * corrLength L p.1 ≤ flowLambda L p.1 ^ (-(1/8) : ℝ)}
  have hS : MeasurableSet S :=
    measurableSet_le ((hn.comp measurable_snd).mul ((gpr_corrLength_meas L).comp measurable_fst))
      ((hl.comp measurable_fst).pow_const _)
  let F : ℝ≥0 × UnitAddTorus (Fin 6) → ℂ :=
    S.indicator (fun p => markedKernelHat L p.1 p.2 * conj (mFourier w p.2))
  have hF : Measurable F :=
    ((gpr_hat_meas L).mul ((Complex.continuous_conj.comp (mFourier w).continuous).measurable.comp
      measurable_snd)).indicator hS
  have hI : Measurable (fun b : ℝ≥0 => ∫ θ, F (b, θ)) :=
    (hF.stronglyMeasurable.integral_prod_right' (ν := volume)).measurable
  have he : ∀ b : ℝ≥0, (∫ θ in {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
      flowLambda L b ^ (-(1/8) : ℝ)}, markedKernelHat L b θ * conj (mFourier w θ)) =
      ∫ θ, F (b, θ) := by
    intro b
    have hcut : MeasurableSet {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
        flowLambda L b ^ (-(1/8) : ℝ)} :=
      measurableSet_le (hn.mul measurable_const) measurable_const
    rw [← integral_indicator hcut]
    rfl
  simp_rw [he]
  exact (Auxiliary349.marked_measurable L w).min hI.norm

/-! ### Lebesgue-integral tools -/

private theorem gpr_split_enn {α : Type*} [MeasurableSpace α] (μ : Measure α)
    (u a b : α → ℝ≥0∞) (ha : AEMeasurable a μ) (hb : AEMeasurable b μ)
    (hat : ∀ x, a x ≠ ⊤) (hbt : ∀ x, b x ≠ ⊤) :
    ∫⁻ x, u x * (a x + b x) ∂μ ≤ ∫⁻ x, u x * a x ∂μ + ∫⁻ x, u x * b x ∂μ := by
  obtain ⟨φ, hφm, hφle, hφeq⟩ := exists_measurable_le_lintegral_eq μ (fun x => u x * (a x + b x))
  rw [hφeq]
  let φ₁ := fun x => φ x * (ha.mk a x / (ha.mk a x + hb.mk b x))
  let φ₂ := fun x => φ x * (hb.mk b x / (ha.mk a x + hb.mk b x))
  have hφ₁ : Measurable φ₁ :=
    hφm.mul (ha.measurable_mk.div (ha.measurable_mk.add hb.measurable_mk))
  have key : ∀ᵐ x ∂μ, φ x ≤ φ₁ x + φ₂ x ∧ φ₁ x ≤ u x * a x ∧ φ₂ x ≤ u x * b x := by
    filter_upwards [ha.ae_eq_mk, hb.ae_eq_mk] with x hax hbx
    simp only [φ₁, φ₂, ← hax, ← hbx]
    have hle := hφle x
    by_cases h0 : a x + b x = 0
    · have : φ x = 0 := by simpa [h0] using hle
      simp [this]
    · have ht : a x + b x ≠ ⊤ := ENNReal.add_ne_top.2 ⟨hat x, hbt x⟩
      have hc : (a x + b x) * (a x + b x)⁻¹ = 1 := ENNReal.mul_inv_cancel h0 ht
      refine ⟨?_, ?_, ?_⟩
      · rw [← mul_add, ENNReal.div_add_div_same, ENNReal.div_self h0 ht, mul_one]
      · calc φ x * (a x / (a x + b x)) ≤ u x * (a x + b x) * (a x / (a x + b x)) :=
              mul_le_mul_left hle _
          _ = u x * a x := by
              rw [div_eq_mul_inv, show u x * (a x + b x) * (a x * (a x + b x)⁻¹) =
                u x * a x * ((a x + b x) * (a x + b x)⁻¹) by ring, hc, mul_one]
      · calc φ x * (b x / (a x + b x)) ≤ u x * (a x + b x) * (b x / (a x + b x)) :=
              mul_le_mul_left hle _
          _ = u x * b x := by
              rw [div_eq_mul_inv, show u x * (a x + b x) * (b x * (a x + b x)⁻¹) =
                u x * b x * ((a x + b x) * (a x + b x)⁻¹) by ring, hc, mul_one]
  calc ∫⁻ x, φ x ∂μ ≤ ∫⁻ x, φ₁ x + φ₂ x ∂μ := lintegral_mono_ae (key.mono fun x hx => hx.1)
    _ = ∫⁻ x, φ₁ x ∂μ + ∫⁻ x, φ₂ x ∂μ := lintegral_add_left hφ₁ _
    _ ≤ _ := add_le_add (lintegral_mono_ae (key.mono fun x hx => hx.2.1))
        (lintegral_mono_ae (key.mono fun x hx => hx.2.2))

private theorem gpr_split (μ : Measure ℝ) (P q₀ q₁ : ℝ → ℝ) (h₀ : ∀ s, 0 ≤ q₀ s)
    (h₁ : ∀ s, 0 ≤ q₁ s) (hm₀ : AEMeasurable q₀ μ) (hm₁ : AEMeasurable q₁ μ) :
    ∫⁻ s, ENNReal.ofReal (P s * (q₀ s + q₁ s)) ∂μ ≤
      ∫⁻ s, ENNReal.ofReal (P s * q₀ s) ∂μ + ∫⁻ s, ENNReal.ofReal (P s * q₁ s) ∂μ := by
  have e : ∀ s, ENNReal.ofReal (P s * (q₀ s + q₁ s)) =
      ENNReal.ofReal (P s) * (ENNReal.ofReal (q₀ s) + ENNReal.ofReal (q₁ s)) := fun s => by
    rw [ENNReal.ofReal_mul' (add_nonneg (h₀ s) (h₁ s)), ENNReal.ofReal_add (h₀ s) (h₁ s)]
  have e₀ : ∀ s, ENNReal.ofReal (P s * q₀ s) = ENNReal.ofReal (P s) * ENNReal.ofReal (q₀ s) :=
    fun s => ENNReal.ofReal_mul' (h₀ s)
  have e₁ : ∀ s, ENNReal.ofReal (P s * q₁ s) = ENNReal.ofReal (P s) * ENNReal.ofReal (q₁ s) :=
    fun s => ENNReal.ofReal_mul' (h₁ s)
  simp_rw [e, e₀, e₁]
  exact gpr_split_enn μ _ _ _ hm₀.ennreal_ofReal hm₁.ennreal_ofReal
    (fun _ => ENNReal.ofReal_ne_top) (fun _ => ENNReal.ofReal_ne_top)

private theorem gpr_tsum_lintegral_le {α ι : Type*} [MeasurableSpace α] (μ : Measure α)
    (f : ι → α → ℝ≥0∞) : ∑' i, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑' i, f i a ∂μ := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun s => ?_
  have h : ∑ i ∈ s, ∫⁻ a, f i a ∂μ ≤ ∫⁻ a, ∑ i ∈ s, f i a ∂μ := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s hj ih =>
      rw [Finset.sum_insert hj]
      calc ∫⁻ a, f j a ∂μ + ∑ i ∈ s, ∫⁻ a, f i a ∂μ
          ≤ ∫⁻ a, f j a ∂μ + ∫⁻ a, ∑ i ∈ s, f i a ∂μ := add_le_add le_rfl ih
        _ ≤ ∫⁻ a, (f j a + ∑ i ∈ s, f i a) ∂μ := le_lintegral_add _ _
        _ = ∫⁻ a, ∑ i ∈ insert j s, f i a ∂μ := by simp_rw [Finset.sum_insert hj]
  exact h.trans (lintegral_mono fun a => sum_le_tsum s)

private theorem gpr_row_lintegral_le {L : ℕ} {β : ℝ≥0} (μ : Measure ℝ)
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (G : ℝ → (Fin 6 → ℤ) → ℝ≥0∞) (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    sourceRowRate L β ρ (fun u => ∫⁻ s, G s u ∂μ) C w ≤
      ∫⁻ s, sourceRowRate L β ρ (G s) C w ∂μ := by
  by_cases hC : C.Finite
  · simp only [sourceRowRate, finLift, hC, ↓reduceDIte]
    refine le_trans ?_ (lintegral_const_mul_le _ _)
    refine mul_le_mul_right ?_ _
    refine le_trans ?_ (gpr_tsum_lintegral_le μ _)
    refine tsum_le_tsum fun a => ?_
    refine le_trans ?_ (gpr_tsum_lintegral_le μ _)
    exact tsum_le_tsum fun x => lintegral_const_mul_le _ _
  · simp [sourceRowRate, finLift, hC]

private theorem gpr_row_meas {L : ℕ} {β : ℝ≥0} {μ : Measure ℝ}
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    (G : ℝ → (Fin 6 → ℤ) → ℝ≥0∞) (hG : ∀ u, AEMeasurable (fun s => G s u) μ)
    (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    AEMeasurable (fun s => sourceRowRate L β ρ (G s) C w) μ := by
  by_cases hC : C.Finite
  · simp only [sourceRowRate, finLift, hC, ↓reduceDIte]
    exact (AEMeasurable.tsum fun a => AEMeasurable.tsum fun x => (hG _).const_mul _).const_mul _
  · simp only [sourceRowRate, finLift, hC, ↓reduceDIte]
    exact aemeasurable_const

private theorem gpr_swap {L : ℕ} {β : ℝ≥0} (μ : Measure ℝ)
    (F : ℝ → Set (Fin 6 → ℤ) × (Fin 6 → ℤ) → ℝ≥0∞) :
    ∫⁻ p, ∫⁻ s, F s p ∂μ ∂rootedLaw L β ≤ ∫⁻ s, ∫⁻ p, F s p ∂rootedLaw L β ∂μ := by
  simp_rw [lintegral_rootedLaw, div_eq_mul_inv]
  refine le_trans ?_ (lintegral_mul_const_le _ _)
  refine mul_le_mul_left ?_ _
  refine le_trans ?_ (gpr_tsum_lintegral_le μ _)
  refine tsum_le_tsum fun A => ?_
  refine le_trans ?_ (lintegral_const_mul_le _ _)
  exact mul_le_mul_right (gpr_tsum_lintegral_le μ _) _

private theorem gpr_jensen {μ : Measure ℝ} [IsFiniteMeasure μ] {F : ℝ → ℝ≥0∞}
    (hF : AEMeasurable F μ) {m : ℝ} (hm : 1 ≤ m) :
    (∫⁻ s, F s ∂μ) ^ m ≤ (∫⁻ s, F s ^ m ∂μ) * μ univ ^ (m - 1) := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have h1 := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (μ := μ) (f := F)
    (ENNReal.ofReal_le_ofReal hm) hF.aestronglyMeasurable
  rw [Auxiliary343.eLpNorm_enn_eq F hF.aestronglyMeasurable one_pos,
    Auxiliary343.eLpNorm_enn_eq F hF.aestronglyMeasurable hm0, ENNReal.toReal_ofReal zero_le_one,
    ENNReal.toReal_ofReal hm0.le] at h1
  simp only [ENNReal.rpow_one, div_one] at h1
  calc (∫⁻ s, F s ∂μ) ^ m ≤ ((∫⁻ s, F s ^ m ∂μ) ^ (1 / m) * μ univ ^ (1 - 1 / m)) ^ m :=
        ENNReal.rpow_le_rpow h1 hm0.le
    _ = (∫⁻ s, F s ^ m ∂μ) * μ univ ^ (m - 1) := by
        rw [ENNReal.mul_rpow_of_nonneg _ _ hm0.le, ← ENNReal.rpow_mul, ← ENNReal.rpow_mul,
          one_div_mul_cancel hm0.ne', ENNReal.rpow_one, sub_mul, one_div_mul_cancel hm0.ne',
          one_mul]

private theorem gpr_norm_le {L : ℕ} {β : ℝ≥0}
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) (μ : Measure ℝ)
    [IsFiniteMeasure μ] (G : ℝ → (Fin 6 → ℤ) → ℝ≥0∞) (g : (Fin 6 → ℤ) → ℝ≥0∞) (B : ℝ≥0∞)
    {m : ℝ} (hm : 1 ≤ m) (hg : ∀ u, g u ≤ ∫⁻ s, G s u ∂μ)
    (hG : ∀ u, AEMeasurable (fun s => G s u) μ)
    (hB : ∀ᵐ s ∂μ,
      (∫⁻ p, (sourceRowRate L β ρ (G s) p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m) ≤ B) :
    (∫⁻ p, (sourceRowRate L β ρ g p.1 p.2) ^ m ∂rootedLaw L β) ^ (1 / m) ≤ μ univ * B := by
  have hm0 : 0 < m := zero_lt_one.trans_le hm
  have hm1 : 0 ≤ 1 / m := one_div_nonneg.2 hm0.le
  have hW : μ univ ≠ ⊤ := measure_ne_top μ univ
  have hWm : μ univ ^ (m - 1) ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg (by linarith) hW
  have h1 : ∀ p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ), sourceRowRate L β ρ g p.1 p.2 ≤
      ∫⁻ s, sourceRowRate L β ρ (G s) p.1 p.2 ∂μ := by
    intro p
    refine le_trans ?_ (gpr_row_lintegral_le μ ρ G p.1 p.2)
    have := Auxiliary2110.sourceRow_le_sum (L := L) (β := β) ({()} : Finset Unit) ({()} : Finset Unit)
      (ρ := ρ) (fun _ => ρ) (g := g) (fun _ => fun u => ∫⁻ s, G s u ∂μ)
      (fun A a x => by simp) (fun x => by simpa using hg x) p.1 p.2
    simpa using this
  have hB' : ∀ᵐ s ∂μ, ∫⁻ p, (sourceRowRate L β ρ (G s) p.1 p.2) ^ m ∂rootedLaw L β ≤ B ^ m := by
    filter_upwards [hB] with s hs
    have := ENNReal.rpow_le_rpow hs hm0.le
    rwa [← ENNReal.rpow_mul, one_div_mul_cancel hm0.ne', ENNReal.rpow_one] at this
  have e : μ univ * μ univ ^ (m - 1) = μ univ ^ m := by
    nth_rewrite 1 [← ENNReal.rpow_one (μ univ)]
    rw [← ENNReal.rpow_add_of_nonneg 1 (m - 1) zero_le_one (by linarith)]
    congr 1
    ring
  calc _ ≤ (∫⁻ p, (∫⁻ s, sourceRowRate L β ρ (G s) p.1 p.2 ∂μ) ^ m ∂rootedLaw L β) ^ (1 / m) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun p => ENNReal.rpow_le_rpow (h1 p) hm0.le) hm1
    _ ≤ (∫⁻ p, (∫⁻ s, (sourceRowRate L β ρ (G s) p.1 p.2) ^ m ∂μ) * μ univ ^ (m - 1)
          ∂rootedLaw L β) ^ (1 / m) :=
        ENNReal.rpow_le_rpow (lintegral_mono fun p =>
          gpr_jensen (gpr_row_meas ρ G hG p.1 p.2) hm) hm1
    _ = ((∫⁻ p, ∫⁻ s, (sourceRowRate L β ρ (G s) p.1 p.2) ^ m ∂μ ∂rootedLaw L β) *
          μ univ ^ (m - 1)) ^ (1 / m) := by
        rw [lintegral_mul_const' _ _ hWm]
    _ ≤ ((∫⁻ s, ∫⁻ p, (sourceRowRate L β ρ (G s) p.1 p.2) ^ m ∂rootedLaw L β ∂μ) *
          μ univ ^ (m - 1)) ^ (1 / m) :=
        ENNReal.rpow_le_rpow (mul_le_mul_left
          (gpr_swap μ (fun s p => (sourceRowRate L β ρ (G s) p.1 p.2) ^ m)) _) hm1
    _ ≤ ((∫⁻ _s, B ^ m ∂μ) * μ univ ^ (m - 1)) ^ (1 / m) :=
        ENNReal.rpow_le_rpow (mul_le_mul_left (lintegral_mono_ae hB') _) hm1
    _ = μ univ * B := by
        rw [lintegral_const, mul_assoc, e, ← ENNReal.mul_rpow_of_nonneg _ _ hm0.le,
          ← ENNReal.rpow_mul, mul_one_div_cancel hm0.ne', ENNReal.rpow_one, mul_comm]

/-! ### The covering of `[x₀, χ]` by dyadic blocks -/

private theorem gpr_cover {x₀ χ : ℝ} (hx₀ : 0 < x₀) {K : ℕ} (hK : χ / x₀ < 2 ^ (K + 1))
    (f : ℝ → ℝ≥0∞) :
    ∫⁻ s in Icc x₀ χ, f s ≤
      ∑ k ∈ Finset.range (K + 1), ∫⁻ s in Icc (max x₀ (χ / 2 ^ k / 2)) (χ / 2 ^ k), f s := by
  have hsub : Icc x₀ χ ⊆ ⋃ k : Fin (K + 1),
      Icc (max x₀ (χ / 2 ^ (k : ℕ) / 2)) (χ / 2 ^ (k : ℕ)) := by
    intro s hs
    have hs0 : 0 < s := hx₀.trans_le hs.1
    obtain ⟨n, hn1, hn2⟩ := exists_nat_pow_near ((one_le_div hs0).2 hs.2) one_lt_two
    have hnK : n < K + 1 := by
      have h2 : χ / s ≤ χ / x₀ := div_le_div_of_nonneg_left (by linarith [hs.2]) hx₀ hs.1
      have : (2 : ℝ) ^ n < 2 ^ (K + 1) := hn1.trans_lt (h2.trans_lt hK)
      exact (pow_lt_pow_iff_right₀ one_lt_two).1 this
    refine mem_iUnion.2 ⟨⟨n, hnK⟩, ?_, ?_⟩
    · refine max_le hs.1 ?_
      rw [div_lt_iff₀ hs0] at hn2
      rw [div_div, ← pow_succ, div_le_iff₀ (by positivity)]
      linarith
    · rw [le_div_iff₀ hs0] at hn1
      rw [le_div_iff₀ (by positivity)]
      linarith
  calc _ ≤ ∫⁻ s in ⋃ k : Fin (K + 1),
        Icc (max x₀ (χ / 2 ^ (k : ℕ) / 2)) (χ / 2 ^ (k : ℕ)), f s := lintegral_mono_set hsub
    _ ≤ ∑' k : Fin (K + 1), ∫⁻ s in Icc (max x₀ (χ / 2 ^ (k : ℕ) / 2)) (χ / 2 ^ (k : ℕ)), f s :=
        lintegral_iUnion_le _ _
    _ = _ := by
        rw [tsum_fintype]
        exact Fin.sum_univ_eq_sum_range
          (fun k => ∫⁻ s in Icc (max x₀ (χ / 2 ^ k / 2)) (χ / 2 ^ k), f s) (K + 1)

private theorem gpr_arm_pt {F S g e χ M : ℝ} (hF0 : 0 ≤ F) (hF : F ≤ 2) (hg : 0 ≤ g)
    (he : 0 ≤ e) (hS : S ≤ g + e) (hχ : 0 < χ) (hgM : g ≤ M) :
    F * S * g / ((g + e) * χ) ≤ 2 * M / χ := by
  have hM : 0 ≤ M := hg.trans hgM
  rcases le_or_gt S 0 with hS0 | hS0
  · have h1 : F * S * g / ((g + e) * χ) ≤ 0 :=
      div_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hF0 hS0) hg)
        (mul_nonneg (add_nonneg hg he) hχ.le)
    have h2 : 0 ≤ 2 * M / χ := div_nonneg (by linarith) hχ.le
    linarith
  · have hge : 0 < g + e := hS0.trans_le hS
    rw [div_le_div_iff₀ (mul_pos hge hχ) hχ]
    have h1 : F * S ≤ 2 * (g + e) := mul_le_mul hF hS hS0.le (by norm_num)
    have h2 := mul_le_mul_of_nonneg_right h1 (mul_nonneg hg hχ.le)
    have h3 := mul_le_mul_of_nonneg_left hgM (mul_nonneg (by linarith : (0:ℝ) ≤ 2 * (g + e)) hχ.le)
    nlinarith

private theorem gpr_ring {F S c q₀ q₁ D χ : ℝ} :
    F * S * (c * q₀ + c * q₁) / (D * χ) = F * S / χ * c / D * (q₀ + q₁) := by
  ring

private theorem gpr_ring' {F S c q D χ : ℝ} :
    F * S / χ * (c * q) / D = F * S / χ * c / D * q := by
  ring

set_option linter.unusedVariables false in
theorem good_pair :
    ∀ (L : ℕ) (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
    ∀ (cSrc Hb Φ : ℝ), 0 < cSrc → 0 ≤ Φ →
    let χ := chiReal L β
    let d := flowLambda L β
    let k : ℝ := 48
    let m : ℕ := 100000
    let qPart (i : Fin 2) (b : ℝ≥0) (x : Fin 6 → ℤ) :=
      let cut := {θ : UnitAddTorus (Fin 6) | torusFreqNorm θ * corrLength L b ≤
        flowLambda L b ^ (-(1/8) : ℝ)}
      let low := min (markedKernel L b x) ‖∫ θ in cut, markedKernelHat L b θ * conj (mFourier x θ)‖
      if i = 0 then low else markedKernel L b x - low
    let x₀ := d ^ k * χ
    0 < x₀ → x₀ ≤ χ →
    ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
    ContinuousOn atχ (Set.Icc x₀ χ) →
    let H (s : ℝ) := Real.log (1 / flowLambda L (atχ s))
    let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      (twoPointOff L (atχ s) A x y).toReal
    let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      if τ s A x y = 0 then 0 else min ((H s ^ 2)⁻¹)
        (s * sigmaOff L (atχ s) A x y / τ s A x y)
    let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
    let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      Real.exp (∫ r in s..χ, coeff r A x y / r)
    let good (i : Fin 2) (s : ℝ) (x : Fin 6 → ℤ) := cSrc * H s ^ 4 * qPart i (atχ s) x
    (∀ s ∈ Set.Icc x₀ χ, 0 ≤ H s ∧ H s ≤ Hb) →
    (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, factor s A x y ≤ 2) →
    ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
      (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
      (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
        source s A x y ≤ good 0 s (y-x) + good 1 s (y-x) + err s A x y) →
      let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
        if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
        else ∫⁻ s in Set.Icc x₀ χ,
          let g := good 0 s (y-x) + good 1 s (y-x)
          let e := err s A x y
          ENNReal.ofReal (factor s A x y * source s A x y *
            (if i = 1 then g else e) / ((g+e) * χ))
      (∀ z ∈ Set.Icc x₀ χ,
        let block := Set.Icc (max x₀ (z/2)) z
        let mass (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) (s : ℝ) :=
          factor s A x y * source s A x y / χ
        let ρ (i : Fin 2) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
          ∫⁻ s in block, ENNReal.ofReal (mass A x y s *
            good i s (y-x) / (good 0 s (y-x) + good 1 s (y-x) + err s A x y))
        let normRow (i : Fin 2) (g : (Fin 6 → ℤ) → ℝ) :=
          (∫⁻ p, (sourceRowRate L β (ρ i) (fun x => ENNReal.ofReal (g x)) p.1 p.2) ^ m
            ∂rootedLaw L β) ^ (1 / (m : ℝ))
        ∀ v ∈ Set.Icc (d ^ k) 1,
          let bv := atχ (v*χ)
          let pv (x : Fin 6 → ℤ) := v * ∑' z, interaction L z * markedKernel L bv (x-z)
          ∀ j : Fin 2, normRow j pv ≤ ENNReal.ofReal Φ) →
      (∫⁻ p, (sourceRowRate L β (arm 1)
          (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm 1 ∅ 0 (z-x)) p.1 p.2) ^ m
        ∂rootedLaw L β) ^ (1/(m : ℝ)) ≤
        ENNReal.ofReal (8 * cSrc * Hb ^ 4 * (Real.log (χ / x₀) + 1) ^ 2 * Φ) := by
  intro L β hβ cSrc Hb Φ hc hΦ χ d k m qPart x₀ hx₀ hx₀χ atχ hatχ hcont H τ coeff source factor
    good hH hfac err hmeas herr arm hrow
  have hχ : 0 < χ := hx₀.trans_le hx₀χ
  -- the two parts of the marked kernel
  have hq : ∀ i b w, 0 ≤ qPart i b w := by
    intro i b w
    simp only [qPart]
    split_ifs
    · exact le_min (Auxiliary349.marked_nonneg L b w) (norm_nonneg _)
    · exact sub_nonneg.2 (min_le_left _ _)
  have hqsum : ∀ b w, qPart 0 b w + qPart 1 b w = markedKernel L b w := by
    intro b w
    simp only [qPart]
    simp
  have hqm : ∀ i w, Measurable (fun b => qPart i b w) := by
    intro i w
    have hl := gpr_low_meas L w
    fin_cases i
    · simpa [qPart] using hl
    · have h2 := (Auxiliary349.marked_measurable L w).sub hl
      simpa [qPart, Pi.sub_def] using h2
  have hatm : AEMeasurable atχ (volume.restrict (Icc x₀ χ)) :=
    hcont.aemeasurable measurableSet_Icc
  have hgood : ∀ i s w, 0 ≤ good i s w := fun i s w => by
    show 0 ≤ cSrc * H s ^ 4 * qPart i (atχ s) w
    exact mul_nonneg (mul_nonneg hc.le (by positivity)) (hq _ _ _)
  have harm : ∀ A x y, arm 1 A x y = ∫⁻ s in Icc x₀ χ, ENNReal.ofReal (factor s A x y *
      source s A x y * (good 0 s (y - x) + good 1 s (y - x)) /
        ((good 0 s (y - x) + good 1 s (y - x) + err s A x y) * χ)) := fun A x y => rfl
  -- the interaction
  let box : Finset (Fin 6 → ℤ) := Finset.Icc (fun _ => -(L : ℤ)) (fun _ => (L : ℤ))
  have hJ0 : ∀ z ∉ box, interaction L z = 0 := by
    intro z hz
    unfold interaction
    split_ifs with h
    · exact absurd (Finset.mem_Icc.2 ⟨fun i => (abs_le.1 (h.2 i)).1,
        fun i => (abs_le.1 (h.2 i)).2⟩) hz
    · rfl
  have hJ : ∀ z, 0 ≤ interaction L z := by
    intro z
    unfold interaction
    split_ifs <;> positivity
  -- the weight and the test family
  have hHb : 0 ≤ Hb := (hH χ ⟨hx₀χ, le_rfl⟩).1.trans (hH χ ⟨hx₀χ, le_rfl⟩).2
  let c : ℝ := 2 * cSrc * Hb ^ 4
  have hc0 : 0 ≤ c := by positivity
  let w : ℝ → ℝ≥0∞ := fun s => ENNReal.ofReal (c / s)
  have hw : Measurable w := (measurable_const.div measurable_id).ennreal_ofReal
  let μ : Measure ℝ := (volume.restrict (Icc x₀ χ)).withDensity w
  let G : ℝ → (Fin 6 → ℤ) → ℝ≥0∞ := fun s u =>
    ENNReal.ofReal (s / χ * ∑' z, interaction L z * markedKernel L (atχ (s / χ * χ)) (u - z))
  have hGm : ∀ u, AEMeasurable (fun s => G s u) μ := by
    intro u
    refine AEMeasurable.mono_ac ?_ (withDensity_absolutelyContinuous _ _)
    have e : (fun s => G s u) = fun s => ENNReal.ofReal (s / χ *
        ∑ z ∈ box, interaction L z * markedKernel L (atχ s) (u - z)) := by
      funext s
      simp only [G, div_mul_cancel₀ s hχ.ne']
      rw [tsum_eq_sum (fun z hz => by rw [hJ0 z hz, zero_mul])]
    rw [e]
    refine ((measurable_id.div_const χ).aemeasurable.mul ?_).ennreal_ofReal
    exact Finset.aemeasurable_fun_sum _ fun z _ =>
      aemeasurable_const.mul ((Auxiliary349.marked_measurable L (u - z)).comp_aemeasurable hatm)
  have hT : ∀ u, (∑' x, ENNReal.ofReal (interaction L x) * arm 1 ∅ 0 (u - x)) ≤
      ∫⁻ s, G s u ∂μ := by
    intro u
    rw [lintegral_withDensity_eq_lintegral_mul_non_measurable _ hw
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    calc (∑' x, ENNReal.ofReal (interaction L x) * arm 1 ∅ 0 (u - x))
        ≤ ∑' x, ENNReal.ofReal (interaction L x) *
          ∫⁻ s in Icc x₀ χ, ENNReal.ofReal (c * markedKernel L (atχ s) (u - x) / χ) := by
          refine tsum_le_tsum fun x => mul_le_mul_right ?_ _
          rw [harm]
          refine setLIntegral_mono' measurableSet_Icc fun s hs => ENNReal.ofReal_le_ofReal ?_
          have hfs := hfac s hs ∅ 0 (u - x)
          have hes := herr s hs ∅ 0 (u - x)
          simp only [sub_zero] at hes ⊢
          have hg0 := hgood 0 s (u - x)
          have hg1 := hgood 1 s (u - x)
          have hgM : good 0 s (u - x) + good 1 s (u - x) ≤
              cSrc * Hb ^ 4 * markedKernel L (atχ s) (u - x) := by
            show cSrc * H s ^ 4 * qPart 0 (atχ s) (u - x) +
              cSrc * H s ^ 4 * qPart 1 (atχ s) (u - x) ≤ _
            rw [← mul_add, hqsum]
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (hH s hs).1 (hH s hs).2 4) hc.le) (Auxiliary349.marked_nonneg _ _ _)
          have := gpr_arm_pt (F := factor s ∅ 0 (u - x)) (S := source s ∅ 0 (u - x))
            (g := good 0 s (u - x) + good 1 s (u - x)) (e := err s ∅ 0 (u - x))
            (Real.exp_pos _).le hfs
            (add_nonneg hg0 hg1) hes.1 (by linarith [hes.2]) hχ hgM
          calc _ ≤ 2 * (cSrc * Hb ^ 4 * markedKernel L (atχ s) (u - x)) / χ := this
            _ = c * markedKernel L (atχ s) (u - x) / χ := by ring
      _ ≤ ∑' x, ∫⁻ s in Icc x₀ χ, ENNReal.ofReal (interaction L x) *
          ENNReal.ofReal (c * markedKernel L (atχ s) (u - x) / χ) :=
          tsum_le_tsum fun x => lintegral_const_mul_le _ _
      _ ≤ ∫⁻ s in Icc x₀ χ, ∑' x, ENNReal.ofReal (interaction L x) *
          ENNReal.ofReal (c * markedKernel L (atχ s) (u - x) / χ) :=
          gpr_tsum_lintegral_le _ _
      _ ≤ _ := by
          refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
          have hs0 : 0 < s := hx₀.trans_le hs.1
          have hs0' := hs0.ne'
          have hsum : Summable fun z =>
              interaction L z * markedKernel L (atχ s) (u - z) * (c / χ) :=
            summable_of_ne_finset_zero (s := box) fun z hz => by rw [hJ0 z hz]; ring
          simp only [Pi.mul_apply, w, G, div_mul_cancel₀ s hχ.ne']
          rw [← ENNReal.ofReal_mul (div_nonneg hc0 hs0.le),
            show c / s * (s / χ * ∑' z, interaction L z * markedKernel L (atχ s) (u - z)) =
              ∑' z, interaction L z * markedKernel L (atχ s) (u - z) * (c / χ) by
                rw [tsum_mul_right]; field_simp,
            ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (mul_nonneg (hJ z)
              (Auxiliary349.marked_nonneg _ _ _)) (div_nonneg hc0 hχ.le)) hsum]
          refine le_of_eq (tsum_congr fun z => ?_)
          rw [← ENNReal.ofReal_mul (hJ z)]
          congr 1
          ring
  -- the dyadic blocks
  obtain ⟨K, hK1, hK2⟩ := exists_nat_pow_near ((one_le_div hx₀).2 hx₀χ) (one_lt_two : (1:ℝ) < 2)
  let rows : ℕ × Fin 2 → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞ :=
    fun j A x y => ∫⁻ s in Icc (max x₀ (χ / 2 ^ j.1 / 2)) (χ / 2 ^ j.1),
      ENNReal.ofReal (factor s A x y * source s A x y / χ * good j.2 s (y - x) /
        (good 0 s (y - x) + good 1 s (y - x) + err s A x y))
  have hz : ∀ k ∈ Finset.range (K + 1), χ / 2 ^ k ∈ Icc x₀ χ := by
    intro k hk
    have hk' : k ≤ K := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    constructor
    · have h2 : (2:ℝ) ^ k ≤ χ / x₀ := (pow_le_pow_right₀ one_le_two hk').trans hK1
      rw [le_div_iff₀ hx₀] at h2
      rw [le_div_iff₀ (by positivity)]
      linarith
    · exact div_le_self hχ.le (one_le_pow₀ one_le_two)
  have harm_le : ∀ A a x, arm 1 A a x ≤
      ∑ j ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 2)), rows j A a x := by
    intro A a x
    rw [harm, Finset.sum_product]
    refine (gpr_cover hx₀ hK2 _).trans (Finset.sum_le_sum fun k hk => ?_)
    rw [Fin.sum_univ_two]
    have hsub : Icc (max x₀ (χ / 2 ^ k / 2)) (χ / 2 ^ k) ⊆ Icc x₀ χ :=
      Icc_subset_Icc (le_max_left _ _) (hz k hk).2
    have hm' : ∀ i : Fin 2, AEMeasurable (fun s => qPart i (atχ s) (x - a))
        (volume.restrict (Icc (max x₀ (χ / 2 ^ k / 2)) (χ / 2 ^ k))) := fun i =>
      ((hqm i (x - a)).comp_aemeasurable hatm).mono_measure (Measure.restrict_mono hsub le_rfl)
    let P : ℝ → ℝ := fun s => factor s A a x * source s A a x / χ * (cSrc * H s ^ 4) /
      (good 0 s (x - a) + good 1 s (x - a) + err s A a x)
    calc _ = ∫⁻ s in Icc (max x₀ (χ / 2 ^ k / 2)) (χ / 2 ^ k),
          ENNReal.ofReal (P s * (qPart 0 (atχ s) (x - a) + qPart 1 (atχ s) (x - a))) := by
          refine lintegral_congr fun s => ?_
          congr 1
          simp only [P, good]
          exact gpr_ring
      _ ≤ _ := gpr_split _ P _ _ (fun s => hq _ _ _) (fun s => hq _ _ _) (hm' 0) (hm' 1)
      _ = _ := by
          congr 1 <;> refine lintegral_congr fun s => ?_ <;> congr 1 <;> simp only [P, good] <;>
            exact gpr_ring'.symm
  -- the measure
  have hl : 0 ≤ Real.log (χ / x₀) := Real.log_nonneg ((one_le_div hx₀).2 hx₀χ)
  have hμ : μ univ = ENNReal.ofReal (c * Real.log (χ / x₀)) := by
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ]
    have hint : IntegrableOn (fun s : ℝ => c / s) (Icc x₀ χ) :=
      (continuousOn_const.div continuousOn_id fun s (hs : s ∈ Icc x₀ χ) =>
        (hx₀.trans_le hs.1).ne').integrableOn_Icc
    show ∫⁻ s in Icc x₀ χ, ENNReal.ofReal (c / s) = _
    rw [← ofReal_integral_eq_lintegral_ofReal hint ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun s hs => div_nonneg hc0 (hx₀.trans_le hs.1).le)),
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hx₀χ]
    simp_rw [div_eq_mul_inv c]
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx₀ hχ]
  have : IsFiniteMeasure μ := ⟨by rw [hμ]; exact ENNReal.ofReal_lt_top⟩
  have hm1 : (1:ℝ) ≤ (m:ℝ) := by norm_num [m]
  have hrowbd : ∀ j ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
      (∫⁻ p, (sourceRowRate L β (rows j) (fun z => ∑' x, ENNReal.ofReal (interaction L x) *
        arm 1 ∅ 0 (z - x)) p.1 p.2) ^ (m:ℝ) ∂rootedLaw L β) ^ (1 / (m:ℝ)) ≤
        μ univ * ENNReal.ofReal Φ := by
    intro j hj
    have hk := (Finset.mem_product.1 hj).1
    refine gpr_norm_le (rows j) μ G _ _ hm1 hT hGm ?_
    refine (withDensity_absolutelyContinuous _ _).ae_le ((ae_restrict_iff' measurableSet_Icc).2
      (Eventually.of_forall fun s hs => ?_))
    have hv : s / χ ∈ Icc (d ^ k) 1 :=
      ⟨by rw [le_div_iff₀ hχ]; exact hs.1, (div_le_one hχ).2 hs.2⟩
    have := hrow (χ / 2 ^ j.1) (hz j.1 hk) (s / χ) hv j.2
    simp only [← ENNReal.rpow_natCast] at this
    exact this
  have hKl : (K:ℝ) ≤ 2 * Real.log (χ / x₀) := by
    have := Real.log_le_log (by positivity) hK1
    rw [Real.log_pow] at this
    have := Real.log_two_gt_d9
    have : (0:ℝ) ≤ K := Nat.cast_nonneg K
    nlinarith
  simp_rw [← ENNReal.rpow_natCast]
  calc _ ≤ ∑ j ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
        ∑ _u ∈ ({()} : Finset Unit),
        (∫⁻ p, (sourceRowRate L β (rows j) (fun z => ∑' x, ENNReal.ofReal (interaction L x) *
          arm 1 ∅ 0 (z - x)) p.1 p.2) ^ (m:ℝ) ∂rootedLaw L β) ^ (1 / (m:ℝ)) :=
        Auxiliary2110.sourceRowNorm_le_sum hm1 _ ({()} : Finset Unit) rows
          (fun _ => fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm 1 ∅ 0 (z - x))
          harm_le (fun u => by simp)
    _ ≤ ∑ j ∈ Finset.range (K + 1) ×ˢ (Finset.univ : Finset (Fin 2)),
        ∑ _u ∈ ({()} : Finset Unit),
        μ univ * ENNReal.ofReal Φ :=
        Finset.sum_le_sum fun j hj => Finset.sum_le_sum fun _ _ => hrowbd j hj
    _ = (((K + 1) * 2 : ℕ) : ℝ≥0∞) *
        (ENNReal.ofReal (c * Real.log (χ / x₀)) * ENNReal.ofReal Φ) := by
        rw [hμ]
        simp [Finset.sum_const, Finset.card_product]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_mul (mul_nonneg hc0 hl), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_mul (by positivity)]
        refine ENNReal.ofReal_le_ofReal ?_
        have hD : 0 ≤ cSrc * Hb ^ 4 * Φ := by positivity
        have h1 : ((K:ℝ) + 1) * Real.log (χ / x₀) ≤ 2 * (Real.log (χ / x₀) + 1) ^ 2 := by nlinarith
        push_cast
        calc ((K:ℝ) + 1) * 2 * (c * Real.log (χ / x₀) * Φ)
            = 4 * (((K:ℝ) + 1) * Real.log (χ / x₀)) * (cSrc * Hb ^ 4 * Φ) := by
              simp only [c]; ring
          _ ≤ 4 * (2 * (Real.log (χ / x₀) + 1) ^ 2) * (cSrc * Hb ^ 4 * Φ) := by gcongr
          _ = _ := by ring

end Aux4Split
end Z6
