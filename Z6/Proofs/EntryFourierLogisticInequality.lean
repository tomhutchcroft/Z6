module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.External.SpectralMeasureSupport
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.EntryDyadicPositivePiecesAux
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.FullAttachmentOperatorTransportAux
import Z6.Proofs.PhiTimeDerivativeRayleighAux

/-!
# The stopped Fourier logistic inequality

The walk and dyadic triangle bounds control the mass deficit in the
Rayleigh estimate. The intensity integral uses the derivative of the flow clock.
-/

public section

open Classical Filter MeasureTheory Set UnitAddTorus
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem logistic_coe_subcritical {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ENNReal.ofReal (b : ℝ) < criticalIntensity L := by
  simpa only [ENNReal.ofReal_coe_nnreal] using hb

private theorem logistic_walk_log {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : b ≤ (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal)
    {A : ℝ} (hA : 1 ≤ A) (hχ₁ : 1 ≤ chiReal L b)
    (hwalk : A⁻¹ * (1 - (b : ℝ))⁻¹ ≤ chiReal L b) :
    1 + Real.log ((1 - (b : ℝ))⁻¹) ≤ (1 + Real.log A) * (1 + flowTime L b) := by
  have hδ := Real.rpow_pos_of_pos (entryJ_pos hL) (1 / 100 : ℝ)
  have hδ₁ := Real.rpow_lt_one (entryJ_pos hL).le (Auxiliary521.entryJ_lt_one hL)
    (by norm_num : (0 : ℝ) < 1 / 100)
  have hbr := NNReal.coe_le_coe.mpr hb
  rw [Real.coe_toNNReal _ (sub_nonneg.mpr hδ₁.le)] at hbr
  have hgap : (0 : ℝ) < 1 - (b : ℝ) := by linarith
  have hApos : 0 < A := zero_lt_one.trans_le hA
  have hrecip : (1 - (b : ℝ))⁻¹ ≤ A * chiReal L b := by
    rw [inv_mul_eq_div] at hwalk
    exact (div_le_iff₀ hApos).mp hwalk |>.trans_eq (mul_comm _ _)
  have hχ : 0 < chiReal L b := zero_lt_one.trans_le hχ₁
  have hlog := Real.log_le_log (inv_pos.mpr hgap) hrecip
  rw [Real.log_mul hApos.ne' hχ.ne', ← flowTime] at hlog
  have ht : 0 ≤ flowTime L b := Real.log_nonneg hχ₁
  nlinarith [mul_nonneg (Real.log_nonneg hA) ht]

private theorem logistic_error_estimate {A j t G χ : ℝ} {H K : ℝ≥0∞}
    (hA : 0 < A) (hj : 0 < j) (ht : 0 ≤ t) (hχ : 0 < χ)
    (hdef₀ : 0 ≤ 1 - G) (hdef : 1 - G ≤ H.toReal)
    (hH : H ≤ ENNReal.ofReal (A * j * (1 + t)))
    (hK : K ≤ ENNReal.ofReal (A * j * χ))
    (hsmall : A * j * (1 + t) ≤ 1 / 2) :
    0 < G ∧ H < ⊤ ∧ K < ⊤ ∧
      0 ≤ G⁻¹ - 1 + (H + 2 * (K / ENNReal.ofReal χ)).toReal / G ∧
      G⁻¹ - 1 + (H + 2 * (K / ENNReal.ofReal χ)).toReal / G ≤ 8 * A * j * (1 + t) := by
  have hHreal := ENNReal.toReal_le_of_le_ofReal (by positivity) hH
  have hKreal := ENNReal.toReal_le_of_le_ofReal (by positivity) hK
  have hG : 1 / 2 ≤ G := by linarith only [hdef, hHreal, hsmall]
  have hGp : 0 < G := by linarith only [hG]
  have hU : (K / ENNReal.ofReal χ).toReal ≤ A * j := by
    rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hχ.le, div_le_iff₀ hχ]
    exact hKreal
  have herr : (H + 2 * (K / ENNReal.ofReal χ)).toReal ≤
      A * j * (1 + t) + 2 * (A * j) := by
    refine ENNReal.toReal_add_le.trans ?_
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat]
    linarith only [hHreal, hU]
  have he : G⁻¹ - 1 + (H + 2 * (K / ENNReal.ofReal χ)).toReal / G =
      (1 - G + (H + 2 * (K / ENNReal.ofReal χ)).toReal) / G := by
    field_simp
  refine ⟨hGp, hH.trans_lt ENNReal.ofReal_lt_top, hK.trans_lt ENNReal.ofReal_lt_top, ?_, ?_⟩
  · rw [he]
    positivity
  · rw [he, div_le_iff₀ hGp]
    have hbase : 0 ≤ A * j * (1 + t) := by positivity
    have h₁ := mul_nonneg (mul_nonneg hA.le hj.le) ht
    have h₂ := mul_nonneg hbase (show 0 ≤ G - 1 / 2 by linarith only [hG])
    nlinarith only [hdef, hHreal, herr, h₁, h₂]

private theorem logistic_log_derivative {L : ℕ} {b : ℝ≥0} {g : ℝ → ℝ} {r : ℝ}
    (hg : 0 < g b) (hd : DifferentiableWithinAt ℝ g (Ici 0) b)
    (he : timeDeriv L g b = r * g b - g b) :
    DifferentiableWithinAt ℝ (fun x => Real.log (g x)) (Ici 0) b ∧
      timeDeriv L (fun x => Real.log (g x)) b = r - 1 := by
  have hlog := hd.hasDerivWithinAt.log hg.ne'
  refine ⟨hlog.differentiableWithinAt, ?_⟩
  rw [timeDeriv, hlog.derivWithin (uniqueDiffOn_Ici 0 _ b.coe_nonneg), div_right_comm]
  change timeDeriv L g b / g b = r - 1
  rw [he, div_eq_iff hg.ne']
  ring

private theorem logistic_rayleigh {r Jhat : ℂ} {p G err : ℝ} (hp : 0 < p) (hp₁ : p ≤ 1)
    (hG : 0 < G) (hG₁ : G ≤ 1) (hJ : Jhat.re ≤ 1)
    (hr : ‖r - Jhat * (p / G : ℝ)‖ ≤ err / G) :
    r.re - 1 ≤ -1 + p + (G⁻¹ - 1 + err / G) := by
  have h := (Complex.re_le_norm (r - Jhat * (p / G : ℝ))).trans hr
  simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero] at h
  have h₁ := mul_le_mul_of_nonneg_right hJ (div_nonneg hp.le hG.le)
  have hi : 0 ≤ G⁻¹ - 1 := sub_nonneg.mpr (one_le_inv_iff₀.2 ⟨hG, hG₁⟩)
  have h₂ : p / G ≤ p + (G⁻¹ - 1) := by
    calc
      p / G = p + p * (G⁻¹ - 1) := by rw [div_eq_mul_inv]; ring
      _ ≤ p + (G⁻¹ - 1) := add_le_add_right (mul_le_of_le_one_left hi hp₁) _
  linarith only [h, h₁, h₂]

private theorem logistic_error_measurable {L : ℕ} {H K : ℝ≥0 → ℝ≥0∞}
    (hH : Monotone H) (hK : Monotone K) :
    Measurable fun b : ℝ≥0 =>
      (flowG L b)⁻¹ - 1 + (H b + 2 * (K b / susceptibility L b)).toReal / flowG L b := by
  have hχ : Measurable (susceptibility L) :=
    (show Monotone (susceptibility L) from fun _ _ h => susceptibility_mono L h).measurable
  have hG := Auxiliary121.meas_G L
  have hGn := hG.comp measurable_coe_nnreal_real
  have hErr : Measurable fun b : ℝ≥0 => (H b + 2 * (K b / susceptibility L b)).toReal :=
    (hH.measurable.add (measurable_const.mul (hK.measurable.div hχ))).ennreal_toReal
  exact (hGn.inv.sub measurable_const).add (hErr.div hGn)

private theorem logistic_integral {L : ℕ} {a b M : ℝ} {F : ℝ → ℝ} (ha : 0 < a)
    (hab : a ≤ b) (hb : ENNReal.ofReal b < criticalIntensity L)
    (hm : Measurable F)
    (hbound : ∀ x ∈ Icc a b, 0 ≤ F x ∧ F x ≤ M * (flowG L x * chiReal L x)) :
    IntervalIntegrable F volume a b ∧
      (∫ x in a..b, F x) ≤ M * (flowTime L b - flowTime L a) := by
  let speed (x : ℝ) := flowG L x * chiReal L x
  have hx₀ (x : ℝ) (hx : x ∈ Icc a b) : 0 < x := ha.trans_le hx.1
  have hxc (x : ℝ) (hx : x ∈ Icc a b) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have hsub : Icc a b ⊆ {x : ℝ | 0 < x ∧ ENNReal.ofReal x < criticalIntensity L} :=
    fun x hx => ⟨hx₀ x hx, hxc x hx⟩
  have hc := Auxiliary269.analyticOnNhd_chiReal L
  have hspeed : ContinuousOn speed (Icc a b) := by
    refine ((hc.deriv.continuousOn.mono hsub).div (hc.continuousOn.mono hsub)
      (fun x hx => (chiReal_pos (hxc x hx)).ne')).congr ?_
    intro x hx
    have hχ := chiReal_pos (hxc x hx)
    dsimp only [speed, Pi.div_apply]
    rw [flowG_eq_deriv L (hx₀ x hx)]
    field_simp
  have hi : IntervalIntegrable speed volume a b :=
    hspeed.intervalIntegrable_of_Icc hab
  have hmajor : IntervalIntegrable (fun x => M * speed x) volume a b := hi.const_mul M
  have hFi : IntervalIntegrable F volume a b := by
    refine hmajor.mono_fun' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem (measurableSet_uIoc : MeasurableSet (uIoc a b))] with x hx
    have hx' : x ∈ Icc a b := by
      rw [uIoc_of_le hab] at hx
      exact Ioc_subset_Icc_self hx
    rw [Real.norm_of_nonneg (hbound x hx').1]
    exact (hbound x hx').2
  refine ⟨hFi, (intervalIntegral.integral_mono_on hab hFi hmajor
    (fun x hx => (hbound x hx).2)).trans_eq ?_⟩
  rw [intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun x hx => by
        rw [uIcc_of_le hab] at hx
        exact Auxiliary616.hasDerivAt_flowTime (hx₀ x hx) (hxc x hx)) hi]

private theorem logistic_diagrams_monotone (L : ℕ) (J : (Fin 6 → ℤ) → ℝ≥0∞) :
    Monotone (fun b : ℝ≥0 =>
      ⨆ z, (J ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ twoPoint L b))) z) ∧
    Monotone (fun b : ℝ≥0 =>
      ⨆ z, (J ⋆ᵣ₊ ((twoPoint L b ⋆ᵣ₊ twoPoint L b) ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ twoPoint L b))) z) := by
  constructor <;> intro b c hbc
  · have hτ := Auxiliary825.twoPoint_mono_intensity L hbc
    exact iSup_mono (Auxiliary523.conv_mono (fun _ => le_rfl) (Auxiliary523.conv_mono hτ (Auxiliary523.conv_mono hτ hτ)))
  · have hτ := Auxiliary825.twoPoint_mono_intensity L hbc
    have hτ₂ := Auxiliary523.conv_mono hτ hτ
    exact iSup_mono (Auxiliary523.conv_mono (fun _ => le_rfl) (Auxiliary523.conv_mono hτ₂ hτ₂))

private theorem logistic_history_integral {L : ℕ} {a b : ℝ≥0} {T A : ℝ} {E : ℝ≥0 → ℝ}
    (hL : 1 ≤ L) (hA : 0 < A) (ha : 0 < (a : ℝ)) (hab : a ≤ b)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (hbT : flowTime L b ≤ T) (hT : T ≤ entryS0 L)
    (hEm : Measurable E)
    (hE : ∀ c : ℝ≥0, (c : ℝ≥0∞) < criticalIntensity L → flowTime L c ≤ T →
      0 < flowG L c ∧ 0 ≤ E c ∧ E c ≤ A * entryJ L * (1 + flowTime L c)) :
    let pull (x : ℝ) := E x.toNNReal * (flowG L x * chiReal L x)
    IntervalIntegrable pull volume (a : ℝ) (b : ℝ) ∧
    (∫ x in (a : ℝ)..(b : ℝ), pull x) ≤ (2 * A) * entryJ L * entryR L ^ 4 := by
  intro pull
  have hj := entryJ_pos hL
  have hR := one_le_entryR hL
  have hR₂₄ : entryS0 L ≤ entryR L ^ 4 := pow_le_pow_right₀ hR (by decide)
  have hb' := logistic_coe_subcritical hb
  let M := A * entryJ L * (1 + entryS0 L)
  have hM : 0 ≤ M := by dsimp only [M, entryS0]; positivity
  have hbound (x : ℝ) (hx : x ∈ Icc (a : ℝ) (b : ℝ)) :
      0 ≤ pull x ∧ pull x ≤ M * (flowG L x * chiReal L x) := by
    have hx₀ := ha.le.trans hx.1
    have hx₁ : (x.toNNReal : ℝ) = x := Real.coe_toNNReal x hx₀
    have hxcrit : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb'
    have hxt := (Auxiliary269.flowTime_mono_real hx₀ hx.2 hb').trans hbT
    obtain ⟨hGx, hEx₀, hEx⟩ := hE x.toNNReal hxcrit (by rwa [hx₁])
    rw [hx₁] at hGx hEx
    have hspeed := mul_nonneg hGx.le (chiReal_pos hxcrit).le
    refine ⟨mul_nonneg hEx₀ hspeed, mul_le_mul_of_nonneg_right (hEx.trans ?_) hspeed⟩
    exact mul_le_mul_of_nonneg_left (add_le_add_right (hxt.trans hT) 1) (by positivity)
  have hpull : Measurable pull :=
    (hEm.comp measurable_real_toNNReal).mul ((Auxiliary121.meas_G L).mul (Auxiliary121.meas_chi L))
  obtain ⟨hi, hiBound⟩ := logistic_integral ha (NNReal.coe_le_coe.mpr hab) hb' hpull hbound
  refine ⟨hi, hiBound.trans ?_⟩
  have haTime := flowTime_nonneg
    (logistic_coe_subcritical ((ENNReal.coe_le_coe.mpr hab).trans_lt hb))
  calc
    _ ≤ M * entryS0 L := mul_le_mul_of_nonneg_left
      (by linarith only [haTime, hbT.trans hT]) hM
    _ = A * entryJ L * ((1 + entryS0 L) * entryS0 L) := by dsimp only [M]; ring
    _ ≤ A * entryJ L * (2 * entryR L ^ 4) := by
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      rw [entryS0] at hR₂₄ ⊢
      nlinarith only [hR₂₄]
    _ = _ := by ring

/-- R is the real Rayleigh coefficient by reflection. -/
theorem entry_fourier_logistic_inequality_of_inputs
    (h_entry_deletion_spectrum_bounds :
      ∃ C : ℝ, 0 < C ∧ ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z
        let U := (⨆ z, (J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)) z) / susceptibility L β
        let G := flowG L β
        let err := (H + 2 * U).toReal
        let n₂ := finLift (centredD2 L β)
        H + 2 * U < ⊤ ∧ 0 < G ∧ eta2 L β < ⊤ ∧
        (volumeBiased L β fun A => ‖contactOperator L β (fun B => (n₂ B : ℂ)) A‖ₑ ^ 2) ^
          (1 / 2 : ℝ) ≤ ENNReal.ofReal (err / G * Real.sqrt (eta2 L β).toReal) ∧
        ∀ θ : UnitAddTorus (Fin 6),
          let Jhat := ∑' z, (interaction L z : ℂ) * mFourier z θ
          let X := fourierMark θ
          let N := markResidual L β θ
          let A := markVariance L β θ
          0 < phi L β θ ∧ A < ⊤ ∧
          Integrable (fun p => conj (X p.1) * contactOperator L β X p.1) (rootedLaw L β) ∧
          Integrable (fun p => conj (N p.1) * contactOperator L β N p.1) (rootedLaw L β) ∧
          ‖markRayleigh L β θ - Jhat * (phi L β θ / G : ℝ)‖ ≤ err / G ∧
          ‖clusterInner L β N (contactOperator L β N)‖ ≤ err * A.toReal / G ∧
          (1 / 2 ≤ G → 1 / 2 ≤ flowV L β → A + eta2 L β ≤ ENNReal.ofReal (C * err ^ 2)))
    (h_fourier_attachment_second_evolution :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
      let R (k : UnitAddTorus (Fin 6)) := (∑' z, (lossRDisp L β z : ℂ) • mFourier z k).re /
        (flowG L β ^ 2 * chiReal L β ^ 3)
      let N := volumeBiased L β fun A => (‖contactOperator L β (fourierMark θ) A‖₊ : ℝ≥0∞) ^ 2
      Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
      (∀ k, Summable (fun z => (lossRDisp L β z : ℂ) • mFourier z k)) ∧ N < ⊤ ∧
      DifferentiableWithinAt ℝ (fun b : ℝ => phi L b.toNNReal θ) (Set.Ici 0) β ∧
      DifferentiableWithinAt ℝ ω (Set.Ici 0) β ∧
      timeDeriv L (fun b => phi L b.toNNReal θ) β = ω β - phi L β θ ∧
      timeDeriv L ω β = 2 * N.toReal - R θ - (2 + gRate L β) * ω β ∧
      |R θ| ≤ R 0 ∧ R 0 = 2 * (eta1 L β).toReal - gRate L β)
    (h_entry_walk_initial_bounds :
      ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        ∀ β : ℝ≥0, β ≤ βe →
          let χ := chiReal L β
          let J := fun z => ENNReal.ofReal (interaction L z)
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)
          let K4 := J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
          let logBound := C * entryJ L * (1 + Real.log ((1 - (β : ℝ))⁻¹))
          (β : ℝ≥0∞) < criticalIntensity L ∧ susceptibility L β < ⊤ ∧
          DifferentiableWithinAt ℝ (chiReal L) (Set.Ici 0) β ∧
          1 - (β : ℝ) ≤ χ⁻¹ ∧ χ⁻¹ ≤ 1 - (β : ℝ) + C * entryJ L ∧
          C⁻¹ * (1 - (β : ℝ))⁻¹ ≤ χ ∧ χ ≤ C * (1 - (β : ℝ))⁻¹ ∧
          0 ≤ 1 - flowG L β ∧ K3 0 < ⊤ ∧ 1 - flowG L β ≤ (K3 0).toReal ∧
          (⨆ z, K3 z) ≤ ENNReal.ofReal logBound ∧
          (⨆ z, K4 z) ≤ ENNReal.ofReal (C * entryJ L * χ) ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C * (entryQJ L * χ) ^ 2)
    (h_entry_stopped_dyadic_history_and_kernel_bounds :
      ∃ εmax C₀ : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧ 0 < C₀ ∧
      ∀ a b r s m : ℕ, 1 ≤ r → r ≤ 3 → 1 ≤ s → s ≤ 3 → 1 ≤ m → m ≤ 2 →
      ∃ C > (0 : ℝ),
      ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 1 ≤ Cstar →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K4 := fun β : ℝ≥0 =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let stop₁ := fun β : ℝ≥0 =>
          |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
        let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
        let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
        let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
          stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
        ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
        (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
          te ≤ flowTime L b → flowTime L b ≤ T → good b) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → 1 ≤ chiReal L β → flowTime L β ≤ T →
        let τ := twoPoint L β
        let χ := chiReal L β
        let j := entryJ L
        let qJ := entryQJ L
        let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
        let convPow (K : (Fin 6 → ℤ) → ℝ≥0∞) : ℕ → (Fin 6 → ℤ) → ℝ≥0∞
          | 0 => atom
          | n + 1 => ((fun f => K ⋆ᵣ₊ f)^[n]) K
        (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L →
          1 ≤ chiReal L γ → chiReal L γ ≤ χ →
          1 / 2 ≤ flowG L γ ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L γ z) ∧
          twoPointMoment L γ 4 ≤ C₀ * (qJ * chiReal L γ) ^ 2 ∧
          stop₃ γ ≤ ENNReal.ofReal (C₀ * Cstar * j * chiReal L γ)) ∧
        (∃ pieces : ℕ → (Fin 6 → ℤ) → ℝ≥0∞,
          (∀ z, (convPow J a ⋆ᵣ₊ convPow τ r) z ≤
            (if a = 0 then atom z else 0) + ∑' n : {n : ℕ // (2 : ℝ) ^ n ≤ χ}, pieces n z) ∧
          ∀ n : ℕ, (2 : ℝ) ^ n ≤ χ →
            let Y := (2 : ℝ) ^ n
            (∑' z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * Y ^ r) ∧
            (⨆ z, pieces n z) ≤ ENNReal.ofReal (C * Cstar * j * Y ^ r / Y ^ 3) ∧
            ∀ m' : ℕ, 1 ≤ m' → m' ≤ 2 →
              (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m')) * pieces n z) ≤
                ENNReal.ofReal (C * Cstar * Y ^ r * (qJ * Y) ^ m')) ∧
        (3 < r + s + m →
          (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ (2 * m)) *
            (convPow J a ⋆ᵣ₊ convPow τ r) z * (convPow J b ⋆ᵣ₊ convPow τ s) z) ≤
              ENNReal.ofReal (C * Cstar ^ 2 * j * qJ ^ m * χ ^ (r + s + m - 3))) ∧
        (let K1 := J ⋆ᵣ₊ τ
         let K2 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ)
         let K3 := J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
         (⨆ z, K1 z) + (⨆ z, K2 z) ≤ ENNReal.ofReal (C₀ * Cstar * j) ∧
         (⨆ z, K3 z) ≤ ENNReal.ofReal (C₀ * Cstar * j * (1 + flowTime L β)) ∧
         (∑' z, K3 z ^ 4) ^ (1 / 4 : ℝ) ≤ ENNReal.ofReal (C₀ * Cstar * (j * χ) ^ (3 / 4 : ℝ)) ∧
         (∑' z, K1 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ) ∧
         (∑' z, K2 z * K3 z ^ 2) ≤ ENNReal.ofReal (C₀ * Cstar ^ 3 * j ^ 2 * χ ^ 2) ∧
         0 ≤ 1 - flowG L β ∧ ENNReal.ofReal (1 - flowG L β) ≤ K3 0))
    (_h_entry_coarse_bootstrap_setup :
      ∃ εmax Cg Cmin : ℝ, 0 < εmax ∧ εmax ≤ 1 / 2 ∧ 0 < Cg ∧ 0 < Cmin ∧
      ∀ ε₀ : ℝ, 0 < ε₀ → ε₀ ≤ εmax →
      ∀ Cstar : ℝ, Cmin ≤ Cstar →
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K4 := fun β : ℝ≥0 =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let stop₁ := fun β : ℝ≥0 =>
          |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
        let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
        let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
        let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
          stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
        let exits : Set ℝ := { t | te ≤ t ∧ t ≤ entryS0 L ∧
          ∃ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β = t ∧ ¬ good β }
        let T := sInf (insert (entryS0 L) exits)
        (βe : ℝ≥0∞) < criticalIntensity L ∧ 0 < te ∧ te < T ∧ T ≤ entryS0 L ∧
        0 < entryQJ L ∧ 0 < flowG L βe ∧ 0 < flowV L βe ∧ 0 < flowS L βe ∧
        stop₁ βe < ε₀ ∧ stop₂ βe < ε₀ ∧
        stop₃ βe < ENNReal.ofReal (Cstar * entryJ L * chiReal L βe) ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) (βe : ℝ) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowG L b)) (Set.Ici 0) (βe : ℝ) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) (βe : ℝ) ∧
        DifferentiableWithinAt ℝ (fun b => Real.log (flowS L b)) (Set.Ici 0) (βe : ℝ) ∧
        |gRate L βe| ≤ Cg * entryJ L ∧
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          te ≤ flowTime L β → flowTime L β ≤ T → good β))
    (h_sigma_transform_eq_rayleigh :
      ∀ (L : ℕ) (β : ℝ≥0)
        (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
      Summable (fun z => sigmaLaw L β z) ∧
      (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
        volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
      volumeBiasedComplex L β (fun _ K =>
          conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
        markRayleigh L β θ * (phi L β θ : ℂ))
    (_h_entry_stopped_forcing_before_variance_transient :
      ∃ εmax : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧
      ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K4 := fun β : ℝ≥0 =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        let stop₁ := fun β : ℝ≥0 =>
          |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
        let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
        let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
        let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
          stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
        ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
        (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
          te ≤ flowTime L b → flowTime L b ≤ T → good b) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β →
        flowTime L β ≤ T →
        let j := entryJ L
        let R := entryR L
        (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (Cstar * j ^ 2 * R ^ 2) →
        eta2 L β ≤ ENNReal.ofReal (Cstar * j ^ 2 * R ^ 4) →
        let χ := chiReal L β
        let G := flowG L β
        let m₂ : ℝ → ℝ := fun b => (volumeSecondMoment L b.toNNReal).toReal
        let s₂ : ℝ → ℝ := fun b => (spatialSecondMoment L b.toNNReal).toReal
        let FV := derivWithin (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * m₂ β) - 12 - 6 * vRate L β - 2 / 3 * vRate L β ^ 2
        let FS := derivWithin (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β /
          (G ^ 2 * χ ^ 2 * s₂ β) - 6 - 4 * uRate L β
        volumeSecondMoment L β < ⊤ ∧ spatialSecondMoment L β < ⊤ ∧
        0 < G ∧ 0 < χ ∧ 0 < m₂ β ∧ 0 < s₂ β ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ m₂ (Set.Ici 0) b) ∧
        (∀ᶠ b in 𝓝[Set.Ici 0] (β : ℝ), DifferentiableWithinAt ℝ s₂ (Set.Ici 0) b) ∧
        DifferentiableWithinAt ℝ (derivWithin m₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (derivWithin s₂ (Set.Ici 0)) (Set.Ici 0) β ∧
        |gRate L β| ≤ C * j ∧ |FV| + |FS| ≤ C * j * R) :
    ∃ εmax : ℝ, 0 < εmax ∧ εmax ≤ 1 / 10 ∧
    ∀ ε₀ Cstar : ℝ, 0 < ε₀ → ε₀ ≤ εmax → 0 < Cstar →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L →
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K4 := fun β : ℝ≥0 =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      let stop₁ := fun β : ℝ≥0 =>
        |flowG L β - 1| + |flowV L β - 1| + |flowS L β / entryQJ L - 1|
      let stop₂ := fun β : ℝ≥0 => |gRate L β| + |vRate L β| + |uRate L β|
      let stop₃ := fun β : ℝ≥0 => ⨆ z, K4 β z
      let good := fun β : ℝ≥0 => stop₁ β ≤ ε₀ ∧ stop₂ β ≤ ε₀ ∧
        stop₃ β ≤ ENNReal.ofReal (Cstar * entryJ L * chiReal L β)
      ∀ T : ℝ, te ≤ T → T ≤ entryS0 L →
      (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
        te ≤ flowTime L b → flowTime L b ≤ T → good b) →
      let βstar : ℝ≥0 := 1 / 2
      let E (b : ℝ≥0) :=
        let τ := twoPoint L b
        let τ2 := τ ⋆ᵣ₊ τ
        let H := ⨆ z, (J ⋆ᵣ₊ (τ ⋆ᵣ₊ τ2)) z
        let U := stop₃ b / susceptibility L b
        (flowG L b)⁻¹ - 1 + (H + 2 * U).toReal / flowG L b
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        βstar ≤ β → flowTime L β ≤ T →
        let pull (b : ℝ) := E b.toNNReal * (flowG L b * chiReal L b)
        0 ≤ E β ∧ E β ≤ C * entryJ L * (1 + flowTime L β) ∧
        IntervalIntegrable pull volume (βstar : ℝ) (β : ℝ) ∧
        (∫ b in (βstar : ℝ)..(β : ℝ), pull b) ≤ C * entryJ L * entryR L ^ 4 ∧
        ∀ θ : UnitAddTorus (Fin 6),
          let f (b : ℝ) := Real.log (phi L b.toNNReal θ)
          0 < phi L β θ ∧ 0 < flowG L β ∧ 0 < chiReal L β ∧
          susceptibility L β < ⊤ ∧
          (⨆ z, (J ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ (twoPoint L β ⋆ᵣ₊ twoPoint L β))) z) < ⊤ ∧
          stop₃ β < ⊤ ∧
          DifferentiableWithinAt ℝ f (Set.Ici 0) β ∧
          timeDeriv L f β = (markRayleigh L β θ).re - 1 ∧
          (markRayleigh L β θ).re - 1 ≤ -1 + phi L β θ + E β := by
  classical
  -- The history is supplied at the requested endpoint. The dyadic mass estimate
  -- gives the deficit directly.
  clear _h_entry_coarse_bootstrap_setup _h_entry_stopped_forcing_before_variance_transient
  obtain ⟨_, _, spectrum⟩ := h_entry_deletion_spectrum_bounds
  obtain ⟨Cw, hCw, walk⟩ := h_entry_walk_initial_bounds
  obtain ⟨εmax, Cd, hεmax, hεmax₀, hCd, dyadic⟩ :=
    h_entry_stopped_dyadic_history_and_kernel_bounds
  obtain ⟨_, _, dyadicAt⟩ := dyadic 0 0 1 1 1
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  refine ⟨εmax, hεmax, hεmax₀, ?_⟩
  intro ε₀ Cstar hε₀ hε₀max hCstar
  let Kstar := max 1 Cstar
  have hKstar : 1 ≤ Kstar := le_max_left _ _
  have hCstarK : Cstar ≤ Kstar := le_max_right _ _
  obtain ⟨Ld, hLd, kernel⟩ := dyadicAt ε₀ Kstar hε₀ hε₀max hKstar
  let A := max (Cw * (1 + Real.log Cw)) (max (Cd * Kstar) (max Cw Kstar))
  have hAw : Cw * (1 + Real.log Cw) ≤ A := le_max_left _ _
  have hAd : Cd * Kstar ≤ A := (le_max_left _ _).trans (le_max_right _ _)
  have hAwK : Cw ≤ A :=
    (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hAK : Kstar ≤ A :=
    (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
  have hA : 0 < A := zero_lt_one.trans_le (hKstar.trans hAK)
  let C := 16 * A
  have hC : 0 < C := by dsimp only [C]; positivity
  obtain ⟨Ls, hLs⟩ := eventually_atTop.1
    ((Auxiliary616.tendsto_mul_entryJ_entryR_pow_four (2 * A)).eventually
      (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2)))
  refine ⟨C, hC, max Ld Ls, hLd.trans (le_max_left _ _), ?_⟩
  intro L hL βe te J K4 stop₁ stop₂ stop₃ good T heT hT history βstar E β hβ hstar hβT pull
  have hL₁ := hLd.trans ((le_max_left _ _).trans hL)
  have hj := entryJ_pos hL₁
  have hR := one_le_entryR hL₁
  have hR₄ : 1 ≤ entryR L ^ 4 := one_le_pow₀ hR
  have hR₂₄ : entryS0 L ≤ entryR L ^ 4 := pow_le_pow_right₀ hR (by decide)
  have hscale : 1 + entryS0 L ≤ 2 * entryR L ^ 4 := by linarith only [hR₄, hR₂₄]
  have hsmall : A * entryJ L * (1 + entryS0 L) ≤ 1 / 2 := by
    calc
      _ ≤ A * entryJ L * (2 * entryR L ^ 4) :=
        mul_le_mul_of_nonneg_left hscale (by positivity)
      _ = 2 * A * (entryJ L * entryR L ^ 4) := by ring
      _ ≤ _ := (hLs L ((le_max_right _ _).trans hL)).le
  have historyK (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (he : te ≤ flowTime L b) (ht : flowTime L b ≤ T) :
      stop₁ b ≤ ε₀ ∧ stop₂ b ≤ ε₀ ∧
        stop₃ b ≤ ENNReal.ofReal (Kstar * entryJ L * chiReal L b) := by
    obtain ⟨h₁, h₂, h₃⟩ := history b hb he ht
    exact ⟨h₁, h₂, h₃.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hCstarK hj.le)
        (chiReal_pos (logistic_coe_subcritical hb)).le))⟩
  let H (b : ℝ≥0) : ℝ≥0∞ :=
    ⨆ z, (J ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ twoPoint L b))) z
  have hdiagrams (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (ht : flowTime L b ≤ T) :
      H b ≤ ENNReal.ofReal (A * entryJ L * (1 + flowTime L b)) ∧
      stop₃ b ≤ ENNReal.ofReal (A * entryJ L * chiReal L b) ∧
      0 ≤ 1 - flowG L b ∧ 1 - flowG L b ≤ (H b).toReal := by
    have hχ := chiReal_pos (logistic_coe_subcritical hb)
    have hχ₁ := one_le_chiReal (logistic_coe_subcritical hb)
    have ht₀ := flowTime_nonneg (logistic_coe_subcritical hb)
    have horigin :
        (J ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊ twoPoint L b))) 0 ≤ H b := by
      exact le_iSup (fun z => (J ⋆ᵣ₊ (twoPoint L b ⋆ᵣ₊
        (twoPoint L b ⋆ᵣ₊ twoPoint L b))) z) 0
    by_cases hbe : b ≤ βe
    · obtain ⟨-, -, -, -, -, hrecip, -, hd₀, -, hd, hH, hK, -, -⟩ := walk L hL₁ b hbe
      have hH' : H b ≤ ENNReal.ofReal (A * entryJ L * (1 + flowTime L b)) := by
        refine hH.trans (ENNReal.ofReal_le_ofReal ?_)
        calc
          _ ≤ Cw * entryJ L * ((1 + Real.log Cw) * (1 + flowTime L b)) :=
            mul_le_mul_of_nonneg_left (logistic_walk_log hL₁ hbe hCw hχ₁ hrecip)
              (mul_nonneg (zero_le_one.trans hCw) hj.le)
          _ = (Cw * (1 + Real.log Cw)) * entryJ L * (1 + flowTime L b) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAw hj.le)
            (by positivity)
      exact ⟨hH', hK.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAwK hj.le) hχ.le)),
        hd₀, hd.trans (ENNReal.toReal_mono (hH'.trans_lt ENNReal.ofReal_lt_top).ne horigin)⟩
    · have he : te ≤ flowTime L b :=
        Auxiliary269.time_mono (le_of_not_ge hbe) (susceptibility_lt_top hb).ne
      have hk := kernel L ((le_max_left _ _).trans hL) T heT hT historyK b hb hχ₁ ht
      obtain ⟨-, hH, -, -, -, hd₀, hd⟩ := hk.2.2.2
      have hH' : H b ≤ ENNReal.ofReal (A * entryJ L * (1 + flowTime L b)) :=
        hH.trans (ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAd hj.le) (by positivity)))
      have hfin := (hH'.trans_lt ENNReal.ofReal_lt_top).ne
      exact ⟨hH', (historyK b hb he ht).2.2.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hAK hj.le) hχ.le)),
        hd₀, (ENNReal.ofReal_le_iff_le_toReal hfin).mp (hd.trans horigin)⟩
  have herror (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) (ht : flowTime L b ≤ T) :
      0 < flowG L b ∧ H b < ⊤ ∧ stop₃ b < ⊤ ∧ 0 ≤ 1 - flowG L b ∧
        0 ≤ E b ∧ E b ≤ 8 * A * entryJ L * (1 + flowTime L b) := by
    obtain ⟨hH, hK, hd₀, hd⟩ := hdiagrams b hb ht
    have hχ := chiReal_pos (logistic_coe_subcritical hb)
    have hχeq : ENNReal.ofReal (chiReal L b) = susceptibility L b := by
      rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
    have hs := (mul_le_mul_of_nonneg_left (add_le_add_right (ht.trans hT) 1)
      (mul_nonneg hA.le hj.le)).trans hsmall
    obtain ⟨hG, hHfin, hKfin, hE₀, hE⟩ := logistic_error_estimate hA hj
      (flowTime_nonneg (logistic_coe_subcritical hb)) hχ hd₀ hd hH hK hs
    rw [hχeq] at hE₀ hE
    exact ⟨hG, hHfin, hKfin, hd₀, hE₀, hE⟩
  obtain ⟨hG, hHfin, hKfin, hd₀, hE₀, hE⟩ := herror β hβ hβT
  have hE' : E β ≤ C * entryJ L * (1 + flowTime L β) :=
    hE.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (by dsimp only [C]; linarith only [hA]) hj.le)
      (by have := flowTime_nonneg (logistic_coe_subcritical hβ); positivity))
  obtain ⟨hHmono, hKmono⟩ := logistic_diagrams_monotone L J
  have hEm : Measurable E := logistic_error_measurable hHmono hKmono
  have hstar₀ : 0 < (βstar : ℝ) := by norm_num [βstar]
  obtain ⟨hi, hInt⟩ := logistic_history_integral (A := 8 * A) hL₁
    (by positivity) hstar₀ hstar hβ hβT hT hEm
    (fun b hb ht => by
      obtain ⟨hGb, -, -, -, hE₀b, hEb⟩ := herror b hb ht
      exact ⟨hGb, hE₀b, hEb⟩)
  have hInt' : (∫ x in (βstar : ℝ)..(β : ℝ), pull x) ≤ C * entryJ L * entryR L ^ 4 := by
    refine hInt.trans_eq ?_
    dsimp only [C]
    ring
  have hβr := logistic_coe_subcritical hβ
  refine ⟨hE₀, hE', hi, hInt', ?_⟩
  intro θ f
  have hspec := (spectrum L hL₁ β hβ).2.2.2.2 θ
  obtain ⟨hp, -, -, -, hr, -, -⟩ := hspec
  obtain ⟨-, -, -, hd, -, he, -, -, -⟩ := h_fourier_attachment_second_evolution L hL₁ β hβ θ
  have hsigma := h_sigma_transform_eq_rayleigh L β hβ θ
  have hω := congrArg Complex.re (hsigma.2.1.trans hsigma.2.2)
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hω
  dsimp only at he
  rw [hω] at he
  have hp₀ : 0 < (fun b : ℝ => phi L b.toNNReal θ) (β : ℝ) := by
    simpa only [Real.toNNReal_coe] using hp
  obtain ⟨hdf, hdfEq⟩ := logistic_log_derivative
    (L := L) (b := β) (r := (markRayleigh L β θ).re) hp₀ hd
    (by simpa only [Real.toNNReal_coe] using he)
  refine ⟨hp, hG, chiReal_pos hβr, susceptibility_lt_top hβ, hHfin, hKfin, hdf, hdfEq, ?_⟩
  exact logistic_rayleigh hp (phi_bounds hL₁ hβ θ).2.1 hG
    (by linarith only [hd₀]) (Auxiliary616.re_Jhat_le_one hL₁ θ) hr

end Z6
