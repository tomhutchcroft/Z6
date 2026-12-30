module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.EntryDeletionSpectrumBounds
import Z6.Assembly.EntryWalkInitialBounds
import Z6.Assembly.EntryFourierVarianceDampingOde
import Z6.Assembly.MarkResidualAndKernelIdentities
import Z6.Proofs.EntryFourierVarianceDampingOdeAux
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.EntryWalkInitialScalarLimits
import Z6.Foundations.Rerooting
import Z6.Model.CriticalFinite
import Z6.Proofs.EntrySecondAttachmentRowNorm
import Z6.Proofs.EntrySecondAttachmentSquaredLoss
import Z6.Proofs.EntrySecondAttachmentKernelBound
import Z6.Proofs.EntrySecondAttachmentVolumeBound
import Z6.Proofs.EntrySecondAttachmentVarianceOde

/-!
# Second attachment damping: initial value and integration

The initial value of the second attachment variance comes from the deletion spectrum and the walk
bounds at the entry intensity. The damping bound integrates the differential inequality against
the Fourier damping bound at zero frequency, where the mark variance is the first variance.
-/

public section

open MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2128

/-- Integrating `f' + c f ≤ P e^(-k (t - t a)) + F` in the clock `t` when `c < k`. -/
theorem gronwall {a b c k P F : ℝ} (f t : ℝ → ℝ) (ha : 0 ≤ a) (hab : a ≤ b)
    (hc : 0 < c) (hk : c < k) (hP : 0 ≤ P) (hF : 0 ≤ F)
    (h : ∀ x ∈ Icc a b, DifferentiableWithinAt ℝ f (Ici 0) x ∧
      DifferentiableWithinAt ℝ t (Ici 0) x ∧ 0 < derivWithin t (Ici 0) x ∧
      derivWithin f (Ici 0) x / derivWithin t (Ici 0) x + c * f x ≤
        P * Real.exp (-k * (t x - t a)) + F) :
    f b ≤ Real.exp (-c * (t b - t a)) * (f a + P / (k - c)) + F / c := by
  have hkc : 0 < k - c := sub_pos.mpr hk
  let E1 x := Real.exp (c * (t x - t a))
  let E2 x := Real.exp (-(k - c) * (t x - t a))
  let W x := E1 x * (f x - F / c) + P / (k - c) * E2 x
  let v x := E1 x * (c * derivWithin t (Ici 0) x * f x - derivWithin t (Ici 0) x * F +
      derivWithin f (Ici 0) x) - P * E2 x * derivWithin t (Ici 0) x
  have hd (x) (hx : x ∈ Icc a b) : HasDerivWithinAt W (v x) (Icc a b) x := by
    obtain ⟨hf, ht, _⟩ := h x hx
    refine HasDerivWithinAt.mono (t := Ici (0 : ℝ)) ?_ (fun _ hy => ha.trans hy.1)
    have h1 := ((ht.hasDerivWithinAt.sub_const (t a)).const_mul c).exp
    have h2 := ((ht.hasDerivWithinAt.sub_const (t a)).const_mul (-(k - c))).exp
    refine ((h1.mul (hf.hasDerivWithinAt.sub_const (F / c))).add (h2.const_mul (P / (k - c)))).congr_deriv ?_
    simp only [v, E1, E2]
    field_simp
    ring
  have hw (x) (hx : x ∈ Icc a b) : v x ≤ 0 := by
    obtain ⟨_, _, ht, hle⟩ := h x hx
    have hf' : derivWithin f (Ici 0) x ≤ derivWithin t (Ici 0) x *
        (P * Real.exp (-k * (t x - t a)) + F - c * f x) := by
      rw [← div_le_iff₀' ht]
      linarith
    have he : E1 x * Real.exp (-k * (t x - t a)) = E2 x := by
      simp only [E1, E2, ← Real.exp_add]
      ring_nf
    have hE := (Real.exp_pos (c * (t x - t a))).le
    have := mul_le_mul_of_nonneg_left hf' hE
    simp only [v]
    have hprod : E1 x * (derivWithin t (Ici 0) x *
        (P * Real.exp (-k * (t x - t a)) + F - c * f x)) =
        P * (E1 x * Real.exp (-k * (t x - t a))) * derivWithin t (Ici 0) x +
          E1 x * (derivWithin t (Ici 0) x * F - c * derivWithin t (Ici 0) x * f x) := by ring
    rw [he] at hprod
    nlinarith [this, hprod]
  have hanti := antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc a b)
    (fun x hx => (hd x hx).continuousWithinAt)
    (fun x hx => (hd x (interior_subset hx)).mono interior_subset)
    (fun x hx => hw x (interior_subset hx))
  have hW := hanti (left_mem_Icc.mpr hab) (right_mem_Icc.mpr hab) hab
  simp only [W, E1, E2, sub_self, mul_zero, Real.exp_zero, one_mul, mul_one] at hW
  have hE2 := (Real.exp_pos (-(k - c) * (t b - t a))).le
  have hq : 0 ≤ P / (k - c) * Real.exp (-(k - c) * (t b - t a)) := by positivity
  have hE1 := Real.exp_pos (c * (t b - t a))
  have hinv : Real.exp (-c * (t b - t a)) * Real.exp (c * (t b - t a)) = 1 := by
    rw [← Real.exp_add]; ring_nf; exact Real.exp_zero
  have hF' : 0 ≤ F / c := div_nonneg hF hc.le
  have hm : Real.exp (c * (t b - t a)) * (f b - F / c) ≤ f a + P / (k - c) := by linarith
  have hEn := (Real.exp_pos (-c * (t b - t a))).le
  have := mul_le_mul_of_nonneg_left hm hEn
  rw [← mul_assoc, hinv, one_mul] at this
  linarith

theorem window {L : ℕ} (hL : 1 ≤ L) {a b : ℝ≥0}
    (ha : (a : ℝ≥0∞) < criticalIntensity L) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (ht : flowTime L a ≤ flowTime L b) :
    (a : ℝ) ≤ b ∧ ∀ x ∈ Icc (a : ℝ) b, ENNReal.ofReal x < criticalIntensity L ∧
      flowTime L a ≤ flowTime L x ∧ flowTime L x ≤ flowTime L b := by
  have hf := (criticalIntensity_lt_top L hL).ne
  have hma := (Auxiliary745.mem_iff hf (x := a)).mpr ⟨a.coe_nonneg, by simpa using ha⟩
  have hmb := (Auxiliary745.mem_iff hf (x := b)).mpr ⟨b.coe_nonneg, by simpa using hb⟩
  have hs := (Auxiliary745.flowTime_strictMonoOn hL).1
  refine ⟨(hs.le_iff_le hma hmb).mp ht, fun x hx => ?_⟩
  have hmx : x ∈ Ico 0 (criticalIntensity L).toReal :=
    ⟨hma.1.trans hx.1, hx.2.trans_lt hmb.2⟩
  exact ⟨((Auxiliary745.mem_iff hf).mp hmx).2, hs.monotoneOn hma hmx hx.1, hs.monotoneOn hmx hmb hx.2⟩

theorem initial {L : ℕ} (hL : 1 ≤ L) {a : ℝ≥0} (ha : (a : ℝ≥0∞) < criticalIntensity L)
    (he : (a : ℝ) = 1 - entryJ L ^ (1 / 100 : ℝ))
    {W S : ℝ} (hw : 1 ≤ W) (hs : 0 < S)
    {u v A E : ℝ≥0∞}
    (h3 : u ≤ ENNReal.ofReal (W * entryJ L * (1 + Real.log ((1 - (a : ℝ))⁻¹))))
    (h4 : v ≤ ENNReal.ofReal (W * entryJ L * chiReal L a))
    (h : E + A ≤ ENNReal.ofReal (S * (u + 2 * (v / susceptibility L a)).toReal ^ 2)) :
    A ≤ ENNReal.ofReal (S * (3 * W) ^ 2 * entryJ L ^ 2 * entryR L ^ 2) := by
  have hj := entryJ_pos hL
  have hw' : 0 < W := by linarith
  have hl : 0 ≤ Real.log (entryJ L)⁻¹ :=
    Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hj, (Auxiliary521.entryJ_lt_one hL).le⟩)
  rw [he, sub_sub_cancel, Real.log_inv, Real.log_rpow hj] at h3
  rw [Real.log_inv] at hl
  have hx : 0 ≤ 1 + -(1 / 100 * Real.log (entryJ L)) := by linarith
  have hu := Auxiliary1048.error_bound ha (mul_nonneg (mul_pos hw' hj).le hx) (mul_pos hw' hj).le h3 h4
  have hu' := hu.trans (show _ ≤ 3 * W * entryJ L * entryR L by
    rw [entryR, Real.log_inv]
    linarith only [mul_nonneg (mul_pos hw' hj).le hl])
  refine (le_add_self.trans h).trans (ENNReal.ofReal_le_ofReal ?_)
  calc
    _ ≤ S * (3 * W * entryJ L * entryR L) ^ 2 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ENNReal.toReal_nonneg hu' 2) hs.le
    _ = S * (3 * W) ^ 2 * entryJ L ^ 2 * entryR L ^ 2 := by ring

theorem one_le_entryR {L : ℕ} (hL : 1 ≤ L) : 1 ≤ entryR L := by
  have hj := entryJ_pos hL
  have hl : 0 ≤ Real.log (entryJ L)⁻¹ :=
    Real.log_nonneg (one_le_inv_iff₀.mpr ⟨hj, (Auxiliary521.entryJ_lt_one hL).le⟩)
  rw [entryR]
  linarith

/-- The final arithmetic of the integrated bound. -/
theorem final_arith {X E Y4 Y2 e0 P' F' a b Q Cf : ℝ}
    (hE : 0 ≤ E) (hY4 : 0 ≤ Y4) (hY2 : 0 ≤ Y2)
    (hle : X ≤ E * (e0 + P') + F') (he0 : e0 ≤ a * Y4) (hP' : P' ≤ b * Y4)
    (hF' : F' ≤ Q * Y2) (hab : a + b ≤ Cf) (hQ : Q ≤ Cf) :
    X ≤ Cf * E * Y4 + Cf * Y2 := by
  have h1 := mul_le_mul_of_nonneg_left (add_le_add he0 hP') hE
  have h2 := mul_le_mul_of_nonneg_right hab (mul_nonneg hE hY4)
  have h3 := mul_le_mul_of_nonneg_right hQ hY2
  nlinarith [h1, h2, h3]

/-- The clock `t = log χ` is differentiable on the carrier with derivative `G χ`. -/
theorem flowTime_diff {L : ℕ} (hL : 1 ≤ L) {x : ℝ} (hx0 : 0 ≤ x)
    (hx : ENNReal.ofReal x < criticalIntensity L) :
    DifferentiableWithinAt ℝ (flowTime L) (Ici 0) x ∧
      derivWithin (flowTime L) (Ici 0) x = flowG L x * chiReal L x := by
  obtain ⟨_, hd⟩ := Auxiliary745.chi_deriv hL hx0 hx
  exact ⟨(hd.log (chiReal_pos hx).ne').differentiableWithinAt, derivWithin_flowTime hx0 hx⟩

/-- Each hypothesis is one estimate of the proof in the paper. -/
theorem assembly
    (h_row : ∀ (c₀ C₀ : ℝ), 0 < c₀ → 0 < C₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K3 := fun β =>
          let τ := twoPoint L β
          J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
        let K4 := fun β =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        te ≤ T →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
          c₀ ≤ flowG L β ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
          (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
          |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
          (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let m₂ := volumeMoment L β 2
          let row := finLift fun A : Finset Site =>
            (∫⁻ ω, ∑' B : clustersOff A ω, mergeRate L A B *
              finLift (fun C =>
                ENNReal.ofReal (contactLossNum L β 2 A C) +
                2 * ENNReal.ofReal (contactLossNum L β 2 C A) +
                2 * (C.card : ℝ≥0∞) * ENNReal.ofReal (contactLossNum L β 1 C A)) B
              ∂percolationMeasure L β) / A.card
          (volumeBiased L β (fun A => row A ^ 2)) ^ (1 / 2 : ℝ) ≤
            ENNReal.ofReal (C * entryJ L * chiReal L β * m₂.toReal))
    (h_squared : ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      let Site := Fin 6 → ℤ
      let J := fun z => ENNReal.ofReal (interaction L z)
      let χ := susceptibility L β
      let m₂ := volumeMoment L β 2
      let τ := twoPoint L β
      let τ2 := τ ⋆ᵣ₊ τ
      let K2 := J ⋆ᵣ₊ τ2
      let k₂ := fun z => 2 * (m₂ * (J ⋆ᵣ₊ τ) z + χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) z)
      let squaredLoss := (1 / 2 : ℝ≥0∞) * rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
          finLift (fun A' => finLift (fun B' =>
            ENNReal.ofReal (contactLossNum L β 2 A' B' + contactLossNum L β 2 B' A') ^ 2) B) A)
      squaredLoss ≤ 2 * (∑' z, K2 z * (k₂ ⋆ᵣ₊ τ2) z ^ 2))
    (h_kernel : ∀ (c₀ C₀ : ℝ), 0 < c₀ → 0 < C₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K3 := fun β =>
          let τ := twoPoint L β
          J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
        let K4 := fun β =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        te ≤ T →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
          c₀ ≤ flowG L β ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
          (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
          |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
          (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          let χ := susceptibility L β
          let m₂ := volumeMoment L β 2
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          let K2 := J ⋆ᵣ₊ τ2
          let k₂ := fun z => 2 * (m₂ * (J ⋆ᵣ₊ τ) z + χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) z)
          2 * (∑' z, K2 z * (k₂ ⋆ᵣ₊ τ2) z ^ 2) ≤
            ENNReal.ofReal (C * entryJ L ^ 2 * chiReal L β ^ 2 * m₂.toReal ^ 2))
    (h_volume : ∀ (c₀ C₀ : ℝ), 0 < c₀ → 0 < C₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K3 := fun β =>
          let τ := twoPoint L β
          J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
        let K4 := fun β =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        te ≤ T →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
          c₀ ≤ flowG L β ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
          (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
          |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
          (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          let Y := fun A : Set (Fin 6 → ℤ) => normalizedVolume L β A
          let n₁ := finLift fun A => attachRate L β 1 A - 1
          volumeBiased L β (fun A => ENNReal.ofReal (Y A ^ 2 * n₁ A ^ 2)) ≤
            ENNReal.ofReal (C * entryR L ^ 2) * eta1 L β + ENNReal.ofReal (C * entryJ L ^ 2))
    (h_ode : ∀ (c₀ C₀ : ℝ), 0 < c₀ → 0 < C₀ →
      ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K3 := fun β =>
          let τ := twoPoint L β
          J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
        let K4 := fun β =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        te ≤ T →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
          c₀ ≤ flowG L β ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
          (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
          |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
          (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          let e := fun b : ℝ => (eta2 L b.toNNReal).toReal
          DifferentiableWithinAt ℝ e (Set.Ici 0) β ∧
          timeDeriv L e β + c * e β ≤ C * (entryR L ^ 2 * (eta1 L β).toReal + entryJ L ^ 2))
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K3 := fun β =>
        let τ := twoPoint L β
        J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
      let K4 := fun β =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      te ≤ T →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
        c₀ ≤ flowG L β ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
        (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
        99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
        |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
        (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
      eta2 L βe ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let χ := susceptibility L β
        let m₂ := volumeMoment L β 2
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let K2 := J ⋆ᵣ₊ τ2
        let k₂ := fun z => 2 * (m₂ * (J ⋆ᵣ₊ τ) z + χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) z)
        let row := finLift fun A : Finset Site =>
          (∫⁻ ω, ∑' B : clustersOff A ω, mergeRate L A B *
            finLift (fun C =>
              ENNReal.ofReal (contactLossNum L β 2 A C) +
              2 * ENNReal.ofReal (contactLossNum L β 2 C A) +
              2 * (C.card : ℝ≥0∞) * ENNReal.ofReal (contactLossNum L β 1 C A)) B
            ∂percolationMeasure L β) / A.card
        let squaredLoss := (1 / 2 : ℝ≥0∞) * rootBracket L β (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
            finLift (fun A' => finLift (fun B' =>
              ENNReal.ofReal (contactLossNum L β 2 A' B' + contactLossNum L β 2 B' A') ^ 2) B) A)
        let Y := fun A : Set Site => normalizedVolume L β A
        let n₁ := finLift fun A => attachRate L β 1 A - 1
        let e := fun b : ℝ => (eta2 L b.toNNReal).toReal
        (volumeBiased L β (fun A => row A ^ 2)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C * entryJ L * chiReal L β * m₂.toReal) ∧
        squaredLoss ≤ 2 * (∑' z, K2 z * (k₂ ⋆ᵣ₊ τ2) z ^ 2) ∧
        2 * (∑' z, K2 z * (k₂ ⋆ᵣ₊ τ2) z ^ 2) ≤
          ENNReal.ofReal (C * entryJ L ^ 2 * chiReal L β ^ 2 * m₂.toReal ^ 2) ∧
        volumeBiased L β (fun A => ENNReal.ofReal (Y A ^ 2 * n₁ A ^ 2)) ≤
          ENNReal.ofReal (C * entryR L ^ 2) * eta1 L β + ENNReal.ofReal (C * entryJ L ^ 2) ∧
        m₂ < ⊤ ∧ eta1 L β < ⊤ ∧
        DifferentiableWithinAt ℝ e (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        timeDeriv L e β + c * e β ≤ C * (entryR L ^ 2 * (eta1 L β).toReal + entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal
          (C * Real.exp (-c * (flowTime L β - te)) * entryJ L ^ 2 * entryR L ^ 4 +
          C * entryJ L ^ 2 * entryR L ^ 2) := by
  obtain ⟨S, hS, spec⟩ := entry_deletion_spectrum_bounds
  obtain ⟨W, hW, walk⟩ := entry_walk_initial_bounds
  obtain ⟨cA, CA, hcA, hCA, LA, _, hA⟩ := entry_fourier_variance_damping_ode c₀ C₀ hc₀ hC₀
  obtain ⟨Cr, hCr, Lr, hr⟩ := h_row c₀ C₀ hc₀ hC₀
  obtain ⟨Ck, hCk, Lk, hk⟩ := h_kernel c₀ C₀ hc₀ hC₀
  obtain ⟨Cz, hCz, Lz, hz⟩ := h_volume c₀ C₀ hc₀ hC₀
  obtain ⟨cO, D, hcO, hD, LO, ho⟩ := h_ode c₀ C₀ hc₀ hC₀
  obtain ⟨C0, hC0def⟩ : ∃ x : ℝ, x = S * (3 * W) ^ 2 := ⟨_, rfl⟩
  have hC0 : 0 < C0 := by rw [hC0def]; positivity
  obtain ⟨c, hcdef⟩ : ∃ x : ℝ, x = min cO (cA / 2) := ⟨_, rfl⟩
  have hc : 0 < c := hcdef ▸ lt_min hcO (by positivity)
  have hcO' : c ≤ cO := hcdef ▸ min_le_left _ _
  have hc2 : c ≤ cA / 2 := hcdef ▸ min_le_right _ _
  obtain ⟨Cf, hCfdef⟩ : ∃ x : ℝ, x = C0 + Cr + Ck + Cz + D + 2 * D * CA / cA + D * (CA + 1) / c :=
    ⟨_, rfl⟩
  have hq1 : 0 ≤ 2 * D * CA / cA := by positivity
  have hq2 : 0 ≤ D * (CA + 1) / c := by positivity
  have hCf : 0 < Cf := by rw [hCfdef]; positivity
  refine ⟨c, Cf, hc, hCf, max 1 (max LA (max Lr (max Lk (max Lz LO)))), le_max_left _ _, ?_⟩
  intro L hL T βe te J K3 K4 heT hist win
  simp only [max_le_iff] at hL
  obtain ⟨hL1, hLA, hLr, hLk, hLz, hLO⟩ := hL
  have hj0 := entryJ_pos hL1
  have hR1 := one_le_entryR hL1
  have hj1 := Real.rpow_lt_one hj0.le (Auxiliary521.entryJ_lt_one hL1)
    (by norm_num : (0 : ℝ) < 1 / 100)
  have he : (βe : ℝ) = 1 - entryJ L ^ (1 / 100 : ℝ) :=
    Real.coe_toNNReal _ (sub_nonneg.mpr hj1.le)
  have he0 : 0 < (βe : ℝ) := he.symm ▸ sub_pos.mpr hj1
  obtain ⟨heβ, _, _, _, _, _, _, _, _, _, h3e, h4e, _⟩ := walk L hL1 βe le_rfl
  have hinit : eta2 L βe ≤ ENNReal.ofReal (C0 * entryJ L ^ 2 * entryR L ^ 2) := by
    obtain ⟨hg, hv, _⟩ := win βe heβ le_rfl heT
    have hi := ((spec L hL1 βe heβ).2.2.2.2 0).2.2.2.2.2.2
    have h := initial hL1 heβ he hW hS h3e h4e (hi (by linarith only [hg]) (by linarith only [hv]))
    rwa [← hC0def] at h
  have hCf0 : C0 ≤ Cf := by
    linarith only [hCfdef, hCr, hCk, hCz, hD, hq1, hq2]
  refine ⟨hinit.trans (ENNReal.ofReal_le_ofReal ?_), fun β hβ hlo hhi => ?_⟩
  · gcongr
  intro Site χ m₂ τ τ2 K2 k₂ row squaredLoss Y n₁ e
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  obtain ⟨hab, hw⟩ := window hL1 heβ hβ hlo
  have hχ : 0 ≤ chiReal L β := (chiReal_pos hb).le
  have hspec := spec L hL1 β hβ
  have hη1 : eta1 L β < ⊤ := by
    rw [← (mark_residual_and_kernel_identities hL1 hβ 0).2.2.1]
    exact (hspec.2.2.2.2 0).2.1
  obtain ⟨hdiffe, hode⟩ := ho L hLO T heT hist win β hβ hlo hhi
  have hCrf : Cr ≤ Cf := by linarith only [hCfdef, hC0, hCk, hCz, hD, hq1, hq2]
  have hCkf : Ck ≤ Cf := by linarith only [hCfdef, hC0, hCr, hCz, hD, hq1, hq2]
  have hCzf : Cz ≤ Cf := by linarith only [hCfdef, hC0, hCr, hCk, hD, hq1, hq2]
  have hDf : D ≤ Cf := by linarith only [hCfdef, hC0, hCr, hCk, hCz, hq1, hq2]
  have hm : 0 ≤ m₂.toReal := ENNReal.toReal_nonneg
  refine ⟨(hr L hLr T heT hist win β hβ hlo hhi).trans (ENNReal.ofReal_le_ofReal ?_),
    h_squared L hL1 β hβ,
    (hk L hLk T heT hist win β hβ hlo hhi).trans (ENNReal.ofReal_le_ofReal ?_),
    (hz L hLz T heT hist win β hβ hlo hhi).trans (add_le_add
      (mul_le_mul_left (ENNReal.ofReal_le_ofReal ?_) _) (ENNReal.ofReal_le_ofReal ?_)),
    volumeMoment_lt_top hβ 2, hη1, hdiffe, (flowTime_diff hL1 β.coe_nonneg hb).1, ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCrf hj0.le) hχ) hm
  · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hCkf (sq_nonneg _)) (sq_nonneg _)) (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right hCzf (sq_nonneg _)
  · exact mul_le_mul_of_nonneg_right hCzf (sq_nonneg _)
  · have hX : 0 ≤ entryR L ^ 2 * (eta1 L β).toReal + entryJ L ^ 2 := by positivity
    have h1 : c * e β ≤ cO * e β :=
      mul_le_mul_of_nonneg_right hcO' ENNReal.toReal_nonneg
    have h2 := mul_le_mul_of_nonneg_right hDf hX
    linarith
  · have hkc : c < cA := hc2.trans_lt (by linarith)
    obtain ⟨P, hPdef⟩ : ∃ x : ℝ, x = D * CA * entryJ L ^ 2 * entryR L ^ 4 := ⟨_, rfl⟩
    obtain ⟨F, hFdef⟩ : ∃ x : ℝ, x = D * (CA * entryR L ^ 2 * entryJ L ^ 2 + entryJ L ^ 2) :=
      ⟨_, rfl⟩
    have hP : 0 ≤ P := by rw [hPdef]; positivity
    have hF : 0 ≤ F := by rw [hFdef]; positivity
    have hstep : ∀ x ∈ Icc (βe : ℝ) β, DifferentiableWithinAt ℝ e (Ici 0) x ∧
        DifferentiableWithinAt ℝ (flowTime L) (Ici 0) x ∧
        0 < derivWithin (flowTime L) (Ici 0) x ∧
        derivWithin e (Ici 0) x / derivWithin (flowTime L) (Ici 0) x + c * e x ≤
          P * Real.exp (-cA * (flowTime L x - flowTime L βe)) + F := by
      intro x hx
      obtain ⟨hxβ, hxl, hxh⟩ := hw x hx
      have hx0 : 0 ≤ x := he0.le.trans hx.1
      have hxn : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx0
      have hxβ' : (x.toNNReal : ℝ≥0∞) < criticalIntensity L := hxβ
      have hlo' : te ≤ flowTime L x.toNNReal := by rw [hxn]; exact hxl
      have hhi' : flowTime L x.toNNReal ≤ T := by rw [hxn]; exact hxh.trans hhi
      obtain ⟨hd, hineq⟩ := ho L hLO T heT hist win x.toNNReal hxβ' hlo' hhi'
      have hm := ((hA L hLA T heT hist win).2 x.toNNReal hxβ' hlo' hhi' 0).2.2.2
      rw [(mark_residual_and_kernel_identities hL1 hxβ' 0).2.2.1] at hm
      have hη := ENNReal.toReal_le_of_le_ofReal (by positivity) hm
      have hG := (win x.toNNReal hxβ' hlo' hhi').1
      rw [hxn] at hd hineq hη hG
      obtain ⟨hdt, hdt'⟩ := flowTime_diff hL1 hx0 hxβ
      refine ⟨hd, hdt, by rw [hdt']; exact mul_pos (by linarith) (chiReal_pos hxβ), ?_⟩
      have h1 : c * e x ≤ cO * e x :=
        mul_le_mul_of_nonneg_right hcO' ENNReal.toReal_nonneg
      have h2 : D * (entryR L ^ 2 * (eta1 L x.toNNReal).toReal + entryJ L ^ 2) ≤
          D * (entryR L ^ 2 * (CA * Real.exp (-cA * (flowTime L x - te)) * entryJ L ^ 2 *
            entryR L ^ 2 + CA * entryJ L ^ 2) + entryJ L ^ 2) := by gcongr
      have h3 : D * (entryR L ^ 2 * (CA * Real.exp (-cA * (flowTime L x - te)) * entryJ L ^ 2 *
            entryR L ^ 2 + CA * entryJ L ^ 2) + entryJ L ^ 2) =
          P * Real.exp (-cA * (flowTime L x - flowTime L βe)) + F := by
        rw [hPdef, hFdef]
        show _ = _ * Real.exp (-cA * (flowTime L x - te)) + _
        ring
      unfold timeDeriv at hineq
      linarith
    have hgr := gronwall e (flowTime L) he0.le hab hc hkc hP hF hstep
    have heq : e β = (eta2 L β).toReal := by simp only [e, Real.toNNReal_coe]
    have heq0 : e βe = (eta2 L βe).toReal := by simp only [e, Real.toNNReal_coe]
    rw [heq, heq0] at hgr
    rw [← ENNReal.ofReal_toReal hspec.2.2.1.ne]
    refine ENNReal.ofReal_le_ofReal ?_
    have hR2 : entryR L ^ 2 ≤ entryR L ^ 4 := pow_le_pow_right₀ hR1 (by norm_num)
    have hY : 0 ≤ entryJ L ^ 2 * entryR L ^ 2 := by positivity
    have he0' : (eta2 L βe).toReal ≤ C0 * (entryJ L ^ 2 * entryR L ^ 4) := by
      refine (ENNReal.toReal_le_of_le_ofReal (by positivity) hinit).trans ?_
      rw [mul_assoc]
      gcongr
    have hP' : P / (cA - c) ≤ 2 * D * CA / cA * (entryJ L ^ 2 * entryR L ^ 4) := by
      calc P / (cA - c) ≤ P / (cA / 2) :=
            div_le_div_of_nonneg_left hP (by positivity) (by linarith)
        _ = _ := by rw [hPdef]; field_simp
    have hF' : F / c ≤ D * (CA + 1) / c * (entryJ L ^ 2 * entryR L ^ 2) := by
      rw [div_mul_eq_mul_div]
      refine div_le_div_of_nonneg_right ?_ hc.le
      have : entryJ L ^ 2 ≤ entryJ L ^ 2 * entryR L ^ 2 :=
        le_mul_of_one_le_right (sq_nonneg _) (one_le_pow₀ hR1)
      calc F = D * CA * (entryJ L ^ 2 * entryR L ^ 2) + D * entryJ L ^ 2 := by
            rw [hFdef]; ring
        _ ≤ D * CA * (entryJ L ^ 2 * entryR L ^ 2) + D * (entryJ L ^ 2 * entryR L ^ 2) := by
            gcongr
        _ = D * (CA + 1) * (entryJ L ^ 2 * entryR L ^ 2) := by ring
    refine (final_arith (Real.exp_pos _).le (by positivity) hY hgr he0' hP' hF'
      (show C0 + 2 * D * CA / cA ≤ Cf by
        linarith only [hCfdef, hC0, hCr, hCk, hCz, hD, hq2])
      (show D * (CA + 1) / c ≤ Cf by
        linarith only [hCfdef, hC0, hCr, hCk, hCz, hD, hq1])).trans_eq (by ring)

end Auxiliary2128

set_option linter.unusedVariables false in
/-- Conditional form of `entry_second_attachment_damping_ode`. -/
theorem entry_second_attachment_damping_ode_of_inputs
    (h_second_attachment_variance_evolution : ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0),
      (β : ℝ≥0∞) < criticalIntensity L →
      let Site := Fin 6 → ℤ
      let n₁ := finLift (fun A => attachRate L β 1 A - 1)
      let n₂ := finLift (centredD2 L β)
      let Tn₂ := fun A => (contactOperator L β (fun C => (n₂ C : ℂ)) A).re
      let Z := normalizedVolume L β
      let eta := fun b : ℝ => (eta2 L b.toNNReal).toReal
      let E := fun (f : Set Site → Set Site → ℝ≥0∞) =>
        rootBracket L β (fun ω A =>
          ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
      let ℓ := fun m (A C : Finset Site) =>
        ∑' x, ENNReal.ofReal (attachWeight L A x) * (offMoment L β A m x - offMoment L β (A ∪ C) m x)
      let loss := fun m A C => finLift (fun A' => finLift (fun C' =>
        ℓ m A' C' / ENNReal.ofReal (flowG L β * (volumeMoment L β m).toReal * A'.card)) C) A
      let near := E (fun A C => ENNReal.ofReal (Z C * |n₂ A|) *
        (mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β)))
      let far := E (fun A C => ENNReal.ofReal |n₂ C| * loss 2 A C)
      let far₁ := E (fun A C => ENNReal.ofReal (Z A * |n₂ C|) * loss 1 A C)
      let sq := E (fun A C => ((A.encard : ℝ≥0∞) / (C.encard : ℝ≥0∞)) * loss 2 A C ^ 2)
      let cross₁ := fun A => n₂ A * n₁ A
      let quad := fun A => n₂ A * Tn₂ A
      let cross₂ := fun A => Tn₂ A * (Z A * n₁ A)
      ContDiffOn ℝ 1 eta {b : ℝ | 0 ≤ b ∧ ENNReal.ofReal b < criticalIntensity L} ∧
      eta2 L β < ⊤ ∧ near < ⊤ ∧ far < ⊤ ∧ far₁ < ⊤ ∧ sq < ⊤ ∧
      (∀ f ∈ ({cross₁, quad, cross₂} : Set (Set Site → ℝ)),
        Integrable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal * f (cluster ω 0))
          (percolationMeasure L β)) ∧
      timeDeriv L eta β + (3 + 2 * gRate L β + 2 * vRate L β) * eta β ≤
        2 * (1 + vRate L β / 3) * volumeBiasedReal L β cross₁ +
          3 * volumeBiasedReal L β quad + 4 * volumeBiasedReal L β cross₂ +
          2 * near.toReal + 4 * far.toReal + 4 * far₁.toReal + 2 * sq.toReal
      )
    (c₀ C₀ : ℝ) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
      let te := flowTime L βe
      let J := fun z => ENNReal.ofReal (interaction L z)
      let K3 := fun β =>
        let τ := twoPoint L β
        J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
      let K4 := fun β =>
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
      te ≤ T →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
        c₀ ≤ flowG L β ∧
        Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
        twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
        (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
        99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
        |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
        (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
      eta2 L βe ≤ ENNReal.ofReal (C * entryJ L ^ 2 * entryR L ^ 2) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let χ := susceptibility L β
        let m₂ := volumeMoment L β 2
        let τ := twoPoint L β
        let τ2 := τ ⋆ᵣ₊ τ
        let K2 := J ⋆ᵣ₊ τ2
        let k₂ := fun z => 2 * (m₂ * (J ⋆ᵣ₊ τ) z + χ * (J ⋆ᵣ₊ volumeMarkedTwoPoint L β) z)
        let row := finLift fun A : Finset Site =>
          (∫⁻ ω, ∑' B : clustersOff A ω, mergeRate L A B *
            finLift (fun C =>
              ENNReal.ofReal (contactLossNum L β 2 A C) +
              2 * ENNReal.ofReal (contactLossNum L β 2 C A) +
              2 * (C.card : ℝ≥0∞) * ENNReal.ofReal (contactLossNum L β 1 C A)) B
            ∂percolationMeasure L β) / A.card
        let squaredLoss := (1 / 2 : ℝ≥0∞) * rootBracket L β (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A}, mergeRate L A B *
            finLift (fun A' => finLift (fun B' =>
              ENNReal.ofReal (contactLossNum L β 2 A' B' + contactLossNum L β 2 B' A') ^ 2) B) A)
        let Y := fun A : Set Site => normalizedVolume L β A
        let n₁ := finLift fun A => attachRate L β 1 A - 1
        let e := fun b : ℝ => (eta2 L b.toNNReal).toReal
        (volumeBiased L β (fun A => row A ^ 2)) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (C * entryJ L * chiReal L β * m₂.toReal) ∧
        squaredLoss ≤ 2 * (∑' z, K2 z * (k₂ ⋆ᵣ₊ τ2) z ^ 2) ∧
        2 * (∑' z, K2 z * (k₂ ⋆ᵣ₊ τ2) z ^ 2) ≤
          ENNReal.ofReal (C * entryJ L ^ 2 * chiReal L β ^ 2 * m₂.toReal ^ 2) ∧
        volumeBiased L β (fun A => ENNReal.ofReal (Y A ^ 2 * n₁ A ^ 2)) ≤
          ENNReal.ofReal (C * entryR L ^ 2) * eta1 L β + ENNReal.ofReal (C * entryJ L ^ 2) ∧
        m₂ < ⊤ ∧ eta1 L β < ⊤ ∧
        DifferentiableWithinAt ℝ e (Set.Ici 0) β ∧
        DifferentiableWithinAt ℝ (flowTime L) (Set.Ici 0) β ∧
        timeDeriv L e β + c * e β ≤ C * (entryR L ^ 2 * (eta1 L β).toReal + entryJ L ^ 2) ∧
        eta2 L β ≤ ENNReal.ofReal
          (C * Real.exp (-c * (flowTime L β - te)) * entryJ L ^ 2 * entryR L ^ 4 +
          C * entryJ L ^ 2 * entryR L ^ 2) := by
  have hevo := fun L hL β hβ => h_second_attachment_variance_evolution L hL β hβ
  exact Z6.Auxiliary2128.assembly Z6.EntrySecondAttachmentSplit.row_bound
    Z6.EntrySecondAttachmentSplit.squared_bound Z6.EntrySecondAttachmentSplit.kernel_bound
    Z6.EntrySecondAttachmentSplit.volume_bound
    (Z6.EntrySecondAttachmentSplit.ode_of_inputs hevo
      Z6.EntrySecondAttachmentSplit.row_bound Z6.EntrySecondAttachmentSplit.squared_bound
      Z6.EntrySecondAttachmentSplit.kernel_bound Z6.EntrySecondAttachmentSplit.volume_bound)
    c₀ C₀ hc₀ hC₀

end Z6

end
