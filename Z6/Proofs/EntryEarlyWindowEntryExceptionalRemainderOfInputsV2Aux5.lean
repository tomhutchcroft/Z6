module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux
public import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux8
public import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux9
import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux2
import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux4
import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux6
import Z6.Proofs.EntryEarlyWindowEntryExceptionalRemainderOfInputsV2Aux7
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux3
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux4
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux5
import Z6.Proofs.CommonBoundaryBulkArmNormsAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Concentration.FirstEdge
import Z6.Bridge.Law
import Z6.Bridge.Critical
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Model.CriticalFinite

/-!
# The early-window core of the entry and exceptional remainder

The crude bound `‖μ‖_(3/2) ≲ 1/j` of the bulk kernel at a lookback point, and the core: the entry
kernel norms, the exceptional error and the rows of the three-arm test at one scale of the early
window, from the facts available at that scale. The bulk arms are bounded through the dyadic
source blocks of the row-height input, at the price of a factor `log(1/j)` per arm.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2630

/-- The weak-norm interpolation constants at the two gained exponents. -/
noncomputable def cW (ρ : ℝ) : ℝ := weakConst (1 - 2 * ρ)⁻¹ + weakConst (5 / 6 - ρ)⁻¹

/-- The constant of the `6/5` norm of the entry kernel. -/
noncomputable def cE (CX CLF : ℝ) : ℝ := 2 * CX + 4 * weakConst (5 / 6 : ℝ)⁻¹ * (5 + 8 * CLF)

/-- The constant of the gain. -/
noncomputable def cG (ρ CX CLF cSrc AU : ℝ) : ℝ :=
  2 * CX + 4 * cW ρ * (5 + 8 * CLF) + (1 + 2 * cSrc) + (1 + 2 * cSrc) * AU

/-- The constant of the rows (including the dyadic-block factor `(144 log(1/j))³`). -/
noncomputable def cRow (ε' ρ CX CLF Cp CT C₀ C₁ cSrc AU : ℝ) : ℝ :=
  144 ^ 3 * (64 / (3 * ε')) ^ 3 *
    (CT * (1 + 2 * Cp) * AU ^ 2 * (C₀ + C₁) * cG ρ CX CLF cSrc AU * (36 / ε') ^ 8)

/-- The constant of the target. -/
noncomputable def cFin (ε' ρ CX CLF Cp CT C₀ C₁ cSrc AU : ℝ) : ℝ :=
  6 + cE CX CLF + cSrc + 27 * cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc AU

theorem cW_nonneg {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 100) : 0 ≤ cW ρ :=
  add_nonneg (weakConst_nonneg ((one_lt_inv₀ (by linarith)).2 (by linarith))
      (by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith))
    (weakConst_nonneg ((one_lt_inv₀ (by linarith)).2 (by linarith))
      (by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith))

theorem cE_nonneg {CX CLF : ℝ} (hCX : 0 ≤ CX) (hCLF : 0 ≤ CLF) : 0 ≤ cE CX CLF := by
  have : 0 ≤ weakConst (5 / 6 : ℝ)⁻¹ := weakConst_nonneg (by norm_num) (by norm_num)
  unfold cE; positivity

theorem cG_nonneg {ρ CX CLF cSrc AU : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 100) (hCX : 0 ≤ CX)
    (hCLF : 0 ≤ CLF) (hcSrc : 0 ≤ cSrc) (hAU : 0 ≤ AU) : 0 ≤ cG ρ CX CLF cSrc AU := by
  have := cW_nonneg hρ0 hρ1
  unfold cG; positivity

theorem cRow_nonneg {ε' ρ CX CLF Cp CT C₀ C₁ cSrc AU : ℝ} (hε' : 0 < ε') (hρ0 : 0 < ρ)
    (hρ1 : ρ ≤ 1 / 100) (hCX : 0 ≤ CX) (hCLF : 0 ≤ CLF) (hCp : 0 ≤ Cp) (hCT : 0 ≤ CT)
    (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hcSrc : 0 ≤ cSrc) (hAU : 0 ≤ AU) :
    0 ≤ cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc AU := by
  have := cG_nonneg hρ0 hρ1 hCX hCLF hcSrc hAU
  unfold cRow; positivity

theorem rows_size {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) {ℓ : ℝ}
    (hℓd : ℓ = Real.log (1 / d)) (hℓ' : 1 ≤ ℓ) {ε' ρ P' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1)
    (hρ : ρ = ε' / 288) (hP' : ρ * P' = 30)
    {CX AU CLF Cp CT C₀ C₁ cSrc : ℝ} (hCX : 1 ≤ CX) (hAU : 2 ≤ AU) (hCLF : 0 ≤ CLF)
    (hCp : 0 ≤ Cp) (hCT : 0 ≤ CT) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hcSrc : 0 < cSrc)
    (arm arm' : Fin 3 → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞)
    {cκ : ℝ} (hcκ1 : 1 ≤ cκ) (hcκℓ : cκ ≤ 144 * ℓ)
    (harmκ : ∀ t A x y, arm t A x y = ENNReal.ofReal cκ * arm' t A x y)
    (e₀ : (Fin 6 → ℤ) → ℝ) (eT : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ)
    (he0 : ∀ x, 0 ≤ e₀ x) (he2 : ∀ x, e₀ x ≤ 2 * normalizedTwoPoint L β x)
    (heev : ∀ x, e₀ (-x) = e₀ x) (heT : ∀ A x y, 0 ≤ eT A x y)
    (harm0 : ∀ A x y, arm' 0 A x y ≤ ENNReal.ofReal (e₀ (y - x)))
    (harm1 : ∀ A x y, arm' 1 A x y ≤ ENNReal.ofReal (normalizedTwoPoint L β (y - x)))
    (harm2 : ∀ A x y, arm' 2 A x y ≤ ENNReal.ofReal (normalizedTwoPoint L β (y - x)))
    (harm2' : ∀ A x y, arm' 2 A x y ≤ ENNReal.ofReal (2 * eT A x y))
    (hgainE : ∀ x : ℝ, x < 1 → 25 ≤ 60 * (3 * x - 2) →
      scaledNorm L β (ENNReal.ofReal x⁻¹) e₀ ≤
        ENNReal.ofReal (2 * (CX * d ^ (24 : ℝ)) +
          weakConst x⁻¹ * 4 * d ^ (48 * (3 * x - 2)) *
            (1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ))))
    (h2eT : ∀ A a, scaledNorm L β 2 (fun w => 2 * eT A a w) ≤
      ENNReal.ofReal (2 * cSrc * d ^ P'))
    (hμU : scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ≤
      ENNReal.ofReal (AU / d / 2))
    (hφi : Integrable (fun θ => phi L β θ ^ (2 * (2 / 3 - ρ)⁻¹)) (nuMeasure L β))
    (hφ : (∫ θ, phi L β θ ^ (2 * (2 / 3 - ρ)⁻¹) ∂nuMeasure L β) ≤
      Cp * (1 + (Real.log (1 / d)) ^ 4))
    (htr : ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
          (ENNReal.ofReal 100) (rootedLaw L β) ≤
        ENNReal.ofReal (CT * chiReal L β ^ 2 / corrLength L β ^ 6) *
          (eLpNorm (phi L β) (ENNReal.ofReal (2 * (2 / 3 - ρ)⁻¹)) (nuMeasure L β)) ^ 2 *
            scaledNorm L β (ENNReal.ofReal (2 * (2 / 3 - ρ)⁻¹ / 2)) (fun x => (g x).toReal))
    (q₀ q₁ : (Fin 6 → ℤ) → ℝ)
    (hqx : ∀ x, 0 ≤ q₀ x ∧ 0 ≤ q₁ x ∧ markedKernel L β x = q₀ x + q₁ x)
    (hq3 : scaledNorm L β 3 q₀ ≤ ENNReal.ofReal (C₀ * d ^ (-(ε' / 2) / 8)))
    (hq2 : scaledNorm L β 2 q₁ ≤ ENNReal.ofReal (C₁ * d ^ (7 / 100 : ℝ)))
    (t i j : Fin 3) (htij : ¬(t = 1 ∧ i = 1 ∧ j = 1)) :
    (∫⁻ p, (sourceRowRate L β (arm t) (fun x => ENNReal.ofReal (corrLength L β ^ 6) *
        (∑' z, ENNReal.ofReal (interaction L z) * arm i ∅ 0 (x - z)) *
        ∑' z, (∑' w, ENNReal.ofReal (interaction L w) * arm j ∅ 0 (z - w)) *
          ENNReal.ofReal (markedKernel L β (x - z))) p.1 p.2) ^ (100 : ℕ) ∂rootedLaw L β) ^
        (1 / 100 : ℝ) ≤
      ENNReal.ofReal (cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc AU * d ^ (22 - ε')) := by
  have hd' := hd
  have hd1' := hd1
  have hξ' := hξ
  set ξ := corrLength L β with hξd
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 / 100 := by rw [hρ]; linarith
  have hP'0 : 0 ≤ P' := by
    by_contra h
    have : ρ * P' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ0.le (not_le.1 h).le
    linarith
  have hl4 : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ'
  have hcW0 : 0 ≤ cW ρ := cW_nonneg hρ0 hρ1
  have hcG0 : 0 ≤ cG ρ CX CLF cSrc AU := cG_nonneg hρ0 hρ1 (by linarith) hCLF hcSrc.le
    (by linarith)
  set κ : ℝ≥0∞ := ENNReal.ofReal cκ with hκd
  have hκtop : κ ≠ ⊤ := ENNReal.ofReal_ne_top
  obtain ⟨Ke, hKed⟩ : ∃ Ke : ℝ, Ke = 2 * cSrc * d ^ P' / ξ ^ (3 : ℝ) := ⟨_, rfl⟩
  have hdP' : 0 ≤ d ^ P' := Real.rpow_nonneg hd'.le _
  have hKe0 : 0 ≤ Ke := by rw [hKed]; positivity
  have hKl2 : ∀ A a, (∑' y, ENNReal.ofReal (2 * eT A a y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal Ke := fun A a => by
    rw [hKed]
    exact Auxiliary2525.l2_of_scaled hξ' (fun y => 2 * eT A a y)
      (fun y => mul_nonneg (by norm_num) (heT A a y)) (h2eT A a)
  have hKξ : Ke * ξ ^ 3 = 2 * cSrc * d ^ P' := by
    rw [hKed, ← Real.rpow_natCast, Nat.cast_ofNat, div_mul_cancel₀ _ (by positivity)]
  -- the gain `G`
  obtain ⟨G, hGd⟩ : ∃ G : ℝ, G = 2 * (CX * d ^ (24 : ℝ)) +
      cW ρ * 4 * d ^ (24 - 144 * ρ) * (1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ)) +
      (1 + 2 * cSrc) * d ^ (4 * ρ * P') + (2 * cSrc * d ^ P') ^ ρ * (AU / d) := ⟨_, rfl⟩
  have hT1 : 0 ≤ 2 * (CX * d ^ (24 : ℝ)) := by
    have : 0 ≤ CX := by linarith
    positivity
  have hT2 : 0 ≤ cW ρ * 4 * d ^ (24 - 144 * ρ) * (1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ)) := by
    positivity
  have hT3 : 0 ≤ (1 + 2 * cSrc) * d ^ (4 * ρ * P') := by positivity
  have hAU0 : 0 ≤ AU := by linarith
  have hT4 : 0 ≤ (2 * cSrc * d ^ P') ^ ρ * (AU / d) := by positivity
  have hG0 : 0 ≤ G := by rw [hGd]; positivity
  have hgain0 : ∀ x : ℝ, x = 1 - 2 * ρ ∨ x = 5 / 6 - ρ →
      scaledNorm L β (ENNReal.ofReal x⁻¹) e₀ ≤ ENNReal.ofReal G := by
    have key : ∀ x : ℝ, x < 1 → 25 ≤ 60 * (3 * x - 2) → weakConst x⁻¹ ≤ cW ρ →
        24 - 144 * ρ ≤ 48 * (3 * x - 2) → 0 ≤ weakConst x⁻¹ →
        scaledNorm L β (ENNReal.ofReal x⁻¹) e₀ ≤ ENNReal.ofReal G := by
      intro x hx2 hκ hwx hex hw0
      refine (hgainE x hx2 hκ).trans (ENNReal.ofReal_le_ofReal ?_)
      have hdx : d ^ (48 * (3 * x - 2)) ≤ d ^ (24 - 144 * ρ) :=
        Real.rpow_le_rpow_of_exponent_ge hd' hd1' hex
      have h1 : weakConst x⁻¹ * 4 * d ^ (48 * (3 * x - 2)) ≤ cW ρ * 4 * d ^ (24 - 144 * ρ) :=
        mul_le_mul (by linarith) hdx (Real.rpow_nonneg hd'.le _) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1
        (by positivity : 0 ≤ 1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ))
      rw [hGd]
      linarith
    have hw1 : 0 ≤ weakConst (1 - 2 * ρ)⁻¹ := weakConst_nonneg
      ((one_lt_inv₀ (by linarith)).2 (by linarith))
      (by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith)
    have hw2 : 0 ≤ weakConst (5 / 6 - ρ)⁻¹ := weakConst_nonneg
      ((one_lt_inv₀ (by linarith)).2 (by linarith))
      (by rw [inv_lt_comm₀ (by linarith) (by norm_num)]; norm_num; linarith)
    rintro x (rfl | rfl)
    · exact key _ (by linarith) (by linarith) (by unfold cW; linarith) (by linarith) hw1
    · exact key _ (by linarith) (by linarith) (by unfold cW; linarith) (by linarith) hw2
  have hgain2 : ∀ x : ℝ, x = 1 - 2 * ρ ∨ x = 5 / 6 - ρ →
      scaledNorm L β (ENNReal.ofReal x⁻¹)
        (fun w => min (normalizedTwoPoint L β w) (2 * eT ∅ 0 w)) ≤ ENNReal.ofReal G := by
    have key : ∀ x : ℝ, 1 / 2 < x → x < 1 → 4 * ρ ≤ 2 * (1 - x) → 2 * (1 - x) ≤ 1 →
        scaledNorm L β (ENNReal.ofReal x⁻¹)
          (fun w => min (normalizedTwoPoint L β w) (2 * eT ∅ 0 w)) ≤ ENNReal.ofReal G := by
      intro x hx1 hx2 hy0 hy1
      refine (gain_err L β (normalizedTwoPoint L β) (eT ∅ 0) (normalizedTwoPoint_nonneg L β)
        (summable_normalizedTwoPoint hβ) (tsum_normalizedTwoPoint hβ).le (heT ∅ 0)
        (by positivity) (h2eT ∅ 0) hx1 hx2).trans (ENNReal.ofReal_le_ofReal ?_)
      have := gain_err_real (C := 2 * cSrc) (by positivity) hd' hd1' hP'0 hy0 hy1 hρ0.le
      rw [hGd]
      linarith
    rintro x (rfl | rfl)
    · exact key _ (by linarith) (by linarith) (by linarith) (by linarith)
    · exact key _ (by linarith) (by linarith) (by linarith) (by linarith)
  have hKG : (Ke * ξ ^ 3) ^ ρ * (AU / d) ≤ G := by
    rw [hKξ, hGd]; linarith
  have hμU' : scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ≤
      ENNReal.ofReal (AU / d / 2) := hμU
  have hU2 : 2 ≤ AU / d := by
    rw [le_div_iff₀ hd']; linarith
  -- the tree norm of `φ`
  have htree : ∀ g' : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, g' x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2)
          (ENNReal.ofReal 100) (rootedLaw L β) ≤
        ENNReal.ofReal (CT * chiReal L β ^ 2 / corrLength L β ^ 6) *
          eLpNorm (phi L β) (ENNReal.ofReal (2 * (2 / 3 - ρ)⁻¹)) (nuMeasure L β) ^ 2 *
          scaledNorm L β (ENNReal.ofReal (2 / 3 - ρ)⁻¹) (fun x => (g' x).toReal) := by
    intro g' hg'
    have h := htr g' hg'
    rwa [show 2 * (2 / 3 - ρ)⁻¹ / 2 = (2 / 3 - ρ)⁻¹ by ring] at h
  have hq3' : (0 : ℝ) < 2 * (2 / 3 - ρ)⁻¹ := by
    have : 0 < 2 / 3 - ρ := by linarith
    positivity
  have hφ' : ∫ θ, phi L β θ ^ (2 * (2 / 3 - ρ)⁻¹) ∂nuMeasure L β ≤ Cp * (1 + ℓ ^ 4) := by
    rw [hℓd]; exact hφ
  have hFφ := eLpNorm_phi_le hβ hq3' hφi hφ'
  obtain ⟨Φb, hΦbd⟩ : ∃ Φb : ℝ,
      Φb = ((Cp * (1 + ℓ ^ 4)) ^ (1 / (2 * (2 / 3 - ρ)⁻¹))) ^ 2 := ⟨_, rfl⟩
  have hX0 : 0 ≤ Cp * (1 + ℓ ^ 4) := by positivity
  have hΦ0 : 0 ≤ Φb := by rw [hΦbd]; positivity
  have hΦle : eLpNorm (phi L β) (ENNReal.ofReal (2 * (2 / 3 - ρ)⁻¹)) (nuMeasure L β) ^ 2 ≤
      ENNReal.ofReal Φb := by
    rw [hΦbd, ENNReal.ofReal_pow (Real.rpow_nonneg hX0 _)]
    exact pow_le_pow_left₀ bot_le hFφ 2
  have hΦb : Φb ≤ (1 + 2 * Cp) * ℓ ^ 4 := by
    rw [hΦbd, ← Real.rpow_natCast, ← Real.rpow_mul hX0]
    have he : 1 / (2 * (2 / 3 - ρ)⁻¹) * ((2 : ℕ) : ℝ) = 2 / 3 - ρ := by
      rw [one_div, mul_inv, inv_inv]; push_cast; ring
    rw [he]
    refine (rpow_le_one_add hX0 (by linarith) (by linarith)).trans ?_
    linarith [mul_le_mul_of_nonneg_left hl4 hCp]
  -- the q split
  have hq₀ : ∀ x, 0 ≤ q₀ x := fun x => (hqx x).1
  have hq₁ : ∀ x, 0 ≤ q₁ x := fun x => (hqx x).2.1
  have hF0 : 0 ≤ C₀ * d ^ (-(ε' / 2) / 8) := mul_nonneg hC₀ (Real.rpow_nonneg hd'.le _)
  have hF1 : 0 ≤ C₁ * d ^ (7 / 100 : ℝ) := mul_nonneg hC₁ (Real.rpow_nonneg hd'.le _)
  have hF : C₀ * d ^ (-(ε' / 2) / 8) + C₁ * d ^ (7 / 100 : ℝ) ≤
      (C₀ + C₁) * d ^ (-(ε' / 16)) := by
    have e1 : d ^ (-(ε' / 2) / 8) = d ^ (-(ε' / 16)) := by congr 1; ring
    have e2 : d ^ (7 / 100 : ℝ) ≤ d ^ (-(ε' / 16)) :=
      Real.rpow_le_rpow_of_exponent_ge hd' hd1' (by linarith)
    rw [e1]
    linarith [mul_le_mul_of_nonneg_left e2 hC₁]
  -- the logarithmic factor of the dyadic blocks
  have hκ3 : cκ ^ 3 * d ^ (22 - 13 * ε' / 16) ≤
      144 ^ 3 * (64 / (3 * ε')) ^ 3 * d ^ (22 - ε') := by
    have hl3 := logpow_le hd' hd1' (η := 3 * ε' / 16) (by positivity) 3
    rw [← hℓd] at hl3
    have e64 : (((3 : ℕ) : ℝ) + 1) / (3 * ε' / 16) = 64 / (3 * ε') := by
      field_simp; norm_num
    rw [e64] at hl3
    have hcκ0 : 0 ≤ cκ := by linarith
    have h1 : cκ ^ 3 ≤ 144 ^ 3 * ℓ ^ 3 := by
      rw [← mul_pow]; exact pow_le_pow_left₀ hcκ0 hcκℓ 3
    have hpow : d ^ (-(3 * ε' / 16)) * d ^ (22 - 13 * ε' / 16) = d ^ (22 - ε') := by
      rw [← Real.rpow_add hd']; congr 1; ring
    have hD : 0 ≤ d ^ (22 - 13 * ε' / 16) := Real.rpow_nonneg hd'.le _
    calc cκ ^ 3 * d ^ (22 - 13 * ε' / 16)
        ≤ 144 ^ 3 * ℓ ^ 3 * d ^ (22 - 13 * ε' / 16) := mul_le_mul_of_nonneg_right h1 hD
      _ ≤ 144 ^ 3 * ((64 / (3 * ε')) ^ 3 * d ^ (-(3 * ε' / 16))) *
          d ^ (22 - 13 * ε' / 16) := by gcongr
      _ = 144 ^ 3 * (64 / (3 * ε')) ^ 3 * d ^ (22 - ε') := by rw [← hpow]; ring
  have hr := rows hL hβ hξ' arm' e₀ (normalizedTwoPoint L β) eT
    (normalizedTwoPoint_nonneg L β) (Auxiliary2110.normalizedTwoPoint_le_one' hβ)
    (summable_normalizedTwoPoint hβ) (tsum_normalizedTwoPoint hβ).le
    (normalizedTwoPoint_neg L β)
    he0 he2 heev
    heT harm0 harm1 harm2 harm2' hρ0 hρ1 hU2 hG0 hKe0 hF0 hF1 hCT hμU' hgain0 hgain2 hKl2 hKG
    (markedKernel L β) q₀ q₁ hq₀ hq₁ (fun x => (hqx x).2.2) (Auxiliary426.marked_le_one hβ) hq3 hq2
    _ htree t i j htij
  have hGle : G ≤ cG ρ CX CLF cSrc AU * Real.log (1 / d) ^ 4 * d ^ (24 - ε' / 2) := by
    have h := G_le hd' hd1' (by rw [← hℓd]; exact hℓ') hε'0 hε'1 hρ hP' (by linarith : 0 ≤ CX)
      hcW0 hCLF hcSrc.le hAU0
    rw [← hℓd, ← hGd] at h
    rw [← hℓd]
    unfold cG
    linarith
  have hΦb' : Φb ≤ (1 + 2 * Cp) * Real.log (1 / d) ^ 4 := by rw [← hℓd]; exact hΦb
  have hfin := final_real hd' hd1' hε'0 hCT hΦ0 hΦb' rfl hAU0 (add_nonneg hF0 hF1) hF hG0
    hGle (by linarith) (add_nonneg hC₀ hC₁) hcG0
  rw [size_smul L β arm arm' κ hκtop harmκ (markedKernel L β) t i j]
  have hXr : 0 ≤ CT * Φb * (AU / d * (AU / d) *
      (C₀ * d ^ (-(ε' / 2) / 8) + C₁ * d ^ (7 / 100 : ℝ)) * G) := by positivity
  calc κ ^ 3 * _ ≤ κ ^ 3 * (ENNReal.ofReal CT *
        eLpNorm (phi L β) (ENNReal.ofReal (2 * (2 / 3 - ρ)⁻¹)) (nuMeasure L β) ^ 2 *
        ENNReal.ofReal (AU / d * (AU / d) *
          (C₀ * d ^ (-(ε' / 2) / 8) + C₁ * d ^ (7 / 100 : ℝ)) * G)) := mul_le_mul' le_rfl hr
    _ ≤ κ ^ 3 * (ENNReal.ofReal CT * ENNReal.ofReal Φb *
        ENNReal.ofReal (AU / d * (AU / d) *
          (C₀ * d ^ (-(ε' / 2) / 8) + C₁ * d ^ (7 / 100 : ℝ)) * G)) := by
        gcongr
    _ = ENNReal.ofReal (cκ ^ 3 * (CT * Φb * (AU / d * (AU / d) *
          (C₀ * d ^ (-(ε' / 2) / 8) + C₁ * d ^ (7 / 100 : ℝ)) * G))) := by
        rw [← ENNReal.ofReal_mul hCT, ← ENNReal.ofReal_mul (mul_nonneg hCT hΦ0), hκd,
          ← ENNReal.ofReal_pow (by linarith), ← ENNReal.ofReal_mul (by positivity)]
    _ ≤ _ := by
        refine ENNReal.ofReal_le_ofReal ?_
        have hc3 : 0 ≤ cκ ^ 3 := by positivity
        have h1 := mul_le_mul_of_nonneg_left hfin hc3
        have hK0 : 0 ≤ CT * (1 + 2 * Cp) * AU ^ 2 * (C₀ + C₁) * cG ρ CX CLF cSrc AU *
            (36 / ε') ^ 8 := by positivity
        have h2 := mul_le_mul_of_nonneg_left hκ3 hK0
        unfold cRow
        linarith [h1, h2]

/-- The entry and exceptional remainder at one early-window scale, from the facts at that scale. The
bulk arms are bounded through the dyadic source blocks of the row-height input. -/
theorem core {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {ε ε' ρ P' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hε'ε : ε' ≤ ε) (hρ : ρ = ε' / 288)
    (hP' : ρ * P' = 30)
    (hd : 0 < entryJ L) (hd1 : entryJ L ≤ 1) (hℓ : 70 ≤ Real.log (1 / entryJ L))
    (hξ : 0 < corrLength L β) (hχd : entryJ L ^ (-60 : ℝ) ≤ chiReal L β) (hβ2 : (β : ℝ) ≤ 2)
    {CX AU CLF Cp CT C₀ C₁ cSrc : ℝ} (hCX : 1 ≤ CX) (hAU : 2 ≤ AU) (hCLF : 0 ≤ CLF)
    (hCp : 0 ≤ Cp) (hCT : 0 ≤ CT) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hcSrc : 0 < cSrc)
    (hξχ : corrLength L β ^ 2 / chiReal L β ≤ CX / entryJ L)
    (hμU : scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ≤
      ENNReal.ofReal (AU / entryJ L / 2))
    (hW : (latticeWeakNorm L β (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤
        ENNReal.ofReal (CLF * (1 + (Real.log (1 / entryJ L)) ^ 4)))
    (hφi : Integrable (fun θ => phi L β θ ^ (2 * (2 / 3 - ρ)⁻¹)) (nuMeasure L β))
    (hφ : (∫ θ, phi L β θ ^ (2 * (2 / 3 - ρ)⁻¹) ∂nuMeasure L β) ≤
      Cp * (1 + (Real.log (1 / entryJ L)) ^ 4))
    (htr : ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
          (ENNReal.ofReal 100) (rootedLaw L β) ≤
        ENNReal.ofReal (CT * chiReal L β ^ 2 / corrLength L β ^ 6) *
          (eLpNorm (phi L β) (ENNReal.ofReal (2 * (2 / 3 - ρ)⁻¹)) (nuMeasure L β)) ^ 2 *
            scaledNorm L β (ENNReal.ofReal (2 * (2 / 3 - ρ)⁻¹ / 2)) (fun x => (g x).toReal))
    (q₀ q₁ : (Fin 6 → ℤ) → ℝ)
    (hqx : ∀ x, 0 ≤ q₀ x ∧ 0 ≤ q₁ x ∧ markedKernel L β x = q₀ x + q₁ x)
    (hq3 : scaledNorm L β 3 q₀ ≤ ENNReal.ofReal (C₀ * entryJ L ^ (-(ε' / 2) / 8)))
    (hq2 : scaledNorm L β 2 q₁ ≤ ENNReal.ofReal (C₁ * entryJ L ^ (7 / 100 : ℝ)))
    (P C : ℝ) (hC : cFin ε' ρ CX CLF Cp CT C₀ C₁ cSrc AU ≤ C)
    (atχ : ℝ → ℝ≥0)
    (err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ) :
    let χ := chiReal L β
    let d := entryJ L
    let ξ := corrLength L β
    let k : ℝ := 48
    let x₀ := d ^ k * χ
    let H := Real.log (1 / d)
    let τ (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      (twoPointOff L (atχ s) A x y).toReal
    let coeff (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      if τ s A x y = 0 then 0 else min ((H ^ 2)⁻¹)
        (s * sigmaOff L (atχ s) A x y / τ s A x y)
    let source (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      sigmaOff L (atχ s) A x y - coeff s A x y * τ s A x y / s
    let factor (s : ℝ) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) :=
      Real.exp (∫ r in s..χ, coeff r A x y / r)
    let e₀ (z : Fin 6 → ℤ) := 2 * d ^ k * normalizedTwoPoint L (atχ x₀) z
    (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
    (∀ A x z, AEMeasurable (fun s => err s A x z) (volume.restrict (Set.Icc x₀ χ))) →
    (∀ s ∈ Set.Icc x₀ χ, ∀ A x, (∀ z, 0 ≤ err s A x z) ∧
      scaledNorm L (atχ s) 2 (err s A x) ≤ ENNReal.ofReal (cSrc * d ^ P)) →
    (∀ s ∈ Set.Icc x₀ χ, ∀ A x z, 0 ≤ source s A x z ∧ source s A x z ≤
      cSrc * H ^ 4 * markedKernel L (atχ s) (z - x) + err s A x z) →
    (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ sigmaOff L (atχ s) A x y) →
    (∀ s ∈ Set.Icc x₀ χ, ∀ A x y,
      IntervalIntegrable (fun r => coeff r A x y / r) volume s χ) →
    (∀ A x, (∀ z, IntervalIntegrable (fun s => factor s A x z * err s A x z) volume x₀ χ) ∧
      scaledNorm L β 2 (fun z => χ⁻¹ * ∫ s in x₀..χ, factor s A x z * err s A x z) ≤
        ENNReal.ofReal (cSrc * d ^ P')) →
    (∀ z ∈ Set.Icc x₀ χ, ∀ A x y, ∫⁻ s in Set.Icc (max x₀ (z / 2)) z,
      ENNReal.ofReal (factor s A x y * source s A x y / χ) ≤
        ENNReal.ofReal (2 * τ z A x y / χ)) →
    scaledNorm L β 1 e₀ ≤ ENNReal.ofReal (C * d ^ k) ∧
    scaledNorm L β (6/5) e₀ ≤ ENNReal.ofReal (C * Real.log (1/d) ^ C * d ^ (k/2)) ∧
    ∃ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
      (∀ A x z, AEMeasurable (fun s => err s A x z) (volume.restrict (Set.Icc x₀ χ))) ∧
      (∀ s ∈ Set.Icc x₀ χ, ∀ A x z, 0 ≤ err s A x z ∧ source s A x z ≤
        cSrc * H ^ 4 * markedKernel L (atχ s) (z-x) + err s A x z) ∧
      (∀ s ∈ Set.Icc x₀ χ, ∀ A x,
        scaledNorm L (atχ s) 2 (err s A x) ≤ ENNReal.ofReal (C * d ^ P)) ∧
      let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x z : Fin 6 → ℤ) : ℝ≥0∞ :=
        if i = 0 then ENNReal.ofReal (factor x₀ A x z * τ x₀ A x z / χ)
        else ∫⁻ s in Set.Icc x₀ χ,
          let g := cSrc * H ^ 4 * markedKernel L (atχ s) (z-x)
          let e := err s A x z
          ENNReal.ofReal (factor s A x z * source s A x z *
            (if i = 1 then g else e) / ((g+e) * χ))
      let smoothed (i : Fin 3) (x : Fin 6 → ℤ) :=
        ∑' z, ENNReal.ofReal (interaction L z) * arm i ∅ 0 (x-z)
      let Φ (i j : Fin 3) (x : Fin 6 → ℤ) := ENNReal.ofReal (ξ ^ 6) * smoothed i x *
        ∑' z, smoothed j z * ENNReal.ofReal (markedKernel L β (x-z))
      let row (t i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
        sourceRowRate L β (arm t) (Φ i j) p.1 p.2
      let size (t i j : Fin 3) :=
        (∫⁻ p, (row t i j p) ^ (100 : ℕ) ∂rootedLaw L β) ^ (1/100 : ℝ)
      (∀ t i j, t = 0 ∨ i = 0 ∨ j = 0 →
        size t i j ≤ ENNReal.ofReal (C * d ^ (k/2 - 2 - ε))) ∧
      (∑ t : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        if t = 1 ∧ i = 1 ∧ j = 1 then 0 else size t i j) ≤ ENNReal.ofReal (C * d ^ 3) := by
  intro χ d ξ k x₀ H τ coeff source factor e₀ hatχ herrM herr hsrc hσ hcI herrTot hblock
  have hχ : 0 < χ := Auxiliary2525.chiReal_pos' hβ
  have hd' : 0 < d := hd
  have hd1' : d ≤ 1 := hd1
  have hξ' : 0 < ξ := hξ
  have hχd' : d ^ (-60 : ℝ) ≤ χ := hχd
  have hk : k = 48 := rfl
  have hdk0 : 0 < d ^ k := Real.rpow_pos_of_pos hd' _
  have hdk1 : d ^ k ≤ 1 := Real.rpow_le_one hd'.le hd1' (by rw [hk]; norm_num)
  have hx₀χ : x₀ ≤ χ := mul_le_of_le_one_left hχ.le hdk1
  have hx₀0 : 0 < x₀ := mul_pos hdk0 hχ
  have hmem0 : x₀ ∈ Set.Icc x₀ χ := ⟨le_rfl, hx₀χ⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 / 100 := by rw [hρ]; linarith
  have hP'0 : 0 ≤ P' := by
    by_contra h
    have : ρ * P' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ0.le (not_le.1 h).le
    linarith
  have hcrit : ∀ b : ℝ≥0, b ≤ β → (b : ℝ≥0∞) < criticalIntensity L := fun b hb =>
    (ENNReal.coe_le_coe.2 hb).trans_lt hβ
  have hb₀β : atχ x₀ ≤ β := (hatχ x₀ hmem0).1
  have hb₀c := hcrit _ hb₀β
  have hχb₀ : chiReal L (atχ x₀) = d ^ (48 : ℝ) * χ := (hatχ x₀ hmem0).2
  have hb₀2 : ((atχ x₀ : ℝ≥0) : ℝ) ≤ 2 := (NNReal.coe_le_coe.2 hb₀β).trans hβ2
  obtain ⟨ℓ, hℓd⟩ : ∃ ℓ, ℓ = Real.log (1 / d) := ⟨_, rfl⟩
  have hHℓ : H = ℓ := hℓd.symm
  have hℓ70 : 70 ≤ ℓ := by rw [hℓd]; exact hℓ
  have hℓ' : 1 ≤ ℓ := by linarith
  have hl4 : 1 ≤ ℓ ^ 4 := one_le_pow₀ hℓ'
  -- constants
  have hCge : 6 + cE CX CLF + cSrc + 27 * cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc AU ≤ C := hC
  have hcW0 : 0 ≤ cW ρ := cW_nonneg hρ0 hρ1
  have hcE0 : 0 ≤ cE CX CLF := cE_nonneg (by linarith) hCLF
  have hcG0 : 0 ≤ cG ρ CX CLF cSrc AU := cG_nonneg hρ0 hρ1 (by linarith) hCLF hcSrc.le
    (by linarith)
  have hcR0 : 0 ≤ cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc AU :=
    cRow_nonneg hε'0 hρ0 hρ1 (by linarith) hCLF hCp hCT hC₀ hC₁ hcSrc.le (by linarith)
  have hC4 : 4 ≤ C := by linarith
  have hCE : cE CX CLF ≤ C := by linarith
  have hCS : cSrc ≤ C := by linarith
  have hCR : 27 * cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc AU ≤ C := by linarith
  -- the coefficient and the integrating factor
  have hcoef : ∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ coeff s A x y ∧ coeff s A x y ≤ (H ^ 2)⁻¹ := by
    intro s hs A x y
    have hs0 : 0 < s := hx₀0.trans_le hs.1
    have hτ0 : 0 ≤ τ s A x y := ENNReal.toReal_nonneg
    show 0 ≤ (if τ s A x y = 0 then 0 else min ((H ^ 2)⁻¹)
        (s * sigmaOff L (atχ s) A x y / τ s A x y)) ∧
      (if τ s A x y = 0 then 0 else min ((H ^ 2)⁻¹)
        (s * sigmaOff L (atχ s) A x y / τ s A x y)) ≤ (H ^ 2)⁻¹
    split_ifs with h0
    · exact ⟨le_rfl, inv_nonneg.2 (sq_nonneg _)⟩
    · exact ⟨le_min (inv_nonneg.2 (sq_nonneg _))
        (div_nonneg (mul_nonneg hs0.le (hσ s hs A x y)) hτ0), min_le_left _ _⟩
  have hlogd : Real.log d = -ℓ := by rw [hℓd, one_div, Real.log_inv, neg_neg]
  have hlogx : Real.log (χ / x₀) ≤ Real.log 2 * H ^ 2 := by
    have e : χ / x₀ = (d ^ (48 : ℝ))⁻¹ := by
      show χ / (d ^ (48 : ℝ) * χ) = _
      field_simp
    rw [e, Real.log_inv, Real.log_rpow hd', hlogd, hHℓ]
    have hlog2 := Real.log_two_gt_d9
    linarith [mul_le_mul_of_nonneg_left (le_of_lt hlog2) (sq_nonneg ℓ),
      mul_nonneg (by linarith : (0 : ℝ) ≤ ℓ) (by linarith : (0 : ℝ) ≤ ℓ - 70)]
  have hH0 : 0 < H := by rw [hHℓ]; linarith
  have hfac : ∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 1 ≤ factor s A x y ∧ factor s A x y ≤ 2 := by
    intro s hs A x y
    exact factor_bounds (a := fun r => coeff r A x y) hx₀0 hH0 hlogx hs
      (fun r hr => (hcoef r ⟨hs.1.trans hr.1, hr.2⟩ A x y).1)
      (fun r hr => (hcoef r ⟨hs.1.trans hr.1, hr.2⟩ A x y).2) (hcI s hs A x y)
  -- the entry kernel
  have hξχ' : ξ ^ 2 / χ ≤ CX / d := hξχ
  have hW' : latticeWeakNorm L β (3 / 2) (smoothF L β) ^ 3 ≤
      ENNReal.ofReal (CLF * (1 + ℓ ^ 4)) := by
    rw [hℓd, smoothF_def]; exact hW
  have hY0 : 0 ≤ CLF * (1 + ℓ ^ 4) := by positivity
  have hY3 : (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ) ≤ (1 + 2 * CLF) * ℓ ^ 4 := by
    refine (rpow_le_one_add hY0 (by norm_num) (by norm_num)).trans ?_
    linarith [mul_le_mul_of_nonneg_left hl4 hCLF]
  have hY30 : 0 ≤ (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ) := Real.rpow_nonneg hY0 _
  have hgainE : ∀ x : ℝ, x < 1 → 25 ≤ 60 * (3 * x - 2) →
      scaledNorm L β (ENNReal.ofReal x⁻¹) e₀ ≤
        ENNReal.ofReal (2 * (CX * d ^ (24 : ℝ)) +
          weakConst x⁻¹ * 4 * d ^ (48 * (3 * x - 2)) *
            (1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ))) :=
    fun x hx2 hκ => e0_gain hL hβ hb₀c hb₀β hb₀2 hd' hd1' hχb₀ hξ' hCX hY0 hξχ' hχd' hW' hx2 hκ
  have hD24 : 0 ≤ d ^ (24 : ℝ) := Real.rpow_nonneg hd'.le _
  refine ⟨(scaledNorm_one_entry β hb₀c hdk0.le).trans
    (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (by linarith) hdk0.le)), ?_, ?_⟩
  · -- the `6/5` norm of the entry kernel
    have h65 : (6 / 5 : ℝ≥0∞) = ENNReal.ofReal (5 / 6 : ℝ)⁻¹ := by
      rw [show ((5 : ℝ) / 6)⁻¹ = 6 / 5 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    rw [h65]
    refine (hgainE (5 / 6) (by norm_num) (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hℓd, show (48 : ℝ) * (3 * (5 / 6) - 2) = 24 by norm_num,
      show k / 2 = (24 : ℝ) by rw [hk]; norm_num]
    have hw : 0 ≤ weakConst (5 / 6 : ℝ)⁻¹ := weakConst_nonneg (by norm_num) (by norm_num)
    have hlC : ℓ ^ 4 ≤ ℓ ^ C := by
      have h := Real.rpow_le_rpow_of_exponent_le hℓ' hC4
      rwa [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast] at h
    calc 2 * (CX * d ^ (24 : ℝ)) + weakConst (5 / 6 : ℝ)⁻¹ * 4 *
          d ^ (24 : ℝ) * (1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ))
        ≤ cE CX CLF * ℓ ^ 4 * d ^ (24 : ℝ) := by
          unfold cE
          have h1 : 1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ) ≤ (5 + 8 * CLF) * ℓ ^ 4 := by
            linarith [hY3, hl4]
          have h2 := mul_le_mul_of_nonneg_left h1
            (by positivity : 0 ≤ weakConst (5 / 6 : ℝ)⁻¹ * 4 * d ^ (24 : ℝ))
          have h3 : CX * d ^ (24 : ℝ) ≤ CX * d ^ (24 : ℝ) * ℓ ^ 4 :=
            le_mul_of_one_le_right (by positivity) hl4
          linarith [h2, h3]
      _ ≤ C * ℓ ^ C * d ^ (24 : ℝ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul hCE hlC (by positivity) (by linarith)) hD24
  -- the exceptional error and the rows
  refine ⟨err, herrM, fun s hs A x z => ⟨(herr s hs A x).1 z, (hsrc s hs A x z).2⟩,
    fun s hs A x => (herr s hs A x).2.trans (ENNReal.ofReal_le_ofReal
      (mul_le_mul_of_nonneg_right hCS (Real.rpow_nonneg hd'.le _))), ?_⟩
  intro arm smoothed Φ row size
  have hgg : ∀ (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ), ∀ s ∈ Set.Icc x₀ χ,
      0 ≤ cSrc * H ^ 4 * markedKernel L (atχ s) (y - x) := fun A x y s _ =>
    mul_nonneg (mul_nonneg hcSrc.le (by positivity)) (Auxiliary2526.markedKernel_nonneg _ _ _)
  have hint : ∀ A x y s, s ∈ Set.Icc x₀ χ → _ := fun A x y s hs =>
    Auxiliary2525.arm_integrand_le (f := factor s A x y) (src := source s A x y)
      (g := cSrc * H ^ 4 * markedKernel L (atχ s) (y - x)) (e := err s A x y)
      (by linarith [(hfac s hs A x y).1]) (hfac s hs A x y).2 (hsrc s hs A x y).1
      (hsrc s hs A x y).2 (hgg A x y s hs) ((herr s hs A x).1 y) hχ
  -- the dyadic block count
  obtain ⟨N, hNd⟩ : ∃ N : ℕ, N = ⌈48 * ℓ / Real.log 2⌉₊ := ⟨_, rfl⟩
  have hlog2 := Real.log_two_gt_d9
  have hlog2p : 0 < Real.log 2 := by linarith
  have hNge : 48 * ℓ / Real.log 2 ≤ N := by rw [hNd]; exact Nat.le_ceil _
  have hNle : (N : ℝ) < 48 * ℓ / Real.log 2 + 1 := by
    rw [hNd]; exact Nat.ceil_lt_add_one (by positivity)
  have hN : χ ≤ 2 ^ N * x₀ := by
    have h1 : 48 * ℓ ≤ N * Real.log 2 := by rwa [div_le_iff₀ hlog2p] at hNge
    have h2 : (1 : ℝ) ≤ 2 ^ N * d ^ (48 : ℝ) := by
      rw [← Real.rpow_natCast, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2),
        Real.rpow_def_of_pos hd', ← Real.exp_add, hlogd]
      exact Real.one_le_exp (by linarith)
    show χ ≤ 2 ^ N * (d ^ (48 : ℝ) * χ)
    linarith [mul_le_mul_of_nonneg_right h2 hχ.le]
  set cκ : ℝ := 2 * ((N : ℝ) + 1) with hcκ
  have hcκ1 : 1 ≤ cκ := by rw [hcκ]; have : (0 : ℝ) ≤ N := N.cast_nonneg; linarith
  have hcκℓ : cκ ≤ 144 * ℓ := by
    have h48 : 48 * ℓ / Real.log 2 ≤ 70 * ℓ := by
      rw [div_le_iff₀ hlog2p]
      linarith [mul_le_mul_of_nonneg_left hlog2.le (by linarith : (0 : ℝ) ≤ ℓ)]
    rw [hcκ]; linarith
  set κ : ℝ≥0∞ := ENNReal.ofReal cκ with hκd
  have hκ0 : κ ≠ 0 := by rw [hκd]; exact (ENNReal.ofReal_pos.2 (by linarith)).ne'
  have hκtop : κ ≠ ⊤ := ENNReal.ofReal_ne_top
  have hκ1 : 1 ≤ κ := by rw [hκd, ← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal hcκ1
  have hκinv : κ⁻¹ ≤ 1 := ENNReal.inv_le_one.2 hκ1
  -- the bulk source mass on the window, through the dyadic blocks
  have hblk : ∀ A x y, ∫⁻ s in Set.Icc x₀ χ,
      ENNReal.ofReal (factor s A x y * source s A x y / χ) ≤
        κ * ENNReal.ofReal (normalizedTwoPoint L β (y - x)) := by
    intro A x y
    refine (lintegral_Icc_le_blocks hx₀0 N hN _).trans ?_
    have hterm : ∀ m : Fin (N + 1),
        ∫⁻ s in Set.Icc (max x₀ (max x₀ (χ / 2 ^ (m : ℕ)) / 2)) (max x₀ (χ / 2 ^ (m : ℕ))),
          ENNReal.ofReal (factor s A x y * source s A x y / χ) ≤
        2 * ENNReal.ofReal (normalizedTwoPoint L β (y - x)) := by
      intro m
      have hz : max x₀ (χ / 2 ^ (m : ℕ)) ∈ Set.Icc x₀ χ :=
        ⟨le_max_left _ _, max_le hx₀χ (div_le_self hχ.le (one_le_pow₀ (by norm_num)))⟩
      refine (hblock _ hz A x y).trans ?_
      rw [mul_div_assoc, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      refine mul_le_mul' le_rfl ?_
      refine (Auxiliary2525.twoPointOff_div_le _ A x y hχ).trans ?_
      rw [Auxiliary2525.ofReal_normalizedTwoPoint hβ]
      exact ENNReal.div_le_div_right
        (Auxiliary519.twoPoint_mono_intensity L (hatχ _ hz).1 _) _
    refine (Finset.sum_le_sum fun m _ => hterm m).trans ?_
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hκd, hcκ,
      ← mul_assoc]
    refine mul_le_mul' (le_of_eq ?_) le_rfl
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat, mul_comm]
    congr 1
    rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_natCast,
      ENNReal.ofReal_one]
    push_cast; ring
  -- the three arms, scaled by `κ`
  set arm' : Fin 3 → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞ :=
    fun t A x y => κ⁻¹ * arm t A x y with harm'd
  have harmκ : ∀ t A x y, arm t A x y = κ * arm' t A x y := fun t A x y => by
    rw [harm'd, ← mul_assoc, ENNReal.mul_inv_cancel hκ0 hκtop, one_mul]
  have he0eq : ∀ z, 2 * twoPoint L (atχ x₀) z / ENNReal.ofReal χ = ENNReal.ofReal (e₀ z) := by
    intro z
    have h : e₀ z = 2 * (twoPoint L (atχ x₀) z).toReal / χ := by
      show 2 * d ^ (48 : ℝ) * normalizedTwoPoint L (atχ x₀) z = _
      rw [normalizedTwoPoint, hχb₀]
      field_simp
    rw [h, ENNReal.ofReal_div_of_pos hχ, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal (twoPoint_ne_top _ _ _)]
  obtain ⟨eT, heTd⟩ : ∃ eT : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
      eT = fun A x y => χ⁻¹ * ∫ s in x₀..χ, factor s A x y * err s A x y := ⟨_, rfl⟩
  have heT : ∀ A x y, 0 ≤ eT A x y := fun A x y => by
    rw [heTd]
    exact mul_nonneg (inv_nonneg.2 hχ.le) (intervalIntegral.integral_nonneg hx₀χ fun s hs =>
      mul_nonneg (by linarith [(hfac s hs A x y).1]) ((herr s hs A x).1 y))
  have harm0 : ∀ A x y, arm' 0 A x y ≤ ENNReal.ofReal (e₀ (y - x)) := fun A x y => by
    refine (mul_le_of_le_one_left bot_le hκinv).trans ?_
    show ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ) ≤ _
    rw [← he0eq]
    calc ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
        ≤ ENNReal.ofReal (2 * ((twoPointOff L (atχ x₀) A x y).toReal / χ)) := by
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← mul_div_assoc]
          exact div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (hfac x₀ hmem0 A x y).2 ENNReal.toReal_nonneg) hχ.le
      _ = 2 * ENNReal.ofReal ((twoPointOff L (atχ x₀) A x y).toReal / χ) := by
          rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
      _ ≤ 2 * (twoPoint L (atχ x₀) (y - x) / ENNReal.ofReal χ) :=
          mul_le_mul' le_rfl (Auxiliary2525.twoPointOff_div_le _ A x y hχ)
      _ = _ := by rw [mul_div_assoc]
  have hbulk : ∀ (i : Fin 3), i ≠ 0 → ∀ A x y,
      arm i A x y ≤ ∫⁻ s in Set.Icc x₀ χ,
        ENNReal.ofReal (factor s A x y * source s A x y / χ) := by
    intro i hi A x y
    show (if i = 0 then _ else _) ≤ _
    simp only [hi, ↓reduceIte]
    refine setLIntegral_mono' measurableSet_Icc fun s hs => ENNReal.ofReal_le_ofReal ?_
    show factor s A x y * source s A x y *
      (if i = 1 then cSrc * H ^ 4 * markedKernel L (atχ s) (y - x) else err s A x y) /
        ((cSrc * H ^ 4 * markedKernel L (atχ s) (y - x) + err s A x y) * χ) ≤ _
    split_ifs
    · exact (hint A x y s hs).1
    · exact (hint A x y s hs).2.1
  have harm12 : ∀ (i : Fin 3), i ≠ 0 → ∀ A x y,
      arm' i A x y ≤ ENNReal.ofReal (normalizedTwoPoint L β (y - x)) := by
    intro i hi A x y
    calc arm' i A x y = κ⁻¹ * arm i A x y := rfl
      _ ≤ κ⁻¹ * (κ * ENNReal.ofReal (normalizedTwoPoint L β (y - x))) :=
          mul_le_mul' le_rfl ((hbulk i hi A x y).trans (hblk A x y))
      _ = _ := by rw [← mul_assoc, ENNReal.inv_mul_cancel hκ0 hκtop, one_mul]
  have harm1 : ∀ A x y, arm' 1 A x y ≤ ENNReal.ofReal (normalizedTwoPoint L β (y - x)) :=
    harm12 1 (by decide)
  have harm2 : ∀ A x y, arm' 2 A x y ≤ ENNReal.ofReal (normalizedTwoPoint L β (y - x)) :=
    harm12 2 (by decide)
  have harm2' : ∀ A x y, arm' 2 A x y ≤ ENNReal.ofReal (2 * eT A x y) := fun A x y => by
    refine (mul_le_of_le_one_left bot_le hκinv).trans ?_
    show (∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (factor s A x y * source s A x y * err s A x y /
      ((cSrc * H ^ 4 * markedKernel L (atχ s) (y - x) + err s A x y) * χ))) ≤ _
    refine (setLIntegral_mono' measurableSet_Icc fun s hs =>
      ENNReal.ofReal_le_ofReal (hint A x y s hs).2.2).trans ?_
    rw [heTd]
    exact lint_err_le hχ hx₀χ (E := fun s => factor s A x y) (e := fun s => err s A x y)
      (fun s hs => (hfac s hs A x y).1) (fun s hs => (herr s hs A x).1 y) ((herrTot A x).1 y)
  -- the norms of the exceptional kernel
  have h2eT : ∀ A a, scaledNorm L β 2 (fun w => 2 * eT A a w) ≤
      ENNReal.ofReal (2 * cSrc * d ^ P') := by
    intro A a
    rw [sn_const_mul L β 2 (by norm_num : (0 : ℝ) ≤ 2)]
    have h := (herrTot A a).2
    calc ENNReal.ofReal 2 * scaledNorm L β 2 (eT A a)
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal (cSrc * d ^ P') := by
          refine mul_le_mul' le_rfl (le_of_eq_of_le ?_ h)
          rw [heTd]
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num), mul_assoc]
  -- every row but the bulk-bulk-bulk one
  have hS : ∀ t i j : Fin 3, ¬(t = 1 ∧ i = 1 ∧ j = 1) →
      size t i j ≤ ENNReal.ofReal (cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc AU * d ^ (22 - ε')) :=
    fun t i j htij => rows_size hL hβ hξ' hd' hd1' hℓd hℓ' hε'0 hε'1 hρ hP' hCX hAU hCLF hCp
      hCT hC₀ hC₁ hcSrc arm arm' hcκ1 hcκℓ harmκ e₀ eT
      (fun x => mul_nonneg (mul_nonneg (by norm_num) hdk0.le) (normalizedTwoPoint_nonneg _ _ _))
      (fun z => entry_le_two_mu L hb₀β (Real.rpow_pos_of_pos hd' _) hχb₀ hχ z)
      (fun x => by
        show 2 * d ^ k * normalizedTwoPoint L (atχ x₀) (-x) = _
        rw [normalizedTwoPoint_neg])
      heT harm0 harm1 harm2 harm2' hgainE h2eT hμU hφi hφ htr q₀ q₁ hqx hq3 hq2 t i j htij
  refine ⟨fun t i j h => ?_, ?_⟩
  · have htij : ¬(t = 1 ∧ i = 1 ∧ j = 1) := by
      rintro ⟨rfl, rfl, rfl⟩
      revert h; decide
    refine (hS t i j htij).trans (ENNReal.ofReal_le_ofReal ?_)
    have hpow : d ^ (22 - ε') ≤ d ^ (k / 2 - 2 - ε) :=
      Real.rpow_le_rpow_of_exponent_ge hd' hd1' (by rw [hk]; linarith)
    exact mul_le_mul (by linarith) hpow (Real.rpow_nonneg hd'.le _) (by linarith)
  · have hsum : (∑ t : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
        if t = 1 ∧ i = 1 ∧ j = 1 then 0 else size t i j) ≤
        ∑ t : Fin 3, ∑ i : Fin 3, ∑ j : Fin 3,
          ENNReal.ofReal (cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc AU * d ^ (22 - ε')) := by
      refine Finset.sum_le_sum fun t _ => Finset.sum_le_sum fun i _ =>
        Finset.sum_le_sum fun j _ => ?_
      split_ifs with h
      · exact bot_le
      · exact hS t i j h
    refine hsum.trans ?_
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat]
    obtain ⟨X, hX⟩ : ∃ X, X = cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc AU * d ^ (22 - ε') :=
      ⟨_, rfl⟩
    rw [← hX]
    have h3 : (3 : ℝ≥0∞) * (3 * (3 * ENNReal.ofReal X)) = ENNReal.ofReal (27 * X) := by
      rw [show (27 : ℝ) * X = 3 * (3 * (3 * X)) by ring, ENNReal.ofReal_mul (by norm_num),
        ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
    rw [h3]
    refine ENNReal.ofReal_le_ofReal ?_
    have hpow : d ^ (22 - ε') ≤ d ^ (3 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_ge hd' hd1' (by linarith)
    rw [hX, ← mul_assoc, ← Real.rpow_natCast d 3, Nat.cast_ofNat]
    exact mul_le_mul hCR hpow (Real.rpow_nonneg hd'.le _) (by linarith)

end Auxiliary2630

end Z6
