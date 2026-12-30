module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec8
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.CommonBoundaryEntryRemainderDSAux
public import Z6.Proofs.CommonBoundaryEntryRemainderDSAux9
import Z6.Proofs.CommonBoundaryEntryRemainderDSAux2
import Z6.Proofs.CommonBoundaryEntryRemainderDSAux5
import Z6.Proofs.CommonBoundaryEntryRemainderDSAux6
import Z6.Proofs.CommonBoundaryEntryRemainderDSAux7
import Z6.Proofs.CommonBoundaryEntryRemainderDSAux8
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux3
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux4
import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux5
import Z6.Proofs.CommonBoundaryBulkArmNormsAux
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2
import Z6.Proofs.UnmarkedMixedReturnGainOfInputsAux
import Z6.Evolution.MarkResidualAndKernelIdentities

/-! # The entry and exceptional remainder at one stopped scale -/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

namespace Auxiliary2568

/-- The entry and exceptional remainder at one stopped scale, from the inputs at that scale. -/
theorem core {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {ε ε' ρ P' : ℝ} (hε'0 : 0 < ε') (hε'1 : ε' ≤ 1) (hε'ε : ε' ≤ ε) (hρ : ρ = ε' / 288)
    (hP' : ρ * P' = 30)
    (hd : 0 < flowLambda L β) (hd1 : flowLambda L β ≤ 1)
    (hℓ : 1 ≤ Real.log (1 / flowLambda L β)) (hξ : 0 < corrLength L β)
    (hχd : flowLambda L β ^ (-60 : ℝ) ≤ chiReal L β) (hβ2 : (β : ℝ) ≤ 2)
    {CX CLF Cp CT C₀ C₁ cSrc : ℝ} (hCX : 0 ≤ CX) (hCLF : 0 ≤ CLF) (hCp : 0 ≤ Cp)
    (hCT : 0 ≤ CT) (hC₀ : 0 ≤ C₀) (hC₁ : 0 ≤ C₁) (hcSrc : 0 < cSrc)
    (hμ3 : scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ^ 3 ≤
      ENNReal.ofReal (CX * flowLambda L β ^ (-3 : ℝ)))
    (hW : (latticeWeakNorm L β (3 / 2)
      (fun x => ∑' y, interaction L y * normalizedTwoPoint L β (x - y))) ^ 3 ≤
        ENNReal.ofReal (CLF * (1 + (Real.log (1 / flowLambda L β)) ^ 4)))
    (hφi : Integrable (fun θ => phi L β θ ^ (2 * (2 / 3 - ρ)⁻¹)) (nuMeasure L β))
    (hφ : (∫ θ, phi L β θ ^ (2 * (2 / 3 - ρ)⁻¹) ∂nuMeasure L β) ≤
      Cp * (1 + (Real.log (1 / flowLambda L β)) ^ 4))
    (htr : ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
          (ENNReal.ofReal 100) (rootedLaw L β) ≤
        ENNReal.ofReal (CT * chiReal L β ^ 2 / corrLength L β ^ 6) *
          (eLpNorm (phi L β) (ENNReal.ofReal (2 * (2 / 3 - ρ)⁻¹)) (nuMeasure L β)) ^ 2 *
            scaledNorm L β (ENNReal.ofReal (2 * (2 / 3 - ρ)⁻¹ / 2)) (fun x => (g x).toReal))
    (q₀ q₁ : (Fin 6 → ℤ) → ℝ)
    (hqx : ∀ x, 0 ≤ q₀ x ∧ 0 ≤ q₁ x ∧ markedKernel L β x = q₀ x + q₁ x)
    (hq3 : scaledNorm L β 3 q₀ ≤ ENNReal.ofReal (C₀ * flowLambda L β ^ (-(ε' / 2) / 8)))
    (hq2 : scaledNorm L β 2 q₁ ≤ ENNReal.ofReal (C₁ * flowLambda L β ^ (7 / 100 : ℝ)))
    (B : ℝ → ℝ≥0) (hBχ : B (chiReal L β) = β)
    (hBw : ∀ y ∈ Set.Icc (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β),
      B y ≤ β ∧ chiReal L (B y) = y)
    (τB σB : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → ℝ) (HB : ℝ → ℝ)
    (aB bB EB : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → ℝ)
    (hτB : ∀ U u v y, τB U u v y = (twoPointOff L (B y) U u v).toReal)
    (hσB : ∀ U u v y, σB U u v y = sigmaOff L (B y) U u v)
    (hHB : ∀ y, HB y = Real.log (1 / flowLambda L (B y)))
    (haB : ∀ U u v y, aB U u v y = if τB U u v y = 0 then 0
      else min ((HB y ^ 2)⁻¹) (y * σB U u v y / τB U u v y))
    (hbB : ∀ U u v y, bB U u v y = σB U u v y - aB U u v y * τB U u v y / y)
    (hEB : ∀ U u v y, EB U u v y = Real.exp (∫ z in y..chiReal L β, aB U u v z / z))
    (errIn : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → (Fin 6 → ℤ) → ℝ)
    (herr : ∀ (U : Finset (Fin 6 → ℤ)) u y,
      y ∈ Set.Icc (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β) →
      (∀ v, 0 ≤ errIn U u y v) ∧ scaledNorm L (B y) 2 (errIn U u y) ≤
        ENNReal.ofReal (cSrc * flowLambda L (B y) ^ (P' + 24)))
    (hb : ∀ (U : Finset (Fin 6 → ℤ)) u v y,
      y ∈ Set.Icc (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β) →
      0 ≤ bB U u v y ∧
      bB U u v y ≤ cSrc * HB y ^ 4 * markedKernel L (B y) (v - u) + errIn U u y v)
    (hdec : ∀ (U : Finset (Fin 6 → ℤ)) u v,
      IntervalIntegrable (fun y => aB U u v y / y) volume
        (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β) ∧
      IntervalIntegrable (fun y => EB U u v y * bB U u v y) volume
        (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β) ∧
      τB U u v (chiReal L β) = EB U u v (flowLambda L β ^ (48 : ℝ) * chiReal L β) *
        τB U u v (flowLambda L β ^ (48 : ℝ) * chiReal L β) +
          ∫ y in (flowLambda L β ^ (48 : ℝ) * chiReal L β)..(chiReal L β),
            EB U u v y * bB U u v y)
    (hE12 : ∀ (U : Finset (Fin 6 → ℤ)) u v y,
      y ∈ Set.Icc (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β) →
      1 ≤ EB U u v y ∧ EB U u v y ≤ 2)
    (herrTot : ∀ (U : Finset (Fin 6 → ℤ)) u,
      (∀ v, IntervalIntegrable (fun y => EB U u v y * errIn U u y v) volume
        (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β)) ∧
      scaledNorm L β 2 (fun v => (chiReal L β)⁻¹ *
        ∫ y in (flowLambda L β ^ (48 : ℝ) * chiReal L β)..(chiReal L β),
          EB U u v y * errIn U u y v) ≤
        ENNReal.ofReal (cSrc * flowLambda L β ^ (P' + 24 - 48 / 2)))
    (P C : ℝ) (hPdef : P = P' + 24) (hC : cFin ε' ρ CX CLF Cp CT C₀ C₁ cSrc ≤ C) :
        let χ := chiReal L β
        let d := flowLambda L β
        let ξ := corrLength L β
        let k : ℝ := 48
        let x₀ := d ^ k * χ
        ∀ atχ : ℝ → ℝ≥0, (∀ s ∈ Set.Icc x₀ χ, atχ s ≤ β ∧ chiReal L (atχ s) = s) →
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
        let e₀ (z : Fin 6 → ℤ) := 2 * d ^ k * normalizedTwoPoint L (atχ x₀) z
        scaledNorm L β 1 e₀ ≤ ENNReal.ofReal (C * d ^ k) ∧
        scaledNorm L β (6/5) e₀ ≤ ENNReal.ofReal (C * Real.log (1/d) ^ C * d ^ (k/2)) ∧
        ∃ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
          (∀ A x z, AEMeasurable (fun s => err s A x z) (volume.restrict (Set.Icc x₀ χ))) ∧
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x z, 0 ≤ err s A x z ∧ source s A x z ≤
            cSrc * H s ^ 4 * markedKernel L (atχ s) (z-x) + err s A x z) ∧
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x,
            scaledNorm L (atχ s) 2 (err s A x) ≤ ENNReal.ofReal (C * flowLambda L (atχ s) ^ P)) ∧
          let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x z : Fin 6 → ℤ) : ℝ≥0∞ :=
            if i = 0 then ENNReal.ofReal (factor x₀ A x z * τ x₀ A x z / χ)
            else ∫⁻ s in Set.Icc x₀ χ,
              let g := cSrc * H s ^ 4 * markedKernel L (atχ s) (z-x)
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
  intro χ d ξ k x₀ atχ hatχ H τ coeff source factor e₀
  -- the facts at the stopped scale, in the names of the target
  have hχ : 0 < χ := Auxiliary2525.chiReal_pos' hβ
  have hd' : 0 < d := hd
  have hd1' : d ≤ 1 := hd1
  have hξ' : 0 < ξ := hξ
  have hχd' : d ^ (-60 : ℝ) ≤ χ := hχd
  have hk : k = 48 := rfl
  have hdk0 : 0 < d ^ k := Real.rpow_pos_of_pos hd' _
  have hdk1 : d ^ k ≤ 1 := Real.rpow_le_one hd'.le hd1' (by rw [hk]; norm_num)
  have hx₀χ : x₀ ≤ χ := mul_le_of_le_one_left hχ.le hdk1
  have hmem0 : x₀ ∈ Set.Icc x₀ χ := ⟨le_rfl, hx₀χ⟩
  have hρ0 : 0 < ρ := by rw [hρ]; positivity
  have hρ1 : ρ ≤ 1 / 100 := by rw [hρ]; linarith
  have hP'0 : 0 ≤ P' := by
    by_contra h
    have : ρ * P' ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hρ0.le (not_le.1 h).le
    linarith
  have hcrit : ∀ b : ℝ≥0, b ≤ β → (b : ℝ≥0∞) < criticalIntensity L := fun b hb =>
    (ENNReal.coe_le_coe.2 hb).trans_lt hβ
  have hBw' : ∀ s ∈ Set.Icc x₀ χ, B s ≤ β ∧ chiReal L (B s) = s := hBw
  have hatB : ∀ s ∈ Set.Icc x₀ χ, atχ s = B s := fun s hs =>
    Auxiliary2525.chiReal_inj hL (hcrit _ (hatχ s hs).1) (hcrit _ (hBw' s hs).1)
      (by rw [(hatχ s hs).2, (hBw' s hs).2])
  have hb₀β : atχ x₀ ≤ β := (hatχ x₀ hmem0).1
  have hb₀c := hcrit _ hb₀β
  have hχb₀ : chiReal L (atχ x₀) = d ^ (48 : ℝ) * χ := (hatχ x₀ hmem0).2
  have hb₀2 : ((atχ x₀ : ℝ≥0) : ℝ) ≤ 2 := (NNReal.coe_le_coe.2 hb₀β).trans hβ2
  -- the coefficient, source and factor of the target are those of the input on the window
  have hcoeff : ∀ s ∈ Set.Icc x₀ χ, ∀ A x y, coeff s A x y = aB A x y s := by
    intro s hs A x y
    simp only [coeff, τ, H, haB, hτB, hσB, hHB, hatB s hs]
  have hsource : ∀ s ∈ Set.Icc x₀ χ, ∀ A x y, source s A x y = bB A x y s := by
    intro s hs A x y
    simp only [source, τ, hbB, hτB, hσB, hcoeff s hs, hatB s hs]
  have hfactor : ∀ s ∈ Set.Icc x₀ χ, ∀ A x y, factor s A x y = EB A x y s := by
    intro s hs A x y
    rw [hEB]
    show Real.exp (∫ r in s..χ, coeff r A x y / r) =
      Real.exp (∫ z in s..chiReal L β, aB A x y z / z)
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr' : r ∈ Set.Icc x₀ χ := by
      rw [Set.uIcc_of_le hs.2] at hr
      exact ⟨hs.1.trans hr.1, hr.2⟩
    show coeff r A x y / r = aB A x y r / r
    rw [hcoeff r hr' A x y]
  have hHs : ∀ s ∈ Set.Icc x₀ χ, H s = HB s := fun s hs => by simp only [H, hHB, hatB s hs]
  -- constants
  have hCge : 6 + cE CX CLF + cSrc + 27 * cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc ≤ C :=
    cFin_eq ε' ρ CX CLF Cp CT C₀ C₁ cSrc ▸ hC
  have hcE0 : 0 ≤ cE CX CLF := cE_nonneg hCX hCLF
  have hcR0 : 0 ≤ cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc :=
    cRow_nonneg hε'0 hρ0 hρ1 hCX hCLF hCp hCT hC₀ hC₁ hcSrc.le
  have hC4 : 4 ≤ C := by linarith
  have hCE : cE CX CLF ≤ C := by linarith
  have hCS : cSrc ≤ C := by linarith
  have hCR : 27 * cRow ε' ρ CX CLF Cp CT C₀ C₁ cSrc ≤ C := by linarith
  -- the norm of `μ` and the scale
  have hμ3' : scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ^ 3 ≤
      ENNReal.ofReal (CX * d ^ (-3 : ℝ)) := hμ3
  have hCX3 : 0 ≤ CX ^ (1 / 3 : ℝ) := Real.rpow_nonneg hCX _
  have hμb : scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ≤
      ENNReal.ofReal ((1 + CX ^ (1 / 3 : ℝ)) / d) := by
    refine (Auxiliary2525.le_of_pow_three_le (mul_nonneg hCX (Real.rpow_nonneg hd'.le _)) hμ3').trans
      (ENNReal.ofReal_le_ofReal ?_)
    refine (Auxiliary2525.bh_le hCX hd').trans ?_
    rw [Real.rpow_neg_one, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_right (by linarith) hd'.le
  have hξχ : ξ ^ 2 / χ ≤ (1 + CX ^ (1 / 3 : ℝ)) / d :=
    (ENNReal.ofReal_le_ofReal_iff (by positivity)).1 ((xi_chi hβ).trans hμb)
  obtain ⟨ℓ, hℓd⟩ : ∃ ℓ, ℓ = Real.log (1 / d) := ⟨_, rfl⟩
  have hℓ' : 1 ≤ ℓ := by rw [hℓd]; exact hℓ
  have hW' : latticeWeakNorm L β (3 / 2) (smoothF L β) ^ 3 ≤
      ENNReal.ofReal (CLF * (1 + ℓ ^ 4)) := by
    rw [hℓd, smoothF_def]; exact hW
  have hY0 : 0 ≤ CLF * (1 + ℓ ^ 4) := by positivity
  have hCx1 : 1 ≤ 1 + CX ^ (1 / 3 : ℝ) := by linarith
  have hgainE : ∀ x : ℝ, x < 1 → 25 ≤ 60 * (3 * x - 2) →
      scaledNorm L β (ENNReal.ofReal x⁻¹) e₀ ≤
        ENNReal.ofReal (2 * ((1 + CX ^ (1 / 3 : ℝ)) * d ^ (24 : ℝ)) +
          weakConst x⁻¹ * 4 * d ^ (48 * (3 * x - 2)) *
            (1 + 4 * (CLF * (1 + ℓ ^ 4)) ^ (1 / 3 : ℝ))) :=
    fun x hx2 hκ => e0_gain hL hβ hb₀c hb₀β hb₀2 hd' hd1' hχb₀ hξ' hCx1 hY0 hξχ hχd' hW' hx2 hκ
  have hD24 : 0 ≤ d ^ (24 : ℝ) := Real.rpow_nonneg hd'.le _
  refine ⟨entry_kernel_mass β hb₀c hd'.le (by linarith) k, ?_, ?_⟩
  · -- the `6/5` norm of the entry kernel
    have h65 : (6 / 5 : ℝ≥0∞) = ENNReal.ofReal (5 / 6 : ℝ)⁻¹ := by
      rw [show ((5 : ℝ) / 6)⁻¹ = 6 / 5 by norm_num, ENNReal.ofReal_div_of_pos (by norm_num)]
      simp
    rw [h65]
    refine (hgainE (5 / 6) (by norm_num) (by norm_num)).trans (ENNReal.ofReal_le_ofReal ?_)
    rw [← hℓd, show (48 : ℝ) * (3 * (5 / 6) - 2) = 24 by norm_num,
      show k / 2 = (24 : ℝ) by rw [hk]; norm_num]
    exact conj2_real hCX hCLF (weakConst_nonneg (by norm_num) (by norm_num)) hD24 hℓ' hC4
      (cE_eq CX CLF ▸ hCE)
  -- the exceptional error and the rows
  have hfl : ∀ b : ℝ, 0 ≤ flowLambda L b := fun b => by
    unfold flowLambda continuumC4
    have := flowS_nonneg L b
    have := Real.pi_pos
    positivity
  have hse : ∀ A x y, ∀ s ∈ Set.Icc x₀ χ, source s A x y ≤
      cSrc * H s ^ 4 * markedKernel L (atχ s) (y - x) + errIn A x s y := by
    intro A x y s hs
    rw [hsource s hs A x y, hHs s hs, hatB s hs]
    exact (hb A x y s hs).2
  refine ⟨fun s A x z => errIn A x s z, ?_, ?_, ?_, ?_⟩
  · intro A x z
    have hEfun : EB A x z = fun s => Real.exp (∫ r in s..chiReal L β, aB A x z r / r) :=
      funext (hEB A x z)
    refine aemeasurable_of_factor' hx₀χ (E := EB A x z) ?_
      (fun s hs => by linarith [(hE12 A x z s hs).1]) ((herrTot A x).1 z)
    rw [hEfun]
    exact continuousOn_factor' hx₀χ (hdec A x z).1
  · intro s hs A x z
    exact ⟨(herr A x s hs).1 z, hse A x z s hs⟩
  · intro s hs A x
    show scaledNorm L (atχ s) 2 (errIn A x s) ≤ _
    rw [hatB s hs]
    refine (herr A x s hs).2.trans (ENNReal.ofReal_le_ofReal ?_)
    rw [hPdef]
    exact mul_le_mul_of_nonneg_right hCS (Real.rpow_nonneg (hfl _) _)
  intro arm smoothed Φ row size
  -- the three arms
  have hdecτ : ∀ A x y, (twoPointOff L β A x y).toReal = EB A x y x₀ *
      (twoPointOff L (atχ x₀) A x y).toReal + ∫ s in x₀..χ, EB A x y s * bB A x y s := by
    intro A x y
    have h := (hdec A x y).2.2
    rw [hτB, hτB, hBχ] at h
    rw [hatB x₀ hmem0]
    exact h
  have hgg : ∀ (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ), ∀ s ∈ Set.Icc x₀ χ,
      0 ≤ cSrc * H s ^ 4 * markedKernel L (atχ s) (y - x) := fun A x y s _ =>
    mul_nonneg (mul_nonneg hcSrc.le (by positivity)) (Auxiliary2526.markedKernel_nonneg _ _ _)
  have hAB := fun (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) =>
    Auxiliary2525.arm_bounds (L := L) (β := β) (b₀ := atχ x₀) hχ hx₀χ A x y (EB A x y) (bB A x y)
      (fun s => factor s A x y) (fun s => source s A x y)
      (fun s => cSrc * H s ^ 4 * markedKernel L (atχ s) (y - x)) (fun s => errIn A x s y)
      (hdec A x y).2.1 (hdecτ A x y) (fun s hs => hE12 A x y s hs)
      (fun s hs => (hb A x y s hs).1) (fun s hs => hfactor s hs A x y)
      (fun s hs => hsource s hs A x y) (hgg A x y) (fun s hs => (herr A x s hs).1 y)
      (fun s hs => hse A x y s hs)
  have he0eq : ∀ z, 2 * twoPoint L (atχ x₀) z / ENNReal.ofReal χ = ENNReal.ofReal (e₀ z) := by
    intro z
    have h : e₀ z = 2 * (twoPoint L (atχ x₀) z).toReal / χ := by
      show 2 * d ^ (48 : ℝ) * normalizedTwoPoint L (atχ x₀) z = _
      rw [normalizedTwoPoint, hχb₀]
      field_simp
    rw [h, ENNReal.ofReal_div_of_pos hχ, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat,
      ENNReal.ofReal_toReal (twoPoint_ne_top _ _ _)]
  obtain ⟨eT, heTd⟩ : ∃ eT : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
      eT = fun A x y => χ⁻¹ * ∫ s in x₀..χ, EB A x y s * errIn A x s y := ⟨_, rfl⟩
  have heT : ∀ A x y, 0 ≤ eT A x y := fun A x y => by
    rw [heTd]
    exact mul_nonneg (inv_nonneg.2 hχ.le) (intervalIntegral.integral_nonneg hx₀χ fun s hs =>
      mul_nonneg (by linarith [(hE12 A x y s hs).1]) ((herr A x s hs).1 y))
  have harm0 : ∀ A x y, arm 0 A x y ≤ ENNReal.ofReal (e₀ (y - x)) := fun A x y =>
    ((hAB A x y).1.trans (min_le_left _ _)).trans_eq (he0eq _)
  have harm1 : ∀ A x y, arm 1 A x y ≤ ENNReal.ofReal (normalizedTwoPoint L β (y - x)) :=
    fun A x y => (hAB A x y).2.1.trans_eq (Auxiliary2525.ofReal_normalizedTwoPoint hβ _).symm
  have harm2 : ∀ A x y, arm 2 A x y ≤ ENNReal.ofReal (normalizedTwoPoint L β (y - x)) :=
    fun A x y => (hAB A x y).2.2.1.trans_eq (Auxiliary2525.ofReal_normalizedTwoPoint hβ _).symm
  have harm2' : ∀ A x y, arm 2 A x y ≤ ENNReal.ofReal (2 * eT A x y) := fun A x y => by
    refine (hAB A x y).2.2.2.trans ?_
    rw [heTd]
    exact lint_err_le hχ hx₀χ (E := EB A x y) (e := fun s => errIn A x s y)
      (fun s hs => (hE12 A x y s hs).1) (fun s hs => (herr A x s hs).1 y) ((herrTot A x).1 y)
  -- the norms of the exceptional kernel
  have h2eT : ∀ A a, scaledNorm L β 2 (fun w => 2 * eT A a w) ≤
      ENNReal.ofReal (2 * cSrc * d ^ P') := by
    intro A a
    rw [sn_const_mul L β 2 (by norm_num : (0 : ℝ) ≤ 2)]
    have h := (herrTot A a).2
    rw [show P' + 24 - 48 / 2 = P' by ring] at h
    calc ENNReal.ofReal 2 * scaledNorm L β 2 (eT A a)
        ≤ ENNReal.ofReal 2 * ENNReal.ofReal (cSrc * d ^ P') := by
          refine mul_le_mul' le_rfl (le_of_eq_of_le ?_ h)
          rw [heTd]
      _ = _ := by rw [← ENNReal.ofReal_mul (by norm_num), mul_assoc]
  exact rows_part hL hβ hξ' hε'0 hε'1 hε'ε hρ hP' hd' hd1' hℓd hℓ' hCX hCLF hCp hCT hC₀ hC₁
    hcSrc hCR arm e₀ eT
    (fun x => mul_nonneg (mul_nonneg (by norm_num) hdk0.le) (normalizedTwoPoint_nonneg _ _ _))
    (fun z => entry_le_two_mu L hb₀β (Real.rpow_pos_of_pos hd' _) hχb₀ hχ z)
    (fun x => by
      show 2 * d ^ k * normalizedTwoPoint L (atχ x₀) (-x) = _
      rw [normalizedTwoPoint_neg])
    heT harm0 harm1 harm2 harm2' hμb hgainE h2eT hφi (by rw [hℓd]; exact hφ) htr q₀ q₁ hqx hq3 hq2

end Auxiliary2568

end Z6
