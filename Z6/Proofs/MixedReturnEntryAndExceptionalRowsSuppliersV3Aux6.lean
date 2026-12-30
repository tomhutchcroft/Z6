module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.FlowVariables
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.MixedReturnEntryAndExceptionalRowsSuppliersV3Aux5

/-!
# Assembly of the entry and exceptional rows at one stopped time

At one stopped intensity, from the instantiated inputs (positive-source decomposition, late
Fourier bound, exploration bound, tree norm and stopped scale window), the eight rows are bounded
by a constant times `λ³`.
-/

public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6
namespace Auxiliary2525

/-- The rows at one stopped time. -/
theorem assembly {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {T : ℝ} (hs0 : entryS0 L ≤ flowTime L β) (hT : flowTime L β ≤ T)
    {P cSrc Cerr CT C4 CX Ct Cw d₀ C : ℝ} (hP : 100 ≤ P) (hcSrc : 0 < cSrc) (hCerr : 0 < Cerr)
    (hCT : 0 < CT) (hC4 : 0 < C4) (hCX : 0 < CX) (hCt : 0 < Ct)
    (hd₀ : 0 < d₀) (hd₀1 : d₀ ≤ 1)
    (hd₀w : ∀ t : ℝ, 0 < t → t ≤ d₀ → Cw * t * Real.log (1 / t) ≤ 1 / 2)
    (hbig : Ct / d₀ ≤ entryS0 L)
    (hC : CT * (2 * C4) ^ (1 / 2 : ℝ) * (3 * ((2 : ℝ) ^ (1 / 2 : ℝ) *
      (CX ^ (1 / 3 : ℝ)) ^ (3 / 2 : ℝ)) + 2 * (2 * Cerr * 2 ^ P * 2 ^ (3 / 2 : ℝ)) +
      3 * ((2 * Cerr * 2 ^ P * 2 ^ (3 / 2 : ℝ)) ^ (1 / 2 : ℝ) *
        (CX ^ (1 / 3 : ℝ)) ^ (3 / 4 : ℝ))) ≤ C)
    (hwin4 : ∀ βs : ℝ≥0, βs ≤ β →
      flowTime L β - flowTime L βs ≤ 48 * Real.log (1 / flowLambda L β) →
        let d := flowLambda L β
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L β - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L β - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L β * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L β * Real.exp (-2 * h)) - 1| ≤ ε)
    (hwin3 : ∀ β' : ℝ≥0, (β' : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β' → flowTime L β' ≤ T → flowTime L β' ≤ Ct / flowLambda L β')
    (htree : ∀ (g : (Fin 6 → ℤ) → ℝ≥0∞), (∀ x, g x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
          (ENNReal.ofReal 100000) (rootedLaw L β) ≤
        ENNReal.ofReal (CT * chiReal L β ^ 2 / corrLength L β ^ 6) *
          (eLpNorm (phi L β) (ENNReal.ofReal 4) (nuMeasure L β)) ^ 2 *
            scaledNorm L β (ENNReal.ofReal (4 / 2)) (fun x => (g x).toReal))
    (hLFi : Integrable (fun θ => phi L β θ ^ (4 : ℝ)) (nuMeasure L β))
    (hLF : (∫ θ, phi L β θ ^ (4 : ℝ) ∂nuMeasure L β) ≤
      C4 * (1 + (Real.log (1 / flowLambda L β)) ^ 4))
    (hEX : scaledNorm L β (ENNReal.ofReal (3 / 2)) (normalizedTwoPoint L β) ^ 3 ≤
      ENNReal.ofReal (CX * flowLambda L β ^ (-3 : ℝ)))
    (B : ℝ → ℝ≥0) (hBχ : B (chiReal L β) = β)
    (hBw : ∀ y ∈ Set.Icc (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β),
      B y ≤ β ∧ chiReal L (B y) = y ∧ entryS0 L / 2 ≤ flowTime L (B y))
    (E b : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ → ℝ)
    (hEdef : ∀ A x y s, E A x y s = Real.exp (∫ z in s..chiReal L β,
      (if (twoPointOff L (B z) A x y).toReal = 0 then 0 else
        min ((Real.log (1 / flowLambda L (B z)) ^ 2)⁻¹)
          (z * sigmaOff L (B z) A x y / (twoPointOff L (B z) A x y).toReal)) / z))
    (hbdef : ∀ A x y s, b A x y s = sigmaOff L (B s) A x y -
      (if (twoPointOff L (B s) A x y).toReal = 0 then 0 else
        min ((Real.log (1 / flowLambda L (B s)) ^ 2)⁻¹)
          (s * sigmaOff L (B s) A x y / (twoPointOff L (B s) A x y).toReal)) *
        (twoPointOff L (B s) A x y).toReal / s)
    (hdec : ∀ A x y,
      IntervalIntegrable (fun s => E A x y s * b A x y s) volume
        (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β) ∧
      (twoPointOff L (B (chiReal L β)) A x y).toReal =
        E A x y (flowLambda L β ^ (48 : ℝ) * chiReal L β) *
          (twoPointOff L (B (flowLambda L β ^ (48 : ℝ) * chiReal L β)) A x y).toReal +
        ∫ s in (flowLambda L β ^ (48 : ℝ) * chiReal L β)..(chiReal L β), E A x y s * b A x y s)
    (hE : ∀ A x y s, s ∈ Set.Icc (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β) →
      1 ≤ E A x y s ∧ E A x y s ≤ 2)
    (hb : ∀ A x y s, s ∈ Set.Icc (flowLambda L β ^ (48 : ℝ) * chiReal L β) (chiReal L β) →
      0 ≤ b A x y s) :
        let χ := chiReal L β
        let d := flowLambda L β
        let k : ℝ := 48
        let m : ℕ := 100000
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
        ∀ err : ℝ → Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ,
          (∀ A x y, AEMeasurable (fun s => err s A x y) (volume.restrict (Set.Icc x₀ χ))) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x y, 0 ≤ err s A x y ∧
            source s A x y ≤ cSrc * H s ^ 4 * markedKernel L (atχ s) (y-x) + err s A x y) →
          (∀ s ∈ Set.Icc x₀ χ, ∀ A x, scaledNorm L (atχ s) 2 (err s A x) ≤
            ENNReal.ofReal (Cerr * flowLambda L (atχ s) ^ P)) →
          let arm (i : Fin 3) (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ≥0∞ :=
            if i = 0 then ENNReal.ofReal (factor x₀ A x y * τ x₀ A x y / χ)
            else ∫⁻ s in Set.Icc x₀ χ,
              let g := cSrc * H s ^ 4 * markedKernel L (atχ s) (y-x)
              let e := err s A x y
              ENNReal.ofReal (factor s A x y * source s A x y *
                (if i = 1 then g else e) / ((g+e) * χ))
          let tested (i j : Fin 3) (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) :=
            sourceRowRate L β (arm i)
              (fun z => ∑' x, ENNReal.ofReal (interaction L x) * arm j ∅ 0 (z-x)) p.1 p.2
          (∑ i : Fin 3, ∑ j : Fin 3, if i = 1 ∧ j = 1 then 0 else
            (∫⁻ p, (tested i j p) ^ m ∂rootedLaw L β) ^ (1/(m : ℝ))) ≤
              ENNReal.ofReal (C * d ^ 3) := by
  intro χ d k m x₀ atχ hatχ H τ coeff source factor err hmeas herr herrN arm tested
  -- basic positivity and the smallness of `λ`
  have hχ : 0 < χ := chiReal_pos' hβ
  have hS0 : 0 < entryS0 L := lt_of_lt_of_le (div_pos hCt hd₀) hbig
  have hft : flowTime L β ≤ Ct / d := hwin3 β hβ (by linarith) hT
  have hd : 0 < d := by
    by_contra hneg
    have : Ct / d ≤ 0 := div_nonpos_of_nonneg_of_nonpos hCt.le (not_lt.mp hneg)
    linarith
  have hdd₀ : d ≤ d₀ := by
    have h1 : Ct / d₀ ≤ Ct / d := hbig.trans (hs0.trans hft)
    exact (div_le_div_iff_of_pos_left hCt hd₀ hd).mp h1
  have hd1 : d ≤ 1 := hdd₀.trans hd₀1
  have hε : Cw * d * Real.log (1 / d) ≤ 1 / 2 := hd₀w d hd hdd₀
  have hlog : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  -- the correlation length at the stopped time
  have hxiβ : 0 < xiSqReal L β := by
    obtain ⟨-, -, h3, -⟩ := hwin4 β le_rfl (by simp only [sub_self]; positivity)
    have := (ratio_lower (mul_nonneg (xiSqReal_nonneg L β) (Real.exp_pos _).le) hε h3).1
    simp only [sub_self, neg_zero, Real.exp_zero, mul_one] at this
    exact this
  have hξ : 0 < corrLength L β := Real.sqrt_pos.mpr hxiβ
  -- the window
  have hk : d ^ k = d ^ (48 : ℝ) := rfl
  have hdk : 0 < d ^ k := by positivity
  have hdk1 : d ^ k ≤ 1 := Real.rpow_le_one hd.le hd1 (by norm_num)
  have hx₀ : 0 < x₀ := mul_pos hdk hχ
  have hx₀χ : x₀ ≤ χ := mul_le_of_le_one_left hχ.le hdk1
  have hmem0 : x₀ ∈ Set.Icc x₀ χ := ⟨le_rfl, hx₀χ⟩
  have hAB : ∀ s ∈ Set.Icc x₀ χ, atχ s = B s := by
    intro s hs
    refine chiReal_inj hL (lt_of_le_of_lt (by exact_mod_cast (hatχ s hs).1) hβ)
      (lt_of_le_of_lt (by exact_mod_cast (hBw s hs).1) hβ) ?_
    rw [(hatχ s hs).2, (hBw s hs).2.1]
  -- the cross-scale bound of the error
  set Bs := Cerr * (2 * d) ^ P / (corrLength L β ^ 2 * d ^ (48 : ℝ) / 2) ^ (3 / 2 : ℝ) with hBsdef
  have hBs0 : 0 ≤ Bs := by positivity
  have hcross : ∀ s ∈ Set.Icc x₀ χ, ∀ A x,
      (∑' y, ENNReal.ofReal (err s A x y) ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal Bs := by
    intro s hs A x
    have hβs : ((atχ s : ℝ≥0) : ℝ≥0∞) < criticalIntensity L :=
      lt_of_le_of_lt (by exact_mod_cast (hatχ s hs).1) hβ
    have hcs : chiReal L (atχ s) = s := (hatχ s hs).2
    have hs0' : 0 < s := hx₀.trans_le hs.1
    have hfts : flowTime L (atχ s) = Real.log s := by
      show Real.log (chiReal L (atχ s)) = _
      rw [hcs]
    have hftβ : flowTime L β = Real.log χ := rfl
    have hgap : flowTime L β - flowTime L (atχ s) ≤ 48 * Real.log (1 / flowLambda L β) := by
      rw [hfts, hftβ]
      have h1 : Real.log x₀ ≤ Real.log s := Real.log_le_log hx₀ hs.1
      have hx₀log : Real.log x₀ = 48 * Real.log d + Real.log χ := by
        show Real.log (d ^ (48 : ℝ) * χ) = _
        rw [Real.log_mul hdk.ne' hχ.ne', Real.log_rpow hd]
      have h2 : Real.log (1 / flowLambda L β) = - Real.log d := by
        rw [one_div, Real.log_inv]
      rw [h2]
      linarith
    obtain ⟨hls2, -, hxi, -⟩ := hwin4 (atχ s) (hatχ s hs).1 hgap
    have hexp : Real.exp (-(flowTime L β - flowTime L (atχ s))) = s / χ := by
      rw [hfts, hftβ, neg_sub, Real.exp_sub, Real.exp_log hs0', Real.exp_log hχ]
    simp only [hexp] at hxi
    have hlow := (ratio_lower (mul_nonneg (xiSqReal_nonneg L β) (by positivity)) hε hxi).2
    have hsχ : d ^ (48 : ℝ) ≤ s / χ := by rw [le_div_iff₀ hχ]; exact hs.1
    have hxs : corrLength L β ^ 2 * d ^ (48 : ℝ) / 2 ≤ corrLength L (atχ s) ^ 2 := by
      rw [corrLength_sq, corrLength_sq]
      have := mul_le_mul_of_nonneg_left hsχ (xiSqReal_nonneg L β)
      linarith
    have hfts2 : entryS0 L / 2 ≤ flowTime L (atχ s) := by rw [hAB s hs]; exact (hBw s hs).2.2
    have hftsT : flowTime L (atχ s) ≤ T := by
      rw [hfts]; exact (Real.log_le_log hs0' hs.2).trans hT
    have hls : 0 < flowLambda L (atχ s) := by
      have h3 := hwin3 (atχ s) hβs hfts2 hftsT
      by_contra hneg
      have : Ct / flowLambda L (atχ s) ≤ 0 :=
        div_nonpos_of_nonneg_of_nonpos hCt.le (not_lt.mp hneg)
      linarith
    have hξs : 0 < corrLength L (atχ s) := by
      have h1 : 0 < corrLength L (atχ s) ^ 2 := lt_of_lt_of_le (by positivity) hxs
      rcases (corrLength_nonneg L (atχ s)).eq_or_lt with h | h
      · rw [← h] at h1; simp at h1
      · exact h
    have hl2 := l2_of_scaled hξs (err s A x) (fun y => (herr s hs A x y).1) (herrN s hs A x)
    refine hl2.trans (ENNReal.ofReal_le_ofReal ?_)
    exact cross_scale_real hls hls2 hξs hξ (by positivity) hd hCerr.le (by linarith) hxs
  have nE : ∀ A x, (∑' y, (∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (2 * err s A x y / χ)) ^
      (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (2 * Bs) := fun A x =>
    errE_bound hχ hx₀.le hx₀χ hBs0 (fun s y => err s A x y) (fun y => hmeas A x y)
      (fun s hs => hcross s hs A x)
  -- the factor and source are those of the decomposition
  have hfac : ∀ A x y, ∀ s ∈ Set.Icc x₀ χ, factor s A x y = E A x y s := by
    intro A x y s hs
    rw [hEdef]
    show Real.exp _ = Real.exp _
    congr 1
    refine intervalIntegral.integral_congr fun r hr => ?_
    have hr' : r ∈ Set.Icc x₀ χ := by
      rw [Set.uIcc_of_le hs.2] at hr
      exact ⟨hs.1.trans hr.1, hr.2⟩
    simp only [coeff, τ, H, hAB r hr']
  have hsrc : ∀ A x y, ∀ s ∈ Set.Icc x₀ χ, source s A x y = b A x y s := by
    intro A x y s hs
    rw [hbdef]
    simp only [source, coeff, τ, H, hAB s hs]
  have hdecβ : ∀ A x y, (twoPointOff L β A x y).toReal =
      E A x y x₀ * (twoPointOff L (atχ x₀) A x y).toReal +
        ∫ s in x₀..χ, E A x y s * b A x y s := by
    intro A x y
    have h := (hdec A x y).2
    rw [hBχ] at h
    rw [hAB x₀ hmem0]
    exact h
  have hmk : ∀ (s : ℝ) (x y : Fin 6 → ℤ),
      0 ≤ cSrc * H s ^ 4 * markedKernel L (atχ s) (y - x) := by
    intro s x y
    refine mul_nonneg (by positivity) ?_
    unfold markedKernel
    exact div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hab := fun (A : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) =>
    arm_bounds (L := L) (β := β) (b₀ := atχ x₀) hχ hx₀χ A x y
    (E A x y) (b A x y) (fun s => factor s A x y) (fun s => source s A x y)
    (fun s => cSrc * H s ^ 4 * markedKernel L (atχ s) (y - x)) (fun s => err s A x y)
    (hdec A x y).1 (hdecβ A x y) (hE A x y) (hb A x y) (hfac A x y) (hsrc A x y)
    (fun s _ => hmk s x y) (fun s hs => (herr s hs A x y).1) (fun s hs => (herr s hs A x y).2)
  -- the kernel bounds of the arms
  have h0 : ∀ A x y, arm 0 A x y ≤ (fun z => min (2 * twoPoint L (atχ x₀) z / ENNReal.ofReal χ)
      (twoPoint L β z / ENNReal.ofReal χ)) (y - x) := fun A x y => (hab A x y).1
  have h1 : ∀ i A x y, arm i A x y ≤ (fun z => twoPoint L β z / ENNReal.ofReal χ) (y - x) := by
    intro i A x y
    fin_cases i
    · exact (hab A x y).1.trans (min_le_right _ _)
    · exact (hab A x y).2.1
    · exact (hab A x y).2.2.1
  have h2 : ∀ A x y, arm 2 A x y ≤
      (fun A x y => ∫⁻ s in Set.Icc x₀ χ, ENNReal.ofReal (2 * err s A x y / χ)) A x y :=
    fun A x y => (hab A x y).2.2.2
  -- the norms of the kernels
  have hβ0 : ((atχ x₀ : ℝ≥0) : ℝ≥0∞) < criticalIntensity L :=
    lt_of_le_of_lt (by exact_mod_cast (hatχ x₀ hmem0).1) hβ
  have n1K1 : ∑' z, (fun z => twoPoint L β z / ENNReal.ofReal χ) z ≤ 1 := by
    show ∑' z, twoPoint L β z / ENNReal.ofReal χ ≤ 1
    rw [tsum_twoPoint_div hβ hχ, div_self hχ.ne', ENNReal.ofReal_one]
  have hx₀div : x₀ / χ = d ^ (48 : ℝ) := by
    show d ^ (48 : ℝ) * χ / χ = _
    field_simp
  have n1K0 : ∑' z, (fun z => min (2 * twoPoint L (atχ x₀) z / ENNReal.ofReal χ)
      (twoPoint L β z / ENNReal.ofReal χ)) z ≤ ENNReal.ofReal (2 * d ^ (48 : ℝ)) := by
    calc ∑' z, min (2 * twoPoint L (atχ x₀) z / ENNReal.ofReal χ)
          (twoPoint L β z / ENNReal.ofReal χ)
        ≤ ∑' z, 2 * (twoPoint L (atχ x₀) z / ENNReal.ofReal χ) :=
          tsum_le_tsum fun z => (min_le_left _ _).trans (le_of_eq (mul_div_assoc _ _ _))
      _ = 2 * ENNReal.ofReal (chiReal L (atχ x₀) / χ) := by
          rw [ENNReal.tsum_mul_left, tsum_twoPoint_div hβ0 hχ]
      _ = ENNReal.ofReal (2 * d ^ (48 : ℝ)) := by
          rw [(hatχ x₀ hmem0).2, hx₀div, ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]
  have n32 : (∑' z, (fun z => twoPoint L β z / ENNReal.ofReal χ) z ^ (3 / 2 : ℝ)) ^
      (1 / (3 / 2) : ℝ) ≤
      ENNReal.ofReal ((CX * d ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) / corrLength L β ^ (2 : ℝ)) := by
    have h1 := le_of_pow_three_le (mul_nonneg hCX.le (Real.rpow_nonneg hd.le _)) hEX
    rw [scaledNorm_threeHalves_eq _ (normalizedTwoPoint_nonneg L β)] at h1
    have h2 := le_ofReal_div_of_mul_le (by positivity) h1
    simp_rw [ofReal_normalizedTwoPoint hβ] at h2
    exact h2
  -- the tree norm
  set Φ := (C4 * (2 * d ^ (-4 : ℝ))) ^ (1 / 4 : ℝ) with hΦdef
  have hphi : eLpNorm (phi L β) (ENNReal.ofReal 4) (nuMeasure L β) ≤ ENNReal.ofReal Φ :=
    eLpNorm_phi_four_le hβ hLFi
      (hLF.trans (mul_le_mul_of_nonneg_left (one_add_log_pow_le hd hd1) hC4.le))
  have tree : ∀ G : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, G x < ⊤) →
      ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 *
        (∫⁻ p, testedSum G p.1 p.2 ^ m ∂rootedLaw L β) ^ (1 / (m : ℝ)) ≤
      ENNReal.ofReal (CT * Φ ^ 2 * corrLength L β ^ (3 : ℝ)) *
        (∑' z, G z ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := by
    intro G hG
    have hT' := htree G hG
    exact tree_to_square hβ hξ (m := 100000) (by norm_num) hCT.le (by positivity) hphi G
      (by rw [Nat.cast_ofNat]; exact hT')
  have hκ : ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 ≠ ⊤ :=
    ENNReal.div_ne_top ENNReal.ofReal_ne_top
      (pow_ne_zero 2 (ne_of_gt (lt_of_lt_of_le zero_lt_one (one_le_susceptibility L β))))
  have hbv : 0 ≤ (CX * d ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) / corrLength L β ^ (2 : ℝ) := by
    positivity
  have main := rows_sum_le (L := L) (β := β) (m := 100000) (by norm_num) hκ
    (cT := CT * Φ ^ 2 * corrLength L β ^ (3 : ℝ)) (by positivity) (by positivity) hbv
    (by positivity : (0 : ℝ) ≤ 2 * Bs) rfl tree (tsum_ofReal_interaction_le hL) arm _ _ _
    h0 h1 h2 (fun z => min_le_right _ _) n1K1 n1K0 n32 nE
  refine main.trans (ENNReal.ofReal_le_ofReal ?_)
  have hfin := final_real (CT := CT) (Cφ := (2 * C4) ^ (1 / 2 : ℝ)) (CB := CX ^ (1 / 3 : ℝ))
    (Ke := 2 * Cerr * 2 ^ P * 2 ^ (3 / 2 : ℝ)) hd hd1 hCT.le (by positivity) (by positivity)
    (by positivity) (le_of_eq (phi2_eq hC4.le hd)) (by positivity) le_rfl
    (by positivity : (0 : ℝ) ≤ corrLength L β ^ (2 : ℝ) *
      ((CX * d ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) / corrLength L β ^ (2 : ℝ)))
    ((bh_eq hξ).trans_le (bh_le hCX.le hd))
    (by positivity : (0 : ℝ) ≤ corrLength L β ^ (3 : ℝ) * (2 * Bs))
    (eh_le hCerr.le hd hd1 hξ hP)
  calc CT * Φ ^ 2 * corrLength L β ^ (3 : ℝ) *
        (3 * ((2 * d ^ (48 : ℝ)) ^ (1 / 2 : ℝ) *
          ((CX * d ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) / corrLength L β ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          ((CX * d ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) / corrLength L β ^ (2 : ℝ))) + 2 * (2 * Bs) +
        3 * ((2 * Bs) ^ (1 / 2 : ℝ) *
          ((CX * d ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) / corrLength L β ^ (2 : ℝ)) ^ (3 / 4 : ℝ)))
      = CT * Φ ^ 2 * (corrLength L β ^ (3 : ℝ) *
        (3 * ((2 * d ^ (48 : ℝ)) ^ (1 / 2 : ℝ) *
          ((CX * d ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) / corrLength L β ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
          ((CX * d ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) / corrLength L β ^ (2 : ℝ))) + 2 * (2 * Bs) +
        3 * ((2 * Bs) ^ (1 / 2 : ℝ) *
          ((CX * d ^ (-3 : ℝ)) ^ (1 / 3 : ℝ) / corrLength L β ^ (2 : ℝ)) ^ (3 / 4 : ℝ)))) := by
        ring
    _ = _ := by rw [scale_identity hξ hbv (by positivity)]
    _ ≤ _ := hfin
    _ ≤ C * d ^ 3 := mul_le_mul_of_nonneg_right hC (by positivity)

end Auxiliary2525
end Z6
