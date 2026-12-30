module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.StoppedRefinedPairVolumeMomentBoundAux

/-!
# Refined stopped pair volume bounds

base:moments
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary73

private theorem seed_pair_estimate {L : ℕ} {s t : ℝ≥0} (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) (i j : ℕ)
    (a b d l Cr : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hl : 0 ≤ l) (hr : 0 ≤ Cr)
    (r v : Finset Auxiliary60.Site → ℝ≥0∞)
    (hu : ∀ A, A.Nonempty → seedU L s t i A ≤ ENNReal.ofReal a + r A)
    (hw : ∀ A, A.Nonempty → seedU L s t j A ≤ ENNReal.ofReal b + v A)
    (hfin : ∀ A, A.Nonempty → seedU L s t j A ≠ ⊤)
    (hη : eta1 L s ≤ ENNReal.ofReal (2*d))
    (hmean : volumeBiasedReal L s (finLift (attachRate L s 1)) = 1)
    (h₁ : ∀ f : Set Auxiliary60.Site → ℝ≥0∞, Auxiliary60.pairEval L s (fun A _ => f A) =
      volumeBiased L s (fun A => ENNReal.ofReal (finLift (attachRate L s 1) A) * f A))
    (h₂ : ∀ f : Set Auxiliary60.Site → ℝ≥0∞, (∀ z A, f ((· + z) '' A) = f A) →
      Auxiliary60.pairEval L s (fun _ B => f B) =
      volumeBiased L s (fun A => ENNReal.ofReal (finLift (attachRate L s 1) A) * f A))
    (hnorm : eLpNorm (fun p : Set Auxiliary60.Site × Auxiliary60.Site =>
      finLift (fun A => (seedU L s t j A).toReal - 1) p.1) 1 (rootedLaw L s) ≤ ENNReal.ofReal l)
    (hr₁ : Auxiliary60.pairEval L s (Auxiliary60.pairLift fun A B => r A * seedU L s t j B) ≤ ENNReal.ofReal (Cr*d))
    (hr₂ : Auxiliary60.pairEval L s (Auxiliary60.pairLift fun A B => seedU L s t i A * v B) ≤ ENNReal.ofReal (Cr*d)) :
    let z := (volumeMoment L t (i+1)).toReal / (chiReal L t * zetaReal L t ^ i)
    Auxiliary60.pairEval L s (Auxiliary60.pairLift fun A B => seedU L s t i A * seedU L s t j B) ≤
      ENNReal.ofReal (z + Real.sqrt (2*d)*a + a*(2*l+b*(2*(2*d))) + Cr*d + Cr*d) := by
  intro z
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hzeta := one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (t : ℝ) < criticalIntensity L)
  have hχ := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (t : ℝ) < criticalIntensity L)
  have hz : 0 ≤ z := by dsimp only [z]; positivity
  let u := seedU L s t i
  let w := seedU L s t j
  let A := ENNReal.ofReal a
  let B := ENNReal.ofReal b
  have hleft := cap_left_le L s (fun F => min (u F) A)
  rw [h₁] at hleft
  have hrate := rate_norm hs hmean (mul_nonneg (by norm_num) hd) hη
  have hcap := hleft.trans (capped_marginal hs u A _ hrate)
  rw [show volumeBiased L s (finLift u) = ENNReal.ofReal z from seedU_mean hst ht i] at hcap
  let g (F : Finset Auxiliary60.Site) := min (w F - 1) B
  have hright := excess_right_le L s g g (fun _ _ => rfl)
  have hshift : ∀ z K, finLift g ((· + z) '' K) = finLift g K := by
    apply Auxiliary60.lift_shift
    intro x F
    simp only [g, w, seedU_shift]
  rw [h₂ _ hshift] at hright
  have hexc := hright.trans (capped_excess hs w B _ hfin hmean hnorm)
  have htail := hexc.trans (add_le_add le_rfl
    (mul_le_mul_right (mul_le_mul_right hη _) _))
  have hsplit := pair_product_split hs u w r v A B ENNReal.ofReal_ne_top hu hw
  have hfinal := hsplit.trans (add_le_add (add_le_add (add_le_add hcap (mul_le_mul_right htail _)) hr₁) hr₂)
  simpa (disch := positivity) only [A, B, ENNReal.ofReal_add, ENNReal.ofReal_mul, ENNReal.ofReal_ofNat]
    using hfinal

private theorem small_window_ratio (w : ℝ) : ∃ r > 0, ∀ d : ℝ, 0 < d → d < r →
    |w * d * Real.log (1 / d)| < 1/2 := by
  have hc : Continuous (fun d : ℝ => w * (d * Real.log d)) := continuous_const.mul Real.continuous_mul_log
  obtain ⟨r, hr, h⟩ := (Metric.continuousAt_iff.mp (hc.continuousAt (x := 0))) (1/2) (by norm_num)
  refine ⟨r, hr, fun d hd hdr => ?_⟩
  have hdist : dist d 0 < r := by simpa [Real.dist_eq, abs_of_pos hd] using hdr
  simpa [Real.dist_eq, one_div, Real.log_inv, mul_assoc] using h hdist

private theorem simplified_error {d G W c : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hW : 0 ≤ W) (hc : 0 < c) (hG : c/2 * d ^ (0.287 : ℝ) ≤ G) :
    let h := W * Real.log (1/d)
    (1+h)*Real.sqrt d/G + d/G^2 + h*d ≤
      ((1+100*W)*(2/c) + (2/c)^2 + 100*W) * d ^ (1/5 : ℝ) := by
  intro h
  let x := d ^ (-0.01 : ℝ)
  let y := d ^ (-0.287 : ℝ)
  have hx : 1 ≤ x := by
    simpa only [Real.rpow_zero] using Real.rpow_le_rpow_of_exponent_ge hd hd₁ (show (-0.01 : ℝ) ≤ 0 by norm_num)
  have hx₀ : 0 ≤ x := zero_le_one.trans hx
  have hy : 0 ≤ y := Real.rpow_nonneg hd.le _
  have hlog : Real.log (1/d) ≤ 100*x := by
    have hh := Real.log_le_rpow_div (show 0 ≤ 1/d by positivity) (show (0:ℝ) < 0.01 by norm_num)
    simpa [show (0.01 : ℝ)⁻¹ = 100 by norm_num, x, one_div, Real.inv_rpow hd.le, Real.rpow_neg hd.le, div_eq_mul_inv, mul_comm] using hh
  have hh : h ≤ 100*W*x := by
    dsimp only [h]; calc
      _ ≤ W*(100*x) := mul_le_mul_of_nonneg_left hlog hW
      _ = _ := by ring
  have hh' : 1+h ≤ (1+100*W)*x := by linarith only [hx, hh]
  have hg₀ := lt_of_lt_of_le (mul_pos (by positivity) (Real.rpow_pos_of_pos hd _)) hG
  have hinv : G⁻¹ ≤ (2/c)*y := by
    have hp := inv_anti₀ (show 0 < c/2 * d^(0.287:ℝ) by positivity) hG
    convert hp using 1; simp [y, Real.rpow_neg hd.le, div_eq_mul_inv, mul_comm]
  have h₁ : x * Real.sqrt d * y ≤ d ^ (1/5 : ℝ) := by
    rw [Real.sqrt_eq_rpow]
    dsimp only [x, y]
    rw [← Real.rpow_add hd, ← Real.rpow_add hd]
    apply Real.rpow_le_rpow_of_exponent_ge hd hd₁
    norm_num
  have h₂ : d*y^2 ≤ d ^ (1/5 : ℝ) := by
    dsimp only [y]
    conv_lhs => lhs; rw [← Real.rpow_one d]
    rw [sq, ← Real.rpow_add hd, ← Real.rpow_add hd]
    apply Real.rpow_le_rpow_of_exponent_ge hd hd₁
    norm_num
  have h₃ : x*d ≤ d^(1/5 : ℝ) := by
    dsimp only [x]
    conv_lhs => rhs; rw [← Real.rpow_one d]
    rw [← Real.rpow_add hd]
    apply Real.rpow_le_rpow_of_exponent_ge hd hd₁
    norm_num
  have hbase : 0 ≤ 1+h := by
    dsimp only [h]; exact add_nonneg zero_le_one (mul_nonneg hW (Real.log_nonneg ((one_le_div hd).mpr hd₁)))
  calc
    _ ≤ ((1+100*W)*x)*Real.sqrt d*((2/c)*y) + d*((2/c)*y)^2 + (100*W*x)*d := by
      simp only [div_eq_mul_inv, ← inv_pow]
      gcongr <;> exact hinv
    _ = ((1+100*W)*(2/c))*(x*Real.sqrt d*y) + (2/c)^2*(d*y^2) + (100*W)*(x*d) := by ring
    _ ≤ _ := by
      simpa only [add_mul] using add_le_add (add_le_add
        (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ (1+100*W)*(2/c) by positivity))
        (mul_le_mul_of_nonneg_left h₂ (sq_nonneg (2/c))))
        (mul_le_mul_of_nonneg_left h₃ (show 0 ≤ 100*W by positivity))

private theorem exp_lookback_le {d W : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hW : 1 ≤ W) :
    Real.exp (-(W*Real.log (1/d))/2) ≤ Real.sqrt d := by
  rw [one_div, Real.log_inv, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hd]
  apply Real.exp_le_exp.mpr
  nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hW) (Real.log_nonpos hd.le hd₁)]

private theorem scalar_pair_estimate {ρ z d G h S Cm Cw Cr a b : ℝ}
    (hz : 0 ≤ z) (hd : 0 < d) (hG : 0 < G) (hh : 0 ≤ h)
    (hS : 0 ≤ S) (hm : 0 ≤ Cm) (hw : 0 ≤ Cw) (hr : 0 ≤ Cr)
    (hρ₂ : ρ ≤ 2) (hρ' : ρ ≤ 1+Cw*h*d)
    (ha : 0 ≤ a) (ha' : a ≤ S/G*z) (hb : 0 ≤ b) (hb' : b ≤ S/G) :
    let l := (2+Cm)*(1+h)*Real.sqrt d
    let B := Cw + 4*S + 4*S*(2+Cm) + 8*S^2 + 4*Cr + 1
    let err := (1+h)*Real.sqrt d/G + d/G^2 + h*d
    ρ*(z + Real.sqrt (2*d)*a + a*(2*l + b*(2*(2*d))) + Cr*d + Cr*d) ≤
      (1+B*err)*z + B*d := by
  intro l B err
  have hl : 0 ≤ l := by dsimp only [l]; positivity
  have hk : Real.sqrt (2*d) ≤ 2*Real.sqrt d := by
    rw [Real.sqrt_mul (by norm_num)]
    gcongr
    norm_num
  let x := (1+h)*Real.sqrt d/G
  let y := d/G^2
  let t := h*d
  have hx : 0 ≤ x := by dsimp only [x]; positivity
  have hy : 0 ≤ y := by dsimp only [y]; positivity
  have ht : 0 ≤ t := mul_nonneg hh hd.le
  have hsqrt : Real.sqrt d ≤ (1+h)*Real.sqrt d := by
    nlinarith only [mul_nonneg hh (Real.sqrt_nonneg d)]
  have herrs : x ≤ err ∧ y ≤ err ∧ t ≤ err := by
    change x ≤ x+y+t ∧ y ≤ x+y+t ∧ t ≤ x+y+t
    exact ⟨by linarith only [hy,ht], by linarith only [hx,ht], by linarith only [hx,hy]⟩
  calc
    _ = ρ*z + ρ*(Real.sqrt (2*d)*a + a*(2*l+b*(2*(2*d))) + Cr*d + Cr*d) := by ring
    _ ≤ (1+Cw*h*d)*z + 2*((2*((1+h)*Real.sqrt d))*(S/G*z) +
        (S/G*z)*(2*l+(S/G)*(2*(2*d))) + Cr*d + Cr*d) := by
      gcongr
      exact hk.trans (mul_le_mul_of_nonneg_left hsqrt (by norm_num))
    _ = (1+Cw*t+4*S*x+4*S*(2+Cm)*x+8*S^2*y)*z + (4*Cr)*d := by
      dsimp only [t,x,y,l]; ring
    _ ≤ (1 + Cw*err + 4*S*err + 4*S*(2+Cm)*err + 8*S^2*err)*z + B*d := by
      have hB₄ : 4*Cr ≤ B := by
        dsimp only [B]; nlinarith only [hw,hS,mul_nonneg hS hm,sq_nonneg S]
      gcongr <;> first | exact herrs.1 | exact herrs.2.1 | exact herrs.2.2
    _ ≤ _ := by
      have he : 0 ≤ err := hx.trans herrs.1
      apply add_le_add_left
      apply mul_le_mul_of_nonneg_right _ hz
      dsimp only [B]; nlinarith only [mul_nonneg hr he, he]

private theorem scale_window_facts {L : ℕ} (hL₁ : 1 ≤ L)
    {βs βt : ℝ≥0} {T c Ct Cw W r₀ δ M c₀ : ℝ} {K K' : ℕ → ℝ}
    (hc : 0 < c) (hCt : 0 < Ct) (hr₀ : 0 < r₀) (hCw : 0 < Cw) (hWone : 1 ≤ W)
    (H : EntryHistory L δ M c₀ K K' T) (hβt : (βt : ℝ≥0∞) < criticalIntensity L)
    (ht : entryS0 L ≤ flowTime L βt) (hT : flowTime L βt ≤ T)
    (hlog : 32*Ct + Ct/r₀ + 2 ≤ Real.log (rangeCount L))
    (hsmall : ∀ d : ℝ, 0 < d → d < r₀ → |Cw*d*Real.log (1/d)| < 1/2) :
    let d := flowLambda L βt
    let h := W*Real.log (1/d)
    let s := flowTime L βt - h
    let G := flowG L βs
    flowTime L βs = s →
    (∃ b : ℝ≥0, b ≤ βt ∧ entryS0 L/2 ≤ flowTime L b ∧ flowTime L b = s) →
    (∀ b : ℝ≥0, b ≤ βt → flowTime L βt - flowTime L b ≤ h →
      flowLambda L b ≤ 2*d ∧ |flowG L b/flowG L βt-1| ≤ Cw*d*Real.log (1/d)) →
    (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L → entryS0 L/2 ≤ flowTime L b →
      flowTime L b ≤ T → 1/2 ≤ (b : ℝ) ∧ flowTime L b ≤ Ct/flowLambda L b ∧
        c * flowLambda L b ^ (0.287 : ℝ) ≤ flowG L b) →
    entryS0 L/2 ≤ flowTime L βt ∧ βs ≤ βt ∧ (βs : ℝ≥0∞) < criticalIntensity L ∧
    0 < d ∧ d < 1/16 ∧ 0 < h ∧ 0 < G ∧ eta1 L βs ≤ ENNReal.ofReal (2*d) ∧
    G/flowG L βt ≤ 2 ∧ G/flowG L βt ≤ 1+Cw*h*d ∧ c/2*d^(0.287:ℝ) ≤ G := by
  intro d h s G hs hex hwin hdata
  have hhalf : 0 < entryS0 L / 2 := by
    rw [entryS0_eq]
    exact div_pos (sq_pos_of_pos (by linarith only [hlog, div_pos hCt hr₀, hCt])) (by norm_num)
  have ht₀ : entryS0 L / 2 ≤ flowTime L βt := by linarith
  have hwt := hdata βt hβt ht₀ hT
  have hd : 0 < d := flowLambda_pos hL₁ (by linarith only [hwt.1])
    (by rwa [ENNReal.ofReal_coe_nnreal])
  have htime := (le_div_iff₀ hd).mp hwt.2.1
  have htimeBig : 16*Ct + Ct/r₀ < flowTime L βt := by
    rw [entryS0_eq] at ht
    nlinarith only [hlog, ht, hCt, div_pos hCt hr₀, sq_nonneg (Real.log (rangeCount L))]
  have hbig : 16*Ct < flowTime L βt := by linarith only [htimeBig, div_pos hCt hr₀]
  have hdr : d < r₀ := by
    have hh := (div_lt_iff₀ hr₀).mp (show Ct/r₀ < flowTime L βt by linarith only [htimeBig,hCt])
    by_contra! hn
    nlinarith only [hh, htime, mul_nonneg (sub_nonneg.mpr hn) (hhalf.le.trans ht₀)]
  have hds : d < 1 / 16 := by
    by_contra! hn
    nlinarith only [htime,hbig,mul_nonneg (sub_nonneg.mpr hn) (hhalf.le.trans ht₀)]
  have hpos : 0 < h := by
    apply mul_pos (zero_lt_one.trans_le hWone)
    exact Real.log_pos ((lt_div_iff₀ hd).mpr (by linarith))
  obtain ⟨b, hbt, hbhalf, hbs⟩ := hex
  have hs₀ : entryS0 L / 2 ≤ flowTime L βs := by linarith only [hbhalf, hbs, hs]
  have hsχ : susceptibility L βs ≠ ⊤ := by
    intro hz
    rw [flowTime, chiReal_coe, hz, ENNReal.toReal_top, Real.log_zero] at hs₀
    linarith
  have hst : βs ≤ βt := by
    by_contra! hlt
    have hχ := ENNReal.toReal_mono hsχ (susceptibility_mono L hlt.le)
    have htt := Real.log_le_log (chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal] :
      ENNReal.ofReal (βt : ℝ) < criticalIntensity L)) (by simpa only [chiReal_coe] using hχ)
    rw [← chiReal_coe] at htt
    change flowTime L βt ≤ flowTime L βs at htt
    dsimp only [s] at hs
    linarith
  have hβs := (ENNReal.coe_le_coe.mpr hst).trans_lt hβt
  have hwindow := hwin βs hst
    (show flowTime L βt - flowTime L βs ≤ W * Real.log (1 / d) by change _ ≤ h; dsimp only [s] at hs; linarith only [hs])
  have hsT : flowTime L βs ≤ T := by dsimp only [s] at hs; linarith
  have hws := hdata βs hβs hs₀ hsT
  have hG : 0 < G := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos
    (flowLambda_pos hL₁ (by linarith only [hws.1]) (by rwa [ENNReal.ofReal_coe_nnreal])) _)) hws.2.2
  have hη : eta1 L βs ≤ ENNReal.ofReal (2*d) := by
    have hpb := H.1.2.2.2 βs βs.coe_nonneg (by rwa [ENNReal.ofReal_coe_nnreal]) hs₀ hsT
    have he := le_trans (le_add_right (le_add_right le_rfl)) hpb.2.2.2.1
    apply le_trans _ (ENNReal.ofReal_le_ofReal hwindow.1)
    simpa only [Real.toNNReal_coe] using he
  have hsmall' := hsmall d hd hdr
  let ρ := G/flowG L βt
  have hGt : 0 < flowG L βt := lt_of_lt_of_le (mul_pos hc (Real.rpow_pos_of_pos hd _)) hwt.2.2
  have hr₁ : |ρ-1| ≤ Cw*d*Real.log (1/d) := hwindow.2
  have hr₂ : ρ ≤ 2 := by linarith only [(abs_le.mp hr₁).2, (abs_lt.mp hsmall').2]
  have hr₃ : 1/2 ≤ ρ := by linarith only [(abs_le.mp hr₁).1, (abs_lt.mp hsmall').2]
  have hlo : Real.log (1/d) ≤ h := le_mul_of_one_le_left
    (Real.log_nonneg ((one_le_div hd).mpr (by linarith only [hds]))) hWone
  have hr₄ : ρ ≤ 1+Cw*h*d := by
    have hh := mul_le_mul_of_nonneg_left hlo (mul_nonneg hCw.le hd.le)
    linarith only [(abs_le.mp hr₁).2, hh]
  have hscale : c/2 * d^(0.287:ℝ) ≤ G := by
    have hh := (le_div_iff₀ hGt).mp hr₃
    linarith only [hh, hwt.2.2]
  exact ⟨ht₀, hst, hβs, hd, hds, hpos, hG, hη, hr₂, hr₄, hscale⟩

set_option linter.unusedVariables false in
/-- base:moments -/
theorem stopped_refined_pair_volume_moment_bound_of_inputs
    (h_stopped_single_future_volume_mark_evolution : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      ∀ βs : ℝ≥0, flowTime L βs = s →
        let Site := Fin 6 → ℤ
        let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
        let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
          susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
            ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
        let D := fun (b c : ℝ≥0) => (seedSpatialMoment L b c 0)
        let P := fun (b c : ℝ≥0) (f : Set Site → ℝ) (A : Finset Site) =>
          (chiReal L b / (chiReal L c * A.card)) *
            ∫ q, ((later A q).encard : ℝ≥0∞).toReal * f (later A q) ∂seedLaw b c
        let err := fun (b : ℝ≥0) => finLift (fun A => attachRate L b 2 A - 1 +
          2 * normalizedVolume L b (A : Set Site) * (attachRate L b 1 A - 1))
        let U1 := fun c A => (U βs c 1 A).toReal
        let D0 := fun c A => (D βs c A).toReal
        (∀ βl : ℝ≥0, βs ≤ βl → βl ≤ βt →
          (∀ A : Finset Site, A.Nonempty →
            U βs βl 1 A < ⊤ ∧
            Integrable (fun q => ((later A q).encard : ℝ≥0∞).toReal * err βl (later A q))
              (seedLaw βs βl) ∧
            HasDerivWithinAt (fun b : ℝ => U1 b.toNNReal A)
              (flowG L βl * chiReal L βl *
                (D0 βl A + P βs βl (err βl) A - (1 + vRate L βl) * U1 βl A))
              (Set.Ici (βs : ℝ)) (βl : ℝ)) ∧
          eLpNorm (fun q => finLift (P βs βl (err βl)) q.1) 1 (rootedLaw L βs) ≤
            ENNReal.ofReal (C * Real.sqrt d)) ∧
        eLpNorm (fun q => finLift (fun A => U1 βt A - 1) q.1) 1 (rootedLaw L βs) ≤
          ENNReal.ofReal (2 * Real.exp (-h / 2) + C * (1 + h) * Real.sqrt d) ∧
        eLpNorm (fun q => finLift (fun A => D0 βt A - 1) q.1) 1 (rootedLaw L βs) ≤
          ENNReal.ofReal (C * (1 + h) * Real.sqrt d))
    (h_future_volume_pair_moment_upper : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      ∀ βs : ℝ≥0, flowTime L βs = s →
        let Site := Fin 6 → ℤ
        let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
        let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
          susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
            ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
        let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
          rootBracket L b (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
        let Efin := fun b (f : Finset Site → Finset Site → ℝ≥0∞) =>
          E b (fun A B => finLift (fun A' => finLift (f A') B) A)
        let moment := fun b i j =>
          E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
            (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
        ∀ i j : ℕ,
          Efin βs (fun A B => U βs βt i A * U βs βt j B) < ⊤ ∧
          moment βt i j ≤ ENNReal.ofReal (flowG L βs / flowG L βt) *
            Efin βs (fun A B => U βs βt i A * U βs βt j B))
    (h_future_seed_volume_moment_bound : ∀ (n i : ℕ) (hi : i < n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      ∀ βs : ℝ≥0, flowTime L βs = s →
        let Site := Fin 6 → ℤ
        let z := fun (b : ℝ≥0) k =>
          (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
        let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
        let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
          susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
            ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
        ∀ A : Finset Site, A.Nonempty →
          let G := flowG L βs
          let Z := normalizedVolume L βs (A : Set Site)
          U βs βt i A ≤ ENNReal.ofReal (C / G * z βt (i + 1) +
            C * d ^ (10 * (n + 1)) / G ^ (2 * i + 2) * (1 + Z ^ i)))
    (h_future_seed_moment_remainder_pairs : ∀ (n : ℕ) (Cs : ℕ → ℝ) (hCs : ∀ i, i < n → 0 < Cs i)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      ∀ βs : ℝ≥0, flowTime L βs = s →
        let Site := Fin 6 → ℤ
        let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
        let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
          ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
        let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
          susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
            ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
        let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
          rootBracket L b (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
        let Efin := fun b (f : Finset Site → Finset Site → ℝ≥0∞) =>
          E b (fun A B => finLift (fun A' => finLift (f A') B) A)
        let G := flowG L βs
        let R := fun i (A : Finset Site) => ENNReal.ofReal
          (Cs i * d ^ (10 * (n + 1)) / G ^ (2 * i + 2) *
            (1 + normalizedVolume L βs (A : Set Site) ^ i))
        ∀ i : ℕ, i < n →
          Efin βs (fun A _ => R i A) ≤ ENNReal.ofReal (C * d) ∧
          Efin βs (fun _ B => R i B) ≤ ENNReal.ofReal (C * d) ∧
          ∀ j : ℕ, j < n →
            Efin βs (fun A B => R i A * U βs βt j B) ≤ ENNReal.ofReal (C * d) ∧
            Efin βs (fun A B => U βs βt j A * R i B) ≤ ENNReal.ofReal (C * d))
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (∀ k : ℕ, 1 ≤ k →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
        ((rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
        (Set.Ici 0) β) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
    vRate L β = 3 * vbCov L β (attachRate L β 1)
      (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let d := flowLambda L βt
      let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
      let s := flowTime L βt - h
      ∀ βs : ℝ≥0, flowTime L βs = s →
        let Site := Fin 6 → ℤ
        let z := fun (b : ℝ≥0) k =>
          (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
        let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
          rootBracket L b (fun ω A =>
            ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
        let moment := fun b i j =>
          E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
            (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
        let G := flowG L βs
        let err := (1 + h) * Real.sqrt d / G + d / G ^ 2 + h * d
        E βs (fun A _ => finLift (fun F => if 2 < attachRate L βs 1 F then 1 else 0) A) ≤ 2 * eta1 L βs ∧
        ∀ (i j : ℕ), i < n → j ≤ 1 →
          moment βt i j ≤ ENNReal.ofReal ((1 + C * err) * z βt (i + 1) + C * d) ∧
          moment βt i j ≤ ENNReal.ofReal ((1 + C * d ^ (1 / 5 : ℝ)) * z βt (i + 1) + C * d) := by
  classical
  obtain ⟨Cm, hCm, Lm, hmarksAll⟩ := h_stopped_single_future_volume_mark_evolution n δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Lp, hp⟩ := h_future_volume_pair_moment_upper n δ M c₀ K K' hc₀ hc₀1
  have hseed (i : Fin n) := h_future_seed_volume_moment_bound n i i.isLt δ M c₀ K K' hc₀ hc₀1
  choose Cs hCs Ls hLs using hseed
  let Cseed (i : ℕ) := if hi : i < n then Cs ⟨i, hi⟩ else 1
  have hCseed (i : ℕ) (hi : i < n) : 0 < Cseed i := by
    simpa [Cseed, hi] using hCs ⟨i, hi⟩
  obtain ⟨Cr, hCr, Lr, hr⟩ :=
    h_future_seed_moment_remainder_pairs n Cseed hCseed δ M c₀ K K' hc₀ hc₀1
  let W := 10 * ((n : ℝ) + 1)
  have hW : 0 ≤ W := by dsimp [W]; positivity
  obtain ⟨c, hc, Ct, hCt, Cw, hCw, Ca, hCa, Lw, hw⟩ :=
    h_stopped_scale_window W 1 hW (by norm_num) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨r₀, hr₀, hsmall⟩ := small_window_ratio Cw
  obtain ⟨m, hm⟩ := Filter.eventually_atTop.mp
    (Filter.tendsto_atTop.mp tendsto_log_rangeCount (32 * Ct + Ct/r₀ + 2))
  let S := 1 + ∑ i : Fin n, Cs i
  let B := Cw + 4*S + 4*S*(2+Cm) + 8*S^2 + 4*Cr + 1
  let E₀ := (1+100*W)*(2/c) + (2/c)^2 + 100*W
  let C := B*(1+E₀)
  have hS : 0 ≤ S := by
    exact add_nonneg zero_le_one (Finset.sum_nonneg fun i _ => (hCs i).le)
  have hB : 0 < B := by dsimp only [B]; positivity
  have hE₀ : 0 ≤ E₀ := by dsimp only [E₀]; positivity
  have hBC : B ≤ C := by dsimp only [C]; nlinarith only [mul_nonneg hB.le hE₀]
  refine ⟨C, by dsimp only [C]; positivity, max 1 (max (Finset.univ.sup Ls) (max Lm (max Lp (max Lr (max Lw m))))), ?_⟩
  intro L hL T H βt hβt ht hT d h s βs hs Site z E moment G err
  have hmarks := hmarksAll L (by omega) T H βt hβt ht hT βs hs
  have hp' := hp L (by omega) T H βt hβt ht hT βs hs
  have hr' := hr L (by omega) T H βt hβt ht hT βs hs
  have hw' := hw L (by omega) T H
  have hu (k : Fin n) := hLs k L
    (le_trans (Finset.le_sup (f := Ls) (Finset.mem_univ k)) (by omega)) T H βt hβt ht hT βs hs
  have hL₁ : 1 ≤ L := by omega
  have hlog := hm L (by omega)
  have hWone : 1 ≤ W := by dsimp only [W]; linarith only [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨ht₀, hst, hβs, hd, hds, hpos, hG, hη, hr₂, hr₄, hscale⟩ :=
    scale_window_facts hL₁ hc hCt hr₀ hCw hWone H hβt ht hT hlog hsmall hs
      (hw'.2.1 βt hβt ht hT).2.2.2.2
      (fun b hbt htime => let hh := (hw'.2.1 βt hβt ht hT).2.2.2.1 b hbt htime; ⟨hh.1, hh.2.1⟩)
      (fun b hb hs₀ hsT => let hh := hw'.2.2 b hb hs₀ hsT; ⟨hh.1, hh.2.2.1, hh.2.2.2.1⟩)
  have hgen := h_moment_generator L hL₁ βs hβs
  constructor
  · dsimp only [E]
    rw [hgen.2.2.1]
    have hden : 0 < flowG L βs * chiReal L βs ^ 2 :=
      mul_pos hG (pow_pos (chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])) _)
    rw [mul_comm, ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hden).ne'
      ENNReal.ofReal_ne_top]
    exact biased_tail_weight_le hβs hgen.2.1
  · intro i j hi hj
    have hgenT := h_moment_generator L hL₁ βt hβt
    have hGt := Auxiliary49.flowG_pos_of_mean_one hβt hgenT.2.1
    have hχt := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal] :
      ENNReal.ofReal (βt : ℝ) < criticalIntensity L)
    have herr : 0 ≤ err := by dsimp only [err]; positivity
    have hC : 0 ≤ C := hB.le.trans hBC
    -- This also covers n = 1, where the seed estimate is unavailable for j = 1.
    by_cases hi₀ : i = 0
    · subst i
      have hsub : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by rwa [ENNReal.ofReal_coe_nnreal]
      obtain ⟨_, hδ, _, hpb⟩ := H.1
      have hvb := (hpb _ βt.coe_nonneg hsub ht₀ hT).2.1
      have hvneg : vRate L βt ≤ 0 := by
        have hle := (abs_le.mp hvb).2
        simpa using (div_le_iff₀ hd).mp (show vRate L βt / d ≤ 0 by linarith only [hle, hδ])
      have hz : z βt (0 + 1) = 1 := by
        simp [z, volumeMoment_one, chiReal_coe, (ENNReal.toReal_pos
          (zero_lt_one.trans_le (one_le_susceptibility L βt)).ne' (susceptibility_lt_top hβt).ne).ne']
      have hm₀ : moment βt 0 j ≤ 1 := by
        dsimp only [moment, E]
        simp only [pow_zero, one_mul]
        let f := fun A : Set Auxiliary60.Site => ENNReal.ofReal (normalizedVolume L βt A) ^ j
        have hf (x : Auxiliary60.Site) (A : Set Auxiliary60.Site) : f ((· + x) '' A) = f A := by
          simp only [f, normalizedVolume, (add_left_injective x).encard_image]
        rw [hgenT.2.2.2.1 f hf]
        have hden := mul_pos hGt (pow_pos hχt 2)
        rw [mul_comm, ENNReal.mul_div_cancel_right (ENNReal.ofReal_pos.mpr hden).ne' ENNReal.ofReal_ne_top]
        exact zero_order_marginal hL₁ hβt hgenT.2.1 hgenT.2.2.2.2.2 hvneg j hj
      rw [hz]
      have step (x : ℝ) (hx : 0 ≤ x) : (1 : ℝ) ≤ (1 + C * x) * 1 + C * d := by
        rw [mul_one]
        exact (le_add_of_nonneg_right (mul_nonneg hC hx)).trans
          (le_add_of_nonneg_right (mul_nonneg hC hd.le))
      exact ⟨hm₀.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (step err herr)),
        hm₀.trans (by rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (step _ (Real.rpow_nonneg hd.le _)))⟩
    · have hjn : j < n := by omega
      let U := seedU L βs βt
      let R (k : ℕ) (A : Finset Site) := ENNReal.ofReal
        (Cseed k * d ^ (10*(n+1)) / G^(2*k+2) * (1 + normalizedVolume L βs (A : Set Site)^k))
      let cap (k : ℕ) := Cseed k/G*z βt (k+1)
      have hζ : 0 < zetaReal L βt := zero_lt_one.trans_le (one_le_zetaReal
        (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (βt : ℝ) < criticalIntensity L))
      have hz (k : ℕ) : 0 ≤ z βt (k+1) := by dsimp only [z]; positivity
      have ha (k : ℕ) (hk : k < n) : 0 ≤ cap k := mul_nonneg (div_nonneg (hCseed k hk).le hG.le) (hz k)
      have hbound (k : ℕ) (hk : k < n) (A : Finset Site) (hA : A.Nonempty) :
          U k A ≤ ENNReal.ofReal (cap k) + R k A := by
        have hh := hu ⟨k,hk⟩ A hA
        have hZ : 0 ≤ normalizedVolume L βs (A : Set Site) :=
          div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (one_le_zetaReal
            (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (βs : ℝ) < criticalIntensity L)))
        have hR₀ : 0 ≤ Cseed k * d ^ (10*(n+1)) / G^(2*k+2) * (1 + normalizedVolume L βs (A : Set Site)^k) := by
          have := hCseed k hk; positivity
        rw [← ENNReal.ofReal_add (ha k hk) hR₀]
        dsimp only [cap]
        rw [show Cseed k = Cs ⟨k,hk⟩ from dite_eq_left hk]
        exact hh
      have hden := ENNReal.ofReal_pos.mpr (mul_pos hG (pow_pos (chiReal_pos
        (by rwa [ENNReal.ofReal_coe_nnreal] : ENNReal.ofReal (βs : ℝ) < criticalIntensity L)) 2))
      let l := (2+Cm)*(1+h)*Real.sqrt d
      have hl : 0 ≤ l := by dsimp only [l]; positivity
      have hnorm : eLpNorm (fun p : Set Site × Site => finLift (fun A => (U j A).toReal - 1) p.1)
          1 (rootedLaw L βs) ≤ ENNReal.ofReal l := by
        have hex : Real.exp (-h/2) ≤ Real.sqrt d :=
          exp_lookback_le hd (by linarith only [hds]) hWone
        interval_cases j
        · rw [show U 0 = seedU L βs βt 0 from rfl, norm_seed_zero]
          apply hmarks.2.2.trans (ENNReal.ofReal_le_ofReal ?_)
          dsimp only [l]
          nlinarith only [Real.sqrt_nonneg d, mul_nonneg hpos.le (Real.sqrt_nonneg d)]
        · apply hmarks.2.1.trans (ENNReal.ofReal_le_ofReal ?_)
          dsimp only [l]
          nlinarith only [hex, mul_nonneg hpos.le (Real.sqrt_nonneg d)]
      have hpair := seed_pair_estimate hst hβt i j (cap i) (cap j) d l Cr (ha i hi) (ha j hjn)
        hd.le hl hCr.le (R i) (R j) (hbound i hi) (hbound j hjn)
        (fun A hA => ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, ENNReal.ofReal_ne_top⟩)
          (hbound j hjn A hA)) hη hgen.2.1
        (fun f => Auxiliary60.normalize_pair_marginal hden.ne' ENNReal.ofReal_ne_top (hgen.2.2.1 f))
        (fun f hf => Auxiliary60.normalize_pair_marginal hden.ne' ENNReal.ofReal_ne_top (hgen.2.2.2.1 f hf))
        hnorm ((hr' i hi).2.2 j hjn).1 ((hr' j hjn).2.2 i hi).2
      let ρ := G/flowG L βt
      have hρ : 0 < ρ := div_pos hG hGt
      have hcS (k : ℕ) (hk : k < n) : Cseed k ≤ S := by
        have he := Finset.single_le_sum (f := Cs) (fun k _ => (hCs k).le) (Finset.mem_univ (⟨k,hk⟩ : Fin n))
        simp only [Cseed, dite_eq_left hk, S]
        linarith only [he]
      have hzj : z βt (j+1) = 1 := by
        interval_cases j
        · simp [z, volumeMoment_one, chiReal_coe, (ENNReal.toReal_pos
            (zero_lt_one.trans_le (one_le_susceptibility L βt)).ne' (susceptibility_lt_top hβt).ne).ne']
        · change (volumeMoment L βt 2).toReal / (chiReal L βt * zetaReal L βt ^ 1) = 1
          rw [volumeMoment_two, volumeSecondMoment_toReal_eq hβt, pow_one, div_self (mul_pos hχt hζ).ne']
      have ha' : cap i ≤ S/G*z βt (i+1) := mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right (hcS i hi) hG.le) (hz i)
      have hb' : cap j ≤ S/G := by
        dsimp only [cap]; rw [hzj,mul_one]; exact div_le_div_of_nonneg_right (hcS j hjn) hG.le
      have hscalar := scalar_pair_estimate (hz i) hd hG hpos.le hS hCm.le hCw.le hCr.le
        hr₂ hr₄ (ha i hi) ha' (ha j hjn) hb'
      have hraw := (hp' i j).2.trans (mul_le_mul_right hpair (ENNReal.ofReal ρ))
      rw [← ENNReal.ofReal_mul hρ.le] at hraw
      have he₁ : moment βt i j ≤ ENNReal.ofReal ((1+B*err)*z βt (i+1)+B*d) := by
        simpa only [Nat.add_sub_cancel] using hraw.trans (ENNReal.ofReal_le_ofReal hscalar)
      have he₂ : err ≤ E₀ * d^(1/5:ℝ) := simplified_error hd (by linarith only [hds]) hW hc hscale
      constructor
      · apply he₁.trans (ENNReal.ofReal_le_ofReal ?_)
        gcongr
      · apply he₁.trans (ENNReal.ofReal_le_ofReal ?_)
        have hBE : B*E₀ ≤ C := by dsimp only [C]; linarith only [hB]
        have hmul : B*err ≤ C*d^(1/5:ℝ) := calc
          _ ≤ B*(E₀*d^(1/5:ℝ)) := mul_le_mul_of_nonneg_left he₂ hB.le
          _ = B*E₀*d^(1/5:ℝ) := (mul_assoc _ _ _).symm
          _ ≤ _ := mul_le_mul_of_nonneg_right hBE (Real.rpow_nonneg hd.le _)
        gcongr

end Z6

end
