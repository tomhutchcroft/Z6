module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Foundations.FlowVariables

/-! # Intensity difference on the common-boundary window -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private theorem window_chi_mono {L : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : chiReal L a ≤ chiReal L b :=
  ENNReal.toReal_mono (susceptibility_lt_top hb).ne
    (susceptibility_mono L (Real.toNNReal_le_toNNReal hab))

private theorem window_time_mono {L : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : flowTime L a ≤ flowTime L b :=
  Real.log_le_log (chiReal_pos ((ENNReal.ofReal_le_ofReal hab).trans_lt hb))
    (window_chi_mono hab hb)

private theorem window_time_derivative {L : ℕ} {f : ℝ → ℝ} {x : ℝ}
    (hx : 0 < x) (hc : ENNReal.ofReal x < criticalIntensity L) (hf : timeDeriv L f x ≠ 0) :
    HasDerivAt f (timeDeriv L f x * (flowG L x * chiReal L x)) x := by
  rw [timeDeriv_eq _ hx.le hc, derivWithin_of_mem_nhds (Ici_mem_nhds hx)] at hf ⊢
  have hder : deriv f x ≠ 0 := fun hz => hf (by rw [hz, zero_div])
  have hclock : flowG L x * chiReal L x ≠ 0 := fun hz => hf (by rw [hz, div_zero])
  rw [div_mul_cancel₀ _ hclock]
  exact (differentiableAt_of_deriv_ne_zero hder).hasDerivAt

private theorem window_point {L : ℕ} {x δ : ℝ} (hL : 1 ≤ L) (hx : 0 < x)
    (hc : ENNReal.ofReal x < criticalIntensity L) (hδ : δ ≤ 1e-8)
    (hg : |gRate L x / flowLambda L x + 3| ≤ δ)
    (hlambda : |timeDeriv L (flowLambda L) x / flowLambda L x ^ 2 + 21 / 2| ≤ δ) :
    let speed := flowG L x * chiReal L x
    let q := -(timeDeriv L (flowLambda L) x / flowLambda L x ^ 2)
    0 < flowG L x ∧
      HasDerivAt (flowTime L) speed x ∧
      HasDerivAt (fun u => (flowLambda L u)⁻¹) (q * speed) x ∧ q ≤ 11 ∧
      HasDerivAt (fun u => Real.log (flowG L u)) (gRate L x * speed) x ∧
      -(4 * flowLambda L x) ≤ gRate L x ∧ gRate L x ≤ 0 := by
  dsimp only
  have hd := flowLambda_pos hL hx hc
  obtain ⟨hglo, hghi⟩ := abs_le.mp hg
  obtain ⟨hlambdalo, hlambdahi⟩ := abs_le.mp hlambda
  have hgneg : gRate L x < 0 := by
    have h : gRate L x / flowLambda L x < 0 := by linarith only [hghi, hδ]
    simpa using (div_lt_iff₀ hd).mp h
  have hglo' : -(4 * flowLambda L x) ≤ gRate L x := by
    have h : -4 ≤ gRate L x / flowLambda L x := by linarith only [hglo, hδ]
    simpa using (le_div_iff₀ hd).mp h
  have hlambdane : timeDeriv L (flowLambda L) x ≠ 0 := by
    intro he
    rw [he, zero_div, zero_add] at hlambdahi
    linarith only [hlambdahi, hδ]
  have hG : 0 < flowG L x := by
    refine lt_of_le_of_ne (flowG_nonneg hc) ?_
    intro he
    rw [gRate, timeDeriv_eq _ hx.le hc, ← he, zero_mul, div_zero] at hgneg
    exact (lt_irrefl 0) hgneg
  have hs : 0 < flowG L x * chiReal L x := mul_pos hG (chiReal_pos hc)
  have htime : deriv (flowTime L) x = flowG L x * chiReal L x := by
    rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx), derivWithin_flowTime hx.le hc]
  refine ⟨hG, htime ▸ (differentiableAt_of_deriv_ne_zero (htime.trans_ne hs.ne')).hasDerivAt,
    ?_, by linarith only [hlambdalo, hδ], window_time_derivative hx hc hgneg.ne, hglo', hgneg.le⟩
  convert (window_time_derivative hx hc hlambdane).fun_inv hd.ne' using 1
  ring

private theorem window_secant {t v f q : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (ht : ∀ x ∈ Icc a b, HasDerivAt t (v x) x) (hv : ∀ x ∈ Icc a b, v x ≠ 0)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (q x * v x) x) :
    ∃ x ∈ Icc a b, f b - f a = (t b - t a) * q x := by
  obtain ⟨x, hx, he⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (fun x => q x * v x) hab
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x (Ioo_subset_Icc_self hx)) t v
    (fun x hx => (ht x hx).continuousAt.continuousWithinAt)
    (fun x hx => ht x (Ioo_subset_Icc_self hx))
  have hx' := Ioo_subset_Icc_self hx
  rw [← mul_assoc] at he
  exact ⟨x, hx', (mul_right_cancel₀ (hv x hx') he).symm⟩

private theorem window_reciprocal_chi {L : ℕ} {x : ℝ} (hx : 0 < x)
    (hc : ENNReal.ofReal x < criticalIntensity L) (hG : 0 < flowG L x) :
    HasDerivAt (fun y => (chiReal L y)⁻¹) (-flowG L x) x := by
  have hχ := chiReal_pos hc
  have he : deriv (chiReal L) x = flowG L x * chiReal L x ^ 2 := by
    rw [flowG_eq_deriv _ hx, div_mul_cancel₀ _ (pow_ne_zero _ hχ.ne')]
  have hh : HasDerivAt (chiReal L) (flowG L x * chiReal L x ^ 2) x :=
    he ▸ (differentiableAt_of_deriv_ne_zero (he.trans_ne (mul_pos hG (pow_pos hχ _)).ne')).hasDerivAt
  convert hh.fun_inv hχ.ne' using 1
  field_simp

private theorem window_small_threshold (A : ℝ) :
    ∃ η : ℝ, 0 < η ∧ ∀ d : ℝ, 0 < d → d < η →
      d * (A * Real.log (1 / d)) ≤ min (1 / 22) (Real.log 2 / 8) := by
  have hlim : Tendsto (fun d : ℝ => d * (A * Real.log (1 / d))) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, one_div, Real.log_inv, mul_neg, mul_zero, neg_zero,
      mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul A).neg
  have hpos : 0 < min (1 / 22 : ℝ) (Real.log 2 / 8) :=
    lt_min (by norm_num) (div_pos (Real.log_pos (by norm_num)) (by norm_num))
  obtain ⟨η, hη, hsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp
    (hlim.eventually (gt_mem_nhds hpos))
  exact ⟨η, hη, fun d hd h => (hsmall (show d ∈ Ioo 0 η from ⟨hd, h⟩)).le⟩

set_option linter.unusedVariables false in
theorem beta_difference_on_common_boundary_window_of_inputs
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
    (A : ℝ) (hA : 0 < A)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let x := chiReal L β
        let d := flowLambda L β
        ∀ (r : ℝ), d ^ A ≤ r → 0 < r → r < 1 →
        ∀ βr : ℝ≥0, (βr : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L βr → chiReal L βr = r * x →
          (1 - r) / (2 * G * r * x) ≤ (β : ℝ) - (βr : ℝ) ∧
            (β : ℝ) - (βr : ℝ) ≤ 1 / (G * r * x) := by
  obtain ⟨_, _, Ct, hCt, _, _, _, _, N, hwindow⟩ :=
    h_stopped_scale_window A 1 hA.le zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨η, hη, hsmall⟩ := window_small_threshold A
  obtain ⟨N', hN'⟩ := eventually_atTop.mp
    (tendsto_log_rangeCount.eventually_ge_atTop (2 * (Ct / η)))
  refine ⟨max 1 (max N N'), ?_⟩
  intro L hL T history β hβ hβhalf hβT
  dsimp only
  intro r hrpow hr hr1 βr hβr hβrhalf hχr
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hN : N ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hN'L : N' ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
  have hscale := (hwindow L hN T history).2.2
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hbr : ENNReal.ofReal (βr : ℝ) < criticalIntensity L := by simpa using hβr
  have hχ := chiReal_pos hb
  have hab : (βr : ℝ) < β := by
    by_contra! h
    have hm := window_chi_mono h hbr
    rw [hχr] at hm
    exact (mul_lt_of_lt_one_left hχ hr1).not_ge hm
  have hβrT := (window_time_mono hab.le hb).trans hβT
  have ha : 0 < (βr : ℝ) := by
    linarith only [(hscale βr hβr hβrhalf hβrT).1]
  have hd := flowLambda_pos hL1 (ha.trans hab) hb
  have htime : Ct / η < flowTime L β := by
    have hlog := hN' L hN'L
    rw [entryS0_eq] at hβhalf
    nlinarith only [hlog, hβhalf, sq_nonneg (Real.log (rangeCount L))]
  have hdη : flowLambda L β < η := by
    have h := (div_lt_div_iff₀ hη hd).mp
      (htime.trans_le (hscale β hβ hβhalf hβT).2.2.1)
    exact lt_of_mul_lt_mul_left h hCt.le
  let d := flowLambda L β
  let H := A * Real.log (1 / d)
  have hsmall' : d * H ≤ min (1 / 22) (Real.log 2 / 8) := hsmall d hd hdη
  have hlength : flowTime L β - flowTime L βr ≤ H := by
    have hlog := Real.log_le_log (Real.rpow_pos_of_pos hd A) hrpow
    rw [Real.log_rpow hd] at hlog
    dsimp only [H]
    rw [flowTime, flowTime, hχr, Real.log_mul hr.ne' hχ.ne', one_div, Real.log_inv]
    linarith only [hlog]
  let I := Icc (βr : ℝ) (β : ℝ)
  let speed (x : ℝ) := flowG L x * chiReal L x
  let q (x : ℝ) := -(timeDeriv L (flowLambda L) x / flowLambda L x ^ 2)
  have hsub (x : ℝ) (hx : x ∈ I) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have hpoint (x : ℝ) (hx : x ∈ I) :
      0 < flowG L x ∧
        HasDerivAt (flowTime L) (speed x) x ∧
        HasDerivAt (fun u => (flowLambda L u)⁻¹) (q x * speed x) x ∧ q x ≤ 11 ∧
        HasDerivAt (fun u => Real.log (flowG L u)) (gRate L x * speed x) x ∧
        -(4 * flowLambda L x) ≤ gRate L x ∧ gRate L x ≤ 0 := by
    have h := history.1.2.2.2 x (ha.trans_le hx.1).le (hsub x hx)
      (hβrhalf.trans (window_time_mono hx.1 (hsub x hx)))
      ((window_time_mono hx.2 hb).trans hβT)
    exact window_point hL1 (ha.trans_le hx.1) (hsub x hx) hδ h.1 h.2.2.1
  have hsecant (x : ℝ) (hx : x ∈ I) (hxb : x < (β : ℝ))
      (f p : ℝ → ℝ) (hf : ∀ y ∈ I, HasDerivAt f (p y * speed y) y) :
      ∃ y ∈ I, f β - f x = (flowTime L β - flowTime L x) * p y := by
    have hI : Icc x (β : ℝ) ⊆ I := fun _ hy => ⟨hx.1.trans hy.1, hy.2⟩
    obtain ⟨y, hy, he⟩ := window_secant hxb
      (fun y hy => (hpoint y (hI hy)).2.1)
      (fun y hy => (mul_pos (hpoint y (hI hy)).1 (chiReal_pos (hsub y (hI hy)))).ne')
      (fun y hy => hf y (hI hy))
    exact ⟨y, hI hy, he⟩
  have hwidth (x : ℝ) (hx : x ∈ I) :
      0 ≤ flowTime L β - flowTime L x ∧ flowTime L β - flowTime L x ≤ H :=
    ⟨sub_nonneg.mpr (window_time_mono hx.2 hb),
      (sub_le_sub_left (window_time_mono hx.1 (hsub x hx)) _).trans hlength⟩
  have hlambda (x : ℝ) (hx : x ∈ I) : flowLambda L x ≤ 2 * d := by
    have hlambdax := flowLambda_pos hL1 (ha.trans_le hx.1) (hsub x hx)
    rcases hx.2.eq_or_lt with he | hxb
    · rw [he]
      change d ≤ 2 * d
      linarith only [hd]
    obtain ⟨y, hy, he⟩ := hsecant x hx hxb (fun u => (flowLambda L u)⁻¹) q
      (fun y hy => (hpoint y hy).2.2.1)
    have hdiff : d⁻¹ - (flowLambda L x)⁻¹ ≤ H * 11 := by
      rw [he]
      exact (mul_le_mul_of_nonneg_left (hpoint y hy).2.2.2.1 (hwidth x hx).1).trans
        (mul_le_mul_of_nonneg_right (hwidth x hx).2 (by norm_num))
    have hH : H * 11 ≤ d⁻¹ / 2 := by
      have hs := hsmall'.trans (min_le_left _ _)
      rw [inv_eq_one_div, div_div]
      apply (le_div_iff₀ (mul_pos hd (by norm_num))).mpr
      nlinarith only [hs]
    apply (inv_le_inv₀ (mul_pos (by norm_num) hd) hlambdax).mp
    rw [mul_inv]
    norm_num
    linarith only [hdiff, hH]
  have hG := (hpoint β ⟨hab.le, le_rfl⟩).1
  have hcompare (x : ℝ) (hx : x ∈ I) : flowG L β ≤ flowG L x ∧ flowG L x ≤ 2 * flowG L β := by
    rcases hx.2.eq_or_lt with he | hxb
    · rw [he]
      exact ⟨le_rfl, by linarith only [hG]⟩
    obtain ⟨y, hy, he⟩ := hsecant x hx hxb (fun u => Real.log (flowG L u)) (gRate L)
      (fun y hy => (hpoint y hy).2.2.2.2.1)
    have hgy := (hpoint y hy).2.2.2.2.2
    have hGx := (hpoint x hx).1
    constructor
    · apply (Real.log_le_log_iff hG hGx).mp
      apply sub_nonpos.mp
      rw [he]
      exact mul_nonpos_of_nonneg_of_nonpos (hwidth x hx).1 hgy.2
    · apply (Real.log_le_log_iff hGx (mul_pos (by norm_num) hG)).mp
      rw [Real.log_mul (by norm_num) hG.ne']
      have hrate : -(gRate L y) ≤ 8 * d := by linarith only [hlambda y hy, hgy.1]
      have hdelta : (flowTime L β - flowTime L x) * -(gRate L y) ≤ Real.log 2 := by
        calc
          _ ≤ (flowTime L β - flowTime L x) * (8 * d) :=
            mul_le_mul_of_nonneg_left hrate (hwidth x hx).1
          _ ≤ H * (8 * d) := mul_le_mul_of_nonneg_right (hwidth x hx).2 (by positivity)
          _ ≤ Real.log 2 := by linarith only [hsmall'.trans (min_le_right _ _),
            show H * (8 * d) = 8 * (d * H) by ring]
      rw [mul_neg, ← he] at hdelta
      linarith only [hdelta]
  have hder (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (fun y => (chiReal L y)⁻¹) (-flowG L x) x :=
    window_reciprocal_chi (ha.trans_le hx.1) (hsub x hx) (hpoint x hx).1
  obtain ⟨u, hu, hmean⟩ := exists_hasDerivAt_eq_slope (fun x => (chiReal L x)⁻¹)
    (fun x => -flowG L x) hab (fun x hx => (hder x hx).continuousAt.continuousWithinAt)
    (fun x hx => hder x (Ioo_subset_Icc_self hx))
  have hΔ := sub_pos.mpr hab
  have he : flowG L u * ((β : ℝ) - (βr : ℝ)) = (1 - r) / (r * chiReal L β) := by
    have hm := (eq_div_iff hΔ.ne').mp hmean
    rw [hχr] at hm
    calc
      _ = (r * chiReal L β)⁻¹ - (chiReal L β)⁻¹ := by linarith only [hm]
      _ = _ := by field_simp
  obtain ⟨hGlo, hGhi⟩ := hcompare u (Ioo_subset_Icc_self hu)
  change (1 - r) / (2 * flowG L β * r * chiReal L β) ≤ (β : ℝ) - (βr : ℝ) ∧
    (β : ℝ) - (βr : ℝ) ≤ 1 / (flowG L β * r * chiReal L β)
  have hproduct := (eq_div_iff (mul_pos hr hχ).ne').mp he
  constructor
  · apply (div_le_iff₀ (by positivity)).mpr
    calc
      1 - r = (r * chiReal L β) * (flowG L u * ((β : ℝ) - (βr : ℝ))) := by
        rw [← hproduct, mul_comm]
      _ ≤ (r * chiReal L β) * ((2 * flowG L β) * ((β : ℝ) - (βr : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGhi hΔ.le) (mul_pos hr hχ).le
      _ = _ := by ring
  · apply (le_div_iff₀ (by positivity)).mpr
    calc
      _ = (r * chiReal L β) * (flowG L β * ((β : ℝ) - (βr : ℝ))) := by ring
      _ ≤ (r * chiReal L β) * (flowG L u * ((β : ℝ) - (βr : ℝ))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hGlo hΔ.le) (mul_pos hr hχ).le
      _ = 1 - r := by rw [← hproduct, mul_comm]
      _ ≤ 1 := by linarith only [hr]

end Z6

end
