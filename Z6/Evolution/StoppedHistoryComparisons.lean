module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Bridge.Sharpness
import Z6.Foundations.FlowVariables
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Comparisons across logarithmic windows

Apply Cauchy's mean value theorem in the intensity variable to compare the reciprocal coupling and
the logarithms of the flow variables.
-/

public section

open MeasureTheory UnitAddTorus Set Filter
open scoped NNReal ENNReal ComplexConjugate Topology

namespace Z6

private theorem history_window_threshold {W c₀ : ℝ} (hW : 0 ≤ W) (hc₀ : 0 < c₀) :
    ∃ N : ℕ, ∀ L ≥ N, 1 ≤ L ∧
      (∀ d : ℝ, 0 < d → d ≤ c₀⁻¹ * entryJ L →
        d ≤ 1 ∧ 40 * W * d * Real.log (1 / d) ≤ 1) ∧
      (∀ d Δ : ℝ, 0 < d → 0 ≤ Δ → d⁻¹ ≤ c₀⁻¹ * rangeCount L + 11 * Δ →
        W * Real.log (1 / d) ≤ entryS0 L / 2 + Δ) := by
  let A := c₀⁻¹ + 11
  let B := 1 + W
  let C := Real.log A + Real.log B
  have hA : 1 ≤ A := by dsimp [A]; linarith [inv_pos.mpr hc₀]
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hAp : 0 < A := zero_lt_one.trans_le hA
  have hBp : 0 < B := zero_lt_one.trans_le hB
  have hC : 0 ≤ C := add_nonneg (Real.log_nonneg hA) (Real.log_nonneg hB)
  have hlim : Tendsto (fun d : ℝ => 40 * W * d * Real.log (1 / d)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, one_div, Real.log_inv, mul_neg, mul_zero, zero_mul, neg_zero,
      mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul (40 * W)).neg
  have hsmall : ∀ᶠ d : ℝ in 𝓝[>] 0, d < 1 ∧ 40 * W * d * Real.log (1 / d) < 1 := by
    filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 from zero_lt_one),
      hlim.eventually (gt_mem_nhds (show (0 : ℝ) < 1 from zero_lt_one))] with d hd h
    exact ⟨hd.2, h⟩
  obtain ⟨η, hη, hηsmall⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hsmall
  obtain ⟨n, hn⟩ := exists_nat_gt (c₀⁻¹ / η)
  obtain ⟨m, hm⟩ := eventually_atTop.mp (tendsto_log_rangeCount.eventually_ge_atTop 1)
  obtain ⟨k, hk⟩ := eventually_atTop.mp
    (tendsto_entryS0_div_log.eventually_ge_atTop (2 * (W * (C + 1))))
  refine ⟨max (max 1 n) (max m k), fun L hL => ?_⟩
  have hLn : max 1 n ≤ L := (le_max_left _ _).trans hL
  have hL₁ : 1 ≤ L := (le_max_left _ _).trans hLn
  have hD : (1 : ℝ) ≤ rangeCount L := by exact_mod_cast rangeCount_pos hL₁
  have hDp : (0 : ℝ) < rangeCount L := zero_lt_one.trans_le hD
  have hlogD : 1 ≤ Real.log (rangeCount L) := hm L
    ((le_max_left m k).trans ((le_max_right _ _).trans hL))
  have hlogDp : 0 < Real.log (rangeCount L) := zero_lt_one.trans_le hlogD
  have htime := (le_div_iff₀ hlogDp).mp (hk L
    ((le_max_right m k).trans ((le_max_right _ _).trans hL)))
  refine ⟨hL₁, ?_, ?_⟩
  · intro d hd hdupper
    have hcount : (n : ℝ) ≤ rangeCount L := by
      exact_mod_cast ((le_max_right 1 n).trans hLn).trans
        ((show L ≤ 2 * L by omega).trans (two_mul_le_rangeCount L))
    have hj : c₀⁻¹ * entryJ L < η := by
      rw [entryJ, ← div_eq_mul_inv, div_lt_iff₀ hDp]
      have h := (div_lt_iff₀ hη).mp (hn.trans_le hcount)
      simpa only [mul_comm] using h
    obtain ⟨hd1, h⟩ := hηsmall (show d ∈ Ioo 0 η from ⟨hd, hdupper.trans_lt hj⟩)
    exact ⟨hd1.le, h.le⟩
  · intro d Δ hd hΔ hrec
    have hBd : 0 < B + Δ := by linarith
    have hlog : Real.log (1 / d) ≤ C + Real.log (rangeCount L) + Δ / B := by
      rw [one_div]
      calc
        Real.log d⁻¹ ≤ Real.log (A * (rangeCount L : ℝ) * (B + Δ)) := by
          apply Real.log_le_log (inv_pos.mpr hd)
          refine hrec.trans ?_
          have hAD : 11 ≤ A * (rangeCount L : ℝ) := by
            have h' : 11 ≤ A := by dsimp [A]; linarith [inv_pos.mpr hc₀]
            exact h'.trans (le_mul_of_one_le_right hAp.le hD)
          have hbase : c₀⁻¹ * rangeCount L ≤ A * (rangeCount L : ℝ) :=
            mul_le_mul_of_nonneg_right (by dsimp [A]; linarith) hDp.le
          have hb := mul_le_mul_of_nonneg_left hB (mul_nonneg hAp.le hDp.le)
          have hΔ' := mul_le_mul_of_nonneg_right hAD hΔ
          rw [mul_add]
          linarith only [hbase, hb, hΔ']
        _ = C + Real.log (rangeCount L) + Real.log ((B + Δ) / B) := by
          rw [Real.log_mul (mul_pos hAp hDp).ne' hBd.ne',
            Real.log_mul hAp.ne' hDp.ne', Real.log_div hBd.ne' hBp.ne']
          dsimp [C]
          ring
        _ ≤ C + Real.log (rangeCount L) + Δ / B := by
          have h := Real.log_le_sub_one_of_pos (div_pos hBd hBp)
          rw [add_div, div_self hBp.ne'] at h ⊢
          linarith only [h]
    have hC' : C + Real.log (rangeCount L) ≤ (C + 1) * Real.log (rangeCount L) := by
      nlinarith only [mul_nonneg hC (sub_nonneg.mpr hlogD)]
    have hWΔ : W * (Δ / B) ≤ Δ := by
      rw [← mul_div_assoc, div_le_iff₀ hBp]
      simpa only [mul_comm] using
        (mul_le_mul_of_nonneg_right (show W ≤ B by dsimp [B]; linarith) hΔ)
    calc
      W * Real.log (1 / d) ≤ W * (C + Real.log (rangeCount L) + Δ / B) :=
        mul_le_mul_of_nonneg_left hlog hW
      _ ≤ (W * (C + 1)) * Real.log (rangeCount L) + Δ := by
        rw [mul_add, mul_assoc]
        exact add_le_add (mul_le_mul_of_nonneg_left hC' hW) hWΔ
      _ ≤ entryS0 L / 2 + Δ := by linarith only [htime]

private theorem history_time_zero (L : ℕ) : flowTime L 0 = 0 := by
  simp [flowTime, chiReal, Bridge.susceptibility_eq_chi,
    PercLib.Percolation.Bond.chi_intensity_zero]

private theorem history_hasDerivAt {L : ℕ} {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x)
    (h : timeDeriv L f x ≠ 0) :
    HasDerivAt f (timeDeriv L f x * derivWithin (flowTime L) (Ici 0) x) x := by
  have hf : derivWithin f (Ici 0) x ≠ 0 := fun hz => h (by simp [timeDeriv, hz])
  have ht : derivWithin (flowTime L) (Ici 0) x ≠ 0 := fun hz =>
    h (by simp [timeDeriv, hz])
  rw [timeDeriv, div_mul_cancel₀ _ ht]
  exact (differentiableWithinAt_of_derivWithin_ne_zero hf).hasDerivWithinAt.hasDerivAt
    (Ici_mem_nhds hx)

private theorem history_clock_secant {L : ℕ} {a b : ℝ} (hab : a < b)
    (ha : 0 < a) {f r : ℝ → ℝ}
    (hclock : ∀ x ∈ Icc a b, derivWithin (flowTime L) (Ici 0) x ≠ 0)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f
      (r x * derivWithin (flowTime L) (Ici 0) x) x) :
    ∃ x ∈ Icc a b, f b - f a = (flowTime L b - flowTime L a) * r x := by
  let speed := fun x => derivWithin (flowTime L) (Ici 0) x
  have ht (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt (flowTime L) (speed x) x :=
    (differentiableWithinAt_of_derivWithin_ne_zero (hclock x hx)).hasDerivWithinAt.hasDerivAt
      (Ici_mem_nhds (ha.trans_le hx.1))
  obtain ⟨x, hx, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (fun x => r x * speed x) hab
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x (Ioo_subset_Icc_self hx))
    (flowTime L) speed
    (fun x hx => (ht x hx).continuousAt.continuousWithinAt)
    (fun x hx => ht x (Ioo_subset_Icc_self hx))
  have hx' := Ioo_subset_Icc_self hx
  rw [← mul_assoc] at h
  exact ⟨x, hx', (mul_right_cancel₀ (hclock x hx') h).symm⟩

private theorem history_log_ratio {x y E : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hlog : |Real.log x - Real.log y| ≤ E) (hE : E ≤ 1) :
    |x / y - 1| ≤ 2 * E := by
  rw [← Real.exp_log (div_pos hx hy), Real.log_div hx.ne' hy.ne']
  exact (Real.abs_exp_sub_one_le (hlog.trans hE)).trans
    (mul_le_mul_of_nonneg_left hlog (by norm_num))

private theorem history_log_secant {L : ℕ} {a b C : ℝ} (hab : a ≤ b)
    (ha : 0 < a) (ht : flowTime L a ≤ flowTime L b) {f r : ℝ → ℝ}
    (hclock : ∀ x ∈ Icc a b, derivWithin (flowTime L) (Ici 0) x ≠ 0)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f
      (r x * derivWithin (flowTime L) (Ici 0) x) x)
    (hr : ∀ x ∈ Icc a b, |r x| ≤ C) :
    |f a - f b| ≤ C * (flowTime L b - flowTime L a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨x, hx, h⟩ := history_clock_secant hab ha hclock hf
  rw [abs_sub_comm, h, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hr x hx) (sub_nonneg.mpr ht)

private theorem history_rate_bound {r d k δ : ℝ} (hd : 0 < d) (hδ : δ ≤ 1e-5)
    (hk : 1 ≤ k) (hk' : k ≤ 9) (h : |r / d + k| ≤ δ) :
    r ≠ 0 ∧ |r| ≤ 10 * d := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have hneg : r / d < 0 := by linarith only [hhi, hδ, hk]
  refine ⟨fun hz => by simp [hz] at hneg, (div_le_iff₀ hd).mp ?_⟩
  rw [← abs_of_pos hd, ← abs_div, abs_le]
  constructor <;> linarith only [hlo, hhi, hδ, hk, hk']

private theorem history_log_coupling {L : ℕ} {x : ℝ}
    (hv : 0 < flowV L x) (hs : 0 < flowS L x) :
    Real.log (flowLambda L x) = Real.log continuumC4 +
      2 * Real.log (flowV L x) - 3 * Real.log (flowS L x) := by
  have hc : 0 < continuumC4 := by unfold continuumC4; positivity
  rw [flowLambda, Real.log_mul hc.ne' (div_pos (pow_pos hv _) (pow_pos hs _)).ne',
    Real.log_div (pow_ne_zero _ hv.ne') (pow_ne_zero _ hs.ne'), Real.log_pow, Real.log_pow]
  norm_num
  ring

set_option linter.unusedVariables false in
/-- The error in each ratio is relative to its displayed exponential. The earlier time is ordered and
the fixed window length is nonnegative. -/
theorem stopped_history_comparisons_of_inputs
    (h_stopped_reciprocal_coupling :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
            flowTime L β₀ = entryS0 L →
            ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
              let Δ := flowTime L βt - entryS0 L
              let lambda₀ := flowLambda L β₀
              let lambdaT := flowLambda L βt
              lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧
                lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ)
    (h_stopped_scalar_ratios :
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
        ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
          EntryHistory L δ M c₀ K K' T →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
            |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
            (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
              flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
              flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs))
    (W : ℝ) (hW : 0 ≤ W)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
  ∃ Cw > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε := by
  obtain ⟨Nr, hrec⟩ := h_stopped_reciprocal_coupling δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Ns, hscalar⟩ := h_stopped_scalar_ratios δ M c₀ K K' hc₀ hc₀1
  obtain ⟨N, hthreshold⟩ := history_window_threshold hW hc₀
  refine ⟨44 * (W + 1), by linarith, max N (max Nr Ns), ?_⟩
  intro L hL T history βt hβt ht₀ htT βs hst hwindow
  obtain ⟨hL₁, hsmall, havailable⟩ := hthreshold L ((le_max_left _ _).trans hL)
  have hNr : Nr ≤ L := (le_max_left Nr Ns).trans ((le_max_right _ _).trans hL)
  have hNs : Ns ≤ L := (le_max_right Nr Ns).trans ((le_max_right _ _).trans hL)
  let d := flowLambda L βt
  let h := flowTime L βt - flowTime L βs
  change h ≤ W * Real.log (1 / d) at hwindow
  change flowLambda L βs ≤ 2 * d ∧
    |flowG L βs / flowG L βt - 1| ≤ 44 * (W + 1) * d * Real.log (1 / d) ∧
    |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤
      44 * (W + 1) * d * Real.log (1 / d) ∧
    |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤
      44 * (W + 1) * d * Real.log (1 / d)
  obtain ⟨b, hbhalf, hbt, hbtime⟩ := Auxiliary269.exists_entry_time hL₁ hβt ht₀
  let β₀ : ℝ≥0 := ⟨b, by linarith⟩
  have h₀t : β₀ ≤ βt := hbt
  have hβ₀ : (β₀ : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr h₀t).trans_lt hβt
  have hβt' : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by simpa using hβt
  have htPos : 0 < (βt : ℝ) := by linarith
  have hd : 0 < d := flowLambda_pos hL₁ htPos hβt'
  have hentryPos : 0 < entryS0 L / 2 := by linarith [Auxiliary269.one_le_entryS0 hL₁]
  have hentry := history.2 β₀ hβ₀ (show entryS0 L / 2 ≤ flowTime L β₀ by
    change entryS0 L / 2 ≤ flowTime L b
    rw [hbtime]
    linarith) hbtime.le
  -- The two entry bounds give smallness and keep the entire window above s₀/2.
  have hdupper : d ≤ c₀⁻¹ * entryJ L :=
    (((hscalar L hNs T history βt hβt ht₀ htT).2.2 β₀ h₀t hbtime.ge).2.2.2).trans
      hentry.2.2.1
  obtain ⟨hd₁, hsmall⟩ := hsmall d hd hdupper
  obtain ⟨_, hδ, _, hPB⟩ := history.1
  let Δ := flowTime L βt - entryS0 L
  have hΔ : 0 ≤ Δ := sub_nonneg.mpr ht₀
  have hj := mul_pos hc₀ (entryJ_pos hL₁)
  have hinv₀ : (flowLambda L β₀)⁻¹ ≤ c₀⁻¹ * rangeCount L := calc
    (flowLambda L β₀)⁻¹ ≤ (c₀ * entryJ L)⁻¹ :=
      (inv_le_inv₀ (hj.trans_le hentry.2.1) hj).2 hentry.2.1
    _ = _ := by rw [mul_inv_rev, entryJ, inv_inv, mul_comm]
  have hinvBound : d⁻¹ ≤ c₀⁻¹ * rangeCount L + 11 * Δ := by
    have hrec' : d⁻¹ ≤ (flowLambda L β₀)⁻¹ + (21 / 2 + δ) * Δ :=
      (hrec L hNr T history β₀ hβ₀ hbtime βt hβt ht₀ htT).2
    exact hrec'.trans (add_le_add hinv₀ (mul_le_mul_of_nonneg_right (by linarith) hΔ))
  have hsHalf : entryS0 L / 2 ≤ flowTime L βs := by
    have hw := hwindow.trans (havailable d Δ hd hΔ hinvBound)
    dsimp [h, Δ] at hw
    linarith only [hw]
  have hsPos : 0 < (βs : ℝ) := by
    by_contra! hn
    have hsZero : (βs : ℝ) = 0 := le_antisymm hn βs.coe_nonneg
    rw [hsZero, history_time_zero] at hsHalf
    exact hentryPos.not_ge hsHalf
  have hh : 0 ≤ h := sub_nonneg.mpr (Auxiliary269.flowTime_mono_real hsPos.le hst hβt')
  have hprod : 40 * d * h ≤ 1 := by
    calc
      40 * d * h ≤ (40 * d) * (W * Real.log (1 / d)) :=
        mul_le_mul_of_nonneg_left hwindow (by positivity)
      _ = 40 * W * d * Real.log (1 / d) := by ring
      _ ≤ 1 := hsmall
  let I := Icc (βs : ℝ) (βt : ℝ)
  have hsMem : (βs : ℝ) ∈ I := ⟨le_rfl, hst⟩
  have htMem : (βt : ℝ) ∈ I := ⟨hst, le_rfl⟩
  have hPos (x : ℝ) (hx : x ∈ I) : 0 < x := hsPos.trans_le hx.1
  have hSub (x : ℝ) (hx : x ∈ I) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hβt'
  have hLambda (x : ℝ) (hx : x ∈ I) : 0 < flowLambda L x := flowLambda_pos hL₁ (hPos x hx) (hSub x hx)
  have hRates (x : ℝ) (hx : x ∈ I) :=
    hPB x (hPos x hx).le (hSub x hx)
      (hsHalf.trans (Auxiliary269.flowTime_mono_real hsPos.le hx.1 (hSub x hx)))
      ((Auxiliary269.flowTime_mono_real (hPos x hx).le hx.2 hβt').trans htT)
  let slope := fun x => -(timeDeriv L (flowLambda L) x / flowLambda L x ^ 2)
  have hSlope (x : ℝ) (hx : x ∈ I) : 0 < slope x ∧ slope x ≤ 11 := by
    obtain ⟨hlo, hhi⟩ := abs_le.mp (hRates x hx).2.2.1
    dsimp only [slope]
    constructor <;> linarith only [hlo, hhi, hδ]
  have hLambdaRate (x : ℝ) (hx : x ∈ I) : timeDeriv L (flowLambda L) x ≠ 0 := by
    intro hz
    simpa [slope, hz] using (hSlope x hx).1
  let speed := fun x => derivWithin (flowTime L) (Ici 0) x
  have hClock (x : ℝ) (hx : x ∈ I) : speed x ≠ 0 := fun hz =>
    hLambdaRate x hx (by rw [timeDeriv, show derivWithin (flowTime L) (Ici 0) x = 0 from hz, div_zero])
  have hLambdaDeriv (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (flowLambda L) (timeDeriv L (flowLambda L) x * speed x) x :=
    history_hasDerivAt (hPos x hx) (hLambdaRate x hx)
  have hRecDeriv (x : ℝ) (hx : x ∈ I) :
      HasDerivAt (fun y => (flowLambda L y)⁻¹) (slope x * speed x) x := by
    convert (hLambdaDeriv x hx).fun_inv (hLambda x hx).ne' using 1
    dsimp only [slope]
    ring
  -- Apply the reciprocal slope on each subinterval ending at the terminal time.
  have hLocalRec (x : ℝ) (hx : x ∈ I) :
      d⁻¹ - (flowLambda L x)⁻¹ ≤ 11 * (flowTime L βt - flowTime L x) := by
    rcases lt_or_eq_of_le hx.2 with hxt | heq
    · have hsub : Icc x (βt : ℝ) ⊆ I := Icc_subset_Icc_left hx.1
      obtain ⟨y, hy, heq⟩ := history_clock_secant hxt (hPos x hx)
        (fun y hy => hClock y (hsub hy)) (fun y hy => hRecDeriv y (hsub hy))
      change (flowLambda L (βt : ℝ))⁻¹ - (flowLambda L x)⁻¹ ≤ _
      rw [heq, mul_comm 11]
      exact mul_le_mul_of_nonneg_left (hSlope y (hsub hy)).2
        (sub_nonneg.mpr (Auxiliary269.flowTime_mono_real (hPos x hx).le hx.2 hβt'))
    · simp [heq, d]
  have hLambdaUpper (x : ℝ) (hx : x ∈ I) : flowLambda L x ≤ 2 * d := by
    apply (inv_le_inv₀ (by positivity : 0 < 2 * d) (hLambda x hx)).mp
    have hhalfInv : (2 * d)⁻¹ = d⁻¹ / 2 := by rw [mul_inv_rev, div_eq_mul_inv]
    rw [hhalfInv]
    have hgap : flowTime L βt - flowTime L x ≤ h :=
      sub_le_sub_left (Auxiliary269.flowTime_mono_real hsPos.le hx.1 (hSub x hx)) _
    have hmini : 11 * h ≤ d⁻¹ / 2 := by
      rw [inv_eq_one_div, div_div, le_div_iff₀ (by positivity : 0 < d * 2)]
      nlinarith only [hprod, mul_nonneg hd.le hh]
    linarith only [hLocalRec x hx, mul_le_mul_of_nonneg_left hgap (by norm_num : (0 : ℝ) ≤ 11), hmini]
  let E := 22 * d * h
  have hE₁ : E ≤ 1 := by
    dsimp only [E]
    nlinarith only [hprod, mul_nonneg hd.le hh]
  have hTime : flowTime L βs ≤ flowTime L βt := sub_nonneg.mp hh
  have hLogBound {f : ℝ → ℝ}
      (hf : ∀ x ∈ I, timeDeriv L f x ≠ 0 ∧ |timeDeriv L f x| ≤ 10 * flowLambda L x) :
      |f βs - f βt| ≤ E := by
    refine history_log_secant hst hsPos hTime hClock
      (fun x hx => history_hasDerivAt (hPos x hx) (hf x hx).1) ?_
    intro x hx
    have h := mul_le_mul_of_nonneg_left (hLambdaUpper x hx) (by norm_num : (0 : ℝ) ≤ 10)
    linarith only [(hf x hx).2, h, hd]
  have hLogG : |Real.log (flowG L βs) - Real.log (flowG L βt)| ≤ E :=
    hLogBound fun x hx => history_rate_bound (hLambda x hx) hδ (by norm_num) (by norm_num) (hRates x hx).1
  have hLogV : |Real.log (flowV L βs) - Real.log (flowV L βt)| ≤ E :=
    hLogBound fun x hx => history_rate_bound (hLambda x hx) hδ (by norm_num) (by norm_num) (hRates x hx).2.1
  have hLogLambda : |Real.log (flowLambda L βs) - Real.log (flowLambda L βt)| ≤ E := by
    change _ ≤ (22 * d) * (flowTime L βt - flowTime L βs)
    refine history_log_secant hst hsPos hTime hClock (f := fun x => Real.log (flowLambda L x))
      (r := fun x => -(slope x * flowLambda L x)) ?_ ?_
    · intro x hx
      convert (hLambdaDeriv x hx).log (hLambda x hx).ne' using 1
      dsimp only [slope]
      field_simp [(hLambda x hx).ne']
      ring
    · intro x hx
      rw [abs_neg, abs_of_nonneg (mul_nonneg (hSlope x hx).1.le (hLambda x hx).le)]
      calc
        slope x * flowLambda L x ≤ 11 * (2 * d) :=
          mul_le_mul (hSlope x hx).2 (hLambdaUpper x hx) (hLambda x hx).le (by norm_num)
        _ = 22 * d := by ring
  have hV (x : ℝ) (hx : x ∈ I) : 0 < flowV L x := flowV_pos (hSub x hx)
  have hS (x : ℝ) (hx : x ∈ I) : 0 < flowS L x := flowS_pos hL₁ (hPos x hx) (hSub x hx)
  have hG (x : ℝ) (hx : x ∈ I) : 0 < flowG L x := by
    refine lt_of_le_of_ne (flowG_nonneg (hSub x hx)) fun hz => hClock x hx ?_
    dsimp only [speed]
    rw [derivWithin_flowTime (hPos x hx).le (hSub x hx), ← hz, zero_mul]
  -- Use the coupling identity to recover the log change of S from V and λ.
  have hLogS : |Real.log (flowS L βs) - Real.log (flowS L βt)| ≤ E := by
    obtain ⟨hVlo, hVhi⟩ := abs_le.mp hLogV
    obtain ⟨hLambdalo, hLambdahi⟩ := abs_le.mp hLogLambda
    have hs := history_log_coupling (hV βs hsMem) (hS βs hsMem)
    have ht := history_log_coupling (hV βt htMem) (hS βt htMem)
    rw [abs_le]
    constructor <;> linarith only [hs, ht, hVlo, hVhi, hLambdalo, hLambdahi]
  have hχs := chiReal_pos (hSub βs hsMem)
  have hχt := chiReal_pos hβt'
  have hExp : Real.exp (-h) = chiReal L βs / chiReal L βt := by
    rw [show -h = flowTime L βs - flowTime L βt by dsimp [h]; ring,
      Real.exp_sub, exp_flowTime (hSub βs hsMem), exp_flowTime hβt']
  have hExp₂ : Real.exp (-2 * h) = (chiReal L βs / chiReal L βt) ^ 2 := by
    rw [show -2 * h = -h + -h by ring, Real.exp_add, hExp, pow_two]
  have hxi : xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) = flowS L βs / flowS L βt := by
    have hxiₜ : xiSqReal L βt ≠ 0 := fun hz => (hS βt htMem).ne' (by simp [flowS, hz])
    rw [hExp, flowS, flowS]
    field_simp [hχs.ne', hχt.ne', hxiₜ]
  have hzeta : zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) = flowV L βs / flowV L βt := by
    have hzetaₜ : zetaReal L βt ≠ 0 := (zero_lt_one.trans_le (one_le_zetaReal hβt')).ne'
    rw [hExp₂, flowV, flowV, div_pow]
    field_simp [hχs.ne', hχt.ne', hzetaₜ]
  have hε : 2 * E ≤ 44 * (W + 1) * d * Real.log (1 / d) := by
    have hlog : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_div hd).2 hd₁)
    calc
      2 * E = (44 * d) * h := by dsimp [E]; ring
      _ ≤ (44 * d) * (W * Real.log (1 / d)) := mul_le_mul_of_nonneg_left hwindow (by positivity)
      _ ≤ _ := by
        have h := mul_nonneg hd.le hlog
        nlinarith only [h]
  rw [hxi, hzeta]
  exact ⟨hLambdaUpper βs hsMem,
    (history_log_ratio (hG βs hsMem) (hG βt htMem) hLogG hE₁).trans hε,
    (history_log_ratio (hS βs hsMem) (hS βt htMem) hLogS hE₁).trans hε,
    (history_log_ratio (hV βs hsMem) (hV βt htMem) hLogV hE₁).trans hε⟩

end Z6

end
