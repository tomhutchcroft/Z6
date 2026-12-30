module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Foundations.RootedLaw
import all Z6.Proofs.CommonBoundaryScaleSumSuppliersAux
import all Z6.Proofs.CommonBoundaryScaleSumSuppliersAux2
import all Z6.Evolution.FutureVolumeErrorNorms
import all Z6.Proofs.ClockCorrectedBDerivativeAndError

/-! # Per-block row estimates for the common-boundary scale sum -/

public section
open Classical MeasureTheory Set Filter
open scoped NNReal ENNReal Topology

namespace Z6.Auxiliary2474

/-- Absorbing a small power of `V ≥ d` into the loss `d ^ (-l)`. -/
private theorem vpow {d V e t l : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hVd : d ≤ V)
    (ht : 0 ≤ t) (htl : t ≤ l) :
    V ^ (e - t) ≤ V ^ e * d ^ (-l) := by
  have hV : 0 < V := hd.trans_le hVd
  rw [sub_eq_add_neg, Real.rpow_add hV]
  gcongr
  exact (Real.rpow_le_rpow_of_nonpos hd hVd (by linarith)).trans
    (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith))

/-- The spatial-rate exponent condition `r ≥ q₀/2` for the four exponents used. -/
private theorem half_le {q₀ r : ℝ} (hq : q₀ ≤ 4) (hr : 2 ≤ r) :
    ENNReal.ofReal (q₀ / 2) ≤ ENNReal.ofReal r :=
  ENNReal.ofReal_le_ofReal (by linarith)

/-- The marked kernel is measurable in the intensity. -/
private theorem meas_kernel (L : ℕ) (z : Fin 6 → ℤ) :
    Measurable fun b : ℝ≥0 => markedKernel L b z := by
  have hm : Measurable fun b => volumeMarkedTwoPoint L b z := by
    simp only [volumeMarkedTwoPoint, ← lintegral_indicator (measurableSet_mem_cluster z)]
    apply Auxiliary54.meas_expect L (fun _ => _)
    exact (measurable_encard_cluster.indicator (measurableSet_mem_cluster z)).comp measurable_snd
  have hn : Measurable fun b => volumeMoment L b 2 :=
    Auxiliary54.meas_expect L (fun _ ω => ((cluster ω 0).encard : ℝ≥0∞) ^ 2)
      ((measurable_encard_cluster.pow_const 2).comp measurable_snd)
  exact hm.ennreal_toReal.div hn.ennreal_toReal

/-- The logarithmic height is measurable in the intensity. -/
private theorem meas_height (L : ℕ) :
    Measurable fun b : ℝ≥0 => Real.log (1 / flowLambda L b) :=
  (((Auxiliary733.meas_lambda L).comp NNReal.continuous_coe.measurable).const_div 1).log

/-- The change of variables `s = vχ` on a compact interval. -/
private theorem cov {χ : ℝ} (hχ : 0 < χ) (a b : ℝ) (f : ℝ → ℝ≥0∞) :
    ∫⁻ s in Icc (a * χ) (b * χ), f s = ∫⁻ v in Icc a b, ENNReal.ofReal χ * f (v * χ) := by
  have hm : MeasurableEmbedding (fun v : ℝ => v * χ) :=
    (Homeomorph.mulRight₀ χ hχ.ne').measurableEmbedding
  have hpre : (fun v : ℝ => v * χ) ⁻¹' Icc (a * χ) (b * χ) = Icc a b := by
    rw [Set.preimage_mul_const_Icc₀ _ _ hχ, mul_div_cancel_right₀ _ hχ.ne',
      mul_div_cancel_right₀ _ hχ.ne']
  conv_lhs => rw [← Real.smul_map_volume_mul_right hχ.ne']
  rw [Measure.restrict_smul, lintegral_smul_measure, hm.restrict_map, hm.lintegral_map, hpre,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, abs_of_pos hχ]
  rfl

/-- The logarithmic mass of the mixing density `K/v` on `[a, 1]`. -/
private theorem inv_mass {a K : ℝ} (ha : 0 < a) (ha₁ : a ≤ 1) (hK : 0 ≤ K) :
    ∫⁻ v in Icc a 1, ENNReal.ofReal (K / v) = ENNReal.ofReal (K * Real.log (1 / a)) := by
  have hcont : ContinuousOn (fun v : ℝ => K / v) (Icc a 1) :=
    continuousOn_const.div continuousOn_id fun v hv => (ha.trans_le hv.1).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_Icc)
    ((ae_restrict_mem measurableSet_Icc).mono fun v hv => div_nonneg hK (ha.trans_le hv.1).le),
    integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha₁]
  simp_rw [div_eq_mul_inv K]
  rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha one_pos]

/-- The bookkeeping of the three losses in the spatial estimates. -/
private theorem absorb {Cs Cm Cb Q A D lg Vx Vt hi M Y : ℝ} (hCs : 0 ≤ Cs) (hCm : 0 ≤ Cm)
    (hCb : 0 ≤ Cb) (hD : 0 ≤ D) (hlg₀ : 0 ≤ lg) (hVt : 0 ≤ Vt) (hhi : 0 ≤ hi)
    (hM : 0 ≤ M) (hY : 0 ≤ Y) (hVx : Vx ≤ Vt * D) (hlg : lg ≤ Q * D)
    (hA : Cs * Cm * Cb * Q ≤ A) :
    Cs * D * Vx * (Cm * lg * (hi * D) * M * (Cb * D * Y)) ≤ A * D ^ 5 * (hi * Vt * M * Y) := by
  calc
    _ ≤ Cs * D * (Vt * D) * (Cm * (Q * D) * (hi * D) * M * (Cb * D * Y)) := by gcongr
    _ = (Cs * Cm * Cb * Q) * D ^ 5 * (hi * Vt * M * Y) := by ring
    _ ≤ _ := by gcongr

/-- One block, one exterior type `i` and one distal type `j`. -/
private theorem block_rows {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (i j : Fin 2) {d V G l q₀ u v Cs Ce Cm Cb Q A Bd : ℝ}
    (hdl : flowLambda L β = d) (hd : 0 < d) (hd₁ : d ≤ 1) (hVd : d ≤ V) (hG : 0 < G)
    (hl : 0 < l) (hl₁ : l ≤ 1) (hq₀ : 3 < q₀) (hq₀l : q₀ ≤ 3 + l)
    (hu : 0 < u) (hv : 0 < v) (hv₁ : v ≤ 1)
    (hCs : 0 < Cs) (hCe : 0 < Ce) (hCm : 0 < Cm) (hCb : 0 < Cb) (hQ : 0 ≤ Q)
    (hlog : Real.log (1 / d) ^ 4 ≤ Q * d ^ (-l))
    (hA : Cs * Cm * Cb * Q + Ce * Cb ≤ A) (hsmall : 3 * Cb * d ≤ 1)
    (normRow : ((Fin 6 → ℤ) → ℝ) → ℝ≥0∞) (major : (Fin 6 → ℤ) → ℝ≥0∞)
    (hmajor : (∑' x, major x) < ⊤)
    (hmajor₀ : i = 0 → scaledNorm L β 3 (fun x => (major x).toReal) ≤
      ENNReal.ofReal (Cm * Real.log (1/d) ^ 4 * d ^ (-l/8) / u))
    (hmajor₁ : i = 1 → scaledNorm L β 2 (fun x => (major x).toReal) ≤
      ENNReal.ofReal (Cm * Real.log (1/d) ^ 4 * d ^ (7/100 : ℝ) / Real.sqrt u))
    (hspace : ∀ (g h : (Fin 6 → ℤ) → ℝ), (∀ x, 0 ≤ g x) →
      (∀ x, HasSum (fun y => (major y).toReal * g (x-y)) (h x)) →
      ∀ p : ℝ≥0∞, ENNReal.ofReal (q₀/2) ≤ p →
        normRow g ≤ ENNReal.ofReal (Cs * d ^ (-l) * V ^ (1 - q₀/2 * p.toReal⁻¹)) *
          scaledNorm L β p h)
    (hearly : u ≤ 1/2 → ∀ (g : (Fin 6 → ℤ) → ℝ), (∀ x, 0 ≤ g x) →
      ((∑' x, ENNReal.ofReal (g x)) + eLpNorm g 2 Measure.count +
        (∑' x, ENNReal.ofReal (normalizedTwoPoint L β x * g x))) ≤ ENNReal.ofReal (d ^ (-(2 : ℝ))) →
      normRow g ≤ ENNReal.ofReal (Ce * d ^ (-l) * G * u) *
        scaledNorm L β (ENNReal.ofReal (q₀/2)) g + ENNReal.ofReal (Ce * d ^ (6 : ℝ)))
    (Φ : (Fin 6 → ℤ) → ℝ) (hΦ : ∀ x, 0 ≤ Φ x) (hΦb : ∀ x, Φ x ≤ Bd)
    (hΦ₃ : scaledNorm L β (ENNReal.ofReal (3/2)) Φ ≤ ENNReal.ofReal
      (Cb * d ^ (-l) * twoSourceHeight L β j * v ^ (twoSourceExponent j - 1)))
    (hΦq : scaledNorm L β (ENNReal.ofReal (q₀/2)) Φ ≤ ENNReal.ofReal
      (Cb * d ^ (-l) * twoSourceHeight L β j * v ^ (twoSourceExponent j - 1)))
    (hΦ₁ : scaledNorm L β 1 Φ ≤ ENNReal.ofReal
      (Cb * d ^ (-l) * twoSourceHeight L β j * v ^ (twoSourceExponent j))) :
    let a := twoSourceExponent
    let h := twoSourceHeight L β
    normRow Φ ≤ ENNReal.ofReal (A * d ^ (-5 * l) * h j * (h i ^ (1 / (1 + a i)) *
      G ^ (a i / (1 + a i)) * V ^ (a j / 2) + 2 * (h i * V ^ ((a i + a j) / 2))) +
        Ce * d ^ (6 : ℝ)) := by
  dsimp only
  set a := twoSourceExponent with ha_def
  set h := twoSourceHeight L β with hh_def
  have hV : 0 < V := hd.trans_le hVd
  have hh (k : Fin 2) : 0 < h k := by
    fin_cases k
    · simp [h, twoSourceHeight]
    · simp only [h, twoSourceHeight, hdl]; norm_num; positivity
  have hh₁ (k : Fin 2) : h k ≤ 1 := by
    fin_cases k <;> simp [h, twoSourceHeight, hdl]
    exact Real.rpow_le_one hd.le hd₁ (by norm_num)
  have hlog₀ : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((one_le_div hd).2 hd₁)
  have hD₁ : 1 ≤ d ^ (-l) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd₁ (by linarith)
  have hD5 : (d ^ (-l)) ^ 5 = d ^ (-5 * l) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hd.le]; ring_nf
  let F := A * d ^ (-5 * l) * h j
  have hA₀ : 0 < A := by
    have : 0 < Ce * Cb := mul_pos hCe hCb
    nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hCs.le hCm.le) hCb.le) hQ]
  have hF : 0 < F := by unfold F; have := hh j; positivity
  let conv (x : Fin 6 → ℤ) := ∑' y, (major y).toReal * Φ (x - y)
  have hconv (x : Fin 6 → ℤ) := scale_convolution_hasSum hmajor hΦ hΦb x
  have hq4 : q₀ ≤ 4 := by linarith
  have hab : a i ∈ Set.Ioc (0 : ℝ) 1 ∧ a j ∈ Set.Ioc (0 : ℝ) 1 ∧ a i ≤ a j * (1 + a i) := by
    fin_cases i <;> fin_cases j <;> norm_num [a, twoSourceExponent]
  -- the majorant of the exterior type `i`, in a uniform shape
  have hmaj : scaledNorm L β (![3, 2] i) (fun x => (major x).toReal) ≤
      ENNReal.ofReal (Cm * Real.log (1/d) ^ 4 * (h i * d ^ (-l)) * u ^ (-a i)) := by
    fin_cases i
    · refine (hmajor₀ rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [h, a, twoSourceHeight, twoSourceExponent, hdl]
      norm_num
      rw [Real.rpow_neg_one, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (inv_nonneg.2 hu.le)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith)
    · refine (hmajor₁ rfl).trans (ENNReal.ofReal_le_ofReal ?_)
      simp only [h, a, twoSourceHeight, twoSourceExponent, hdl]
      norm_num
      rw [Real.sqrt_eq_rpow, Real.rpow_neg hu.le, div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      exact le_mul_of_one_le_right (by positivity) hD₁
  have hexp₁ : ENNReal.ofReal (q₀/2) ≤ ![⊤, 6] i ∧
      V ^ (1 - q₀/2 * (![⊤, (6 : ℝ≥0∞)] i).toReal⁻¹) ≤ V ^ ((1 + a i) / 2) * d ^ (-l) := by
    fin_cases i
    · refine ⟨le_top, ?_⟩
      simp only [a, twoSourceExponent]
      norm_num
      exact le_mul_of_one_le_right hV.le hD₁
    · refine ⟨by simpa using half_le (r := 6) hq4 (by norm_num), ?_⟩
      simp only [a, twoSourceExponent]
      norm_num
      convert vpow (e := 3/4) (t := (q₀ - 3) / 12) (l := l) hd hd₁ hVd (by linarith) (by linarith) using 2
      ring
  have hexp₂ : ENNReal.ofReal (q₀/2) ≤ ![3, 2] i ∧
      V ^ (1 - q₀/2 * (![3, (2 : ℝ≥0∞)] i).toReal⁻¹) ≤ V ^ (a i / 2) * d ^ (-l) := by
    fin_cases i
    · refine ⟨by simpa using half_le (r := 3) hq4 (by norm_num), ?_⟩
      simp only [a, twoSourceExponent]
      norm_num
      convert vpow (e := 1/2) (t := (q₀ - 3) / 6) (l := l) hd hd₁ hVd (by linarith) (by linarith) using 2
      ring
    · refine ⟨by simpa using half_le (r := 2) hq4 (by norm_num), ?_⟩
      simp only [a, twoSourceExponent]
      norm_num
      convert vpow (e := 1/4) (t := (q₀ - 3) / 4) (l := l) hd hd₁ hVd (by linarith) (by linarith) using 2
      ring
  have hyoung := scale_young L β (fun x => (major x).toReal) Φ i
  have hfirst : normRow Φ ≤ ENNReal.ofReal
      (F * (h i * V ^ ((1 + a i) / 2) * u ^ (-a i) * v ^ (a j - 1))) := by
    have hhi := hh i
    have hhj := hh j
    refine (hspace Φ conv hΦ hconv _ hexp₁.1).trans ?_
    refine (mul_le_mul' le_rfl (hyoung.1.trans (mul_le_mul' hmaj hΦ₃))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hhj := hh j
    have hhi := hh i
    refine (le_of_eq (by ring)).trans ((absorb (Cs := Cs) (Cm := Cm) (Cb := Cb) (Q := Q) (A := A)
      (D := d ^ (-l)) (lg := Real.log (1/d) ^ 4) (hi := h i) (M := u ^ (-a i))
      (Vx := V ^ (1 - q₀/2 * (![⊤, (6 : ℝ≥0∞)] i).toReal⁻¹)) (Vt := V ^ ((1 + a i) / 2))
      (Y := h j * v ^ (a j - 1)) hCs.le hCm.le hCb.le (by positivity) (by positivity)
      (by positivity) hhi.le (by positivity) (by positivity) hexp₁.2 hlog
      (by linarith [mul_pos hCe hCb])).trans (le_of_eq ?_))
    rw [hD5]; ring
  have hsecond : normRow Φ ≤ ENNReal.ofReal
      (F * (h i * V ^ (a i / 2) * u ^ (-a i) * v ^ (a j))) := by
    have hhi := hh i
    have hhj := hh j
    refine (hspace Φ conv hΦ hconv _ hexp₂.1).trans ?_
    refine (mul_le_mul' le_rfl (hyoung.2.trans (mul_le_mul' hmaj hΦ₁))).trans ?_
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hhj := hh j
    have hhi := hh i
    refine (le_of_eq (by ring)).trans ((absorb (Cs := Cs) (Cm := Cm) (Cb := Cb) (Q := Q) (A := A)
      (D := d ^ (-l)) (lg := Real.log (1/d) ^ 4) (hi := h i) (M := u ^ (-a i))
      (Vx := V ^ (1 - q₀/2 * (![3, (2 : ℝ≥0∞)] i).toReal⁻¹)) (Vt := V ^ (a i / 2))
      (Y := h j * v ^ (a j)) hCs.le hCm.le hCb.le (by positivity) (by positivity)
      (by positivity) hhi.le (by positivity) (by positivity) hexp₂.2 hlog
      (by linarith [mul_pos hCe hCb])).trans (le_of_eq ?_))
    rw [hD5]; ring
  have hthird : u ≤ 1 / 2 → normRow Φ ≤ ENNReal.ofReal
      (F * (G * u * v ^ (a j - 1)) + Ce * d ^ (6 : ℝ)) := by
    intro hu2
    have htest : ((∑' x, ENNReal.ofReal (Φ x)) + eLpNorm Φ 2 Measure.count +
        (∑' x, ENNReal.ofReal (normalizedTwoPoint L β x * Φ x))) ≤
          ENNReal.ofReal (d ^ (-(2 : ℝ))) := by
      refine (scale_polynomial_test hβ Φ hΦ).trans ?_
      refine (mul_le_mul' le_rfl hΦ₁).trans ?_
      rw [← ENNReal.ofReal_ofNat 3, ← ENNReal.ofReal_mul (by norm_num)]
      apply ENNReal.ofReal_le_ofReal
      have hvb : v ^ (a j) ≤ 1 := Real.rpow_le_one hv.le hv₁ hab.2.1.1.le
      have hDl : d ^ (-l) ≤ d ^ (-1 : ℝ) := Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by linarith)
      have hsplit : d ^ (-1 : ℝ) = d * d ^ (-(2 : ℝ)) := by
        rw [← Real.rpow_one_add' hd.le (by norm_num)]; norm_num
      have hd2 : 0 < d ^ (-(2 : ℝ)) := Real.rpow_pos_of_pos hd _
      have hhj := hh₁ j
      have hhj0 := (hh j).le
      calc
        (3 : ℝ) * (Cb * d ^ (-l) * twoSourceHeight L β j * v ^ twoSourceExponent j)
            ≤ 3 * (Cb * d ^ (-1 : ℝ) * 1 * 1) := by
          change (3 : ℝ) * (Cb * d ^ (-l) * h j * v ^ a j) ≤ _
          gcongr
        _ = (3 * Cb * d) * d ^ (-(2 : ℝ)) := by rw [hsplit]; ring
        _ ≤ 1 * d ^ (-(2 : ℝ)) := by gcongr
        _ = _ := one_mul _
    refine (hearly hu2 Φ hΦ htest).trans ?_
    refine (add_le_add (mul_le_mul' le_rfl hΦq) le_rfl).trans ?_
    have hhj' := hh j
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    refine add_le_add ?_ le_rfl
    have hhj := hh j
    have hDD : d ^ (-l) * d ^ (-l) ≤ d ^ (-5 * l) := by
      rw [← hD5]
      nlinarith [pow_le_pow_right₀ hD₁ (show 2 ≤ 5 by norm_num)]
    have hCA : Ce * Cb ≤ A := by
      nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hCs.le hCm.le) hCb.le) hQ]
    calc
      _ = (Ce * Cb) * (d ^ (-l) * d ^ (-l)) * (h j * (G * u * v ^ (a j - 1))) := by
        simp only [h, a]; ring
      _ ≤ A * d ^ (-5 * l) * (h j * (G * u * v ^ (a j - 1))) := by gcongr
      _ = _ := by simp only [F]; ring
  have hres := scale_ennreal_interpolation hF (by positivity : 0 ≤ Ce * d ^ (6 : ℝ)) (hh i) hG hV hu hv
    hab.1 hab.2.1 hab.2.2 hfirst hsecond hthird
  exact hres.trans_eq (by simp only [F])

end Z6.Auxiliary2474
end
