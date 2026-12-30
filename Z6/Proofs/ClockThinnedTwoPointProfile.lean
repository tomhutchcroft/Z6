module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.PhiBounds
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Proofs.ScalarRatioInitialTaylorEstimatesAux2
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.StoppedFourierSusceptibilityDifferenceAux
import Z6.Proofs.VolumeBiasedClusterLawsAndMeansTight
import Z6.Proofs.LabelledClockGeneratorAndExactRemainder
import all Z6.Proofs.ClockThinningPastLogTimeWindow
import all Z6.Proofs.SquareDiagramProfileRateAux

/-!
# Thinned two-point transform

The maximal lookback also puts physical frequencies inside the fundamental cube.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary737

private theorem ratio_of_log {q e : ℝ} (hq : 0 < q)
    (hl : |Real.log q| ≤ e) (he : e ≤ 1 / 4) :
    q ≤ 3 / 2 ∧ |q - 1| ≤ 2 * e := by
  have h := Real.log_le_sub_one_of_pos (inv_pos.mpr hq)
  rw [Real.log_inv] at h
  have ha := (abs_le.mp hl)
  have h1 : 1 - e ≤ q⁻¹ := by linarith
  have h2 := mul_le_mul_of_nonneg_right h1 hq.le
  rw [inv_mul_cancel₀ hq.ne'] at h2
  have h3 : q ≤ 3 / 2 := by nlinarith
  have h0 := (abs_nonneg _).trans hl
  exact ⟨h3, abs_le.mpr ⟨by linarith [Real.log_le_sub_one_of_pos hq], by nlinarith⟩⟩

/-- Uniform comparison for any earlier intensity on the logarithmic window. -/
private theorem window {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T : ℝ} {K K' : ℕ → ℝ}
    (hδ : δ ≤ 1e-8) (H : EntryHistory L δ M c₀ K K' T)
    {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hT : flowTime L β ≤ T)
    {d z : ℝ} (hdβ : d = flowLambda L β) (hd : 0 < d) (hd1 : d ≤ 1 / 1000000)
    (hz : 0 ≤ z) (hz' : z ≤ d ^ (-(1 / 10 : ℝ))) {s : ℝ≥0}
    (hs : flowTime L s = flowTime L β - Real.log (1 + 4 * z))
    (hw : ∀ v ∈ Set.Icc 0 (Real.log (1 + 4 * z)), entryS0 L / 2 ≤ flowTime L β - v ∧
      ∃ b : ℝ≥0, s ≤ b ∧ b ≤ β ∧ flowTime L b = flowTime L β - v ∧
        flowLambda L b ≤ 2 * flowLambda L β ∧ flowG L b ≤ 2 * flowG L β)
    {a : ℝ≥0} (ha : s ≤ a) (hab : a ≤ β) :
    entryS0 L / 2 ≤ flowTime L a ∧ flowLambda L a ≤ 2 * d ∧
    1 ≤ chiReal L β / chiReal L a ∧
    flowS L a / flowS L β ≤ 3 / 2 ∧ |flowS L a / flowS L β - 1| ≤ 16 * d * z := by
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have Hx (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) β) :
      0 < x ∧ ENNReal.ofReal x < criticalIntensity L ∧
      entryS0 L / 2 ≤ flowTime L x ∧ flowTime L x ≤ T ∧ flowLambda L x ≤ 2 * d := by
    have hx0 := a.coe_nonneg.trans hx.1
    have hxc := (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
    have hxt := Auxiliary269.flowTime_mono_real hx0 hx.2 hb
    have hst := Auxiliary269.flowTime_mono_real s.coe_nonneg
      ((NNReal.coe_le_coe.mpr ha).trans hx.1) hxc
    obtain ⟨hh, b, -, hbβ, hbt, hbl, -⟩ :=
      hw (flowTime L β - flowTime L x) ⟨sub_nonneg.mpr hxt, by linarith only [hst, hs]⟩
    rw [sub_sub_cancel] at hh hbt
    have he : (b : ℝ) = x := (Auxiliary774.flowTime_strictMonoOn hL).1.injOn
      ((Auxiliary774.mem_carrier_iff hL).mpr ⟨b.coe_nonneg,
        (ENNReal.ofReal_le_ofReal (NNReal.coe_le_coe.mpr hbβ)).trans_lt hb⟩)
      ((Auxiliary774.mem_carrier_iff hL).mpr ⟨hx0, hxc⟩) hbt
    have hxpos : 0 < x := hx0.lt_of_ne fun heq => by
      rw [← heq, Auxiliary774.flowTime_zero] at hh
      linarith only [hh, Auxiliary643.two_le_entryS0 hL]
    exact ⟨hxpos, hxc, hh, hxt.trans hT, by rwa [hdβ, ← he]⟩
  have hab' : (a : ℝ) ≤ β := hab
  obtain ⟨ha0, hac, hat, -, hal⟩ := Hx a ⟨le_rfl, hab'⟩
  have htime := Auxiliary269.flowTime_mono_real ha0.le hab' hb
  have hr : 1 ≤ chiReal L β / chiReal L a :=
    (one_le_div (chiReal_pos hac)).mpr (Auxiliary501.chiReal_mono hab' hb)
  refine ⟨hat, hal, hr, ?_⟩
  have hclock (x : ℝ) (hx : x ∈ Set.Icc (a : ℝ) β) :
      derivWithin (flowTime L) (Set.Ici 0) x ≠ 0 := by
    obtain ⟨hx0, hc, -⟩ := Hx x hx
    rw [derivWithin_flowTime hx0.le hc]
    exact (mul_pos (Auxiliary774.flowG_pos' hL hx0.le hc) (chiReal_pos hc)).ne'
  have hsec := Auxiliary643.secant hab' ha0 htime (f := fun x => Real.log (flowS L x))
    (r := uRate L) (lo := -(2*d)) (hi := 2*d) hclock (by
      intro x hx
      obtain ⟨hx0, hc, _, _, _⟩ := Hx x hx
      have hdiff := (Auxiliary645.differentiableAt_flowS hx0 hc).log (flowS_pos hL hx0 hc).ne'
      rw [uRate, timeDeriv, div_mul_cancel₀ _ (hclock x hx),
        derivWithin_of_mem_nhds (Ici_mem_nhds hx0)]
      exact hdiff.hasDerivAt) (by
      intro x hx
      obtain ⟨hx0, hc, hlo, hhi, hxl⟩ := Hx x hx
      exact abs_le.mp ((Auxiliary383.uRate_abs_le hL hδ H (β := ⟨x, hx0.le⟩) hx0
        (lt_of_eq_of_lt (ENNReal.ofReal_coe_nnreal (p := (⟨x, hx0.le⟩ : ℝ≥0))).symm hc) hlo hhi).trans hxl))
  have hv : flowTime L β - flowTime L a ≤ 4*z := by
    have hsa := Auxiliary269.flowTime_mono_real s.coe_nonneg (NNReal.coe_le_coe.mpr ha) hac
    linarith only [hsa, hs, Real.log_le_sub_one_of_pos (show 0 < 1+4*z by positivity)]
  have hsa := flowS_pos hL ha0 hac
  have hsb := flowS_pos hL (ha0.trans_le hab') hb
  have hlog : |Real.log (flowS L a / flowS L β)| ≤ 8*d*z := by
    rw [Real.log_div hsa.ne' hsb.ne', abs_le]
    have hu := mul_le_mul_of_nonneg_left hv hd.le
    constructor <;> linarith only [hu, hsec.1, hsec.2]
  have hdz := (Auxiliary643.lam_mul_le hd hz').trans
    ((Auxiliary643.rpow_nine_tenths_le hd (by linarith only [hd1])).trans (Auxiliary643.sqrt_small hd1))
  simpa only [show 2 * (8*d*z) = 16*d*z by ring] using
    ratio_of_log (div_pos hsa hsb) hlog (by linarith only [hdz])

private theorem scale_id {L : ℕ} {a β : ℝ≥0}
    (ha : 0 < chiReal L a) (hb : 0 < chiReal L β) (hS : 0 < flowS L β) :
    chiReal L β / chiReal L a * corrLength L a ^ 2 =
      flowS L a / flowS L β * corrLength L β ^ 2 := by
  rw [corrLength_sq, corrLength_sq,
    show xiSqReal L β = flowS L β * chiReal L β from (div_mul_cancel₀ _ hb.ne').symm,
    show xiSqReal L a = flowS L a * chiReal L a from (div_mul_cancel₀ _ ha.ne').symm]
  field_simp

private theorem physical {L : ℕ} (hL : 1 ≤ L) {a β : ℝ≥0}
    (ha : (a : ℝ≥0∞) < criticalIntensity L) (hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
    (hS : 0 < flowS L β) {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (ht : flowTime L a = flowTime L β - Real.log (1 + 4 * d ^ (-(1/10 : ℝ))))
    (hl : entryS0 L / 2 ≤ flowTime L a) (hq : flowS L a / flowS L β ≤ 3 / 2)
    (k : EuclideanSpace ℝ (Fin 6)) (hk : ‖k‖ * corrLength L β ≤ d ^ (-(1/1000000 : ℝ))) :
    torusFreqNorm (F19.rescaledTorusFrequency 1 k) = ‖k‖ := by
  have hac : ENNReal.ofReal (a : ℝ) < criticalIntensity L := by simpa using ha
  have hχa := chiReal_pos hac
  have hχb := chiReal_pos hb
  have hχ : 2 ≤ chiReal L a := by
    rw [← exp_flowTime hac]
    linarith only [hl, Auxiliary643.two_le_entryS0 hL, Real.add_one_le_exp (flowTime L a)]
  have hξ := Auxiliary789.corrLength_ge_half ha hχ
  have hr : chiReal L β / chiReal L a = 1 + 4 * d ^ (-(1/10 : ℝ)) := by
    rw [← Real.exp_log (div_pos hχb hχa), Real.log_div hχb.ne' hχa.ne']
    change Real.exp (flowTime L β - flowTime L a) = _
    rw [ht, sub_sub_cancel, Real.exp_log (by positivity)]
  have hs := scale_id hχa hχb hS
  rw [hr] at hs
  have hpow : (d ^ (-(1/1000000 : ℝ))) ^ 2 ≤ d ^ (-(1/10 : ℝ)) := by
    rw [← Real.rpow_mul_natCast hd.le]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)
  have hlow : d ^ (-(1/10 : ℝ)) < (2 * corrLength L β) ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 1/2) hξ 2)
      (show 0 ≤ 1 + 4 * d ^ (-(1/10 : ℝ)) by positivity)
    linarith only [h1, hs, mul_le_mul_of_nonneg_right hq (sq_nonneg (corrLength L β)),
      sq_nonneg (corrLength L β)]
  have hlt := (pow_lt_pow_iff_left₀ (by positivity : 0 ≤ d ^ (-(1/1000000 : ℝ)))
    (mul_nonneg (by norm_num) (corrLength_nonneg L β)) (by decide : 2 ≠ 0)).mp
      (hpow.trans_lt hlow)
  have hk2 : ‖k‖ < 2 :=
    lt_of_mul_lt_mul_right (hk.trans_lt hlt) (corrLength_nonneg L β)
  rw [← mul_one (torusFreqNorm _)]
  apply Auxiliary434.frequency_eq_norm (by norm_num)
  intro i
  have hi : |k i| ≤ ‖k‖ := PiLp.norm_apply_le (p := 2) k i
  have hh := abs_lt.mp (hi.trans_lt (hk2.trans (show (2:ℝ) < Real.pi * 1 by
    linarith [Real.pi_gt_three])))
  exact ⟨hh.1, hh.2.le⟩

private theorem earlier_frequency {d l x y r q : ℝ} (hd : 0 < d) (hl : 0 < l)
    (hld : l ≤ 2*d) (hx : 0 ≤ x) (hx' : x ≤ d ^ (-(1/1000000 : ℝ)))
    (hr : 1 ≤ r) (hq : q ≤ 3 / 2) (he : r * y ^ 2 = q * x ^ 2) :
    y ≤ 2 * d ^ (-(1/1000000 : ℝ)) ∧ y ≤ 2 * l ^ (-(1/1000000 : ℝ)) := by
  have hy : y ≤ 4/3 * x := by
    by_contra! h
    have hy2 := pow_lt_pow_left₀ h (by positivity) (by decide : 2 ≠ 0)
    linarith only [hy2, he, mul_le_mul_of_nonneg_right hr (sq_nonneg y),
      mul_le_mul_of_nonneg_right hq (sq_nonneg x), sq_nonneg x]
  have h2 : d ^ (-(1/1000000 : ℝ)) ≤ 3/2 * l ^ (-(1/1000000 : ℝ)) := by
    have hc : (2:ℝ) ^ (1/1000000 : ℝ) ≤ 3/2 := by
      refine (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (1/1000000:ℝ) ≤ 1/2)).trans ?_
      rw [← Real.sqrt_eq_rpow, Real.sqrt_le_iff]
      norm_num
    rw [Real.rpow_neg hd.le, Real.rpow_neg hl.le, ← div_eq_mul_inv,
      inv_le_iff_one_le_mul₀ (by positivity), div_mul_eq_mul_div, one_le_div (by positivity)]
    refine (Real.rpow_le_rpow hl.le hld (by norm_num : (0:ℝ) ≤ 1/1000000)).trans ?_
    rw [Real.mul_rpow (by norm_num) hd.le]
    exact mul_le_mul_of_nonneg_right hc (by positivity)
  constructor <;> linarith only [hy, hx, hx', h2]

private theorem entry_profile {j d c y C : ℝ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hd2 : d ≤ (c/2)^2)
    (hc : 0 < c) (hj : 0 < j) (hjd : c * j ≤ 2*d)
    (hy : y ≤ 2 * d ^ (-(1/1000000 : ℝ))) :
    max 1 y ≤ 4 * j ^ (-(1/128 : ℝ)) ∧
    C * (max 1 y)^4 * Real.sqrt j ≤ 16 * |C| * d ^ (2/100000 : ℝ) := by
  have hjs : j ≤ Real.sqrt d := by
    have hs : Real.sqrt d ≤ c/2 := (Real.sqrt_le_iff.mpr ⟨by positivity, hd2⟩)
    apply le_of_mul_le_mul_left _ hc
    nlinarith only [hjd, mul_le_mul_of_nonneg_right hs (Real.sqrt_nonneg d), Real.sq_sqrt hd.le]
  have h1 : 1 ≤ d ^ (-(1/1000000 : ℝ)) := by
    simpa using Real.rpow_le_rpow_of_nonpos hd hd1 (by norm_num : -(1/1000000:ℝ) ≤ 0)
  have hm : max 1 y ≤ 2 * d ^ (-(1/1000000 : ℝ)) := max_le (by linarith only [h1]) hy
  rw [Real.sqrt_eq_rpow] at hjs
  constructor
  · have h := Real.rpow_le_rpow_of_nonpos hj hjs (by norm_num : -(1/128:ℝ) ≤ 0)
    rw [← Real.rpow_mul hd.le] at h
    have hb := Real.rpow_le_rpow_of_exponent_ge hd hd1
      (by norm_num : (1/2:ℝ) * -(1/128) ≤ -(1/1000000))
    linarith only [hm, hb, h, h1]
  · have hnn : 0 ≤ max 1 y := le_trans zero_le_one (le_max_left _ _)
    rw [Real.sqrt_eq_rpow]
    calc
      _ ≤ |C| * (2 * d ^ (-(1/1000000 : ℝ)))^4 * (d ^ (1/2:ℝ)) ^ (1/2:ℝ) := by
        gcongr
        exact le_abs_self C
      _ = 16 * |C| * d ^ ((-(1/1000000:ℝ)) * (4:ℕ) + (1/2) * (1/2)) := by
        rw [Real.rpow_add hd, Real.rpow_mul_natCast hd.le, Real.rpow_mul hd.le]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num)) (by positivity)

private theorem denominator {x y r q p z : ℝ} (hr : 1 ≤ r) (hz : 0 ≤ z)
    (hp : 0 < p) (hp1 : p ≤ 1) (he : r * y ^ 2 = q * x ^ 2) :
    |p / r - 1 / (1 + z + x ^ 2 / 12)| ≤
      |p⁻¹ - 1 - y ^ 2 / 12| + |r - 1 - z| + |q - 1| := by
  let B := 1 + z + x^2/12
  have hB : 1 ≤ B := by dsimp [B]; nlinarith [sq_nonneg x]
  have hB0 := zero_lt_one.trans_le hB
  have hr0 := zero_lt_one.trans_le hr
  have hid : p / r - 1 / B =
      -(p / B) * (p⁻¹ - 1 - y ^ 2 / 12) +
      -(p / r / B) * (r - 1 - z) + -(p / r * (x ^ 2 / 12 / B)) * (q - 1) := by
    field_simp
    unfold B
    linear_combination -p * he
  have hbound {a b : ℝ} (ha : 0 ≤ a) (ha1 : a ≤ 1) : |-a * b| ≤ |b| := by
    rw [abs_mul, abs_neg, abs_of_nonneg ha]
    exact mul_le_of_le_one_left (abs_nonneg _) ha1
  have hpr : p / r ≤ 1 := (div_le_one hr0).mpr (hp1.trans hr)
  rw [hid]
  refine (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
    (add_le_add (hbound (by positivity) ((div_le_one hB0).mpr (hp1.trans hB)))
      (hbound (by positivity) ((div_le_one hB0).mpr (hpr.trans hB))))) ?_)
  apply hbound (by positivity)
  exact (mul_le_of_le_one_left (by positivity) hpr).trans
    ((div_le_one hB0).mpr (by unfold B; linarith))

private theorem ratio_error {r g v z d D G χ A C : ℝ} (hz : 0 ≤ z) (hg : 0 ≤ g)
    (hg' : g ≤ C*d) (hv : v ≤ Real.log (1 + 2*z)) (hD : 0 < D * G * χ)
    (hi : (D * G * χ)⁻¹ ≤ A * d)
    (hr : |r - 1 - z| ≤ 4 * g * v * z + z ^ 2 / (2 * D * G * χ)) :
    |r - 1 - z| ≤ (8*C + A) * d * z ^ 2 := by
  have hv' : v ≤ 2*z := by
    linarith only [hv, Real.log_le_sub_one_of_pos (show 0 < 1 + 2*z by positivity)]
  refine hr.trans (add_le_add (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left hv' (show 0 ≤ 4*g by positivity)) hz) le_rfl |>.trans ?_)
  have hid : z ^ 2 / (2 * D * G * χ) = z ^ 2 * (D * G * χ)⁻¹ / 2 := by
    rw [show 2 * D * G * χ = 2 * (D * G * χ) by ring, div_mul_eq_div_div_swap]
    simp only [div_eq_mul_inv]
  rw [hid]
  linarith only [mul_le_mul_of_nonneg_right hg' (sq_nonneg z),
    mul_le_mul_of_nonneg_left ((show (D * G * χ)⁻¹ / 2 ≤ (D * G * χ)⁻¹ by
      linarith [inv_pos.mpr hD]).trans hi) (sq_nonneg z)]

private theorem total_error {p r x y q z d A C B : ℝ} {f : ℂ}
    (hd : 0 < d) (hd1 : d ≤ 1) (hz : 0 ≤ z) (hr : 1 ≤ r) (hp : 0 < p) (hp1 : p ≤ 1)
    (hA : 0 < A) (hC : 0 < C) (hB : 0 < B)
    (he : r * y ^ 2 = q * x ^ 2)
    (hf : ‖f - ((p / r : ℝ) : ℂ)‖ ≤ C * d * z * min 1 (4*z))
    (hprof : |p⁻¹ - 1 - y^2/12| ≤ B * d ^ (2/100000 : ℝ))
    (hrz : |r - 1 - z| ≤ (8*C + A) * d * z ^ 2)
    (hq : |q - 1| ≤ 16 * d * z) :
    ‖f - ((1 / (1 + z + x ^ 2 / 12) : ℝ) : ℂ)‖ ≤
      (B + 9*C + A + 16) * d ^ (2/100000 : ℝ) * (1 + z)^2 := by
  refine (norm_sub_le_norm_sub_add_norm_sub f ((p/r : ℝ) : ℂ) _).trans ?_
  rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  have hf' := hf.trans (mul_le_of_le_one_right (by positivity) (min_le_left _ _))
  refine (add_le_add hf' ((denominator hr hz hp hp1 he).trans
    (add_le_add (add_le_add hprof hrz) hq))).trans ?_
  have hd' : d ≤ d ^ (2/100000 : ℝ) := by
    simpa using Real.rpow_le_rpow_of_exponent_ge hd hd1 (by norm_num : (2/100000:ℝ) ≤ 1)
  have hz1 : z ≤ (1+z)^2 := by nlinarith
  have hz2 : z^2 ≤ (1+z)^2 := by nlinarith
  have h1 : 1 ≤ (1+z)^2 := by nlinarith
  calc
    _ ≤ C * d ^ (2/100000 : ℝ) * (1+z)^2 +
        (B * d ^ (2/100000 : ℝ) * (1+z)^2 + (8*C+A) * d ^ (2/100000 : ℝ) * (1+z)^2 +
        16 * d ^ (2/100000 : ℝ) * (1+z)^2) := by
          have hb := le_mul_of_one_le_right
            (show 0 ≤ B * d ^ (2/100000 : ℝ) by positivity) h1
          gcongr
    _ = _ := by ring

private theorem fourier_error {L : ℕ} {β γ : ℝ≥0}
    (hγ : (γ : ℝ≥0∞) < criticalIntensity L) (hχ : 0 < chiReal L β)
    (k : EuclideanSpace ℝ (Fin 6)) (test : Site → (Bond → Bool) → ℝ)
    (E : ℝ) :
    let θ := F19.rescaledTorusFrequency 1 k
    let err (x : Site) :=
      (∫ ω in {ω | x ∈ cluster ω 0}, test x ω ∂percolationMeasure L β) -
        (twoPoint L γ x).toReal
    let f (x : Site) (ω : Bond → Bool) := if x ∈ cluster ω 0 then test x ω else 0
    let term (x : Site) :=
      F16.latticePhase k x * ((∫ ω, f x ω ∂percolationMeasure L β) : ℂ)
    (∀ x, IntegrableOn (test x) {ω | x ∈ cluster ω 0} (percolationMeasure L β) ∧ 0 ≤ err x) →
    Summable (fun x => (err x : ℂ) * mFourier x θ) →
    ‖∑' x, (err x : ℂ) * mFourier x θ‖ ≤ ∑' x, err x →
    (∑' x, err x) / chiReal L β ≤ E →
    (∀ x, Integrable (f x) (percolationMeasure L β)) ∧ Summable term ∧
    ‖(∑' x, term x) / (chiReal L β : ℂ) -
      ((phi L γ θ / (chiReal L β / chiReal L γ) : ℝ) : ℂ)‖ ≤ E := by
  intro θ err f term hint hsum hnorm hmass
  have hγχ : 0 < chiReal L γ := chiReal_pos (by simpa using hγ)
  refine ⟨fun x => (integrable_indicator_iff (measurableSet_mem_cluster x)).mpr
    (hint x).1, ?_⟩
  let t (x : Site) := (normalizedTwoPoint L γ x : ℂ) * mFourier x θ
  have ht : Summable t := (Auxiliary269.fourier_facts _ (normalizedTwoPoint_nonneg L γ)
    (summable_normalizedTwoPoint hγ)).1 θ
  have hterm : term = fun x => (err x : ℂ) * mFourier x θ + (chiReal L γ : ℂ) * t x := by
    funext x
    have hInt : ∫ ω, f x ω ∂percolationMeasure L β =
        ∫ ω in {ω | x ∈ cluster ω 0}, test x ω ∂percolationMeasure L β :=
      integral_indicator (measurableSet_mem_cluster x)
    have hphase : F16.latticePhase k x = mFourier x θ := (Auxiliary855.phase_eq k x).symm
    simp only [term, integral_complex_ofReal, hInt, hphase, err, t, normalizedTwoPoint, Complex.ofReal_sub,
      Complex.ofReal_div]
    have hne := Complex.ofReal_ne_zero.mpr hγχ.ne'
    field_simp
    ring
  rw [hterm]
  refine ⟨hsum.add (ht.mul_left _), ?_⟩
  have ht' : ∑' x, t x = (phi L γ θ : ℂ) := phiHat_eq_ofReal_phi L γ θ
  rw [hsum.tsum_add (ht.mul_left _), tsum_mul_left, ht', add_div,
    Complex.ofReal_div, Complex.ofReal_div, div_div_eq_mul_div, mul_comm (phi L γ θ : ℂ),
    add_sub_cancel_right, norm_div, Complex.norm_real, Real.norm_of_nonneg hχ.le]
  exact (div_le_div_of_nonneg_right hnorm hχ.le).trans hmass

end Auxiliary737

open Auxiliary737

end Z6

end
