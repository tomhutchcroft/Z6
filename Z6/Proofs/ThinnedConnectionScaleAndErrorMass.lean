module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec9
import Z6.Assembly.ChiBijection
import Z6.Assembly.LambdaFlow
import Z6.Assembly.StoppedPositiveLossBounds
import Z6.Assembly.StoppedScalarRatios
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.EntryInitialSpatialScale
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.FourierMarkNorm
import Z6.Model.CriticalFinite

/-!
# Scale and error mass of connection thinning

The mass estimate integrates finite sums of the loss inequality, using the susceptibility
derivative to bound each such sum uniformly.
-/

open MeasureTheory Filter
open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate
open Set

public section

namespace Z6

private theorem thinning_history_rates {L : ℕ} {δ M s T : ℝ}
    (hL : 1 ≤ L) (hP : ProvisionalBounds L δ M s T) {b : ℝ≥0}
    (hb0 : 0 < b) (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hs : s ≤ flowTime L b) (hT : flowTime L b ≤ T) :
    |gRate L b| ≤ 10 * flowLambda L b ∧ |uRate L b| ≤ 10 * flowLambda L b := by
  have hbc : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
  have hlam := flowLambda_pos hL (show (0 : ℝ) < b from hb0) hbc
  obtain ⟨hg, hv, hd, -⟩ := hP.2.2.2 b b.coe_nonneg hbc hs hT
  have hδ : δ ≤ 1e-5 := hP.2.1
  have hcentered {q a c : ℝ} (ha : 0 ≤ a) (hc : a + δ ≤ c)
      (hq : |q + a| ≤ δ) : |q| ≤ c := by
    obtain ⟨hl, hu⟩ := abs_le.mp hq
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hg' : |gRate L b| ≤ 4 * flowLambda L b := by
    have hh := hcentered (a := 3) (c := 4) (by norm_num) (by linarith) hg
    rwa [abs_div, abs_of_pos hlam, div_le_iff₀ hlam] at hh
  have hv' : |vRate L b| ≤ 7 * flowLambda L b := by
    have hh := hcentered (a := 6) (c := 7) (by norm_num) (by linarith) hv
    rwa [abs_div, abs_of_pos hlam, div_le_iff₀ hlam] at hh
  have hd' : |2 * vRate L b - 3 * uRate L b| ≤ 11 * flowLambda L b := by
    have hh := hcentered (a := 21 / 2) (c := 11) (by norm_num) (by linarith) hd
    rw [(lambda_flow hL hb0 hb).2] at hh
    have he : (2 * vRate L b - 3 * uRate L b) * flowLambda L b / flowLambda L b ^ 2 =
        (2 * vRate L b - 3 * uRate L b) / flowLambda L b := by field_simp
    rwa [he, abs_div, abs_of_pos hlam, div_le_iff₀ hlam] at hh
  obtain ⟨hvl, hvu⟩ := abs_le.mp hv'
  obtain ⟨hdl, hdu⟩ := abs_le.mp hd'
  exact ⟨by linarith, abs_le.mpr ⟨by linarith, by linarith⟩⟩

private theorem thinning_inverse {L : ℕ} (hL : 1 ≤ L) :
    ∃ intensity : ℝ → ℝ≥0,
      (∀ s : ℝ, 0 ≤ s → (intensity s : ℝ≥0∞) < criticalIntensity L ∧
        flowTime L (intensity s) = s) ∧
      (∀ s : ℝ, 0 < s → HasDerivAt (fun u => (intensity u : ℝ))
        (Real.exp (-s) / flowG L (intensity s)) s) := by
  have himage := (chi_bijection hL).2.2
  have hpre (s : ℝ≥0) : ∃ b : ℝ≥0,
      (b : ℝ≥0∞) < criticalIntensity L ∧ flowTime L b = s := by
    have hs : (s : ℝ) ∈ flowTime L '' {x | 0 ≤ x ∧ ENNReal.ofReal x < criticalIntensity L} := by
      rw [himage]
      exact s.coe_nonneg
    obtain ⟨x, ⟨hx, hxc⟩, hxs⟩ := hs
    let b : ℝ≥0 := ⟨x, hx⟩
    refine ⟨b, ?_, hxs⟩
    rwa [← ENNReal.ofReal_coe_nnreal]
  choose b hb using hpre
  have hcore := (Auxiliary745.core hL b hb).2.1
  refine ⟨fun s => b s.toNNReal, fun s hs => ⟨(hb _).1, ?_⟩, hcore⟩
  exact (hb _).2.trans (Real.coe_toNNReal _ hs)

private theorem thinning_log_remainder {d z : ℝ} (hd : 0 < d) (hz : 0 ≤ z) :
    |d * Real.log (1 + z / d) - z| ≤ z ^ 2 / (2 * d) := by
  generalize hx : z / d = x
  have hx0 : 0 ≤ x := hx ▸ div_nonneg hz hd.le
  have hz' : z = x * d := (div_eq_iff hd.ne').mp hx
  have hlo := Real.le_log_one_add_of_nonneg hx0
  have hpoly : x - x ^ 2 / 2 ≤ 2 * x / (x + 2) := by
    rw [le_div_iff₀ (by positivity)]
    nlinarith only [mul_nonneg (sq_nonneg x) hx0]
  have hhi : Real.log (1 + x) ≤ x := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + x by positivity)]
  rw [hz', abs_of_nonpos (by nlinarith only [mul_le_mul_of_nonneg_left hhi hd.le])]
  calc
    -(d * Real.log (1 + x) - x * d) ≤ d * (x ^ 2 / 2) := by
      have := mul_le_mul_of_nonneg_left (hpoly.trans hlo) hd.le
      linarith
    _ = (x * d) ^ 2 / (2 * d) := by field_simp

private theorem thinning_integral_scale {f k : ℝ → ℝ} {a v z : ℝ}
    (hv : 0 ≤ v) (ha : 0 ≤ a) (hav : a * v ≤ 1 / 4)
    (hf : IntervalIntegrable f volume 0 v)
    (hfk : ∀ u ∈ Icc 0 v, f u = Real.exp u * Real.exp (k u))
    (hk : ∀ u ∈ Icc 0 v, |k u| ≤ a * u)
    (hlower : ∀ u ∈ Icc 0 v, Real.exp u / 2 ≤ f u)
    (hz : (∫ u in (0 : ℝ)..v, f u) ≤ z) :
    Real.exp v - 1 ≤ 2 * z ∧
      |Real.exp v - 1 - ∫ u in (0 : ℝ)..v, f u| ≤ 4 * a * v * z := by
  have he : IntervalIntegrable Real.exp volume 0 v := Real.continuous_exp.intervalIntegrable _ _
  have hei : (∫ u in (0 : ℝ)..v, Real.exp u) = Real.exp v - 1 := by
    simpa only [Real.exp_zero] using (integral_exp (a := 0) (b := v))
  have hhalf := intervalIntegral.integral_mono_on hv (he.div_const 2) hf hlower
  rw [intervalIntegral.integral_div, hei] at hhalf
  have hb : Real.exp v - 1 ≤ 2 * z := by linarith only [hhalf, hz]
  refine ⟨hb, ?_⟩
  have hdiff : IntervalIntegrable (fun u => Real.exp u - f u) volume 0 v := he.sub hf
  have hebound : ∀ u ∈ Icc 0 v, |Real.exp u - f u| ≤ (2 * a * v) * Real.exp u := by
    intro u hu
    have hku := (hk u hu).trans (mul_le_mul_of_nonneg_left hu.2 ha)
    have hh := Real.abs_exp_sub_one_le (hku.trans (hav.trans (by norm_num)))
    calc
      |Real.exp u - f u| = Real.exp u * |Real.exp (k u) - 1| := by
        rw [hfk u hu, abs_sub_comm, ← mul_sub_one, abs_mul, abs_of_pos (Real.exp_pos u)]
      _ ≤ (2 * a * v) * Real.exp u := by
        rw [mul_comm (2 * a * v), mul_assoc 2 a v]
        exact mul_le_mul_of_nonneg_left (hh.trans (mul_le_mul_of_nonneg_left hku (by norm_num)))
          (Real.exp_pos u).le
  rw [← hei, ← intervalIntegral.integral_sub he hf]
  calc
    |∫ u in (0 : ℝ)..v, Real.exp u - f u| ≤
        ∫ u in (0 : ℝ)..v, |Real.exp u - f u| := by
      simpa only [Real.norm_eq_abs] using intervalIntegral.norm_integral_le_integral_norm hv
        (f := fun u => Real.exp u - f u)
    _ ≤ ∫ u in (0 : ℝ)..v, (2 * a * v) * Real.exp u :=
      intervalIntegral.integral_mono_on hv hdiff.abs (he.const_mul _) hebound
    _ = (2 * a * v) * (Real.exp v - 1) := by rw [intervalIntegral.integral_const_mul, hei]
    _ ≤ 4 * a * v * z := by
      nlinarith only [mul_le_mul_of_nonneg_left hb (show 0 ≤ 2 * a * v by positivity)]

private theorem thinning_error_sum {L : ℕ} {γ β : ℝ≥0} (hL : 1 ≤ L)
    (hγ : 0 < γ) (hγβ : γ ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {e : Site → ℝ} {w : ℝ → ℝ} {A z : ℝ} (hA : 0 ≤ A)
    (he : ∀ x, 0 ≤ e x)
    (hsum : ∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
      lossP L b < ⊤ ∧ (∑' x : Site, lossPDisp L b x) = lossP L b)
    (hP : ∀ b ∈ Icc (γ : ℝ) (β : ℝ), (lossP L b.toNNReal).toReal ≤
      A * (flowG L b ^ 2 * chiReal L b ^ 3) ∧ flowG L b ≤ 2 * flowG L β)
    (hw : ∀ b ∈ Icc (γ : ℝ) (β : ℝ), 0 ≤ w b ∧
      w b ≤ z / (flowG L β * chiReal L β))
    (hpoint : ∀ x : Site,
      let τ (b : ℝ) := (twoPoint L b.toNNReal x).toReal
      let rhs (b : ℝ) := w b * ((lossPDisp L b.toNNReal x).toReal -
        entryJ L * derivWithin τ (Ici 0) b)
      IntervalIntegrable rhs volume (γ : ℝ) (β : ℝ) ∧
      e x ≤ ∫ b in (γ : ℝ)..(β : ℝ), rhs b) :
    Summable e ∧ (∑' x, e x) ≤ 2 * A * z * (chiReal L β - chiReal L γ) := by
  let rhs (x : Site) (b : ℝ) := w b * ((lossPDisp L b.toNNReal x).toReal -
    entryJ L * derivWithin (fun r : ℝ => (twoPoint L r.toNNReal x).toReal) (Ici 0) b)
  let dχ (b : ℝ) := flowG L b * chiReal L b ^ 2
  have hγβ' : (γ : ℝ) ≤ β := hγβ
  have hγ' : (0 : ℝ) < γ := hγ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hsub : ∀ b ∈ Icc (γ : ℝ) (β : ℝ), ENNReal.ofReal b < criticalIntensity L :=
    fun b hb => (ENNReal.ofReal_le_ofReal hb.2).trans_lt hβ'
  have hpos : ∀ b ∈ Icc (γ : ℝ) (β : ℝ), 0 < b := fun _ hb => hγ'.trans_le hb.1
  have hder : ∀ b ∈ Icc (γ : ℝ) (β : ℝ), HasDerivAt (chiReal L) (dχ b) b :=
    fun b hb => (Auxiliary745.chi_deriv hL (hpos b hb).le (hsub b hb)).2.hasDerivAt (Ici_mem_nhds (hpos b hb))
  have hdi : IntervalIntegrable dχ volume (γ : ℝ) (β : ℝ) := by
    apply ContinuousOn.intervalIntegrable_of_Icc hγβ'
    have hGc : ContinuousOn (flowG L) (Icc (γ : ℝ) (β : ℝ)) := fun b hb =>
      (Auxiliary645.differentiableAt_flowG (hpos b hb) (hsub b hb)).continuousAt.continuousWithinAt
    have hχc : ContinuousOn (chiReal L) (Icc (γ : ℝ) (β : ℝ)) :=
      fun b hb => (hder b hb).continuousAt.continuousWithinAt
    exact hGc.mul (hχc.pow 2)
  have hi : (∫ b in (γ : ℝ)..(β : ℝ), dχ b) = chiReal L β - chiReal L γ :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt (by rwa [uIcc_of_le hγβ']) hdi
  have hGβ := (Auxiliary745.chi_deriv hL β.coe_nonneg hβ').1
  have hχβ := chiReal_pos hβ'
  have hfinite (S : Finset Site) : ∑ x ∈ S, e x ≤ 2 * A * z * (chiReal L β - chiReal L γ) := by
    have hri (x : Site) : IntervalIntegrable (rhs x) volume (γ : ℝ) (β : ℝ) := (hpoint x).1
    have hj := entryJ_pos hL
    have hmajor (b : ℝ) (hb : b ∈ Icc (γ : ℝ) (β : ℝ)) :
        ∑ x ∈ S, rhs x b ≤ (2 * A * z) * dχ b := by
      have hbsub : (b.toNNReal : ℝ≥0∞) < criticalIntensity L := hsub b hb
      obtain ⟨hfin, heq⟩ := hsum b.toNNReal hbsub
      have hsle : ∑ x ∈ S, lossPDisp L b.toNNReal x ≤ lossP L b.toNNReal :=
        (sum_le_tsum S).trans_eq heq
      have hsreal : ∑ x ∈ S, (lossPDisp L b.toNNReal x).toReal ≤ (lossP L b.toNNReal).toReal := by
        rw [← ENNReal.toReal_sum]
        · exact ENNReal.toReal_mono hfin.ne hsle
        · intro x hx
          exact ((Finset.single_le_sum (fun _ _ => bot_le) hx).trans_lt
            (hsle.trans_lt hfin)).ne
      have hmono (x : Site) : Monotone fun r : ℝ => (twoPoint L r.toNNReal x).toReal :=
        fun _ _ hrr => ENNReal.toReal_mono (twoPoint_ne_top L _ x)
          (Auxiliary519.twoPoint_mono_intensity L (Real.toNNReal_le_toNNReal hrr) x)
      have hw' := hw b hb
      have hp := hP b hb
      have hG := (Auxiliary745.chi_deriv hL (hpos b hb).le (hsub b hb)).1
      have hχ := chiReal_pos (hsub b hb)
      have hχle : chiReal L b ≤ chiReal L β :=
        (Auxiliary745.chi_strictMonoOn hL).1.monotoneOn
          ((Auxiliary745.mem_iff (criticalIntensity_lt_top L hL).ne).2 ⟨(hpos b hb).le, hsub b hb⟩)
          (Auxiliary745.coe_mem hL hβ) hb.2
      have hP' : (lossP L b.toNNReal).toReal ≤ A * (2 * flowG L β * chiReal L β * dχ b) := by
        refine hp.1.trans (mul_le_mul_of_nonneg_left ?_ hA)
        calc
          flowG L b ^ 2 * chiReal L b ^ 3 = (flowG L b * chiReal L b) * dχ b := by
            dsimp only [dχ]
            ring
          _ ≤ (2 * flowG L β * chiReal L β) * dχ b :=
            mul_le_mul_of_nonneg_right (mul_le_mul hp.2 hχle hχ.le (by positivity))
              (mul_nonneg hG.le (sq_nonneg _))
      calc
        ∑ x ∈ S, rhs x b ≤ ∑ x ∈ S, w b * (lossPDisp L b.toNNReal x).toReal := by
          refine Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left ?_ hw'.1
          exact sub_le_self _ (mul_nonneg hj.le ((hmono x).monotoneOn _).derivWithin_nonneg)
        _ = w b * ∑ x ∈ S, (lossPDisp L b.toNNReal x).toReal := (Finset.mul_sum ..).symm
        _ ≤ w b * (lossP L b.toNNReal).toReal := mul_le_mul_of_nonneg_left hsreal hw'.1
        _ ≤ (z / (flowG L β * chiReal L β)) * (A * (2 * flowG L β * chiReal L β * dχ b)) :=
          (mul_le_mul_of_nonneg_right hw'.2 ENNReal.toReal_nonneg).trans
            (mul_le_mul_of_nonneg_left hP' (hw'.1.trans hw'.2))
        _ = (2 * A * z) * dχ b := by
          field_simp [hGβ.ne', hχβ.ne']
    have hsint : IntervalIntegrable (fun b => ∑ x ∈ S, rhs x b) volume (γ : ℝ) (β : ℝ) := by
      have hfun : (∑ x ∈ S, rhs x) = (fun b => ∑ x ∈ S, rhs x b) := by
        funext b
        simp
      rw [← hfun]
      exact IntervalIntegrable.sum S fun x _ => hri x
    calc
      ∑ x ∈ S, e x ≤ ∑ x ∈ S, ∫ b in (γ : ℝ)..(β : ℝ), rhs x b :=
        Finset.sum_le_sum fun x _ => (hpoint x).2
      _ = ∫ b in (γ : ℝ)..(β : ℝ), ∑ x ∈ S, rhs x b := by
        rw [intervalIntegral.integral_finsetSum fun x _ => hri x]
      _ ≤ ∫ b in (γ : ℝ)..(β : ℝ), (2 * A * z) * dχ b :=
        intervalIntegral.integral_mono_on hγβ' hsint (hdi.const_mul _) hmajor
      _ = _ := by rw [intervalIntegral.integral_const_mul, hi]
  exact ⟨summable_of_sum_le he hfinite, Real.tsum_le_of_sum_le he hfinite⟩

private theorem thinning_fourier {e : Site → ℝ} (he : ∀ x, 0 ≤ e x) (hs : Summable e)
    (θ : UnitAddTorus (Fin 6)) :
    Summable (fun x => (e x : ℂ) * mFourier x θ) ∧
      ‖∑' x, (e x : ℂ) * mFourier x θ‖ ≤ ∑' x, e x := by
  have hnorm (x : Site) : ‖(e x : ℂ) * mFourier x θ‖ ≤ e x := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (he x)]
    exact mul_le_of_le_one_right (he x) (Auxiliary23.norm_mFourier_apply_le θ x)
  have hns : Summable (fun x => ‖(e x : ℂ) * mFourier x θ‖) :=
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hnorm hs
  exact ⟨hns.of_norm, (norm_tsum_le_tsum_norm hns).trans (hns.tsum_le_tsum hnorm hs)⟩

private theorem thinning_weight_bound {d q k z a b : ℝ} (hd : 0 < d) (hq : 0 < q)
    (hz : 0 ≤ z) (hk : k = d⁻¹) (h : q * (b - a) = d * q * Real.log (1 + z / (d * q))) :
    ∀ x ∈ Icc a b, 0 ≤ d * (Real.exp ((x - a) * k) - 1) ∧
      d * (Real.exp ((x - a) * k) - 1) ≤ z / q := by
  have hk0 : 0 ≤ k := hk ▸ inv_nonneg.mpr hd.le
  have hb : (b - a) * k = Real.log (1 + z / (d * q)) := by
    rw [hk, ← div_eq_mul_inv, div_eq_iff hd.ne']
    apply mul_left_cancel₀ hq.ne'
    linear_combination h
  intro x hx
  refine ⟨mul_nonneg hd.le (sub_nonneg.mpr (Real.one_le_exp (mul_nonneg (sub_nonneg.mpr hx.1) hk0))), ?_⟩
  calc
    d * (Real.exp ((x - a) * k) - 1) ≤ d * (Real.exp ((b - a) * k) - 1) := by
      gcongr
      exact hx.2
    _ = z / q := by
      rw [hb, Real.exp_log (by positivity)]
      field_simp
      ring

private theorem thinning_rate_small {l z a : ℝ} (hl : 0 < l) (ha : 1 ≤ a) (hz : 0 ≤ z)
    (hzl : z ≤ l ^ (-(1 / 10 : ℝ))) (hsmall : l ≤ (1 / (16 * a)) ^ 2) :
    a * l * Real.log (1 + 4 * z) ≤ 1 / 4 := by
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  have hq0 : 0 ≤ 1 / (16 * a) := by positivity
  have hq1 : 1 / (16 * a) ≤ 1 := (div_le_one (by positivity)).2 (by linarith)
  have hl1 : l ≤ 1 := hsmall.trans (by nlinarith only [mul_nonneg hq0 (sub_nonneg.mpr hq1), hq1])
  have hpow : l * l ^ (-(1 / 10 : ℝ)) = l ^ (9 / 10 : ℝ) := by
    nth_rw 1 [← Real.rpow_one l]
    rw [← Real.rpow_add hl]
    congr 1
    norm_num
  have hh : l * z ≤ 1 / (16 * a) := calc
    l * z ≤ l * l ^ (-(1 / 10 : ℝ)) := mul_le_mul_of_nonneg_left hzl hl.le
    _ = l ^ (9 / 10 : ℝ) := hpow
    _ ≤ Real.sqrt l := by
      rw [Real.sqrt_eq_rpow]
      exact Real.rpow_le_rpow_of_exponent_ge hl hl1 (by norm_num)
    _ ≤ _ := Real.sqrt_le_iff.mpr ⟨hq0, hsmall⟩
  have hlog : Real.log (1 + 4 * z) ≤ 4 * z := by
    linarith [Real.log_le_sub_one_of_pos (show 0 < 1 + 4 * z by positivity)]
  calc
    a * l * Real.log (1 + 4 * z) ≤ a * l * (4 * z) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    _ = (4 * a) * (l * z) := by ring
    _ ≤ (4 * a) * (1 / (16 * a)) := mul_le_mul_of_nonneg_left hh (by positivity)
    _ = 1 / 4 := by
      field_simp
      norm_num

set_option linter.unusedVariables false in
/-- The time parametrization is a subcritical inverse on the range actually integrated. -/
theorem thinned_connection_scale_and_error_mass_of_inputs
    (h_clock_thinning_past_log_time_window : ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ z : ℝ, 0 ≤ z → z ≤ flowLambda L β ^ (-(1 / 10 : ℝ)) →
          let t := flowTime L β
          let vₛ := Real.log (1 + 4 * z)
          let p (b : ℝ≥0) := 1 - Real.exp (-((b : ℝ) * entryJ L))
          z < clockScale L β ∧
          ∃ βₛ : ℝ≥0, βₛ ≤ β ∧ flowTime L βₛ = t - vₛ ∧
            (∀ v ∈ Set.Icc 0 vₛ, entryS0 L / 2 ≤ t - v ∧
              ∃ b : ℝ≥0, βₛ ≤ b ∧ b ≤ β ∧ flowTime L b = t - v ∧
                flowLambda L b ≤ 2 * flowLambda L β ∧ flowG L b ≤ 2 * flowG L β) ∧
            flowG L β * chiReal L β * ((β : ℝ) - (βₛ : ℝ)) ≥ 2 * z ∧
            ∃ γ : ℝ≥0, 0 < γ ∧ βₛ ≤ γ ∧ γ ≤ β ∧ p γ = p β * (1 - z / clockScale L β))
    (h_clock_thinning_exact_intensity_shift : ∀ (L : ℕ) (hL : 1 ≤ L)
    (β γ : ℝ≥0) (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (z : ℝ) (hz : z ∈ Set.Icc 0 (clockScale L β))
    (hγ : 1 - Real.exp (-((γ : ℝ) * entryJ L)) =
      (1 - Real.exp (-((β : ℝ) * entryJ L))) * (1 - z / clockScale L β)),
    let gx := flowG L β * chiReal L β
    let D := (rangeCount L : ℝ)
    0 < gx ∧ 0 < clockScale L β ∧ γ ≤ β ∧
    gx * ((β : ℝ) - (γ : ℝ)) = D * gx * Real.log (1 + z / (D * gx)) ∧
    gx * ((β : ℝ) - (γ : ℝ)) ≤ z)
    (h_clock_connection_thinning_inequality : ∀ (L : ℕ) (hL : 1 ≤ L) (γ β : ℝ≥0)
    (hγ : 0 < γ) (hγβ : γ ≤ β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : Site),
    open Classical in
    let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
    let q := p γ / p β
    let τ (r : ℝ) : ℝ := (twoPoint L r.toNNReal x).toReal
    let f (ω : Bond → Bool) : ℝ := if x ∈ cluster ω 0 then q ^ pivotalDist ω 0 x else 0
    let w (r : ℝ) := (rangeCount L : ℝ) * (Real.exp ((r - (γ : ℝ)) * entryJ L) - 1)
    let rhs (r : ℝ) :=
      w r * ((lossPDisp L r.toNNReal x).toReal - entryJ L * derivWithin τ (Set.Ici 0) r)
    0 < p β ∧ Integrable f (percolationMeasure L β) ∧
    (∀ r ∈ Set.Icc (γ : ℝ) (β : ℝ),
      DifferentiableWithinAt ℝ τ (Set.Ici 0) r ∧ lossPDisp L r.toNNReal x < ⊤) ∧
    IntervalIntegrable rhs volume (γ : ℝ) (β : ℝ) ∧
    let d := (∫ ω, f ω ∂percolationMeasure L β) - τ γ
    0 ≤ d ∧ d ≤ ∫ r in (γ : ℝ)..(β : ℝ), rhs r)
    (h_clock_displacement_pair_loss_and_mass :
    (∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      lossP L β < ⊤ ∧ (∑' x : Site, lossPDisp L β x) = lossP L β ∧
      ∀ x : Site, lossPDisp L β x =
        ∫⁻ ω, (if cluster ω 0 ≠ cluster ω x then
          mergeRate L (cluster ω 0) (cluster ω x) ^ 2 else 0) ∂percolationMeasure L β) ∧
    (∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          0 < flowG L β ^ 2 * chiReal L β ^ 3 ∧
          lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ≤
            ENNReal.ofReal (C * flowLambda L β)))
    (h_clock_stopped_scale_consequences : ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
      ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let dlam := timeDeriv L (flowLambda L) β
          DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
          0 < lam ∧ 0 < clockScale L β ∧
          0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
          10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
          cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
          (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
            C_A * lam ^ A)
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ z : ℝ, 0 ≤ z → z ≤ flowLambda L β ^ (-(1 / 10 : ℝ)) →
      ∀ γ : ℝ≥0, 0 < γ → γ ≤ β →
        let p (b : ℝ≥0) := 1 - Real.exp (-((b : ℝ) * entryJ L))
        let χ := chiReal L β
        let G := flowG L β
        let n := clockScale L β
        p γ = p β * (1 - z / n) →
        let t := flowTime L β
        let r := χ / chiReal L γ
        let v₀ := Real.log r
        let vStar := Real.log (1 + 4 * z)
        let test (x : Site) (ω : Bond → Bool) := clockTest n z (pivotalDist ω 0 x)
        let err (x : Site) :=
          (∫ ω in {ω | x ∈ cluster ω 0}, test x ω ∂percolationMeasure L β) -
            (twoPoint L γ x).toReal
        (∃ g₀ gS : ℝ, 0 ≤ g₀ ∧ 0 ≤ gS ∧ g₀ + gS ≤ C * flowLambda L β ∧
          (∀ b : ℝ≥0, (b : ℝ≥0∞) < criticalIntensity L →
            flowTime L b ∈ Set.Icc (t - vStar) t →
            |gRate L b| ≤ g₀ ∧ |uRate L b| ≤ gS) ∧
          g₀ * v₀ ≤ 1 / 4 ∧ gS * v₀ ≤ 1 / 4 ∧
          |r - 1 - z| ≤ 4 * g₀ * v₀ * z +
            z ^ 2 / (2 * (rangeCount L : ℝ) * G * χ)) ∧
        (∃ intensity : ℝ → ℝ≥0, intensity t = β ∧ intensity (t - v₀) = γ ∧
          (∀ v ∈ Set.Icc (0 : ℝ) v₀, (intensity (t - v) : ℝ≥0∞) < criticalIntensity L ∧
            flowTime L (intensity (t - v)) = t - v) ∧
          (let f (v : ℝ) := Real.exp v * G / flowG L (intensity (t - v))
           IntervalIntegrable f volume 0 v₀ ∧
             G * χ * ((β : ℝ) - γ) = ∫ v in (0 : ℝ)..v₀, f v)) ∧
        0 ≤ v₀ ∧ v₀ ≤ Real.log (1 + 2 * z) ∧
        (∀ x : Site, IntegrableOn (test x) {ω | x ∈ cluster ω 0} (percolationMeasure L β) ∧
          0 ≤ err x) ∧
        Summable err ∧
        (∀ θ : UnitAddTorus (Fin 6), Summable (fun x => (err x : ℂ) * mFourier x θ) ∧
          ‖∑' x, (err x : ℂ) * mFourier x θ‖ ≤ ∑' x, err x) ∧
        (∑' x, err x) / χ ≤ C * flowLambda L β * z * min 1 (4 * z) := by
  obtain ⟨Nw, hwin⟩ := h_clock_thinning_past_log_time_window δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨C, _, hC, _, hsc⟩ := h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨_, _, Ns, hstop⟩ := hsc 1
  obtain ⟨Nm, hmono⟩ := stopped_scalar_ratios δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  obtain ⟨Np, hloss⟩ := stopped_positive_loss_bounds δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  let a := 2 * max C 10
  have ha : 1 ≤ a := by
    dsimp only [a]
    linarith [le_max_right C (10 : ℝ)]
  have ha0 : 0 < a := zero_lt_one.trans_le ha
  let ε := (1 / (16 * a)) ^ 2
  have hε : 0 < ε := by dsimp only [ε]; positivity
  have hjlim : Tendsto (fun L => c₀⁻¹ * entryJ L) atTop (𝓝 0) := by
    simpa only [mul_zero] using Auxiliary603.tendsto_entryJ.const_mul c₀⁻¹
  obtain ⟨Ne, hNe⟩ := eventually_atTop.1 (hjlim.eventually (eventually_le_nhds hε))
  refine ⟨max (2 * a) 24, by positivity, max (max Nw Ns) (max (max Nm Np) (max Ne 1)), ?_⟩
  intro L hL T hhist hst β hβ hs hT z hz hzl γ hγ hγβ p χ G n hp t r v₀ vStar test err
  have hLw : Nw ≤ L := by omega
  have hLs : Ns ≤ L := by omega
  have hLm : Nm ≤ L := by omega
  have hLp : Np ≤ L := by omega
  have hLe : Ne ≤ L := by omega
  have hL1 : 1 ≤ L := by omega
  have hhalf : 0 < entryS0 L / 2 := by
    have hR := one_le_entryR hL1
    unfold entryS0
    positivity
  have hhalfs : entryS0 L / 2 ≤ entryS0 L := by linarith
  have hβ0 : 0 < β := hγ.trans_le hγβ
  have hγsub : (γ : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr hγβ).trans_lt hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hγ' : ENNReal.ofReal (γ : ℝ) < criticalIntensity L := by simpa using hγsub
  have hχ : 0 < χ := chiReal_pos hβ'
  have hχγ := chiReal_pos hγ'
  have hG : 0 < G := (Auxiliary745.chi_deriv hL1 β.coe_nonneg hβ').1
  have htmono := (Auxiliary745.flowTime_strictMonoOn hL1).1
  have hbetale {b c : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (hc : (c : ℝ≥0∞) < criticalIntensity L) (h : flowTime L b ≤ flowTime L c) : b ≤ c :=
    NNReal.coe_le_coe.mp ((htmono.le_iff_le (Auxiliary745.coe_mem hL1 hb) (Auxiliary745.coe_mem hL1 hc)).mp h)
  have hbetatime {b c : ℝ≥0} (hc : (c : ℝ≥0∞) < criticalIntensity L) (h : b ≤ c) :
      flowTime L b ≤ flowTime L c :=
    htmono.monotoneOn (Auxiliary745.coe_mem hL1 ((ENNReal.coe_le_coe.mpr h).trans_lt hc))
      (Auxiliary745.coe_mem hL1 hc) (NNReal.coe_le_coe.mpr h)
  obtain ⟨hzn, βs, hbs, hbst, hwindow, hback, -⟩ :=
    hwin L hLw T hhist hst β hβ hs hT z hz hzl
  obtain ⟨hgx, _, _, hshift, hshiftz⟩ :=
    h_clock_thinning_exact_intensity_shift L hL1 β γ hβ0 hβ z ⟨hz, hzn.le⟩ hp
  have hbsγ : βs ≤ γ := by
    apply NNReal.coe_le_coe.mp
    apply le_of_mul_le_mul_left _ hgx
    nlinarith only [hback, hshiftz, hz]
  have hv_eq : v₀ = t - flowTime L γ :=
    Real.log_div hχ.ne' hχγ.ne'
  have hv0 : 0 ≤ v₀ := by rw [hv_eq]; exact sub_nonneg.mpr (hbetatime hβ hγβ)
  have hvStar : v₀ ≤ vStar := by
    rw [hv_eq]
    have h := hbetatime hγsub hbsγ
    change flowTime L βs = t - vStar at hbst
    linarith
  have hhistory (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (htb : flowTime L b ∈ Icc (t - vStar) t) :
      entryS0 L / 2 ≤ flowTime L b ∧ flowLambda L b ≤ 2 * flowLambda L β ∧ flowG L b ≤ 2 * G := by
    obtain ⟨htb', c, -, hcβ, hct, hclambda, hcG⟩ := hwindow (t - flowTime L b)
      ⟨sub_nonneg.mpr htb.2, by linarith only [htb.1]⟩
    have hce : (c : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hcβ).trans_lt hβ
    have he : c = b := by
      have he' : flowTime L c = flowTime L b := by linarith only [hct]
      exact le_antisymm (hbetale hce hb he'.le) (hbetale hb hce he'.ge)
    subst c
    exact ⟨by linarith only [htb'], hclambda, hcG⟩
  have hlam : 0 < flowLambda L β :=
    (hstop L hLs T hhist hst β hβ hs hT).2.2.2.2.1
  have hsmall : flowLambda L β ≤ ε := by
    obtain ⟨b₀, hb₀half, hb₀β, hb₀t⟩ := Auxiliary269.exists_entry_time hL1 hβ hs
    let β₀ : ℝ≥0 := ⟨b₀, by linarith⟩
    have hb₀sub : (β₀ : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.coe_le_coe.mpr (show β₀ ≤ β from hb₀β)).trans_lt hβ
    have hentry := hhist.2 β₀ hb₀sub (show _ ≤ flowTime L b₀ by rw [hb₀t]; exact hhalfs)
      (show flowTime L b₀ ≤ _ by rw [hb₀t])
    exact ((hmono L hLm T hhist β hβ hs hT).2.2 β₀ hb₀β
      (show _ ≤ flowTime L b₀ by rw [hb₀t])).2.2.2.trans (hentry.2.2.1.trans (hNe L hLe))
  have hrate_small : a * flowLambda L β * v₀ ≤ 1 / 4 :=
    (mul_le_mul_of_nonneg_left hvStar (by positivity)).trans (thinning_rate_small hlam ha hz hzl hsmall)
  have hrates (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (htb : flowTime L b ∈ Icc (t - vStar) t) :
      |gRate L b| ≤ a * flowLambda L β ∧ |uRate L b| ≤ a * flowLambda L β := by
    have hbT := htb.2.trans hT
    obtain ⟨hbhalf, hblam, -⟩ := hhistory b hb htb
    have hb0 : 0 < b := by
      apply pos_iff_ne_zero.mpr
      intro he
      rw [he, NNReal.coe_zero, Auxiliary745.flowTime_zero] at hbhalf
      exact hhalf.not_ge hbhalf
    have hb' : ENNReal.ofReal (b : ℝ) < criticalIntensity L := by simpa using hb
    have hblam0 := (flowLambda_pos hL1 (show (0 : ℝ) < b from hb0) hb').le
    have hmax := le_max_right C (10 : ℝ)
    have hmax0 : 0 ≤ max C (10 : ℝ) := by positivity
    have hr : |gRate L b| ≤ max C 10 * flowLambda L b ∧
        |uRate L b| ≤ max C 10 * flowLambda L b := by
      by_cases he : entryS0 L ≤ flowTime L b
      · have hr := (hstop L hLs T hhist hst b hb he hbT).2.2.2.2.2.2.2.1
        have hh := mul_le_mul_of_nonneg_right (le_max_left C (10 : ℝ)) hblam0
        exact ⟨by linarith only [hr, hh, abs_nonneg (vRate L b), abs_nonneg (uRate L b)],
          by linarith only [hr, hh, abs_nonneg (gRate L b), abs_nonneg (vRate L b)]⟩
      · obtain ⟨hg, hu⟩ := thinning_history_rates hL1 hhist.1 hb0 hb hbhalf hbT
        have hh := mul_le_mul_of_nonneg_right hmax hblam0
        exact ⟨hg.trans hh, hu.trans hh⟩
    have hh : max C 10 * flowLambda L b ≤ a * flowLambda L β := by
      dsimp only [a]
      nlinarith only [mul_le_mul_of_nonneg_left hblam hmax0]
    exact ⟨hr.1.trans hh, hr.2.trans hh⟩
  obtain ⟨intensity, hinv, hider⟩ := thinning_inverse (L := L) hL1
  have htime (v : ℝ) (hv : v ∈ Icc 0 v₀) : t - v ∈ Icc (t - vStar) t :=
    ⟨by linarith only [hv.2, hvStar], by linarith only [hv.1]⟩
  have htv (v : ℝ) (hv : v ∈ Icc 0 v₀) : 0 < t - v :=
    hhalf.trans_le (by
      obtain ⟨htv', -⟩ := hwindow v ⟨hv.1, hv.2.trans hvStar⟩
      exact htv')
  have ht : 0 < t := by linarith only [hhalf, hhalfs, hs]
  have hγt : t - v₀ = flowTime L γ := by rw [hv_eq]; ring
  have heβ : intensity t = β := by
    obtain ⟨hi, he⟩ := hinv t ht.le
    exact le_antisymm (hbetale hi hβ he.le) (hbetale hβ hi he.ge)
  have heγ : intensity (t - v₀) = γ := by
    obtain ⟨hi, he⟩ := hinv (t - v₀) (htv v₀ ⟨hv0, le_rfl⟩).le
    have he' := he.trans hγt
    exact le_antisymm (hbetale hi hγsub he'.le) (hbetale hγsub hi he'.ge)
  have hwinv (v : ℝ) (hv : v ∈ Icc 0 v₀) :
      (intensity (t - v) : ℝ≥0∞) < criticalIntensity L ∧ flowTime L (intensity (t - v)) = t - v :=
    hinv (t - v) (htv v hv).le
  let f (v : ℝ) := Real.exp v * G / flowG L (intensity (t - v))
  let k (v : ℝ) := Real.log G - Real.log (flowG L (intensity (t - v)))
  have hfG (v : ℝ) (hv : v ∈ Icc 0 v₀) : 0 < flowG L (intensity (t - v)) :=
    (Auxiliary745.chi_deriv hL1 (intensity (t - v)).coe_nonneg (by simpa using (hwinv v hv).1)).1
  have hpos (v : ℝ) (hv : v ∈ Icc 0 v₀) : (0 : ℝ) < intensity (t - v) := by
    apply NNReal.coe_pos.mpr
    apply pos_iff_ne_zero.mpr
    intro hzero
    have he := (hwinv v hv).2
    rw [hzero, NNReal.coe_zero, Auxiliary745.flowTime_zero] at he
    exact (htv v hv).ne' he.symm
  have hcomp (v : ℝ) (hv : v ∈ Icc 0 v₀) :
      HasDerivAt (fun u => (intensity (t - u) : ℝ))
        (Real.exp (-(t - v)) / flowG L (intensity (t - v)) * (0 - 1)) v :=
    (hider (t - v) (htv v hv)).comp v ((hasDerivAt_const v t).sub (hasDerivAt_id v))
  have hGc : ContinuousOn (fun v => flowG L (intensity (t - v))) (Icc 0 v₀) := by
    intro v hv
    have hd := Auxiliary645.differentiableAt_flowG (hpos v hv) (by simpa using (hwinv v hv).1)
    exact (hd.continuousAt.comp (f := fun u => (intensity (t - u) : ℝ))
      (hcomp v hv).continuousAt).continuousWithinAt
  have hfi : IntervalIntegrable f volume 0 v₀ :=
    ((Real.continuous_exp.continuousOn.mul continuousOn_const).div hGc fun v hv =>
      (hfG v hv).ne').intervalIntegrable_of_Icc hv0
  have hInt : G * χ * ((β : ℝ) - γ) = ∫ v in (0 : ℝ)..v₀, f v := by
    have hF (v : ℝ) (hv : v ∈ uIcc 0 v₀) :
        HasDerivAt (fun u => G * χ * ((β : ℝ) - (intensity (t - u) : ℝ))) (f v) v := by
      rw [uIcc_of_le hv0] at hv
      have hd := ((hasDerivAt_const v (β : ℝ)).sub (hcomp v hv)).const_mul (G * χ)
      convert hd using 1
      dsimp only [f]
      have het : Real.exp (-(t - v)) = Real.exp v / χ := by
        rw [neg_sub, Real.exp_sub, show Real.exp t = χ from Real.exp_log hχ]
      rw [het]
      field_simp [hχ.ne', (hfG v hv).ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hfi]
    simp only [sub_zero, heβ, heγ, sub_self, mul_zero]
  have hkder (v : ℝ) (hv : v ∈ Icc 0 v₀) :
      HasDerivAt k (gRate L (intensity (t - v))) v := by
    have hbsu : ENNReal.ofReal (intensity (t - v) : ℝ) < criticalIntensity L := by
      simpa using (hwinv v hv).1
    have hGd := (Auxiliary645.differentiableAt_flowG (hpos v hv) hbsu).log (hfG v hv).ne'
    have htd := ((Auxiliary745.chi_deriv hL1 (hpos v hv).le hbsu).2.hasDerivAt
      (Ici_mem_nhds (hpos v hv))).differentiableAt.log (chiReal_pos hbsu).ne'
    have hleft : ∀ᶠ s in 𝓝 (t - v), flowTime L (intensity s) = s := by
      filter_upwards [Ioi_mem_nhds (htv v hv)] with s hs'
      exact (hinv s hs'.le).2
    have hd := hasDerivAt_comp_of_leftInverse (hider (t - v) (htv v hv)) (hpos v hv) hleft hGd htd
    have hkd : HasDerivAt k (0 - (gRate L (intensity (t - v)) * (0 - 1))) v :=
      (hasDerivAt_const v (Real.log G)).sub (hd.comp v ((hasDerivAt_const v t).sub (hasDerivAt_id v)))
    simpa only [zero_sub, mul_neg, mul_one, neg_neg] using hkd
  have hk0 : k 0 = 0 := by simp [k, heβ, G]
  have hk (v : ℝ) (hv : v ∈ Icc 0 v₀) : |k v| ≤ (a * flowLambda L β) * v := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hkder u hu).hasDerivWithinAt) (C := a * flowLambda L β)
      (fun u hu => by
        have hu' : u ∈ Icc 0 v₀ := Ico_subset_Icc_self hu
        rw [Real.norm_eq_abs]
        exact (hrates _ (hwinv u hu').1 (by rw [(hwinv u hu').2]; exact htime u hu')).1) v hv
    simpa only [hk0, sub_zero, Real.norm_eq_abs] using h
  have hfexp (v : ℝ) (hv : v ∈ Icc 0 v₀) : f v = Real.exp v * Real.exp (k v) := by
    dsimp only [k, f]
    rw [Real.exp_sub, Real.exp_log hG, Real.exp_log (hfG v hv), mul_div_assoc]
  have hlow (v : ℝ) (hv : v ∈ Icc 0 v₀) : Real.exp v / 2 ≤ f v := by
    have hw' := (hhistory _ (hwinv v hv).1 (by rw [(hwinv v hv).2]; exact htime v hv)).2.2
    rw [show f v = Real.exp v * G / flowG L (intensity (t - v)) from rfl, le_div_iff₀ (hfG v hv)]
    calc
      Real.exp v / 2 * flowG L (intensity (t - v)) ≤ Real.exp v / 2 * (2 * G) :=
        mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = _ := by ring
  obtain ⟨hexp, hdiff⟩ := thinning_integral_scale (z := z) hv0 (show 0 ≤ a * flowLambda L β by positivity)
    hrate_small hfi hfexp hk hlow (by rw [← hInt]; exact hshiftz)
  have hr : 0 < r := div_pos hχ hχγ
  have hre : Real.exp v₀ = r := Real.exp_log hr
  have hrz : r - 1 ≤ 2 * z := hre ▸ hexp
  have hvz : v₀ ≤ Real.log (1 + 2 * z) :=
    Real.log_le_log hr (by linarith only [hrz])
  have hD : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL1
  have hscale : |r - 1 - z| ≤ 4 * (a * flowLambda L β) * v₀ * z +
      z ^ 2 / (2 * (rangeCount L : ℝ) * G * χ) := by
    let d := (rangeCount L : ℝ) * (G * χ)
    have hd : 0 < d := mul_pos hD hgx
    have hlog := thinning_log_remainder hd hz
    have hde : 2 * (rangeCount L : ℝ) * G * χ = 2 * d := by dsimp only [d]; ring
    change G * χ * ((β : ℝ) - γ) = d * Real.log (1 + z / d) at hshift
    rw [hde]
    calc
      |r - 1 - z| ≤ |r - 1 - (∫ v in (0 : ℝ)..v₀, f v)| +
          |(∫ v in (0 : ℝ)..v₀, f v) - z| := by
        simpa only [sub_add_sub_cancel] using abs_add_le
          (r - 1 - (∫ v in (0 : ℝ)..v₀, f v)) ((∫ v in (0 : ℝ)..v₀, f v) - z)
      _ ≤ _ := add_le_add (hre ▸ hdiff) (by rw [← hInt, hshift]; exact hlog)
  refine ⟨⟨a * flowLambda L β, a * flowLambda L β, by positivity, by positivity, ?_, hrates,
    hrate_small, hrate_small, hscale⟩, ⟨intensity, heβ, heγ, hwinv, hfi, hInt⟩, hv0, hvz, ?_⟩
  · calc
      a * flowLambda L β + a * flowLambda L β = (2 * a) * flowLambda L β := by ring
      _ ≤ max (2 * a) 24 * flowLambda L β := mul_le_mul_of_nonneg_right (le_max_left _ _) hlam.le
  · let w (b : ℝ) := (rangeCount L : ℝ) * (Real.exp ((b - (γ : ℝ)) * entryJ L) - 1)
    let rhs (x : Site) (b : ℝ) := w b * ((lossPDisp L b.toNNReal x).toReal -
      entryJ L * derivWithin (fun u : ℝ => (twoPoint L u.toNNReal x).toReal) (Ici 0) b)
    have hpoint (x : Site) :
        IntegrableOn (test x) {ω | x ∈ cluster ω 0} (percolationMeasure L β) ∧
        0 ≤ err x ∧ IntervalIntegrable (rhs x) volume (γ : ℝ) (β : ℝ) ∧
        err x ≤ ∫ b in (γ : ℝ)..(β : ℝ), rhs x b := by
      obtain ⟨hpβ, hf, _, hi, he0, he⟩ := h_clock_connection_thinning_inequality L hL1 γ β hγ hγβ hβ x
      have hq : p γ / p β = 1 - z / n := (div_eq_iff (ne_of_gt hpβ)).2 (hp.trans (mul_comm ..))
      let S : Set (Bond → Bool) := {ω | x ∈ cluster ω 0}
      have hS : MeasurableSet S := measurableSet_mem_cluster x
      have hfe : (fun ω : Bond → Bool => if x ∈ cluster ω 0 then
          (p γ / p β) ^ pivotalDist ω 0 x else 0) = S.indicator (test x) := by
        rw [hq]
        funext ω
        by_cases hm : x ∈ cluster ω 0 <;> simp [hm, S, test, clockTest]
      change Integrable (fun ω : Bond → Bool => if x ∈ cluster ω 0 then
        (p γ / p β) ^ pivotalDist ω 0 x else 0) (percolationMeasure L β) at hf
      rw [hfe] at hf
      have heq : err x = (∫ ω, S.indicator (test x) ω ∂percolationMeasure L β) -
          (twoPoint L γ x).toReal := by rw [integral_indicator hS]
      refine ⟨(integrable_indicator_iff hS).1 hf, ?_, hi, ?_⟩
      · rw [heq, ← hfe]
        simpa only [Real.toNNReal_coe] using he0
      · rw [heq, ← hfe]
        simpa only [Real.toNNReal_coe] using he
    have hP (b : ℝ) (hb : b ∈ Icc (γ : ℝ) (β : ℝ)) :
        (lossP L b.toNNReal).toReal ≤ (12 * flowLambda L β) * (flowG L b ^ 2 * chiReal L b ^ 3) ∧
          flowG L b ≤ 2 * G := by
      have hb0 : 0 ≤ b := γ.coe_nonneg.trans hb.1
      have hbc : (b.toNNReal : ℝ) = b := Real.coe_toNNReal _ hb0
      have hbsub : (b.toNNReal : ℝ≥0∞) < criticalIntensity L :=
        (ENNReal.ofReal_le_ofReal hb.2).trans_lt hβ'
      have hγb : γ ≤ b.toNNReal := NNReal.coe_le_coe.mp (hbc.symm ▸ hb.1)
      have hbβ : b.toNNReal ≤ β := NNReal.coe_le_coe.mp (hbc.symm ▸ hb.2)
      have hbwin : flowTime L b.toNNReal ∈ Icc (t - vStar) t :=
        ⟨le_trans (by linarith only [hγt, hvStar]) (hbetatime hbsub hγb), hbetatime hβ hbβ⟩
      obtain ⟨hbhalf, hlamle, hGle⟩ := hhistory _ hbsub hbwin
      have hbsub' : ENNReal.ofReal (b.toNNReal : ℝ) < criticalIntensity L := by
        rwa [ENNReal.ofReal_coe_nnreal]
      have hGb := (Auxiliary745.chi_deriv hL1 b.toNNReal.coe_nonneg hbsub').1
      have hχb := chiReal_pos hbsub'
      have hposb : 0 < flowG L b.toNNReal ^ 2 * chiReal L b.toNNReal ^ 3 := by positivity
      have hp2 := (hloss L hLp T hhist b.toNNReal hbsub hbhalf (hbwin.2.trans hT)).2.2.2.1
      have hpl := (div_le_iff₀ hposb).1 hp2
      rw [hbc] at hGle hpl hlamle hposb
      refine ⟨hpl.trans (mul_le_mul_of_nonneg_right ?_ hposb.le), hGle⟩
      linarith only [hlamle]
    have hw := thinning_weight_bound hD hgx hz (rfl : entryJ L = ((rangeCount L : ℝ)⁻¹)) hshift
    obtain ⟨hsum, hmass⟩ := thinning_error_sum hL1 hγ hγβ hβ
      (e := err) (w := w) (A := 12 * flowLambda L β) (z := z) (by positivity)
      (fun x => (hpoint x).2.1) (fun b hb => let h := h_clock_displacement_pair_loss_and_mass.1 L hL1 b hb
        ⟨h.1, h.2.1⟩) hP hw (fun x => (hpoint x).2.2)
    refine ⟨fun x => ⟨(hpoint x).1, (hpoint x).2.1⟩, hsum,
      thinning_fourier (fun x => (hpoint x).2.1) hsum, ?_⟩
    have hχle : chiReal L γ ≤ χ := (Auxiliary745.chi_strictMonoOn hL1).1.monotoneOn
      (Auxiliary745.coe_mem hL1 hγsub) (Auxiliary745.coe_mem hL1 hβ) (NNReal.coe_le_coe.mpr hγβ)
    have hfrac : (χ - chiReal L γ) / χ ≤ min 1 (4 * z) := by
      apply le_min
      · rw [div_le_iff₀ hχ, one_mul]
        linarith only [hχγ]
      · have hrz' : χ / chiReal L γ - 1 ≤ 2 * z := hrz
        have hrr : χ / chiReal L γ ≤ 1 + 2 * z := by linarith only [hrz']
        have hdiffχ := (div_le_iff₀ hχγ).1 hrr
        rw [div_le_iff₀ hχ]
        nlinarith only [hdiffχ, mul_le_mul_of_nonneg_left hχle (show 0 ≤ 2 * z by positivity),
          mul_nonneg hz hχ.le]
    calc
      (∑' x, err x) / χ ≤ (2 * (12 * flowLambda L β) * z) * ((χ - chiReal L γ) / χ) := by
        rw [← mul_div_assoc]
        exact div_le_div_of_nonneg_right hmass hχ.le
      _ ≤ max (2 * a) 24 * flowLambda L β * z * min 1 (4 * z) := by
        have hc := mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right (le_max_right (2 * a) (24 : ℝ)) hlam.le) hz
        have hn : 0 ≤ min 1 (4 * z) := le_min zero_le_one (by positivity)
        exact (mul_le_mul_of_nonneg_left hfrac (by positivity)).trans
          (mul_le_mul_of_nonneg_right (by linarith only [hc]) hn)

end Z6

end
