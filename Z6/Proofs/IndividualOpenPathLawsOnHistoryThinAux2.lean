module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.FlowVariables
import all Z6.Proofs.ThinnedConnectionScaleAndErrorMass
import all Z6.Proofs.ClockDisplacementPairLossAndMass
import Z6.Proofs.ClockThinnedScalarTransformAndSusceptibility
import Z6.Proofs.ClockThinningExactIntensityShift
import Z6.Assembly.ClockConnectionThinningInequality
import Z6.Assembly.DeficitPositivity
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux

/-!
# Scalar thinning at a point of a history window

Helper module of cyc:open-path#on-history. The thinned scalar transform and the susceptibility ratio
at one window point, with `j` in place of the scale lambda. The history of the stopped version
(`EntryHistory`, `ClockStoppedBounds`) is replaced by the look-back data `Look`: the rates, the
variance, the positive loss, and the ratios of `G` and `ζ` at every earlier parameter within two
units of time, as the history block and the window comparisons supply them.

The proof applies the arguments of `thinned_connection_scale_and_error_mass_of_inputs` and
`clock_thinned_scalar_transform_and_susceptibility_of_inputs` to the look-back data.
-/

@[expose] public section

open MeasureTheory Filter UnitAddTorus Classical Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2786

/-- The look-back data at a window point: at every earlier parameter within two units of
time, the rates and the variance are of order `j`, the positive loss is of order `j`, `G` is at
most twice its value at the point, and `ζ` follows its scaling up to `W j log(1/j)`. -/
abbrev Look (C₀ W j : ℝ) (L : ℕ) (β : ℝ≥0) : Prop :=
  ∀ b : ℝ≥0, b ≤ β → flowTime L β - flowTime L b ≤ 2 →
    |gRate L b| ≤ C₀ * j ∧ |uRate L b| ≤ C₀ * j ∧ eta1 L b ≤ ENNReal.ofReal (C₀ * j) ∧
    (lossP L b).toReal ≤ C₀ * j * (flowG L b ^ 2 * chiReal L b ^ 3) ∧
    flowG L b ≤ 2 * flowG L β ∧
    |zetaReal L b / (zetaReal L β * Real.exp (-2 * (flowTime L β - flowTime L b))) - 1| ≤
      W * (j * Real.log (1 / j))

/-- The thinned scalar transform and the susceptibility ratio at one window point, with `j` in place
of lambda. -/
theorem scalar_on {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hβ0 : 0 < β) {C₀ W j : ℝ} (hC₀ : 0 < C₀) (hj : 0 < j) (hjs : (8 * C₀ + 1) * j ≤ 1 / 4)
    (ht : 2 < flowTime L β)
    (hinv : (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ j)
    (look : Look C₀ W j L β) {z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    let p (r : ℝ≥0) := 1 - Real.exp (-((r : ℝ) * entryJ L))
    let w (ω : Bond → Bool) :=
      ∑' x : cluster ω 0, clockTest (clockScale L β) z (pivotalDist ω 0 x)
    let f₀ := (∫ ω, w ω ∂percolationMeasure L β) / chiReal L β
    z < clockScale L β ∧ 0 < chiReal L β ∧
    Integrable w (percolationMeasure L β) ∧
    |f₀ - (1 + z)⁻¹| ≤ (18 * C₀ + 2) * j ∧
    ∃ γ : ℝ≥0, 0 < γ ∧ γ ≤ β ∧ p γ = p β * (1 - z / clockScale L β) ∧
      0 < chiReal L γ ∧
      |chiReal L β / chiReal L γ - (1 + z)| ≤ (18 * C₀ + 2) * j := by
  intro p w f₀
  obtain ⟨hz0, hz1⟩ := hz
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL hβ
  have hD : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hDGχ : 0 < (rangeCount L : ℝ) * flowG L β * chiReal L β := by positivity
  have hJ : 0 < entryJ L := entryJ_pos hL
  have hβr : (0 : ℝ) < β := NNReal.coe_pos.2 hβ0
  have hsw : 0 < switchingFactor L β :=
    div_pos hJ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hβr hJ)))
  have hn0 : 0 < clockScale L β := div_pos (mul_pos hG hχ) hsw
  have hj1 : j ≤ 1 / 4 := by nlinarith
  have hninv : (clockScale L β)⁻¹ ≤ j := by linarith [inv_nonneg.2 hDGχ.le]
  have hn1 : 1 < clockScale L β := by
    by_contra hcon
    have h1 := (one_le_inv₀ hn0).2 (not_lt.1 hcon)
    linarith
  -- the thinned intensity
  obtain ⟨γ, hγ0, hγβ, hpγ⟩ := Auxiliary723.exists_gamma hJ hβ0 (q := 1 - z / clockScale L β)
    (by rw [sub_pos, div_lt_one hn0]; linarith)
    (by have : 0 ≤ z / clockScale L β := div_nonneg hz0 hn0.le
        linarith)
  have hγc : (γ : ℝ≥0∞) < criticalIntensity L := lt_of_le_of_lt (by exact_mod_cast hγβ) hβ
  have hγ' : ENNReal.ofReal (γ : ℝ) < criticalIntensity L := by simpa using hγc
  have hχγ : 0 < chiReal L γ := chiReal_pos hγ'
  obtain ⟨hgx, -, -, hshift, hshiftz⟩ :=
    clock_thinning_exact_intensity_shift hL hβ0 hβ z ⟨hz0, by linarith⟩ hpγ
  -- time bookkeeping
  have htmono := (Auxiliary745.flowTime_strictMonoOn hL).1
  have hbetale {b c : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
      (hc : (c : ℝ≥0∞) < criticalIntensity L) (h : flowTime L b ≤ flowTime L c) : b ≤ c :=
    NNReal.coe_le_coe.mp ((htmono.le_iff_le (Auxiliary745.coe_mem hL hb) (Auxiliary745.coe_mem hL hc)).mp h)
  have hbetatime {b c : ℝ≥0} (hc : (c : ℝ≥0∞) < criticalIntensity L) (h : b ≤ c) :
      flowTime L b ≤ flowTime L c :=
    htmono.monotoneOn (Auxiliary745.coe_mem hL ((ENNReal.coe_le_coe.mpr h).trans_lt hc))
      (Auxiliary745.coe_mem hL hc) (NNReal.coe_le_coe.mpr h)
  obtain ⟨v₀, hv₀⟩ : ∃ v, v = flowTime L β - flowTime L γ := ⟨_, rfl⟩
  have hlogv : Real.log (chiReal L β / chiReal L γ) = v₀ := by
    rw [hv₀]; exact Real.log_div hχ.ne' hχγ.ne'
  have hv0 : 0 ≤ v₀ := by rw [hv₀]; exact sub_nonneg.mpr (hbetatime hβ hγβ)
  obtain ⟨intensity, hinv', hider⟩ := thinning_inverse (L := L) hL
  have heβ : intensity (flowTime L β) = β := by
    obtain ⟨hi, he⟩ := hinv' (flowTime L β) (by linarith)
    exact le_antisymm (hbetale hi hβ he.le) (hbetale hβ hi he.ge)
  have hwin (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 2) :
      (intensity (flowTime L β - v) : ℝ≥0∞) < criticalIntensity L ∧
      flowTime L (intensity (flowTime L β - v)) = flowTime L β - v ∧
      intensity (flowTime L β - v) ≤ β ∧ 0 < flowTime L β - v := by
    have h0 : 0 < flowTime L β - v := by linarith [hv.2]
    obtain ⟨hi, he⟩ := hinv' _ h0.le
    exact ⟨hi, he, hbetale hi hβ (by rw [he]; linarith [hv.1]), h0⟩
  have hlk (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 2) :=
    look _ (hwin v hv).2.2.1 (by rw [(hwin v hv).2.1]; linarith [hv.1, hv.2])
  let f (v : ℝ) := Real.exp v * flowG L β / flowG L (intensity (flowTime L β - v))
  have hfG (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 2) : 0 < flowG L (intensity (flowTime L β - v)) :=
    Auxiliary243.flowG_pos hL (hwin v hv).1
  have hpos (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 2) : (0 : ℝ) < intensity (flowTime L β - v) := by
    apply NNReal.coe_pos.mpr
    apply pos_iff_ne_zero.mpr
    intro hzero
    have he := (hwin v hv).2.1
    rw [hzero, NNReal.coe_zero, Auxiliary745.flowTime_zero] at he
    linarith [(hwin v hv).2.2.2]
  have hcomp (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 2) :
      HasDerivAt (fun u => (intensity (flowTime L β - u) : ℝ))
        (Real.exp (-(flowTime L β - v)) / flowG L (intensity (flowTime L β - v)) * (0 - 1)) v :=
    (hider _ (hwin v hv).2.2.2).comp v ((hasDerivAt_const v _).sub (hasDerivAt_id v))
  have hInt (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 2) : IntervalIntegrable f volume 0 u ∧
      flowG L β * chiReal L β * ((β : ℝ) - intensity (flowTime L β - u)) =
        ∫ v in (0 : ℝ)..u, f v := by
    have hGc : ContinuousOn (fun v => flowG L (intensity (flowTime L β - v))) (Icc 0 u) := by
      intro v hv
      have hv' : v ∈ Icc (0 : ℝ) 2 := ⟨hv.1, hv.2.trans hu.2⟩
      have hd := Auxiliary645.differentiableAt_flowG (hpos v hv') (by simpa using (hwin v hv').1)
      exact (hd.continuousAt.comp (f := fun u => (intensity (flowTime L β - u) : ℝ))
        (hcomp v hv').continuousAt).continuousWithinAt
    have hfi : IntervalIntegrable f volume 0 u :=
      ((Real.continuous_exp.continuousOn.mul continuousOn_const).div hGc fun v hv =>
        (hfG v ⟨hv.1, hv.2.trans hu.2⟩).ne').intervalIntegrable_of_Icc hu.1
    refine ⟨hfi, ?_⟩
    have hF (v : ℝ) (hv : v ∈ uIcc 0 u) :
        HasDerivAt (fun x => flowG L β * chiReal L β *
          ((β : ℝ) - (intensity (flowTime L β - x) : ℝ))) (f v) v := by
      rw [uIcc_of_le hu.1] at hv
      have hv' : v ∈ Icc (0 : ℝ) 2 := ⟨hv.1, hv.2.trans hu.2⟩
      have hd := ((hasDerivAt_const v (β : ℝ)).sub (hcomp v hv')).const_mul
        (flowG L β * chiReal L β)
      convert hd using 1
      dsimp only [f]
      have het : Real.exp (-(flowTime L β - v)) = Real.exp v / chiReal L β := by
        rw [neg_sub, Real.exp_sub, show Real.exp (flowTime L β) = chiReal L β from
          Real.exp_log hχ]
      rw [het]
      field_simp [hχ.ne', (hfG v hv').ne']
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF hfi]
    simp only [sub_zero, heβ, sub_self, mul_zero]
  have hlow (v : ℝ) (hv : v ∈ Icc (0 : ℝ) 2) : Real.exp v / 2 ≤ f v := by
    have hw' := (hlk v hv).2.2.2.2.1
    rw [show f v = Real.exp v * flowG L β / flowG L (intensity (flowTime L β - v)) from rfl,
      le_div_iff₀ (hfG v hv)]
    calc
      Real.exp v / 2 * flowG L (intensity (flowTime L β - v)) ≤
          Real.exp v / 2 * (2 * flowG L β) :=
        mul_le_mul_of_nonneg_left hw' (by positivity)
      _ = _ := by ring
  -- the thinned intensity lies within two units of time
  have hv₂ : v₀ ≤ 2 := by
    have h2 : (2 : ℝ) ∈ Icc (0 : ℝ) 2 := ⟨by norm_num, le_rfl⟩
    obtain ⟨hfi2, hI2⟩ := hInt 2 h2
    have he : IntervalIntegrable Real.exp volume 0 2 :=
      Real.continuous_exp.intervalIntegrable _ _
    have hm := intervalIntegral.integral_mono_on (by norm_num : (0 : ℝ) ≤ 2) (he.div_const 2)
      hfi2 hlow
    rw [intervalIntegral.integral_div, integral_exp, Real.exp_zero] at hm
    have h3 : (2 : ℝ) + 1 < Real.exp 2 := Real.add_one_lt_exp (by norm_num)
    have hlt : intensity (flowTime L β - 2) ≤ γ := by
      by_contra hcon
      have hc : (γ : ℝ) < intensity (flowTime L β - 2) := by exact_mod_cast not_le.1 hcon
      have : flowG L β * chiReal L β * ((β : ℝ) - intensity (flowTime L β - 2)) ≤
          flowG L β * chiReal L β * ((β : ℝ) - γ) :=
        mul_le_mul_of_nonneg_left (by linarith) (mul_pos hG hχ).le
      linarith
    have h := hbetatime hγc hlt
    rw [(hwin 2 h2).2.1] at h
    rw [hv₀]
    linarith
  have hv₀m : v₀ ∈ Icc (0 : ℝ) 2 := ⟨hv0, hv₂⟩
  have heγ : intensity (flowTime L β - v₀) = γ := by
    obtain ⟨hi, he, -, -⟩ := hwin _ hv₀m
    have he' : flowTime L (intensity (flowTime L β - v₀)) = flowTime L γ := by
      rw [he, hv₀]; ring
    exact le_antisymm (hbetale hi hγc he'.le) (hbetale hγc hi he'.ge)
  -- the log-derivative of G along the inverse
  let k (v : ℝ) := Real.log (flowG L β) - Real.log (flowG L (intensity (flowTime L β - v)))
  have hkder (v : ℝ) (hv : v ∈ Icc 0 v₀) :
      HasDerivAt k (gRate L (intensity (flowTime L β - v))) v := by
    have hv' : v ∈ Icc (0 : ℝ) 2 := ⟨hv.1, hv.2.trans hv₂⟩
    have hbsu : ENNReal.ofReal (intensity (flowTime L β - v) : ℝ) < criticalIntensity L := by
      simpa using (hwin v hv').1
    have hGd := (Auxiliary645.differentiableAt_flowG (hpos v hv') hbsu).log (hfG v hv').ne'
    have htd := ((Auxiliary745.chi_deriv hL (hpos v hv').le hbsu).2.hasDerivAt
      (Ici_mem_nhds (hpos v hv'))).differentiableAt.log (chiReal_pos hbsu).ne'
    have hleft : ∀ᶠ s in 𝓝 (flowTime L β - v), flowTime L (intensity s) = s := by
      filter_upwards [Ioi_mem_nhds (hwin v hv').2.2.2] with s hs'
      exact (hinv' s (le_of_lt hs')).2
    have hd := hasDerivAt_comp_of_leftInverse (hider _ (hwin v hv').2.2.2) (hpos v hv') hleft
      hGd htd
    have hkd : HasDerivAt k (0 - (gRate L (intensity (flowTime L β - v)) * (0 - 1))) v :=
      (hasDerivAt_const v (Real.log (flowG L β))).sub
        (hd.comp v ((hasDerivAt_const v _).sub (hasDerivAt_id v)))
    simpa only [zero_sub, mul_neg, mul_one, neg_neg] using hkd
  have hk0 : k 0 = 0 := by simp [k, heβ]
  have hk (v : ℝ) (hv : v ∈ Icc 0 v₀) : |k v| ≤ (C₀ * j) * v := by
    have h := norm_image_sub_le_of_norm_deriv_le_segment'
      (fun u hu => (hkder u hu).hasDerivWithinAt) (C := C₀ * j)
      (fun u hu => by
        have hu' : u ∈ Icc 0 v₀ := Ico_subset_Icc_self hu
        rw [Real.norm_eq_abs]
        exact (hlk u ⟨hu'.1, hu'.2.trans hv₂⟩).1) v hv
    simpa only [hk0, sub_zero, Real.norm_eq_abs] using h
  have hfexp (v : ℝ) (hv : v ∈ Icc 0 v₀) : f v = Real.exp v * Real.exp (k v) := by
    have hv' : v ∈ Icc (0 : ℝ) 2 := ⟨hv.1, hv.2.trans hv₂⟩
    dsimp only [k, f]
    rw [Real.exp_sub, Real.exp_log hG, Real.exp_log (hfG v hv'), mul_div_assoc]
  obtain ⟨hfi, hI⟩ := hInt v₀ hv₀m
  rw [heγ] at hI
  have hav : C₀ * j * v₀ ≤ 1 / 4 := by nlinarith
  obtain ⟨hexp, hdiff⟩ := thinning_integral_scale (z := z) hv0 (by positivity : 0 ≤ C₀ * j) hav
    hfi hfexp hk (fun v hv => hlow v ⟨hv.1, hv.2.trans hv₂⟩) (by rw [← hI]; exact hshiftz)
  have hr : 0 < chiReal L β / chiReal L γ := div_pos hχ hχγ
  have hre : Real.exp v₀ = chiReal L β / chiReal L γ := by rw [← hlogv]; exact Real.exp_log hr
  have hrz : chiReal L β / chiReal L γ - 1 ≤ 2 * z := hre ▸ hexp
  have hvz : v₀ ≤ Real.log (1 + 2 * z) := by
    rw [← hlogv]; exact Real.log_le_log hr (by linarith only [hrz])
  have hscale : |chiReal L β / chiReal L γ - 1 - z| ≤ 4 * (C₀ * j) * v₀ * z +
      z ^ 2 / (2 * (rangeCount L : ℝ) * flowG L β * chiReal L β) := by
    let d := (rangeCount L : ℝ) * (flowG L β * chiReal L β)
    have hd : 0 < d := mul_pos hD hgx
    have hlog := thinning_log_remainder hd hz0
    have hde : 2 * (rangeCount L : ℝ) * flowG L β * chiReal L β = 2 * d := by
      dsimp only [d]; ring
    have hsh : flowG L β * chiReal L β * ((β : ℝ) - γ) = d * Real.log (1 + z / d) := hshift
    rw [hde]
    calc
      |chiReal L β / chiReal L γ - 1 - z| ≤
          |chiReal L β / chiReal L γ - 1 - (∫ v in (0 : ℝ)..v₀, f v)| +
            |(∫ v in (0 : ℝ)..v₀, f v) - z| := by
        simpa only [sub_add_sub_cancel] using abs_add_le
          (chiReal L β / chiReal L γ - 1 - (∫ v in (0 : ℝ)..v₀, f v))
          ((∫ v in (0 : ℝ)..v₀, f v) - z)
      _ ≤ _ := add_le_add (hre ▸ hdiff) (by rw [← hI, hsh]; exact hlog)
  have hrr : |chiReal L β / chiReal L γ - 1 - z| ≤ (8 * C₀ + 1) * j :=
    Auxiliary723.rbound (g₀ := C₀ * j) (gS := 0) (C₁ := C₀) (CA := 1) (lam := j)
      (rc := (rangeCount L : ℝ)) (by positivity) le_rfl (by linarith) hvz hz0 hz1 hDGχ
      (by linarith [hinv]) hn0 hscale
  -- the error mass
  let wt (b : ℝ) := (rangeCount L : ℝ) * (Real.exp ((b - (γ : ℝ)) * entryJ L) - 1)
  let rhs (x : Site) (b : ℝ) := wt b * ((lossPDisp L b.toNNReal x).toReal -
    entryJ L * derivWithin (fun u : ℝ => (twoPoint L u.toNNReal x).toReal) (Ici 0) b)
  let test (x : Site) (ω : Bond → Bool) := clockTest (clockScale L β) z (pivotalDist ω 0 x)
  let err (x : Site) := (∫ ω in {ω | x ∈ cluster ω 0}, test x ω ∂percolationMeasure L β) -
    (twoPoint L γ x).toReal
  have hpoint (x : Site) :
      IntegrableOn (test x) {ω | x ∈ cluster ω 0} (percolationMeasure L β) ∧
      0 ≤ err x ∧ IntervalIntegrable (rhs x) volume (γ : ℝ) (β : ℝ) ∧
      err x ≤ ∫ b in (γ : ℝ)..(β : ℝ), rhs x b := by
    obtain ⟨hpβ, hf, _, hi, he0, he⟩ := clock_connection_thinning_inequality hL hγ0 hγβ hβ x
    have hq : p γ / p β = 1 - z / clockScale L β :=
      (div_eq_iff (ne_of_gt hpβ)).2 (hpγ.trans (mul_comm ..))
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
      (lossP L b.toNNReal).toReal ≤ (C₀ * j) * (flowG L b ^ 2 * chiReal L b ^ 3) ∧
        flowG L b ≤ 2 * flowG L β := by
    have hb0 : 0 ≤ b := γ.coe_nonneg.trans hb.1
    have hbc : (b.toNNReal : ℝ) = b := Real.coe_toNNReal _ hb0
    have hbsub : (b.toNNReal : ℝ≥0∞) < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hb.2).trans_lt hβ'
    have hγb : γ ≤ b.toNNReal := NNReal.coe_le_coe.mp (hbc.symm ▸ hb.1)
    have hbβ : b.toNNReal ≤ β := NNReal.coe_le_coe.mp (hbc.symm ▸ hb.2)
    have htb := hbetatime hbsub hγb
    obtain ⟨-, -, -, hl, hGle, -⟩ := look b.toNNReal hbβ (by rw [hv₀] at hv₂; linarith)
    rw [hbc] at hl hGle
    exact ⟨hl, hGle⟩
  have hw := thinning_weight_bound hD hgx hz0 (rfl : entryJ L = ((rangeCount L : ℝ)⁻¹)) hshift
  obtain ⟨hsum, hmass⟩ := thinning_error_sum hL hγ0 hγβ hβ
    (e := err) (w := wt) (A := C₀ * j) (z := z) (by positivity)
    (fun x => (hpoint x).2.1)
    (fun b hb => ⟨Auxiliary638.lossP_lt_top hb, (deficit_positivity hL hb).2.2.2.2.2.1⟩) hP hw
    (fun x => (hpoint x).2.2)
  have hχle : chiReal L γ ≤ chiReal L β := (Auxiliary745.chi_strictMonoOn hL).1.monotoneOn
    (Auxiliary745.coe_mem hL hγc) (Auxiliary745.coe_mem hL hβ) (NNReal.coe_le_coe.mpr hγβ)
  have hE : (∑' x, err x) / chiReal L β ≤ (2 * C₀) * j := by
    rw [div_le_iff₀ hχ]
    have h1 : z * (chiReal L β - chiReal L γ) ≤ 1 * chiReal L β :=
      mul_le_mul hz1 (by linarith) (by linarith) zero_le_one
    calc ∑' x, err x ≤ 2 * (C₀ * j) * z * (chiReal L β - chiReal L γ) := hmass
      _ = 2 * (C₀ * j) * (z * (chiReal L β - chiReal L γ)) := by ring
      _ ≤ 2 * (C₀ * j) * (1 * chiReal L β) := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 2 * C₀ * j * chiReal L β := by ring
  obtain ⟨hWint, hWeq⟩ := Auxiliary723.integral_clock hβ hγβ hn1.le hz0 hz1 (fun x => (hpoint x).1) hsum
  have hf₀ : f₀ = (∑' x, err x) / chiReal L β + (chiReal L β / chiReal L γ)⁻¹ := by
    show (∫ ω, w ω ∂percolationMeasure L β) / chiReal L β = _
    rw [show (∫ ω, w ω ∂percolationMeasure L β) = _ from hWeq, add_div, inv_div]
  have hE0 : 0 ≤ (∑' x, err x) / chiReal L β :=
    div_nonneg (tsum_nonneg fun x => (hpoint x).2.1) hχ.le
  have hK : (8 * C₀ + 1) * j ≤ 1 / 2 := by linarith
  have hfin := Auxiliary723.core hf₀ hE0 hE hrr hK hz0 hj.le (by positivity)
  refine ⟨hz1.trans_lt hn1, hχ, hWint, hfin.trans_eq (by ring), γ, hγ0, hγβ, hpγ, hχγ, ?_⟩
  rw [show chiReal L β / chiReal L γ - (1 + z) = chiReal L β / chiReal L γ - 1 - z by ring]
  exact hrr.trans (mul_le_mul_of_nonneg_right (by linarith) hj.le)

end Auxiliary2786
end Z6
