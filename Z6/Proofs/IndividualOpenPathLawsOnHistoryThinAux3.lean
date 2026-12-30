module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.IndividualOpenPathLawsOnHistoryOfInputsAux2
public import Z6.Proofs.IndividualOpenPathLawsOnHistoryThinAux2
public import Z6.Proofs.OpenPathThinnedPivotalTransformsAux
import all Z6.Proofs.OpenPathThinnedPivotalTransforms
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.CriticalDistanceIntegralInLogTime
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# Thinned transforms at a point of a history window

Helper module of cyc:open-path#on-history.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2786

open Auxiliary624

/-- The weighted thinned transform at one point, from look-back data on two units of time with the
small parameter `d`. -/
theorem point_on {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (ht : (β : ℝ≥0∞) < criticalIntensity L)
    {C W B d : ℝ} (hC : 0 < C) (hW : 0 < W) (hB : 0 < B)
    (hd : 0 < d) (hd1 : d ≤ 1 / 100) (hd2 : C * d ≤ 1)
    (hm : (volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 3)).toReal ≤ B)
    (win : ∀ b : ℝ≥0, b ≤ β → flowTime L β - flowTime L b ≤ 2 →
      |gRate L b| ≤ 1 / 2 ∧ eta1 L b ≤ ENNReal.ofReal (2 * d) ∧
      |zetaReal L b / (zetaReal L β * Real.exp (-2 * (flowTime L β - flowTime L b))) - 1| ≤
        W * d * Real.log (1 / d))
    (future : ∀ s : ℝ≥0, s ≤ β → (∀ b, s ≤ b → b ≤ β → |gRate L b| ≤ 1 / 2) →
      let J := fun (b : ℝ) => flowG L b * chiReal L b * Real.sqrt (eta1 L b.toNNReal).toReal
      IntervalIntegrable J volume (s : ℝ) (β : ℝ) ∧
      eLpNorm (fun p => finLift (fun A => (seedSpatialMoment L s β 0 A).toReal - 1) p.1)
        1 (rootedLaw L s) ≤ ENNReal.ofReal (∫ b in (s : ℝ)..(β : ℝ), J b))
    (hpβ : 0 < 1 - Real.exp (-((β : ℝ) * entryJ L)))
    {θ : ℝ} (hθ : θ ∈ Icc (0 : ℝ) 1) (hn : θ < clockScale L β)
    (hi : Integrable (weight (1 - θ / clockScale L β)) (percolationMeasure L β))
    (hg : |(∫ ω, weight (1 - θ / clockScale L β) ω ∂percolationMeasure L β) / chiReal L β -
      (1 + θ)⁻¹| ≤ C * d)
    {s : ℝ≥0} (hs : 0 < s) (hst : s ≤ β)
    (hp : 1 - Real.exp (-((s : ℝ) * entryJ L)) =
      (1 - Real.exp (-((β : ℝ) * entryJ L))) * (1 - θ / clockScale L β))
    (hc : |chiReal L β / chiReal L s - (1 + θ)| ≤ C * d) :
    |(∫ ω, normalizedVolume L β (cluster ω 0) * weight (1 - θ / clockScale L β) ω
        ∂percolationMeasure L β) / chiReal L β - ((1 + θ) ^ 2)⁻¹| ≤
      (6 * B + 4 * C + 4 + 2 * W) * d ^ (1 / 3 : ℝ) := by
  let a := chiReal L β / chiReal L s
  have hs' := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hχs := Auxiliary2967.chi_pos_at hs'
  have hχt := Auxiliary2967.chi_pos_at ht
  have ha : 1 ≤ a := (one_le_div hχs).mpr (Auxiliary2967.chi_mono_at hst ht)
  have ha3 : a ≤ 3 := by unfold a; linarith only [abs_le.mp hc, hd2, hθ.2]
  have ha0 := zero_lt_one.trans_le ha
  have hlog : flowTime L β - flowTime L s = Real.log a :=
    (Real.log_div hχt.ne' hχs.ne').symm
  have htime : flowTime L β - flowTime L s ≤ 2 :=
    hlog.trans_le ((Real.log_le_sub_one_of_pos ha0).trans (by linarith))
  have htmono := (Auxiliary745.flowTime_strictMonoOn hL).1
  have hwb (b : ℝ≥0) (hb : s ≤ b) (hb' : b ≤ β) := win b hb' (by
    have := htmono.monotoneOn (Auxiliary745.coe_mem hL (hs')) (Auxiliary745.coe_mem hL
      ((ENNReal.coe_le_coe.mpr hb').trans_lt ht)) (NNReal.coe_le_coe.mpr hb)
    linarith only [htime, this])
  obtain ⟨hJ, herr⟩ := future s hst (fun b h h' => (hwb b h h').1)
  have hD := herr.trans (ENNReal.ofReal_le_ofReal ((integral_variance hst
    (NNReal.coe_pos.mpr hs) ht hd (fun b h h' => (hwb b h h').2.1) hJ).trans
      (show _ ≤ 4 * Real.sqrt d by
        nlinarith only [mul_le_mul_of_nonneg_left htime (Real.sqrt_nonneg d)])))
  have hq : 1 - θ / clockScale L β ∈ Icc (0 : ℝ) 1 := by
    refine ⟨(mul_nonneg_iff_of_pos_left hpβ).mp ?_,
      sub_le_self _ (div_nonneg hθ.1 (hθ.1.trans hn.le))⟩
    rw [← hp]
    exact sub_nonneg.mpr (Real.exp_le_one_iff.mpr
      (neg_nonpos.mpr (mul_nonneg s.coe_nonneg (entryJ_pos hL).le)))
  have hdiff := comparison hst ht hq hp hi (r := d ^ (1 / 6 : ℝ)) (by positivity)
    (by positivity) hD ha3 hm
  have hz := (hwb s le_rfl hst).2.2
  rw [hlog, neg_mul, Real.exp_neg, two_mul, Real.exp_add, Real.exp_log ha0,
    ← sq, ← inv_pow, div_mul_eq_div_div] at hz
  apply scalar hd (by linarith only [hd1]) hC hW hB ha (by linarith [hθ.1]) hc hg hz
  simpa only [a, inv_div] using hdiff

/-- The constant of the thinned transforms on the window. -/
noncomputable abbrev thinC (k : ℕ) (C₀ W M B D : ℝ) : ℝ :=
  (18 * C₀ + 2) + (6 * B + 4 * (18 * C₀ + 2) + 4 + 2 * (2 * W)) * (C₀ + 1) +
    (1 + (1 + B) + |D| * (2 * M) ^ (2 * (k + 1)) * Real.sqrt (1 + B))

/-- The thinned transforms at one window point, with `j` in place of lambda. -/
theorem thin_point (k : ℕ) {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hb : (1 / 2 : ℝ) ≤ β)
    {C₀ W M B D j : ℝ} (hC₀ : 0 < C₀) (hW : 0 < W) (hM : 2 ≤ M) (hB : 0 < B) (hj : 0 < j)
    (hj2 : j * (100 * (C₀ + 1)) ≤ 1)
    (hj3 : j * ((18 * C₀ + 2) * (C₀ + 1)) ≤ 1) (hj4 : j * (C₀ + 1) ^ 2 ≤ 1)
    (ht : 2 < flowTime L β)
    (hinv : (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ j)
    (hflow : flowB L β ≤ M) (look : Look C₀ W j L β)
    (hvol : ∀ i ≤ 2 * (k + 1) + 1, volumeBiased L β (fun A =>
      ENNReal.ofReal (normalizedVolume L β A) ^ i) ≤ ENNReal.ofReal B)
    (hpiv : let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let z := volumeBiased L β (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (2 * (k + 1) + 1))
      (∫⁻ ω, ∑' v : clusterOff ∅ ω 0,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt ∅ ω) 0 v) ^ (2 * (k + 1)))
            ∂percolationMeasure L β) ≤
        ENNReal.ofReal (D * zetaReal L β ^ (((2 * (k + 1) : ℕ) : ℝ) / 2)) *
          susceptibility L β * (1 + z) ^ (1 / 2 : ℝ))
    (future : ∀ s : ℝ≥0, s ≤ β → (∀ b, s ≤ b → b ≤ β → |gRate L b| ≤ 1 / 2) →
      let J := fun (b : ℝ) => flowG L b * chiReal L b * Real.sqrt (eta1 L b.toNNReal).toReal
      IntervalIntegrable J volume (s : ℝ) (β : ℝ) ∧
      eLpNorm (fun p => finLift (fun A => (seedSpatialMoment L s β 0 A).toReal - 1) p.1)
        1 (rootedLaw L s) ≤ ENNReal.ofReal (∫ b in (s : ℝ)..(β : ℝ), J b)) :
    Auxiliary2762.ThinQ k (thinC k C₀ W M B D) L j β := by
  have hχ := Auxiliary2967.chi_pos_at hβ
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hβ0 : 0 < β := NNReal.coe_pos.mp (by linarith)
  have hG : 0 < flowG L β := Auxiliary243.flowG_pos hL hβ
  have hD : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hDGχ : 0 < (rangeCount L : ℝ) * flowG L β * chiReal L β := by positivity
  have hJ : 0 < entryJ L := entryJ_pos hL
  have hsw : 0 < switchingFactor L β :=
    div_pos hJ (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hβ0) hJ)))
  have hn0 : 0 < clockScale L β := div_pos (mul_pos hG hχ) hsw
  have hj1' : (8 * C₀ + 1) * j ≤ 1 / 4 := by linarith [hj2]
  have hjle : j ≤ 1 / 4 := by nlinarith
  have hn : 1 < clockScale L β := by
    by_contra hcon
    have h1 := (one_le_inv₀ hn0).2 (not_lt.1 hcon)
    linarith [inv_nonneg.2 hDGχ.le]
  have vol' (i : ℕ) (hi : i ≤ 2 * (k + 1) + 1) :
      (volumeBiased L β (fun X => ENNReal.ofReal (normalizedVolume L β X) ^ i)).toReal ≤ B :=
    (ENNReal.toReal_mono ENNReal.ofReal_ne_top (hvol i hi)).trans_eq (ENNReal.toReal_ofReal hB.le)
  have piv := normalize hL hβ hb hn (2 * (k + 1)) hM hB hflow (hvol _ le_rfl) hpiv
  have hmass := mass_int hβ
  have hsm := smooth (j := k) (B := 1 + B) hn hχ (Auxiliary257.ae_cluster_finite hβ) hmass piv
  have hg := hsm (fun _ => 1) measurable_const (by
    simp only [one_pow, mul_one, hmass.2, div_self hχ.ne']
    exact ⟨hmass.1, le_add_of_nonneg_right hB.le⟩)
  simp only [one_mul] at hg
  have hh := hsm (fun ω => normalizedVolume L β (cluster ω 0))
    (mass_meas.div_const _) ⟨(moments hβ 2).1, (moments hβ 2).2.trans_le
      ((vol' 2 (by omega)).trans (le_add_of_nonneg_left zero_le_one))⟩
  -- the small parameter of the weighted transform
  obtain ⟨d, hd_def⟩ : ∃ d, d = (C₀ + 1) * j := ⟨_, rfl⟩
  have hd : 0 < d := by rw [hd_def]; positivity
  have hjd : j ≤ d := by rw [hd_def]; nlinarith
  have hd1 : d ≤ 1 / 100 := by rw [hd_def]; linarith
  have hd2 : (18 * C₀ + 2) * d ≤ 1 := by rw [hd_def]; linarith
  have hdsq : d ^ 2 ≤ j := by
    rw [hd_def, show ((C₀ + 1) * j) ^ 2 = (j * (C₀ + 1) ^ 2) * j by ring]
    exact mul_le_of_le_one_left hj.le hj4
  have hj1le : j ≤ 1 := by linarith
  have hlogj : 0 ≤ Real.log (1 / j) := Real.log_nonneg (by rw [le_div_iff₀ hj]; linarith)
  have hlogle : Real.log (1 / j) ≤ 2 * Real.log (1 / d) := by
    have h1 : 1 / j ≤ (1 / d) ^ 2 := by
      rw [div_pow, one_pow]; exact one_div_le_one_div_of_le (by positivity) hdsq
    calc Real.log (1 / j) ≤ Real.log ((1 / d) ^ 2) := Real.log_le_log (by positivity) h1
      _ = 2 * Real.log (1 / d) := by rw [Real.log_pow]; norm_num
  have win : ∀ b : ℝ≥0, b ≤ β → flowTime L β - flowTime L b ≤ 2 →
      |gRate L b| ≤ 1 / 2 ∧ eta1 L b ≤ ENNReal.ofReal (2 * d) ∧
      |zetaReal L b / (zetaReal L β * Real.exp (-2 * (flowTime L β - flowTime L b))) - 1| ≤
        (2 * W) * d * Real.log (1 / d) := by
    intro b hb htb
    obtain ⟨hg', -, he', -, -, hz'⟩ := look b hb htb
    refine ⟨hg'.trans (by nlinarith), he'.trans (ENNReal.ofReal_le_ofReal (by
      rw [hd_def]; nlinarith)), hz'.trans ?_⟩
    calc W * (j * Real.log (1 / j)) ≤ W * (d * (2 * Real.log (1 / d))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul hjd hlogle hlogj hd.le) hW.le
      _ = 2 * W * d * Real.log (1 / d) := by ring
  have hpβ : 0 < 1 - Real.exp (-((β : ℝ) * entryJ L)) := by
    have h := Real.add_one_le_exp (-((β : ℝ) * entryJ L))
    have h' : Real.exp (-((β : ℝ) * entryJ L)) * Real.exp ((β : ℝ) * entryJ L) = 1 := by
      rw [← Real.exp_add]; simp
    have h2 : 1 < Real.exp ((β : ℝ) * entryJ L) :=
      Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr hβ0) hJ)
    nlinarith [Real.exp_pos (-((β : ℝ) * entryJ L))]
  have hX : 0 ≤ 6 * B + 4 * (18 * C₀ + 2) + 4 + 2 * (2 * W) := by positivity
  have hY : 0 ≤ |D| * (2 * M) ^ (2 * (k + 1)) * Real.sqrt (1 + B) := by
    have : 0 ≤ 2 * M := by linarith
    positivity
  have hCs : 18 * C₀ + 2 ≤ thinC k C₀ W M B D := by
    have := mul_nonneg hX (show (0 : ℝ) ≤ C₀ + 1 by linarith)
    simp only [thinC]; linarith
  have hCY : 1 + (1 + B) + |D| * (2 * M) ^ (2 * (k + 1)) * Real.sqrt (1 + B) ≤
      thinC k C₀ W M B D := by
    have := mul_nonneg hX (show (0 : ℝ) ≤ C₀ + 1 by linarith)
    simp only [thinC]; linarith
  have hCX : (6 * B + 4 * (18 * C₀ + 2) + 4 + 2 * (2 * W)) * (C₀ + 1) ≤
      thinC k C₀ W M B D := by
    simp only [thinC]; linarith
  refine ⟨hg.1, hh.1, ?_⟩
  intro θ hx
  obtain ⟨hnθ, _, hi, hgθ, s, hsp, hst, hp, _, hcθ⟩ :=
    scalar_on hL hβ hβ0 hC₀ hj hj1' ht hinv look hx
  have hgd := hgθ.trans (mul_le_mul_of_nonneg_left hjd (by positivity))
  have hcd := hcθ.trans (mul_le_mul_of_nonneg_left hjd (by positivity))
  have hpt := point_on hL hβ (C := 18 * C₀ + 2) (W := 2 * W) (B := B) (d := d) (by positivity)
    (by positivity) hB hd hd1 hd2 (vol' 3 (by omega)) win future hpβ hx hnθ hi hgd hsp hst hp
    hcd
  have hdr : d ^ (1 / 3 : ℝ) ≤ (C₀ + 1) * j ^ (1 / 3 : ℝ) := by
    rw [hd_def, Real.mul_rpow (by linarith) hj.le]
    refine mul_le_mul_of_nonneg_right ?_ (by positivity)
    calc (C₀ + 1) ^ (1 / 3 : ℝ) ≤ (C₀ + 1) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by norm_num)
      _ = C₀ + 1 := Real.rpow_one _
  refine ⟨(hg.2 θ hx).1, (hh.2 θ hx).1, hgθ.trans (mul_le_mul_of_nonneg_right hCs hj.le), ?_,
    (hg.2 θ hx).2.trans hCY, (hh.2 θ hx).2.trans hCY⟩
  refine hpt.trans ?_
  calc (6 * B + 4 * (18 * C₀ + 2) + 4 + 2 * (2 * W)) * d ^ (1 / 3 : ℝ) ≤
        (6 * B + 4 * (18 * C₀ + 2) + 4 + 2 * (2 * W)) * ((C₀ + 1) * j ^ (1 / 3 : ℝ)) :=
        mul_le_mul_of_nonneg_left hdr hX
    _ = (6 * B + 4 * (18 * C₀ + 2) + 4 + 2 * (2 * W)) * (C₀ + 1) * j ^ (1 / 3 : ℝ) := by ring
    _ ≤ thinC k C₀ W M B D * j ^ (1 / 3 : ℝ) :=
        mul_le_mul_of_nonneg_right hCX (by positivity)

end Auxiliary2786
end Z6
