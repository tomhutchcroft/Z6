module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.LargeContactLowFrequencyCap
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Assembly.PhiBounds

/-!
# Full operator estimate outside the wide ball

The scale window keeps the frequency outside a fixed ball. The coarse profile and the entry
profiles then give the premise for full transport. We bound the boundary integral by
differentiating the discounted time weight.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary435

open Auxiliary265

private theorem half_sq (x : ℝ≥0∞) : (x ^ (1 / 2 : ℝ)) ^ 2 = x := by
  rw [← ENNReal.rpow_two, ← ENNReal.rpow_mul]
  norm_num

private theorem of_sq_le {x y : ℝ≥0∞} (h : x ^ 2 ≤ y ^ 2) : x ≤ y := by
  have hh := ENNReal.rpow_le_rpow h (by norm_num : (0 : ℝ) ≤ 1 / 2)
  simpa only [← ENNReal.rpow_two, ← ENNReal.rpow_mul, show (2 : ℝ) * (1 / 2) = 1 by norm_num,
    ENNReal.rpow_one] using hh

private theorem projection_bound {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : UnitAddTorus (Fin 6))
    (f : Set (Fin 6 → ℤ) → ℂ) (hf : nsq L b f ≤ 1) :
    nsq L b (markProjection L b k f) ≤ 1 := by
  let u := normalizedMark L b k
  obtain ⟨_, _, h₀, h₁⟩ := phi_bounds hL hb k
  have hu : nsq L b u = 1 := nsq_normalizedMark hb k (h₀.trans_le h₁)
  have h := norm_inner_le hb (show nsq L b u ≠ ⊤ by simp [hu])
    (ne_top_of_le_ne_top ENNReal.one_ne_top hf)
  rw [hu, ENNReal.toReal_one, Real.one_rpow, one_mul] at h
  have hf' : (nsq L b f).toReal ≤ 1 := by
    simpa using ENNReal.toReal_mono ENNReal.one_ne_top hf
  have hle := h.trans (Real.rpow_le_one ENNReal.toReal_nonneg hf' (by norm_num))
  change nsq L b (fun A => clusterInner L b u f * u A) ≤ 1
  rw [nsq_const_mul hb, hu, mul_one]
  have ht : (‖clusterInner L b u f‖₊ : ℝ≥0∞) ≤ 1 := by
    change ‖clusterInner L b u f‖ₑ ≤ 1
    rw [← ofReal_norm, ← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal hle
  simpa using pow_le_pow_left' ht 2

private theorem profile_bound {L : ℕ} {b : ℝ≥0} {k : UnitAddTorus (Fin 6)}
    (hk : 24 ≤ torusFreqNorm k * corrLength L b) :
    F22.psiAtFrequency L b k ^ 2 ≤ 1 / 200 := by
  let x := torusFreqNorm k * corrLength L b
  have hnorm : ‖(WithLp.toLp 2 (Pi.single (0 : Fin 6) x) : EuclideanSpace ℝ (Fin 6))‖ =
      ‖x‖ := PiLp.norm_single 2 (fun _ : Fin 6 => ℝ) 0 x
  change 24 ≤ x at hk
  unfold F22.psiAtFrequency profilePsi
  rw [hnorm, Real.norm_eq_abs, sq_abs]
  refine (pow_le_pow_left₀ (by positivity) (b := (1 / 49 : ℝ)) ?_ 2).trans (by norm_num)
  exact one_div_le_one_div_of_le (by norm_num) (by nlinarith)

private theorem coarse_block {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) (k : UnitAddTorus (Fin 6))
    (hk : 24 ≤ torusFreqNorm k * corrLength L b)
    (herr : F22.operatorProfileError L b k ≤ ENNReal.ofReal (1 / 200)) :
    F22.clusterOperatorNorm L b k (markedBlock L b (fun _ _ _ _ => 1)) ≤ 1 / 16 := by
  let B := markedBlock L b (fun _ _ _ _ => 1)
  let a := F22.psiAtFrequency L b k ^ 2
  have ha : 0 ≤ a := sq_nonneg _
  refine iSup_le fun f => iSup_le fun hf => ?_
  let u := markProjection L b k f.1
  have hf' : nsq L b f.1 ≤ 1 := by
    rw [← half_sq (nsq L b f.1)]
    change nsq L b f.1 ^ (1 / 2 : ℝ) ≤ 1 at hf
    simpa only [one_pow] using pow_le_pow_left' hf 2
  have hu : nsq L b u ≤ 1 := projection_bound hL hb k _ hf'
  have hsu : nsq L b (a • u) ≤ ENNReal.ofReal (1 / 200) ^ 2 := by
    simp only [Pi.smul_def, Complex.real_smul]
    rw [nsq_const_mul hb]
    refine (mul_le_of_le_one_right' hu).trans (pow_le_pow_left' ?_ 2)
    change ‖(a : ℂ)‖ₑ ≤ _
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ha]
    exact ENNReal.ofReal_le_ofReal (profile_bound hk)
  have he : nsq L b (B f.1 - a • u) ^ (1 / 2 : ℝ) ≤ ENNReal.ofReal (1 / 200) :=
    by
      unfold F22.operatorProfileError F22.clusterOperatorNorm at herr
      refine le_trans ?_ herr
      refine le_iSup_of_le f ?_
      refine le_iSup_of_le hf ?_
      exact le_rfl
  have he' := pow_le_pow_left' he 2
  rw [half_sq] at he'
  apply of_sq_le
  change (nsq L b (B f.1) ^ (1 / 2 : ℝ)) ^ 2 ≤ _
  rw [half_sq]
  have hadd : nsq L b (B f.1) ≤ 2 * nsq L b (B f.1 - a • u) + 2 * nsq L b (a • u) := by
    have h := nsq_add_le hb (B f.1 - a • u) (a • u)
    simpa only [Pi.sub_apply, sub_add_cancel] using h
  refine hadd.trans ((add_le_add (mul_le_mul_right he' 2) (mul_le_mul_right hsu 2)).trans ?_)
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_div]

private theorem thresholds (Cw Cop : ℝ) :
    ∃ η > (0 : ℝ), ∀ x : ℝ, 0 < x → x < η →
      x < 1 ∧ Cw * x * Real.log (1 / x) ≤ 1 / 2 ∧
      x ^ (1 / 1152 : ℝ) ≤ 1 / 48 ∧ Cop * x ^ (1 / 288 : ℝ) ≤ 1 / 200 := by
  have hp (a : ℝ) (ha : 0 < a) :
      Tendsto (fun x : ℝ => x ^ a) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.zero_rpow ha.ne'] using
      ((Real.continuousAt_rpow_const 0 a (Or.inr ha.le)).tendsto.mono_left
        (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ))))
  have hm : Tendsto (fun x : ℝ => Cop * x ^ (1 / 288 : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    simpa using (hp (1 / 288) (by norm_num)).const_mul Cop
  have hw : Tendsto (fun x : ℝ => Cw * x * Real.log (1 / x)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Real.rpow_one, one_div, Real.log_inv, mul_neg, mul_zero, neg_zero,
      mul_comm, mul_left_comm, mul_assoc] using
      ((tendsto_log_mul_rpow_nhdsGT_zero (r := 1) zero_lt_one).const_mul Cw).neg
  have he : ∀ᶠ x : ℝ in 𝓝[>] 0, x < 1 ∧ Cw * x * Real.log (1 / x) ≤ 1 / 2 ∧
      x ^ (1 / 1152 : ℝ) ≤ 1 / 48 ∧ Cop * x ^ (1 / 288 : ℝ) ≤ 1 / 200 :=
    ((eventually_lt_nhds zero_lt_one).filter_mono nhdsWithin_le_nhds).and
      ((hw.eventually (ge_mem_nhds (by norm_num))).and
        (((hp (1 / 1152) (by norm_num)).eventually (ge_mem_nhds (by norm_num))).and
          (hm.eventually (ge_mem_nhds (by norm_num)))))
  obtain ⟨η, hη, hs⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  exact ⟨η, hη, fun x hx he' => hs (show x ∈ Set.Ioo 0 η from ⟨hx, he'⟩)⟩

private theorem discount_eq {d : ℝ} (hd : 0 < d) :
    Real.exp (-(1 / 72 * Real.log (1 / d)) / 2) = d ^ (1 / 144 : ℝ) := by
  rw [Real.rpow_def_of_pos hd, one_div d, Real.log_inv]
  congr 1
  ring

private theorem exterior {d h X Y r : ℝ} (hd : 0 < d)
    (htiny : d ^ (1 / 1152 : ℝ) ≤ 1 / 48)
    (hh : h ≤ 1 / 72 * Real.log (1 / d))
    (hr : 0 ≤ r) (hk : d ^ (-(1 / 128 : ℝ)) < r * Real.sqrt X)
    (hξ : |Y / (X * Real.exp (-h)) - 1| ≤ 1 / 2) :
    24 ≤ r * Real.sqrt Y := by
  have hX : 0 < X := by
    by_contra! h
    rw [Real.sqrt_eq_zero_of_nonpos h, mul_zero] at hk
    exact (Real.rpow_pos_of_pos hd _).not_gt hk
  have hY : X * Real.exp (-h) / 2 ≤ Y := by
    have he : 1 / 2 ≤ Y / (X * Real.exp (-h)) := by linarith [(abs_le.mp hξ).1]
    linarith only [(le_div_iff₀ (by positivity)).mp he]
  have hroot : Real.sqrt X * Real.exp (-h / 2) / 2 ≤ Real.sqrt Y := by
    apply Real.le_sqrt_of_sq_le
    rw [div_pow, mul_pow, Real.sq_sqrt hX.le, sq (Real.exp _), ← Real.exp_add,
      show -h / 2 + -h / 2 = -h by ring]
    exact le_trans (by have := Real.exp_pos (-h); gcongr; norm_num) hY
  have he : d ^ (1 / 144 : ℝ) ≤ Real.exp (-h / 2) := by
    rw [← discount_eq hd, Real.exp_le_exp]
    linarith
  calc
    (24 : ℝ) ≤ (d ^ (1 / 1152 : ℝ))⁻¹ / 2 := by
      have hw := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hd _) htiny
      rw [one_div (d ^ _)] at hw
      linarith
    _ = d ^ (-(1 / 128 : ℝ)) * d ^ (1 / 144 : ℝ) / 2 := by
      rw [← Real.rpow_neg hd.le, ← Real.rpow_add hd]
      norm_num
    _ ≤ r * Real.sqrt X * Real.exp (-h / 2) / 2 := by gcongr
    _ = r * (Real.sqrt X * Real.exp (-h / 2) / 2) := by ring
    _ ≤ r * Real.sqrt Y := mul_le_mul_of_nonneg_left hroot hr

/-- Compare with the derivative of twice the discount times the boundary bound. -/
private theorem discounted_integral {L : ℕ} {s t : ℝ≥0} (hs : 0 < s) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) {A : ℝ} (hA : 0 ≤ A)
    (hbound : ∀ b ∈ Set.Icc s t, (boundaryMass L b).toReal ≤ A)
    (hint : IntervalIntegrable (fun b : ℝ => Real.exp (-(flowTime L t - flowTime L b) / 2) *
      (boundaryMass L b.toNNReal).toReal * flowG L b * chiReal L b) volume (s : ℝ) t) :
    (∫ b in (s : ℝ)..(t : ℝ), Real.exp (-(flowTime L t - flowTime L b) / 2) *
      (boundaryMass L b.toNNReal).toReal * flowG L b * chiReal L b) ≤ 2 * A := by
  let w (x : ℝ) := Real.exp (-(flowTime L t - flowTime L x) / 2)
  let F (x : ℝ) := 2 * A * w x
  let D (x : ℝ) := w x * A * flowG L x * chiReal L x
  have hst' : (s : ℝ) ≤ t := NNReal.coe_le_coe.mpr hst
  have hdom (x : ℝ) (hx : x ∈ Set.Icc (s : ℝ) (t : ℝ)) :
      0 < x ∧ ENNReal.ofReal x < criticalIntensity L :=
    ⟨(NNReal.coe_pos.mpr hs).trans_le hx.1, (ENNReal.ofReal_le_ofReal hx.2).trans_lt
      (by simpa using ht)⟩
  have hd (x : ℝ) (hx : x ∈ Set.Icc (s : ℝ) (t : ℝ)) : HasDerivAt F (D x) x := by
    obtain ⟨hx₀, hxc⟩ := hdom x hx
    have ht' := ((Auxiliary269.analyticOnNhd_chiReal L x ⟨hx₀, hxc⟩).differentiableAt.hasDerivAt).log
      (chiReal_pos hxc).ne'
    change HasDerivAt (flowTime L) _ x at ht'
    have heq : deriv (flowTime L) x = flowG L x * chiReal L x := by
      rw [← derivWithin_of_mem_nhds (Ici_mem_nhds hx₀), derivWithin_flowTime hx₀.le hxc]
    rw [ht'.deriv] at heq
    rw [heq] at ht'
    convert (((ht'.const_sub (flowTime L t)).neg.div_const 2).exp.const_mul (2 * A)) using 1
    unfold D w
    simp only [Pi.neg_apply]
    ring
  have hcomp : ∀ x ∈ Set.Ioo (s : ℝ) (t : ℝ),
      w x * (boundaryMass L x.toNNReal).toReal * flowG L x * chiReal L x ≤ D x := by
    intro x hx
    obtain ⟨hx₀, hxc⟩ := hdom x (Set.Ioo_subset_Icc_self hx)
    have hG := flowG_nonneg hxc
    have hχ := chiReal_pos hxc
    have hw : 0 ≤ w x := (Real.exp_pos _).le
    unfold D
    gcongr
    apply hbound
    rw [Set.mem_Icc, ← NNReal.coe_le_coe, ← NNReal.coe_le_coe, Real.coe_toNNReal _ hx₀.le]
    exact ⟨hx.1.le, hx.2.le⟩
  have hi := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hst'
    (show ContinuousOn F (Set.Icc (s : ℝ) t) from fun x hx =>
      (hd x hx).continuousAt.continuousWithinAt)
    (fun x hx => (hd x (Set.Ioo_subset_Icc_self hx)).hasDerivWithinAt)
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hst').mp hint) hcomp
  refine hi.trans ((sub_le_self _ (show 0 ≤ F s by unfold F w; positivity)).trans ?_)
  simp [F, w]

private theorem root_error {c d G : ℝ} (hc : 0 < c) (hd : 0 < d) (hd₁ : d ≤ 1)
    (hG : c * d ^ (0.287 : ℝ) ≤ G) :
    Real.sqrt (d / G ^ 3) ≤ Real.sqrt (1 / c ^ 3) * d ^ (1 / 16 : ℝ) := by
  have hG₀ : 0 < G := lt_of_lt_of_le (by positivity) hG
  have hG₃ : c ^ 3 * d ^ (7 / 8 : ℝ) ≤ G ^ 3 := by
    refine le_trans ?_ (pow_le_pow_left₀ (by positivity) hG 3)
    rw [mul_pow, ← Real.rpow_mul_natCast hd.le]
    exact mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)) (by positivity)
  apply (Real.sqrt_le_iff).mpr
  refine ⟨by positivity, ?_⟩
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hd.le]
  calc
    d / G ^ 3 ≤ d / (c ^ 3 * d ^ (7 / 8 : ℝ)) :=
      div_le_div_of_nonneg_left hd.le (by positivity) hG₃
    _ = _ := by
      apply (div_eq_iff (by positivity)).mpr
      rw [mul_mul_mul_comm, ← Real.rpow_add hd]
      norm_num [one_div, hc.ne']

private theorem transport_bound {c d G C D h m I : ℝ} {x : ℝ≥0∞}
    (hc : 0 < c) (hd : 0 < d) (hd₁ : d ≤ 1) (hC : 0 < C) (hD : 0 < D)
    (hG : c * d ^ (0.287 : ℝ) ≤ G) (hh : h = 1 / 72 * Real.log (1 / d))
    (hm : m ≤ D * G * d ^ (1 / 8 : ℝ))
    (hI : I ≤ 2 * (4 * D * G * d ^ (1 / 8 : ℝ)))
    (hx : x ^ 2 ≤ ENNReal.ofReal (C * Real.exp (-h / 2) +
      C * Real.exp (4 * h) * (Real.sqrt (d / G ^ 3) + m / G) + C / G * I)) :
    x ≤ ENNReal.ofReal (Real.sqrt (C + C * (Real.sqrt (1 / c ^ 3) + D) + C * (8 * D)) *
      d ^ (1 / 288 : ℝ)) := by
  have hG₀ : 0 < G := lt_of_lt_of_le (by positivity) hG
  have he : Real.exp (4 * h) * d ^ (1 / 16 : ℝ) = d ^ (1 / 144 : ℝ) := by
    rw [hh, Real.rpow_def_of_pos hd, Real.rpow_def_of_pos hd, ← Real.exp_add,
      one_div d, Real.log_inv]
    congr 1
    ring
  have hm' : m / G ≤ D * d ^ (1 / 16 : ℝ) := by
    apply (div_le_iff₀ hG₀).mpr
    rw [mul_right_comm D]
    exact hm.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)) (by positivity))
  have hmid : C * Real.exp (4 * h) * (Real.sqrt (d / G ^ 3) + m / G) ≤
      C * (Real.sqrt (1 / c ^ 3) + D) * d ^ (1 / 144 : ℝ) := by
    refine (mul_le_mul_of_nonneg_left (add_le_add (root_error hc hd hd₁ hG) hm')
      (show 0 ≤ C * Real.exp (4 * h) by positivity)).trans ?_
    rw [← he]
    exact le_of_eq (by ring)
  have hend : C / G * I ≤ C * (8 * D) * d ^ (1 / 144 : ℝ) := by
    calc
      _ ≤ C / G * (2 * (4 * D * G * d ^ (1 / 8 : ℝ))) :=
        mul_le_mul_of_nonneg_left hI (by positivity)
      _ = C * (8 * D) * d ^ (1 / 8 : ℝ) := by field_simp; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num)) (by positivity)
  apply of_sq_le
  refine hx.trans ?_
  rw [← ENNReal.ofReal_pow (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [mul_pow, Real.sq_sqrt (by positivity), ← Real.rpow_mul_natCast hd.le,
    show (1 / 288 : ℝ) * (↑(2 : ℕ) : ℝ) = 1 / 144 by norm_num, add_mul, add_mul]
  exact add_le_add (add_le_add (le_of_eq (by rw [hh, discount_eq hd])) hmid) hend

private theorem entry_block {L : ℕ} (hL : 1 ≤ L) {Cb Cabs Klook Cop : ℝ}
    (hop : EntryOperatorProfiles Cb Cabs Klook Cop L)
    (hj : Cop * entryJ L ^ (1 / 288 : ℝ) ≤ 1 / 200)
    {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hlo : entryS0 L / 2 ≤ flowTime L b) (hhi : flowTime L b ≤ entryS0 L)
    (k : UnitAddTorus (Fin 6)) (hk : 24 ≤ torusFreqNorm k * corrLength L b) :
    F22.clusterOperatorNorm L b k (markedBlock L b (fun _ _ _ _ => 1)) ≤ 1 / 16 := by
  have hstart : entryS0 L / 32 ≤ flowTime L b := by
    linarith only [hlo, Auxiliary269.one_le_entryS0 hL]
  obtain ⟨-, -, -, hinside, houtside, -⟩ := hop b hb hstart hhi
  by_cases h : torusFreqNorm k * corrLength L b ≤ 2 * entryJ L ^ (-(1 / 128 : ℝ))
  · exact coarse_block hL hb k hk ((hinside k h).trans (ENNReal.ofReal_le_ofReal hj))
  have hΩ : 0 < entryJ L ^ (-(1 / 128 : ℝ)) := Real.rpow_pos_of_pos (entryJ_pos hL) _
  refine ((houtside k (by linarith only [hΩ, h])).trans (ENNReal.ofReal_le_ofReal hj)).trans ?_
  rw [← ENNReal.toReal_le_toReal (by finiteness) (by finiteness)]
  norm_num [ENNReal.toReal_div]

private theorem window_mass {D d G db Gb : ℝ} {m : ℝ≥0∞} (hD : 0 < D)
    (hd : 0 < d) (hG : 0 < G) (hdb : 0 < db) (hdb_le : db ≤ 2 * d)
    (hg : |Gb / G - 1| ≤ 1 / 2)
    (hm : m ≤ ENNReal.ofReal (D * Gb * db ^ (1 / 8 : ℝ))) :
    m.toReal ≤ 4 * D * G * d ^ (1 / 8 : ℝ) := by
  have hGb : Gb ≤ 2 * G := (div_le_iff₀ hG).mp (by linarith only [(abs_le.mp hg).2])
  have hp : db ^ (1 / 8 : ℝ) ≤ 2 * d ^ (1 / 8 : ℝ) := by
    refine (Real.rpow_le_rpow hdb.le hdb_le (by norm_num : (0 : ℝ) ≤ 1 / 8)).trans ?_
    rw [Real.mul_rpow (by norm_num) hd.le]
    exact mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num)
      (by norm_num)) (by positivity)
  have hreal : D * Gb * db ^ (1 / 8 : ℝ) ≤ 4 * D * G * d ^ (1 / 8 : ℝ) := by
    calc
      _ ≤ D * (2 * G) * (2 * d ^ (1 / 8 : ℝ)) := by gcongr
      _ = _ := by ring
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (hm.trans (ENNReal.ofReal_le_ofReal hreal))).trans_eq (ENNReal.toReal_ofReal (by positivity))

end Auxiliary435

open Auxiliary435

end Z6

end
