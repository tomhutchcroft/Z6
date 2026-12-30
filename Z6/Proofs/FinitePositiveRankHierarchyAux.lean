module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw

/-! # Finite positive hierarchy -/

public section

namespace Z6
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Auxiliary158
open ProbabilityTheory
noncomputable section

variable {r q y H : ℝ} {X G R : ℝ → ℝ}

def K (r y u : ℝ) := Real.exp (-r * (u - y))

theorem density (r : ℝ) :
    expMeasure r = (volume.restrict (Ioi (0 : ℝ))).withDensity
      (fun z => ENNReal.ofReal (r * Real.exp (-r * z))) := by
  ext s hs
  change volume.withDensity (exponentialPDF r) s = _
  rw [withDensity_apply _ hs, withDensity_apply _ hs, Measure.restrict_restrict hs]
  have e : exponentialPDF r = (Ici 0).indicator
      (fun z => ENNReal.ofReal (r * Real.exp (-r * z))) := by
    ext z
    by_cases hz : 0 ≤ z <;> simp [exponentialPDF_eq, Set.indicator, hz, neg_mul]
  rw [e, lintegral_indicator measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
    Set.inter_comm (Ici 0),
    Measure.restrict_congr_set (EventuallyEqSet.inter (EventuallyEqSet.refl _ _)
      (Ioi_ae_eq_Ici (a := (0 : ℝ))))]

theorem hold_pos (r : ℝ) : ∀ᵐ z ∂expMeasure r, 0 < z := by
  rw [density]
  exact (withDensity_absolutelyContinuous _ _).ae_le (ae_restrict_mem measurableSet_Ioi)

theorem density_int (hr : 0 < r) (F : ℝ → ℝ) :
    (∫ z, F z ∂expMeasure r) = ∫ z in Ioi (0 : ℝ), r * Real.exp (-r * z) * F z := by
  rw [density, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  exact setIntegral_congr_fun measurableSet_Ioi fun z _ => by
    rw [ENNReal.toReal_ofReal (by positivity), smul_eq_mul]

theorem mgf (hr : 0 < r) (hq : q < r) :
    (∫ z, Real.exp (q*z) ∂expMeasure r) = r / (r - q) := by
  rw [density_int hr]
  simp_rw [mul_assoc, ← Real.exp_add, ← add_mul]
  rw [integral_const_mul, integral_exp_mul_Ioi (by linarith : -r + q < 0)]
  simp only [mul_zero, Real.exp_zero]
  rw [show -r + q = -(r - q) by ring, neg_div_neg_eq, ← mul_div_assoc, mul_one]

theorem density_le (hr : 0 < r) : expMeasure r ≤ ENNReal.ofReal r • volume := by
  refine Measure.le_iff.mpr fun s hs => ?_
  rw [density, withDensity_apply _ hs, Measure.restrict_restrict hs, smul_apply,
    smul_eq_mul]
  refine le_trans (setLIntegral_mono (g := fun _ => ENNReal.ofReal r) measurable_const ?_) ?_
  · exact fun z hz => ENNReal.ofReal_le_ofReal (mul_le_of_le_one_right hr.le
      (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le)
        (le_of_lt hz.2))))
  · rw [setLIntegral_const]
    exact mul_le_mul_right (measure_mono inter_subset_left) _

@[expose] def cut (H : ℝ) (G : ℝ → ℝ) (y : ℝ) := if y ≤ H then G y else 0

/-- The translated holding law has bounded density, so the next value need only be L¹. -/
theorem jump_integrable (hr : 0 < r) (hG : IntegrableOn G (Icc 0 H))
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ᵐ y ∂ν, 0 ≤ y) :
    Integrable (fun p : ℝ × ℝ => cut H G (p.1 + p.2)) (ν.prod (expMeasure r)) := by
  have mp : MeasurePreserving (fun p : ℝ × ℝ => p.1 + p.2) (ν.prod volume) volume :=
    measurePreserving_snd.comp (measurePreserving_prod_add ν volume)
  have h := (mp.integrable_comp_of_integrable
    (hG.integrable_indicator measurableSet_Icc)).smul_measure
      (c := ENNReal.ofReal r) ENNReal.ofReal_ne_top
  rw [← Measure.prod_smul_right] at h
  have := isProbabilityMeasure_expMeasure hr
  apply (h.mono_measure (Measure.prod_mono le_rfl (density_le hr))).congr
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hν,
    measurePreserving_snd.quasiMeasurePreserving.ae (hold_pos r)] with p hp hq
  simp [Function.comp, Set.indicator, cut, add_nonneg hp hq.le]

theorem jump_int (hr : 0 < r) (hy : y ≤ H) (G : ℝ → ℝ) :
    (∫ z, cut H G (y + z) ∂expMeasure r) =
    ∫ u in y..H, r * K r y u * G u := by
  rw [density_int hr]
  have e : (fun z => r * Real.exp (-r*z) * cut H G (y+z)) =
      (Iic (H-y)).indicator (fun z => r * K r y (y+z) * G (y+z)) := by
    ext z
    simp [Set.indicator, cut, K, le_sub_iff_add_le', mul_ite]
  rw [e, setIntegral_indicator measurableSet_Iic, Ioi_inter_Iic,
    ← intervalIntegral.integral_of_le (sub_nonneg.mpr hy),
    intervalIntegral.integral_comp_add_left (fun u => r * K r y u * G u),
    add_zero, add_sub_cancel]

theorem stay_int (hr : 0 < r) (hy : y ≤ H) (x : ℝ) :
    (∫ z, if H < y + z then x else 0 ∂expMeasure r) = K r y H * x := by
  have := isProbabilityMeasure_expMeasure hr
  have e : (fun z => if H < y + z then x else 0) =
      (Iic (H-y))ᶜ.indicator (fun _ => x) := by
    ext z
    simp [Set.indicator, sub_lt_iff_lt_add']
  rw [e, integral_indicator measurableSet_Iic.compl, setIntegral_const, smul_eq_mul,
    measureReal_compl measurableSet_Iic, ← cdf_eq_real, cdf_expMeasure_eq hr,
    ite_eq_left (sub_nonneg.mpr hy)]
  simp [K]

theorem dK (r y u : ℝ) : HasDerivAt (K r y) (- (r * K r y u)) u := by
  convert (((hasDerivAt_id' u).sub_const y).const_mul (-r)).exp using 1
  · rfl
  · simp [K, mul_comm]

/-- Integrate the primitive of the source against the holding law by parts. -/
theorem source_int (hr : 0 < r) (hy : y ≤ H) (hR : IntervalIntegrable R volume y H) :
    (∫ z, (∫ u in y..min (y+z) H, R u) ∂expMeasure r) =
    ∫ u in y..H, K r y u * R u := by
  let F (v : ℝ) := ∫ u in y..v, R u
  have hF : AbsolutelyContinuousOnInterval F y H :=
    hR.absolutelyContinuousOnInterval_intervalIntegral (by simp)
  have hK : AbsolutelyContinuousOnInterval (K r y) y H :=
    ContDiffOn.absolutelyContinuousOnInterval (by unfold K; fun_prop)
  have hJ : Integrable (fun z => cut H F (y + z)) (expMeasure r) := by
    have hc : ContinuousOn F (Icc y H) := by
      simpa only [uIcc_of_le hy] using hF.continuousOn
    have h := (measurePreserving_add_left volume y).integrable_comp_of_integrable
      (hc.integrableOn_Icc.integrable_indicator measurableSet_Icc)
    apply ((h.smul_measure ENNReal.ofReal_ne_top).mono_measure (density_le hr)).congr
    filter_upwards [hold_pos r] with z hz
    simp [Function.comp, cut, Set.indicator, hz.le]
  have := isProbabilityMeasure_expMeasure hr
  have hT : Integrable (fun z => if H < y + z then F H else 0) (expMeasure r) :=
    (integrable_const (F H)).indicator (s := {z : ℝ | H < y + z})
      (measurableSet_lt measurable_const (by fun_prop))
  have e : (fun z => ∫ u in y..min (y+z) H, R u) =
      fun z => cut H F (y+z) + if H < y+z then F H else 0 := by
    ext z
    rcases le_or_gt (y+z) H with h | h
    · simp [cut, F, h, h.not_gt]
    · simp [cut, F, min_eq_right h.le, h, h.not_ge]
  have he : (∫ u in y..H, K r y u * R u) =
      ∫ u in y..H, K r y u * deriv F u := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hR.ae_hasDerivAt_integral] with u hu hm
    rw [show deriv F u = R u from (hu (uIoc_subset_uIcc hm) y (by simp)).deriv]
  rw [e, integral_add hJ hT, jump_int hr hy, stay_int hr hy, he,
    hK.integral_mul_deriv_eq_deriv_mul hF]
  simp_rw [show ∀ u, deriv (K r y) u = -(r * K r y u) from fun u => (dK r y u).deriv,
    neg_mul, intervalIntegral.integral_neg, show F y = 0 by simp [F]]
  ring

/-- The normalized equation in elapsed time. -/
@[expose] def Flow (r H : ℝ) (X G R : ℝ → ℝ) : Prop :=
  ContinuousOn X (Icc 0 H) ∧ IntervalIntegrable G volume 0 H ∧
  IntervalIntegrable R volume 0 H ∧
  ∀ u ∈ Ioo 0 H, HasDerivAt X (r * X u - r * G u - R u) u

theorem subint (h : y ∈ Icc 0 H) (hG : IntervalIntegrable G volume 0 H) :
    IntervalIntegrable G volume y H :=
  hG.mono_set (by
    rw [uIcc_of_le h.2, uIcc_of_le (h.1.trans h.2)]
    exact Icc_subset_Icc_left h.1)

theorem Flow.solution (h : Flow r H X G R) (hy : y ∈ Icc 0 H) :
    X y = (∫ u in y..H, r * K r y u * G u) + K r y H * X H +
      ∫ u in y..H, K r y u * R u := by
  have hj := (subint hy h.2.1).continuousOn_mul
    (show ContinuousOn (fun u => r * K r y u) (uIcc y H) by unfold K; fun_prop)
  have hs := (subint hy h.2.2.1).continuousOn_mul
    (show ContinuousOn (K r y) (uIcc y H) by unfold K; fun_prop)
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le
    (f := fun u => K r y u * X u) hy.2
    ((show ContinuousOn (K r y) (Icc y H) by unfold K; fun_prop).mul
      (h.1.mono (Icc_subset_Icc_left hy.1))) (fun u hu => by
        convert (dK r y u).mul (h.2.2.2 u ⟨hy.1.trans_lt hu.1, hu.2⟩) using 1
        simp only [Pi.neg_apply]
        ring) (hj.neg.sub hs)
  rw [intervalIntegral.integral_sub hj.neg hs] at he
  simp only [Pi.neg_apply, intervalIntegral.integral_neg,
    show K r y y = 1 by simp [K]] at he
  linarith

/-- Compare the integral formula to the constant solution with constant inputs. -/
theorem Flow.bound (h : Flow r H X G R) (hr : 0 < r) {C D : ℝ}
    (ht : |X H| ≤ C + D/r) (hg : ∀ u ∈ Icc 0 H, |G u| ≤ C)
    (hs : ∀ᵐ u ∂volume.restrict (Icc 0 H), |R u| ≤ D) (hy : y ∈ Icc 0 H) :
    |X y| ≤ C + D/r := by
  have hc : Flow r H (fun _ => C + D/r) (fun _ => C) (fun _ => D) := by
    refine ⟨continuousOn_const, intervalIntegrable_const, intervalIntegrable_const, fun u _ => ?_⟩
    rw [show r * (C + D/r) - r*C - D = 0 by field_simp; ring]
    exact hasDerivAt_const _ _
  have hk : Continuous (K r y) := by unfold K; fun_prop
  have hj : Continuous (fun u => r * K r y u) := continuous_const.mul hk
  have hp (u) : 0 ≤ K r y u := (Real.exp_pos _).le
  rw [h.solution hy]
  refine le_trans (abs_add_le _ _) (le_trans (add_le_add_left (abs_add_le _ _) _)
    (le_trans ?_ (hc.solution hy).ge))
  refine add_le_add (add_le_add ?_ ?_) ?_
  · refine (intervalIntegral.abs_integral_le_integral_abs hy.2).trans
      (intervalIntegral.integral_mono_on hy.2
        ((subint hy h.2.1).continuousOn_mul hj.continuousOn).abs
        ((hj.mul continuous_const).intervalIntegrable _ _) fun u hu => ?_)
    rw [abs_mul, abs_of_nonneg (mul_nonneg hr.le (hp u))]
    exact mul_le_mul_of_nonneg_left (hg u ⟨hy.1.trans hu.1, hu.2⟩) (mul_nonneg hr.le (hp u))
  · rw [abs_mul, abs_of_nonneg (hp H)]
    exact mul_le_mul_of_nonneg_left ht (hp H)
  · refine (intervalIntegral.abs_integral_le_integral_abs hy.2).trans
      (intervalIntegral.integral_mono_ae_restrict hy.2
        ((subint hy h.2.2.1).continuousOn_mul hk.continuousOn).abs
        ((hk.mul continuous_const).intervalIntegrable _ _) ?_)
    filter_upwards [ae_mono (Measure.restrict_mono (Icc_subset_Icc_left hy.1) le_rfl) hs] with u hu
    rw [abs_mul, abs_of_nonneg (hp u)]
    exact mul_le_mul_of_nonneg_left hu (hp u)

def stay (H x y v : ℝ) := if y ≤ H ∧ H < v then x else 0

def earn (H : ℝ) (R : ℝ → ℝ) (y v : ℝ) :=
  if y ≤ H then ∫ u in y..min v H, R u else 0

theorem earn_integrable (hr : 0 < r) (hH : 0 ≤ H) (hR : IntervalIntegrable R volume 0 H)
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (hν : ∀ᵐ y ∂ν, 0 ≤ y) :
    Integrable (fun p : ℝ × ℝ => earn H R p.1 (p.1+p.2)) (ν.prod (expMeasure r)) := by
  have := isProbabilityMeasure_expMeasure hr
  let F (v : ℝ) := ∫ u in (0:ℝ)..v, R u
  have hc : ContinuousOn F (Icc 0 H) := by
    rw [← uIcc_of_le hH]
    exact (hR.absolutelyContinuousOnInterval_intervalIntegral (by simp)).continuousOn
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hi (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
      Integrable (fun p => F (max 0 (min (f p) H))) (ν.prod (expMeasure r)) := by
    have hm (p) : max 0 (min (f p) H) ∈ Icc 0 H :=
      ⟨le_max_left _ _, max_le hH (min_le_right _ _)⟩
    exact (integrable_const C).mono'
      (hc.comp_continuous (continuous_const.max (hf.min continuous_const)) hm).aestronglyMeasurable
      (ae_of_all _ fun p => hC _ (hm p))
  apply (((hi (fun p => p.1+p.2) (by fun_prop)).sub (hi _ continuous_fst)).indicator
    (s := {p | p.1 ≤ H}) (measurableSet_le (f := Prod.fst) measurable_fst measurable_const)).congr
  filter_upwards [measurePreserving_fst.quasiMeasurePreserving.ae hν,
    measurePreserving_snd.quasiMeasurePreserving.ae (hold_pos r)] with p hp hq
  by_cases h : p.1 ≤ H
  · have hv := le_min (le_add_of_nonneg_right hq.le : p.1 ≤ p.1 + p.2) h
    simp only [Set.indicator, mem_ofPred, Pi.sub_apply, earn, h, ite_true, min_eq_left h,
      max_eq_right hp, max_eq_right (hp.trans hv), F, sub_eq_iff_eq_add']
    symm
    apply intervalIntegral.integral_add_adjacent_intervals
    · apply hR.mono_set
      rw [uIcc_of_le hp, uIcc_of_le hH]
      exact Icc_subset_Icc_right h
    · apply hR.mono_set
      rw [uIcc_of_le hv, uIcc_of_le hH]
      exact Icc_subset_Icc hp (min_le_right _ _)
  · simp [Set.indicator, earn, h]

theorem Flow.single (h : Flow r H X G R) (hr : 0 < r) (hy : 0 ≤ y) :
    cut H X y = (∫ z, cut H G (y+z) ∂expMeasure r) +
      (∫ z, stay H (X H) y (y+z) ∂expMeasure r) +
      (∫ z, earn H R y (y+z) ∂expMeasure r) := by
  by_cases hv : y ≤ H
  · simp only [stay, earn, hv, true_and, ite_true, stay_int hr hv,
      jump_int hr hv, source_int hr hv (subint ⟨hy,hv⟩ h.2.2.1)]
    exact (ite_eq_left hv).trans (h.solution ⟨hy,hv⟩)
  · have hj : (∫ z, cut H G (y+z) ∂expMeasure r) = 0 := by
      rw [← integral_zero ℝ ℝ (μ := expMeasure r)]
      apply integral_congr_ae
      filter_upwards [hold_pos r] with z hz
      simp [cut, show ¬y+z ≤ H by linarith]
    rw [hj]
    simp [stay, earn, hv, cut]

variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [IsProbabilityMeasure μ] in
theorem pull {A : Type} [MeasurableSpace A] {ν : Measure A} {f : Ω → A}
    (hf : MeasurePreserving f μ ν) {F : A → ℝ} (hi : Integrable F ν) :
    (∫ z, F (f z) ∂μ) = ∫ a, F a ∂ν := by
  rw [← hf.map_eq] at hi ⊢
  exact (integral_map hf.measurable.aemeasurable hi.aestronglyMeasurable).symm

/-- Average the single jump identity over the arrival time and the fresh holding time. -/
theorem Flow.average (h : Flow r H X G R) (hr : 0 < r) (hH : 0 ≤ H)
    {Y Z : Ω → ℝ} (hm : Measurable Y) (hy : ∀ᵐ z ∂μ, 0 ≤ Y z)
    (hp : MeasurePreserving (fun z => (Y z, Z z)) μ ((μ.map Y).prod (expMeasure r))) :
    Integrable (fun z => stay H (X H) (Y z) (Y z + Z z)) μ ∧
    Integrable (fun z => earn H R (Y z) (Y z + Z z)) μ ∧
    (∫ z, cut H X (Y z) ∂μ) =
      (∫ z, cut H G (Y z + Z z) ∂μ) +
      (∫ z, stay H (X H) (Y z) (Y z + Z z) ∂μ) +
      (∫ z, earn H R (Y z) (Y z + Z z) ∂μ) := by
  have := isProbabilityMeasure_expMeasure hr
  have := (Measure.isProbabilityMeasure_map_iff (μ := μ) hm.aemeasurable).mpr inferInstance
  have hn : ∀ᵐ y ∂μ.map Y, 0 ≤ y :=
    (ae_map_iff hm.aemeasurable measurableSet_Ici).mpr hy
  have hj := jump_integrable hr
    ((intervalIntegrable_iff_integrableOn_Icc_of_le hH).mp h.2.1) _ hn
  have hs := earn_integrable hr hH h.2.2.1 _ hn
  have ht : Integrable (fun p : ℝ × ℝ => stay H (X H) p.1 (p.1+p.2))
      ((μ.map Y).prod (expMeasure r)) := by
    apply ((integrable_const (X H)).indicator
      (show MeasurableSet {p : ℝ × ℝ | p.1 ≤ H ∧ H < p.1+p.2} from
      (measurableSet_le (f := Prod.fst) measurable_fst measurable_const).inter
        (measurableSet_lt measurable_const (measurable_fst.add measurable_snd)))).congr
    exact ae_of_all _ fun p => by simp [Set.indicator, stay]
  have hi : Integrable (cut H X) (μ.map Y) := by
    apply ((hj.integral_prod_left.add ht.integral_prod_left).add hs.integral_prod_left).congr
    exact hn.mono fun _ hu => (h.single hr hu).symm
  refine ⟨hp.integrable_comp_of_integrable ht, hp.integrable_comp_of_integrable hs, ?_⟩
  have hd : MeasurePreserving Y μ (μ.map Y) := ⟨hm,rfl⟩
  rw [pull hd hi, pull hp hj, pull hp ht, pull hp hs,
    integral_prod _ hj, integral_prod _ ht, integral_prod _ hs,
    ← integral_add hj.integral_prod_left ht.integral_prod_left]
  erw [← integral_add (hj.integral_prod_left.add ht.integral_prod_left) hs.integral_prod_left]
  exact integral_congr_ae (hn.mono fun _ hu => h.single hr hu)

variable {n N : ℕ} {a : ℝ}
abbrev Tick (n N : ℕ) := ↥(Finset.Ico n N)
@[expose] def time (z : Tick n N → ℝ) (l : ℕ) :=
  ∑ k : Tick n N, if k.val < l then z k else 0
@[expose] def clocks (n N : ℕ) (a : ℝ) := Measure.pi (fun k : Tick n N => expMeasure ((k : ℝ)+a))

theorem start (z : Tick n N → ℝ) : time z n = 0 :=
  Finset.sum_eq_zero fun k _ => ite_eq_right (not_lt.mpr (Finset.mem_Ico.mp k.property).1)

theorem tick (k : Tick n N) (z : Tick n N → ℝ) :
    time z (k.val+1) = time z k + z k := by
  unfold time
  have he (l : Tick n N) :
      (if l.val < k.val+1 then z l else 0) =
      (if l.val < k.val then z l else 0) + (if l = k then z l else 0) := by
    rcases lt_trichotomy l.val k.val with h|h|h
    · simp [h, Nat.lt_succ_of_lt h, show l ≠ k by exact fun e => h.ne (congrArg Subtype.val e)]
    · simp [Subtype.ext h]
    · simp [not_lt.mpr h.le, show ¬l ≤ k from not_le.mpr h, show l ≠ k by
        exact fun e => h.ne (congrArg Subtype.val e.symm)]
  simp_rw [he, Finset.sum_add_distrib]
  simp

theorem time_sum (l : ℕ) :
    (fun z : Tick n N → ℝ => time z l) =
    ∑ k ∈ Finset.univ.filter (fun k : Tick n N => k.val < l),
      (fun z : Tick n N → ℝ => z k) := by
  ext z
  simp [time, Finset.sum_apply, Finset.sum_filter]

theorem time_meas (l : ℕ) : Measurable (fun z : Tick n N → ℝ => time z l) := by
  rw [time_sum]
  fun_prop

variable (ha : ∀ k : Tick n N, 0 < (k : ℝ) + a)
include ha

theorem clocks_prob : IsProbabilityMeasure (clocks n N a) := by
  have : ∀ k : Tick n N, IsProbabilityMeasure (expMeasure ((k : ℝ)+a)) :=
    fun k => isProbabilityMeasure_expMeasure (ha k)
  unfold clocks
  infer_instance

theorem time_nonneg (l : ℕ) : ∀ᵐ z ∂clocks n N a, 0 ≤ time z l := by
  have : ∀ k : Tick n N, IsProbabilityMeasure (expMeasure ((k : ℝ)+a)) :=
    fun k => isProbabilityMeasure_expMeasure (ha k)
  have hp : ∀ᵐ z ∂clocks n N a, ∀ k, 0 < z k :=
    ae_all_iff.mpr fun k => (measurePreserving_eval
      (fun i : Tick n N => expMeasure ((i : ℝ)+a)) k).quasiMeasurePreserving.ae (hold_pos _)
  filter_upwards [hp] with z hz
  exact Finset.sum_nonneg fun k _ => ite_nonneg (hz k).le le_rfl

/-- The clock at the current rank is independent of the sum of earlier clocks. -/
theorem joint (k : Tick n N) : MeasurePreserving (fun z => (time z k, z k))
    (clocks n N a) (((clocks n N a).map (fun z => time z k)).prod (expMeasure ((k : ℝ)+a))) := by
  let m := fun i : Tick n N => expMeasure ((i : ℝ)+a)
  have : ∀ i, IsProbabilityMeasure (m i) := fun i => isProbabilityMeasure_expMeasure (ha i)
  have hi : iIndepFun (fun i (z : Tick n N → ℝ) => z i) (Measure.pi m) :=
    iIndepFun_pi (X := fun _ => id) (fun _ => aemeasurable_id)
  have he : IndepFun (fun z => time z k) (fun z => z k) (Measure.pi m) := by
    rw [time_sum]
    exact hi.indepFun_finsetSum_of_notMem measurable_pi_apply (by simp)
  refine ⟨(time_meas k).prodMk (measurable_pi_apply k), ?_⟩
  exact (he.map_prod_eq_prod_map_map (time_meas k).aemeasurable
    (measurable_pi_apply k).aemeasurable).trans
      (congrArg _ (measurePreserving_eval m k).map_eq)

theorem next_integrable (k : Tick n N) (hG : IntegrableOn G (Icc 0 H)) :
    Integrable (fun z => cut H G (time z (k.val+1))) (clocks n N a) := by
  have := clocks_prob ha
  have := (Measure.isProbabilityMeasure_map_iff (μ := clocks n N a)
    (time_meas k).aemeasurable).mpr inferInstance
  have hn : ∀ᵐ y ∂(clocks n N a).map (fun z => time z k), 0 ≤ y :=
    (ae_map_iff (time_meas k).aemeasurable measurableSet_Ici).mpr (time_nonneg ha k)
  simp_rw [tick k]
  exact (joint ha k).integrable_comp_of_integrable (jump_integrable (ha k) hG _ hn)

theorem clock_mgf (hq : q < (n : ℝ) + a) :
    Integrable (fun z => Real.exp (q * time z N)) (clocks n N a) ∧
    (∫ z, Real.exp (q * time z N) ∂clocks n N a) =
    ∏ l ∈ Finset.Ico n N, ((l : ℝ) + a) / ((l : ℝ) + a - q) := by
  have : ∀ k : Tick n N, IsProbabilityMeasure (expMeasure ((k : ℝ)+a)) :=
    fun k => isProbabilityMeasure_expMeasure (ha k)
  have hl (k : Tick n N) : q < (k : ℝ) + a :=
    hq.trans_le (add_le_add_left (by exact_mod_cast (Finset.mem_Ico.mp k.property).1) _)
  have e (z : Tick n N → ℝ) : Real.exp (q * time z N) =
      ∏ k : Tick n N, Real.exp (q * z k) := by
    unfold time
    simp_rw [fun k : Tick n N => ite_eq_left (e := (0:ℝ)) (t := z k)
      (Finset.mem_Ico.mp k.property).2, Finset.mul_sum, Real.exp_sum]
  have he : (∫ z, Real.exp (q * time z N) ∂clocks n N a) =
      ∏ k : Tick n N, ((k : ℝ) + a) / ((k : ℝ) + a - q) := by
    unfold clocks
    simp_rw [e]
    rw [integral_fintype_prod_eq_prod (fun (_ : Tick n N) x => Real.exp (q*x))]
    exact Finset.prod_congr rfl fun k _ => mgf (ha k) (hl k)
  refine ⟨Integrable.of_integral_ne_zero ?_, he.trans
    (Finset.prod_attach (Finset.Ico n N) (fun l => ((l : ℝ)+a)/((l : ℝ)+a-q)))⟩
  rw [he]
  exact (Finset.prod_pos fun k _ => div_pos (ha k) (sub_pos.mpr (hl k))).ne'

omit ha
variable {d : ℕ → ℕ}
abbrev Route (d : ℕ → ℕ) (n N : ℕ) := (l : ↥(Finset.Icc n N)) → Fin (d l)

@[expose] def first (hn : n ≤ N) (j : Route d n N) := j ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, hn⟩⟩
@[expose] def last (hn : n ≤ N) (j : Route d n N) := j ⟨N, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩
def tail (j : Route d n N) : Route d (n+1) N := fun l =>
  j ⟨l, Finset.mem_Icc.mpr ⟨le_trans (Nat.le_succ _) (Finset.mem_Icc.mp l.property).1,
    (Finset.mem_Icc.mp l.property).2⟩⟩

def cons (i : Fin (d n)) (j : Route d (n+1) N) : Route d n N := fun l =>
  if h : l.val = n then h.symm ▸ i else j ⟨l, Finset.mem_Icc.mpr
    ⟨lt_of_le_of_ne (Finset.mem_Icc.mp l.property).1 (Ne.symm h),
      (Finset.mem_Icc.mp l.property).2⟩⟩

theorem head_cons (hn : n ≤ N) (i : Fin (d n)) (j : Route d (n+1) N) :
    first hn (cons i j) = i := by simp [first,cons]

theorem tail_cons (i : Fin (d n)) (j : Route d (n+1) N) :
    tail (cons i j) = j := by
  ext l
  have h := (Finset.mem_Icc.mp l.property).1
  simp [tail, cons, show l.val ≠ n by omega]

def splitRoute (d : ℕ → ℕ) (hn : n ≤ N) :
    (Fin (d n) × Route d (n+1) N) ≃ Route d n N where
  toFun v := cons v.1 v.2
  invFun j := (first hn j, tail j)
  left_inv v := by simp [head_cons,tail_cons]
  right_inv j := by
    funext ⟨l, hl⟩
    by_cases h : l = n
    · subst l
      simp [cons,first]
    · simp [cons,tail,h]

def dropEq (ht : n < N) : Option (Tick (n+1) N) ≃ Tick n N where
  toFun
    | none => ⟨n, Finset.mem_Ico.mpr ⟨le_rfl, ht⟩⟩
    | some i => ⟨i, Finset.mem_Ico.mpr
        ⟨le_trans (Nat.le_succ _) (Finset.mem_Ico.mp i.property).1, (Finset.mem_Ico.mp i.property).2⟩⟩
  invFun i := if h : i.val = n then none else some ⟨i, Finset.mem_Ico.mpr
    ⟨lt_of_le_of_ne (Finset.mem_Ico.mp i.property).1 (Ne.symm h), (Finset.mem_Ico.mp i.property).2⟩⟩
  left_inv := by
    rintro (_|i)
    · simp
    · have := (Finset.mem_Ico.mp i.property).1
      simp [show i.val ≠ n by omega]
  right_inv := by
    rintro ⟨l,hl⟩
    by_cases h : l = n <;> simp [h]

variable (p : (l : ℕ) → Fin (d l) → Fin (d (l + 1)) → ℝ)
    (V U : (l : ℕ) → Fin (d l) → ℝ)

@[expose] def mass (j : Route d n N) : ℝ :=
  ∏ l : Tick n N,
    p l (j ⟨l, Finset.mem_Icc.mpr
      ⟨(Finset.mem_Ico.mp l.property).1, (Finset.mem_Ico.mp l.property).2.le⟩⟩)
      (j ⟨l+1, Finset.mem_Icc.mpr
        ⟨(Finset.mem_Ico.mp l.property).1.trans (Nat.le_succ _), (Finset.mem_Ico.mp l.property).2⟩⟩)

theorem mass_split (ht : n < N) (j : Route d n N) :
    mass p j = p n (first ht.le j) (first ht (tail j)) * mass p (tail j) := by
  unfold mass
  rw [← (dropEq ht).prod_comp, Fintype.prod_option]
  rfl

def reward (j : Route d n N) : ℝ := ∑ l : ↥(Finset.Icc n N), U l (j l)

theorem reward_split (hn : n ≤ N) (j : Route d n N) :
    reward U j = U n (first hn j) + reward U (tail j) := by
  unfold reward
  erw [← (dropEq (show n < N+1 from Nat.lt_succ_of_le hn)).sum_comp, Fintype.sum_option]
  rfl

/-- Expand the finite recursion into a sum over routes, carrying prior rewards in c. -/
theorem walk (hn : n ≤ N)
    (hp : ∀ l ∈ Finset.Ico n N, ∀ i, ∑ j, p l i j = 1)
    (hv : ∀ l ∈ Finset.Ico n N, ∀ i, V l i = (∑ j, p l i j * V (l+1) j) + U l i)
    (ht : ∀ i, V N i = U N i) (i : Fin (d n)) (c : ℝ) :
    V n i + c = ∑ j : Route d n N,
      (if first hn j = i then mass p j else 0) * (reward U j + c) := by
  induction hn using Nat.decreasingInduction generalizing c with
  | self =>
    have : IsEmpty (↥(Finset.Icc (N+1) N)) := ⟨fun l => by
      obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp l.property
      omega⟩
    have : IsEmpty (Tick N N) := ⟨fun l => by
      obtain ⟨h1,h2⟩ := Finset.mem_Ico.mp l.property
      omega⟩
    rw [← (splitRoute d (le_refl N)).sum_comp, Fintype.sum_prod_type, ht]
    simp [show ∀ v, splitRoute d (le_refl N) v = cons v.1 v.2 from fun _ => rfl,
      reward_split U (le_refl N), head_cons, tail_cons, mass, ite_mul]
    simp [reward]
  | of_succ k hk ih =>
    have hsub : Finset.Ico (k+1) N ⊆ Finset.Ico k N :=
      Finset.Ico_subset_Ico (Nat.le_succ k) le_rfl
    have hm := Finset.mem_Ico.mpr ⟨le_refl k,hk⟩
    have hrec (a : Fin (d (k+1))) := ih (fun l hl => hp l (hsub hl))
      (fun l hl => hv l (hsub hl)) a (U k i + c)
    rw [hv k hm, add_assoc, ← one_mul (U k i+c), ← hp k hm i, Finset.sum_mul,
      ← Finset.sum_add_distrib]
    simp_rw [← mul_add, hrec, Finset.mul_sum]
    rw [Finset.sum_comm, ← (splitRoute d hk.le).sum_comp, Fintype.sum_prod_type]
    simp only [show ∀ v, splitRoute d hk.le v = cons v.1 v.2 from fun _ => rfl,
      mass_split p hk, reward_split U hk.le, head_cons, tail_cons, ite_mul, mul_ite,
      zero_mul, mul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
      Finset.sum_ite_eq', Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    apply Finset.sum_congr rfl
    intro j _
    ring

variable (F T : (l : ℕ) → Fin (d l) → ℝ → ℝ)

@[expose] def mix (l : ℕ) (i : Fin (d l)) (u : ℝ) := ∑ j, p l i j * F (l+1) j u

def valAt (n N : ℕ) (a H : ℝ) (l : ℕ) (i : Fin (d l)) :=
  ∫ z, cut H (F l i) (time z l) ∂clocks n N a

@[expose] def initAt (N : ℕ) (H : ℝ) (l : ℕ) (i : Fin (d l)) (z : Tick n N → ℝ) :=
  if l < N ∧ time z l ≤ H ∧ H < time z (l+1) then F l i H else 0

@[expose] def srcAt (N : ℕ) (H : ℝ) (l : ℕ) (i : Fin (d l)) (z : Tick n N → ℝ) :=
  if l < N ∧ time z l ≤ H then ∫ u in time z l..min (time z (l+1)) H, T l i u else 0

variable (hH : 0 ≤ H)
    (hi : ∀ l ∈ Finset.Icc n N, ∀ i, IntegrableOn (F l i) (Icc 0 H))
    (hfl : ∀ l ∈ Finset.Ico n N, ∀ i, Flow ((l : ℝ)+a) H (F l i) (mix p F l i) (T l i))

include ha hH hi hfl in
theorem advance (l : ℕ) (hl : l ∈ Finset.Ico n N) (i : Fin (d l)) :
    Integrable (initAt F N H l i) (clocks n N a) ∧
    Integrable (srcAt T N H l i) (clocks n N a) ∧
    valAt F n N a H l i = (∑ j, p l i j * valAt F n N a H (l+1) j) +
      (∫ z, initAt F N H l i z ∂clocks n N a) + (∫ z, srcAt T N H l i z ∂clocks n N a) := by
  have := clocks_prob ha
  let k : Tick n N := ⟨l,hl⟩
  have hk (z : Tick n N → ℝ) : time z l + z k = time z (l+1) := (tick k z).symm
  have he := (hfl l hl i).average (ha k) hH (time_meas l) (time_nonneg ha l) (joint ha k)
  have hl' := (Finset.mem_Ico.mp hl).2
  have hm : l+1 ∈ Finset.Icc n N := Finset.mem_Icc.mpr
    ⟨(Finset.mem_Ico.mp hl).1.trans (Nat.le_succ _), hl'⟩
  have hj : (∫ z, cut H (mix p F l i) (time z (l+1)) ∂clocks n N a) =
      ∑ j, p l i j * valAt F n N a H (l+1) j := by
    have e (y) : cut H (mix p F l i) y = ∑ j, p l i j * cut H (F (l+1) j) y := by
      by_cases hy : y ≤ H <;> simp [cut, mix, hy]
    simp_rw [e]
    rw [integral_finsetSum _ (fun j _ =>
      (next_integrable ha k (hi _ hm j)).const_mul (p l i j))]
    simp only [integral_const_mul, valAt, k]
  rw [← hj]
  simp only [hk, stay, earn] at he
  unfold initAt srcAt
  simpa only [hl', true_and, valAt] using he

include ha hi in
theorem end_integrable (hn : n ≤ N) (i : Fin (d N)) :
    Integrable (fun z => cut H (F N i) (time z N)) (clocks n N a) := by
  have := clocks_prob ha
  rcases hn.eq_or_lt with rfl | h
  · simp_rw [start]
    exact integrable_const _
  · have hm : N-1 ∈ Finset.Ico n N := Finset.mem_Ico.mpr (by omega)
    have he := next_integrable ha ⟨N-1,hm⟩ (hi N (Finset.mem_Icc.mpr ⟨hn,le_rfl⟩) i)
    simpa only [show (⟨N-1,hm⟩ : Tick n N).val + 1 = N by dsimp; omega] using he

@[expose] def wt (hn : n ≤ N) (i : Fin (d n)) (j : Route d n N) :=
  if first hn j = i then mass p j else 0

include ha hH hi hfl in
/-- Integrate at each rank and sum the resulting recursion over the embedded paths. -/
theorem represent (hn : n ≤ N) (hp : ∀ l ∈ Finset.Ico n N, ∀ i, ∑ j, p l i j = 1)
    (i : Fin (d n)) :
    let B := fun (j : Route d n N) (z : Tick n N → ℝ) => cut H (F N (last hn j)) (time z N)
    let A := fun (j : Route d n N) (z : Tick n N → ℝ) =>
      ∑ l : ↥(Finset.Icc n N), initAt F N H l (j l) z
    let S := fun (j : Route d n N) (z : Tick n N → ℝ) =>
      ∑ l : ↥(Finset.Icc n N), srcAt T N H l (j l) z
    (∀ j, Integrable (B j) (clocks n N a) ∧ Integrable (A j) (clocks n N a) ∧
      Integrable (S j) (clocks n N a)) ∧
    F n i 0 =
      (∑ j, wt p hn i j * ∫ z, B j z ∂clocks n N a) +
      (∑ j, wt p hn i j * ∫ z, A j z ∂clocks n N a) +
      (∑ j, wt p hn i j * ∫ z, S j z ∂clocks n N a) := by
  intro B A S
  have := clocks_prob ha
  have hs (l : ↥(Finset.Icc n N)) (j : Fin (d l)) :
      Integrable (initAt F N H l j) (clocks n N a) ∧
      Integrable (srcAt T N H l j) (clocks n N a) := by
    obtain ⟨h1,h2⟩ := Finset.mem_Icc.mp l.property
    rcases h2.eq_or_lt with h|h
    · unfold initAt srcAt
      simp [h]
    · have he := advance ha p F T hH hi hfl l (Finset.mem_Ico.mpr ⟨h1,h⟩) j
      exact ⟨he.1,he.2.1⟩
  refine ⟨fun j => ⟨end_integrable ha F hi hn _, integrable_finsetSum _ fun l _ =>
    (hs l (j l)).1, integrable_finsetSum _ fun l _ => (hs l (j l)).2⟩, ?_⟩
  let V := valAt F n N a H
  let U (l : ℕ) (j : Fin (d l)) := (if l = N then V l j else 0) +
    (∫ z, initAt F N H l j z ∂clocks n N a) + (∫ z, srcAt T N H l j z ∂clocks n N a)
  have hv (l) (hl : l ∈ Finset.Ico n N) (j) :
      V l j = (∑ k, p l j k * V (l+1) k) + U l j := by
    have he := (advance ha p F T hH hi hfl l hl j).2.2
    simpa only [U, V, (Finset.mem_Ico.mp hl).2.ne, ite_false, zero_add, add_assoc] using he
  have ht (j) : V N j = U N j := by simp [U, initAt, srcAt]
  have hw := walk p V U hn hp hv ht i 0
  have he : V n i = F n i 0 := by simp [V,valAt,start,cut,hH]
  simp only [he, add_zero] at hw
  rw [hw, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hb : (∑ l : ↥(Finset.Icc n N), if l.val = N then V l (j l) else 0) =
      ∫ z, B j z ∂clocks n N a := by
    rw [Finset.sum_eq_single (⟨N, Finset.mem_Icc.mpr ⟨hn, le_rfl⟩⟩ : ↥(Finset.Icc n N))]
    · exact ite_eq_left rfl
    · exact fun l _ hl => ite_eq_right (fun h => hl (Subtype.ext h))
    · simp
  dsimp only [A,S]
  rw [integral_finsetSum _ (fun l _ => (hs l (j l)).1),
      integral_finsetSum _ (fun l _ => (hs l (j l)).2)]
  simp only [reward, U, Finset.sum_add_distrib, hb, wt, mul_add]

include ha hH hfl in
theorem uniform (hn : n ≤ N)
    (hp : ∀ l ∈ Finset.Ico n N, ∀ i, (∀ j, 0 ≤ p l i j) ∧ ∑ j, p l i j = 1)
    {B I : ℝ} {D : ℕ → ℝ} (hB : 0 ≤ B) (hI : 0 ≤ I)
    (hD : ∀ l ∈ Finset.Ico n N, 0 ≤ D l)
    (ht : ∀ i u, u ∈ Icc 0 H → |F N i u| ≤ B)
    (hf : ∀ l ∈ Finset.Ico n N, ∀ i, |F l i H| ≤ I)
    (hs : ∀ l ∈ Finset.Ico n N, ∀ i, ∀ᵐ u ∂volume.restrict (Icc 0 H), |T l i u| ≤ D l)
    (i : Fin (d n)) :
    |F n i 0| ≤ B + I + ∑ l ∈ Finset.Ico n N, D l / ((l : ℝ)+a) := by
  let C (k : ℕ) := B + I + ∑ l ∈ Finset.Ico k N, D l / ((l : ℝ)+a)
  have recBound (k : ℕ) (hk : k ≤ N) (hl : n ≤ k) (j : Fin (d k)) (y) (hy : y ∈ Icc 0 H) :
      |F k j y| ≤ C k := by
    induction hk using Nat.decreasingInduction generalizing y with
    | self =>
      simp only [C, Finset.Ico_self, Finset.sum_empty, add_zero]
      exact (ht j y hy).trans (le_add_of_nonneg_right hI)
    | of_succ k hk ih =>
      have hm := Finset.mem_Ico.mpr ⟨hl,hk⟩
      have he : C k = C (k+1) + D k / ((k : ℝ)+a) := by
        unfold C
        rw [Finset.sum_eq_sum_Ico_succ_bot hk]
        ring
      rw [he]
      apply (hfl k hm j).bound (ha ⟨k,hm⟩) _ _ (hs k hm j) hy
      · rw [← he]
        apply (hf k hm j).trans
        refine le_add_of_le_of_nonneg (le_add_of_nonneg_left hB) (Finset.sum_nonneg ?_)
        intro l hl'
        have hl'' := Finset.Ico_subset_Ico hl le_rfl hl'
        exact div_nonneg (hD l hl'') (ha ⟨l,hl''⟩).le
      · intro u hu
        have h := hp k hm j
        unfold mix
        refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
        calc
          _ ≤ ∑ m, p k j m * C (k+1) := Finset.sum_le_sum fun m _ => by
            rw [abs_mul, abs_of_nonneg (h.1 m)]
            exact mul_le_mul_of_nonneg_left (ih (hl.trans (Nat.le_succ _)) m u hu) (h.1 m)
          _ = _ := by rw [← Finset.sum_mul, h.2, one_mul]
  exact recBound n hn le_rfl i 0 ⟨le_rfl,hH⟩

end
end Auxiliary158
end Z6
