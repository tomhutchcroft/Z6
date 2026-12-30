module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9
import Z6.Bridge.Law
import Z6.Foundations.FlowVariables
import Z6.Bridge.Sharpness
import PercLib.Percolation.Bond.SubcriticalAnalyticity
import PercLib.Percolation.Bond.Intensity

/-!
# Coupling-halving block partition of the stopped interval

Conditional on `clock_stopped_scale_consequences`.
-/

public section

open Filter MeasureTheory UnitAddTorus
open Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology RealInnerProductSpace

namespace Z6

namespace Auxiliary735

private theorem chiReal_eq_cluster_integral {L : ℕ} {b : ℝ}
    (hb : ENNReal.ofReal b < criticalIntensity L) :
    chiReal L b = ∫ ω,
      ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ)
        ∂PercLib.Percolation.Bond.law
          (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal) := by
  rw [chiReal, Bridge.susceptibility_eq_chi]
  exact (PercLib.Percolation.Bond.integral_ncard_cluster_eq_toReal_chi _ _
    (by simpa only [← Bridge.susceptibility_eq_chi] using (susceptibility_lt_top hb).ne)).symm

private theorem analyticOnNhd_chiReal (L : ℕ) :
    AnalyticOnNhd ℝ (chiReal L)
      {b : ℝ | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L} := by
  let U : Set ℝ := {b | 0 < b ∧ ENNReal.ofReal b < criticalIntensity L}
  have hU : IsOpen U := isOpen_Ioi.inter
    (isOpen_lt ENNReal.continuous_ofReal continuous_const)
  have hAnalytic : AnalyticOnNhd ℝ
      (fun b : ℝ => ∫ ω,
        ((PercLib.Percolation.Bond.cluster ω (0 : Fin 6 → ℤ)).ncard : ℝ)
          ∂PercLib.Percolation.Bond.law
            (PercLib.Percolation.Bond.intensityProfile (Bridge.boxKernel L) b.toNNReal)) U := by
    have heq : U = {b : ℝ | 0 < b ∧
        (b.toNNReal : ℝ≥0∞) < PercLib.Percolation.Bond.rootCriticalIntensity
          (Bridge.boxKernel L) 0} := by
      ext b
      simp only [U, Set.mem_ofPred_eq, ← Bridge.criticalIntensity_eq_rootCriticalIntensity]
      rfl
    rw [heq]
    simpa only [pow_one] using
      (PercLib.Percolation.Bond.analyticOnNhd_integral_clusterCard_pow_of_transitive
        (Bridge.boxKernel L) (Bridge.boxKernel_transitive L)
        (Bridge.boxKernel_summable L) (0 : Fin 6 → ℤ) 1)
  exact hAnalytic.congr hU (fun b hb => (chiReal_eq_cluster_integral hb.2).symm)

private theorem time_mono {L : ℕ} {a b : ℝ} (hab : a ≤ b)
    (hb : ENNReal.ofReal b < criticalIntensity L) : flowTime L a ≤ flowTime L b := by
  have ha' : ENNReal.ofReal a < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hab).trans_lt hb
  apply Real.log_le_log (chiReal_pos ha')
  exact ENNReal.toReal_mono (susceptibility_lt_top (β := b.toNNReal) hb).ne
    (susceptibility_mono L (Real.toNNReal_le_toNNReal hab))

private theorem chi_contOn {L : ℕ} {a b : ℝ} (ha : 0 ≤ a)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (hG : ∀ x ∈ Icc a b, 0 < flowG L x) : ContinuousOn (chiReal L) (Icc a b) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    have hxc : ENNReal.ofReal 0 < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
    have hne : derivWithin (chiReal L) (Ici 0) 0 ≠ 0 := by
      intro h0
      have := hG 0 hx
      rw [flowG, h0] at this
      simp at this
    exact (differentiableWithinAt_of_derivWithin_ne_zero hne).continuousWithinAt.mono
      (fun y hy => ha.trans hy.1)
  · have hxpos : 0 < x := lt_of_le_of_ne (ha.trans hx.1) (Ne.symm hx0)
    have hxc : ENNReal.ofReal x < criticalIntensity L :=
      (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
    exact ((analyticOnNhd_chiReal L x ⟨hxpos, hxc⟩).continuousAt).continuousWithinAt

private theorem time_strict {L : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (hG : ∀ x ∈ Icc a b, 0 < flowG L x) : flowTime L a < flowTime L b := by
  have hcx : ∀ x ∈ Icc a b, ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have hcont : ContinuousOn (flowTime L) (Icc a b) :=
    (chi_contOn ha hb hG).log (fun x hx => (chiReal_pos (hcx x hx)).ne')
  have hmono : StrictMonoOn (flowTime L) (Icc a b) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc a b) hcont
    intro x hx
    rw [interior_Icc] at hx
    have hx0 : 0 < x := ha.trans_lt hx.1
    have h1 := derivWithin_flowTime (L := L) hx0.le (hcx x (Ioo_subset_Icc_self hx))
    rw [derivWithin_of_mem_nhds (Ici_mem_nhds hx0)] at h1
    rw [h1]
    exact mul_pos (hG x (Ioo_subset_Icc_self hx)) (chiReal_pos (hcx x (Ioo_subset_Icc_self hx)))
  exact hmono (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) hab

/-- Logarithmic version of the integral bound on a compact interval of the carrier. -/
private theorem analysis_log {L : ℕ} {a b : ℝ} (ha : 0 ≤ a) (hab : a < b)
    (hb : ENNReal.ofReal b < criticalIntensity L)
    (hdG : ∀ x ∈ Icc a b, DifferentiableAt ℝ (fun y => Real.log (flowG L y)) x)
    (hdl : ∀ x ∈ Icc a b, DifferentiableAt ℝ (flowLambda L) x)
    (hl : ∀ x ∈ Icc a b, 0 < flowLambda L x)
    (hG : ∀ x ∈ Icc a b, 0 < flowG L x)
    (hd : ∀ x ∈ Icc a b, 10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x) :
    IntervalIntegrable (fun x => flowLambda L x * (flowG L x * chiReal L x)) volume a b ∧
      ∫ x in a..b, flowLambda L x * (flowG L x * chiReal L x) ≤
        (Real.log (flowLambda L a) - Real.log (flowLambda L b)) / 10 := by
  have hcx : ∀ x ∈ Icc a b, ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt hb
  have hlc : ContinuousOn (flowLambda L) (Icc a b) := fun x hx =>
    (hdl x hx).continuousAt.continuousWithinAt
  have hGc : ContinuousOn (flowG L) (Icc a b) := by
    have h1 : ContinuousOn (fun x => Real.exp (Real.log (flowG L x))) (Icc a b) := fun x hx =>
      (Real.continuous_exp.continuousAt.comp (hdG x hx).continuousAt).continuousWithinAt
    refine h1.congr (fun x hx => ?_)
    exact (Real.exp_log (hG x hx)).symm
  have hχc := chi_contOn ha hb hG
  have hfc : ContinuousOn (fun x => flowLambda L x * (flowG L x * chiReal L x))
      (Icc a b) := hlc.mul (hGc.mul hχc)
  have hint : IntegrableOn (fun x => flowLambda L x * (flowG L x * chiReal L x))
      (Icc a b) volume := hfc.integrableOn_Icc
  refine ⟨hfc.intervalIntegrable_of_Icc hab.le, ?_⟩
  let g : ℝ → ℝ := fun x => -(Real.log (flowLambda L x)) / 10
  let g' : ℝ → ℝ := fun x =>
    -(timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x) / flowLambda L x) / 10
  have hgc : ContinuousOn g (Icc a b) :=
    (ContinuousOn.log hlc (fun x hx => (hl x hx).ne')).neg.div_const _
  have hder : ∀ x ∈ Ioo a b, HasDerivWithinAt g (g' x) (Ioi x) x := by
    intro x hx
    have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hx0 : 0 < x := ha.trans_lt hx.1
    have hGχ : 0 < flowG L x * chiReal L x := mul_pos (hG x hxI) (chiReal_pos (hcx x hxI))
    have h1 : deriv (flowLambda L) x =
        timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x) := by
      rw [timeDeriv_eq _ hx0.le (hcx x hxI), derivWithin_of_mem_nhds (Ici_mem_nhds hx0)]
      exact (div_mul_cancel₀ _ hGχ.ne').symm
    have h2 : HasDerivAt (flowLambda L)
        (timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x)) x := by
      rw [← h1]; exact (hdl x hxI).hasDerivAt
    have h3 := (h2.log (hl x hxI).ne').neg.div_const 10
    exact h3.hasDerivWithinAt
  have hle : ∀ x ∈ Ioo a b,
      flowLambda L x * (flowG L x * chiReal L x) ≤ g' x := by
    intro x hx
    have hxI : x ∈ Icc a b := Ioo_subset_Icc_self hx
    have hGχ : 0 < flowG L x * chiReal L x :=
      mul_pos (hG x hxI) (chiReal_pos (hcx x hxI))
    have ha0 := hl x hxI
    have hdx := hd x hxI
    set lam := flowLambda L x
    set td := timeDeriv L (flowLambda L) x
    set P := flowG L x * chiReal L x
    have e : g' x - lam * P = P * (-td - 10 * lam ^ 2) / (10 * lam) := by
      simp only [g', P, td, lam]
      field_simp
    have : 0 ≤ P * (-td - 10 * lam ^ 2) / (10 * lam) :=
      div_nonneg (mul_nonneg hGχ.le (by linarith)) (by positivity)
    linarith
  have key := intervalIntegral.integral_le_sub_of_hasDeriv_right_of_le hab.le hgc hder hint hle
  refine key.trans ?_
  simp only [g]
  apply le_of_eq
  ring

/-- Pointwise facts supplied by the stopped-scale consequences. -/
private def PtFacts (L : ℕ) (T : ℝ) : Prop :=
  ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < criticalIntensity L →
    entryS0 L ≤ flowTime L x → flowTime L x ≤ T →
    DifferentiableAt ℝ (fun y => Real.log (flowG L y)) x ∧
    DifferentiableAt ℝ (flowLambda L) x ∧ 0 < flowLambda L x ∧ 0 < flowG L x ∧
    10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x

/-- One block `[s, t]`: integrability, and the weighted time integral with test function one
is at most the logarithmic drop of the coupling over the block, divided by ten. -/
private theorem block {L : ℕ} {T : ℝ} (hP : PtFacts L T) {s t : ℝ} (hs0 : 0 ≤ s) (hst : s < t)
    (htc : ENNReal.ofReal t < criticalIntensity L) (hs : entryS0 L ≤ flowTime L s)
    (hT : flowTime L t ≤ T) :
    IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
        volume s t ∧
      F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun _ => 1) ≤
        (Real.log (flowLambda L s) - Real.log (flowLambda L t)) / 10 := by
  have hcx : ∀ x : ℝ, x ≤ t → ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx).trans_lt htc
  have hpt' : ∀ x : ℝ, s ≤ x → x ≤ t →
      DifferentiableAt ℝ (fun y => Real.log (flowG L y)) x ∧
      DifferentiableAt ℝ (flowLambda L) x ∧ 0 < flowLambda L x ∧ 0 < flowG L x ∧
      10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x := by
    intro x h1 h2
    exact hP x (hs0.trans h1) (hcx x h2)
      (hs.trans (time_mono h1 (hcx x h2))) ((time_mono h2 htc).trans hT)
  obtain ⟨hint, hbound⟩ := analysis_log (a := s) (b := t) hs0 hst htc
    (fun x hx => (hpt' x hx.1 hx.2).1) (fun x hx => (hpt' x hx.1 hx.2).2.1)
    (fun x hx => (hpt' x hx.1 hx.2).2.2.1) (fun x hx => (hpt' x hx.1 hx.2).2.2.2.1)
    (fun x hx => (hpt' x hx.1 hx.2).2.2.2.2)
  refine ⟨hint, ?_⟩
  have hts : flowTime L s ≤ flowTime L t := time_mono hst.le htc
  have hS : {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L ∧
      flowTime L v ∈ Ioc (flowTime L s) (flowTime L t)} = Ioc s t := by
    ext v
    simp only [mem_ofPred_eq, mem_Ioc]
    constructor
    · rintro ⟨hv0, hvc, hv1, hv2⟩
      have h1 : s < v := by
        by_contra hcon
        have := time_mono (not_lt.1 hcon) (hcx s hst.le)
        linarith
      refine ⟨h1, ?_⟩
      by_contra hcon
      have hbv : t < v := not_le.1 hcon
      have hG : ∀ x ∈ Icc t v, 0 < flowG L x := by
        intro x hx
        have hx0 : 0 ≤ x := hs0.trans (hst.le.trans hx.1)
        have hxc : ENNReal.ofReal x < criticalIntensity L :=
          (ENNReal.ofReal_le_ofReal hx.2).trans_lt hvc
        have hs1 : flowTime L t ≤ flowTime L x := time_mono hx.1 hxc
        have hs2 : flowTime L x ≤ flowTime L v := time_mono hx.2 hvc
        exact (hP x hx0 hxc (hs.trans (hts.trans hs1)) (hs2.trans (hv2.trans hT))).2.2.2.1
      have := time_strict (L := L) (hs0.trans hst.le) hbv hvc hG
      linarith
    · rintro ⟨h1, h2⟩
      have hv0 : 0 ≤ v := hs0.trans h1.le
      refine ⟨hv0, hcx v h2, ?_, time_mono h2 htc⟩
      refine time_strict hs0 h1 (hcx v h2) (fun x hx => ?_)
      exact (hpt' x hx.1 (hx.2.trans h2)).2.2.2.1
  have hS' : {v : ℝ | 0 ≤ v ∧ ENNReal.ofReal v < criticalIntensity L ∧
      flowTime L v ∈ Ioc (flowTime L t) (flowTime L s)} = ∅ := by
    ext v
    simp only [mem_ofPred_eq, mem_Ioc, mem_empty_iff_false, iff_false]
    rintro ⟨-, -, h1, h2⟩
    linarith
  have hval : F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun _ => 1) =
      ∫ x in s..t, flowLambda L x * (flowG L x * chiReal L x) := by
    unfold F18.weightedTimeIntegral
    simp only [hS, hS', Measure.restrict_empty, integral_zero_measure, sub_zero]
    rw [intervalIntegral.integral_of_le hst.le]
    refine setIntegral_congr_fun measurableSet_Ioc (fun v _ => ?_)
    simp only [mul_one]
  rw [hval]
  exact hbound

/-- Combinatorial halving partition of a positive strictly decreasing continuous function
on a compact interval. -/
private theorem partition (f : ℝ → ℝ) {a c : ℝ} (hac : a ≤ c)
    (hcont : ContinuousOn f (Icc a c)) (hanti : StrictAntiOn f (Icc a c)) (hpos : 0 < f c) :
    ∃ n : ℕ, ∃ b : Fin (n + 1) → ℝ, b 0 = a ∧ b (Fin.last n) = c ∧ StrictMono b ∧
      (∀ i, a ≤ b i ∧ b i ≤ c) ∧
      ∀ i : Fin n,
        f (b i.castSucc) = (2 : ℝ) ^ (- (i.val : ℝ)) * f a ∧
        (2 : ℝ) ^ (- (i.val : ℝ)) * f a / 2 ≤ f (b i.succ) ∧
        (i.val + 1 < n → f (b i.succ) = (2 : ℝ) ^ (- (i.val : ℝ)) * f a / 2) := by
  have hfa : 0 < f a := hpos.trans_le (hanti.antitoneOn (left_mem_Icc.2 hac)
    (right_mem_Icc.2 hac) hac)
  let r : ℕ → ℝ := fun j => (2 : ℝ) ^ (- (j : ℝ)) * f a
  have hr_succ : ∀ j : ℕ, r (j + 1) = r j / 2 := by
    intro j
    simp only [r]
    rw [Nat.cast_succ, neg_add, Real.rpow_add (by norm_num), Real.rpow_neg_one]
    ring
  have hr_pos : ∀ j, 0 < r j := fun j => mul_pos (Real.rpow_pos_of_pos (by norm_num) _) hfa
  have hr_zero : r 0 = f a := by simp [r]
  have hr_lim : ∃ k : ℕ, r k ≤ f c := by
    have h2 : Tendsto (fun k : ℕ => (2 : ℝ) ^ (- (k : ℝ))) atTop (nhds 0) := by
      have : (fun k : ℕ => (2 : ℝ) ^ (- (k : ℝ))) = fun k : ℕ => ((1 / 2 : ℝ)) ^ k := by
        funext k
        rw [Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
      rw [this]
      exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
    have h3 := h2.mul_const (f a)
    rw [zero_mul] at h3
    exact (h3.eventually (gt_mem_nhds hpos)).exists.imp (fun k hk => hk.le)
  classical
  let n := Nat.find hr_lim
  have hn : r n ≤ f c := Nat.find_spec hr_lim
  have hlt : ∀ j < n, f c < r j := fun j hj => not_le.1 (Nat.find_min hr_lim hj)
  have hex : ∀ j : ℕ, ∃ x : ℝ, j < n → (x ∈ Icc a c ∧ f x = r j) := by
    intro j
    by_cases hj : j < n
    · have hrj : r j ≤ f a := by
        have : r j ≤ r 0 := by
          clear hj
          induction j with
          | zero => exact le_rfl
          | succ m ih => rw [hr_succ]; linarith [hr_pos m, ih]
        rwa [hr_zero] at this
      have := intermediate_value_Icc' hac hcont
      obtain ⟨x, hx, hfx⟩ := this ⟨(hlt j hj).le, hrj⟩
      exact ⟨x, fun _ => ⟨hx, hfx⟩⟩
    · exact ⟨a, fun h => absurd h hj⟩
  choose pt hpt using hex
  have hptlt : ∀ j < n, pt j < c := by
    intro j hj
    refine lt_of_le_of_ne (hpt j hj).1.2 ?_
    intro h
    have := (hpt j hj).2
    rw [h] at this
    linarith [hlt j hj]
  have hpt0 : ∀ _ : 0 < n, pt 0 = a := by
    intro h0
    have hmem := (hpt 0 h0).1
    have hv := (hpt 0 h0).2
    rw [hr_zero] at hv
    exact hanti.injOn hmem (left_mem_Icc.2 hac) hv
  let b : Fin (n + 1) → ℝ := fun i => if (i : ℕ) = n then c else pt i
  have hb_last : b (Fin.last n) = c := by simp [b]
  have hb_lt : ∀ i : Fin (n + 1), (i : ℕ) < n → b i = pt i := by
    intro i hi; simp [b, hi.ne]
  have hb_mem : ∀ i, a ≤ b i ∧ b i ≤ c := by
    intro i
    by_cases hi : (i : ℕ) < n
    · rw [hb_lt i hi]; exact (hpt i hi).1
    · have : (i : ℕ) = n := by omega
      simp only [b, this, ite_true]; exact ⟨hac, le_rfl⟩
  have hb_mono : StrictMono b := by
    intro i j hij
    by_cases hj : (j : ℕ) < n
    · have hi : (i : ℕ) < n := lt_trans (Fin.lt_def.1 hij) hj
      rw [hb_lt i hi, hb_lt j hj]
      have h1 := (hpt i hi).1
      have h2 := (hpt j hj).1
      have hfl : f (pt j) < f (pt i) := by
        rw [(hpt i hi).2, (hpt j hj).2]
        have : (i : ℕ) < j := hij
        have e : ∀ m k : ℕ, m < k → r k < r m := by
          intro m k hmk
          induction k with
          | zero => omega
          | succ k ih =>
            rw [hr_succ]
            have hk := hr_pos k
            rcases Nat.lt_succ_iff_lt_or_eq.1 hmk with h | h
            · linarith [ih h]
            · rw [h]; linarith
        exact e _ _ this
      by_contra hcon
      exact absurd (hanti.antitoneOn h2 h1 (not_lt.1 hcon)) (not_le.2 hfl)
    · have hjn : (j : ℕ) = n := by have := j.2; omega
      have hi : (i : ℕ) < n := by have := Fin.lt_def.1 hij; omega
      rw [hb_lt i hi]
      simp only [b, hjn, ite_true]
      exact hptlt i hi
  refine ⟨n, b, ?_, hb_last, hb_mono, hb_mem, ?_⟩
  · by_cases h0 : 0 < n
    · rw [hb_lt 0 h0]; exact hpt0 h0
    · have h0' : n = 0 := by omega
      have e0 : (0 : Fin (n + 1)) = Fin.last n := by ext; simp [Fin.last, h0']
      rw [e0, hb_last]
      have hn' : f a ≤ f c := by rw [← hr_zero]; rw [h0'] at hn; exact hn
      have hca : f c ≤ f a := hanti.antitoneOn (left_mem_Icc.2 hac) (right_mem_Icc.2 hac) hac
      exact hanti.injOn (right_mem_Icc.2 hac) (left_mem_Icc.2 hac) (le_antisymm hca hn')
  · intro i
    have hi : (i : ℕ) < n := i.2
    have h1 : b i.castSucc = pt i := hb_lt i.castSucc hi
    refine ⟨?_, ?_, ?_⟩
    · rw [h1]; exact (hpt i hi).2
    · by_cases h2 : (i : ℕ) + 1 < n
      · have : b i.succ = pt (i + 1) := hb_lt i.succ h2
        rw [this, (hpt _ h2).2, hr_succ]
      · have hn' : (i : ℕ) + 1 = n := by omega
        have : b i.succ = c := by
          have : i.succ = Fin.last n := by ext; simp [hn']
          rw [this, hb_last]
        rw [this]
        have := hr_succ i
        rw [hn'] at this
        simp only [r] at this hn ⊢
        linarith
    · intro h2
      have : b i.succ = pt (i + 1) := hb_lt i.succ h2
      rw [this, (hpt _ h2).2, hr_succ]

end Auxiliary735

/-- For each terminal intensity use a finite ordered sequence of subcritical endpoint intensities.
Each full block ends at the next halving level and only the last block can end earlier.
Conditional on `clock_stopped_scale_consequences`. -/
theorem clock_coupling_halving_partition_of_inputs
    (h_clock_stopped_scale_consequences :
      ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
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
    (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryHistory L δ (max 2 M_B) c₀ K K' T →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β₀ βt : ℝ≥0, β₀ ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L → flowTime L βt ≤ T →
        let lamStar := flowLambda L β₀
        0 < lamStar ∧
        ∃ n : ℕ, ∃ b : Fin (n + 1) → ℝ≥0,
          b 0 = β₀ ∧ b (Fin.last n) = βt ∧ StrictMono b ∧
          ∀ i : Fin n,
            let s := b i.castSucc
            let t := b i.succ
            let level := (2 : ℝ) ^ (- (i.val : ℝ)) * lamStar
            flowLambda L s = level ∧ level / 2 ≤ flowLambda L t ∧
            (i.val + 1 < n → flowLambda L t = level / 2) ∧
            IntervalIntegrable (fun b : ℝ => flowLambda L b * (flowG L b * chiReal L b))
              volume (s : ℝ) (t : ℝ) ∧
            F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun _ => 1) ≤
              Real.log 2 / 10 := by
  obtain ⟨C, cₑ, hC, hce, hA⟩ := h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨C_A, hCA, L₀, hL⟩ := hA 0
  refine ⟨max L₀ 1, le_max_right _ _, fun L hL₀ T hE hB β₀ βt hle hcrit hs0 hT => ?_⟩
  intro lamStar
  have hLL : L ≥ L₀ := le_trans (le_max_left _ _) hL₀
  have hP : Auxiliary735.PtFacts L T := by
    intro x hx0 hxc hs' hT'
    have hbx : ((x.toNNReal : ℝ≥0) : ℝ) = x := Real.coe_toNNReal x hx0
    have hs'' : entryS0 L ≤ flowTime L ((x.toNNReal : ℝ≥0) : ℝ) := by rw [hbx]; exact hs'
    have hT'' : flowTime L ((x.toNNReal : ℝ≥0) : ℝ) ≤ T := by rw [hbx]; exact hT'
    have h := hL L hLL T hE hB x.toNNReal hxc hs'' hT''
    dsimp only at h
    rw [hbx] at h
    obtain ⟨hdG, -, -, hdl, hlam, -, hr, -, hd, -, -, -⟩ := h
    have hχ := chiReal_pos hxc
    have hGχ : 0 < flowG L x * chiReal L x := by
      by_contra hcon
      have hle' : flowG L x * chiReal L x ≤ 0 := not_lt.1 hcon
      have : (rangeCount L : ℝ) * flowG L x * chiReal L x ≤ 0 := by
        rw [mul_assoc]
        exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) hle'
      linarith
    have hG : 0 < flowG L x := (mul_pos_iff_of_pos_right hχ).1 hGχ
    exact ⟨hdG, hdl, hlam, hG, hd⟩
  have hβ0 : (0 : ℝ) ≤ β₀ := β₀.2
  have hac : (β₀ : ℝ) ≤ βt := hle
  have hcritR : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hcx : ∀ x : ℝ, x ≤ βt → ENNReal.ofReal x < criticalIntensity L := fun x hx =>
    (ENNReal.ofReal_le_ofReal hx).trans_lt hcritR
  have hpt' : ∀ x : ℝ, (β₀ : ℝ) ≤ x → x ≤ βt →
      DifferentiableAt ℝ (fun y => Real.log (flowG L y)) x ∧
      DifferentiableAt ℝ (flowLambda L) x ∧ 0 < flowLambda L x ∧ 0 < flowG L x ∧
      10 * flowLambda L x ^ 2 ≤ -timeDeriv L (flowLambda L) x := by
    intro x h1 h2
    exact hP x (hβ0.trans h1) (hcx x h2)
      (hs0 ▸ Auxiliary735.time_mono h1 (hcx x h2)) ((Auxiliary735.time_mono h2 hcritR).trans hT)
  have hlam : 0 < lamStar := (hpt' β₀ le_rfl hac).2.2.1
  refine ⟨hlam, ?_⟩
  have hcont : ContinuousOn (flowLambda L) (Icc (β₀ : ℝ) βt) := fun x hx =>
    (hpt' x hx.1 hx.2).2.1.continuousAt.continuousWithinAt
  have hanti : StrictAntiOn (flowLambda L) (Icc (β₀ : ℝ) βt) := by
    apply strictAntiOn_of_deriv_neg (convex_Icc _ _) hcont
    intro x hx
    rw [interior_Icc] at hx
    have hxI : x ∈ Icc (β₀ : ℝ) βt := Ioo_subset_Icc_self hx
    have hx0 : 0 < x := hβ0.trans_lt hx.1
    obtain ⟨-, -, hl, hG, hd⟩ := hpt' x hxI.1 hxI.2
    have hGχ : 0 < flowG L x * chiReal L x := mul_pos hG (chiReal_pos (hcx x hxI.2))
    have h1 : deriv (flowLambda L) x =
        timeDeriv L (flowLambda L) x * (flowG L x * chiReal L x) := by
      rw [timeDeriv_eq _ hx0.le (hcx x hxI.2), derivWithin_of_mem_nhds (Ici_mem_nhds hx0)]
      exact (div_mul_cancel₀ _ hGχ.ne').symm
    rw [h1]
    have : timeDeriv L (flowLambda L) x < 0 := by nlinarith
    exact mul_neg_of_neg_of_pos this hGχ
  have hpos : 0 < flowLambda L (βt : ℝ) := (hpt' βt hac le_rfl).2.2.1
  obtain ⟨n, b, hb0, hbl, hbm, hbmem, hbp⟩ := Auxiliary735.partition (flowLambda L) hac hcont hanti hpos
  have hcoe : ∀ i, (((b i).toNNReal : ℝ≥0) : ℝ) = b i := fun i =>
    Real.coe_toNNReal _ (hβ0.trans (hbmem i).1)
  refine ⟨n, fun i => (b i).toNNReal, ?_, ?_, ?_, ?_⟩
  · apply NNReal.coe_injective
    show (((b 0).toNNReal : ℝ≥0) : ℝ) = β₀
    rw [hcoe, hb0]
  · apply NNReal.coe_injective
    show (((b (Fin.last n)).toNNReal : ℝ≥0) : ℝ) = βt
    rw [hcoe, hbl]
  · intro i j hij
    simp only [← NNReal.coe_lt_coe, hcoe]
    exact hbm hij
  · intro i
    obtain ⟨e1, e2, e3⟩ := hbp i
    have hst : b i.castSucc < b i.succ := hbm (Fin.castSucc_lt_succ)
    obtain ⟨hs1, hs2⟩ := hbmem i.castSucc
    obtain ⟨ht1, ht2⟩ := hbmem i.succ
    obtain ⟨hint, hw⟩ := Auxiliary735.block hP (hβ0.trans hs1) hst (hcx _ ht2)
      (hs0 ▸ Auxiliary735.time_mono hs1 (hcx _ hs2)) ((Auxiliary735.time_mono ht2 hcritR).trans hT)
    simp only [hcoe]
    refine ⟨e1, e2, e3, hint, hw.trans ?_⟩
    have hlev : 0 < (2 : ℝ) ^ (- (i.val : ℝ)) * lamStar := by positivity
    have hlt : 0 < flowLambda L (b i.succ) := (hpt' _ ht1 ht2).2.2.1
    have h1 : Real.log ((2 : ℝ) ^ (- (i.val : ℝ)) * lamStar / 2) ≤
        Real.log (flowLambda L (b i.succ)) := Real.log_le_log (by positivity) e2
    rw [Real.log_div hlev.ne' (by norm_num)] at h1
    rw [e1]
    linarith

end Z6

end
