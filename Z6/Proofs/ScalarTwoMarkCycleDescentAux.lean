module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Proofs.FinitePositiveRankHierarchyAux
public import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
public import Z6.Proofs.TripleContactPairMoments

/-!
# Scalar two-mark cycles, estimates for the descent

We use a scalar integrating factor at each rank for the pointwise estimate, and the independent
exponential clocks for the two absolute path contributions.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary410
noncomputable section

abbrev val₂ (L : ℕ) {l : ℕ} [NeZero l] (i : Fin l) (x : ℝ) :=
  normalizedCycleSum L x.toNNReal l (markVector [0, i])

abbrev error₂ (L : ℕ) {l : ℕ} [NeZero l] (i : Fin l) (x : ℝ) :=
  timeDeriv L (val₂ L i) x + ((l : ℝ) - 1) * val₂ L i x -
    (((i.val : ℝ) + 1) * val₂ L i.succ x +
      ((l : ℝ) - i.val + 1) * val₂ L i.castSucc x)

@[expose] def env (A t v : ℝ) := A * Real.exp ((t - v) / 2)

variable {L R r : ℕ} {s t A B : ℝ}

structure Data (L R : ℕ) [NeZero R] (s t A B : ℝ) : Prop where
  large : 1 ≤ L
  spos : 0 < s
  st : s ≤ t
  apos : 0 ≤ A
  bpos : 0 ≤ B
  recu : ∀ l : ℕ, 2 ≤ l → l ≤ R →
    ((l : ℝ) - 1) * cycleConst l = ((l : ℝ) + 2) * cycleConst (l + 1)
  top : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < criticalIntensity L →
    flowTime L x ∈ Icc s t → ∀ i : Fin R, i ≠ 0 →
      |val₂ L i x - cycleConst R| ≤ env A t (flowTime L x)
  eqn : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < criticalIntensity L →
    flowTime L x ∈ Icc s t → ∀ (l : ℕ) [NeZero l], 2 ≤ l → l ≤ R →
    ∀ i : Fin l, i ≠ 0 → DifferentiableAt ℝ (val₂ L i) x ∧
      |error₂ L i x| ≤ env A t (flowTime L x)
  ini : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < criticalIntensity L →
    flowTime L x = s → ∀ (l : ℕ) [NeZero l], 2 ≤ l → l ≤ R →
    ∀ i : Fin l, i ≠ 0 → |val₂ L i x - cycleConst l| ≤ B
  small : B ≤ env A t s

private theorem compare {a D k x y : ℝ} {f : ℝ → ℝ} (hL : 1 ≤ L)
    (hx : 0 < x) (hxy : x ≤ y) (hy : ENNReal.ofReal y < criticalIntensity L)
    (hf : ∀ z ∈ Icc x y, DifferentiableAt ℝ f z)
    (hi : |f x - k| ≤ env D t (flowTime L x))
    (he : ∀ z ∈ Icc x y, |timeDeriv L f z + a * (f z - k)| ≤
      (a - 1/2) * env D t (flowTime L z)) :
    |f y - k| ≤ env D t (flowTime L y) := by
  have oneSide (σ : ℝ) (hσ : |σ| = 1) : σ * (f y - k) ≤ env D t (flowTime L y) := by
    let F := fun z => Real.exp (a * flowTime L z) *
      (σ * (f z - k) - env D t (flowTime L z))
    have hF (z) (hz : z ∈ Icc x y) : DifferentiableAt ℝ F z ∧ deriv F z ≤ 0 := by
      have hz0 := hx.trans_le hz.1
      have hzc := (ENNReal.ofReal_le_ofReal hz.2).trans_lt hy
      have hg : 0 < deriv (flowTime L) z := by
        rw [Auxiliary774.deriv_flowTime hz0 hzc]
        exact mul_pos (Auxiliary774.flowG_pos' hL hz0.le hzc) (chiReal_pos hzc)
      have hd := (Auxiliary774.differentiableAt_flowTime hz0 hzc).hasDerivAt
      have hdF : HasDerivAt F _ z := ((hd.const_mul a).exp).mul
        ((((hf z hz).hasDerivAt.sub_const k).const_mul σ).sub
          (((hd.const_sub t).div_const 2).exp.const_mul D))
      refine ⟨hdF.differentiableAt, hdF.deriv.trans_le ?_⟩
      have h := (le_abs_self (σ * (timeDeriv L f z + a * (f z - k)))).trans
        (by rw [abs_mul, hσ, one_mul]; exact he z hz :
          |σ * (timeDeriv L f z + a * (f z - k))| ≤ (a - 1/2) * env D t (flowTime L z))
      rw [timeDeriv, derivWithin_of_mem_nhds (Ici_mem_nhds hz0),
        derivWithin_of_mem_nhds (Ici_mem_nhds hz0)] at h
      unfold env at h
      field_simp at h
      unfold env
      linarith only [mul_le_mul_of_nonneg_left h (Real.exp_pos (a * flowTime L z)).le]
    have hm : AntitoneOn F (Icc x y) := antitoneOn_of_deriv_nonpos (convex_Icc _ _)
      (fun z hz => (hF z hz).1.continuousAt.continuousWithinAt)
      (fun z hz => (hF z (interior_subset hz)).1.differentiableWithinAt)
      (fun z hz => (hF z (interior_subset hz)).2)
    have h0 : F x ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (sub_nonpos.mpr ((le_abs_self _).trans (by rw [abs_mul, hσ, one_mul]; exact hi)))
    exact sub_nonpos.mp (nonpos_of_mul_nonpos_right
      ((hm (left_mem_Icc.mpr hxy) (right_mem_Icc.mpr hxy) hxy).trans h0) (Real.exp_pos _))
  exact abs_le.mpr ⟨by simpa using neg_le.mp (by simpa using oneSide (-1) (by simp) :
    -(f y - k) ≤ env D t (flowTime L y)), by simpa using oneSide 1 (by simp)⟩

@[expose] def gain (R l : ℕ) : ℝ := (2 * ((R : ℝ) + 3)) ^ (R - l)

theorem gain_ge (R l : ℕ) : 1 ≤ gain R l := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) R])

private theorem step {l : ℕ} (hl : 2 ≤ l) (hlR : l < R) {i E x y z : ℝ}
    (hi : 0 ≤ i) (hil : i ≤ l) (hE : 0 ≤ E) (hx : |x| ≤ E)
    (hy : |y| ≤ gain R (l+1) * E) (hz : |z| ≤ gain R (l+1) * E) :
    |x + ((i+1)*y + ((l : ℝ)-i+1)*z)| ≤
      ((l : ℝ) - 1 - 1/2) * (gain R l * E) := by
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hR' : (l : ℝ) ≤ R := by exact_mod_cast hlR.le
  have hge := gain_ge R (l+1)
  have h1 := le_mul_of_one_le_left hE hge
  have hy' := mul_le_mul_of_nonneg_left hy (by linarith : 0 ≤ i+1)
  have hz' := mul_le_mul_of_nonneg_left hz (by linarith : 0 ≤ (l : ℝ)-i+1)
  have heq : gain R l = 2 * ((R : ℝ) + 3) * gain R (l+1) := by
    unfold gain
    rw [show R-l = R-(l+1)+1 by omega, pow_succ']
  apply (abs_add_le _ _).trans
  apply (add_le_add hx (abs_add_le _ _)).trans
  rw [abs_mul, abs_mul, abs_of_nonneg (by linarith : 0 ≤ i+1),
    abs_of_nonneg (by linarith : 0 ≤ (l : ℝ)-i+1)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show (1:ℝ)/2 ≤ (l : ℝ)-1-1/2 by linarith) (mul_nonneg (by linarith [gain_ge R l]) hE))
  rw [heq]
  linarith only [hy', hz', h1, mul_le_mul_of_nonneg_right hR' (hE.trans h1)]

variable [NeZero R]

theorem Data.bound (H : Data L R s t A B) (hr : 2 ≤ r) (hrR : r ≤ R) :
    ∀ [NeZero r], ∀ i : Fin r, i ≠ 0 → ∀ y : ℝ, 0 ≤ y →
      ENNReal.ofReal y < criticalIntensity L → flowTime L y ∈ Icc s t →
      |val₂ L i y - cycleConst r| ≤ gain R r * env A t (flowTime L y) := by
  induction hrR using Nat.decreasingInduction with
  | self =>
    intro _ i hi y hy hyc hyt
    simpa only [gain, Nat.sub_self, pow_zero, one_mul] using H.top y hy hyc hyt i hi
  | of_succ l hl ih =>
    intro _ i hi y hy hyc hyt
    obtain ⟨x,hx,hxs⟩ := Auxiliary774.exists_time H.large le_rfl hy hyc
      ((Auxiliary774.flowTime_zero L).le.trans H.spos.le) hyt.1
    have hx0 : 0 < x := hx.1.lt_of_ne fun e => by
      rw [← e, Auxiliary774.flowTime_zero] at hxs
      exact H.spos.ne hxs
    have hz' (z) (hz : z ∈ Icc x y) : ENNReal.ofReal z < criticalIntensity L ∧
        flowTime L z ∈ Icc s t := by
      have hzc := (ENNReal.ofReal_le_ofReal hz.2).trans_lt hyc
      exact ⟨hzc, hxs.ge.trans (Auxiliary774.flowTime_le_of_le H.large hx.1 hz.1 hzc),
        (Auxiliary774.flowTime_le_of_le H.large (hx.1.trans hz.1) hz.2 hyc).trans hyt.2⟩
    have eq (z) (hz : z ∈ Icc x y) := H.eqn z (hx.1.trans hz.1) (hz' z hz).1
      (hz' z hz).2 l hr hl.le i hi
    rw [show gain R l * env A t (flowTime L y) = env (gain R l * A) t (flowTime L y)
      by unfold env; ring]
    refine compare (a := (l : ℝ)-1) H.large hx0 hx.2 hyc (fun z hz => (eq z hz).1) ?_ ?_
    · rw [hxs]
      apply (H.ini x hx.1 ((ENNReal.ofReal_le_ofReal hx.2).trans_lt hyc) hxs l hr hl.le i hi).trans
      exact H.small.trans (mul_le_mul_of_nonneg_right
        (le_mul_of_one_le_left H.apos (gain_ge _ _)) (Real.exp_pos _).le)
    · intro z hz
      have nextRank := fun j hj => ih (by omega) j hj z (hx.1.trans hz.1)
        (hz' z hz).1 (hz' z hz).2
      have h := step hr hl (Nat.cast_nonneg (α := ℝ) i.val)
        (by exact_mod_cast i.isLt.le) (mul_nonneg H.apos (Real.exp_pos _).le)
        (eq z hz).2 (nextRank i.succ (Fin.succ_ne_zero i))
        (nextRank i.castSucc (by simpa using hi))
      unfold error₂ at h
      unfold env
      convert h using 2
      · linarith only [H.recu l hr hl.le]
      · ring

private theorem meas_comp {x f : ℝ → ℝ} (hm : Antitone x)
    (hf : ∀ u, DifferentiableAt ℝ f (x u)) : Measurable (fun u => f (x u)) := by
  have hc : ContinuousOn f (range x) := by
    rintro _ ⟨u,rfl⟩
    exact (hf u).continuousAt.continuousWithinAt
  have hm' : Measurable (fun u => (⟨x u, mem_range_self u⟩ : range x)) :=
    hm.measurable.subtype_mk
  exact hc.domRestrict.measurable.comp hm'

private theorem Data.residual (H : Data L R s t A B) (b : ℝ → ℝ≥0)
    (hb : ∀ u ∈ Icc s t, (b u : ℝ≥0∞) < criticalIntensity L ∧ flowTime L (b u) = u)
    {l : ℕ} [NeZero l] (hl : 2 ≤ l) (hlR : l < R) (i : Fin l) (hi : i ≠ 0) :
    let f := fun u => |error₂ L i (b (t-u))|
    IntervalIntegrable f volume 0 (t-s) ∧
    ∀ u ∈ Icc 0 (t-s), f u ≤ A * Real.exp (u/2) := by
  intro f
  let v := fun u => max s (min t (t-u))
  let x := fun u => (b (v u) : ℝ)
  have hv (u) : v u ∈ Icc s t := ⟨le_max_left _ _, max_le H.st (min_le_left _ _)⟩
  have hx (u) : ENNReal.ofReal (x u) < criticalIntensity L := by
    simpa [x] using (hb _ (hv u)).1
  have ht (u) : flowTime L (x u) = v u := (hb _ (hv u)).2
  have hm : Antitone x := by
    intro u w huw
    apply Auxiliary774.le_of_flowTime_le H.large (hx w) (b (v u)).coe_nonneg
    change flowTime L (x w) ≤ flowTime L (x u)
    rw [ht, ht]
    exact max_le_max le_rfl (min_le_min le_rfl (sub_le_sub_left huw _))
  have hd (u) := H.eqn (x u) (b (v u)).coe_nonneg (hx u) (by rw [ht]; exact hv u)
  have hval {m : ℕ} [NeZero m] (h2 : 2 ≤ m) (hR : m ≤ R) (j : Fin m) (hj : j ≠ 0) :
      Measurable (fun u => val₂ L j (x u)) := by
    exact meas_comp (f := val₂ L j) hm fun u => (hd u m h2 hR j hj).1
  have he : Measurable (fun u => |error₂ L i (x u)|) := by
    have htd : Measurable (fun u => timeDeriv L (val₂ L i) (x u)) := by
      have hp (u) : 0 < x u := lt_of_le_of_ne (b (v u)).coe_nonneg fun e => by
        have h := ht u
        change (0:ℝ) = x u at e
        rw [← e, Auxiliary774.flowTime_zero] at h
        exact (H.spos.trans_le (hv u).1).ne h
      have hder (f : ℝ → ℝ) : Measurable (fun u => derivWithin f (Ici 0) (x u)) := by
        have hfun : (fun u => derivWithin f (Ici 0) (x u)) = deriv f ∘ x :=
          funext fun u => derivWithin_of_mem_nhds (Ici_mem_nhds (hp u))
        rw [hfun]
        exact (measurable_deriv f).comp hm.measurable
      exact (hder (val₂ L i)).div (hder (flowTime L))
    exact (Measurable.sub (htd.add (measurable_const.mul (hval hl hlR.le i hi)))
      ((measurable_const.mul (hval (by omega) hlR i.succ (Fin.succ_ne_zero _))).add
        (measurable_const.mul (hval (by omega) hlR i.castSucc (by simpa using hi))))).abs
  have hv' (u) (hu : u ∈ Icc 0 (t-s)) : v u = t-u :=
    (congrArg (max s) (min_eq_right (sub_le_self t hu.1))).trans
      (max_eq_right (by linarith [hu.2]))
  have he' (u) (hu : u ∈ Icc 0 (t-s)) : f u = |error₂ L i (x u)| := by simp only [f,x,hv' u hu]
  have hle (u) (hu : u ∈ Icc 0 (t-s)) : f u ≤ A * Real.exp (u/2) := by
    rw [he' u hu]
    simpa only [env, ht, hv' u hu, sub_sub_cancel] using (hd u l hl hlR.le i hi).2
  refine ⟨?_, hle⟩
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le (sub_nonneg.mpr H.st)]
  have hi' : IntegrableOn (fun u => A * Real.exp (u/2)) (Icc 0 (t-s)) :=
    ContinuousOn.integrableOn_Icc (by fun_prop)
  apply hi'.mono' (he.aestronglyMeasurable.congr ?_) ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    exact (he' u hu).symm
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
    simpa only [f, Real.norm_eq_abs, abs_abs] using hle u hu

private theorem segment {h a b : ℝ} {f : ℝ → ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hbh : b ≤ h) (hf : IntervalIntegrable f volume 0 h)
    (hbound : ∀ u ∈ Icc 0 h, f u ≤ A * Real.exp (u/2)) (hA : 0 ≤ A) :
    (∫ u in a..b, f u) ≤ 2 * A * Real.exp (b/2) := by
  have hi := hf.mono_set (show uIcc a b ⊆ uIcc 0 h by
    rw [uIcc_of_le hab, uIcc_of_le (ha.trans (hab.trans hbh))]
    exact Icc_subset_Icc ha hbh)
  have hg : IntervalIntegrable (fun u => A * Real.exp (u/2)) volume a b :=
    Continuous.intervalIntegrable (by fun_prop) _ _
  refine (intervalIntegral.integral_mono_on hab hi hg
    (fun u hu => hbound u (Icc_subset_Icc ha hbh hu))).trans ?_
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun u => 2 * A * Real.exp (u/2)) _ hg]
  · exact sub_le_self _ (by positivity)
  · intro u _
    convert (((hasDerivAt_id' u).div_const 2).exp.const_mul (2 * A)) using 1
    ring

open Auxiliary158

@[expose] def ratio (r l : ℕ) := ∏ j ∈ Finset.Ico r l, ((j : ℝ)+2) / ((j : ℝ)-1)
@[expose] def cost (r R : ℕ) : ℝ := (∑ k : Tick r R, ratio r k) *
  |∏ l ∈ Finset.Ico r R, ((l : ℝ) + -1) / ((l : ℝ) + -1 - 1/2)|

omit [NeZero R] in
private theorem rate (hr : 2 ≤ r) (k : Tick r R) : 0 < (k : ℝ) + -1 := by
  have : (2 : ℝ) ≤ k.val := by exact_mod_cast hr.trans (Finset.mem_Ico.mp k.property).1
  linarith

private theorem ratio_pos (hr : 2 ≤ r) (l : ℕ) : 0 ≤ ratio r l := by
  apply Finset.prod_nonneg
  intro j hj
  have : (2 : ℝ) ≤ j := by exact_mod_cast hr.trans (Finset.mem_Ico.mp hj).1
  exact div_nonneg (by linarith) (by linarith)

omit [NeZero R] in
omit [NeZero R] in
private theorem ordered (hr : 2 ≤ r) :
    ∀ᵐ z ∂clocks r R (-1), ∀ k : Tick r R,
      0 ≤ time z k ∧ time z k ≤ time z (k.val+1) ∧ time z (k.val+1) ≤ time z R := by
  let m := fun k : Tick r R => ProbabilityTheory.expMeasure ((k : ℝ)+ -1)
  have : ∀ k, IsProbabilityMeasure (m k) :=
    fun k => ProbabilityTheory.isProbabilityMeasure_expMeasure (rate hr k)
  have hp : ∀ᵐ z ∂clocks r R (-1), ∀ k, 0 < z k :=
    ae_all_iff.mpr fun k => (measurePreserving_eval m k).quasiMeasurePreserving.ae (hold_pos _)
  filter_upwards [hp] with z hz k
  have hm : Monotone (time z) := by
    intro i j hij
    apply Finset.sum_le_sum
    intro l _
    split_ifs with h h' h'
    · exact le_rfl
    · exact (h' (h.trans_le hij)).elim
    · exact (hz l).le
    · exact le_rfl
  exact ⟨Finset.sum_nonneg fun l _ => ite_nonneg (hz l).le le_rfl, hm (Nat.le_succ _),
    hm (Finset.mem_Ico.mp k.property).2⟩

omit [NeZero R] in
private theorem piece {h : ℝ} (hr : 2 ≤ r) (k : Tick r R) (hh : 0 ≤ h)
    (f : ℝ → ℝ) (hf : IntervalIntegrable f volume 0 h) :
    Integrable (fun z => if time z k ≤ h then ratio r k *
      ∫ u in time z k..min h (time z (k.val+1)), f u else 0) (clocks r R (-1)) := by
  have := clocks_prob (N := R) (rate hr) (a := -1)
  let F (v : ℝ) := ∫ u in (0:ℝ)..v, f u
  have hc : ContinuousOn F (Icc 0 h) := by
    rw [← uIcc_of_le hh]
    exact (hf.absolutelyContinuousOnInterval_intervalIntegral (by simp)).continuousOn
  obtain ⟨C,hC⟩ := isCompact_Icc.exists_bound_of_continuousOn hc
  have hi (l : ℕ) :
      Integrable (fun z => F (max 0 (min h (time z l)))) (clocks r R (-1)) := by
    have hm (z : Tick r R → ℝ) : max 0 (min h (time z l)) ∈ Icc 0 h :=
      ⟨le_max_left _ _, max_le hh (min_le_left _ _)⟩
    have ht : Continuous (fun z : Tick r R → ℝ => time z l) := by
      rw [time_sum]
      change Continuous (fun z : Tick r R → ℝ => (∑ i ∈ Finset.univ.filter (fun i : Tick r R => i.val < l), (fun z : Tick r R → ℝ => z i)) z)
      simp only [Finset.sum_apply]
      exact continuous_finsetSum _ fun i _ => continuous_apply i
    exact (integrable_const C).mono'
      (hc.comp_continuous (continuous_const.max (continuous_const.min ht)) hm).aestronglyMeasurable
      (ae_of_all _ fun z => hC _ (hm z))
  apply ((((hi (k.val+1)).sub (hi k)).const_mul (ratio r k)).indicator
    (s := {z | time z k ≤ h}) (measurableSet_le (time_meas k) measurable_const)).congr
  filter_upwards [ordered hr] with z hz
  obtain ⟨ha,hab,_⟩ := hz k
  by_cases hy : time z k ≤ h
  · have hv := le_min hy hab
    simp only [Set.indicator, mem_ofPred_eq, Pi.sub_apply, hy, ite_true, min_eq_right hy,
      max_eq_right ha, max_eq_right (ha.trans hv), F]
    congr 1
    apply sub_eq_iff_eq_add'.mpr
    symm
    apply intervalIntegral.integral_add_adjacent_intervals
    · apply hf.mono_set
      rw [uIcc_of_le ha, uIcc_of_le hh]
      exact Icc_subset_Icc_right hy
    · apply hf.mono_set
      rw [uIcc_of_le hv, uIcc_of_le hh]
      exact Icc_subset_Icc ha (min_le_left _ _)
  · simp [Set.indicator, hy]

omit [NeZero R] in
private theorem summed (hr : 2 ≤ r) (D : ℝ) (hD : 0 ≤ D)
    (f : Tick r R → (Tick r R → ℝ) → ℝ)
    (hi : ∀ k, Integrable (f k) (clocks r R (-1)))
    (hb : ∀ᵐ z ∂clocks r R (-1), ∀ k, f k z ≤ ratio r k * (D * Real.exp (time z R / 2))) :
    Integrable (fun z => ∑ k, f k z) (clocks r R (-1)) ∧
    (∫ z, ∑ k, f k z ∂clocks r R (-1)) ≤ cost r R * D := by
  have hsum := integrable_finsetSum Finset.univ (fun k _ => hi k)
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨hi',he⟩ := clock_mgf (N := R) (rate hr)
    (show (1:ℝ)/2 < (r:ℝ) + -1 by linarith)
  let q := ∑ k : Tick r R, ratio r k
  have hq : 0 ≤ q := Finset.sum_nonneg fun _ _ => ratio_pos hr _
  refine ⟨hsum, (integral_mono_ae hsum ((hi'.const_mul D).const_mul q) ?_).trans ?_⟩
  · filter_upwards [hb] with z hz
    simp only [q, Finset.sum_mul, one_div, inv_mul_eq_div]
    exact Finset.sum_le_sum fun k _ => hz k
  · rw [integral_const_mul, integral_const_mul, he, cost, mul_right_comm, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (le_abs_self _) hD) hq

theorem Data.paths (H : Data L R s t A B) (hr : 2 ≤ r) (b : ℝ → ℝ≥0)
    (hb : ∀ u ∈ Icc s t, (b u : ℝ≥0∞) < criticalIntensity L ∧ flowTime L (b u) = u)
    (i : (k : Tick r R) → Fin k.val) (hi : ∀ k, (i k).val ≠ 0) :
    let h := t - s
    let source := fun (z : Tick r R → ℝ) =>
      ∑ k : Tick r R,
        letI : NeZero k.val := ⟨by have := (Finset.mem_Ico.mp k.property).1; omega⟩
        if time z k ≤ h then ratio r k *
          ∫ u in time z k..min h (time z (k.val+1)), |error₂ L (i k) (b (t-u))| else 0
    let initial := fun (z : Tick r R → ℝ) =>
      ∑ k : Tick r R,
        letI : NeZero k.val := ⟨by have := (Finset.mem_Ico.mp k.property).1; omega⟩
        if time z k ≤ h ∧ h < time z (k.val+1) then
          ratio r k * |val₂ L (i k) (b s) - cycleConst k| else 0
    Integrable source (clocks r R (-1)) ∧ Integrable initial (clocks r R (-1)) ∧
    (∫ z, source z ∂clocks r R (-1)) ≤ cost r R * (2*A) ∧
    (∫ z, initial z ∂clocks r R (-1)) ≤ cost r R * (Real.exp (-h/2) * B) := by
  intro h source initial
  have hh : 0 ≤ h := sub_nonneg.mpr H.st
  have h2 (k : Tick r R) := hr.trans (Finset.mem_Ico.mp k.property).1
  have hR (k : Tick r R) := (Finset.mem_Ico.mp k.property).2
  let nz (k : Tick r R) : NeZero k.val := ⟨by have := h2 k; omega⟩
  have hi' (k) : i k ≠ 0 := fun he => hi k (by rw [he]; rfl)
  let f (k : Tick r R) (u : ℝ) := |error₂ L (i k) (b (t-u))|
  have hf (k) := H.residual b hb (h2 k) (hR k) (i k) (hi' k)
  have hA := H.apos
  have hB := H.bpos
  have hs : Integrable source (clocks r R (-1)) ∧
      (∫ z, source z ∂clocks r R (-1)) ≤ cost r R * (2*A) := by
    apply summed hr _ (by positivity)
      (fun k z => if time z k ≤ h then ratio r k *
        ∫ u in time z k..min h (time z (k.val+1)), f k u else 0)
      (fun k => piece hr k hh (f k) (hf k).1)
    filter_upwards [ordered hr] with z hz k
    obtain ⟨ha,hab,hb'⟩ := hz k
    split_ifs with hy
    · apply mul_le_mul_of_nonneg_left _ (ratio_pos hr _)
      exact (segment ha (le_min hy hab) (min_le_left _ _) (hf k).1 (hf k).2 hA).trans
        (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
          (div_le_div_of_nonneg_right ((min_le_right _ _).trans hb') (by norm_num))) (by positivity))
    · exact mul_nonneg (ratio_pos hr _) (by positivity)
  let Y (k : Tick r R) := |val₂ L (i k) (b s) - cycleConst k|
  have hj : Integrable initial (clocks r R (-1)) ∧
      (∫ z, initial z ∂clocks r R (-1)) ≤ cost r R * (Real.exp (-h/2)*B) := by
    have := clocks_prob (N := R) (rate hr)
    apply summed hr _ (by positivity) (fun k z =>
      if time z k ≤ h ∧ h < time z (k.val+1) then ratio r k * Y k else 0)
    · intro k
      have hm : MeasurableSet {z : Tick r R → ℝ | time z k ≤ h ∧ h < time z (k.val+1)} :=
        (measurableSet_le (time_meas k) measurable_const).inter
          (measurableSet_lt measurable_const (time_meas (k.val+1)))
      apply ((integrable_const (μ := clocks r R (-1)) (ratio r k * Y k)).indicator hm).congr
      exact ae_of_all _ fun z => by simp [Set.indicator]
    filter_upwards [ordered hr] with z hz k
    split_ifs with hy
    · apply mul_le_mul_of_nonneg_left _ (ratio_pos hr _)
      obtain ⟨hsc,hst⟩ := hb s (left_mem_Icc.mpr H.st)
      have hY : Y k ≤ B := H.ini (b s) (b s).coe_nonneg (by simpa using hsc)
        hst k (h2 k) (hR k).le _ (hi' k)
      rw [mul_comm _ B, mul_assoc, ← Real.exp_add]
      exact hY.trans (le_mul_of_one_le_right hB (Real.one_le_exp_iff.mpr
        (by linarith only [hy.2.trans_le (hz k).2.2])))
    · exact mul_nonneg (ratio_pos hr _) (by positivity)
  exact ⟨hs.1,hj.1,hs.2,hj.2⟩

variable {δ M c₀ T P ν p D : ℝ} {K K' : ℕ → ℝ}

theorem scale (hL : 1 ≤ L) (hLc : ⌈c₀⁻¹⌉₊ ≤ L) (H : EntryHistory L δ M c₀ K K' T)
    {x : ℝ≥0} (hx : (x : ℝ≥0∞) < criticalIntensity L)
    (hs : entryS0 L / 2 ≤ flowTime L x) (ht : flowTime L x ≤ T) :
    0 < flowLambda L x ∧ flowLambda L x ≤ 1 := by
  rcases le_total (entryS0 L) (flowTime L x) with h|h
  · exact Auxiliary242.lambda_le_one hL hLc H hx h ht
  have h0 := H.2 x hx hs h
  have hr : (L : ℝ) ≤ (rangeCount L : ℝ) := by
    exact_mod_cast (by have := two_mul_le_rangeCount L; omega : L ≤ rangeCount L)
  have hrpos : (0 : ℝ) < rangeCount L := by exact_mod_cast rangeCount_pos hL
  have hc : c₀⁻¹ ≤ (rangeCount L : ℝ) :=
    (Nat.le_ceil _).trans (((by exact_mod_cast hLc : (⌈c₀⁻¹⌉₊ : ℝ) ≤ L)).trans hr)
  exact ⟨flowLambda_pos hL (by linarith [h0.2.2.2.1] : (0:ℝ) < x) (by simpa using hx),
    h0.2.2.1.trans (by rw [entryJ, ← div_eq_mul_inv, div_le_one hrpos]; exact hc)⟩

theorem weaken {d C e : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hD : 0 ≤ D) (hC : C ≤ D) (he : p ≤ e) :
    C * d ^ e ≤ D * d ^ p :=
  (mul_le_mul_of_nonneg_right hC (Real.rpow_nonneg hd.le _)).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd1 he) hD)

theorem marks {l : ℕ} [NeZero l] (i : Fin l) (hi : i ≠ 0) :
    ∃ m : Fin 3 → Fin l, 2 ≤ (Finset.univ.image m).card := by
  refine ⟨![0,i,0], Finset.one_lt_card.mpr ⟨0, Finset.mem_image.mpr ⟨0, by simp, rfl⟩,
    i, Finset.mem_image.mpr ⟨1, by simp, rfl⟩, hi.symm⟩⟩

theorem initial_bound {l : ℕ} [NeZero l] (hl : 2 ≤ l) {x : ℝ≥0}
    (hx : (x : ℝ≥0∞) < criticalIntensity L) (hd : 0 < flowLambda L x)
    (hd1 : flowLambda L x ≤ 1) (hν : 0 < ν) {i : Fin l} {m : Fin 3 → Fin l}
    (h : val₂ L i x + normalizedCycleSum L (x : ℝ).toNNReal l (markVector (List.ofFn m))
      ≤ D * flowLambda L x ^ (-ν)) :
    |val₂ L i x - cycleConst l| ≤ (D+6) * flowLambda L x ^ (-ν) := by
  have hxc : ENNReal.ofReal (x : ℝ) < criticalIntensity L := by simpa using hx
  have hn (a : Fin l → ℕ) : 0 ≤ normalizedCycleSum L (x : ℝ).toNNReal l a := by
    rw [Real.toNNReal_coe]
    have hg := flowG_nonneg hxc
    have hc := chiReal_pos hxc
    have hz : 0 ≤ zetaReal L x := div_nonneg ENNReal.toReal_nonneg hc.le
    unfold normalizedCycleSum cycleUnitU
    positivity
  have hv : 0 ≤ val₂ L i x := hn _
  have ht : val₂ L i x ≤ D * flowLambda L x ^ (-ν) :=
    (le_add_of_nonneg_right (hn _)).trans h
  have hl' : (2 : ℝ) ≤ l := by exact_mod_cast hl
  have hk : |cycleConst l| ≤ 6 := by
    have h1 : 1 ≤ ((l : ℝ) - 1) * l * (l + 1) :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le
        (by linarith) (by linarith)) (by linarith)
    unfold cycleConst
    rw [abs_of_nonneg (div_nonneg (by norm_num) (by linarith))]
    exact div_le_self (by norm_num) h1
  rw [add_mul]
  exact (abs_sub _ _).trans (add_le_add (by rwa [abs_of_nonneg hv])
    (hk.trans (le_mul_of_one_le_right (by norm_num)
      (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)))))

@[expose] def window (P ν : ℝ) := 2 * (P + ν + 1)
@[expose] def loss (c₀ ν : ℝ) := (c₀ ^ 2) ^ (-ν)
@[expose] def amplify (D F : ℝ) := 2 * D + (D+6) * F

private theorem decay {d y h : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hc : 0 < c₀) (hν : 0 < ν) (hdy : c₀^2 * d ≤ y)
    (hw : window P ν * Real.log (1/d) ≤ h) :
    Real.exp (-h/2) * y ^ (-ν) ≤ loss c₀ ν * d ^ P := by
  have hy := Real.antitoneOn_rpow_Ioi_of_exponent_nonpos (by linarith : -ν ≤ 0)
    (show c₀^2 * d ∈ Ioi (0:ℝ) from by exact mul_pos (sq_pos_of_pos hc) hd)
    (show y ∈ Ioi (0:ℝ) from (mul_pos (sq_pos_of_pos hc) hd).trans_le hdy) hdy
  dsimp only at hy
  rw [Real.mul_rpow (sq_nonneg _) hd.le] at hy
  apply (mul_le_mul_of_nonneg_left hy (Real.exp_pos (-h/2)).le).trans
  unfold loss
  rw [mul_left_comm, Real.rpow_def_of_pos hd, Real.rpow_def_of_pos hd, ← Real.exp_add]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [Real.exp_le_exp]
  rw [window, one_div, Real.log_inv] at hw
  linarith [Real.log_nonpos hd.le hd1]

private theorem earlier {d y u : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (hy : 0 < y) (hy1 : y ≤ 1) (hu : 0 ≤ u) (hp : 0 < p) (hp1 : p ≤ 1)
    (hP : 0 < P) (hν : 0 < ν)
    (hw : u ≤ window P ν * Real.log (1/d) → y ≤ 2*d) :
    y ^ p ≤ 2 * d ^ p * Real.exp (u/2) := by
  have he := Real.one_le_exp_iff.mpr (div_nonneg hu (by norm_num : (0:ℝ) ≤ 2))
  by_cases h : u ≤ window P ν * Real.log (1/d)
  · apply (Real.rpow_le_rpow hy.le (hw h) hp.le).trans
    rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) hd.le]
    exact (mul_le_mul_of_nonneg_right (Real.rpow_le_self_of_one_le (by norm_num) hp1)
      (by positivity)).trans (le_mul_of_one_le_right (by positivity) he)
  · have hu' := not_le.mp h
    rw [window, one_div, Real.log_inv] at hu'
    have hn := Real.log_nonpos hd.le hd1
    have h1 : 1 ≤ d * Real.exp (u/2) := by
      rw [← Real.exp_log hd, ← Real.exp_add, Real.one_le_exp_iff]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos (add_pos hP hν).le hn]
    apply (Real.rpow_le_one hy.le hy1 hp.le).trans
    exact h1.trans (mul_le_mul_of_nonneg_right ((Real.self_le_rpow_of_le_one hd.le hd1 hp1).trans
      (le_mul_of_one_le_left (by positivity) (by norm_num))) (by positivity))

structure Control (L R : ℕ) [NeZero R] (x : ℝ≥0) (p D : ℝ) : Prop where
  top : ∀ i : Fin R, i ≠ 0 → |val₂ L i x - cycleConst R| ≤ D * flowLambda L x ^ p
  eqn : ∀ (l : ℕ) [NeZero l], 2 ≤ l → l ≤ R → ∀ i : Fin l, i ≠ 0 →
    DifferentiableAt ℝ (val₂ L i) x ∧ |error₂ L i x| ≤ D * flowLambda L x ^ p

@[expose] def finalC (r R : ℕ) (D F : ℝ) :=
  max F (max (gain R r * amplify D F) (max (cost r R * 2 * amplify D F) (cost r R * (D+6))))

theorem finish [NeZero r] (hr : 2 ≤ r) (hrR : r ≤ R)
    (hL : 1 ≤ L) (hLc : ⌈c₀⁻¹⌉₊ ≤ L) (H : EntryHistory L δ M c₀ K K' T)
    (hc : 0 < c₀) (hν : 0 < ν) (hP : 0 < P) (hp : 0 < p) (hp1 : p ≤ 1)
    (hpP : p ≤ P) (hD : 0 < D) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hβs : entryS0 L ≤ flowTime L β) (hT : flowTime L β ≤ T)
    (hw : window P ν * Real.log (1 / flowLambda L β) ≤ flowTime L β - entryS0 L / 2)
    (hw' : ∀ x : ℝ≥0, x ≤ β →
      flowTime L β - flowTime L x ≤ window P ν * Real.log (1 / flowLambda L β) →
      flowLambda L x ≤ 2 * flowLambda L β)
    (recurrence : ∀ l : ℕ, 2 ≤ l → l ≤ R →
      ((l : ℝ) - 1) * cycleConst l = ((l : ℝ) + 2) * cycleConst (l+1))
    (ctrl : ∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L →
      flowTime L x ∈ Icc (entryS0 L / 2) (flowTime L β) → Control L R x p D)
    (ini : ∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L →
      flowTime L x = entryS0 L / 2 → ∀ (l : ℕ) [NeZero l], 2 ≤ l → l ≤ R →
      ∀ i : Fin l, i ≠ 0 → |val₂ L i x - cycleConst l| ≤ (D+6) * flowLambda L x ^ (-ν)) :
    let s := entryS0 L / 2
    let t := flowTime L β
    let d := flowLambda L β
    let C := finalC r R D (loss c₀ ν)
    let h := t - s
    ((r : ℝ) - 1) * cycleConst r = ((r : ℝ) + 2) * cycleConst (r + 1) ∧
    (∀ i : Fin r, i ≠ 0 → |val₂ L i β - cycleConst r| ≤ C * d ^ p) ∧
    (∀ x : ℝ≥0, (x : ℝ≥0∞) < criticalIntensity L → flowTime L x = s →
      Real.exp (-h / 2) * flowLambda L x ^ (-ν) ≤ C * d ^ P) ∧
    ∀ b : ℝ → ℝ≥0,
      (∀ u ∈ Icc s t, (b u : ℝ≥0∞) < criticalIntensity L ∧ flowTime L (b u) = u) →
    ∀ i : (k : Tick r R) → Fin k.val, (∀ k, (i k).val ≠ 0) →
    let source := fun (z : Tick r R → ℝ) =>
      ∑ k : Tick r R,
        letI : NeZero k.val := ⟨by have := (Finset.mem_Ico.mp k.property).1; omega⟩
        if time z k ≤ h then ratio r k *
          ∫ u in time z k..min h (time z (k.val+1)), |error₂ L (i k) (b (t-u))| else 0
    let initial := fun (z : Tick r R → ℝ) =>
      ∑ k : Tick r R,
        letI : NeZero k.val := ⟨by have := (Finset.mem_Ico.mp k.property).1; omega⟩
        if time z k ≤ h ∧ h < time z (k.val+1) then
          ratio r k * |val₂ L (i k) (b s) - cycleConst k| else 0
    Integrable source (clocks r R (-1)) ∧ Integrable initial (clocks r R (-1)) ∧
    (∫ z, source z ∂clocks r R (-1)) ≤ C * d ^ p ∧
    (∫ z, initial z ∂clocks r R (-1)) ≤ C * Real.exp (-h/2) * flowLambda L (b s) ^ (-ν) := by
  intro s t d C h
  have hs : 0 < s := by unfold s; linarith [Auxiliary269.one_le_entryS0 hL]
  have hst : s ≤ t := by unfold s t; linarith [Auxiliary269.one_le_entryS0 hL]
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hd : 0 < d ∧ d ≤ 1 := Auxiliary242.lambda_le_one hL hLc H hβ hβs hT
  have hd0 := hd.1
  have hF : 0 < loss c₀ ν := by unfold loss; positivity
  let A := amplify D (loss c₀ ν) * d ^ p
  have hA : 0 ≤ A := by unfold A amplify; positivity
  obtain ⟨x₀,hx₀,he₀⟩ := Auxiliary774.exists_time hL le_rfl β.coe_nonneg hβ'
    ((Auxiliary774.flowTime_zero L).le.trans hs.le) hst
  have hx₀' := (ENNReal.ofReal_le_ofReal hx₀.2).trans_lt hβ'
  have huniq (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x < criticalIntensity L)
      (he : flowTime L x = s) : x = x₀ :=
    le_antisymm (Auxiliary774.le_of_flowTime_le hL hxc hx₀.1 (he.trans he₀.symm).le)
      (Auxiliary774.le_of_flowTime_le hL hx₀' hx (he₀.trans he.symm).le)
  have hdec (x : ℝ≥0) (hx : (x : ℝ≥0∞) < criticalIntensity L) (he : flowTime L x = s) :
      Real.exp (-h/2) * flowLambda L x ^ (-ν) ≤ loss c₀ ν * d ^ P := by
    apply decay hd.1 hd.2 hc hν _ hw
    have hl := (H.2 x hx he.ge (by rw [he]; unfold s; linarith [Auxiliary269.one_le_entryS0 hL])).2.1
    apply le_trans _ hl
    have hu := (Auxiliary269.lambda_le_of_stopped hL H hβ hβs hT).2
    apply (mul_le_mul_of_nonneg_left hu (sq_nonneg c₀)).trans
    field_simp
    exact le_rfl
  let B := (D+6) * flowLambda L x₀ ^ (-ν)
  have hdx := flowLambda_pos hL (show 0 < x₀ by
    exact hx₀.1.lt_of_ne fun e => hs.ne (by rw [← he₀, ← e, Auxiliary774.flowTime_zero])) hx₀'
  have hB : 0 ≤ B := by unfold B; positivity
  have hsB : B ≤ env A t s := by
    have hdec' : Real.exp (-h/2) * flowLambda L x₀ ^ (-ν) ≤ loss c₀ ν * d ^ P :=
      hdec ⟨x₀,hx₀.1⟩ ((ENNReal.ofReal_coe_nnreal (p := ⟨x₀,hx₀.1⟩)).symm.trans_lt hx₀') he₀
    rw [neg_div, Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at hdec'
    have hp' := Real.rpow_le_rpow_of_exponent_ge hd.1 hd.2 hpP
    apply (mul_le_mul_of_nonneg_left hdec' (by positivity : 0 ≤ D+6)).trans
    unfold env A amplify
    dsimp only [h]
    linarith only [mul_le_mul_of_nonneg_left hp'
      (show 0 ≤ (D+6) * Real.exp ((t-s)/2) * loss c₀ ν by positivity),
      show 0 ≤ D * d ^ p * Real.exp ((t-s)/2) by positivity]
  have hctrl (x : ℝ) (hx : 0 ≤ x) (hxc : ENNReal.ofReal x < criticalIntensity L)
      (ht : flowTime L x ∈ Icc s t) :
      Control L R ⟨x,hx⟩ p D ∧ D * flowLambda L x ^ p ≤ env A t (flowTime L x) := by
    let y : ℝ≥0 := ⟨x,hx⟩
    have hy : (y : ℝ≥0∞) < criticalIntensity L := (ENNReal.ofReal_coe_nnreal (p := y)).symm.trans_lt hxc
    refine ⟨ctrl y hy ht, ?_⟩
    obtain ⟨hy0,hy1⟩ := scale hL hLc H hy ht.1 (ht.2.trans hT)
    have hyβ : y ≤ β := Auxiliary774.le_of_flowTime_le hL hxc β.coe_nonneg ht.2
    have hh := earlier hd.1 hd.2 hy0 hy1 (sub_nonneg.mpr ht.2) hp hp1 hP hν (hw' y hyβ)
    apply (mul_le_mul_of_nonneg_left hh hD.le).trans
    unfold env A amplify
    linarith only [show 0 ≤ (D+6) * loss c₀ ν * d ^ p * Real.exp ((t-flowTime L x)/2)
      by positivity]
  have H' : Data L R s t A B := by
    refine ⟨hL,hs,hst,hA,hB,recurrence,?_,?_,?_,hsB⟩
    · intro x hx hc' ht i hi
      obtain ⟨h1,h2⟩ := hctrl x hx hc' ht
      exact (h1.top i hi).trans h2
    · intro x hx hc' ht l _ hl hlR i hi
      obtain ⟨h1,h2⟩ := hctrl x hx hc' ht
      obtain ⟨h3,h4⟩ := h1.eqn l hl hlR i hi
      exact ⟨h3,h4.trans h2⟩
    · intro x hx hc' he
      unfold B
      rw [← huniq x hx hc' he]
      exact ini ⟨x,hx⟩ ((ENNReal.ofReal_coe_nnreal (p := ⟨x,hx⟩)).symm.trans_lt hc') he
  have hCs : loss c₀ ν ≤ C ∧ gain R r * amplify D (loss c₀ ν) ≤ C ∧
      cost r R * 2 * amplify D (loss c₀ ν) ≤ C ∧ cost r R * (D+6) ≤ C := by
    simpa only [finalC, max_le_iff] using (show finalC r R D (loss c₀ ν) ≤ C from le_rfl)
  refine ⟨recurrence r hr hrR, ?_, ?_, ?_⟩
  · intro i hi
    apply (H'.bound hr hrR i hi β β.coe_nonneg hβ' (right_mem_Icc.mpr hst)).trans
    change gain R r * env A t t ≤ _
    simpa only [env, sub_self, zero_div, Real.exp_zero, mul_one, A, mul_assoc] using
      mul_le_mul_of_nonneg_right hCs.2.1 (Real.rpow_nonneg hd0.le p)
  · intro x hx he
    exact (hdec x hx he).trans (mul_le_mul_of_nonneg_right hCs.1 (by positivity))
  · intro b hb i hi source initial
    obtain ⟨hs',hi',h1,h2⟩ := H'.paths hr b hb i hi
    refine ⟨hs', hi', h1.trans ?_, h2.trans ?_⟩
    · simpa only [A, mul_assoc] using mul_le_mul_of_nonneg_right hCs.2.2.1
        (Real.rpow_nonneg hd0.le p)
    · obtain ⟨hy,he⟩ := hb s (left_mem_Icc.mpr hst)
      rw [huniq (b s) (b s).coe_nonneg (by simpa using hy) he]
      unfold B
      dsimp only [h]
      linarith only [mul_le_mul_of_nonneg_right hCs.2.2.2
        (show 0 ≤ Real.exp (-(t-s)/2) * flowLambda L x₀ ^ (-ν) by positivity)]

theorem minPos {ι : Type} [Fintype ι] [Nonempty ι] {f : ι → ℝ}
    (hf : ∀ i, 0 < f i) : ∃ m : ℝ, 0 < m ∧ ∀ i, m ≤ f i := by
  obtain ⟨i,_,hi⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  exact ⟨f i,hf i,fun j => hi j (Finset.mem_univ _)⟩

end
end Auxiliary410
end Z6
