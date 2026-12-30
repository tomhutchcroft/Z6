module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec9

/-!
# Critical distance and log time

We evaluate the exponential tail using l'Hôpital's rule and the derivative of the inverse
intensity provided by the distance integral hypothesis.
-/

public section

open Filter MeasureTheory UnitAddTorus Asymptotics
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ContDiff RealInnerProductSpace

namespace Z6

/-- If the negative derivative of a vanishing tail is asymptotic to a
power times a decaying exponential, the tail has the same equivalent. -/
private theorem distance_tail_equiv {d f : ℝ → ℝ} {p c : ℝ} (hc : 0 < c)
    (hd : Tendsto d atTop (𝓝 0))
    (hd' : ∀ᶠ t in atTop, HasDerivAt d (-f t) t)
    (hf : f ~[atTop] (fun t => t ^ p * Real.exp (-t) / c)) :
    d ~[atTop] (fun t => t ^ p * Real.exp (-t) / c) := by
  let m (t : ℝ) := t ^ p * Real.exp (-t) / c
  let r (t : ℝ) := 1 - p / t
  have hm : Tendsto m atTop (𝓝 0) := by
    simpa [m] using
      (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero p 1 zero_lt_one).div_const c
  have hr : Tendsto r atTop (𝓝 1) := by
    simpa [r] using
      ((tendsto_const_nhds (x := p)).div_atTop (tendsto_id (α := ℝ))).const_sub 1
  have hm' : ∀ᶠ t in atTop, HasDerivAt m (r t * -m t) t := by
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    have ht' := hasDerivAt_id' t
    have h := ((ht'.rpow_const (p := p) (Or.inl ht.ne')).mul ht'.neg.exp).div_const c
    rw [Real.rpow_sub_one ht.ne'] at h
    convert h using 1
    simp only [r, m, Pi.neg_apply]
    ring
  have hne : ∀ᶠ t in atTop, r t * -m t ≠ 0 := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), hr.eventually (lt_mem_nhds zero_lt_one)]
      with t ht ht'
    have hmpos : 0 < m t := by unfold m; positivity
    exact mul_ne_zero (ne_of_gt ht') (neg_ne_zero.mpr hmpos.ne')
  have he : (fun t => r t * -m t) ~[atTop] (fun t => -m t) :=
    isEquivalent_iff_exists_eq_mul.mpr ⟨r, hr, EventuallyEq.rfl⟩
  apply isEquivalent_of_tendsto_one
  exact HasDerivAt.lhopital_zero_atTop hd' hm' hne hd hm
    ((isEquivalent_iff_tendsto_one hne).mp (hf.neg.trans he.symm))

/-- Taking logs removes the exponential. The power and the relative
error contribute terms sublinear in time. -/
private theorem log_distance_equiv {d : ℝ → ℝ} {p c : ℝ} (hc : 0 < c)
    (hd : d ~[atTop] (fun t => t ^ p * Real.exp (-t) / c)) :
    (fun t => t) ~[atTop] (fun t => |Real.log (d t)|) := by
  obtain ⟨a, ha, he⟩ := hd.exists_eq_mul
  have hlog : Tendsto (fun t => Real.log (d t) / t) atTop (𝓝 (-1)) := by
    have ha' := ((ha.log one_ne_zero).sub_const (Real.log c)).div_atTop tendsto_id
    have hp := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.const_mul p
    have hlim := (ha'.add hp).sub_const 1
    simp only [mul_zero, add_zero, zero_sub] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop (0 : ℝ), ha.eventually (lt_mem_nhds zero_lt_one), he]
      with t ht hat het
    have ht' := Real.rpow_pos_of_pos ht p
    have ha0 : 0 < a t := hat
    rw [het, Pi.mul_apply, Real.log_mul ha0.ne' (by positivity),
      Real.log_div (by positivity) hc.ne', Real.log_mul ht'.ne' (Real.exp_pos _).ne',
      Real.log_rpow ht, Real.log_exp, id_eq]
    field_simp
    ring
  symm
  apply isEquivalent_of_tendsto_one
  refine (show Tendsto (fun t => |Real.log (d t) / t|) atTop (𝓝 1) by
    simpa using hlog.abs).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [abs_div, abs_of_pos ht]
  rfl

/-- A continuous inverse on a time ray that approaches the critical
point from below covers a whole left neighborhood of that point. -/
private theorem inverse_near_endpoint {βc : ℝ≥0} {B : ℝ → ℝ≥0} {T : ℝ≥0 → ℝ}
    (hsub : ∀ t, B t < βc) (hlim : Tendsto B atTop (𝓝 βc))
    (hT : ∀ t ≥ 0, T (B t) = t) {s₀ : ℝ}
    (hcont : ∀ t ≥ s₀, ContinuousAt (fun s => (B s : ℝ)) t) :
    ∀ᶠ β in 𝓝[<] βc, B (T β) = β := by
  let u := max 0 s₀
  filter_upwards [mem_nhdsWithin_of_mem_nhds (lt_mem_nhds (hsub u)),
    self_mem_nhdsWithin] with β hlo hhi
  have hβ : β < βc := hhi
  obtain ⟨v, huv, hv⟩ := ((eventually_ge_atTop u).and
    (hlim.eventually (lt_mem_nhds hβ))).exists
  have hc : ContinuousOn (fun t => (B t : ℝ)) (Set.Icc u v) :=
    fun t ht => (hcont t ((le_max_right _ _).trans ht.1)).continuousWithinAt
  have hmem : (β : ℝ) ∈ Set.Icc (B u : ℝ) (B v : ℝ) :=
    ⟨NNReal.coe_le_coe.mpr (le_of_lt hlo), NNReal.coe_le_coe.mpr (le_of_lt hv)⟩
  obtain ⟨t, ht, he⟩ := intermediate_value_Icc huv hc hmem
  have he' : B t = β := NNReal.eq he
  rw [← he', hT t ((le_max_left _ _).trans ht.1)]

/-- Express the inverse intensity derivative using the amplitude of G. -/
private theorem integrand_equiv {G : ℝ → ℝ} {p c : ℝ}
    (hg : G ~[atTop] (fun t => c * t ^ (-p))) :
    (fun t => Real.exp (-t) / G t) ~[atTop] (fun t => t ^ p * Real.exp (-t) / c) := by
  have hexp : (fun t : ℝ => Real.exp (-t)) ~[atTop] (fun t => Real.exp (-t)) :=
    IsEquivalent.refl
  refine (hexp.div hg).congr_right ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [Pi.div_apply, Real.rpow_neg ht.le, div_eq_mul_inv, mul_inv, inv_inv]
  ring

/-- The integral hypothesis supplies the inverse, its derivative and its limit. The amplitude
hypothesis supplies the endpoint regularity, divergence of log time and the power law for the
derivative's denominator. -/
theorem critical_distance_and_log_time_asymptotics_of_inputs
    (h_critical_distance_integral_in_log_time :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ b : ℝ≥0 → ℝ≥0,
        (∀ s : ℝ≥0, b s < βc ∧ flowTime L (b s) = s) ∧
        let β (s : ℝ) : ℝ := (b s.toNNReal : ℝ)
        let integrand (s : ℝ) := Real.exp (-s) / flowG L (β s)
        (∀ s ≥ entryS0 L, 0 < flowG L (β s)) ∧
        ∀ t ≥ entryS0 L,
          HasDerivAt β (integrand t) t ∧ IntegrableOn integrand (Set.Ioi t) ∧
          (βc : ℝ) - β t = ∫ s in Set.Ioi t, integrand s)
    (h_three_positive_log_time_amplitudes :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      ∃ cG cV cS : ℝ, 0 < cG ∧ 0 < cV ∧ 0 < cS ∧
        let F := 𝓝[<] βc
        (∀ᶠ β : ℝ≥0 in F, DifferentiableAt ℝ (chiReal L) (β : ℝ)) ∧
        Tendsto (fun β : ℝ≥0 => flowTime L β) F atTop ∧
        (fun β : ℝ≥0 => flowG L β) ~[F]
          (fun β => cG * flowTime L β ^ (-(2 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowV L β) ~[F]
          (fun β => cV * flowTime L β ^ (-(4 / 7) : ℝ)) ∧
        (fun β : ℝ≥0 => flowS L β) ~[F]
          (fun β => cS * flowTime L β ^ (-(1 / 21) : ℝ)) ∧
        (fun β : ℝ≥0 => flowLambda L β) ~[F] (fun β => 2 / (21 * flowTime L β)) ∧
        continuumC4 * (cV ^ 2 / cS ^ 3) = 2 / 21) :
    ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
      ∃ βc : ℝ≥0, criticalIntensity L = βc ∧ 0 < βc ∧
      let F := 𝓝[<] βc
      let ε (β : ℝ≥0) := (βc : ℝ) - (β : ℝ)
      (∀ᶠ β : ℝ≥0 in F, 0 < flowG L β ∧ DifferentiableAt ℝ (chiReal L) (β : ℝ)) ∧
      (fun β : ℝ≥0 => ε β) ~[F] (fun β => Real.exp (-flowTime L β) / flowG L β) ∧
      (fun β : ℝ≥0 => flowTime L β) ~[F] (fun β => |Real.log (ε β)|) := by
  obtain ⟨L₁, hL₁, h₁⟩ := h_critical_distance_integral_in_log_time
  obtain ⟨L₂, _, h₂⟩ := h_three_positive_log_time_amplitudes
  refine ⟨max L₁ L₂, hL₁.trans (le_max_left _ _), ?_⟩
  intro L hL
  obtain ⟨βc, hcrit, hc, b, hb, hpos, hint⟩ := h₁ L ((le_max_left _ _).trans hL)
  obtain ⟨βc', hcrit', _, c, _, _, hcG, _, _, hdiff, htime, hG, _⟩ :=
    h₂ L ((le_max_right _ _).trans hL)
  have heq : βc' = βc := ENNReal.coe_injective (hcrit'.symm.trans hcrit)
  subst βc'
  refine ⟨βc, hcrit, hc, ?_⟩
  let B (t : ℝ) := b t.toNNReal
  let T (β : ℝ≥0) := flowTime L β
  let G (t : ℝ) := flowG L (B t)
  let d (t : ℝ) := (βc : ℝ) - (B t : ℝ)
  let f (t : ℝ) := Real.exp (-t) / G t
  have hsub (t : ℝ) : B t < βc := (hb _).1
  have hT (t : ℝ) (ht : 0 ≤ t) : T (B t) = t :=
    (hb _).2.trans (Real.coe_toNNReal _ ht)
  -- The tail identity gives the endpoint of the inverse curve.
  have hd : Tendsto d atTop (𝓝 0) := by
    refine (tendsto_integral_Ioi_zero (μ := volume) (f := f) tendsto_id).congr' ?_
    filter_upwards [eventually_ge_atTop (entryS0 L)] with t ht
    exact (hint t ht).2.2.symm
  have hlim : Tendsto B atTop (𝓝 βc) := by
    apply NNReal.tendsto_coe.mp
    simpa [d] using hd.const_sub (βc : ℝ)
  have hleft : Tendsto B atTop (𝓝[<] βc) :=
    tendsto_nhdsWithin_iff.mpr ⟨hlim, Eventually.of_forall hsub⟩
  have hinv := inverse_near_endpoint hsub hlim hT (s₀ := entryS0 L)
    (fun t ht => (hint t ht).1.continuousAt)
  have hpos' : ∀ᶠ β : ℝ≥0 in 𝓝[<] βc, 0 < flowG L β := by
    filter_upwards [hinv, htime.eventually (eventually_ge_atTop (entryS0 L))] with β he ht
    have hp : 0 < flowG L (B (T β)) := hpos _ ht
    rwa [he] at hp
  refine ⟨hpos'.and hdiff, ?_⟩
  -- Pull the amplitude back to time, then evaluate the tail.
  have hg : G ~[atTop] (fun t => c * t ^ (-(2 / 7) : ℝ)) := by
    refine (hG.comp_tendsto hleft).congr_right ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    change c * T (B t) ^ (-(2 / 7) : ℝ) = _
    rw [hT t ht]
  have hf := integrand_equiv hg
  have hd' : ∀ᶠ t in atTop, HasDerivAt d (-f t) t := by
    filter_upwards [eventually_ge_atTop (entryS0 L)] with t ht
    exact (hint t ht).1.const_sub (βc : ℝ)
  have hm := distance_tail_equiv hcG hd hd' hf
  have hdist : d ~[atTop] f := hm.trans hf.symm
  have hlog := log_distance_equiv hcG hm
  -- Transfer both equivalents to subcritical intensity.
  constructor
  · refine ((hdist.comp_tendsto htime).congr_left ?_).congr_right ?_
    · filter_upwards [hinv] with β he
      change (βc : ℝ) - (B (T β) : ℝ) = _
      rw [he]
    · filter_upwards [hinv] with β he
      change Real.exp (-T β) / flowG L (B (T β)) = _
      rw [he]
  · refine (hlog.comp_tendsto htime).congr_right ?_
    filter_upwards [hinv] with β he
    change |Real.log ((βc : ℝ) - (B (T β) : ℝ))| = _
    rw [he]

end Z6
