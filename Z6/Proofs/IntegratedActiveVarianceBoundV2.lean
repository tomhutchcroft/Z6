module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.MarkResidualAndKernelIdentities
import Z6.Common.FlowRatesContinuous
import Z6.Proofs.EntryStoppedFourierEnvelopeFromLogisticAux2
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.VarianceEvolutionContDiffOn

/-!
# Integration of the active variance estimate

Use the stopped window ending at the observation time, truncated at entry. Its forcing is bounded
by a constant times the terminal coupling to the desired power. An exponential comparison absorbs
the provisional bound over a full window.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1306

private theorem step {d h v w A r F : ℝ} (hh : 0 < h) (hdh : d * h ≤ 1)
    (hA : 0 ≤ A) (hv : v ≤ F + A * Real.exp r)
    (hw : (w - v) / h + d * v ≤ d * F) :
    w ≤ F + A * Real.exp (r + -(d * h)) := by
  have he : 1 - d * h ≤ Real.exp (-(d * h)) := by
    linarith [Real.add_one_le_exp (-(d * h))]
  have hi := (div_le_iff₀ hh).mp (le_sub_iff_add_le.mpr hw)
  calc
    w ≤ (1 - d * h) * v + d * F * h := by linarith
    _ ≤ (1 - d * h) * (F + A * Real.exp r) + d * F * h :=
      add_le_add_left (mul_le_mul_of_nonneg_left hv (sub_nonneg.mpr hdh)) _
    _ = F + A * Real.exp r * (1 - d * h) := by ring
    _ ≤ F + A * Real.exp (r + -(d * h)) := by
      rw [Real.exp_add, ← mul_assoc]
      exact add_le_add_right (mul_le_mul_of_nonneg_left he (by positivity)) _

-- A strict upper Dini bound gives forward invariance of the exponential barrier.
-- Closedness passes the comparison to left limits, including the final endpoint.
private theorem compare {s t d F : ℝ}
    {τ a : ℝ → ℝ} (hst : s ≤ t) (ht : ContinuousOn τ (Icc s t))
    (hm : StrictMonoOn τ (Icc s t)) (hF : 0 ≤ F) (ha : 0 ≤ a s)
    (hc : ∀ g : ℝ → ℝ, ContinuousOn g (Icc s t) →
      IsClosed ({x | a x ≤ g x} ∩ Icc s t))
    (hD : ∀ x ∈ Ico s t, ∀ᶠ y in 𝓝[>] x,
      (a y - a x) / (τ y - τ x) + d * a x ≤ d * F) :
    a t ≤ F + a s * Real.exp (-d * (τ t - τ s)) := by
  let g := fun x => F + a s * Real.exp (-d * (τ x - τ s))
  have hg : ContinuousOn g (Icc s t) :=
    continuousOn_const.add (continuousOn_const.mul
      (continuousOn_const.mul (ht.sub continuousOn_const)).rexp)
  have hs : a s ≤ g s := by simpa [g] using hF
  refine (hc g hg).Icc_subset_of_forall_mem_nhdsWithin hs ?_ (right_mem_Icc.mpr hst)
  rintro x ⟨(hx : a x ≤ g x), hxs, hxt⟩
  have hxI : x ∈ Icc s t := ⟨hxs, hxt.le⟩
  have hi : Icc s t ∈ 𝓝[>] x := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hxt)]
      with y hxy hyt using ⟨hxs.trans (le_of_lt hxy), le_of_lt hyt⟩
  have hlim : Tendsto (fun y => d * (τ y - τ x)) (𝓝[>] x) (𝓝 (d * (τ x - τ x))) :=
    tendsto_const_nhds.mul
      (((ht x hxI).mono_of_mem_nhdsWithin hi).tendsto.sub tendsto_const_nhds)
  filter_upwards [hi, self_mem_nhdsWithin, hlim.eventually (gt_mem_nhds
    (show d * (τ x - τ x) < 1 by simp)), hD x ⟨hxs, hxt⟩] with y hy hxy hsmall hdy
  change a y ≤ F + a s * Real.exp (-d * (τ y - τ s))
  rw [show -d * (τ y - τ s) = -d * (τ x - τ s) + -(d * (τ y - τ x)) by ring]
  exact step (sub_pos.mpr (hm hxI hy hxy)) (le_of_lt hsmall) ha hx hdy

private noncomputable abbrev p : ℝ := 1 + ((1 / 250 : ℝ) / 8) / 4

private noncomputable def excess (L : ℕ) (K₀ x : ℝ) (θ : UnitAddTorus (Fin 6)) :=
  max ((markVariance L x.toNNReal θ).toReal - K₀ * flowLambda L x ^ 2) 0

private noncomputable def active (L : ℕ) (K₀ x : ℝ) := ⨆ θ, excess L K₀ x θ

variable {L : ℕ} {K₀ x s t : ℝ}

private theorem excess_le (hk : 0 < K₀) {B : ℝ} (hB : 0 ≤ B)
    (hb : (⨆ θ, markVariance L x.toNNReal θ) ≤ ENNReal.ofReal B)
    (θ : UnitAddTorus (Fin 6)) : excess L K₀ x θ ≤ B :=
  max_le ((sub_le_self _ (mul_nonneg hk.le (sq_nonneg _))).trans
    (ENNReal.toReal_le_of_le_ofReal hB ((le_iSup _ θ).trans hb))) hB

private theorem le_active (hk : 0 < K₀) (hl : 0 < flowLambda L x)
    (hb : (⨆ θ, markVariance L x.toNNReal θ) ≤ ENNReal.ofReal (flowLambda L x))
    (θ : UnitAddTorus (Fin 6)) : excess L K₀ x θ ≤ active L K₀ x := by
  apply le_ciSup _ θ
  exact ⟨flowLambda L x, forall_mem_range.mpr (excess_le hk hl.le hb)⟩

-- Test a sublevel set against each frequency separately. The provisional bound
-- makes the real supremum finite on the whole interval.
private theorem closed (hL : 1 ≤ L) (hk : 0 < K₀) (hs : 0 < s)
    (ht : ENNReal.ofReal t < criticalIntensity L)
    (hb : ∀ x ∈ Icc s t,
      (⨆ θ, markVariance L x.toNNReal θ) ≤ ENNReal.ofReal (flowLambda L x))
    (g : ℝ → ℝ) (hg : ContinuousOn g (Icc s t)) :
    IsClosed ({x | active L K₀ x ≤ g x} ∩ Icc s t) := by
  have hsc {x} (hx : x ∈ Icc s t) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht
  have hLam : ContinuousOn (flowLambda L) (Icc s t) :=
    (Common.ParametricScore.flowLambda_continuousOn hL).mono fun _ hx =>
      ⟨hs.trans_le hx.1, hsc hx⟩
  have hc (θ : UnitAddTorus (Fin 6)) : ContinuousOn (fun x => excess L K₀ x θ) (Icc s t) := by
    have hv : ContinuousOn (fun x : ℝ => (markVariance L x.toNNReal θ).toReal) (Icc s t) :=
      (mark_variance_evolution_c1 hL (β := t.toNNReal) ht θ).continuousOn.mono fun _ hx =>
        ⟨hs.le.trans hx.1, hsc hx⟩
    exact (hv.sub (continuousOn_const.mul (hLam.pow 2))).sup continuousOn_const
  have he : {x | active L K₀ x ≤ g x} ∩ Icc s t =
      ⋂ θ, {x ∈ Icc s t | excess L K₀ x θ ≤ g x} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq, mem_iInter]
    exact ⟨fun ⟨ha, hx⟩ θ => ⟨hx, (le_active hk (flowLambda_pos hL
      (hs.trans_le hx.1) (hsc hx)) (hb x hx) θ).trans ha⟩,
      fun h => ⟨ciSup_le fun θ => (h θ).2, (h 0).1⟩⟩
  rw [he]
  exact isClosed_iInter fun θ => isClosed_Icc.isClosed_le (hc θ) hg

private theorem sq_le {z : ℝ} (hz : 0 < z) (hz1 : z ≤ 1) : z ^ 2 ≤ z ^ p := by
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_ge hz hz1 (by norm_num [p])

private theorem entry_estimate {c₀ Ce z : ℝ} (hL : 1 ≤ L)
    (hj : entryJ L * entryR L ^ 4 ≤ 1) (hc : 0 < c₀) (hz : 0 < z)
    (hcz : c₀ * entryJ L ≤ 2 * z) :
    Ce * entryJ L ^ 2 * entryR L ^ 2 ≤ |Ce| * (2 / c₀) ^ p * z ^ p := by
  have hj0 := entryJ_pos hL
  have hj1 : entryJ L ≤ 1 :=
    (le_mul_of_one_le_right hj0.le (one_le_pow₀ (one_le_entryR hL))).trans hj
  have hr : entryJ L * entryR L ^ 2 ≤ Real.sqrt (entryJ L) := by
    apply Real.le_sqrt_of_sq_le
    calc
      _ = entryJ L * (entryJ L * entryR L ^ 4) := by ring
      _ ≤ entryJ L := mul_le_of_le_one_right hj0.le hj
  have hjz : entryJ L ≤ 2 / c₀ * z := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hc, mul_comm (entryJ L)]
    exact hcz
  calc
    _ ≤ |Ce| * entryJ L ^ 2 * entryR L ^ 2 := by gcongr; exact le_abs_self _
    _ = |Ce| * (entryJ L * (entryJ L * entryR L ^ 2)) := by ring
    _ ≤ |Ce| * (entryJ L * Real.sqrt (entryJ L)) := by gcongr
    _ = |Ce| * entryJ L ^ (1 + 1 / 2 : ℝ) := by
      rw [Real.rpow_add hj0, Real.rpow_one, Real.sqrt_eq_rpow]
    _ ≤ |Ce| * entryJ L ^ p := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hj0 hj1 (by norm_num [p])) (abs_nonneg _)
    _ ≤ |Ce| * (2 / c₀ * z) ^ p := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow hj0.le hjz (by norm_num [p])) (abs_nonneg _)
    _ = _ := by rw [Real.mul_rpow (by positivity) hz.le, mul_assoc]

-- At entry use the strict variance bound. Over a full window the exponential
-- factor is exactly the terminal coupling, so the provisional bound suffices.
private theorem start_bound {δ M c₀ Ce T d : ℝ} {K K' : ℕ → ℝ}
    (hL : 1 ≤ L) (hj : entryJ L * entryR L ^ 4 ≤ 1)
    (hc : 0 < c₀) (hd : 0 < d) (hk : 0 < K₀)
    (H : EntryHistory L δ M c₀ K K' T) (he : EntryStrictVariance Ce L)
    (hs : 0 ≤ s) (hsc : ENNReal.ofReal s < criticalIntensity L)
    (hst : flowTime L s ≤ flowTime L t)
    (hl : 0 < flowLambda L t) (hl1 : flowLambda L t ≤ 1)
    (hwin : flowLambda L s ≤ 2 * flowLambda L t)
    (hb : (⨆ θ, markVariance L s.toNNReal θ) ≤ ENNReal.ofReal (flowLambda L s))
    (hstart : flowTime L s = entryS0 L ∨
      flowTime L s = flowTime L t - d⁻¹ * Real.log (1 / flowLambda L t)) :
    active L K₀ s * Real.exp (-d * (flowTime L t - flowTime L s)) ≤
      (|Ce| * (2 / c₀) ^ p + 2) * flowLambda L t ^ p := by
  have hq := Real.rpow_pos_of_pos hl p
  rw [add_mul]
  rcases hstart with hs0 | hback
  · have hn : 0 ≤ entryS0 L := sq_nonneg _
    have htime : flowTime L s.toNNReal = entryS0 L := by rw [Real.coe_toNNReal _ hs, hs0]
    have hcoup := (H.2 s.toNNReal hsc (by linarith) htime.le).2.1
    rw [Real.coe_toNNReal _ hs] at hcoup
    have hv := he s.toNNReal hsc (by linarith) htime.le
    have hu := entry_estimate (Ce := Ce) hL hj hc hl (hcoup.trans hwin)
    have hB : 0 ≤ |Ce| * (2 / c₀) ^ p * flowLambda L t ^ p := by positivity
    have ha : active L K₀ s ≤ |Ce| * (2 / c₀) ^ p * flowLambda L t ^ p :=
      ciSup_le (excess_le hk hB ((le_add_self).trans (hv.trans (ENNReal.ofReal_le_ofReal hu))))
    have hx : Real.exp (-d * (flowTime L t - flowTime L s)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hd.le)
        (sub_nonneg.mpr hst))
    exact ((mul_le_mul_of_nonneg_right ha (Real.exp_pos _).le).trans
      (mul_le_of_le_one_right hB hx)).trans
      (le_add_of_nonneg_right (by positivity))
  · have hx : Real.exp (-d * (flowTime L t - flowTime L s)) = flowLambda L t := by
      rw [hback, sub_sub_cancel, ← mul_assoc, neg_mul, mul_inv_cancel₀ hd.ne',
        neg_one_mul, one_div, Real.log_inv, neg_neg, Real.exp_log hl]
    have ha : active L K₀ s ≤ 2 * flowLambda L t :=
      ciSup_le (excess_le hk (by positivity) (hb.trans (ENNReal.ofReal_le_ofReal hwin)))
    rw [hx]
    refine le_add_of_nonneg_of_le (by positivity) ?_
    calc
      _ ≤ 2 * flowLambda L t * flowLambda L t := mul_le_mul_of_nonneg_right ha hl.le
      _ = 2 * flowLambda L t ^ 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (sq_le hl hl1) (by norm_num)

private theorem local_forcing {C d z u : ℝ} (hd : 0 < d) (hC : 0 < C)
    (hz : 0 < z) (hu : 0 < u) (hw : u ≤ 2 * z) :
    C * u ^ p + z ^ p ≤ d * (((C * 2 ^ p + 1) / d) * z ^ p) := by
  have hp : 0 ≤ p := by norm_num [p]
  calc
    _ ≤ C * (2 * z) ^ p + z ^ p := by gcongr
    _ = _ := by rw [Real.mul_rpow (by norm_num) hz.le]; field_simp

private theorem integrate {δ M c₀ Ce T d C : ℝ} {K K' : ℕ → ℝ}
    (hL : 1 ≤ L) (hj : entryJ L * entryR L ^ 4 ≤ 1)
    (hc : 0 < c₀) (hd : 0 < d) (hk : 0 < K₀) (hC : 0 < C)
    (H : EntryHistory L δ M c₀ K K' T) (he : EntryStrictVariance Ce L)
    (ht0 : 0 < t) (ht : ENNReal.ofReal t < criticalIntensity L)
    (hentry : entryS0 L ≤ flowTime L t) (hT : flowTime L t ≤ T)
    (hl1 : flowLambda L t ≤ 1)
    (hw : ∀ x : ℝ, 0 ≤ x → x ≤ t →
      flowTime L t - flowTime L x ≤ d⁻¹ * Real.log (1 / flowLambda L t) →
      flowLambda L x ≤ 2 * flowLambda L t)
    (hD : ∀ x : ℝ, 0 ≤ x → ENNReal.ofReal x < criticalIntensity L →
      entryS0 L ≤ flowTime L x → flowTime L x ≤ T →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ y in 𝓝[>] x,
      (active L K₀ y - active L K₀ x) / (flowTime L y - flowTime L x) + d * active L K₀ x ≤
        C * flowLambda L x ^ p + ε) :
    active L K₀ t ≤
      ((C * 2 ^ p + 1) / d + (|Ce| * (2 / c₀) ^ p + 2)) * flowLambda L t ^ p := by
  have hl := flowLambda_pos hL ht0 ht
  have hq := Real.rpow_pos_of_pos hl p
  let D := d⁻¹ * Real.log (1 / flowLambda L t)
  have hD0 : 0 ≤ D := mul_nonneg (by positivity) (Real.log_nonneg ((one_le_div hl).mpr hl1))
  have h₀ : 0 < entryS0 L := pow_pos (zero_lt_one.trans_le (one_le_entryR hL)) _
  -- Truncate the logarithmic lookback at the entry time.
  obtain ⟨s, hs, htime⟩ := intermediate_value_Icc ht0.le
    (Auxiliary774.flowTime_contOn hL le_rfl ht) (show max (entryS0 L) (flowTime L t - D) ∈
      Icc (flowTime L 0) (flowTime L t) from
        ⟨by rw [Auxiliary774.flowTime_zero]; exact h₀.le.trans (le_max_left _ _),
          max_le hentry (sub_le_self _ hD0)⟩)
  have hs0 : entryS0 L ≤ flowTime L s := htime.symm ▸ le_max_left _ _
  have hspos : 0 < s := hs.1.lt_of_ne fun h => by
    rw [← h, Auxiliary774.flowTime_zero] at hs0
    exact h₀.not_ge hs0
  have hsc {x} (hx : x ∈ Icc s t) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht
  have hm : StrictMonoOn (flowTime L) (Icc s t) := fun _ hx _ hy hxy =>
    Auxiliary774.flowTime_lt_of_lt hL (hs.1.trans hx.1) hxy (hsc hy)
  have hsI := left_mem_Icc.mpr hs.2
  have htI := right_mem_Icc.mpr hs.2
  have hlow {x} (hx : x ∈ Icc s t) : flowTime L s ≤ flowTime L x :=
    hm.monotoneOn hsI hx hx.1
  have hupp {x} (hx : x ∈ Icc s t) : flowTime L x ≤ T :=
    (hm.monotoneOn hx htI hx.2).trans hT
  have hwin {x} (hx : x ∈ Icc s t) : flowLambda L x ≤ 2 * flowLambda L t := by
    apply hw x (hs.1.trans hx.1) hx.2
    have h := hlow hx
    rw [htime] at h
    exact sub_le_comm.mp ((le_max_right _ _).trans h)
  have hb (x) (hx : x ∈ Icc s t) :
      (⨆ θ, markVariance L x.toNNReal θ) ≤ ENNReal.ofReal (flowLambda L x) := by
    have hh : entryS0 L / 2 ≤ flowTime L x := (half_le_self h₀.le).trans (hs0.trans (hlow hx))
    exact le_add_self.trans (H.1.2.2.2 x (hs.1.trans hx.1) (hsc hx) hh (hupp hx)).2.2.2.1
  have ha : 0 ≤ active L K₀ s :=
    (le_max_right _ _).trans (le_active hk (flowLambda_pos hL hspos (hsc hsI)) (hb s hsI) 0)
  have hinit := start_bound hL hj hc hd hk H he hs.1 (hsc hsI) (hlow htI) hl hl1
    (hwin hsI) (hb s hsI) (by rw [htime]; exact max_choice _ _)
  rw [add_mul]
  refine (compare (d := d) hs.2 (Auxiliary774.flowTime_contOn hL hs.1 ht) hm
    (F := ((C * 2 ^ p + 1) / d) * flowLambda L t ^ p) (by positivity) ha
    (closed hL hk hspos ht hb) ?_).trans (add_le_add_right hinit _)
  intro x hx
  have hxI : x ∈ Icc s t := ⟨hx.1, hx.2.le⟩
  have hx0 := hspos.trans_le hx.1
  -- Use the positive terminal power as the slack in every Dini inequality.
  filter_upwards [hD x hx0.le (hsc hxI) (hs0.trans (hlow hxI)) (hupp hxI) _ hq] with y hy
  exact hy.trans (local_forcing hd hC hl (flowLambda_pos hL hx0 (hsc hxI)) (hwin hxI))

private theorem recover {β : ℝ≥0} {B : ℝ} (hL : 1 ≤ L) (hk : 0 < K₀) (hB : 0 < B)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hl : 0 < flowLambda L β) (hl1 : flowLambda L β ≤ 1)
    (hb : (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (flowLambda L β))
    (ha : active L K₀ β ≤ B * flowLambda L β ^ p) :
    active L K₀ β ≤ 2 * (B + K₀) * flowLambda L β ^ p ∧
      eta1 L β + (⨆ θ, markVariance L β θ) ≤
        ENNReal.ofReal (2 * (B + K₀) * flowLambda L β ^ p) := by
  have hq := Real.rpow_pos_of_pos hl p
  have hbound : (⨆ θ, markVariance L β θ) ≤
      ENNReal.ofReal ((B + K₀) * flowLambda L β ^ p) := by
    refine iSup_le fun θ => ?_
    have hf := ((le_iSup (markVariance L β) θ).trans hb).trans_lt ENNReal.ofReal_lt_top
    apply (ENNReal.le_ofReal_iff_toReal_le hf.ne (by positivity)).mpr
    have hb' : (⨆ θ, markVariance L (β : ℝ).toNNReal θ) ≤ ENNReal.ofReal (flowLambda L β) := by
      rwa [Real.toNNReal_coe]
    have h := (le_active hk hl hb' θ).trans ha
    rw [excess, Real.toNNReal_coe] at h
    rw [add_mul]
    exact (sub_le_iff_le_add.mp ((le_max_left _ _).trans h)).trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (sq_le hl hl1) hk.le) _)
  constructor
  · exact ha.trans (mul_le_mul_of_nonneg_right (by linarith) hq.le)
  · have hη := (mark_residual_and_kernel_identities hL hβ 0).2.2.1
    rw [← hη, mul_assoc, two_mul, ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add ((le_iSup _ 0).trans hbound) hbound

private theorem terminal_le_one {β b : ℝ≥0} {d : ℝ} (hL : 1 ≤ L) (hd : 0 < d)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hl : 0 < flowLambda L β)
    (hb : b ≤ β)
    (he : flowTime L b = flowTime L β - d⁻¹ * Real.log (1 / flowLambda L β)) :
    flowLambda L β ≤ 1 := by
  have h := Auxiliary774.flowTime_le_of_le hL b.coe_nonneg (NNReal.coe_le_coe.mpr hb)
    (by simpa using hβ)
  rw [he] at h
  have hnn : 0 ≤ d⁻¹ * Real.log (1 / flowLambda L β) := by linarith
  exact (one_le_div hl).mp ((Real.log_nonneg_iff (by positivity)).mp
    (nonneg_of_mul_nonneg_right hnn (inv_pos.mpr hd)))

end Auxiliary1306
open Auxiliary1306

/-- The entry bound is the strict H4 variance estimate on the quarter-entry interval. The choice of
sufficiently small λ_* is made through the spread threshold. -/
theorem integrated_active_variance_bound_of_inputs_v2
    (h_positive_active_variance_upper_dini_bound :
      ∃ d > (0 : ℝ),
      ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ),
        0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
      ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ K₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
        ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder
            rowTailOrder rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst
            rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
            let lam := flowLambda L β
            let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
            let a (b : ℝ) :=
              ⨆ θ : UnitAddTorus (Fin 6),
                max ((markVariance L b.toNNReal θ).toReal - K₀ * flowLambda L b ^ 2) 0
            (∀ θ : UnitAddTorus (Fin 6), phi L β θ < lam ^ 2 →
              markVariance L β θ ≤ ENNReal.ofReal ((K₀ / 2) * lam ^ 2)) ∧
            ∀ ε : ℝ, 0 < ε → ∀ᶠ b in 𝓝[>] (β : ℝ),
              (a b - a β) / (flowTime L b - flowTime L β) + d * a β ≤
                C * lam ^ (1 + ca) + ε)
    (h_stopped_scale_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          (let Δ := flowTime L βt - entryS0 L
          let lambda₀ := flowLambda L β₀
          let lambdaT := flowLambda L βt
          lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
          (let θ₀ := (3 + δ) / (21 / 2 - δ)
          θ₀ < 0.287 ∧
          flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
          c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
      (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
        |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
        (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
          flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
          flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
        (∀ βs : ℝ≥0, βs ≤ βt →
          flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
          let d := flowLambda L βt
          let ε := Cw * d * Real.log (1 / d)
          let h := flowTime L βt - flowTime L βs
          flowLambda L βs ≤ 2 * d ∧
          |flowG L βs / flowG L βt - 1| ≤ ε ∧
          |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
          |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
        (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
          flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
        c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
        (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
        (let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
        let E := rootBracket L β (fun ω A =>
          ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
              (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
        lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
        p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
        (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := flowG L β * chiReal L β / aβ
        nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ K₀ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        EntryStrictVariance Ce L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          let a (b : ℝ) :=
            ⨆ θ : UnitAddTorus (Fin 6),
              max ((markVariance L b.toNNReal θ).toReal - K₀ * flowLambda L b ^ 2) 0
          (∀ θ : UnitAddTorus (Fin 6), phi L β θ < lam ^ 2 →
            markVariance L β θ ≤ ENNReal.ofReal ((K₀ / 2) * lam ^ 2)) ∧
          a β ≤ C * lam ^ (1 + ca) ∧
          eta1 L β + (⨆ θ : UnitAddTorus (Fin 6), markVariance L β θ) ≤
            ENNReal.ofReal (C * lam ^ (1 + ca)) := by
  obtain ⟨d, hd, hdini⟩ := h_positive_active_variance_upper_dini_bound
  obtain ⟨τe₀, hτe₀, hD0⟩ := hdini δ M c₀ K K' hc₀ hc₀₁ hδ Cb CopAbs rowLoss rowDecay
    rowWindow rowPower rowWidth
  refine ⟨τe₀, hτe₀, ?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae
    rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨K₀, hk, C, hC, La, hA⟩ := hD0 τe hτe hτe' Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
    Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨_, _, _, _, _, _, _, _, Lw, hW⟩ :=
    h_stopped_scale_window d⁻¹ 1 (by positivity) zero_lt_one δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Lj, hj⟩ := eventually_atTop.1
    ((Auxiliary616.tendsto_mul_entryJ_entryR_pow_four 1).eventually (gt_mem_nhds zero_lt_one))
  let B := (C * 2 ^ p + 1) / d + (|Ce| * (2 / c₀) ^ p + 2)
  have hB : 0 < B := by unfold B; positivity
  refine ⟨K₀, hk, 2 * (B + K₀), by positivity, max (max La Lw) (max 1 Lj), ?_⟩
  intro L hL T HS he β hβ ht hT
  have H := HS.1
  obtain ⟨ha, hwin, hL1, hLj⟩ :
      La ≤ L ∧ Lw ≤ L ∧ 1 ≤ L ∧ Lj ≤ L := by omega
  have hsmall : entryJ L * entryR L ^ 4 ≤ 1 := by simpa using (hj L hLj).le
  have hD := hA L ha T HS
  have hwindow := hW L hwin T H
  obtain ⟨_, _, _, hlocal, b, hb, _, hback⟩ := hwindow.2.1 β hβ ht hT
  have hh := (half_le_self (show 0 ≤ entryS0 L from sq_nonneg _)).trans ht
  have hpos : 0 < (β : ℝ) := lt_of_lt_of_le (by norm_num) (hwindow.2.2 β hβ hh hT).1
  have hsc : ENNReal.ofReal β < criticalIntensity L := by simpa using hβ
  have hl := flowLambda_pos hL1 hpos hsc
  have hl1 := terminal_le_one hL1 hd hβ hl hb hback
  have hv : (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (flowLambda L β) := by
    have hv' := (H.1.2.2.2 β hpos.le hsc hh hT).2.2.2.1
    rw [Real.toNNReal_coe] at hv'
    exact le_add_self.trans hv'
  refine ⟨(hD β hβ ht hT).1, recover hL1 hk hB hβ hl hl1 hv ?_⟩
  refine integrate hL1 hsmall hc₀ hd hk hC H he hpos hsc ht hT hl1 ?_ ?_
  · intro x hx hxt hgap
    have hle : x.toNNReal ≤ β := NNReal.coe_le_coe.mp (by rwa [Real.coe_toNNReal _ hx])
    have hu := (hlocal x.toNNReal hle (by rwa [Real.coe_toNNReal _ hx])).1
    rwa [Real.coe_toNNReal _ hx] at hu
  · intro x hx hxc hxs hxT
    have hu := (hD x.toNNReal hxc (by rwa [Real.coe_toNNReal _ hx])
      (by rwa [Real.coe_toNNReal _ hx])).2
    rw [Real.coe_toNNReal _ hx] at hu
    exact hu

end Z6
