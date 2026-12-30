module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Assembly.ChiBijection
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.NormalizedVolumeMomentEvolution
import Z6.Assembly.StoppedScaleWindow
import Z6.Foundations.FlowVariables
import Z6.Assembly.FutureVolumeSprinkling
import Z6.Evolution.FutureSeedVolumeMomentBoundAux
import Z6.Proofs.EventualCrudeVolumeMomentBoundsAux
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2

/-!
# Eventual crude volume moment bounds

The fixed-range first stage of the eventual moment proof.
-/

public section
open MeasureTheory ProbabilityTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology Classical ComplexConjugate
namespace Z6

open Auxiliary1347
private theorem history_hasDerivAt {L : ℕ} {f : ℝ → ℝ} {x : ℝ} (hx : 0 < x) (h : timeDeriv L f x ≠ 0) :
    HasDerivAt f (timeDeriv L f x * derivWithin (flowTime L) (Ici 0) x) x := by
  have hf : derivWithin f (Ici 0) x ≠ 0 := fun hz => h (by simp [timeDeriv, hz])
  have ht : derivWithin (flowTime L) (Ici 0) x ≠ 0 := fun hz => h (by simp [timeDeriv, hz])
  rw [timeDeriv, div_mul_cancel₀ _ ht]
  exact (differentiableWithinAt_of_derivWithin_ne_zero hf).hasDerivWithinAt.hasDerivAt (Ici_mem_nhds hx)

private theorem history_clock_secant {L : ℕ} {a b : ℝ} (hab : a < b) (ha : 0 < a) {f r : ℝ → ℝ}
    (hclock : ∀ x ∈ Icc a b, derivWithin (flowTime L) (Ici 0) x ≠ 0)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (r x * derivWithin (flowTime L) (Ici 0) x) x) :
    ∃ x ∈ Icc a b, f b - f a = (flowTime L b - flowTime L a) * r x := by
  let speed := fun x => derivWithin (flowTime L) (Ici 0) x
  have ht (x : ℝ) (hx : x ∈ Icc a b) : HasDerivAt (flowTime L) (speed x) x :=
    (differentiableWithinAt_of_derivWithin_ne_zero (hclock x hx)).hasDerivWithinAt.hasDerivAt
      (Ici_mem_nhds (ha.trans_le hx.1))
  obtain ⟨x, hx, h⟩ := exists_ratio_hasDerivAt_eq_ratio_slope f (fun x => r x * speed x) hab
    (fun x hx => (hf x hx).continuousAt.continuousWithinAt)
    (fun x hx => hf x (Ioo_subset_Icc_self hx))
    (flowTime L) speed
    (fun x hx => (ht x hx).continuousAt.continuousWithinAt)
    (fun x hx => ht x (Ioo_subset_Icc_self hx))
  have hx' := Ioo_subset_Icc_self hx
  rw [← mul_assoc] at h
  exact ⟨x, hx', (mul_right_cancel₀ (hclock x hx') h).symm⟩
private theorem history_log_ratio {x y E : ℝ} (hx : 0 < x) (hy : 0 < y)
    (hlog : |Real.log x - Real.log y| ≤ E) (hE : E ≤ 1) :
    |x / y - 1| ≤ 2 * E := by
  rw [← Real.exp_log (div_pos hx hy), Real.log_div hx.ne' hy.ne']
  exact (Real.abs_exp_sub_one_le (hlog.trans hE)).trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
private theorem history_log_secant {L : ℕ} {a b C : ℝ} (hab : a ≤ b)
    (ha : 0 < a) (ht : flowTime L a ≤ flowTime L b) {f r : ℝ → ℝ}
    (hclock : ∀ x ∈ Icc a b, derivWithin (flowTime L) (Ici 0) x ≠ 0)
    (hf : ∀ x ∈ Icc a b, HasDerivAt f (r x * derivWithin (flowTime L) (Ici 0) x) x)
    (hr : ∀ x ∈ Icc a b, |r x| ≤ C) :
    |f a - f b| ≤ C * (flowTime L b - flowTime L a) := by
  rcases hab.eq_or_lt with rfl | hab
  · simp
  obtain ⟨x, hx, h⟩ := history_clock_secant hab ha hclock hf
  rw [abs_sub_comm, h, abs_mul, abs_of_nonneg (sub_nonneg.mpr ht), mul_comm C]
  exact mul_le_mul_of_nonneg_left (hr x hx) (sub_nonneg.mpr ht)
private theorem history_rate_bound {r d k δ : ℝ} (hd : 0 < d) (hδ : δ ≤ 1e-5)
    (hk : 1 ≤ k) (hk' : k ≤ 9) (h : |r / d + k| ≤ δ) :
    r ≠ 0 ∧ |r| ≤ 10 * d := by
  obtain ⟨hlo, hhi⟩ := abs_le.mp h
  have hneg : r / d < 0 := by linarith only [hhi, hδ, hk]
  refine ⟨fun hz => by simp [hz] at hneg, (div_le_iff₀ hd).mp ?_⟩
  rw [← abs_of_pos hd, ← abs_div, abs_le]
  constructor <;> linarith only [hlo, hhi, hδ, hk, hk']

private theorem fixed_window {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T : ℝ} {K K' : ℕ → ℝ} (H : EntryHistory L δ M c₀ K K' T)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : Auxiliary71.Sub L t)
    (hs : entryS0 L ≤ flowTime L s) (hT : flowTime L t ≤ T)
    (hsmall : 80 * flowLambda L t * (flowTime L t - flowTime L s) ≤ 1) :
    let d := flowLambda L t
    let h := flowTime L t - flowTime L s
    (∀ x : ℝ≥0, s ≤ x → x ≤ t → flowLambda L x ≤ 2*d) ∧
    |flowG L s / flowG L t - 1| ≤ 40*d*h ∧
    flowV L s ≤ 2 * flowV L t := by
  intro d h
  have ht' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have hspos : 0 < (s : ℝ) := by
    have hentry : 0 < entryS0 L := by
      rw [entryS0]
      exact sq_pos_of_pos (zero_lt_one.trans_le (one_le_entryR hL))
    exact s.coe_nonneg.lt_of_ne fun hzero => by
      rw [← hzero, Auxiliary774.flowTime_zero] at hs
      exact hentry.not_ge hs
  let I := Icc (s : ℝ) (t : ℝ)
  have hpos (x : ℝ) (hx : x ∈ I) : 0 < x := hspos.trans_le hx.1
  have hsub (x : ℝ) (hx : x ∈ I) : ENNReal.ofReal x < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal hx.2).trans_lt ht'
  have hlam (x : ℝ) (hx : x ∈ I) : 0 < flowLambda L x := flowLambda_pos hL (hpos x hx) (hsub x hx)
  have hd : 0 < d := hlam _ ⟨hst, le_rfl⟩
  have hδ := H.1.2.1
  have hhalf : entryS0 L / 2 ≤ entryS0 L := half_le_self (sq_nonneg (entryR L))
  have hPB (x : ℝ) (hx : x ∈ I) := H.1.2.2.2 x (hpos x hx).le (hsub x hx)
      (hhalf.trans (hs.trans (Auxiliary774.flowTime_le_of_le hL hspos.le hx.1 (hsub x hx))))
      ((Auxiliary774.flowTime_le_of_le hL (hpos x hx).le hx.2 ht').trans hT)
  have hclock (x : ℝ) (hx : x ∈ I) : derivWithin (flowTime L) (Ici 0) x ≠ 0 := by
    rw [derivWithin_flowTime (hpos x hx).le (hsub x hx)]
    exact (mul_pos (Auxiliary774.flowG_pos' hL (hpos x hx).le (hsub x hx)) (chiReal_pos (hsub x hx))).ne'
  let r (x : ℝ) := -(timeDeriv L (flowLambda L) x / flowLambda L x ^ 2)
  have hr (x : ℝ) (hx : x ∈ I) : 0 < r x ∧ r x ≤ 11 := by
    have hh := abs_le.mp (hPB x hx).2.2.1
    dsimp [r]
    constructor <;> linarith only [hh.1, hh.2, hδ]
  have hrec (x : ℝ) (hx : x ∈ I) : HasDerivAt (fun y => (flowLambda L y)⁻¹)
        (r x * derivWithin (flowTime L) (Ici 0) x) x := by
    have hn : timeDeriv L (flowLambda L) x ≠ 0 := fun hz => by simpa [r, hz] using (hr x hx).1
    convert (history_hasDerivAt (hpos x hx) hn).fun_inv (hlam x hx).ne' using 1
    dsimp [r]
    ring
  have hgap (x : ℝ) (hx : x ∈ I) : flowTime L t - flowTime L x ≤ h :=
    sub_le_sub_left (Auxiliary774.flowTime_le_of_le hL hspos.le hx.1 (hsub x hx)) _
  have hh : 0 ≤ h := sub_nonneg.mpr (Auxiliary774.flowTime_le_of_le hL hspos.le hst ht')
  have hupper (x : ℝ) (hx : x ∈ I) : flowLambda L x ≤ 2*d := by
    have hI : Icc x (t : ℝ) ⊆ I := Icc_subset_Icc_left hx.1
    have hab := Auxiliary774.flowTime_le_of_le hL (hpos x hx).le hx.2 ht'
    have hbnd := history_log_secant hx.2 (hpos x hx) hab (fun y hy => hclock y (hI hy)) (fun y hy => hrec y (hI hy))
      (fun y hy => (abs_of_pos (hr y (hI hy)).1).le.trans (hr y (hI hy)).2)
    rw [abs_sub_comm] at hbnd
    have hrecip : d⁻¹ - (flowLambda L x)⁻¹ ≤ 11*h :=
      (le_abs_self _).trans (hbnd.trans (mul_le_mul_of_nonneg_left (hgap x hx) (by norm_num)))
    apply (inv_le_inv₀ (by positivity : 0 < 2*d) (hlam x hx)).mp
    have hb : 11*h ≤ d⁻¹ / 2 := by
      rw [inv_eq_one_div, div_div, le_div_iff₀ (by positivity : 0 < d*2)]
      change 80*d*h ≤ 1 at hsmall
      nlinarith only [hsmall, mul_nonneg hd.le hh]
    rw [show (2*d)⁻¹ = d⁻¹ / 2 by ring]
    linarith
  have log_change {f : ℝ → ℝ} (hf : ∀ x ∈ I, timeDeriv L f x ≠ 0 ∧ |timeDeriv L f x| ≤ 10 * flowLambda L x) :
      |f s - f t| ≤ 20*d*h := by
    refine history_log_secant hst hspos (sub_nonneg.mp hh) hclock
      (fun x hx => history_hasDerivAt (hpos x hx) (hf x hx).1) ?_
    intro x hx
    linarith only [(hf x hx).2, hupper x hx]
  have vbound := log_change (f := fun x => Real.log (flowV L x)) fun x hx =>
    history_rate_bound (hlam x hx) hδ (by norm_num) (by norm_num) (hPB x hx).2.1
  have gbound := log_change (f := fun x => Real.log (flowG L x)) fun x hx =>
    history_rate_bound (hlam x hx) hδ (by norm_num) (by norm_num) (hPB x hx).1
  have he : 20*d*h ≤ 1 := by
    change 80*d*h ≤ 1 at hsmall
    linarith only [hsmall, mul_nonneg hd.le hh]
  have hs' := hsub (s : ℝ) ⟨le_rfl, hst⟩
  have hv := history_log_ratio (flowV_pos hs') (flowV_pos ht') vbound he
  have hg := history_log_ratio (Auxiliary774.flowG_pos' hL hspos.le hs') (Auxiliary774.flowG_pos' hL t.coe_nonneg ht') gbound he
  have hl : 40*d*h ≤ 1 := by
    change 80*d*h ≤ 1 at hsmall
    linarith only [hsmall, mul_nonneg hd.le hh]
  refine ⟨fun x hx₁ hx₂ => hupper x ⟨hx₁, hx₂⟩, by linarith only [hg], ?_⟩
  apply (div_le_iff₀ (flowV_pos ht')).mp
  linarith only [(abs_le.mp hv).2, hl]

private noncomputable abbrev lookback (L n : ℕ) (t : ℝ≥0) := 10 * ((n : ℝ) + 2) * Real.log (1 / flowLambda L t)

private structure MomentWindow (L n : ℕ) (S Q : ℝ) (s t : ℝ≥0) : Prop where
  le_terminal : s ≤ t
  entry : entryS0 L ≤ flowTime L s
  time : flowTime L s = flowTime L t - lookback L n t
  susceptibility_ratio : chiReal L s = flowLambda L t ^ (10*(n+2)) * chiReal L t
  coupling_pos : 0 < flowLambda L t
  coupling_le : flowLambda L t ≤ 1
  scale_pos : 0 < flowG L s
  scale_compare : flowG L s ≤ 2 * flowG L t
  error_small : Q * (1+lookback L n t) * Real.sqrt (flowLambda L t / flowG L s ^ 3) ≤ 1/16
  v_lower : -(1/16) ≤ vRate L t
  seed : ∀ i ≤ n, ∀ A : Finset Auxiliary1347.Site, A.Nonempty →
    Auxiliary73.seedU L s t i A ≤ ENNReal.ofReal (S / flowG L s * Auxiliary71.z L t (i+1) +
        S * flowLambda L t ^ (10*(n+2)) / flowG L s ^ (2*i+2) * (1+normalizedVolume L s A ^ i))
  one_end : ∀ i ≤ n, Auxiliary71.moment L t i 0 ≤ ENNReal.ofReal
    ((1+Q*(1+lookback L n t)*Real.sqrt (flowLambda L t / flowG L s ^ 3))*Auxiliary71.z L t (i+1) + Q*flowLambda L t)
  two_ends : ∀ i ≤ n, ∀ j ≤ n, Auxiliary71.moment L t i j ≤ ENNReal.ofReal
    (Q / flowG L s * Auxiliary71.z L t (i+1) * Auxiliary71.z L t (j+1) + Q*flowLambda L t)

private structure FixedRange (L : ℕ) (δ M c₀ c A₀ : ℝ) (K K' : ℕ → ℝ) : Prop where
  history : ∀ T ≥ entryS0 L, EntryHistory L δ M c₀ K K' T
  growth : ∀ b : ℝ≥0, Auxiliary71.Sub L b → entryS0 L ≤ flowTime L b → c * flowLambda L b ^ (0.287 : ℝ) ≤ flowG L b
  scales : ∀ b : ℝ≥0, Auxiliary71.Sub L b → entryS0 L ≤ flowTime L b → 1/2 ≤ (b : ℝ) ∧ (b : ℝ)^2 * flowG L b^2 ≤ flowV L b
  reciprocal : ∀ b : ℝ≥0, Auxiliary71.Sub L b → entryS0 L ≤ flowTime L b → (flowLambda L b)⁻¹ ≤ A₀ + 11 * flowTime L b
  rates : ∀ b : ℝ≥0, Auxiliary71.Sub L b → entryS0 L ≤ flowTime L b →
    |gRate L b| + |vRate L b| + |uRate L b| ≤ 10 * flowLambda L b
  mono : ∀ t : ℝ≥0, Auxiliary71.Sub L t → entryS0 L ≤ flowTime L t →
    ∀ s : ℝ≥0, s ≤ t → entryS0 L ≤ flowTime L s → flowG L t ≤ flowG L s
  variance : ∀ b : ℝ≥0, Auxiliary71.Sub L b → entryS0 L ≤ flowTime L b →
    eta1 L b + eta2 L b + (⨆ θ, markVariance L b θ) ≤ ENNReal.ofReal (flowLambda L b)
  small : ∀ η > (0 : ℝ), ∃ T ≥ entryS0 L, ∀ t : ℝ≥0, Auxiliary71.Sub L t → T ≤ flowTime L t → flowLambda L t ≤ η

private theorem eventual_windows {L n : ℕ} (hL₁ : 1 ≤ L) {δ M c₀ c A₀ : ℝ} {K K' : ℕ → ℝ}
    (hc : 0 < c) (F : FixedRange L δ M c₀ c A₀ K K') :
    ∃ S > 0, ∃ Q > 0, ∃ t₀ ≥ entryS0 L, ∀ t : ℝ≥0, Auxiliary71.Sub L t →
      t₀ ≤ flowTime L t → ∃ s : ℝ≥0, MomentWindow L n S Q s t := by
  obtain ⟨Cs, hCs, sprinkling⟩ := future_volume_sprinkling (1/2) (by norm_num)
  obtain ⟨Cv, hCv, norm_bound⟩ := volume_error_norms
  let treeSum : ℝ := ∑ j ∈ Finset.range (n+1), (treeConst j : ℝ)
  have htreeSum : 0 ≤ treeSum := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  let B := 4 + Cs + treeSum
  have hB : 1 ≤ B := by dsimp [B]; linarith
  have hB₄ : 4 ≤ B := by dsimp [B]; linarith
  have htB (j : ℕ) (hj : j ≤ n) : (treeConst j : ℝ) ≤ B := by
    have hj' := Finset.single_le_sum (f := fun j => (treeConst j : ℝ))
      (fun _ _ => Nat.cast_nonneg _) (Finset.mem_range.mpr (by omega : j < n+1))
    change (treeConst j : ℝ) ≤ treeSum at hj'
    dsimp [B]
    linarith
  choose Cseed hCseed hseed using fun j : Fin (n+1) => Auxiliary65.seed_estimate j hB
  let S := 1 + ∑ j : Fin (n+1), Cseed j
  have hS : 0 < S := add_pos_of_pos_of_nonneg one_pos (Finset.sum_nonneg fun _ _ => (hCseed _).le)
  have hSi (j : Fin (n+1)) : Cseed j ≤ S :=
    (Finset.single_le_sum (fun i _ => (hCseed i).le) (Finset.mem_univ j)).trans (le_add_of_nonneg_left zero_le_one)
  let H := B + S
  have hH : 1 ≤ H := le_add_of_le_of_nonneg hB hS.le
  let J := max 4 (2/c)
  have hJ : 1 ≤ J := (by norm_num : (1:ℝ) ≤ 4).trans (le_max_left _ _)
  have hJc : 2 ≤ J*c := (div_le_iff₀ hc).mp (le_max_right _ _)
  let Cr := (3*H^2)^2 * J^(8*n+5) * (1+(treeConst (2*n) : ℝ))
  have hCr : 0 ≤ Cr := mul_nonneg (mul_nonneg (sq_nonneg _) (pow_nonneg (zero_le_one.trans hJ) _))
    (add_nonneg zero_le_one (Nat.cast_nonneg _))
  let Q := pairConstant S Cv Cr c
  have hQ : 0 < Q := by
    apply add_pos_of_pos_of_nonneg _ (mul_nonneg (by norm_num) hCr)
    apply add_pos_of_pos_of_nonneg _ (mul_nonneg (mul_nonneg (by norm_num) hS.le)
      (add_nonneg zero_le_one (div_nonneg (mul_nonneg (by norm_num) hS.le) hc.le)))
    exact add_pos_of_pos_of_nonneg one_pos (by positivity)
  let W := 10 * ((n : ℝ)+2)
  have hW : 0 < W := by dsimp [W]; positivity
  obtain ⟨η, hη, small⟩ := Auxiliary71.small_errors (Cw := 40*W) hW.le hc hQ
  obtain ⟨Tsmall, hTsmall, hsmall⟩ := F.small η hη
  obtain ⟨Tlook, hlook⟩ := eventual_clock_gap (A := A₀) (S := entryS0 L) hW
  let t₀ := max Tsmall Tlook
  have ht₀ : entryS0 L ≤ t₀ := hTsmall.trans (le_max_left _ _)
  refine ⟨S, hS, Q, hQ, t₀, ht₀, ?_⟩
  intro t ht hlate
  have htE := ht₀.trans hlate
  have htR : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  let d := flowLambda L t
  let h := lookback L n t
  have hd : 0 < d := flowLambda_pos hL₁ (by linarith only [(F.scales t ht htE).1]) htR
  have hdη := hsmall t ht ((le_max_left _ _).trans hlate)
  obtain ⟨hdsmall, hdh, herr⟩ := small d ⟨hd, hdη⟩
  have hh : 0 ≤ h := mul_nonneg hW.le (Real.log_nonneg ((one_le_div hd).2 (by linarith only [hdsmall])))
  have hu := F.reciprocal t ht htE
  have hlook' : entryS0 L ≤ flowTime L t - h := hlook _ ((le_max_right _ _).trans hlate) d hd hu
  obtain ⟨x, hx, hxTime⟩ := Auxiliary774.exists_time hL₁ le_rfl t.coe_nonneg htR (t := flowTime L t - h)
    (by rw [Auxiliary774.flowTime_zero]; exact (sq_nonneg (entryR L)).trans hlook') (by linarith only [hh])
  let s : ℝ≥0 := ⟨x,hx.1⟩
  have hst : s ≤ t := hx.2
  have htime : flowTime L s = flowTime L t - h := hxTime
  have hsE : entryS0 L ≤ flowTime L s := by rwa [htime]
  have hs : Auxiliary71.Sub L s := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hsR : ENNReal.ofReal (s : ℝ) < criticalIntensity L := by simpa using hs
  have hβs := (F.scales s hs hsE).1
  have hβt := (F.scales t ht htE).1
  let G := flowG L s
  obtain ⟨hG, hG₁, _, _⟩ := flowG_flowV_bounds hL₁ hs
  have hGt := (flowG_flowV_bounds hL₁ ht).1
  have hmono := F.mono t ht htE s hst hsE
  have hGd : c * d ^ (0.287 : ℝ) ≤ G := (F.growth t ht htE).trans hmono
  have hprod : 80*d*h ≤ 1 := by
    change 80*d*(W * Real.log (1/d)) ≤ 1
    nlinarith only [hdh]
  have hgap : flowTime L t - flowTime L s = h := by linarith only [htime]
  obtain ⟨hlam, hg, hV⟩ := fixed_window hL₁ (F.history _ htE) hst ht hsE le_rfl (by rw [hgap]; exact hprod)
  rw [hgap] at hg
  have hratio : G / flowG L t ≤ 1 + 40*d*h := by linarith only [(abs_le.mp hg).2]
  have hratio₂ : G / flowG L t ≤ 2 := by linarith only [hratio,hprod]
  have hG₂ : G ≤ 2*flowG L t := (div_le_iff₀ hGt).mp hratio₂
  let θ := chiReal L s / chiReal L t
  have hχs := chiReal_pos hsR
  have hχt := chiReal_pos htR
  have hθ : θ = Real.exp (-h) := by
    dsimp only [θ]
    rw [← Real.exp_log (div_pos hχs hχt), Real.log_div hχs.ne' hχt.ne']
    change Real.exp (flowTime L s - flowTime L t) = Real.exp (-h)
    rw [show flowTime L s - flowTime L t = -h by linarith only [hgap]]
  have hθ₁ : θ ≤ 1 := by rw [hθ]; exact Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh)
  have hθd : θ = d ^ (10*(n+2)) := by
    rw [hθ]
    have he := Auxiliary65.exp_lookback hd (n+1)
    norm_num [h, lookback, Nat.cast_add, add_assoc] at he ⊢
    exact he
  have hχ : chiReal L s = d ^ (10*(n+2)) * chiReal L t := (div_eq_iff hχt.ne').mp hθd
  have hlocal (u : ℝ≥0) (hsu : s ≤ u) (hut : u ≤ t) :
      0 < flowG L u ∧ eta1 L u ≤ ENNReal.ofReal (2*d) ∧ |gRate L u| ≤ 1/2 := by
    have huz : Auxiliary71.Sub L u := (ENNReal.coe_le_coe.mpr hut).trans_lt ht
    have heu := hsE.trans (Auxiliary69.time_mono hsu huz)
    have hl := hlam u hsu hut
    have hr := F.rates u huz heu
    refine ⟨(flowG_flowV_bounds hL₁ huz).1,
      ((le_add_right (le_add_right le_rfl)).trans (F.variance u huz heu)).trans (ENNReal.ofReal_le_ofReal hl), ?_⟩
    linarith only [hr, hl, hdsmall, abs_nonneg (vRate L u), abs_nonneg (uRate L u)]
  have hzeta : zetaReal L s ≤ B*θ^2*zetaReal L t := calc
    _ = flowV L s * chiReal L s ^ 2 := by rw [flowV, div_mul_cancel₀ _ (pow_ne_zero _ hχs.ne')]
    _ ≤ (2*flowV L t) * chiReal L s ^ 2 := by gcongr
    _ = 2*θ^2*zetaReal L t := by dsimp [θ,flowV]; field_simp
    _ ≤ _ := by
      have hz : 0 ≤ zetaReal L t := zero_le_one.trans (one_le_zetaReal htR)
      gcongr
      linarith only [hB₄]
  have hΔ := (sprinkling L hL₁ s t hst ht (fun u hu hv => (hlocal u hu hv).2.2)).2.2.1
  have hΔ' : chiReal L s * ((t : ℝ)-s) ≤ B/G := (le_add_of_nonneg_left (div_nonneg hχs.le hχt.le)).trans
      (hΔ.trans (div_le_div_of_nonneg_right (by dsimp [B]; linarith) hG.le))
  have hVt := (F.scales t ht htE).2
  have hVs := (F.scales s hs hsE).2
  have hhG : 2*G ≤ B*flowG L t := by
    nlinarith only [hG₂, mul_le_mul_of_nonneg_right hB₄ hGt.le]
  have htreeV := (inverse_scales hβt hG hGt hhG hVt).2
  have hseed' (i : ℕ) (hi : i ≤ n) (A : Finset Auxiliary1347.Site) (hA : A.Nonempty) : Auxiliary73.seedU L s t i A ≤ ENNReal.ofReal
        (S/G*Auxiliary71.z L t (i+1) + S*d^(10*(n+2))/G^(2*i+2)*(1+normalizedVolume L s A^i)) := by
    let j : Fin (n+1) := ⟨i, by omega⟩
    have he := hseed j L hL₁ s t hst ht hG (by linarith only [hG₁,hB]) hθ₁ hΔ' hzeta (fun k hk hik => by
        obtain ⟨l, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
        simp only [Nat.succ_sub_one]
        exact (tree_normalized ht htreeV l).trans
          (mul_le_mul_of_nonneg_right (htB l (by omega)) (by positivity))) A hA
    change _ ≤ ENNReal.ofReal (Cseed j / G * Auxiliary71.z L t (i+1) +
      Cseed j * θ / G^(2*(i+1)) * (1+normalizedVolume L s A^i)) at he
    rw [hθd, show 2*(i+1) = 2*i+2 by omega] at he
    apply he.trans
    have hz := Auxiliary71.z_nonneg L t (i+1)
    have hn : 0 ≤ normalizedVolume L s A := div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (one_le_zetaReal hsR))
    gcongr <;> exact hSi j
  have hd₁ : d ≤ 1 := by linarith only [hdsmall]
  have hpow := Real.rpow_le_rpow_of_exponent_ge hd hd₁ (show (0.287 : ℝ) ≤ 1 by norm_num)
  have hdc : c*d ≤ flowG L t :=
    (mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using hpow) hc.le).trans (F.growth t ht htE)
  have hJt : 2*d ≤ J*flowG L t := (mul_le_mul_of_nonneg_right hJc hd.le).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left hdc (zero_le_one.trans hJ))
  have ⟨hGi, hvₛ⟩ := inverse_scales hβs hd hG
    (hJt.trans (mul_le_mul_of_nonneg_left hmono (zero_le_one.trans hJ))) hVs
  have hvₜ := (inverse_scales hβt hd hGt hJt hVt).2
  have hrem := remainder_pairs hL₁ hst ht hd (by linarith) hJ hH hS.le
    (le_add_of_nonneg_left (zero_le_one.trans hB)) (fun i hi => (htB i hi).trans
      (le_add_of_nonneg_right hS.le)) hGi hvₛ hvₜ hseed'
  let R (i : ℕ) (A : Finset Auxiliary1347.Site) := ENNReal.ofReal
    (S * d ^ (10*(n+2)) / G ^ (2*i+2) * (1+normalizedVolume L s A^i))
  have hU (i : ℕ) (hi : i ≤ n) (A : Finset Auxiliary1347.Site) (hA : A.Nonempty) :
      Auxiliary73.seedU L s t i A ≤ ENNReal.ofReal (S/G*Auxiliary71.z L t (i+1)) + R i A := by
    have hz := Auxiliary71.z_nonneg L t (i+1)
    have hn : 0 ≤ normalizedVolume L s A := div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (one_le_zetaReal hsR))
    dsimp only [R]
    rw [← ENNReal.ofReal_add (by positivity) (by positivity)]
    exact hseed' i hi A hA
  have hn := norm_bound L hL₁ s t hst ht (fun u hu hv => (hlocal u hu hv).2.2)
  have hJint := Auxiliary69.sqrt_integral_le hst ht (by linarith only [hβs]) (2*d)
    (fun u hu hv => ⟨(hlocal u hu hv).1, ENNReal.toReal_le_of_le_ofReal (by positivity) (hlocal u hu hv).2.1⟩) hn.1
  rw [hgap] at hJint
  have hVX := hn.2.2.trans (ENNReal.ofReal_le_ofReal
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJint hCv.le) (Real.sqrt_nonneg _)))
  have hp := pair_bounds hL₁ hst ht rfl hh hd (by linarith) hc hGd hS.le hCr hCv.le hratio₂
    hratio (hlocal s le_rfl hst).2.1 hVX hU hrem
  have herr' := herr G ((mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hd.le _)).trans hGd)
  have hvbound := F.rates t ht htE
  exact ⟨s, hst, hsE, htime, hχ, hd, by linarith, hG, hG₂, by simpa [h,lookback,W,← mul_assoc] using herr',
    by linarith only [hvbound, neg_le_abs (vRate L t), abs_nonneg (gRate L t),
      abs_nonneg (uRate L t), hdsmall], hseed', fun i hi => (hp i hi).1, fun i hi => (hp i hi).2⟩

set_option linter.unusedVariables false in
/-- The earlier G used in the first-stage calculation is comparable to the terminal G. Order one is
the exact normalized identity. The pair and seed estimates use the normalizations of base:moments
and the lookback power 10(n+2). -/
theorem eventual_crude_volume_moment_bounds_of_inputs_v2
    (h_stopped_future_volume_marks : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let Site := Fin 6 → ℤ
          let d := flowLambda L βt
          let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
          let s := flowTime L βt - h
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
          let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
            ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
          let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
            susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
              ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
          ∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧ flowTime L βs = s ∧
            chiReal L βs = d ^ (10 * (n + 1)) * chiReal L βt ∧
            ∀ i : ℕ,
              (∀ A : Finset Site, A.Nonempty →
                (∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw βs βt) < ⊤) ∧
              volumeBiased L βs (finLift (U βs βt i)) = ENNReal.ofReal (z βt (i + 1)))
    (h_future_volume_pair_moment_upper : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let d := flowLambda L βt
          let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
          let s := flowTime L βt - h
          ∀ βs : ℝ≥0, flowTime L βs = s →
            let Site := Fin 6 → ℤ
            let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
            let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
              ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
            let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
              susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
                ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
            let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
              rootBracket L b (fun ω A =>
                ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
                  (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
                ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
            let Efin := fun b (f : Finset Site → Finset Site → ℝ≥0∞) =>
              E b (fun A B => finLift (fun A' => finLift (f A') B) A)
            let moment := fun b i j =>
              E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
                (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
            ∀ i j : ℕ,
              Efin βs (fun A B => U βs βt i A * U βs βt j B) < ⊤ ∧
              moment βt i j ≤ ENNReal.ofReal (flowG L βs / flowG L βt) *
                Efin βs (fun A B => U βs βt i A * U βs βt j B))
    (h_future_seed_volume_moment_bound : ∀ (n i : ℕ) (hi : i < n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let d := flowLambda L βt
          let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
          let s := flowTime L βt - h
          ∀ βs : ℝ≥0, flowTime L βs = s →
            let Site := Fin 6 → ℤ
            let z := fun (b : ℝ≥0) k =>
              (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
            let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
            let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
              ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
            let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
              susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
                ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
            ∀ A : Finset Site, A.Nonempty →
              let G := flowG L βs
              let Z := normalizedVolume L βs (A : Set Site)
              U βs βt i A ≤ ENNReal.ofReal (C / G * z βt (i + 1) +
                C * d ^ (10 * (n + 1)) / G ^ (2 * i + 2) * (1 + Z ^ i)))
    (h_future_seed_moment_remainder_pairs : ∀ (n : ℕ) (Cs : ℕ → ℝ) (hCs : ∀ i, i < n → 0 < Cs i)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let d := flowLambda L βt
          let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
          let s := flowTime L βt - h
          ∀ βs : ℝ≥0, flowTime L βs = s →
            let Site := Fin 6 → ℤ
            let seedLaw := fun (b c : ℝ≥0) => (percolationMeasure L c).prod (percolationMeasure L (c - b))
            let later := fun (A : Finset Site) (q : (Bond → Bool) × (Bond → Bool)) =>
              ⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a
            let U := fun (b c : ℝ≥0) (i : ℕ) (A : Finset Site) =>
              susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) * ENNReal.ofReal (zetaReal L c) ^ i) *
                ∫⁻ q, ((later A q).encard : ℝ≥0∞) ^ (i + 1) ∂seedLaw b c
            let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
              rootBracket L b (fun ω A =>
                ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
                  (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
                ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
            let Efin := fun b (f : Finset Site → Finset Site → ℝ≥0∞) =>
              E b (fun A B => finLift (fun A' => finLift (f A') B) A)
            let G := flowG L βs
            let R := fun i (A : Finset Site) => ENNReal.ofReal
              (Cs i * d ^ (10 * (n + 1)) / G ^ (2 * i + 2) *
                (1 + normalizedVolume L βs (A : Set Site) ^ i))
            ∀ i : ℕ, i < n →
              Efin βs (fun A _ => R i A) ≤ ENNReal.ofReal (C * d) ∧
              Efin βs (fun _ B => R i B) ≤ ENNReal.ofReal (C * d) ∧
              ∀ j : ℕ, j < n →
                Efin βs (fun A B => R i A * U βs βt j B) ≤ ENNReal.ofReal (C * d) ∧
                Efin βs (fun A B => U βs βt j A * R i B) ≤ ENNReal.ofReal (C * d))
    (h_stopped_growth_lower_bound : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)
    (h_stopped_crude_volume_moment_induction : ∀ (n : ℕ) (Cp : ℝ) (hCp : 0 < Cp)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C : ℕ → ℝ, (∀ k, 0 < C k) ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let d := flowLambda L βt
          let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
          let s := flowTime L βt - h
          ∀ βs : ℝ≥0, flowTime L βs = s →
            let Site := Fin 6 → ℤ
            let z := fun (b : ℝ≥0) k =>
              (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
            let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
              rootBracket L b (fun ω A =>
                ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
                  (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
                ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
            let moment := fun b i j =>
              E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
                (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
            let G := flowG L βs
            (∀ k : ℕ, 3 ≤ k → k ≤ n →
              moment βt (k - 1) 0 < ⊤ ∧ moment βt 0 (k - 1) < ⊤ ∧
              ((k : ℝ) + 1) * ((moment βt 0 (k - 1)).toReal + (moment βt (k - 1) 0).toReal) / 2 =
                ((k : ℝ) + 1) * (moment βt (k - 1) 0).toReal ∧
              ((k : ℝ) - 2) / 2 ≤ 2 * (k : ℝ) - 1 + ((k : ℝ) - 1) * vRate L βt -
                ((k : ℝ) + 1) * (1 + Cp * (1 + h) * Real.sqrt (d / G ^ 3))) ∧
            ∀ k : ℕ, 2 ≤ k → k ≤ n →
              z βt k ≤ C k / G ^ (k - 2))
    (h_occupation_continuation_and_operator_limit : ∀ (δ Bbar : ℝ) (hδ : 0 < δ) (hδ₁ : δ ≤ 1e-8) (hBbar : 1 < Bbar)
    (δe : ℝ) (hδe : 0 < δe) (hmargin : 2 * (δe / 4) < δ / 20) (rankFloor : ℕ),
        let M := 4 * Bbar
        ∃ c₀ Ce Cboundary Cb CopAbs : ℝ, 0 < c₀ ∧ c₀ ≤ 1 ∧ 0 < Ce ∧ 0 < Cboundary ∧
        ∃ K K' : ℕ → ℝ,
        ∀ (ε ς τ W P wide : ℝ),
          0 < ε → 0 < ς → 0 < τ → 0 < W → 0 < P → 0 < wide →
        ∃ rankMax : ℕ, rankFloor ≤ rankMax ∧ 2700 ≤ rankMax ∧ Even rankMax ∧
        ∃ γ ce : ℝ, 0 < γ ∧ 0 < ce ∧
        ∀ (momentOrder h r N profileOrder : ℕ), 1 ≤ profileOrder →
        ∀ Klook : ℝ, 0 ≤ Klook →
        ∃ radius₁Min a₁Min radius₂Min a₂Min : ℝ,
          0 < radius₁Min ∧ 0 < a₁Min ∧ 0 < radius₂Min ∧ 0 < a₂Min ∧
        ∀ (radius₁ a₁ radius₂ a₂ : ℝ),
          radius₁Min ≤ radius₁ → a₁Min ≤ a₁ → radius₂Min ≤ radius₂ → a₂Min ≤ a₂ →
        ∃ Cσ Cop Cprofile Cmark : ℝ, ∃ Cform : ℕ → ℝ,
        ∃ CI Cweak cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs : ℝ,
        ∃ Cfixed > (0 : ℝ),
        ∃ Cmom > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀,
          (∃ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β₀ = entryS0 L) ∧
          (∀ T ≥ entryS0 L,
            EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs (1 / 2) ε ς τ W P wide
              rankMax h γ ce r N 1 K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
              CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T ∧
            ClockStoppedBounds L δ M (entryS0 L) T ∧
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              flowTime L β ∈ Set.Icc (entryS0 L) T →
              flowB L β ≤ M / 2 ∧
              ∀ k : ℕ, 1 ≤ k → k ≤ momentOrder →
                volumeMoment L β k < ⊤ ∧
                (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ Cmom) ∧
          (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (flowLambda L β)) ∧
          ∀ R ≥ (0 : ℝ), ∀ ε' > (0 : ℝ), ∃ t₀ : ℝ, entryS0 L ≤ t₀ ∧
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → t₀ ≤ flowTime L β →
              |flowLambda L β| + |uRate L β| + |vRate L β| < ε' ∧
              ∀ θ, torusFreqNorm θ * corrLength L β ≤ R →
                F22.operatorProfileError L β θ < ENNReal.ofReal ε')
    (h_stopped_pair_volume_moment_bounds : ∀ (n : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let d := flowLambda L βt
          let h := 10 * ((n : ℝ) + 1) * Real.log (1 / d)
          let s := flowTime L βt - h
          ∀ βs : ℝ≥0, flowTime L βs = s →
            let Site := Fin 6 → ℤ
            let z := fun (b : ℝ≥0) k =>
              (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
            let E := fun (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) =>
              rootBracket L b (fun ω A =>
                ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
                  (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
                ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
            let moment := fun b i j =>
              E b (fun A B => (ENNReal.ofReal (normalizedVolume L b A)) ^ i *
                (ENNReal.ofReal (normalizedVolume L b B)) ^ j)
            let G := flowG L βs
            ∀ i : ℕ, 1 ≤ i → i < n →
              moment βt i 0 ≤ ENNReal.ofReal ((1 + C * (1 + h) * Real.sqrt (d / G ^ 3)) * z βt (i + 1) + C * d) ∧
              ∀ j : ℕ, 1 ≤ j → j < n →
                moment βt i j ≤ ENNReal.ofReal (C / G * z βt (i + 1) * z βt (j + 1) + C * d)) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ n : ℕ, ∃ t₁ : ℝ, ∃ C > (0 : ℝ),
      let Site := Fin 6 → ℤ
      let z (b : ℝ≥0) (k : ℕ) :=
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      let E (b : ℝ≥0) (f : Set Site → Set Site → ℝ≥0∞) :=
        rootBracket L b (fun ω A =>
          ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set Site).encard : ℝ≥0∞) * mergeRate L A B * f A B) /
          ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
      let U (b c : ℝ≥0) (i : ℕ) (A : Finset Site) :=
        susceptibility L b / (susceptibility L c * (A.card : ℝ≥0∞) *
          ENNReal.ofReal (zetaReal L c) ^ i) *
          ∫⁻ q, (((⋃ a ∈ A, cluster (seedConfig A q.1 q.2) a : Set Site).encard : ℝ≥0∞)) ^ (i + 1)
            ∂((percolationMeasure L c).prod (percolationMeasure L (c - b)))
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → ∀ k : ℕ, volumeMoment L β k < ⊤) ∧
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → t₁ ≤ flowTime L βt →
        let d := flowLambda L βt
        let h := 10 * ((n : ℝ) + 2) * Real.log (1 / d)
        ∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L ≤ flowTime L βs ∧
          flowTime L βs = flowTime L βt - h ∧ chiReal L βs = d ^ (10 * (n + 2)) * chiReal L βt ∧
          0 < d ∧ 0 < flowG L βs ∧ 0 < flowG L βt ∧
          let G := flowG L βs
          let Z (b : ℝ≥0) (A : Set Site) := ENNReal.ofReal (normalizedVolume L b A)
          (∀ i ≤ n, ∀ A : Finset Site, A.Nonempty →
            U βs βt i A ≤ ENNReal.ofReal
              (C / G * z βt (i + 1) + C * d ^ (10 * (n + 2)) / G ^ (2 * i + 2) *
                (1 + normalizedVolume L βs A ^ i))) ∧
          (∀ i ≤ n, ∀ j ≤ n,
            E βt (fun A B => Z βt A ^ i * Z βt B ^ j) ≤
              ENNReal.ofReal (G / flowG L βt) *
                E βs (fun A B => finLift (U βs βt i) A * finLift (U βs βt j) B)) ∧
          (∀ i ≤ n, E βt (fun A _ => Z βt A ^ i) ≤
            ENNReal.ofReal ((1 + C * (1 + h) * Real.sqrt (d / G ^ 3)) * z βt (i + 1) + C * d)) ∧
          (∀ i j : ℕ, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n →
            E βt (fun A B => Z βt A ^ i * Z βt B ^ j) ≤
              ENNReal.ofReal (C / G * z βt (i + 1) * z βt (j + 1) + C * d)) ∧
          z βt 1 = 1 ∧ (∀ k : ℕ, 2 ≤ k → k ≤ n + 1 →
            z βt k ≤ C / G ^ (k - 2) ∧ z βt k ≤ C / flowG L βt ^ (k - 2)) := by
  clear h_stopped_future_volume_marks h_future_volume_pair_moment_upper h_future_seed_volume_moment_bound
    h_future_seed_moment_remainder_pairs h_stopped_crude_volume_moment_induction h_stopped_pair_volume_moment_bounds
  let δ : ℝ := 1e-8
  have hδ : 0 < δ := by norm_num [δ]
  obtain ⟨c₀, Ce, Cboundary, Cb, CopAbs, hc₀, hc₀₁, _, _, K, K', hdata⟩ :=
    h_occupation_continuation_and_operator_limit δ 2 hδ le_rfl (by norm_num) (δ / 100) (by positivity) (by linarith) 0
  obtain ⟨rankMax, _, _, _, γ, ce, _, _, hdata⟩ := hdata 1 1 1 1 1 1 one_pos one_pos one_pos one_pos one_pos one_pos
  obtain ⟨r₁, a₁, r₂, a₂, _, _, _, _, hdata⟩ := hdata 1 0 0 0 1 le_rfl (0 : ℝ) le_rfl
  obtain ⟨Cσ, Cop, Cprofile, Cmark, Cform, CI, Cweak, cut, Ccut, Cpair, Ctail, Cpiv, Csrc, Crow,
    Csplit, Cenv, Chs, Cfixed, _, Cmom, _, Lbase, hLbase, hdata⟩ :=
    hdata r₁ a₁ r₂ a₂ le_rfl le_rfl le_rfl le_rfl
  obtain ⟨c, hc, Lg, hglower⟩ := h_stopped_growth_lower_bound δ 8 c₀ K K' hc₀ hc₀₁
  obtain ⟨_, _, _, _, _, _, _, _, Lw, hscale⟩ := stopped_scale_window 0 1 le_rfl one_pos δ 8 c₀ K K' hc₀ hc₀₁
  refine ⟨max Lbase (max Lg Lw), ?_⟩
  intro L hL n
  have hL₁ : 1 ≤ L := by omega
  obtain ⟨⟨β₀, hβ₀, hstart⟩, hhistory, heta, hlimit⟩ := hdata L (by omega)
  have history (T : ℝ) (hT : entryS0 L ≤ T) : EntryHistory L δ 8 c₀ K K' T := by
    simpa only [show (4 : ℝ) * 2 = 8 by norm_num] using (hhistory T hT).1.1
  have scales (T : ℝ) (hT : entryS0 L ≤ T) := hscale L (by omega) T (history T hT)
  have lower (b : ℝ≥0) (hb : Auxiliary71.Sub L b) (he : entryS0 L ≤ flowTime L b) :
      c * flowLambda L b ^ (0.287 : ℝ) ≤ flowG L b :=
    (hglower L (by omega) _ (history _ he) β₀ hβ₀ hstart b hb he le_rfl).2.2
  have hentry_nonneg : 0 ≤ entryS0 L := sq_nonneg (entryR L)
  have data (b : ℝ≥0) (hb : Auxiliary71.Sub L b) (he : entryS0 L ≤ flowTime L b) :=
    (scales _ he).2.2 b hb ((half_le_self hentry_nonneg).trans he) le_rfl
  have rates (b : ℝ≥0) (hb : Auxiliary71.Sub L b) (he : entryS0 L ≤ flowTime L b) := (scales _ he).2.1 b hb he le_rfl
  have F : FixedRange L δ 8 c₀ c (flowLambda L β₀)⁻¹ K K' := by
    refine ⟨history, lower, fun b hb he => ⟨(data b hb he).1, (data b hb he).2.2.2.2.1⟩,
      ?_, fun b hb he => (rates b hb he).2.1, fun b hb he s hst hs => ((rates b hb he).2.2.1 s hst hs).1,
      heta, ?_⟩
    · intro b hb he
      have hinv := ((scales _ he).1 β₀ hβ₀ hstart b hb he le_rfl).1.2
      have hh₀ := mul_nonneg (sub_nonneg.mpr he) (show 0 ≤ 11-(21/2-δ) by linarith)
      nlinarith only [hinv, hh₀, hentry_nonneg]
    · intro η hη
      obtain ⟨T, hT, hsmall⟩ := hlimit 0 le_rfl η hη
      refine ⟨T, hT, fun b hb he => ?_⟩
      linarith only [(hsmall b hb he).1, le_abs_self (flowLambda L b), abs_nonneg (uRate L b), abs_nonneg (vRate L b)]
  obtain ⟨S, hS, Q, hQ, t₀, ht₀, windows⟩ := eventual_windows (n := n) hL₁ hc F
  have hW : 0 < 10 * ((n : ℝ)+2) := by positivity
  -- Begin the induction at the fixed late time and use the terminal scale throughout.
  have hmem : t₀ ∈ Set.Ici (0 : ℝ) := hentry_nonneg.trans ht₀
  rw [← (chi_bijection hL₁).2.2] at hmem
  obtain ⟨x, hx, hatime⟩ := hmem
  let a : ℝ≥0 := ⟨x,hx.1⟩
  have ha : Auxiliary71.Sub L a := by
    change (a : ℝ≥0∞) < criticalIntensity L
    rw [← ENNReal.ofReal_coe_nnreal]
    exact hx.2
  have hatime' : flowTime L a = t₀ := hatime
  obtain ⟨D, hD, hind⟩ := Auxiliary71.all_ranks Q hQ (Auxiliary71.z L a) (n+1)
  let C := max S (max Q (D * 2^n))
  have hSC : S ≤ C := le_max_left _ _
  have hQC : Q ≤ C := (le_max_left _ _).trans (le_max_right _ _)
  have hC := hS.trans_le hSC
  refine ⟨t₀, C, hC, ?_⟩
  intro Site z E U
  refine ⟨fun b hb k => volumeMoment_lt_top hb k, ?_⟩
  intro t ht hlate d h
  obtain ⟨s, hs⟩ := windows t ht hlate
  have hat : a ≤ t := by
    have hreal := Auxiliary774.le_of_flowTime_le hL₁ (by simpa using ha) t.coe_nonneg (hatime' ▸ hlate)
    exact_mod_cast hreal
  obtain ⟨hg, hg₁, _, _⟩ := flowG_flowV_bounds hL₁ ht
  let g := flowG L t
  have ev : Auxiliary71.Evolution L := ⟨fun b hb k hk => (normalized_volume_moment_evolution hL₁ hb k hk).1,
      fun b hb k hk => (normalized_volume_moment_evolution hL₁ hb k hk).2.1,
      fun b hb k hk => (normalized_volume_moment_evolution hL₁ hb k hk).2.2⟩
  have post (b : ℝ≥0) (hb : b ∈ Icc a t) : Auxiliary71.Sub L b ∧ t₀ ≤ flowTime L b := by
    have hsub := (ENNReal.coe_le_coe.mpr hb.2).trans_lt ht
    exact ⟨hsub, hatime' ▸ Auxiliary69.time_mono hb.1 hsub⟩
  have ctx : Auxiliary71.Interval L (n+1) a t g Q (Auxiliary71.z L a) := by
    refine ⟨ht, ev, hg, hg₁, fun _ _ => le_rfl, fun b hb => (flowG_flowV_bounds hL₁ (post b hb).1).1, ?_, ?_⟩
    · intro b hb k hk hkn
      obtain ⟨s', hs'⟩ := windows b (post b hb).1 (post b hb).2
      let e := Q * (1+lookback L n b) * Real.sqrt (flowLambda L b / flowG L s' ^ 3)
      have hnon : 0 ≤ lookback L n b := mul_nonneg hW.le
        (Real.log_nonneg ((one_le_div hs'.coupling_pos).2 hs'.coupling_le))
      have hh := hs'.one_end (k-1) (by omega)
      rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at hh
      have hz := Auxiliary71.z_nonneg L b k
      have hd₀ := hs'.coupling_pos
      have he : 0 ≤ e := by dsimp only [e]; positivity
      have hnn : 0 ≤ (1+e)*Auxiliary71.z L b k + Q*flowLambda L b := by positivity
      refine ⟨e, (ENNReal.toReal_le_of_le_ofReal hnn hh).trans ?_,
        Auxiliary71.damping (by exact_mod_cast hk) hs'.v_lower hs'.error_small⟩
      exact add_le_add le_rfl (mul_le_of_le_one_right hQ.le hs'.coupling_le)
    · intro b hb i j hi hin hj hjn
      obtain ⟨s', hs'⟩ := windows b (post b hb).1 (post b hb).2
      have hbE := ht₀.trans (post b hb).2
      have hmono := (F.mono t ht (ht₀.trans hlate) b hb.2 hbE).trans
        (F.mono b (post b hb).1 hbE s' hs'.le_terminal hs'.entry)
      have hi₀ := Auxiliary71.z_nonneg L b (i+1)
      have hj₀ := Auxiliary71.z_nonneg L b (j+1)
      have hd₀ := hs'.coupling_pos
      have hG' := hs'.scale_pos
      apply (ENNReal.toReal_le_of_le_ofReal (by positivity) (hs'.two_ends i (by omega) j (by omega))).trans
      exact add_le_add (by gcongr) (mul_le_of_le_one_right hQ.le hs'.coupling_le)
  refine ⟨s, hs.le_terminal, hs.entry, hs.time, hs.susceptibility_ratio, hs.coupling_pos, hs.scale_pos, hg, ?_⟩
  intro G Z
  have hG := hs.scale_pos
  have hd := hs.coupling_pos
  have hh : 0 ≤ h := mul_nonneg hW.le (Real.log_nonneg ((one_le_div hd).2 hs.coupling_le))
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi A hA
    refine (hs.seed i hi A hA).trans (ENNReal.ofReal_le_ofReal ?_)
    have hz := Auxiliary71.z_nonneg L t (i+1)
    have hn : 0 ≤ normalizedVolume L s A := div_nonneg ENNReal.toReal_nonneg
      (zero_le_one.trans (one_le_zetaReal (by simpa using (ENNReal.coe_le_coe.mpr hs.le_terminal).trans_lt ht :
        ENNReal.ofReal (s : ℝ) < criticalIntensity L)))
    change _ ≤ C/G*Auxiliary71.z L t (i+1) + C*d^(10*(n+2))/G^(2*i+2)*(1+normalizedVolume L s A^i)
    gcongr
  · intro i _ j _
    have hp := pair_comparison hL₁ hs.le_terminal ht i j
    rw [show Auxiliary60.pairLift (fun A B => Auxiliary73.seedU L s t i A * Auxiliary73.seedU L s t j B) = _
      from funext fun A => funext fun B => Auxiliary64.pair_lift_mul _ _ A B] at hp
    exact hp
  · intro i hi
    have hp := hs.one_end i hi
    unfold Auxiliary71.moment Auxiliary71.weight at hp
    simp only [pow_zero, mul_one] at hp
    refine hp.trans (ENNReal.ofReal_le_ofReal ?_)
    have hz := Auxiliary71.z_nonneg L t (i+1)
    change _ ≤ (1+C*(1+h)*Real.sqrt (d/G^3))*Auxiliary71.z L t (i+1) + C*d
    gcongr
  · intro i j _ hi _ hj
    refine (hs.two_ends i hi j hj).trans (ENNReal.ofReal_le_ofReal ?_)
    have hi₀ := Auxiliary71.z_nonneg L t (i+1)
    have hj₀ := Auxiliary71.z_nonneg L t (j+1)
    change _ ≤ C/G*Auxiliary71.z L t (i+1)*Auxiliary71.z L t (j+1) + C*d
    gcongr
  · have hχ := chiReal_pos (by simpa using ht : ENNReal.ofReal (t : ℝ) < criticalIntensity L)
    dsimp only [z]
    rw [volumeMoment_one, ← chiReal_coe]
    simp [hχ.ne']
  · intro k hk hkn
    have hb := hind L (n+1) a t g ctx t ⟨hat, le_rfl⟩ k hk hkn hkn
    have hDC : D * 2^(k-2) ≤ C := by
      have hm : (2:ℝ)^(k-2) ≤ 2^n := pow_le_pow_right₀ (by norm_num) (by omega)
      exact (mul_le_mul_of_nonneg_left hm hD.le).trans ((le_max_right _ _).trans (le_max_right _ _))
    refine ⟨hb.trans ?_, hb.trans ?_⟩
    · change D / g^(k-2) ≤ C / G^(k-2)
      apply (div_le_div_iff₀ (pow_pos hg _) (pow_pos hG _)).mpr
      calc
        _ ≤ D*(2*g)^(k-2) := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hG.le hs.scale_compare _) hD.le
        _ = D*2^(k-2)*g^(k-2) := by rw [mul_pow, mul_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right hDC (by positivity)
    · apply div_le_div_of_nonneg_right _ (pow_nonneg hg.le _)
      exact (le_mul_of_one_le_right hD.le (one_le_pow₀ (by norm_num))).trans hDC

end Z6
