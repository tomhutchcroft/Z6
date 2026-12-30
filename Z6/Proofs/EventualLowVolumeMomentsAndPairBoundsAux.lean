module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Assembly.MomentGenerator
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Assembly.FutureVolumeSprinkling
import Z6.Assembly.FutureVolumeSemigroupMean
import Z6.Proofs.FutureVolumeTerminalDerivative
import Z6.Evolution.FutureVolumeErrorNorms
import Z6.Proofs.StoppedSingleFutureVolumeMarkEvolutionAux
import Z6.Evolution.StoppedRefinedPairVolumeMomentBoundAux
import all Z6.Proofs.StoppedSingleFutureVolumeMarkEvolution
import all Z6.Evolution.StoppedHistoryComparisons
import all Z6.Evolution.FutureSeedMomentRemainderPairs
import all Z6.Evolution.StoppedRefinedPairVolumeMomentBound

/-!
# Local estimates for low moments and refined pair bounds

Only a fixed list of low orders is needed at entry. The order-dependent smallness conditions are
imposed on terminal coupling after fixing the range.
-/

public section

open MeasureTheory ProbabilityTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology Classical ComplexConjugate

namespace Z6
namespace Auxiliary1348

open Auxiliary73 Auxiliary67
open Auxiliary60 (pairEval pairLift)

private theorem fixed_window {L : ℕ} (hL : 1 ≤ L) {δ M c₀ T : ℝ} {K K' : ℕ → ℝ} (H : EntryHistory L δ M c₀ K K' T)
    {s t : ℝ≥0} (hst : s ≤ t) (ht : Auxiliary71.Sub L t)
    (hs : entryS0 L ≤ flowTime L s) (hT : flowTime L t ≤ T)
    (hsmall : 80 * flowLambda L t * (flowTime L t - flowTime L s) ≤ 1) :
    let d := flowLambda L t
    let h := flowTime L t - flowTime L s
    (∀ x : ℝ≥0, s ≤ x → x ≤ t → flowLambda L x ≤ 2*d) ∧
    |flowG L s / flowG L t - 1| ≤ 40*d*h := by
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
  have gbound := log_change (f := fun x => Real.log (flowG L x)) fun x hx =>
    history_rate_bound (hlam x hx) hδ (by norm_num) (by norm_num) (hPB x hx).1
  have he : 20*d*h ≤ 1 := by
    change 80*d*h ≤ 1 at hsmall
    linarith only [hsmall, mul_nonneg hd.le hh]
  have hs' := hsub (s : ℝ) ⟨le_rfl, hst⟩
  have hg := history_log_ratio (Auxiliary774.flowG_pos' hL hspos.le hs') (Auxiliary774.flowG_pos' hL t.coe_nonneg ht') gbound he
  exact ⟨fun x hx₁ hx₂ => hupper x ⟨hx₁, hx₂⟩, by linarith only [hg]⟩

private theorem remainder_pairs {L n : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : Auxiliary71.Sub L t)
    {d J H C : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hJ : 1 ≤ J) (hH : 1 ≤ H)
    (hC : 0 ≤ C) (hCH : C ≤ H)
    (htree : ∀ j < n, (treeConst j : ℝ) ≤ H)
    (hGi : (flowG L s)⁻¹ ≤ J/d)
    (hvs : 1 ≤ flowV L s * (J/d)^2) (hvt : 1 ≤ flowV L t * (J/d)^2)
    (hseed : ∀ j < n, ∀ A : Finset Site, A.Nonempty →
      Auxiliary73.seedU L s t j A ≤ ENNReal.ofReal (C / flowG L s * Auxiliary71.z L t (j+1) +
        C * d ^ (10*(n+1)) / flowG L s ^ (2*j+2) * (1 + normalizedVolume L s A ^ j))) :
    let R (i : ℕ) (A : Finset Site) := ENNReal.ofReal
      (C * d ^ (10*(n+1)) / flowG L s ^ (2*i+2) * (1 + normalizedVolume L s A ^ i))
    let Cr := (3*H^2)^2 * J^(8*n+5) * (1 + (treeConst (2*n) : ℝ))
    ∀ i < n, ∀ j < n,
      pairEval L s (pairLift (fun A B => R i A * Auxiliary73.seedU L s t j B)) ≤ ENNReal.ofReal (Cr*d) ∧
      pairEval L s (pairLift (fun A B => Auxiliary73.seedU L s t j A * R i B)) ≤ ENNReal.ofReal (Cr*d) := by
  classical
  intro R Cr i hi j hj
  have hsc := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hg := (flowG_flowV_bounds hL hsc).1
  let Q := J/d
  have hQ : 1 ≤ Q := (le_div_iff₀ hd).mpr (by linarith)
  let F : ℝ := 1 + treeConst (2*n)
  have hF : 0 ≤ F := by dsimp [F]; positivity
  have hJ0 := zero_lt_one.trans_le hJ
  have hH0 := zero_lt_one.trans_le hH
  let B := 3*H^2*Q^(4*n+2)
  let a := d^(10*(n+1))
  let D := fun A : Finset Site => ENNReal.ofReal (sizeMark L s A ^ n)
  have hQ0 := zero_lt_one.trans_le hQ
  have hB : 1 ≤ B := by
    apply one_le_mul_of_one_le_of_one_le _ (one_le_pow₀ hQ)
    linarith only [one_le_pow₀ (n := 2) hH]
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hD1 (A : Finset Site) : 1 ≤ sizeMark L s A ^ n := one_le_pow₀ (le_max_left _ _)
  have hz0 (A : Set Site) : 0 ≤ normalizedVolume L s A := by
    exact div_nonneg ENNReal.toReal_nonneg
      (zero_le_one.trans (one_le_zetaReal (by rwa [ENNReal.ofReal_coe_nnreal])))
  have hR (A : Finset Site) : R i A ≤ ENNReal.ofReal (a*B) * D A := by
    rw [← ENNReal.ofReal_mul (mul_nonneg ha (zero_le_one.trans hB))]
    apply ENNReal.ofReal_le_ofReal
    calc
      _ ≤ _ := rem_le hi.le hC hCH hd.le hg hGi hQ (le_max_left _ _) (hz0 _) (normalized_le hsc hvs A)
      _ ≤ _ := by
        change 2*H*a*Q^(4*n+2)*sizeMark L s A^n ≤ (a*(3*H^2*Q^(4*n+2))) * sizeMark L s A^n
        have hh : 2*H ≤ 3*H^2 := by linarith only [hH, mul_nonneg hH0.le (sub_nonneg.mpr hH)]
        have := (hD1 A).trans' zero_le_one
        calc _ = (a * (2*H * Q^(4*n+2))) * sizeMark L s A ^ n := by ring
             _ ≤ _ := by gcongr
  have hU (A : Finset Site) (hne : A.Nonempty) : Auxiliary73.seedU L s t j A ≤ ENNReal.ofReal B * D A := by
    apply (hseed j hj A hne).trans
    change _ ≤ ENNReal.ofReal B * ENNReal.ofReal (sizeMark L s A ^ n)
    rw [← ENNReal.ofReal_mul (zero_le_one.trans hB)]
    apply ENNReal.ofReal_le_ofReal
    have hz := z_bound ht hvt j
    apply seed_le hj.le hH hC hCH hd.le hd1 hg hGi hQ (le_max_left _ _) (hz0 _) (normalized_le hsc hvs A)
    · exact Auxiliary71.z_nonneg L t _
    · exact hz.trans (mul_le_mul_of_nonneg_right (htree j hj) (by positivity))
  have hwm := weighted_mark hsc n hQ0.le (fun A hA =>
    (first_second_attach_rate_bounds hL hsc A hA).1.trans hGi)
  have hF' : ENNReal.ofReal F = 1 + treeConst (2*n) := by simp [F, ENNReal.ofReal_add]
  have hNF : ENNReal.ofReal (Q*F) = ENNReal.ofReal Q * (1 + treeConst (2*n)) := by
    rw [ENNReal.ofReal_mul hQ0.le, hF']
  obtain ⟨_, _, hleft, hright, _⟩ := moment_generator hL hsc
  have hden : ENNReal.ofReal (flowG L s * chiReal L s ^ 2) ≠ 0 :=
    (ENNReal.ofReal_pos.mpr (mul_pos hg (sq_pos_of_pos (chiReal_pos
      (by rwa [ENNReal.ofReal_coe_nnreal]))))).ne'
  have hpair : pairEval L s (pairLift fun A B => D A * D B) ≤ ENNReal.ofReal (Q*F) := by
    apply product_mark_bound hsc
    · unfold pairEval
      rw [hleft, mul_comm (ENNReal.ofReal _), ENNReal.mul_div_cancel_right hden ENNReal.ofReal_ne_top, hNF]
      exact hwm
    · unfold pairEval
      rw [hright _ (squaredMark_shift L s n), mul_comm (ENNReal.ofReal _),
        ENNReal.mul_div_cancel_right hden ENNReal.ofReal_ne_top, hNF]
      exact hwm
  have hdom (f : Finset Site → Finset Site → ℝ≥0∞)
      (hf : ∀ A B', A.Nonempty → B'.Nonempty →
        f A B' ≤ ENNReal.ofReal (a*B^2) * (D A * D B')) :
      pairEval L s (pairLift f) ≤ ENNReal.ofReal (Cr*d) :=
    (pair_dom hsc (mul_nonneg ha (sq_nonneg B)) D hpair f hf).trans
      (ENNReal.ofReal_le_ofReal (absorb (H := H) hd hd1 hF hJ0.le n))
  have hcoeff : ENNReal.ofReal (a*B^2) = ENNReal.ofReal (a*B) * ENNReal.ofReal B := by
    rw [pow_two, ← mul_assoc, ENNReal.ofReal_mul (mul_nonneg ha (zero_le_one.trans hB))]
  have hprod {x y : ℝ≥0∞} {A B' : Finset Site} (hx : x ≤ ENNReal.ofReal (a*B) * D A)
      (hy : y ≤ ENNReal.ofReal B * D B') : x*y ≤ ENNReal.ofReal (a*B^2) * (D A * D B') := by
    rw [hcoeff, mul_mul_mul_comm]
    exact mul_le_mul' hx hy
  refine ⟨hdom _ (fun A B' _ hb => hprod (hR A) (hU B' hb)), hdom _ ?_⟩
  intro A B' hA _
  simpa only [mul_comm (R i B') _, mul_comm (D B') (D A)] using hprod (hR B') (hU A hA)

private theorem mark_bounds {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0}
    (hst : s ≤ t) (ht : Auxiliary71.Sub L t)
    {δ M c₀ B d h : ℝ} {K K' : ℕ → ℝ} (H : EntryHistory L δ M c₀ K K' (flowTime L t))
    (hh : flowTime L t - flowTime L s = h) (hd : 0 < d) (hd' : d ≤ 1/100) (hB : 0 < B)
    (hlocal : ∀ b : ℝ≥0, s ≤ b → b ≤ t →
      1/2 ≤ (b : ℝ) ∧ entryS0 L / 2 ≤ flowTime L b ∧ flowLambda L b ≤ 2*d ∧ Auxiliary71.z L b 3 ≤ B) :
    let C := Auxiliary1189.finalConst B
    (∀ A : Finset Site, A.Nonempty → seedU L s t 1 A < ⊤ ∧ seedSpatialMoment L s t 0 A < ⊤) ∧
    Auxiliary1189.N L s (fun A => (seedU L s t 1 A).toReal - 1) ≤
      ENNReal.ofReal (2 * Real.exp (-h / 2) + C * (1+h) * Real.sqrt d) ∧
    Auxiliary1189.N L s (fun A => (seedSpatialMoment L s t 0 A).toReal - 1) ≤
      ENNReal.ofReal (C * (1+h) * Real.sqrt d) ∧
    eta1 L s ≤ ENNReal.ofReal (2*d) := by
  intro C
  have hr := Real.sqrt_pos.2 hd
  have heq := Real.sq_sqrt hd.le
  have rates (b : ℝ≥0) (hb : s ≤ b) (hb' : b ≤ t) :=
    Auxiliary1189.slopes hL H ((ENNReal.coe_le_coe.mpr hb').trans_lt ht) (hlocal b hb hb').1
      (hlocal b hb hb').2.1 (Auxiliary1189.time_mono hb' ht) hr (heq.le.trans hd')
      (by rw [heq]; exact (hlocal b hb hb').2.2.1)
  obtain ⟨_, _, hD⟩ := future_volume_error_norms_of_inputs @future_volume_terminal_derivative
    @future_volume_semigroup_mean future_volume_sprinkling @moment_generator (1/2) (by norm_num)
  have hw := Auxiliary1189.window hL hst ht hh hr hB (fun b hb hb' => by
    obtain ⟨hg, hv, hv', he⟩ := rates b hb hb'
    exact ⟨hg, hv, hv', he, (hlocal b hb hb').2.2.2⟩) (fun b hb hb' hg => by
      have hi := hD L hL s b hb ((ENNReal.coe_le_coe.mpr hb').trans_lt ht) hg
      exact ⟨hi.1, hi.2.1⟩)
  refine ⟨?_, hw.2.1, hw.2.2, ?_⟩
  · obtain ⟨_, _, hsp⟩ := future_volume_sprinkling (1/2) (by norm_num)
    intro A hA
    exact ⟨(Auxiliary1189.derivative hL hst ht A hA).1,
      ((hsp L hL s t hst ht (fun b hb hb' => (rates b hb hb').1)).2.1 A hA).1⟩
  · rw [← heq]
    exact (le_add_right le_rfl).trans (rates s le_rfl hst).2.2.2

private noncomputable abbrev coeff (S Cm Cr : ℝ) :=
  40 + 4*S + 4*S*(2+Cm) + 8*S^2 + 4*Cr + 1

private noncomputable abbrev errCoeff (W c : ℝ) :=
  (1+100*W)*(2/c) + (2/c)^2 + 100*W

-- The case n = 0 permits a second exponent beyond the order of the seed bound.
private theorem zero_left {L : ℕ} (hL : 1 ≤ L) {t : ℝ≥0} (ht : Auxiliary71.Sub L t)
    (hv : vRate L t ≤ 0) (j : ℕ) (hj : j ≤ 1) : Auxiliary71.moment L t 0 j ≤ 1 := by
  have hg := moment_generator hL ht
  have hden := ENNReal.ofReal_pos.mpr (mul_pos (flowG_flowV_bounds hL ht).1
    (pow_pos (Auxiliary2967.chi_pos_at ht) 2))
  let f := fun A : Set Site => ENNReal.ofReal (normalizedVolume L t A) ^ j
  have hf (x : Site) (A : Set Site) : f ((· + x) '' A) = f A := by
    simp only [f, normalizedVolume, (add_left_injective x).encard_image]
  unfold Auxiliary71.moment Auxiliary71.weight
  simp only [pow_zero, one_mul]
  rw [hg.2.2.2.1 f hf, mul_comm, ENNReal.mul_div_cancel_right hden.ne' ENNReal.ofReal_ne_top]
  exact zero_order_marginal hL ht hg.2.1 hg.2.2.2.2.2 hv j hj

private theorem refined {L n : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s ≤ t) (ht : Auxiliary71.Sub L t)
    {d h W S Cm Cr c C : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hW : 1 ≤ W)
    (hh : h = W * Real.log (1/d)) (hS : 0 ≤ S) (hm : 0 ≤ Cm) (hr : 0 ≤ Cr) (hc : 0 < c)
    (hG : 0 < flowG L s) (hscale : c/2 * d ^ (0.287 : ℝ) ≤ flowG L s)
    (hρ₂ : flowG L s / flowG L t ≤ 2) (hρ : flowG L s / flowG L t ≤ 1 + 40*h*d)
    (hη : eta1 L s ≤ ENNReal.ofReal (2*d)) (hv : vRate L t ≤ 0) (hz₁ : Auxiliary71.z L t 1 = 1)
    (hu : Auxiliary1189.N L s (fun A => (seedU L s t 1 A).toReal - 1) ≤
      ENNReal.ofReal (2 * Real.exp (-h / 2) + Cm * (1+h) * Real.sqrt d))
    (hd₀ : Auxiliary1189.N L s (fun A => (seedSpatialMoment L s t 0 A).toReal - 1) ≤
      ENNReal.ofReal (Cm * (1+h) * Real.sqrt d))
    {R : ℕ → Finset Site → ℝ≥0∞}
    (hU : ∀ k ≤ n, ∀ A : Finset Site, A.Nonempty →
      seedU L s t k A ≤ ENNReal.ofReal (S/flowG L s*Auxiliary71.z L t (k+1)) + R k A)
    (hfin : ∀ k A, R k A ≠ ⊤)
    (hrem : ∀ i ≤ n, ∀ j ≤ n,
      pairEval L s (pairLift (fun A B => R i A * seedU L s t j B)) ≤ ENNReal.ofReal (Cr*d) ∧
      pairEval L s (pairLift (fun A B => seedU L s t j A * R i B)) ≤ ENNReal.ofReal (Cr*d))
    (hp : ∀ i ≤ n, ∀ j ≤ n, Auxiliary71.moment L t i j ≤ ENNReal.ofReal (flowG L s / flowG L t) *
      pairEval L s (fun A B => finLift (seedU L s t i) A * finLift (seedU L s t j) B))
    (hBC : coeff S Cm Cr ≤ C) (hBE : coeff S Cm Cr * errCoeff W c ≤ C) :
    let G := flowG L s
    let err := (1 + h) * Real.sqrt d / G + d / G ^ 2 + h * d
    pairEval L s (fun A _ => finLift (fun F => if 2 < attachRate L s 1 F then 1 else 0) A) ≤
      2 * eta1 L s ∧
    ∀ i j : ℕ, i ≤ n → j ≤ 1 →
      Auxiliary71.moment L t i j ≤ ENNReal.ofReal ((1 + C * err) * Auxiliary71.z L t (i + 1) + C * d) ∧
      Auxiliary71.moment L t i j ≤ ENNReal.ofReal ((1 + C * d ^ (1 / 5 : ℝ)) * Auxiliary71.z L t (i + 1) + C * d) := by
  intro G err
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have gen := moment_generator hL hs
  have den := ENNReal.ofReal_pos.mpr (mul_pos hG (pow_pos (Auxiliary2967.chi_pos_at hs) 2))
  constructor
  · unfold pairEval
    rw [gen.2.2.1, mul_comm, ENNReal.mul_div_cancel_right den.ne' ENNReal.ofReal_ne_top]
    exact biased_tail_weight_le hs gen.2.1
  intro i j hi hj
  have hh₀ : 0 ≤ h := hh.symm ▸ mul_nonneg (zero_le_one.trans hW)
    (Real.log_nonneg ((one_le_div hd).mpr hd₁))
  have he : 0 ≤ err := by unfold err G; positivity
  let B := coeff S Cm Cr
  have hB : 0 ≤ B := by unfold B coeff; positivity
  have hC := hB.trans hBC
  by_cases hi₀ : i = 0
  · subst i
    rw [show 0+1 = (1 : ℕ) by rfl, hz₁]
    constructor <;> apply (zero_left hL ht hv j hj).trans <;> rw [← ENNReal.ofReal_one] <;>
      apply ENNReal.ofReal_le_ofReal <;> simp only [mul_one] <;>
      exact le_trans (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_right (by positivity))
  have hjn : j ≤ n := by omega
  let l := (2+Cm)*(1+h)*Real.sqrt d
  have hl : 0 ≤ l := by unfold l; positivity
  have hnorm : Auxiliary1189.N L s (fun A => (seedU L s t j A).toReal - 1) ≤ ENNReal.ofReal l := by
    have hex : Real.exp (-h/2) ≤ Real.sqrt d := hh.symm ▸ exp_lookback_le hd hd₁ hW
    interval_cases j
    · rw [Auxiliary1189.N, norm_seed_zero]
      apply hd₀.trans (ENNReal.ofReal_le_ofReal ?_)
      unfold l
      gcongr
      linarith
    · apply hu.trans (ENNReal.ofReal_le_ofReal ?_)
      unfold l
      nlinarith only [hex, mul_nonneg hh₀ (Real.sqrt_nonneg d)]
  have hz := Auxiliary71.z_nonneg L t (i+1)
  have hzj : Auxiliary71.z L t (j+1) = 1 := by
    interval_cases j
    · exact hz₁
    · change (volumeMoment L t 2).toReal / (chiReal L t * zetaReal L t ^ 1) = 1
      rw [volumeMoment_two, volumeSecondMoment_toReal_eq ht, pow_one,
        div_self (mul_pos (Auxiliary2967.chi_pos_at ht) (zero_lt_one.trans_le (Auxiliary2967.zeta_one_at ht))).ne']
  have ha := mul_nonneg (div_nonneg hS hG.le) hz
  have hb := mul_nonneg (div_nonneg hS hG.le) (Auxiliary71.z_nonneg L t (j+1))
  have hpair := seed_pair_estimate hst ht i j _ _ d l Cr ha hb hd.le hl hr (R i) (R j)
    (hU i hi) (hU j hjn)
    (fun A hA => ne_top_of_le_ne_top (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top, hfin j A⟩)
      (hU j hjn A hA)) hη gen.2.1
    (fun f => Auxiliary60.normalize_pair_marginal den.ne' ENNReal.ofReal_ne_top (gen.2.2.1 f))
    (fun f hf => Auxiliary60.normalize_pair_marginal den.ne' ENNReal.ofReal_ne_top (gen.2.2.2.1 f hf))
    hnorm (hrem i hi j hjn).1 (hrem j hjn i hi).2
  rw [show pairLift (fun A B => seedU L s t i A * seedU L s t j B) =
    (fun A B => finLift (seedU L s t i) A * finLift (seedU L s t j) B) by
      funext A B
      by_cases a : A.Finite <;> by_cases b : B.Finite <;> simp [pairLift, finLift, a, b]] at hpair
  have hraw := (hp i hi j hjn).trans (mul_le_mul_right hpair _)
  rw [← ENNReal.ofReal_mul (div_pos hG (flowG_flowV_bounds hL ht).1).le] at hraw
  have hscalar := scalar_pair_estimate hz hd hG hh₀ hS hm (by norm_num : (0:ℝ) ≤ 40) hr hρ₂ hρ
    ha le_rfl hb (by rw [hzj, mul_one])
  have hfirst : Auxiliary71.moment L t i j ≤ ENNReal.ofReal ((1+B*err)*Auxiliary71.z L t (i+1)+B*d) :=
    hraw.trans (ENNReal.ofReal_le_ofReal hscalar)
  constructor
  · apply hfirst.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr
  · have herr : err ≤ errCoeff W c * d^(1/5:ℝ) := by
      unfold err
      rw [hh]
      exact simplified_error hd hd₁ (zero_le_one.trans hW) hc hscale
    have hmul : B*err ≤ C*d^(1/5:ℝ) := calc
      _ ≤ B*(errCoeff W c*d^(1/5:ℝ)) := mul_le_mul_of_nonneg_left herr hB
      _ ≤ _ := by rw [← mul_assoc]; exact mul_le_mul_of_nonneg_right hBE (by positivity)
    apply hfirst.trans (ENNReal.ofReal_le_ofReal ?_)
    gcongr

private theorem finish_pair {L n : ℕ} (hL₁ : 1 ≤ L) {s t : ℝ≥0} (hst : s ≤ t) (ht : Auxiliary71.Sub L t)
    {d h W S Cm c : ℝ} (hd : 0 < d) (hd₁ : d ≤ 1) (hW : 1 ≤ W) (hh : h = W * Real.log (1/d))
    (hS : 0 < S) (hm : 0 ≤ Cm) (hc : 0 < c) (hG : 0 < flowG L s) (hGt : 0 < flowG L t)
    (ht₀ : 1/2 ≤ (t : ℝ)) (hs₀ : 1/2 ≤ (s : ℝ))
    (hVt : (t : ℝ)^2 * flowG L t^2 ≤ flowV L t)
    (hVs : (s : ℝ)^2 * flowG L s^2 ≤ flowV L s)
    (hscale : c * d ^ (0.287 : ℝ) ≤ flowG L t) (hmono : flowG L t ≤ flowG L s)
    (hratio : |flowG L s / flowG L t - 1| ≤ 40*d*h) (hdh : 80*d*h ≤ 1)
    (hη : eta1 L s ≤ ENNReal.ofReal (2*d)) (hv : vRate L t ≤ 0) (hz₁ : Auxiliary71.z L t 1 = 1)
    (hmark : Auxiliary1189.N L s (fun A => (seedU L s t 1 A).toReal - 1) ≤
      ENNReal.ofReal (2 * Real.exp (-h / 2) + Cm * (1+h) * Real.sqrt d))
    (hsp : Auxiliary1189.N L s (fun A => (seedSpatialMoment L s t 0 A).toReal - 1) ≤
      ENNReal.ofReal (Cm * (1+h) * Real.sqrt d))
    (hu : ∀ k ≤ n, ∀ A : Finset Site, A.Nonempty →
      seedU L s t k A ≤ ENNReal.ofReal (S / flowG L s * Auxiliary71.z L t (k+1) +
        S * d ^ (10*(n+2)) / flowG L s ^ (2*k+2) * (1 + normalizedVolume L s A ^ k)))
    (hp : ∀ i ≤ n, ∀ j ≤ n, Auxiliary71.moment L t i j ≤ ENNReal.ofReal (flowG L s / flowG L t) *
      pairEval L s (fun A B => finLift (seedU L s t i) A * finLift (seedU L s t j) B))
    (B : ℝ) :
    let J := max 1 (2/c)
    let H := 1 + S + ∑ k ∈ Finset.range (n+1), (treeConst k : ℝ)
    let Cr := (3*H^2)^2 * J^(8*(n+1)+5) * (1 + (treeConst (2*(n+1)) : ℝ))
    let D := coeff S Cm Cr
    let C := max (max B Cm) (max D (D * errCoeff W c))
    let G := flowG L s
    let err := (1 + h) * Real.sqrt d / G + d / G ^ 2 + h * d
    pairEval L s (fun A _ => finLift (fun F => if 2 < attachRate L s 1 F then 1 else 0) A) ≤
      2 * eta1 L s ∧
    ∀ i j : ℕ, i ≤ n → j ≤ 1 →
      Auxiliary71.moment L t i j ≤ ENNReal.ofReal ((1 + C * err) * Auxiliary71.z L t (i + 1) + C * d) ∧
      Auxiliary71.moment L t i j ≤ ENNReal.ofReal ((1 + C * d ^ (1 / 5 : ℝ)) * Auxiliary71.z L t (i + 1) + C * d) := by
  intro J H Cr D C G err
  have hsc := (ENNReal.coe_le_coe.mpr hst).trans_lt ht
  have hJ : 1 ≤ J := le_max_left _ _
  have hH : 1 ≤ H := by unfold H; exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hS.le) (by positivity)
  have hg₁ : c*d ≤ flowG L t := by
    refine le_trans (mul_le_mul_of_nonneg_left ?_ hc.le) hscale
    simpa using Real.rpow_le_rpow_of_exponent_ge hd hd₁ (by norm_num : (0.287:ℝ) ≤ 1)
  have hJ₀ := zero_le_one.trans hJ
  have hJc : 2 ≤ J*c := (div_le_iff₀ hc).mp (le_max_right _ _)
  have hJt : 2*d ≤ J*flowG L t := by
    linarith only [mul_le_mul_of_nonneg_left hg₁ hJ₀, mul_le_mul_of_nonneg_right hJc hd.le]
  obtain ⟨hGi, hvs⟩ := reciprocal_scales hs₀ hd hG
    (hJt.trans (mul_le_mul_of_nonneg_left hmono hJ₀)) hVs
  have htree (j : ℕ) (hj : j < n+1) : (treeConst j : ℝ) ≤ H :=
    le_add_of_nonneg_of_le (by positivity) (Finset.single_le_sum
      (f := fun k => (treeConst k : ℝ)) (fun _ _ => by positivity) (Finset.mem_range.mpr hj))
  -- Apply the remainder estimate at rank n + 1 to match the lookback exponent.
  have hrem := remainder_pairs hL₁ hst ht hd hd₁ hJ hH hS.le
    (show S ≤ H by unfold H; exact le_add_of_le_of_nonneg (le_add_of_nonneg_left zero_le_one) (by positivity)) htree hGi hvs
    (reciprocal_scales ht₀ hd hGt hJt hVt).2 (fun k hk => hu k (Nat.le_of_lt_succ hk))
  let R (i : ℕ) (A : Finset Site) := ENNReal.ofReal
    (S*d^(10*(n+2))/G^(2*i+2) * (1+normalizedVolume L s A^i))
  refine refined (n := n) (h := h) (R := R) (C := C) hL₁ hst ht hd hd₁ hW hh hS.le hm (show 0 ≤ Cr by unfold Cr; positivity)
    hc hG ?_ ?_ ?_ hη hv hz₁ hmark hsp ?_ (fun _ _ => ENNReal.ofReal_ne_top)
    (fun i hi j hj => hrem i (Nat.lt_succ_of_le hi) j (Nat.lt_succ_of_le hj)) hp
    ((le_max_left _ _).trans (le_max_right _ _)) ((le_max_right _ _).trans (le_max_right _ _))
  · exact le_trans (mul_le_mul_of_nonneg_right (half_le_self hc.le) (by positivity)) (hscale.trans hmono)
  · linarith only [(abs_le.mp hratio).2, hdh]
  · linarith only [(abs_le.mp hratio).2]
  · intro k hk A hA
    have hn : 0 ≤ normalizedVolume L s A :=
      div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (Auxiliary2967.zeta_one_at hsc))
    unfold R G
    rw [← ENNReal.ofReal_add (mul_nonneg (div_nonneg hS.le hG.le) (Auxiliary71.z_nonneg L t (k+1))) (by positivity)]
    exact hu k hk A hA

end Auxiliary1348
end Z6
