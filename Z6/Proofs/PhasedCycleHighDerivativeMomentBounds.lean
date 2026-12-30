module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.PhasedCycleHighDerivativeMomentBoundsAux
import all Z6.Proofs.CycleGeneratorChordBound
import all Z6.Proofs.CycleGeneratorChordBoundAux
import all Z6.Proofs.PhasedOuterDerivativeLimitAux
import all Z6.Proofs.PhasedOuterIntegrabilityAux
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.LastVisitPairDeletionBoundAux
import all Z6.Proofs.PathDeficitsLeClosingCycleAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.DeficitPositivityAux
import all Z6.Proofs.PhasedCycleMergerEquationAndErrorPartB
import all Z6.Proofs.PhasedCycleMergerEquationAndErrorPartBAux
import all Z6.Proofs.DeletedMeanPhasedAttachmentVolume
import all Z6.Proofs.PhasedDeficitPathInnerDerivative
import all Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import all Z6.Proofs.VolumeMarkedPathMarkedDerivativeAux
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.DeficitPathExteriorRootPivotalTailAux
import Z6.Spatial.RangeLeCorrlengthHistory
import Z6.Assembly.SpatialMomentFlow
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.SmallFrequency

/-!
# Higher derivatives of marked cycles in physical frequency

The auxiliary module bounds the weighted cycle mass by two-contact switching. Here the phase and
both generator terms are expressed as absolutely convergent series with these same weights. On the
unit frequency ball the two-point transform stays away from zero. The product identity for the
joining-pair transform then controls the Rayleigh term by induction on derivative order.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6

namespace Auxiliary1317
noncomputable section
private abbrev X := Fin 6 → ℤ
variable {L r m R : ℕ} {β : ℝ≥0} {C ξ B : ℝ}
private theorem series {ι : Type*} {g : ι → Space → ℂ} {u : ι → ℝ≥0∞}
    (h : ∀ i, Ctrl m ξ (g i) (u i)) (hb : ∑' i, u i ≤ ENNReal.ofReal B) :
    Ctrl m ξ (fun w => ∑' i, g i w) (ENNReal.ofReal B) ∧ ∀ w, Summable (fun i => g i w) := by
  have ht := ne_top_of_le_ne_top ENNReal.ofReal_ne_top hb
  refine ⟨(ctrl_sum h).mono hb, fun w => .of_norm_bounded (ENNReal.summable_toReal ht) fun i => ?_⟩
  have hi := (ENNReal.lt_top_of_tsum_ne_top ht i).ne
  have hu : ‖g i w‖ₑ ≤ u i := by
    simpa only [← ofReal_norm, norm_iteratedFDeriv_zero, pow_zero, ENNReal.ofReal_one, mul_one]
      using (h i hi).2 0 (Nat.zero_le _) w
  simpa only [toReal_eNorm] using ENNReal.toReal_mono hi hu

private theorem marks (hξ : 0 < ξ) (m : ℕ) (A B : Finset X) :
    Ctrl m ξ (fun k => fourierVolume (-k) A * fourierVolume k B) (marksW ξ m A B) := by
  have h := ctrl_sum fun v : (A : Set X) => ctrl_sum fun w : (B : Set X) => phase hξ m (w.val-v.val)
  convert h using 1 <;> try rfl
  funext k
  simp only [Auxiliary580.phase_sub, tsum_mul_left, tsum_mul_right]
  exact (congrArg₂ (· * ·) (Finset.tsum_subtype A _) (Finset.tsum_subtype B _)).symm

private theorem Ctrl.neg {f : Space → ℂ} {b : ℝ≥0∞} (h : Ctrl m ξ f b) :
    Ctrl m ξ (fun w => f (-w)) b := by
  intro ht
  let e : Space ≃ₗᵢ[ℝ] Space := LinearIsometryEquiv.neg ℝ
  change ContDiff ℝ m (f ∘ e) ∧ _
  refine ⟨(h ht).1.comp e.contDiff, fun i hi w => ?_⟩
  change ‖iteratedFDeriv ℝ i (f ∘ e) w‖ₑ ≤ _
  rw [← ofReal_norm, e.norm_iteratedFDeriv_comp_right, ofReal_norm]
  exact (h ht).2 i hi _

-- Resolve each attachment through its first site and sum over the deleted two-point law.
private theorem growth (a : Ready L β m R C) (A B U : Finset X) :
    Ctrl m (corrLength L β) (fun k => Auxiliary2972.raw L β A U (-k) * fourierVolume k B)
      (ENNReal.ofReal (3^m) * (susceptibility L β * ENNReal.ofReal C) * marksW (corrLength L β) m A B) := by
  let J (x u : X) := ENNReal.ofReal (interaction L (x-u))
  have h := ctrl_sum fun x : X => ctrl_sum fun u : (A : Set X) =>
    (ctrl_sum fun v : X => (ctrl_sum fun w : (B : Set X) =>
      phase a.hξ m (w.val-v)).scale (twoPointOff L β U x v)).scale (J x u.val)
  have he (k : Space) : Auxiliary2972.raw L β A U (-k) * fourierVolume k B =
      ∑' x : X, ∑' u : (A : Set X), ((J x u.val).toReal : ℂ) *
        ∑' v : X, ((twoPointOff L β U x v).toReal : ℂ) *
          ∑' w : (B : Set X), F16.latticePhase k (w.val-v) := by
    rw [Auxiliary2972.raw, (Auxiliary543.attachment_mean A U (-k) (Auxiliary545.om a.hb U)).2, Finset.sum_mul]
    symm
    have hu (x : X) : (∑' u : (A : Set X), ((J x u.val).toReal : ℂ)) = (attachWeight L A x : ℂ) := by
      simp only [J, ENNReal.toReal_ofReal (Bridge.interaction_nonneg _ _), attachWeight, Complex.ofReal_sum]
      exact Finset.tsum_subtype A (fun u => (interaction L (x-u) : ℂ))
    rw [tsum_eq_sum (s := Auxiliary47.attachCandidates L A)]
    · refine Finset.sum_congr rfl fun x _ => ?_
      rw [tsum_mul_right, hu, ← (Auxiliary543.site_mean (Auxiliary545.om a.hb U x) (-k)).2.tsum_eq, mul_assoc]
      congr 1
      rw [← tsum_mul_right]
      refine tsum_congr fun v => ?_
      simp only [Auxiliary580.phase_sub, tsum_mul_left]
      have hB : (∑' w : (B : Set X), F16.latticePhase k w.val) = fourierVolume k B :=
        Finset.tsum_subtype B (F16.latticePhase k)
      rw [hB]; ring
    · intro x hx
      rw [tsum_mul_right, hu, Auxiliary47.attachWeight_zero_of_notMem L A x hx, Complex.ofReal_zero, zero_mul]
  simp_rw [he]
  refine h.mono ?_
  · rw [tsum_comm, marksW, ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun u => ?_
    let t := ENNReal.ofReal (3^m)
    let S := ∑' w : (B : Set X), W (corrLength L β) m (w.val-u.val)
    let D := t * (susceptibility L β * ENNReal.ofReal C) * S
    refine le_trans (b := ∑' x, J x u.val * D) (tsum_le_tsum fun x => ?_) ?_
    · by_cases hx : 0 < interaction L (x-u.val)
      · apply mul_le_mul_right
        have hy := a.hj (u.val-x) (by rw [← Bridge.interaction_neg, neg_sub]; exact hx)
        refine le_trans ?_ (mul_le_mul_left (mul_le_mul_right (W_off a.hb a.mu U x) t) S)
        rw [← ENNReal.tsum_mul_left (a := t), ← ENNReal.tsum_mul_right]
        refine tsum_le_tsum fun v => ?_
        unfold S
        rw [mul_left_comm t, mul_assoc, ← ENNReal.tsum_mul_left (a := t * _)]
        refine mul_le_mul_right (tsum_le_tsum fun w => ?_) _
        rw [mul_assoc]
        exact (W_step a.hξ m v x u.val w.val hy).trans (mul_le_mul_right
          (max_le (le_mul_of_one_le_right zero_le (W_one _ _ _))
            (le_mul_of_one_le_left zero_le (W_one _ _ _))) _)
      · simp [J, ENNReal.ofReal_eq_zero.mpr (not_lt.mp hx)]
    · rw [ENNReal.tsum_mul_right]
      exact mul_le_of_le_one_left' (Auxiliary574.tsum_interaction_sub_le_one L u.val)

open Auxiliary2972
variable [NeZero r]
private theorem zr (L : ℕ) (β : ℝ≥0) (A : Tuple r) :
    (z L β A).toReal = Auxiliary890.pathMass L β A * endRate L A := by
  have he : {ω | Auxiliary877.pathOccurs ω A} = if 0 ∈ A 0 then Auxiliary155.tupleEvent A else ∅ := by
    ext ω; by_cases h0 : 0 ∈ A 0 <;> simp [Auxiliary878.occ_iff,h0]
  have hc : (cycleWeight L (sets A)).toReal = (pathWeight L A).toReal * endRate L A := by
    rw [closed, cycleWeight, ENNReal.toReal_prod]; rfl
  rw [z, Auxiliary890.pathMass, he, Auxiliary155.siteWeight, ENNReal.toReal_mul, ENNReal.toReal_mul, hc]
  split <;> simp [Measure.real]; ring

omit [NeZero r] in
private theorem cr (hL : 1 ≤ L) (A : Tuple r) : (cs L A).toReal = Auxiliary878.chords L A := by
  have ht (j l : Fin r) : mergeRate L (A j) (A l) ≠ ⊤ :=
    ((Auxiliary243.mergeRate_le_card hL _ _).trans_lt (by finiteness)).ne
  unfold cs
  rw [ENNReal.toReal_sum (fun j _ => ENNReal.sum_ne_top.mpr fun l _ => ht j l)]
  exact Finset.sum_congr rfl fun j _ => ENNReal.toReal_sum fun l _ => ht j l

private def grow (L : ℕ) (β : ℝ≥0) (i : Fin r) (A : Tuple r) (k : Space) :=
  ((z L β A).toReal : ℂ) * (raw L β (A 0) (pathUnion A) (-k) * fourierVolume k (A i))
private def loss (L : ℕ) (β : ℝ≥0) (i : Fin r) (A : Tuple r) (k : Space) :=
  (((z L β A * cs L A).toReal : ℂ)) * (fourierVolume (-k) (A 0) * fourierVolume k (A i))
private def gB (L : ℕ) (β : ℝ≥0) (m r : ℕ) (C : ℝ) :=
  3^m * (chiReal L β * C) * budget L β r C
private def lB (L : ℕ) (β : ℝ≥0) (R r : ℕ) (C : ℝ) :=
  (R : ℝ)^2 * (budget L β r C * (flowG L β * chiReal L β))
private theorem gr (a : Ready L β m R C) (hr : r ≤ R) (hs : Sw L β m r) (i : Fin r) (hi : i ≠ 0) :
    Ctrl m (corrLength L β) (fun k => ∑' A, grow L β i A k) (ENNReal.ofReal (gB L β m r C)) ∧
    ∀ k, Summable (fun A => grow L β i A k) := by
  refine series (fun A => (growth a (A 0) (A i) (pathUnion A)).scale (z L β A)) ?_
  have := a.hχ
  have := a.hC
  have hu : ENNReal.ofReal (chiReal L β) = susceptibility L β := by
    rw [chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top a.hb).ne]
  rw [gB, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul (by positivity),
    ENNReal.ofReal_mul (by positivity), hu]
  refine le_trans ?_ (mul_le_mul_right (a.plain hr hs i hi) _)
  rw [← ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun A => (mul_left_comm _ _ _).le

private def H (L : ℕ) (β : ℝ≥0) (i : Fin r) := phasedCycleSum L β r i
private def E (L : ℕ) (β : ℝ≥0) (i : Fin r) (k : Space) :=
  ((∑' A, grow L β i A k) + (∑' A, grow L β (-i) A (-k))) - ∑' A, loss L β i A k
private def Dβ (L : ℕ) (β : ℝ≥0) (i : Fin r) (k : Space) : ℂ :=
  ((i.val : ℝ)+1) • phasedCycleSum L β (r+1) i.succ k +
    ((r : ℝ)-i.val+1) • phasedCycleSum L β (r+1) i.castSucc k + E L β i k
-- Use uniqueness of the two real projected sums to recover the complex derivative.
private theorem bridge (a : Ready L β m R C) (hr : r ≤ R) (hs : Sw L β m r) (i : Fin r) (hi : i ≠ 0) :
    Ctrl m (corrLength L β) (H L β i) (ENNReal.ofReal (budget L β r C)) ∧
    Ctrl m (corrLength L β) (fun k => ∑' A, loss L β i A k) (ENNReal.ofReal (lB L β R r C)) ∧
    ∀ k, HasDerivWithinAt (fun b : ℝ => phasedCycleSum L b.toNNReal r i k)
      (Dβ L β i k) (Ici 0) β := by
  have hl := series (fun A : Tuple r => (marks a.hξ m (A 0) (A i)).scale (z L β A * cs L A))
    (by refine le_trans (tsum_le_tsum fun A => ?_) (a.chord hr hs i hi); exact (mul_right_comm _ _ _).le :
      _ ≤ ENNReal.ofReal (lB L β R r C))
  have hp := series (fun A : Tuple r => (marks a.hξ m (A 0) (A i)).scale (z L β A))
    (a.plain hr hs i hi)
  refine ⟨?_, hl.1, fun k => ?_⟩
  · convert hp.1 using 1
    funext k
    have he (q : Proj) := (phase_transfer a.hL a.hb0 a.hb i q k).2 β le_rfl
    have hq (q : Proj) := (he q).unique ((q.hasSum (hp.2 k).hasSum).congr_fun (by
      intro A; simp only [zr, ← Complex.real_smul, map_smul, smul_eq_mul, val, pc, mul_assoc]))
    exact Complex.ext (hq Complex.reCLM) (hq Complex.imCLM)
  · have proj (q : Proj) : HasDerivWithinAt (fun b : ℝ => q (phasedCycleSum L b.toNNReal r i k))
        (q (Dβ L β i k)) (Ici 0) β := by
      obtain ⟨u,v,w,hu,hv,hw,hd⟩ := variation a.hL a.hb i hi q k
      have ul : u = q (∑' A, loss L β i A k) := hu.unique ((q.hasSum (hl.2 k).hasSum).congr_fun (by
        intro A; simp only [ENNReal.toReal_mul,zr,cr a.hL,← Complex.real_smul,map_smul,smul_eq_mul,val,pc]; ring))
      have gg (j : Fin r) (hj : j ≠ 0) (x : Space) :=
        q.hasSum ((gr a hr hs j hj).2 x).hasSum
      have vg := hv.unique ((gg i hi k).congr_fun (by
        intro A; simp only [grow,zr,gl_eq a.hL a.hb,← Complex.real_smul,map_smul,smul_eq_mul,mul_assoc]))
      have wg := hw.unique ((gg (-i) (neg_ne_zero.mpr hi) (-k)).congr_fun (by
        intro A; simp only [grow,zr,gl_eq a.hL a.hb,← Complex.real_smul,map_smul,smul_eq_mul,mul_assoc]))
      rw [ul,vg,wg] at hd
      simp only [Dβ,E,map_add,map_sub,map_smul,smul_eq_mul]
      convert hd using 1; ring
    simpa only [Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im,Pi.add_def] using
      (proj Complex.reCLM).ofReal_comp.add ((proj Complex.imCLM).ofReal_comp.mul_const Complex.I)

private def line (w : Space) (e : Fin 6) (t : ℝ) := w + t • EuclideanSpace.single e (1 : ℝ)
private structure Jet (m : ℕ) (ξ : ℝ) (w : Space) (f : Space → ℂ) (B : ℝ) : Prop where
  hd : ContDiffAt ℝ m f w
  bd : ∀ e, ∀ i : ℕ, i ≤ m → ‖iteratedDeriv i (f ∘ line w e) 0‖ ≤ B * ξ^i
private theorem Ctrl.jet {f : Space → ℂ} {w : Space} (hf : Ctrl m ξ f (ENNReal.ofReal B)) (hB : 0 ≤ B) (hx : 0 < ξ) :
    Jet m ξ w f B := by
  obtain ⟨hd,hu⟩ := hf ENNReal.ofReal_ne_top
  refine ⟨hd.contDiffAt, fun e i hi => ?_⟩
  unfold Function.comp line
  rw [Auxiliary861.iteratedDeriv_line i f w (EuclideanSpace.single e 1) (hd.contDiffAt.of_le (by exact_mod_cast hi))]
  refine (ContinuousMultilinearMap.le_opNorm _ _).trans ?_
  simpa [ENNReal.toReal_ofReal hB, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hx.le _)]
    using ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top) (hu i hi w)
private theorem cd {f : Space → ℂ} {w : Space} (hf : ContDiffAt ℝ m f w) (e : Fin 6) :
    ContDiffAt ℝ m (f ∘ line w e) (0 : ℝ) :=
  ContDiffAt.comp (0 : ℝ) (by simpa [line] using hf : ContDiffAt ℝ m f (line w e 0)) (by unfold line; fun_prop)
private theorem Jet.plus {f g : Space → ℂ} {w : Space} {D : ℝ} (hf : Jet m ξ w f B) (hg : Jet m ξ w g D)
    (c : ℂ) : Jet m ξ w (fun x => f x + c * g x) (B + ‖c‖ * D) := by
  refine ⟨hf.hd.add (contDiffAt_const.mul hg.hd), fun e i hi => ?_⟩
  have hi' : (i : WithTop ℕ∞) ≤ m := by exact_mod_cast hi
  change ‖iteratedDeriv i ((f ∘ line w e) + fun u => c * (g ∘ line w e) u) 0‖ ≤ _
  rw [iteratedDeriv_add ((cd hf.hd e).of_le hi')
    ((contDiffAt_const.mul (cd hg.hd e)).of_le hi'), iteratedDeriv_const_mul_field]
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, add_mul, mul_assoc]
  exact add_le_add (hf.bd e i hi) (mul_le_mul_of_nonneg_left (hg.bd e i hi) (norm_nonneg _))

private theorem conv {u v : ℝ → ℂ} {k j : ℕ} (hj : j ≤ k+1) (hk : k ≤ m)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : 0 < ξ)
    (hu : ∀ i, i < j → ‖iteratedDeriv i u 0‖ ≤ B * ξ^i)
    (hv : ∀ i, i ≤ m → ‖iteratedDeriv i v 0‖ ≤ C * ξ^i) :
    ‖∑ i ∈ Finset.range j, (k.choose i : ℂ) * iteratedDeriv i u 0 * iteratedDeriv (k-i) v 0‖ ≤
      2^m * (B*C*ξ^k) := by
  refine (norm_sum_le _ _).trans ?_
  have h : (∑ i ∈ Finset.range j, (k.choose i : ℝ)) ≤ 2^m := by
    refine (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hj)
      (fun i _ _ => Nat.cast_nonneg _)).trans ?_
    rw [← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow, Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) hk
  refine le_trans ?_ (mul_le_mul_of_nonneg_right h (by positivity))
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i hi => ?_
  have hij := Finset.mem_range.mp hi
  rw [norm_mul, norm_mul, Complex.norm_natCast]
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hu i hij) (by positivity))
    (hv _ (by omega)) (norm_nonneg _) (by positivity)).trans_eq ?_
  calc
    _ = (k.choose i : ℝ) * (B*C*(ξ^i * ξ^(k-i))) := by ring
    _ = _ := by rw [← pow_add,Nat.add_sub_of_le (by omega)]

private def amp (m : ℕ) (C : ℝ) := 1 + 4 * 2^m * C
-- Isolate the top derivative of q in the Leibniz rule for q * g = f * h.
private theorem quotient {f g h q : Space → ℂ} {w : Space} (hf : Jet m ξ w f B) (hg : Jet m ξ w g C) (hh : Jet m ξ w h C)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hx : 0 < ξ) (hn : 1/2 ≤ ‖g w‖)
    (he : ∀ x, q x * g x = f x * h x) :
    Jet m ξ w q (amp m C ^ (m+1) * B) := by
  have hn' : g w ≠ 0 := norm_pos_iff.mp (by linarith)
  have hd : ContDiffAt ℝ m q w := by
    refine ((hf.hd.mul hh.hd).mul (hg.hd.inv hn')).congr_of_eventuallyEq ?_
    filter_upwards [hg.hd.continuousAt.eventually_ne hn'] with x hx'
    exact (eq_div_iff hx').mpr (he x) |>.trans (div_eq_mul_inv _ _)
  refine ⟨hd, fun e k hk => ?_⟩
  let A := amp m C
  have ha : 1 ≤ A := le_add_of_nonneg_right (by positivity)
  have hp : 0 < A := by linarith
  suffices ‖iteratedDeriv k (q ∘ line w e) 0‖ ≤ A^(k+1)*B*ξ^k from
    this.trans (by change _ ≤ A^(m+1)*B*ξ^k; gcongr)
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    have hk' : (k : WithTop ℕ∞) ≤ m := by exact_mod_cast hk
    have eq : (q ∘ line w e) * (g ∘ line w e) = (f ∘ line w e) * (h ∘ line w e) :=
      funext fun t => he _
    have hv := congrArg (fun a : ℝ → ℂ => iteratedDeriv k a (0 : ℝ)) eq
    rw [iteratedDeriv_mul ((cd hd e).of_le hk') ((cd hg.hd e).of_le hk'),
      iteratedDeriv_mul ((cd hf.hd e).of_le hk') ((cd hh.hd e).of_le hk'),
      Finset.sum_range_succ, Nat.choose_self, Nat.cast_one, one_mul, Nat.sub_self,
      iteratedDeriv_zero, Function.comp_apply, show line w e 0 = w by simp [line]] at hv
    have hu (i : ℕ) (hi : i < k) : ‖iteratedDeriv i (q ∘ line w e) 0‖ ≤ A^k * B * ξ^i :=
      (ih i hi (by omega)).trans (by gcongr; exact hi)
    have hh' := (norm_sub_le _ _).trans (add_le_add
      (conv le_rfl hk hB hC hx (fun i hi => hf.bd e i (by omega)) (hh.bd e))
      (conv (Nat.le_succ k) hk (mul_nonneg (pow_nonneg hp.le _) hB) hC hx hu (hg.bd e)))
    rw [← eq_sub_of_add_eq' hv, norm_mul] at hh'
    have ht := (mul_le_mul_of_nonneg_left hn (norm_nonneg _)).trans hh'
    have hl := mul_le_mul_of_nonneg_right (one_le_pow₀ ha (n := k))
      (show 0 ≤ 2^m * (B*C*ξ^k) by positivity)
    rw [pow_succ, show A^k * A = A^k * (1 + 4 * 2^m * C) from rfl]
    linarith [show 0 ≤ A^k*B*ξ^k by positivity]

private def transF (p : X → ℝ) (w : Space) := ∑' z, (p z : ℂ) • mFourier z (Auxiliary543.freq w)
private theorem fourier (hx : 0 < ξ) {p : X → ℝ} (hp : ∀ z, 0 ≤ p z)
    (ht : ∑' z, ENNReal.ofReal (p z) * W ξ m z ≤ ENNReal.ofReal C) :
    Ctrl m ξ (transF p) (ENNReal.ofReal C) := by
  have h := (ctrl_sum fun z => (phase hx m z).scale (ENNReal.ofReal (p z))).mono ht
  unfold transF
  simpa only [Auxiliary543.phase, smul_eq_mul, ENNReal.toReal_ofReal (hp _)] using h
private def Q (L : ℕ) (β : ℝ≥0) (i : Fin r) (w : Space) :=
  markRayleigh L β (Auxiliary543.freq w) * H L β i w
private def IdRay (L : ℕ) (β : ℝ≥0) := ∀ θ : UnitAddTorus (Fin 6),
    (∑' z, (sigmaLaw L β z : ℂ) • mFourier z θ) =
      markRayleigh L β θ * (phi L β θ : ℂ)
private theorem ray (a : Ready L β m R C) (hid : IdRay L β) (i : Fin r) (w : Space)
    (hw : ‖w‖ * corrLength L β ≤ 1)
    (hp : Jet m (corrLength L β) w (H L β i) (budget L β r C)) :
    Jet m (corrLength L β) w (Q L β i) (amp m C ^ (m+1) * budget L β r C) := by
  refine quotient hp ((fourier a.hξ (normalizedTwoPoint_nonneg L β) a.mu).jet a.hC.le a.hξ)
    ((fourier a.hξ a.sn a.sig).jet a.hC.le a.hξ) (a.units r).2.le a.hC.le a.hξ ?_ ?_
  · let θ := Auxiliary543.freq w
    have h : torusFreqNorm θ ≤ ‖w‖ := by
      have he : θ = F19.rescaledTorusFrequency 1 w := by
        funext i; simp [θ,Auxiliary543.freq,F19.rescaledTorusFrequency]
      rw [he]; exact Auxiliary855.torusFreqNorm_le w
    have ht : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
    have hc := a.hξ
    have hq : torusFreqNorm θ ^ 2 * xiSqReal L β ≤ 1 := by
      rw [← corrLength_sq, ← mul_pow]
      exact pow_le_one₀ (by positivity) ((mul_le_mul_of_nonneg_right h hc.le).trans hw)
    change 1/2 ≤ ‖phiHat L β θ‖
    rw [phiHat_eq_ofReal_phi, Complex.norm_real, Real.norm_eq_abs]
    exact le_trans (by linarith [one_sub_phi_le a.hL a.hb θ]) (le_abs_self _)
  · intro x
    change Q L β i x * phiHat L β (Auxiliary543.freq x) = _
    rw [Q,phiHat_eq_ofReal_phi, transF, hid]
    ring

private def remF (L : ℕ) (β : ℝ≥0) (i : Fin r) (w : Space) :=
  E L β i w + (-((2 * flowG L β * chiReal L β : ℝ) : ℂ)) * Q L β i w
private def errB (L : ℕ) (β : ℝ≥0) (m R r : ℕ) (C : ℝ) :=
  gB L β m r C + gB L β m r C + lB L β R r C +
    2 * flowG L β * chiReal L β * (amp m C ^ (m+1) * budget L β r C)
private theorem estimate (a : Ready L β m R C) (hr : r ≤ R) (hs : Sw L β m r)
    (hid : IdRay L β) (i : Fin r) (hi : i ≠ 0) (w : Space) (hw : ‖w‖ * corrLength L β ≤ 1) :
    Jet m (corrLength L β) w (remF L β i) (errB L β m R r C) ∧
    Jet m (corrLength L β) w (H L β i) (budget L β r C) ∧
    ∀ k, HasDerivWithinAt (fun b : ℝ => phasedCycleSum L b.toNNReal r i k)
      (Dβ L β i k) (Ici 0) β := by
  obtain ⟨hp,hl,hd⟩ := bridge a hr hs i hi
  have hB := (a.units r).2
  have := a.hg
  have := a.hχ
  have := a.hC
  have hj := hp.jet (w := w) hB.le a.hξ
  have hg : 0 ≤ gB L β m r C := by unfold gB; positivity
  have h1 := (gr a hr hs i hi).1.jet (w := w) hg a.hξ
  have h2 := (gr a hr hs (-i) (neg_ne_zero.mpr hi)).1.neg.jet (w := w) hg a.hξ
  have h3 := hl.jet (w := w) (by unfold lB; positivity) a.hξ
  have h4 := ray a hid i w hw hj
  refine ⟨?_, hj, hd⟩
  unfold remF E errB
  simpa only [norm_neg, norm_one, one_mul, neg_one_mul, sub_eq_add_neg, Complex.norm_real,
    Real.norm_of_nonneg (by positivity : 0 ≤ 2 * flowG L β * chiReal L β)] using
    (((h1.plus h2 1).plus h3 (-1)).plus h4 (-((2 * flowG L β * chiReal L β : ℝ) : ℂ)))

private def factorC (m R : ℕ) (C : ℝ) :=
  2 * 3^m * C + ((R : ℝ)^2 + 2 * amp m C ^ (m+1) + 1)
private theorem factorC_pos (m R : ℕ) (hC : 0 < C) : 0 < factorC m R C := by
  unfold factorC amp; positivity

-- The window lower bound on G costs at most one further inverse power of lambda.
private theorem finish (a : Ready L β m R C) (r : ℕ) {c : ℝ} (hc : 0 < c)
    (hg : c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β) :
    errB L β m R r C * corrLength L β^m / (flowG L β * chiReal L β) +
        budget L β r C * corrLength L β^m ≤
      (factorC m R C * C / c^2) * corrLength L β^m * cycleUnitU L β r * flowLambda L β ^ (-2 : ℝ) := by
  have hG := a.hg
  have hχ := a.hχ
  have hd := a.hd
  have hξ := a.hξ
  have hC := a.hC
  obtain ⟨hu,hb⟩ := a.units r
  have hh := (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd a.hd1
    (by norm_num : (0.287 : ℝ) ≤ 1/2)) hc.le).trans hg
  rw [← Real.sqrt_eq_rpow] at hh
  have hh' := pow_le_pow_left₀ (by positivity) hh 2
  rw [mul_pow,Real.sq_sqrt hd.le] at hh'
  have ha : 0 ≤ (R : ℝ)^2 + 2 * amp m C ^ (m+1) + 1 := by unfold amp; positivity
  have hf := factorC_pos m R hC
  calc
    _ = (2 * 3^m * C + ((R : ℝ)^2 + 2 * amp m C ^ (m+1) + 1) * flowG L β) *
        (budget L β r C * corrLength L β^m / flowG L β) := by
      unfold errB gB lB
      field_simp
      ring
    _ ≤ factorC m R C * (budget L β r C * corrLength L β^m / flowG L β) :=
      mul_le_mul_of_nonneg_right (add_le_add le_rfl (mul_le_of_le_one_right ha a.hg1)) (by positivity)
    _ = (factorC m R C * C * corrLength L β^m * cycleUnitU L β r) /
        (flowLambda L β * flowG L β^2) := by unfold budget; field_simp
    _ ≤ (factorC m R C * C * corrLength L β^m * cycleUnitU L β r) /
        (flowLambda L β * (c^2 * flowLambda L β)) := by gcongr
    _ = _ := by rw [Real.rpow_neg hd.le,Real.rpow_two]; field_simp

end
end Auxiliary1317
open Auxiliary1317

-- The pair-tail and scalar-comparison premises require a smaller tolerance than
-- the target assumes. We use the rate and volume moment bounds in setup and
-- the elementary low-frequency estimate in ray instead.
set_option linter.unusedVariables false in
/-- Take directional derivatives in physical frequency. The function differentiated for the error is
the remainder of the phased generator equation. -/
theorem phased_cycle_high_derivative_moment_bounds_of_inputs
    (h_two_seeded_cycle_switching : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (r : ℕ) (_inst : NeZero r) (hr : 2 ≤ r) (i : Fin r) (hi : i ≠ 0)
    (g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
      (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞)
    (hg : ∀ A H v w x y, Measurable (fun ω => g ω A H v w x y)),
    ∀ k a : Fin r, a ≤ k → k < i →
    let Site := Fin 6 → ℤ
    let last := Fin.rev (0 : Fin r)
    let cycle :=
      (∫⁻ ω, ∑' q : {q : Fin r → Set Site //
          (∀ j, q j ∈ clusters ω) ∧ Function.Injective q},
        let A := ⋃ j : {j : Fin r // j ≤ k}, q.val j.val
        let H := ⋃ j : {j : Fin r // k < j}, q.val j.val
        if 0 ∈ A then
          (∑' (v : q.val a) (w : q.val i)
              (u : (j : Fin r) → q.val j) (z : (j : Fin r) → q.val (finRotate r j)),
            let opened (e : Bond) :=
              if ∃ j, j ≠ k ∧ j ≠ last ∧ e.val = s((u j).val, (z j).val) then true else ω e
            let x (j : Fin 2) : Site := if j = 0 then u k else z last
            let y (j : Fin 2) : Site := if j = 0 then z k else u last
            (∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) *
              g opened A H v w x y) / (A.encard : ℝ≥0∞)
        else 0 ∂percolationMeasure L β) / ENNReal.ofReal (cycleUnitU L β r)
    let contacts := fun
        (f : (Bond → Bool) → Set Site → Set Site →
          Site → Site → (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A},
          ∑' (v : A) (w : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
            (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
              f ω A H v w (fun j => x j) (fun j => y j)) /
        ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
    let nχ := flowG L β * chiReal L β /
      (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
    let count (ω : Bond → Bool) (p q m : Site) :=
      ((pivotalBonds ω p q) ∩ pivotalBonds ω p m).ncard
    cycle = (ENNReal.ofReal (flowLambda L β))⁻¹ * contacts (fun ω A H v w x y =>
      ENNReal.ofReal (nχ ^ (r - 2))⁻¹ *
        ((count ω (x 1) (x 0) v).choose a.val : ℝ≥0∞) *
        ((count ω (x 0) (x 1) v).choose (k.val - a.val) : ℝ≥0∞) *
        ((count ω (y 0) (y 1) w).choose (i.val - k.val - 1) : ℝ≥0∞) *
        ((count ω (y 1) (y 0) w).choose (r - i.val - 1) : ℝ≥0∞) *
        g ω A H v w x y))
    (h_uniform_spatial_moments : ∀ (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
            C * corrLength L βt ^ (2 * n) ∧
          volumeBiased L βt (finLift fun A => ENNReal.ofReal
              ((((A.card : ℝ) ^ 2 * corrLength L βt ^ 2)⁻¹ *
                ∑ u ∈ A, ∑ v ∈ A, ‖latticeEuclid (u - v)‖ ^ 2) ^ n)) ≤ ENNReal.ofReal C ∧
          ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
          ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
            |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt)
    (h_pivotal_volume_moment_bound : ∀ (j : ℕ) (hj : 1 ≤ j),
    ∃ C : ℝ,
      ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (β : ℝ≥0∞) < criticalIntensity L →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let z := volumeBiased L β (fun A =>
        ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
            ∂percolationMeasure L β) ≤
        ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
          (1 + z) ^ (1 / 2 : ℝ))
    (h_joining_pair_moments_and_power_tails : ∀ (q : ℝ) (hq : 0 ≤ q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let single (F : ℝ≥0∞ → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) *
                ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                  ENNReal.ofReal (interaction L (x.1 - u.1)) *
                    ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
              ENNReal.ofReal (G * χ ^ 2)
        pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal Cq ∧
        pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq ∧
        single (fun n => n ^ q) ≤ ENNReal.ofReal (Cq / G) ∧
        (0 < q → ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)),
          (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
            Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
            (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pair (fun A B => F (Z A) (Z B) (Y A B))) →
          (∀ (i : Fin k) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
            (∫⁻ p, F (p.2.2.2 i) ∂μ) = single F) →
          let Ξ (p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)) :=
            1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
          (∫⁻ p in {p | ENNReal.ofReal (d ^ (-ν)) < Ξ p},
            Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
    (h_scalar_fourier_profile_comparison : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (Cσ : ℝ),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    EntrySigmaFourthMoment Cσ L →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ θ : UnitAddTorus (Fin 6),
    let d := flowLambda L β
    let R := max 1 (torusFreqNorm θ * corrLength L β)
    R ≤ 4 * d ^ (-(1 / 128 : ℝ)) →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let ρ (b : ℝ≥0) := (torusFreqNorm θ * corrLength L b) ^ 2 / 12
    let ψ (θ : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm θ * corrLength L β)))
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    |(phi L β θ)⁻¹ - 1 - ρ β| ≤ C * R ^ 4 * Real.sqrt d ∧
    |a β - 1| ≤ C * R ^ 4 * d * Real.log (1 / d) ∧
    ψ θ / C ≤ phi L β θ ∧ phi L β θ ≤ C * ψ θ ∧ ‖markRayleigh L β θ‖ ≤ C * ψ θ)
    (h_sigma_transform_eq_rayleigh : ∀ (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    Summable (fun z => sigmaLaw L β z) ∧
    (∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ)) =
      volumeBiasedComplex L β (fun _ K =>
        conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) ∧
    volumeBiasedComplex L β (fun _ K =>
        conj (fourierMark θ K) * contactOperator L β (fourierMark θ) K) =
      markRayleigh L β θ * (phi L β θ : ℂ))
    (R j : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ Cj > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r)
            (w : EuclideanSpace ℝ (Fin 6)) => phasedCycleSum L b.toNNReal r i w
        let rs := fun (w : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          (2 * G * χ : ℝ) * rs w * phase β r i w +
            ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
            ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
        let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
          derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
        let derivative := fun (g : EuclideanSpace ℝ (Fin 6) → ℂ)
            (e : Fin 6) (w : EuclideanSpace ℝ (Fin 6)) =>
          iteratedDeriv (2 * j) (fun u : ℝ => g (w + u • EuclideanSpace.single e (1 : ℝ))) 0
        ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ * ξ ≤ 1 →
          DifferentiableWithinAt ℝ (fun b => phase b r i w) (Ici 0) (β : ℝ) ∧
          ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (err r i) w ∧
          ContDiffAt ℝ ((2 * j : ℕ) : WithTop ℕ∞) (phase β r i) w ∧
          ∀ e : Fin 6,
            ‖derivative (err r i) e w‖ / (G * χ) + ‖derivative (phase β r i) e w‖ ≤
              Cj * ξ ^ (2 * j) * cycleUnitU L β r * lam ^ (-2 : ℝ) := by
  let m := 2*j
  obtain ⟨Cp,hp⟩ := h_pivotal_volume_moment_bound ((R+1)*4) (by omega)
  obtain ⟨Cs,Ns,hsp⟩ := h_uniform_spatial_moments (2*m+1) (by omega) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨C,hC,N,h⟩ := setup m (R+1) δ M c₀ Cp Cs K K' hc₀ hc₀1
  obtain ⟨Nr,hrg⟩ := range_le_corrLength_history_of_inputs @spatial_moment_flow
    h_stopped_scale_window δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c,hc,_,_,_,_,_,_,Nw,hw⟩ := h_stopped_scale_window 0 1 le_rfl zero_lt_one
    δ M c₀ K K' hc₀ hc₀1
  have hf := factorC_pos m (R+1) hC
  refine ⟨factorC m (R+1) C * C / c^2, by positivity, N+Ns+Nr+Nw+1, ?_⟩
  intro L hL T hist β hb hs ht
  have hL1 : 1 ≤ L := by omega
  have half : entryS0 L / 2 ≤ flowTime L β := by linarith [Auxiliary269.one_le_entryS0 hL1]
  have hb0 : 0 < β := NNReal.coe_pos.mp (by linarith [(Auxiliary269.lambda_le_of_stopped hL1 hist hb hs ht).1])
  have a := h L (by omega) T hist β hb hs ht
    (hrg L (by omega) T hist β β le_rfl hb half ht).1
    (fun U x => hp L hL1 β hb0 U x hb) (hsp L (by omega) T hist β hb hs ht).1
  have hg := ((hw L (by omega) T hist).2.2 β hb half ht).2.2.2.1
  have hid : IdRay L β := fun θ => by
    obtain ⟨_,h₁,h₂⟩ := h_sigma_transform_eq_rayleigh L β hb θ
    exact h₁.trans h₂
  intro lam G χ ξ ph rs main err derivative r inst hr hR i hi w hw'
  have sw : Sw L β m r := by
    intro t ht' k hk
    have hsw := h_two_seeded_cycle_switching L hL1 β hb0 hb r inst hr t ht'
      (fun _ A B v y _ _ => charge L β m A B v y) (by intros; exact measurable_const)
      k 0 (Fin.zero_le _) hk
    dsimp only at hsw
    have hn := div_pos (mul_pos a.hg a.hχ) (Auxiliary529.switchingFactor_pos L β hL1 (NNReal.coe_pos.mpr hb0))
    unfold switchingFactor at hn
    simp only [ENNReal.ofReal_inv_of_pos (pow_pos hn (r-2))] at hsw
    exact hsw
  obtain ⟨he,hh,hd⟩ := estimate a (Nat.le_succ_of_le hR) sw hid i hi w hw'
  have eq : err r i = remF L β i := by
    funext x
    dsimp only [err,main,rs,ph,G,χ]
    rw [(hd x).derivWithin (uniqueDiffOn_Ici 0 _ β.coe_nonneg)]
    simp only [Dβ,remF,Q,H,Complex.real_smul,Real.toNNReal_coe,Complex.ofReal_add,
      Complex.ofReal_sub,Complex.ofReal_one,Complex.ofReal_natCast]
    unfold Auxiliary543.freq
    ring
  have eq' : ph β r i = H L β i := by simp [ph,H]
  rw [eq,eq']
  refine ⟨(hd w).differentiableWithinAt, he.hd, hh.hd, fun e => ?_⟩
  exact (add_le_add (div_le_div_of_nonneg_right (he.bd e m le_rfl) (mul_pos a.hg a.hχ).le)
    (hh.bd e m le_rfl)).trans (finish a r hc hg)

end Z6
