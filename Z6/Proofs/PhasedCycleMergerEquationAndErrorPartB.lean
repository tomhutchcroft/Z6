module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Proofs.PhasedCycleMergerEquationAndErrorPartBAux
import all Z6.Proofs.PhasedCycleMergerEquationAndErrorPartBAux
import all Z6.Proofs.PhasedOuterDerivativeLimitAux
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Proofs.VolumeMarkedPathMarkedDerivativeAux
import all Z6.Proofs.DeletedMeanPhasedAttachmentVolume
import Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.TwoContactPolynomialReductionToOne
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.TripleContactPairMoments

/-! # Phased cycle generator error -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
open Auxiliary2972
namespace Auxiliary2972
open Auxiliary877
open Auxiliary890 (pathMass)
open Auxiliary155 (mass markedWeight)
variable {L r : ℕ} [NeZero r] {β : ℝ≥0}
private theorem gl_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (i : Fin r) (q : Proj) (k : Wave) (A : Path r) :
    gl L β i q k A = endRate L A * q (raw L β (A 0) (pathUnion A) (-k) * fourierVolume k (A i)) := by
  have hm := (Auxiliary543.attachment_mean (A 0) (pathUnion A) (-k) (Auxiliary545.om hb _)).1
  unfold gl raw
  rw [← integral_mul_const,← q.integral_comp_comm (hm.mul_const _),← integral_const_mul]
  refine integral_congr_ae (ae_of_all _ fun ω => ?_)
  have hu := (Auxiliary543.partition L (A 0) (pathUnion A) (-k) ω).1
  dsimp only
  rw [← tsum_mul_right, q.map_tsum (hu.mul_right _),← tsum_mul_left]
  refine tsum_congr fun Y => ?_
  unfold finLift
  split
  · next h =>
    have hx := (Auxiliary890.rate_frac hL 0 A h.toFinset).2
    rw [h.coe_toFinset] at hx
    rw [gt,rate,rate,h.coe_toFinset,← mul_assoc,hx,mul_assoc,← Complex.real_smul,map_smul,smul_eq_mul]
    unfold pc;ring
  simp

private theorem grow_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β * chiReal L β) {d : ℝ} (H : Control L β r d)
    (hd : 0 ≤ cycleUnitU L β r * d)
    (i : Fin r) (hi : i ≠ 0) (q : Proj) (hq : ∀ z, |q z| ≤ ‖z‖)
    (k : Wave) (hk : ‖k‖ * corrLength L β ≤ 1)
    {b : ℝ} (h : HasSum (fun A => pathMass L β A * gl L β i q k A) b) :
    |b - q (((flowG L β * chiReal L β : ℝ) : ℂ) *
      markRayleigh L β (Auxiliary580.θ k) * phasedCycleSum L β r i k)| ≤
      2 * (flowG L β * chiReal L β) * (cycleUnitU L β r * d) := by
  let g := flowG L β * chiReal L β
  let p := (g : ℂ) * markRayleigh L β (Auxiliary580.θ k)
  let Q := q.comp (ContinuousLinearMap.mul ℝ ℂ p)
  let Z (A : Path r) := Auxiliary155.residualBound L β 1 (A 0) (otherClustersUnion A 0)
  let W (A : Path r) := ENNReal.ofReal g * (test L β (-k) (A 0) + ENNReal.ofReal (Z A))
  obtain ⟨t,hbt,ht⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hb
  have hp := ENNReal.coe_lt_coe.mp hbt
  have hs := (phase_transfer hL (zero_le.trans_lt hp) ht i Q k).2 β hp.le
  refine by_mass i (fun A => gl L β i q k A - val L i Q k A)
    ((h.sub hs).congr_fun fun A => (mul_sub ..)) W (by positivity) ?_ ?_
  · have h' := H i hi
    have e := h'.1 (-k) (by rwa [norm_neg])
    unfold W
    simp only [mul_left_comm (markedWeight _ _ _) (ENNReal.ofReal g), Auxiliary155.mass_mul,
      mul_add (markedWeight _ _ _), Auxiliary155.mass_add]
    refine (mul_le_mul' le_rfl (add_le_add e h'.2.1)).trans ?_
    rw [← ENNReal.ofReal_add hd hd,← ENNReal.ofReal_mul hg.le]
    exact ENNReal.ofReal_le_ofReal (by exact le_of_eq (by ring))
  intro A hA
  have he : pathUnion A = A 0 ∪ otherClustersUnion A 0 := by
    ext x
    simp only [pathUnion,otherClustersUnion,Finset.mem_union,Finset.mem_biUnion,Finset.mem_filter,
      Finset.mem_univ,true_and]
    exact ⟨fun ⟨j,hj⟩ => if h : j = 0 then Or.inl (h ▸ hj) else Or.inr ⟨j,h,hj⟩,
      fun h => h.elim (fun h => ⟨0,h⟩) (fun ⟨j,_,hj⟩ => ⟨j,hj⟩)⟩
  have hv := raw_bound hb hg (A 0) (otherClustersUnion A 0) hA (-k)
  rw [← he,show Auxiliary543.freq (-k) = Auxiliary580.θ (-k) from rfl,Auxiliary580.ray_even hb] at hv
  have hw : g * (residual L β (-k) (A 0) + Z A) ≤ (W A).toReal := by
    unfold W
    rw [test,ENNReal.toReal_mul,ENNReal.toReal_add ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top,
      ENNReal.toReal_ofReal hg.le]
    have ht (x : ℝ) : x ≤ (ENNReal.ofReal x).toReal := by
      rcases le_total 0 x with hx|hx
      · exact (ENNReal.toReal_ofReal hx).symm.le
      exact hx.trans ENNReal.toReal_nonneg
    exact mul_le_mul_of_nonneg_left (add_le_add (ht _) (ht _)) hg.le
  rw [gl_eq hL hb, val,pc,← mul_sub,abs_mul,abs_of_nonneg (show 0 ≤ endRate L A from ENNReal.toReal_nonneg)]
  change _ * |q _ - q (p * (_ * _))| ≤ _
  rw [← map_sub,← mul_assoc p,← sub_mul]
  have hm := mul_le_mul hv (Auxiliary545.vs k (A i)) (norm_nonneg _) ((norm_nonneg _).trans hv)
  rw [← norm_mul] at hm
  refine (mul_le_mul_of_nonneg_left ((hq _).trans hm) (show 0 ≤ endRate L A from ENNReal.toReal_nonneg)).trans ?_
  convert mul_le_mul_of_nonneg_left hw (show 0 ≤ endRate L A * ((A 0).card * ((A i).card : ℝ)) by
    unfold endRate rate; positivity) using 1
  unfold Z g Auxiliary545.sz; ring

private noncomputable def leading (L : ℕ) (β : ℝ≥0) (i : Fin r) (k : Wave) : ℂ :=
  (2 : ℝ) • (((flowG L β * chiReal L β : ℝ) : ℂ) * markRayleigh L β (Auxiliary580.θ k) *
    phasedCycleSum L β r i k) +
  ((i.val : ℝ)+1) • phasedCycleSum L β (r+1) i.succ k +
  ((r : ℝ)-i.val+1) • phasedCycleSum L β (r+1) i.castSucc k

private theorem projected (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β * chiReal L β) {d : ℝ} (H : Control L β r d)
    (hd : 0 ≤ cycleUnitU L β r * d)
    (i : Fin r) (hi : i ≠ 0) (k : Wave) (hk : ‖k‖ * corrLength L β ≤ 1)
    (q : Proj) (hq : ∀ z, |q z| ≤ ‖z‖) :
    ∃ u : ℝ, HasDerivWithinAt (fun x : ℝ => q (phasedCycleSum L x.toNNReal r i k)) u (Ici 0) β ∧
      |u - q (leading L β i k)| ≤ (4 + (r : ℝ)^2) *
        (flowG L β * chiReal L β * cycleUnitU L β r * d) := by
  obtain ⟨a,b,c,ha,hb',hc,hder⟩ := variation hL hb i hi q k
  refine ⟨_,hder,?_⟩
  have ca := chord_bound hL H (by rw [mul_assoc (flowG L β * chiReal L β)]; exact mul_nonneg hg.le hd)
    i hi q hq k ha
  have cb := grow_bound hL hb hg H hd i hi q hq k hk hb'
  have cc := grow_bound hL hb hg H hd (-i) (neg_ne_zero.mpr hi) q hq (-k) (by rwa [norm_neg]) hc
  let p := ((flowG L β * chiReal L β : ℝ) : ℂ) * markRayleigh L β (Auxiliary580.θ k)
  have he : q (p * phasedCycleSum L β r (-i) (-k)) = q (p * phasedCycleSum L β r i k) :=
    same hL hb i (q.comp (ContinuousLinearMap.mul ℝ ℂ p)) k
  rw [Auxiliary580.ray_even hb,he] at cc
  simp only [leading,map_add,map_smul,smul_eq_mul]
  unfold p at cc
  exact abs_le.mpr ⟨by linarith only [abs_le.mp ca,abs_le.mp cb,abs_le.mp cc],
    by linarith only [abs_le.mp ca,abs_le.mp cb,abs_le.mp cc]⟩

private theorem conclude (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hg : 0 < flowG L β * chiReal L β) {d : ℝ} (H : Control L β r d)
    (hd : 0 ≤ cycleUnitU L β r * d)
    (i : Fin r) (hi : i ≠ 0) (k : Wave) (hk : ‖k‖ * corrLength L β ≤ 1) :
    ∃ v : ℂ, HasDerivWithinAt (fun x : ℝ => phasedCycleSum L x.toNNReal r i k) v (Ici 0) β ∧
      ‖v - leading L β i k‖ ≤ 2 * (4 + (r : ℝ)^2) *
        (flowG L β * chiReal L β * cycleUnitU L β r * d) := by
  obtain ⟨x,hx,ex⟩ := projected hL hb hg H hd i hi k hk Complex.reCLM Complex.abs_re_le_norm
  obtain ⟨y,hy,ey⟩ := projected hL hb hg H hd i hi k hk Complex.imCLM Complex.abs_im_le_norm
  refine ⟨(x : ℂ) + y * Complex.I, ?_, ?_⟩
  · simpa only [Complex.reCLM_apply,Complex.imCLM_apply,Complex.re_add_im,Pi.add_def] using
      hx.ofReal_comp.add (hy.ofReal_comp.mul_const Complex.I)
  refine (Complex.norm_le_abs_re_add_abs_im _).trans ?_
  simp only [Complex.sub_re,Complex.add_re,Complex.ofReal_re,Complex.mul_I_re,Complex.ofReal_im,
    neg_zero,add_zero,Complex.sub_im,Complex.add_im,Complex.mul_I_im,zero_add]
  exact (add_le_add ex ey).trans_eq (by ring)

end Auxiliary2972

end Z6
