module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
import all Z6.Proofs.NormalizedScalarPathDeficitEquationsAux
import all Z6.Proofs.VolumeMarkedPathFiniteness
import all Z6.Proofs.VolumeMarkedPathMarkedDerivative
import all Z6.Proofs.PhasedDeficitPathInnerDerivative
import all Z6.Proofs.PhasedDeficitPathInnerDerivativeAux
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import all Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Evolution.PhiBounds
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import all Z6.Common.FlowRatesContinuous

/-!
# Scalar path equations in cycle units

The moment generator evaluates the Rayleigh factor at zero. The exact hierarchy supplies the
derivatives, and the uniform path estimate bounds their joint remainder.
-/

public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary564

variable {L n : ℕ} {β : ℝ≥0}

open Auxiliary75 in
private theorem rayleigh (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hm : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1) :
    markRayleigh L β 0 = 1 := by
  have hφ : phi L β 0 = 1 := by
    rw [Auxiliary23.phi_eq_tsum hβ 0]
    simp only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero,
      Finset.prod_const_one, Complex.one_re, mul_one]
    rw [← ENNReal.tsum_toReal_eq (twoPoint_ne_top L β), tsum_twoPoint, ← chiReal_coe]
    exact div_self (chiReal_pos (by simpa using hβ)).ne'
  rw [markRayleigh, hφ, Complex.ofReal_one, div_one, volumeBiasedComplex]
  trans (volumeBiasedReal L β (finLift (attachRate L β 1)) : ℂ)
  · rw [volumeBiasedReal, Complex.ofReal_div, ← integral_complex_ofReal]
    congr 1
    apply integral_congr_ae
    filter_upwards [cluster_finite hβ] with ω hf
    rw [mark_zero _ hf ⟨0, mem_cluster_self ω 0⟩]
    obtain ⟨s, hs⟩ := hf.exists_finset_coe
    rw [← hs, finLift_coe, contact_zero hL hβ]
    simp
  simp [hm]

open Auxiliary545 in
open Auxiliary155 (tupleEvent markedWeight siteWeight) in
private theorem cycle_zero (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (n : ℕ) :
    phasedCycleSum L β (n+2) 1 0 =
      ((cycleSum L β (n+2) (markVector [0,1])).toReal : ℂ) := by
  let a := markVector [0, (1 : Fin (n+2))]
  have hfin (A : Tuple (n+2)) :
      percolationMeasure L β (tupleEvent A) * (siteWeight (A 0) 0 * markedWeight L a A) ≠ ⊤ := by
    have hw : cycleWeight L (fun k => (A k : Set Site)) ≠ ⊤ :=
      ENNReal.prod_ne_top fun k _ => ((Auxiliary243.mergeRate_le_card hL _ _).trans_lt (by finiteness)).ne
    have hr : siteWeight (A 0) 0 ≠ ⊤ := by
      unfold siteWeight
      split
      · next h => simp [Finset.nonempty_iff_ne_empty.mp ⟨_,h⟩]
      simp
    exact ENNReal.mul_ne_top (measure_ne_top _ _) (ENNReal.mul_ne_top hr
      (ENNReal.mul_ne_top hw (ENNReal.prod_ne_top fun k _ => ENNReal.pow_ne_top (by finiteness))))
  rw [← cbr hb, ← (bracket (closeSum (n := n) hL hb 0)).2.tsum_eq,
    Auxiliary890.cyc_mass hb, Auxiliary155.mass, ENNReal.tsum_toReal_eq hfin, Complex.ofReal_tsum]
  refine tsum_congr fun A => ?_
  have hp : (∏ k, ((A k).card : ℝ) ^ a k) = (A 0).card * ((A 1).card : ℝ) := by
    have ha k : a k = (if 0 = k then 1 else 0) + (if 1 = k then 1 else 0) := by
      simp [a, markVector, List.count_cons]
      split_ifs <;> rfl
    simp only [ha, pow_add, Finset.prod_mul_distrib]
    simp [pow_ite]
  simp only [term, m, measureReal_def, ENNReal.toReal_mul, Auxiliary155.markedWeight_toReal, hp]
  rw [cycleWeight, ← Finset.prod_erase_mul _ _ (Finset.mem_univ (Fin.rev (0 : Fin (n+2)))),
    pathWeight, Fin.rev_zero, finRotate_last, ENNReal.toReal_mul]
  simp only [Auxiliary545.close, neg_zero, Auxiliary890.V0, w, Auxiliary545.last, Fin.rev_zero,
    Complex.ofReal_mul, Complex.ofReal_natCast]
  ring

private def RateAt (x : ℝ) (f : ℝ → ℝ) (r : ℝ) := HasDerivAt f (r * f x) x

private theorem RateAt.mul {x r s : ℝ} {f g : ℝ → ℝ} (hf : RateAt x f r)
    (hg : RateAt x g s) : RateAt x (fun t => f t * g t) (r+s) := by
  unfold RateAt at *
  convert hf.mul hg using 1
  dsimp only
  ring

private theorem RateAt.pow {x r : ℝ} {f : ℝ → ℝ} (hf : RateAt x f r) (n : ℕ) :
    RateAt x (fun t => f t ^ n) (n * r) := by
  induction n with
  | zero => simpa [RateAt] using hasDerivAt_const x (1 : ℝ)
  | succ n ih => simpa [pow_succ, add_mul] using ih.mul hf

private theorem from_log {x : ℝ} (hx : 0 < x) (hb : ENNReal.ofReal x < criticalIntensity L)
    (hg : 0 < flowG L x * chiReal L x) {f : ℝ → ℝ} (hf : DifferentiableAt ℝ f x)
    (hp : 0 < f x) : RateAt x f
      ((flowG L x * chiReal L x) * timeDeriv L (fun b => Real.log (f b)) x) := by
  unfold RateAt
  rw [Auxiliary755.timeDeriv_eq_deriv _ hx hb, (hf.hasDerivAt.log hp.ne').deriv]
  convert hf.hasDerivAt using 1
  rw [mul_div_cancel₀ _ hg.ne', div_mul_cancel₀ _ hp.ne']

private theorem units (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hx : 0 < (β : ℝ))
    (hg : 0 < flowG L β * chiReal L β) (n : ℕ) :
    let g := flowG L β * chiReal L β
    let a := (n : ℝ) + ((n : ℝ) + 1) * gRate L β + timeDeriv L (flowLambda L) β / flowLambda L β
    RateAt β (fun b => cycleUnitU L b.toNNReal (n+1)) (g * (a + 2)) ∧
    RateAt β (fun b => cycleUnitU L b.toNNReal (n+1) * zetaReal L b.toNNReal)
      (g * (a + 1 + vRate L β + 3)) := by
  intro g a
  have hc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hw : (β : ℝ) ∈ Auxiliary929.subcriticalWindow L := ⟨hx,hc⟩
  have hχ := chiReal_pos hc
  have hG : RateAt β (flowG L) (g * gRate L β) :=
    from_log hx hc hg (Auxiliary929.analytic_flowG L _ hw).differentiableAt (Auxiliary929.flowG_pos_real hL hw)
  have hV : RateAt β (flowV L) (g * vRate L β) :=
    from_log hx hc hg (Auxiliary929.analytic_flowV L _ hw).differentiableAt (flowV_pos hc)
  have hX : RateAt β (chiReal L) g := by
    unfold RateAt g
    rw [flowG_eq_deriv L hx]
    convert (Auxiliary755.differentiableAt_chiReal hx hc).hasDerivAt using 1
    field_simp
  have hLam : RateAt β (flowLambda L) (g * (timeDeriv L (flowLambda L) β / flowLambda L β)) := by
    have hp := flowLambda_pos hL hx hc
    unfold RateAt g
    rw [Auxiliary755.timeDeriv_eq_deriv _ hx hc]
    convert (Auxiliary929.analytic_flowLambda hL _ hw).differentiableAt.hasDerivAt using 1
    rw [← mul_div_assoc, mul_div_cancel₀ _ hg.ne', div_mul_cancel₀ _ hp.ne']
  have hU : RateAt β (fun b => cycleUnitU L b.toNNReal (n+1)) (g * (a+2)) := by
    have hu := (hX.mul ((hG.mul hX).pow (n+1))).mul hLam
    unfold RateAt at *
    apply HasDerivAt.congr_of_eventuallyEq (f := fun b =>
      chiReal L b * (flowG L b * chiReal L b) ^ (n+1) * flowLambda L b)
    · convert hu using 1
      simp only [cycleUnitU, Real.toNNReal_coe, Nat.cast_add, Nat.cast_one, a, g]
      ring
    filter_upwards [lt_mem_nhds hx] with b h using by simp [cycleUnitU, Real.coe_toNNReal _ h.le]
  refine ⟨hU, ?_⟩
  have hz : RateAt β (fun b : ℝ => zetaReal L b.toNNReal) (g * vRate L β + 2 * g) := by
    have hv := hV.mul (hX.pow 2)
    unfold RateAt at *
    apply HasDerivAt.congr_of_eventuallyEq (f := fun b => flowV L b * chiReal L b ^ 2)
    · convert hv using 1
      simp [flowV, div_mul_cancel₀ _ (pow_ne_zero 2 hχ.ne')]
    filter_upwards [lt_mem_nhds hx, eventually_chiReal_pos hc] with b h h'
    simp [Real.coe_toNNReal _ h.le, flowV, div_mul_cancel₀ _ (pow_ne_zero 2 h'.ne')]
  convert hU.mul hz using 1
  ring

private theorem divide {x : ℝ} (hx : 0 < x) (hb : ENNReal.ofReal x < criticalIntensity L)
    (hg : 0 < flowG L x * chiReal L x)
    {f u : ℝ → ℝ} {a d y : ℝ} (hu : RateAt x u ((flowG L x * chiReal L x) * (a + d)))
    (hp : 0 < u x) (hf : HasDerivAt f y x) :
    DifferentiableAt ℝ (fun b => f b / u b) x ∧
    timeDeriv L (fun b => f b / u b) x + a * (f x / u x) =
      (y - d * (flowG L x * chiReal L x) * f x) / (flowG L x * chiReal L x * u x) := by
  have h := hf.fun_div hu hp.ne'
  refine ⟨h.differentiableAt, ?_⟩
  rw [Auxiliary755.timeDeriv_eq_deriv _ hx hb, h.deriv]
  generalize flowG L x * chiReal L x = g at hg ⊢
  field_simp
  ring

private theorem three (L : ℕ) (β : ℝ≥0) (n : ℕ) (j : Fin (n+2)) :
    normalizedCycleSum L β (n+2) (markVector [0,1,j]) =
    (cycleSum L β (n+2) (markVector [0,1,j])).toReal /
      (flowG L β * chiReal L β * cycleUnitU L β (n+1) * zetaReal L β) := by
  rw [normalizedCycleSum, sum_markVector, cycleUnitU_succ L β (n+1)]
  norm_num

private theorem residual_sum {R : ℂ} {K A g u z b : ℝ}
    (hg : 0 < g) (hu : 0 < u) (hz : 0 < z)
    (h : ‖R‖ / (g*u) + ‖(A : ℂ)‖ / (g*u*z) + ‖(K : ℂ)‖ / (g*u*z) ≤ b) :
    |R.re / (g*u)| + |K / (g*u*z)| + |A / (g*u*z)| ≤ b := by
  simp only [abs_div, abs_of_pos (show 0 < g*u by positivity),
    abs_of_pos (show 0 < g*u*z by positivity), Complex.norm_real, Real.norm_eq_abs] at *
  rw [add_right_comm]
  exact le_trans (add_le_add_left (add_le_add_left
    (div_le_div_of_nonneg_right (Complex.abs_re_le_norm R) (by positivity)) _) _) h

private theorem raw_scalar [NeZero n] (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) {θ : UnitAddTorus (Fin 6)} (hr : markRayleigh L β θ = 1) {R C D : ℂ}
    (h : HasDerivWithinAt (fun b : ℝ => phasedPathDeficit L b.toNNReal n 0)
        ((2 * (flowG L β * chiReal L β) : ℝ) * markRayleigh L β θ * phasedPathDeficit L β n 0 +
          ((n : ℂ) + 2) * phasedPathDeficit L β (n + 1) 0 + phasedCycleSum L β (n + 2) 1 0 +
          R - C + D) (Ici 0) (β : ℝ)) :
    HasDerivAt (fun b : ℝ => pathDeficit L b.toNNReal n)
      (2 * (flowG L β * chiReal L β) * pathDeficit L β n +
        ((n : ℝ) + 2) * pathDeficit L β (n+1) +
        (cycleSum L β (n+2) (markVector [0,1])).toReal + (R - C + D).re) (β : ℝ) := by
  have hd := Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ (h.hasDerivAt (Ici_mem_nhds hx))
  rw [hr, mul_one, cycle_zero hL hb, show ((n : ℂ) + 2) = (((n : ℝ) + 2 : ℝ) : ℂ) by push_cast; rfl] at hd
  simp only [Complex.reCLM_apply, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.ofReal_re] at hd
  convert hd using 1 <;> try rfl
  simp only [pathDeficit, Complex.add_re, Complex.sub_re]
  ring

private theorem point [NeZero n] (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) (hg : 0 < flowG L β * chiReal L β) (hz : 0 < zetaReal L β)
    (hu : 0 < cycleUnitU L β (n+1))
    {R : ℂ} {K bound : ℝ} {A : Fin n → ℝ}
    (hh : HasDerivAt (fun b : ℝ => pathDeficit L b.toNNReal n)
      (2 * (flowG L β * chiReal L β) * pathDeficit L β n +
        ((n : ℝ) + 2) * pathDeficit L β (n+1) +
        (cycleSum L β (n+2) (markVector [0,1])).toReal + R.re) (β : ℝ))
    (hk : HasDerivWithinAt (fun b : ℝ => secondMomentPathDeficit L b.toNNReal n)
      (3 * (flowG L β * chiReal L β) * secondMomentPathDeficit L β n +
        ((n : ℝ) + 2) * secondMomentPathDeficit L β (n + 1) +
        2 * markedPathDeficit L β (n + 1) (Fin.last n) +
        (cycleSum L β (n+2) (markVector [0,1,1])).toReal +
        flowG L β * chiReal L β * zetaReal L β * (1 + vRate L β / 3) * pathDeficit L β n + K)
        (Ici 0) (β : ℝ))
    (hfin : cycleSum L β (n+2) (markVector [0,1,1]) < ⊤)
    (ha : ∀ i : Fin n, cycleSum L β (n+2) (markVector [0,1,i.succ.succ]) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => markedPathDeficit L b.toNNReal n i)
        (3 * (flowG L β * chiReal L β) * markedPathDeficit L β n i +
          ((i.val : ℝ) + 2) * markedPathDeficit L β (n + 1) i.succ +
          ((n : ℝ) - i.val + 1) * markedPathDeficit L β (n + 1) i.castSucc +
          (cycleSum L β (n+2) (markVector [0,1,i.succ.succ])).toReal + A i) (Ici 0) (β : ℝ))
    (he : ∀ i : Fin n,
      let u := flowG L β * chiReal L β * cycleUnitU L β (n+1)
      ‖R‖ / u + ‖(A i : ℂ)‖ / (u * zetaReal L β) + ‖(K : ℂ)‖ / (u * zetaReal L β) ≤ bound) :
        let a := (n : ℝ) + ((n : ℝ) + 1) * gRate L β +
          timeDeriv L (flowLambda L) β / flowLambda L β
        let h (b : ℝ) (r : ℕ) [NeZero r] := normalizedPathDeficit L b.toNNReal r
        let hK (b : ℝ) (r : ℕ) [NeZero r] := normalizedSecondMomentPathDeficit L b.toNNReal r
        let hA (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) :=
          normalizedMarkedPathDeficit L b.toNNReal r i
        let v := vRate L β
        let c₂ := normalizedCycleSum L β (n + 2) (markVector [0, 1])
        let c₃ (j : Fin (n + 2)) := normalizedCycleSum L β (n + 2) (markVector [0, 1, j])
        let eH := timeDeriv L (fun b => h b n) β + a * h β n -
          (((n : ℝ) + 2) * h β (n + 1) + c₂)
        let eK := timeDeriv L (fun b => hK b n) β + (a + 1 + v) * hK β n -
          (((n : ℝ) + 2) * hK β (n + 1) + 2 * hA β (n + 1) (Fin.last n) +
            c₃ 1 + (1 + v / 3) * h β n)
        DifferentiableAt ℝ (fun b => h b n) (β : ℝ) ∧
        DifferentiableAt ℝ (fun b => hK b n) (β : ℝ) ∧
        cycleSum L β (n + 2) (markVector [0, 1]) < ⊤ ∧
        cycleSum L β (n + 2) (markVector [0, 1, 1]) < ⊤ ∧
        ∀ i : Fin n,
          let eA := timeDeriv L (fun b => hA b n i) β + (a + 1 + v) * hA β n i -
            (((i.val : ℝ) + 2) * hA β (n + 1) i.succ +
              ((n : ℝ) - i.val + 1) * hA β (n + 1) i.castSucc + c₃ i.succ.succ)
          DifferentiableAt ℝ (fun b => hA b n i) (β : ℝ) ∧
          cycleSum L β (n + 2) (markVector [0, 1, i.succ.succ]) < ⊤ ∧
          |eH| + |eK| + |eA| ≤ bound := by
  intro a h hK hA v c₂ c₃ eH eK
  have hc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  obtain ⟨du,dz⟩ := units hL hb hx hg n
  have hup : 0 < cycleUnitU L (β : ℝ).toNNReal (n+1) := by simpa using hu
  have hzp : 0 < cycleUnitU L (β : ℝ).toNNReal (n+1) * zetaReal L (β : ℝ).toNNReal := by
    simpa using mul_pos hu hz
  obtain ⟨dH,eqH⟩ := divide hx hc hg du hup hh
  obtain ⟨dK,eqK⟩ := divide hx hc hg dz hzp (hk.hasDerivAt (Ici_mem_nhds hx))
  refine ⟨dH, dK, Auxiliary889.cycle_finite hL hb _, hfin, ?_⟩
  intro i eA
  obtain ⟨dA,eqA⟩ := divide hx hc hg dz hzp ((ha i).2.hasDerivAt (Ici_mem_nhds hx))
  refine ⟨dA, (ha i).1, ?_⟩
  let u := flowG L β * chiReal L β * cycleUnitU L β (n+1)
  have hH : eH = R.re / u := by
    unfold eH h normalizedPathDeficit c₂ a
    rw [eqH, normalizedCycleSum_two_marks]
    simp only [Real.toNNReal_coe, cycleUnitU_succ L β (n+1), u]
    ring
  have hA' : eA = A i / (u * zetaReal L β) := by
    unfold eA hA normalizedMarkedPathDeficit c₃ a v
    rw [eqA, three]
    simp only [Real.toNNReal_coe, cycleUnitU_succ L β (n+1), u]
    ring
  have hK' : eK = K / (u * zetaReal L β) := by
    unfold eK hK hA h normalizedSecondMomentPathDeficit normalizedMarkedPathDeficit
      normalizedPathDeficit c₃ a v
    rw [eqK, three]
    simp only [Real.toNNReal_coe, cycleUnitU_succ L β (n+1), u]
    have hG : 0 < flowG L β := Auxiliary929.flowG_pos_real hL ⟨hx,hc⟩
    have hχ := chiReal_pos hc
    field_simp
    ring
  rw [hH, hK', hA']
  exact residual_sum hg hu hz (he i)

end Auxiliary564
open Auxiliary564

theorem normalized_scalar_path_deficit_equations_of_inputs
    (h_exact_positive_deficit_path_hierarchy : ∀
    (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (_inst : NeZero n),
    let Site := Fin 6 → ℤ
    let Space := EuclideanSpace ℝ (Fin 6)
    let μ := percolationMeasure L β
    let gx := flowG L β * chiReal L β
    let θ (k : Space) : UnitAddTorus (Fin 6) := fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
    let del (k : Space) (B U : Finset Site) :=
      (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)) /
        (gx * B.card : ℝ)
    let rh (k : Space) (U : Finset Site) (u v : Site) := fun ω =>
      finLift (fun B => (B.card : ℂ) * (markResidual L β (θ (-k)) B - del k B U) *
        phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
    let Res (k : Space) (A : Fin n → Finset Site) :=
      let U := pathUnion A
      (gx : ℂ) * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        (attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v : ℝ) *
          (∫ ω, rh k U u v ω + rh (-k) U v u ω ∂μ)
    let F (A : Fin n → Finset Site) (U : Finset Site) (k : Space) :=
      phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) U k
    let chordRates (A : Fin n → Finset Site) :=
      ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
    let Ch (k : Space) (A : Fin n → Finset Site) := F A (pathUnion A) k * (chordRates A : ℂ)
    let DD (k : Space) (A : Fin n → Finset Site) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω, (mergeRate L U Y).toReal *
        finLift (fun Y' => F A (U ∪ Y') k - F A U k) Y ∂μ
    let branchH (f : (Fin n → Finset Site) → ℂ) := F16.pathSum L n f
    let brH (f : (Fin n → Finset Site) → ℂ) := rootBracketComplex L β (branchH f)
    let integH (f : (Fin n → Finset Site) → ℂ) :=
      Integrable (fun ω => branchH f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let ζ := zetaReal L β
    let Fr (m : ℕ+) (A : Fin n → Finset Site) (U : Finset Site) :=
      pathEndDeficit L β (A 0) (A (Fin.rev 0)) U 1 m
    let res₁ (m : ℕ+) (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (B.card : ℝ) * contactResidual L β 1 B U *
        momentDeletionIncrement L β U B m v) (clusterOff U ω u)
    let res₂ (A : Fin n → Finset Site) (u v : Site) := fun ω =>
      let U := pathUnion A
      finLift (fun B => (2 * (B.card : ℝ) ^ 2 * contactResidual L β 1 B U +
        ζ * B.card * contactResidual L β 2 B U) * momentDeletionIncrement L β U B 1 u)
        (clusterOff U ω v)
    let endSum (A : Fin n → Finset Site) (f : Site → Site → (Bond → Bool) → ℝ) :=
      let U := pathUnion A
      gx * ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
        attachWeight L (A 0) u * attachWeight L (A (Fin.rev 0)) v * ∫ ω, f u v ω ∂μ
    let dm (m : ℕ+) (A : Fin n → Finset Site) (i : Option (Fin n)) :=
      let U := pathUnion A
      ∫ ω, ∑' Y : clustersOff U ω,
        let weight := match i with
          | none => (mergeRate L U Y).toReal
          | some j => (mergeRate L (A j) Y).toReal * ((Y.val.encard : ℝ≥0∞).toReal)
        weight * finLift (fun Y' => Fr m A (U ∪ Y') - Fr m A U) Y ∂μ
    let rmk (i : Fin n) (A : Fin n → Finset Site) :=
      gx * (A i).card * contactResidual L β 1 (A i) (otherClustersUnion A i) * Fr 1 A (pathUnion A)
    let EA (i : Fin n) (A : Fin n → Finset Site) :=
      (A i).card * (endSum A (fun u v ω => res₁ 1 A u v ω + res₁ 1 A v u ω) -
        chordRates A * Fr 1 A (pathUnion A) + dm 1 A none) + rmk i A + dm 1 A (some i)
    let EK (A : Fin n → Finset Site) :=
      endSum A (fun u v ω => res₁ 2 A u v ω + res₂ A u v ω) -
        chordRates A * Fr 2 A (pathUnion A) + dm 2 A none
    (∀ k : Space, integH (Res k) ∧ integH (Ch k) ∧ integH (DD k) ∧
      HasDerivWithinAt (fun b : ℝ => phasedPathDeficit L b.toNNReal n k)
        ((2 * gx : ℝ) * markRayleigh L β (θ k) * phasedPathDeficit L β n k +
          ((n : ℂ) + 2) * phasedPathDeficit L β (n + 1) k + phasedCycleSum L β (n + 2) 1 k +
          brH (Res k) - brH (Ch k) + brH (DD k)) (Ici 0) (β : ℝ)) ∧
    let branch (f : (Fin n → Finset Site) → ℝ) := F16.pathSum L n f
    let br (f : (Fin n → Finset Site) → ℝ) := rootBracketReal L β (branch f)
    let integ (f : (Fin n → Finset Site) → ℝ) :=
      Integrable (fun ω => branch f ω (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal) μ
    let Cthree (i : Fin (n + 2)) := cycleSum L β (n + 2) (markVector [0, 1, i])
    (∀ i : Fin n, Cthree i.succ.succ < ⊤ ∧ integ (EA i) ∧
      HasDerivWithinAt (fun b : ℝ => markedPathDeficit L b.toNNReal n i)
        (3 * gx * markedPathDeficit L β n i +
          ((i.val : ℝ) + 2) * markedPathDeficit L β (n + 1) i.succ +
          ((n : ℝ) - i.val + 1) * markedPathDeficit L β (n + 1) i.castSucc +
          (Cthree i.succ.succ).toReal + br (EA i)) (Ici 0) (β : ℝ)) ∧
    Cthree 1 < ⊤ ∧ integ EK ∧
    HasDerivWithinAt (fun b : ℝ => secondMomentPathDeficit L b.toNNReal n)
      (3 * gx * secondMomentPathDeficit L β n +
        ((n : ℝ) + 2) * secondMomentPathDeficit L β (n + 1) +
        2 * markedPathDeficit L β (n + 1) (Fin.last n) + (Cthree 1).toReal +
        gx * ζ * (1 + vRate L β / 3) * pathDeficit L β n + br EK) (Ici 0) (β : ℝ))
    (h_moment_generator : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (∀ k : ℕ, 1 ≤ k →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
        ((rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
        (Set.Ici 0) β) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
    vRate L β = 3 * vbCov L β (attachRate L β 1)
      (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_uniform_deficit_path_error_reduction : ∀ (rankMax : ℕ) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀)
    (_hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Space := EuclideanSpace ℝ (Fin 6)
        let G := flowG L β
        let χ := chiReal L β
        let gx := G * χ
        let ζ := zetaReal L β
        let μ := percolationMeasure L β
        let lam := flowLambda L β
        let θ (k : Space) : UnitAddTorus (Fin 6) := fun e =>
          ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
        let d (k : Space) (U : Finset Site) (u v : Site) :=
          ∑' z : Site, ∑' y : Site, F16.latticePhase k (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let q (m : ℕ+) (U : Finset Site) (u v : Site) := (offDeficit L β U 1 m u v : ℂ)
        let rH (k : Space) (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B =>
            let del := (∑' x : Site, (attachWeight L B x : ℂ) *
              phasedDeletionIncrement L β B U x (-k)) / (gx * B.card : ℝ)
            (B.card : ℂ) * (markResidual L β (θ (-k)) B - del) *
              phasedDeletionIncrement L β U B v k) (clusterOff U ω u)
        let r (p m : ℕ+) (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B => (((B.card : ℝ) ^ (p : ℕ) * contactResidual L β 1 B U *
            momentDeletionIncrement L β U B m v : ℝ) : ℂ)) (clusterOff U ω u)
        let r₂ (U : Finset Site) (u v : Site) (ω : Bond → Bool) :=
          finLift (fun B => ((ζ * B.card * contactResidual L β 2 B U *
            momentDeletionIncrement L β U B 1 v : ℝ) : ℂ)) (clusterOff U ω u)
        let change (take : ℂ → ℂ) (U : Finset Site) (f : Finset Site → ℂ)
            (rate : Set Site → ℝ) :=
          ∫ ω, ∑' Y : clustersOff U ω, (rate Y.val : ℂ) *
            finLift (fun B => take (f (U ∪ B) - f U)) Y ∂μ
        let normTerm : ℂ → ℂ := fun z => (‖z‖ : ℂ)
        let bound := C * lam ^ c
        0 < gx ∧ 0 < ζ ∧
        clockRhoH L β / (gx * cycleUnitU L β 2) +
          clockRhoM L β / (gx * cycleUnitU L β 2 * ζ) ≤ bound ∧
        ∀ (n : ℕ) [NeZero n], n ≤ rankMax →
          let internal (U : Finset Site) (ω : Bond → Bool) := fun e : Bond =>
            if ∀ x ∈ e.val, x ∈ U then ω e else false
          let kernel (i : Fin n) (k : Space) (take : ℂ → ℂ) (chord : Bool)
              (w : (Bond → Bool) → Finset Site → Site → Site → Site → Site → ℝ≥0)
              (ω : Bond → Bool) (A : Fin n → Finset Site) : ℂ × ℂ × ℂ :=
            let U := pathUnion A
            let a := (A i).card
            let W (Y : Set Site) := (mergeRate L U Y).toReal
            let Wmk (Y : Set Site) := (mergeRate L (A i) Y).toReal * (Y.encard : ℝ≥0∞).toReal
            let cut := if chord then
                ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (A j) (A l)).toReal
              else 0
            let rule (u v : Site) : ℂ × ℂ × ℂ :=
              let first := (gx : ℂ) * (∫ η, take (rH k U u v η) + take (rH (-k) U v u η) ∂μ) +
                change take U (fun D => d k D u v) W - (cut : ℂ) * d k U u v
              let marked := (a : ℂ) * ((gx : ℂ) *
                (∫ η, take (r 1 1 U u v η) + take (r 1 1 U v u η) ∂μ) +
                change take U (fun D => q 1 D u v) W - (cut : ℂ) * q 1 U u v) +
                (gx * a : ℝ) * take ((contactResidual L β 1 (A i) (otherClustersUnion A i) : ℂ) * q 1 U u v) +
                change take U (fun D => q 1 D u v) Wmk
              let second := (gx : ℂ) * (∫ η, take (r 1 2 U u v η) + 2 * take (r 2 1 U v u η) +
                take (r₂ U v u η) ∂μ) + change take U (fun D => q 2 D u v) W -
                (cut : ℂ) * q 2 U u v
              (first, marked, second)
            ∑ b ∈ A 0, ∑ c ∈ A (Fin.rev 0),
            ∑' u : {x : Site // x ∉ U}, ∑' v : {x : Site // x ∉ U},
              (interaction L (u.val - b) * interaction L (v.val - c) * (w (internal U ω) U b c u v : ℝ)) •
                rule u v
          let terms (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) (ω : Bond → Bool) :=
            fun A : {A : Fin n → Finset Site //
                (fun j => (A j : Set Site)) ∈ cycleTuples n ω (cluster ω 0)} =>
              (pathWeight L A.val).toReal • kern ω A.val
          let integrand (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) :=
            fun ω => (((cluster ω 0).encard : ℝ≥0∞).toReal)⁻¹ • ∑' A, terms kern ω A
          let normalized (e : ℂ × ℂ × ℂ) :=
            let unit := gx * cycleUnitU L β (n + 1)
            ‖e.1‖ / unit + ‖e.2.1‖ / (unit * ζ) + ‖e.2.2‖ / (unit * ζ)
          let estimate (kern : (Bond → Bool) → (Fin n → Finset Site) → ℂ × ℂ × ℂ) :=
            (∀ᵐ ω ∂μ, Summable (terms kern ω)) ∧ Integrable (integrand kern) μ ∧
              normalized (∫ ω, integrand kern ω ∂μ) ≤ bound
          0 < cycleUnitU L β (n + 1) ∧
          ∀ (k : Space) (i : Fin n), ‖k‖ * corrLength L β ≤ 1 →
            estimate (kernel i k id true (fun _ _ _ _ _ _ => 1)) ∧
            estimate (kernel i k normTerm false (fun _ _ _ _ _ _ => 1)) ∧
            (n = 1 →
              ∀ w : (Bond → Bool) → Finset Site → Site → Site → Site → Site → ℝ≥0,
                (∀ F b c u v, Measurable fun ω => w ω F b c u v) →
                (∀ ω F b c u v, w ω F b c u v ≤ 1) →
                estimate (kernel i k id false w) ∧ estimate (kernel i k normTerm false w)))
    (nMax : ℕ) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (n : ℕ) [NeZero n], n ≤ nMax →
        let a := (n : ℝ) + ((n : ℝ) + 1) * gRate L β +
          timeDeriv L (flowLambda L) β / flowLambda L β
        let h (b : ℝ) (r : ℕ) [NeZero r] := normalizedPathDeficit L b.toNNReal r
        let hK (b : ℝ) (r : ℕ) [NeZero r] := normalizedSecondMomentPathDeficit L b.toNNReal r
        let hA (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) :=
          normalizedMarkedPathDeficit L b.toNNReal r i
        let v := vRate L β
        let c₂ := normalizedCycleSum L β (n + 2) (markVector [0, 1])
        let c₃ (j : Fin (n + 2)) := normalizedCycleSum L β (n + 2) (markVector [0, 1, j])
        let eH := timeDeriv L (fun b => h b n) β + a * h β n -
          (((n : ℝ) + 2) * h β (n + 1) + c₂)
        let eK := timeDeriv L (fun b => hK b n) β + (a + 1 + v) * hK β n -
          (((n : ℝ) + 2) * hK β (n + 1) + 2 * hA β (n + 1) (Fin.last n) +
            c₃ 1 + (1 + v / 3) * h β n)
        DifferentiableAt ℝ (fun b => h b n) (β : ℝ) ∧
        DifferentiableAt ℝ (fun b => hK b n) (β : ℝ) ∧
        cycleSum L β (n + 2) (markVector [0, 1]) < ⊤ ∧
        cycleSum L β (n + 2) (markVector [0, 1, 1]) < ⊤ ∧
        ∀ i : Fin n,
          let eA := timeDeriv L (fun b => hA b n i) β + (a + 1 + v) * hA β n i -
            (((i.val : ℝ) + 2) * hA β (n + 1) i.succ +
              ((n : ℝ) - i.val + 1) * hA β (n + 1) i.castSucc + c₃ i.succ.succ)
          DifferentiableAt ℝ (fun b => hA b n i) (β : ℝ) ∧
          cycleSum L β (n + 2) (markVector [0, 1, i.succ.succ]) < ⊤ ∧
          |eH| + |eK| + |eA| ≤ C * flowLambda L β ^ c := by
  obtain ⟨c, hc, ht⟩ := h_uniform_deficit_path_error_reduction nMax Cb CopAbs δ c₀ K K'
    hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨c, hc, fun M => ?_⟩
  obtain ⟨τ₀, hτ₀, h⟩ := ht M
  refine ⟨τ₀, hτ₀, ?_⟩
  intro τ hτ hτ' kl p o m t re ae rad th cut ci cw co cp cm cf cc pc tc pv sc tr sp en
  obtain ⟨C, hC, L₀, hest⟩ := h τ hτ hτ' kl p o m t re ae rad th cut ci cw co cp cm cf
    cc pc tc pv sc tr sp en
  refine ⟨C, hC, max L₀ 1, ?_⟩
  intro L hL T hs β hb h₀ hT n hn hmax
  obtain ⟨hl,hL⟩ := max_le_iff.mp hL
  have hx : 0 < (β : ℝ) := Auxiliary755.pos_of_flowTime_pos β.coe_nonneg
    (lt_of_lt_of_le (pow_pos (lt_of_lt_of_le zero_lt_one (one_le_entryR hL)) 2) h₀)
  obtain ⟨hg, hz, _, hrank⟩ := hest L hl T hs β hb h₀ hT
  obtain ⟨hu, hk⟩ := hrank n hmax
  obtain ⟨hh, ha, hfin, hiK, hdK⟩ := h_exact_positive_deficit_path_hierarchy L hL β hb n hn
  obtain ⟨hiR, hiC, hiD, hd⟩ := hh 0
  have hr : markRayleigh L β (fun e =>
      (((0 : EuclideanSpace ℝ (Fin 6)) e / (2 * Real.pi) : ℝ) : UnitAddCircle)) = 1 := by
    convert rayleigh hL hb (h_moment_generator L hL β hb).2.1 using 2
    ext e
    simp
  refine point hL hb hx hg hz hu (raw_scalar hL hb hx hr hd) hdK hfin
    (fun i => ⟨(ha i).1, (ha i).2.2⟩) ?_
  intro i
  obtain ⟨_, hi, he⟩ := (hk 0 i (by simp)).1

  let θ (k : EuclideanSpace ℝ (Fin 6)) : UnitAddTorus (Fin 6) :=
    fun e => ((k e / (2 * Real.pi) : ℝ) : UnitAddCircle)
  let g := flowG L β * chiReal L β
  let rh (k : EuclideanSpace ℝ (Fin 6)) (U : B) (u v : X) (ω : Ω) :=
    finLift (fun S =>
      let del := (∑' x : X, (attachWeight L S x : ℂ) *
        phasedDeletionIncrement L β S U x (-k)) / (g * S.card : ℝ)
      (S.card : ℂ) * (markResidual L β (θ (-k)) S - del) *
        phasedDeletionIncrement L β U S v k) (clusterOff U ω u)
  let H (U : B) (u v : X) := ∫ ω, rh 0 U u v ω + rh (-0) U v u ω ∂percolationMeasure L β
  let t' (a : Auxiliary564.Path n) :=
    ∑ j : Fin n, ∑ l ∈ Finset.univ.filter (j < ·), (mergeRate L (a j) (a l)).toReal
  let c' (a : Auxiliary564.Path n) := contactResidual L β 1 (a i) (otherClustersUnion a i)
  let ker (_ : Ω) (a : Auxiliary564.Path n) := raw L β (a 0) (a (Fin.rev 0)) (pathUnion a)
    (a i) g (t' a) (c' a) (H (pathUnion a))
  have eq := transfer (f := ker) hL hb hiR hiC hiD (ha i).2.1 hiK hi (fun _ a =>
    raw_eq hL hb (a 0) (a (Fin.rev 0)) (pathUnion a) (a i) g (t' a) (c' a) (H (pathUnion a)))
  let u := g * cycleUnitU L β (n+1)
  let normed (e : E) := ‖e.1‖ / u + ‖e.2.1‖ / (u * zetaReal L β) + ‖e.2.2‖ / (u * zetaReal L β)
  exact le_trans (congrArg normed eq).symm.le he

end Z6
