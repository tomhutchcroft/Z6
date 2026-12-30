module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.GenuineCycleTopRankProfileCurvature
import all Z6.Proofs.NormalizedSpatialPathDeficitEquation
import all Z6.Proofs.NormalizedScalarPathDeficitEquations
import all Z6.Proofs.MarkedCycleGeneratorWithRemainderAux
import Z6.Analysis.Interpolation
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.TripleContactPairMoments
import Z6.Spatial.ConditionalSecondHighDerivativeAux

/-! # Curvature of the normalized spatial cycle equation -/

public section

open Filter MeasureTheory Set UnitAddTorus
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped ENNReal NNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2977
namespace SpatialCycleNormalizedCurvatureEquation

private abbrev Space := EuclideanSpace ℝ (Fin 6)

private theorem interpolate {j : ℕ} (hj : 2 ≤ j) {c A D : ℝ} (hc : 0 < c)
    (hA : 0 < A) (hD : 0 < D) (hexp : c ≤ 2 * c * (1 - 1 / (j : ℝ)) - 2 / (j : ℝ)) :
    ∃ B > (0 : ℝ), ∀ (F : Space → ℂ) (ξ U lam : ℝ),
      0 < ξ → 0 < U → 0 < lam → lam ≤ 1 →
      (∀ k, ‖k‖ * ξ ≤ 1 → ‖F k‖ ≤ A * U * lam ^ (2 * c)) →
      (∀ k, ‖k‖ * ξ ≤ 1 → ContDiffAt ℝ (2 * j : ℕ) F k ∧
        ∀ e : Fin 6, ‖iteratedDeriv (2 * j) (fun u : ℝ =>
          F (k + u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤ D * ξ ^ (2 * j) * U * lam ^ (-2 : ℝ)) →
      ∀ e : Fin 6, ‖iteratedDeriv 2 (fun u : ℝ =>
        F ((u / ξ) • EuclideanSpace.single e (1 : ℝ)) / (U : ℂ)) 0‖ ≤ B * lam ^ c := by
  obtain ⟨I, hI⟩ := interpolation_bound.{0} hj
  let P := A + A ^ (1 - 1 / (j : ℝ)) * D ^ (1 / (j : ℝ))
  refine ⟨(|I| + 1) * P, by unfold P; positivity, ?_⟩
  intro F ξ U lam hξ hU hlam hlam1 hs hd e
  let v := EuclideanSpace.single e (1 : ℝ)
  let f := fun t : ℝ => F (ξ⁻¹ • (t • v)) / (U : ℂ)
  have hk (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ‖ξ⁻¹ • (t • v)‖ * ξ ≤ 1 := by
    have ht' := abs_le.mpr ht
    simp only [norm_smul, show ‖v‖ = 1 by simp [v], mul_one, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hξ)]
    field_simp
    exact ht'
  have hf (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ContDiffAt ℝ (2 * j : ℕ) f t := by
    have hlin : ContDiffAt ℝ (2 * j : ℕ) (fun t : ℝ => ξ⁻¹ • (t • v)) t := by fun_prop
    exact ((hd _ (hk t ht)).1.comp t hlin).div_const _
  have hsmall (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) : ‖f t‖ ≤ A * lam ^ (2 * c) := by
    simp only [f, norm_div, Complex.norm_real, Real.norm_of_nonneg hU.le]
    apply (div_le_iff₀ hU).2
    convert hs _ (hk t ht) using 1
    ring
  have hhigh (t : ℝ) (ht : t ∈ Icc (-1 : ℝ) 1) :
      ‖iteratedDerivWithin (2 * j) f (Icc (-1 : ℝ) 1) t‖ ≤ D * lam ^ (-2 : ℝ) := by
    rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) (hf t ht) ht]
    have hshift : iteratedDeriv (2 * j) f t = iteratedDeriv (2 * j) (fun s => f (t + s)) 0 := by
      simpa using (congrFun (iteratedDeriv_comp_const_add (2 * j) f t) 0).symm
    have he : (fun s => f (t + s)) = fun s : ℝ => F (ξ⁻¹ • (t • v + s • v)) / (U : ℂ) := by
      funext s
      simp only [f, add_smul]
    have h := hd _ (hk t ht)
    rw [hshift, he, Auxiliary861.line_scale F ξ U (t • v) e h.1, norm_smul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hU.le, Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (h.2 e) hU.le)
      (by positivity : 0 ≤ ξ⁻¹ ^ (2 * j))).trans_eq ?_
    rw [inv_pow]
    field_simp
  have hi := hI ℂ f _ _ (fun t ht => (hf t ht).contDiffWithinAt) hsmall hhigh
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have h2 : ContDiffAt ℝ 2 f 0 := (hf 0 h0).of_le (by exact_mod_cast (by omega : 2 ≤ 2 * j))
  rw [iteratedDerivWithin_eq_iteratedDeriv (uniqueDiffOn_Icc (by norm_num)) h2 h0] at hi
  have hfun : f = fun u : ℝ => F ((u / ξ) • v) / (U : ℂ) := by
    funext u
    simp [f, smul_smul, div_eq_mul_inv, mul_comm]
  rw [← hfun]
  have hp := Auxiliary861.power_bound hj (show 0 < 2 * c by positivity) hA.le hD.le
    (le_refl 0) hlam hlam1 rfl
  simp only [add_zero] at hp
  refine hi.trans ((mul_le_mul_of_nonneg_right
    ((le_abs_self I).trans (le_add_of_nonneg_right zero_le_one)) (by positivity)).trans ?_)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (hp.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam hlam1 hexp)
      (by positivity))) (by positivity)

private theorem norm_laplacian {F : Space → ℂ} (hF : ContDiffAt ℝ 2 F 0)
    {ξ U B : ℝ} (hξ : 0 < ξ) (hU : 0 < U)
    (he : ∀ e : Fin 6, ‖iteratedDeriv 2 (fun u : ℝ =>
      F ((u / ξ) • EuclideanSpace.single e (1 : ℝ)) / (U : ℂ)) 0‖ ≤ B) :
    ‖Laplacian.laplacian F 0‖ / (U * ξ ^ 2) ≤ 6 * B := by
  rw [Auxiliary861.laplacian_eq_sum_lines F 0 hF]
  refine (div_le_div_of_nonneg_right (norm_sum_le _ _) (by positivity)).trans ?_
  rw [Finset.sum_div]
  calc
    _ ≤ ∑ _e : Fin 6, B := Finset.sum_le_sum (fun e _ => ?_)
    _ = 6 * B := by simp
  · have hs := Auxiliary861.line_scale (n := 2) F ξ U 0 e (by simpa using hF)
    simp only [smul_zero, zero_add] at hs ⊢
    have ht : (fun u : ℝ => F ((u / ξ) • EuclideanSpace.single e (1 : ℝ)) / (U : ℂ)) =
        fun u : ℝ => F (ξ⁻¹ • (u • EuclideanSpace.single e (1 : ℝ))) / (U : ℂ) := by
      funext u
      simp [smul_smul, div_eq_mul_inv, mul_comm]
    have h := he e
    rw [ht, hs, norm_smul, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hU.le, Real.norm_of_nonneg (by positivity)] at h
    convert h using 1
    rw [inv_pow]
    field_simp

-- The indicator of a finite tuple makes the positive bracket measurable.
private theorem positive_cycle_integrand {L r : ℕ} [NeZero r] {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin r → ℕ) :
    AEMeasurable (fun ω =>
      (∑' A : cycleTuples r ω (cluster ω 0), cycleWeight L A.val *
        ∏ j, ((A.val j).encard : ℝ≥0∞) ^ a j) /
        ((cluster ω 0).encard : ℝ≥0∞)) (percolationMeasure L β) := by
  let f (A : Fin r → Set Auxiliary155.Site) := cycleWeight L A *
    ∏ j, ((A j).encard : ℝ≥0∞) ^ a j
  let G (A : Auxiliary155.Tuple r) : Set (Bond → Bool) :=
    Auxiliary155.tupleEvent A ∩ {ω | cluster ω 0 = (A 0 : Set Auxiliary155.Site)}
  have hm (A : Auxiliary155.Tuple r) : MeasurableSet (G A) :=
    (Auxiliary155.measurable_tupleEvent A).inter (measurableSet_cluster_eq 0 _)
  have hsum : Measurable (fun ω => ∑' A : Auxiliary155.Tuple r,
      (G A).indicator (fun _ => f (fun j => (A j : Set Auxiliary155.Site))) ω) :=
    Measurable.tsum (fun A => measurable_const.indicator (hm A))
  have hden : AEMeasurable (fun ω => ((cluster ω 0).encard : ℝ≥0∞)) (percolationMeasure L β) :=
    aemeasurable_comp_cluster' hb (fun A => (A.encard : ℝ≥0∞))
  refine (hsum.aemeasurable.div hden).congr ?_
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hw
  simp only [Pi.div_apply]
  congr 1
  let e : {A : Auxiliary155.Tuple r // ω ∈ G A} → cycleTuples r ω (cluster ω 0) :=
    fun A => ⟨fun j => (A.val j : Set Auxiliary155.Site), A.property.1.1, A.property.1.2, A.property.2.symm⟩
  have he : Function.Bijective e := by
    refine ⟨fun _ _ h => Subtype.ext (funext fun j =>
      Finset.coe_inj.mp (congrFun (congrArg Subtype.val h) j)), ?_⟩
    rintro ⟨A, hA⟩
    have hf (j) : (A j).Finite := by
      obtain ⟨x, hx⟩ := hA.1 j
      rw [← hx]
      exact hw x
    choose X hX using fun j => (hf j).exists_finset_coe
    have hAc : (fun j => (X j : Set Auxiliary155.Site)) = A := funext hX
    refine ⟨⟨X, ?_⟩, Subtype.ext hAc⟩
    exact ⟨⟨fun j => (hX j).symm ▸ hA.1 j, hAc.symm ▸ hA.2.1⟩, hA.2.2.symm.trans (hX 0).symm⟩
  rw [← (Equiv.ofBijective e he).tsum_eq]
  calc _ = ∑' A : Auxiliary155.Tuple r, {A | ω ∈ G A}.indicator
        (fun A => f fun j => (A j : Set Auxiliary155.Site)) A :=
        tsum_congr fun A => by simp only [Set.indicator, Set.mem_ofPred_eq]
    _ = ∑' c : {A : Auxiliary155.Tuple r // ω ∈ G A}, f fun j => (c.1 j : Set Auxiliary155.Site) :=
        (tsum_subtype {A : Auxiliary155.Tuple r | ω ∈ G A} (fun A => f fun j => (A j : Set Auxiliary155.Site))).symm
    _ = _ := rfl

private theorem phase_zero {L r : ℕ} [NeZero r] {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) {i : Fin r}
    (hfin : cycleSum L β r (markVector [0, i]) < ⊤) (hu : 0 < cycleUnitU L β r) :
    (phasedCycleSum L β r i 0).re =
      cycleUnitU L β r * normalizedCycleSum L β r (markVector [0, i]) := by
  rw [normalizedCycleSum_two_marks, mul_comm, div_mul_cancel₀ _ hu.ne']
  let W (A : Fin r → Set Auxiliary155.Site) := cycleWeight L A *
    ∏ j, ((A j).encard : ℝ≥0∞) ^ markVector [0, i] j
  let f (ω : Bond → Bool) :=
    (∑' A : cycleTuples r ω (cluster ω 0), W A.val) /
      ((cluster ω 0).encard : ℝ≥0∞)
  have hf : AEMeasurable f (percolationMeasure L β) := positive_cycle_integrand hb _
  have hf' : (∫⁻ ω, f ω ∂percolationMeasure L β) < ⊤ := hfin
  have heq : phasedCycleSum L β r i 0 =
      ∫ ω, ((f ω).toReal : ℂ) ∂percolationMeasure L β := by
    unfold phasedCycleSum rootBracketComplex
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    rw [show f ω = _ by rfl, ENNReal.toReal_div, Complex.ofReal_div]
    congr 1
    have hA (A : cycleTuples r ω (cluster ω 0)) (j : Fin r) : (A.val j).Finite := by
      obtain ⟨x, hx⟩ := A.property.1 j
      rw [← hx]
      exact hω x
    have hW (A : cycleTuples r ω (cluster ω 0)) : W A.val ≠ ⊤ := by
      apply ENNReal.mul_ne_top
      · refine ENNReal.prod_ne_top fun j _ => ?_
        simpa only [Set.Finite.coe_toFinset] using
          ((Auxiliary243.mergeRate_le_card hL (hA A j).toFinset (A.val (finRotate r j))).trans_lt
            (ENNReal.natCast_lt_top _)).ne
      · exact ENNReal.prod_ne_top fun j _ =>
          ENNReal.pow_ne_top (ENat.toENNReal_ne_top.mpr (Set.encard_ne_top_iff.mpr (hA A j)))
    rw [ENNReal.tsum_toReal_eq hW, Complex.ofReal_tsum]
    refine tsum_congr (fun A => ?_)
    have hpow (j : Fin r) : markVector [0, i] j =
        (if 0 = j then 1 else 0) + (if i = j then 1 else 0) := by
      simp [markVector, List.count_cons]
      split_ifs <;> rfl
    let _ : Fintype (A.val 0) := (hA A 0).fintype
    let _ : Fintype (A.val i) := (hA A i).fintype
    simp only [W, ENNReal.toReal_mul, Complex.ofReal_mul, hpow, pow_add, Finset.prod_mul_distrib,
      pow_ite, pow_one, pow_zero, Finset.prod_ite_eq, Finset.mem_univ, ite_true,
      inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, tsum_fintype]
    simp [Set.encard_eq_coe_toFinset_card, -Set.toFinset_card]
    left
    rw [Set.ncard_eq_toFinset_card' (A.val 0), Set.ncard_eq_toFinset_card' (A.val i)]
  rw [heq, integral_complex_ofReal, Complex.ofReal_re, integral_toReal hf (ae_lt_top' hf hf'.ne)]
  rfl

private theorem spatial_unit {L r : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hx : 0 < (β : ℝ))
    (hg : 0 < flowG L β * chiReal L β) (hr : 2 ≤ r) :
    Auxiliary564.RateAt β (fun b => cycleUnitU L b.toNNReal r * xiSqReal L b.toNNReal)
      ((flowG L β * chiReal L β) *
        ((r : ℝ) + ((r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / flowLambda L β) +
          uRate L β + 2)) := by
  cases r with
  | zero => omega
  | succ n =>
    convert Auxiliary565.spatial_unit hL hb hx hg n using 1
    simp only [Nat.cast_succ, Auxiliary580.gx]
    ring

private theorem point {L r : ℕ} [NeZero r] {β : ℝ≥0}
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hx : 0 < (β : ℝ))
    (hr : 2 ≤ r) (i : Fin r)
    (hg : 0 < flowG L β * chiReal L β) (hu : 0 < cycleUnitU L β r) (hz : 0 < xiSqReal L β)
    (ha : ∀ e, ContDiffAt ℝ 2 (Auxiliary565.axis L β e) 0)
    (hs : -(∑ e, iteratedDeriv 2 (Auxiliary565.axis L β e) 0) = xiSqReal L β * (1 + uRate L β))
    (hzero : (phasedCycleSum L β r i 0).re =
      cycleUnitU L β r * normalizedCycleSum L β r (markVector [0, i]))
    (hh : ContDiffAt ℝ 2 (phasedCycleSum L β r i) 0)
    (hn : ContDiffAt ℝ 2 (phasedCycleSum L β (r + 1) i.succ) 0)
    (hk : ContDiffAt ℝ 2 (phasedCycleSum L β (r + 1) i.castSucc) 0) :
    let g := flowG L β * chiReal L β
    let U := cycleUnitU L β r
    let z := xiSqReal L β
    let phase (b : ℝ) := phasedCycleSum L b.toNNReal r i
    let dphase (w : Space) := derivWithin (fun b => phase b w) (Ici 0) (β : ℝ)
    let N := phasedCycleSum L β (r + 1) i.succ
    let K := phasedCycleSum L β (r + 1) i.castSucc
    let a := (i.val : ℝ) + 1
    let b := (r : ℝ) - i.val + 1
    ∀ E : Space → ℂ, (∀ w, E w =
      dphase w - ((2 * flowG L β * chiReal L β : ℝ) * markRayleigh L β (Auxiliary580.θ w) *
        phasedCycleSum L β r i w + (a : ℂ) * N w + (b : ℂ) * K w)) →
    ContDiffAt ℝ 2 dphase 0 →
    HasDerivAt (fun x => Laplacian.laplacian (phase x) 0) (Laplacian.laplacian dphase 0) (β : ℝ) →
    ContDiffAt ℝ 2 E 0 →
    DifferentiableAt ℝ (fun x : ℝ => spatialCycleCoeff L x.toNNReal r i) (β : ℝ) ∧
      timeDeriv L (fun x : ℝ => spatialCycleCoeff L x.toNNReal r i) β +
          ((r : ℝ) + ((r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / flowLambda L β) +
            uRate L β) * spatialCycleCoeff L β r i -
          (a * spatialCycleCoeff L β (r + 1) i.succ + b * spatialCycleCoeff L β (r + 1) i.castSucc +
            2 * (1 + uRate L β) * normalizedCycleSum L β r (markVector [0, i])) =
        -(Laplacian.laplacian E 0).re / (g * U * z) := by
  intro g U z phase dphase N K a b E hEdef hd hl he
  have hK : ContDiffAt ℝ 2 (b • K) 0 := contDiffAt_const.smul hk
  have hLap := Auxiliary565.lap_equation hL hb ha hs (2 * flowG L β * chiReal L β) a
    hd hh hn hK he (fun w => by
      simp only [hEdef w, Pi.smul_apply, Complex.real_smul]
      abel)
  rw [InnerProductSpace.laplacian_smul b hk] at hLap
  simp only [Complex.smul_re, smul_eq_mul] at hLap
  have hp : 0 < cycleUnitU L (β : ℝ).toNNReal r * xiSqReal L (β : ℝ).toNNReal := by
    simpa using mul_pos hu hz
  have hc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hreal := (Complex.reCLM.hasFDerivAt.comp_hasDerivAt _ hl).neg
  obtain ⟨hdiff, hdiv⟩ := Auxiliary564.divide hx hc hg (spatial_unit hL hb hx hg hr) hp hreal
  refine ⟨hdiff, ?_⟩
  simp only [Function.comp_apply, Complex.reCLM_apply, Pi.neg_apply, phase, Real.toNNReal_coe] at hdiv
  unfold spatialCycleCoeff
  rw [hdiv, hLap, hzero, cycleUnitU_succ]
  dsimp only [N, K, g, U, z]
  have hG : flowG L β ≠ 0 := fun heq => hg.ne' (by simp [heq])
  have hχ : chiReal L β ≠ 0 := fun heq => hg.ne' (by simp [heq])
  field_simp [hG, hχ, hu.ne', hz.ne']
  ring

end SpatialCycleNormalizedCurvatureEquation
end Auxiliary2977

open Auxiliary2977.SpatialCycleNormalizedCurvatureEquation in
theorem spatial_cycle_normalized_curvature_equation_alt_of_inputs
    (h_phased_cycle_merger_equation_and_error : ∀ (R : ℕ),
    ∃ c > (0 : ℝ), c ≤ ((1 / 250 : ℝ) / 8) / 16 ∧
    ∀ (δ c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, 1 ≤ L₀ ∧
    ∀ L ≥ L₀, ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      let Site := Fin 6 → ℤ
      let Space := EuclideanSpace ℝ (Fin 6)
      let μ := percolationMeasure L β
      let lam := flowLambda L β
      let G := flowG L β
      let χ := chiReal L β
      let ξ := corrLength L β
      let θ (w : Space) : UnitAddTorus (Fin 6) :=
        fun e => ((w e / (2 * Real.pi) : ℝ) : UnitAddCircle)
      let phase := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) (w : Space) =>
        phasedCycleSum L b.toNNReal r i w
      let rs := fun (w : Space) => markRayleigh L β (θ w)
      let main := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
        (2 * G * χ : ℝ) * rs w * phase β r i w +
          ((i.val : ℝ) + 1) * phase β (r + 1) i.succ w +
          ((r : ℝ) - i.val + 1) * phase β (r + 1) i.castSucc w
      let err := fun (r : ℕ) [NeZero r] (i : Fin r) w =>
        derivWithin (fun b => phase b r i w) (Ici 0) (β : ℝ) - main r i w
      (∀ w : Space, ‖w‖ * ξ ≤ 1 →
        0 < phi L β (θ w) ∧
        ∀ v : Space, (v = w ∨ v = -w) →
        ∀ A S : Finset Site, Disjoint A S → A.Nonempty →
          let unit := G * χ * A.card
          let delTerm := fun x : Site =>
            (attachWeight L A x : ℂ) * phasedDeletionIncrement L β A S x v
          let loss := (∑' x, delTerm x) / (unit : ℂ)
          let terms (ω : Bond → Bool) := fun H : clustersOff (S ∪ A) ω =>
            ((mergeRate L A H).toReal : ℂ) * finLift (fourierVolume v) H
          0 < unit ∧ Summable delTerm ∧ ‖loss‖ ≤ contactLoss L β 1 A S ∧
          (∀ᵐ ω ∂μ, Summable (terms ω)) ∧ Integrable (fun ω => ∑' H, terms ω H) μ ∧
          (∫ ω, ∑' H, terms ω H ∂μ) =
            (G * χ : ℝ) * (rs w * fourierVolume v A +
              (A.card : ℂ) * (markResidual L β (θ v) A - loss))) ∧
      ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        cycleSum L β r (markVector [0, i]) < ⊤ ∧
        cycleSum L β (r + 1) (markVector [0, i.succ]) < ⊤ ∧
        cycleSum L β (r + 1) (markVector [0, i.castSucc]) < ⊤ ∧
        ∀ w : Space, ‖w‖ * ξ ≤ 1 →
          HasDerivWithinAt (fun b : ℝ => phase b r i w)
            (main r i w + err r i w) (Ici 0) (β : ℝ) ∧
          ‖err r i w‖ ≤ C * G * χ * cycleUnitU L β r * lam ^ (2 * c))
    (h_phased_cycle_high_derivative_moment_bounds : ∀ (R j : ℕ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
              Cj * ξ ^ (2 * j) * cycleUnitU L β r * lam ^ (-2 : ℝ))
    (h_cycle_rayleigh_rate_curvature : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let rk := fun θ => (markRayleigh L β θ).re
        let axis := fun (e : Fin 6) (u : ℝ) =>
          rk (fun d => ((Pi.single e (u / (2 * Real.pi)) : Fin 6 → ℝ) d : UnitAddCircle))
        (∀ θ : UnitAddTorus (Fin 6),
          HasDerivWithinAt
            (fun b : ℝ => Real.log (chiReal L b * phi L b.toNNReal θ))
            (flowG L β * chiReal L β * rk θ) (Ici 0) (β : ℝ)) ∧
        (∀ e : Fin 6, ContDiffAt ℝ 2 (axis e) 0) ∧
        -(∑ e : Fin 6, iteratedDeriv 2 (axis e) 0) =
          xiSqReal L β * (1 + uRate L β))
    (h_phased_cycle_laplacian_beta : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hpos : 0 < β)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r)
    (i : Fin r) (_hi : i ≠ 0),
    let phase := fun (b : ℝ) => phasedCycleSum L b.toNNReal r i
    let dphase := fun w => derivWithin (fun b => phase b w) (Ici 0) (β : ℝ)
    ContDiffAt ℝ 2 dphase 0 ∧
    HasDerivAt (fun b => Laplacian.laplacian (phase b) 0)
      (Laplacian.laplacian dphase 0) (β : ℝ) ∧
    DifferentiableAt ℝ (fun b : ℝ => cycleUnitU L b.toNNReal r) (β : ℝ) ∧
    DifferentiableAt ℝ (fun b : ℝ => xiSqReal L (b.toNNReal : ℝ)) (β : ℝ))
    (R : ℕ) :
    ∃ c > (0 : ℝ), ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ),
    0 < c₀ → c₀ ≤ 1 → δ ≤ 1e-8 →
    ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ j : ℕ, 1 ≤ j →
    2 * c * (1 - 1 / (j : ℝ)) - 2 / (j : ℝ) ≥ c →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let θ := fun r : ℕ =>
          (r : ℝ) * gRate L β + timeDeriv L (flowLambda L) β / lam
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let s₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          spatialCycleCoeff L b.toNNReal r i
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
        let spatialErr := fun (r : ℕ) [NeZero r] (i : Fin r) =>
          timeDeriv L (fun b => s₂ b r i) β + ((r : ℝ) + θ r + uRate L β) * s₂ β r i -
            (((i.val : ℝ) + 1) * s₂ β (r + 1) i.succ +
              ((r : ℝ) - i.val + 1) * s₂ β (r + 1) i.castSucc +
              2 * (1 + uRate L β) * c₂ β r i)
        ∀ (r : ℕ) [NeZero r], 2 ≤ r → r ≤ R → ∀ i : Fin r, i ≠ 0 →
        (∀ e : Fin 6,
          ‖iteratedDeriv 2 (fun u : ℝ =>
            err r i ((u / ξ) • EuclideanSpace.single e (1 : ℝ)) /
              ((G * χ * cycleUnitU L β r : ℝ) : ℂ)) 0‖ ≤ C * lam ^ c) ∧
        DifferentiableAt ℝ (fun b => s₂ b r i) (β : ℝ) ∧
        |spatialErr r i| ≤ C * lam ^ c := by

  obtain ⟨c, hc, _, hmerger⟩ := h_phased_cycle_merger_equation_and_error R
  refine ⟨c, hc, ?_⟩
  intro δ M c₀ K K' hc₀ hc₀1 hδ Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τe₀, hτ₀, hmerge⟩ := hmerger δ c₀ K K' hc₀ hc₀1 hδ
    Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth M
  refine ⟨τe₀, hτ₀, ?_⟩
  intro τe hτe hτele Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst j hj hexp
  have hj2 : 2 ≤ j := by
    by_contra! h
    have hj1 : j = 1 := by omega
    subst j
    norm_num at hexp
    linarith
  obtain ⟨D, hD, LD, hhigh⟩ := h_phased_cycle_high_derivative_moment_bounds (R + 1) j δ M c₀ K K'
    hc₀ hc₀1
  obtain ⟨Lq, hq⟩ := h_cycle_rayleigh_rate_curvature δ M c₀ K K' hc₀ hc₀1
  obtain ⟨A, hA, LA, hLA, hs⟩ := hmerge τe hτe hτele Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨B, hB, hline⟩ := interpolate hj2 hc hA hD hexp
  refine ⟨6 * B, by positivity, max (max LA LD) (max Lq ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T hstand β hb hstart hstop lam G χ ξ θ c₂ s₂ phase rs main err spatialErr r inst hr hrR i hi
  have H := hstand.1
  simp only [max_le_iff] at hL
  have hL1 := hLA.trans hL.1.1
  have hx : 0 < (β : ℝ) := by
    linarith [(Auxiliary269.lambda_le_of_stopped hL1 H hb hstart hstop).1]
  have hξ : 0 < ξ := Auxiliary92.corrLength_pos hL1 hx hb
  have hz : 0 < xiSqReal L β := by rw [← corrLength_sq]; exact sq_pos_of_pos hξ
  have hχ : 0 < χ := chiReal_pos (by simpa using hb)
  have hg : 0 < G * χ := mul_pos (Auxiliary243.flowG_pos hL1 hb) hχ
  obtain ⟨hlam, hlam1⟩ := Auxiliary242.lambda_le_one hL1 hL.2.2 H hb hstart hstop
  have hu : 0 < cycleUnitU L β r := mul_pos (mul_pos hχ (pow_pos hg _)) hlam
  have hu' : 0 < G * χ * cycleUnitU L β r := mul_pos hg hu
  have hmer := (hs L hL.1.1 T hstand β hb hstart hstop).2 r hr hrR i hi
  have hhigh' := hhigh L hL.1.2 T H β hb hstart hstop
  have hdiff := hhigh' r hr (by omega) i hi
  have hzball : ‖(0 : Space)‖ * ξ ≤ 1 := by simp
  have hh2 : (2 : WithTop ℕ∞) ≤ (2 * j : ℕ) := by
    exact_mod_cast (by omega : 2 ≤ 2 * j)
  have hn0 : i.succ ≠ 0 := Fin.succ_ne_zero _
  have hk0 : i.castSucc ≠ 0 := by
    intro heq
    apply hi
    have h := congrArg Fin.val heq
    rw [Fin.val_castSucc] at h
    exact Fin.ext (h.trans (by simp))
  have hh := (hdiff 0 hzball).2.2.1.of_le hh2
  have hn := (hhigh' (r + 1) (by omega) (by omega) i.succ hn0 0 hzball).2.2.1.of_le hh2
  have hk := (hhigh' (r + 1) (by omega) (by omega) i.castSucc hk0 0 hzball).2.2.1.of_le hh2
  have hh0 : ContDiffAt ℝ 2 (phasedCycleSum L β r i) 0 := by simpa [phase] using hh
  have hn0' : ContDiffAt ℝ 2 (phasedCycleSum L β (r + 1) i.succ) 0 := by simpa [phase] using hn
  have hk0' : ContDiffAt ℝ 2 (phasedCycleSum L β (r + 1) i.castSucc) 0 := by
    simpa [phase] using hk
  have hE : ContDiffAt ℝ 2 (err r i) 0 := (hdiff 0 hzball).2.1.of_le hh2
  have hsmall (k : Space) (hk : ‖k‖ * ξ ≤ 1) :
      ‖err r i k‖ ≤ A * (G * χ * cycleUnitU L β r) * lam ^ (2 * c) := by
    convert (hmer.2.2.2 k hk).2 using 1
    ring
  have hder (k : Space) (hk : ‖k‖ * ξ ≤ 1) :
      ContDiffAt ℝ (2 * j : ℕ) (err r i) k ∧
      ∀ e : Fin 6, ‖iteratedDeriv (2 * j) (fun u : ℝ =>
        err r i (k + u • EuclideanSpace.single e (1 : ℝ))) 0‖ ≤
        D * ξ ^ (2 * j) * (G * χ * cycleUnitU L β r) * lam ^ (-2 : ℝ) := by
    refine ⟨(hdiff k hk).2.1, fun e => ?_⟩
    have he := (hdiff k hk).2.2.2 e
    have h2 := (div_le_iff₀ hg).mp ((le_add_of_nonneg_right (norm_nonneg _)).trans he)
    refine h2.trans_eq ?_
    ring
  have hbound := hline (err r i) ξ _ lam hξ hu' hlam hlam1 hsmall hder
  have hnorm := norm_laplacian hE hξ hu' hbound
  obtain ⟨hdphase, hlap, _⟩ := h_phased_cycle_laplacian_beta L hL1 β (by exact_mod_cast hx) hb r inst hr i hi
  have hray := (hq L hL.2.1 T H β hb hstart hstop).2
  have hEdef : ∀ w, err r i w = derivWithin (fun b => phasedCycleSum L b.toNNReal r i w)
      (Ici 0) (β : ℝ) - ((2 * flowG L β * chiReal L β : ℝ) * markRayleigh L β (Auxiliary580.θ w) *
        phasedCycleSum L β r i w + (((i.val : ℝ) + 1 : ℝ) : ℂ) * phasedCycleSum L β (r + 1) i.succ w +
        (((r : ℝ) - i.val + 1 : ℝ) : ℂ) * phasedCycleSum L β (r + 1) i.castSucc w) := by
    intro w
    simp only [err, main, phase, rs, Real.toNNReal_coe]
    push_cast
    rfl
  obtain ⟨hdiff, heq⟩ := point hL1 hb hx hr i hg hu hz hray.1 hray.2
    (phase_zero hL1 hb hmer.1 hu) hh0 hn0' hk0' (err r i) hEdef hdphase hlap hE
  refine ⟨fun e => (hbound e).trans ?_, hdiff, ?_⟩
  · exact mul_le_mul_of_nonneg_right (by linarith) (Real.rpow_nonneg hlam.le _)
  have heq' : spatialErr r i = -(Laplacian.laplacian (err r i) 0).re /
      (G * χ * cycleUnitU L β r * xiSqReal L β) := by
    simp only [spatialErr, c₂, s₂, θ, Real.toNNReal_coe]
    exact heq
  rw [heq', abs_div, abs_neg, abs_of_pos (mul_pos hu' hz), ← corrLength_sq]
  exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (by positivity)).trans
    (hnorm.trans_eq (by ring))

end Z6
