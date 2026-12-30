module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.NormalizedScalarPathDeficitEquations
import all Z6.Proofs.PhasedPathGeneratorPositiveTermExpansion
import all Z6.Proofs.PhasedPathGeneratorPositiveTermExpansionAux
import all Z6.Proofs.DeletedMeanPhasedAttachmentVolume
import Z6.Proofs.GenuineCycleTopRankProfileCurvatureAux
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import Z6.Proofs.NormalizedSpatialPathDeficitEquationAux

/-! # Normalized spatial path deficit -/
public section
open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
namespace Z6
namespace Auxiliary565
open Auxiliary580
variable {L n : ℕ} {β : ℝ≥0}

-- Use the mean difference directly, with the deletion sum divided by its positive unit.
private theorem row_eq (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (B U : Shape) (hd : Disjoint B U) (hn : B.Nonempty) (k : Space) :
    (∫ ω, row L U k B ω ∂μ L β) =
      (gx L β : ℂ) * (markRayleigh L β (θ k) * fourierVolume (-k) B + resid L β k B U) := by
  have hm := (exterior_deletion_loss_nonneg hL hb B U hd 1 le_rfl).1
  have hg : 0 < gx L β * B.card := mul_pos
    (mul_pos (Auxiliary243.flowG_pos hL hb) (chiReal_pos (by simpa using hb))) (by exact_mod_cast hn.card_pos)
  have h := Auxiliary543.mean_difference B U (-k) (fun x => (hm x).2)
    (fun x => (hm x).1.trans_lt (hm x).2)
  dsimp only at h
  rw [Auxiliary543.original_mean B (-k) hg, Finset.union_comm B U] at h
  have hv : fourierVolume (-k) B = (B.card : ℂ) * fourierMark (θ (-k)) B := by
    have v := Auxiliary543.volume_mark (-k) B
    rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast, Complex.ofReal_natCast] at v
    exact v
  refine (eq_sub_iff_add_eq.mpr (sub_eq_iff_eq_add'.mp h).symm).trans ?_
  rw [resid, markResidual, ray_even hb, hv, show Auxiliary543.freq (-k) = θ (-k) from rfl,
    show flowG L β * chiReal L β = gx L β from rfl]
  generalize (∑' x : Site, (attachWeight L B x : ℂ) * phasedDeletionIncrement L β B U x (-k)) = S
  have hs := mul_div_cancel₀ S (Complex.ofReal_ne_zero.mpr hg.ne')
  rw [Complex.ofReal_mul, Complex.ofReal_natCast] at hs ⊢
  linear_combination hs

private theorem real_ray (hb : (β : ℝ≥0∞) < criticalIntensity L) (k : Space) :
    ((markRayleigh L β (θ k)).re : ℂ) = markRayleigh L β (θ k) := by
  apply Complex.conj_eq_iff_re.mp
  change conj (markRayleigh L β (Auxiliary543.freq k)) = markRayleigh L β (Auxiliary543.freq k)
  have hr : markRayleigh L β (Auxiliary543.freq (-k)) = markRayleigh L β (Auxiliary543.freq k) := ray_even hb k
  conv_rhs => rw [← hr]
  have hp : phi L β (Auxiliary543.freq (-k)) = phi L β (Auxiliary543.freq k) := by
    rw [← fourier_mark_norm hb, ← fourier_mark_norm hb]
    change volumeBiasedReal L β (fun C => ‖fourierMark (Auxiliary543.freq (-k)) C‖ ^ 2) =
      volumeBiasedReal L β (fun C => ‖fourierMark (Auxiliary543.freq k) C‖ ^ 2)
    simp only [Auxiliary543.mark_neg, Complex.norm_conj]
  rw [markRayleigh, markRayleigh, hp, volumeBiasedComplex, volumeBiasedComplex]
  simp only [map_div₀, Complex.conj_ofReal, ← integral_conj, map_mul, Auxiliary543.mark_neg, Auxiliary543.operator_neg]

private noncomputable def remainder (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (k : Space) :=
  br L β (fun A : T n => (gx L β : ℂ) * pair L (A 0) (A (Fin.rev 0))
    (fun u v : Out (pathUnion A) => ∫ ω, rh L β k u v ω + rh L β (-k) v u ω ∂μ L β)) -
    br L β (fun A : T n => ep L β k A * (rates L A : ℂ)) +
    br L β (changeDom L β k : T n → ℂ)

-- Specialize the labelled expansion of PhasedPathGeneratorPositiveTermExpansion.
private theorem error_eq (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) [NeZero n] :
    let Site := Fin 6 → ℤ
    let Shape := Finset Site
    let Tuple := Fin n → Shape
    let Test := Site → ℂ
    let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
    let one : LabelWeight := fun _ _ _ _ => 1
    let G := flowG L β
    let χ := chiReal L β
    let U := fun A : Tuple => pathUnion A
    let path := fun (w : LabelWeight)
        (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
      rootBracketComplex L β fun η => finLift fun F =>
        ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
          ((pathWeight L A.val).toReal : ℂ) *
          ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
            (w η A.val b c : ℂ) *
            ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
              (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
    let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
    let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
      markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
    let D := fun (f : Test) (U : Shape) (u v : Site) =>
      ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
    let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
    let X := fun (w : LabelWeight) (f : Test) =>
      path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
    let Y := fun (w : LabelWeight) (f : Test) =>
      path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
        (fun z => f (-z)) ∂percolationMeasure L β
    let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
      D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
        ((mergeRate L (A i) (A j)).toReal : ℂ))
    let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
      ∫ η, ∑' C : clustersOff (U A) η,
        ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
          ∑' z, ∑' y, f (y - z) *
            ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
          C.val ∂percolationMeasure L β
    let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
      X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
        Ch w (phased k) - DD w (phased k)
    E one = remainder L β n := by
  intro Site Shape Tuple Test LabelWeight one G χ U path phased r D H X Y Ch DD E
  have hp : path one = branch L β n := by
    funext f
    simp only [path, one, NNReal.coe_one, Complex.ofReal_one, one_mul, branch, br]
    refine congrArg (rootBracketComplex L β) (funext fun η => ?_)
    unfold F16.pathSum
    refine congrArg finLift (funext fun F => tsum_congr fun A => ?_)
    rw [Complex.real_smul]
    exact congrArg (_ * ·) (pair_labels L (A.val 0) (A.val (Fin.rev 0)) (f A.val))
  funext k
  have hr := res_br hL hβ (row_eq hL hβ) k n
  have hv : H one (phased k) = phasedPathDeficit L β n k := by
    simp only [H, hp]
    exact br_vol L β n k
  have hc : Ch one (phased k) = br L β (fun A : T n => ep L β k A * (rates L A : ℂ)) := by
    simp only [Ch, hp]
    exact br_chord L β n k
  have hd : DD one (phased k) = -br L β (changeDom L β k : T n → ℂ) := by
    simp only [DD, hp]
    exact br_dom hL hβ n k
  have hx : X one (phased k) = branch L β n (fun _ u v => att L β k u v) := by
    simp only [X, hp]
    rfl
  have hy : Y one (phased k) = branch L β n (fun _ u v => att L β (-k) v u) := by
    simp only [Y, hp, phased, phase_neg]
    rfl
  have he : E one k = X one (phased k) + Y one (phased k) -
      (2 * G * χ : ℝ) * r k * H one (phased k) - Ch one (phased k) - DD one (phased k) := rfl
  rw [he, hv, hc, hd, hx, hy, remainder, hr]
  simp only [G, χ, r, gx, mul_assoc, sub_neg_eq_add]

open Laplacian
private noncomputable def axis (L : ℕ) (β : ℝ≥0) (e : Fin 6) (u : ℝ) :=
  (markRayleigh L β (fun d =>
    ((Pi.single e (u / (2 * Real.pi)) : Fin 6 → ℝ) d : UnitAddCircle))).re

private theorem axis_eq (L : ℕ) (β : ℝ≥0) (e : Fin 6) (u : ℝ) :
    (markRayleigh L β (θ (u • EuclideanSpace.single e (1 : ℝ)))).re = axis L β e u := by
  unfold axis
  congr 2
  funext d
  by_cases h : d = e
  · subst d; simp [θ]
  · simp [θ, h]

private theorem lap_mul (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (ha : ∀ e, ContDiffAt ℝ 2 (axis L β e) 0)
    (hs : -(∑ e, iteratedDeriv 2 (axis L β e) 0) = xiSqReal L β * (1 + uRate L β))
    {F H : Space → ℝ} (hf : ContDiffAt ℝ 2 F 0) (hh : ContDiffAt ℝ 2 H 0)
    (he : ∀ k, F k = (markRayleigh L β (θ k)).re * H k) :
    laplacian F 0 = laplacian H 0 - xiSqReal L β * (1 + uRate L β) * H 0 := by
  rw [Auxiliary861.laplacian_eq_sum_lines F 0 hf, Auxiliary861.laplacian_eq_sum_lines H 0 hh,
    ← hs, neg_mul, sub_neg_eq_add, Finset.sum_mul, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun e _ => ?_
  let v := EuclideanSpace.single e (1 : ℝ)
  have heven : (fun t => axis L β e (-t)) = axis L β e := by
    funext t
    rw [← axis_eq, neg_smul, ray_even hb, axis_eq]
  have hd := ((ha e).differentiableAt (by norm_num)).hasDerivAt
  have hz : deriv (axis L β e) 0 = 0 := by
    have h : HasDerivAt (fun t => axis L β e (-t)) (deriv (axis L β e) 0 * -1) 0 :=
      (show HasDerivAt (axis L β e) (deriv (axis L β e) 0) (- (0 : ℝ)) by
        simpa only [neg_zero] using hd).comp 0 (hasDerivAt_id' (0 : ℝ)).neg
    rw [heven] at h
    linarith [h.unique hd]
  have h1 : axis L β e 0 = 1 := by
    rw [← axis_eq, zero_smul, show θ 0 = 0 by funext i; simp [θ],
      Auxiliary564.rayleigh hL hb (attachment_normalization hL hb).2.2.2.1, Complex.one_re]
  have hv : ContDiffAt ℝ 2 (fun t : ℝ => H (t • v)) 0 :=
    (show ContDiffAt ℝ 2 H ((0 : ℝ) • v) by simpa using hh).comp 0
      (contDiffAt_id.smul contDiffAt_const)
  simp only [zero_add, he, axis_eq]
  rw [Auxiliary861.iteratedDeriv_two_mul (ha e) hv, hz, h1]
  simp [v, add_comm]

private theorem lap_equation (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (ha : ∀ e, ContDiffAt ℝ 2 (axis L β e) 0)
    (hs : -(∑ e, iteratedDeriv 2 (axis L β e) 0) = xiSqReal L β * (1 + uRate L β))
    {D H N C E : Space → ℂ} (a b : ℝ) (hd : ContDiffAt ℝ 2 D 0) (hh : ContDiffAt ℝ 2 H 0)
    (hn : ContDiffAt ℝ 2 N 0) (hc : ContDiffAt ℝ 2 C 0) (he : ContDiffAt ℝ 2 E 0)
    (eq : ∀ k, D k = (a : ℂ) * markRayleigh L β (θ k) * H k + (b : ℂ) * N k + C k + E k) :
    (laplacian D 0).re =
      a * ((laplacian H 0).re - xiSqReal L β * (1 + uRate L β) * (H 0).re) +
      b * (laplacian N 0).re + (laplacian C 0).re + (laplacian E 0).re := by
  let R := Complex.reCLM
  have hn' : ContDiffAt ℝ 2 (b • N) 0 := contDiffAt_const.smul hn
  have hf : ContDiffAt ℝ 2 (D - E - C - b • N) 0 := ((hd.sub he).sub hc).sub hn'
  have h := lap_mul hL hb ha hs (R.contDiff.contDiffAt.comp 0 hf)
    (show ContDiffAt ℝ 2 (a • (R ∘ H)) 0 from contDiffAt_const (c := a) |>.smul (R.contDiff.contDiffAt.comp 0 hh))
  have heq : ∀ k, (R ∘ (D - E - C - b • N)) k =
      (markRayleigh L β (θ k)).re * (a • (R ∘ H)) k := by
    intro k
    simp only [Function.comp_apply, Pi.sub_apply, Pi.smul_apply, eq]
    rw [← real_ray hb k]
    simp only [
      R, Complex.reCLM_apply, Complex.sub_re, Complex.add_re, Complex.real_smul, Complex.mul_re,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, smul_eq_mul]
    ring
  specialize h heq
  rw [hf.laplacian_CLM_comp_left, InnerProductSpace.laplacian_smul a
      (R.contDiff.contDiffAt.comp 0 hh), hh.laplacian_CLM_comp_left (l := R)] at h
  simp only [Function.comp_apply, ContDiffAt.laplacian_sub (f₁ := D - E - C) ((hd.sub he).sub hc) hn',
    ContDiffAt.laplacian_sub (f₁ := D - E) (hd.sub he) hc, hd.laplacian_sub he, InnerProductSpace.laplacian_smul b hn,
    R, Complex.reCLM_apply, Complex.sub_re, Complex.smul_re, Pi.smul_apply, smul_eq_mul] at h
  linear_combination h

private theorem spatial_unit (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < (β : ℝ)) (hg : 0 < gx L β) (n : ℕ) :
    let a := (n : ℝ) + ((n : ℝ) + 1) * gRate L β + timeDeriv L (flowLambda L) β / flowLambda L β
    Auxiliary564.RateAt β (fun b => cycleUnitU L b.toNNReal (n+1) * xiSqReal L b.toNNReal)
      (gx L β * (a + 1 + uRate L β + 2)) := by
  intro a
  have hc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hχ := chiReal_pos hc
  have hX : Auxiliary564.RateAt β (chiReal L) (gx L β) := by
    unfold Auxiliary564.RateAt gx
    rw [flowG_eq_deriv L hx]
    convert (Auxiliary755.differentiableAt_chiReal hx hc).hasDerivAt using 1
    field_simp
  have hS := Auxiliary564.from_log hx hc hg (Auxiliary645.differentiableAt_flowS hx hc) (flowS_pos hL hx hc)
  have hξ : Auxiliary564.RateAt β (fun b => xiSqReal L b.toNNReal) (gx L β * uRate L β + gx L β) := by
    unfold Auxiliary564.RateAt
    apply HasDerivAt.congr_of_eventuallyEq (f := fun b => flowS L b * chiReal L b)
    · convert Auxiliary564.RateAt.mul hS hX using 1
      simp [Auxiliary564.RateAt, flowS, div_mul_cancel₀ _ hχ.ne', gx, uRate]
    filter_upwards [lt_mem_nhds hx, eventually_chiReal_pos hc] with b h h'
    simp [Real.coe_toNNReal _ h.le, flowS, div_mul_cancel₀ _ h'.ne']
  convert Auxiliary564.RateAt.mul (Auxiliary564.units hL hb hx hg n).1 hξ using 1
  unfold a gx
  ring

private theorem point (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (hx : 0 < (β : ℝ))
    (n : ℕ) [NeZero n] (hu : 0 < cycleUnitU L β (n+1)) (hz : 0 < xiSqReal L β)
    (ha : ∀ e, ContDiffAt ℝ 2 (axis L β e) 0)
    (hs : -(∑ e, iteratedDeriv 2 (axis L β e) 0) = xiSqReal L β * (1 + uRate L β))
    (hh : ContDiff ℝ 2 (phasedPathDeficit L β n))
    (hn : ContDiff ℝ 2 (phasedPathDeficit L β (n+1)))
    (hd : ∀ k, HasDerivWithinAt (fun b : ℝ => phasedPathDeficit L b.toNNReal n k)
      (((2 * gx L β : ℝ) : ℂ) * markRayleigh L β (θ k) * phasedPathDeficit L β n k +
        ((n : ℂ) + 2) * phasedPathDeficit L β (n + 1) k + phasedCycleSum L β (n + 2) 1 k +
        br L β (fun A : T n => (gx L β : ℂ) * pair L (A 0) (A (Fin.rev 0))
          (fun u v : Out (pathUnion A) => ∫ ω, rh L β k u v ω + rh L β (-k) v u ω ∂μ L β)) -
        br L β (fun A : T n => ep L β k A * (rates L A : ℂ)) +
        br L β (changeDom L β k : T n → ℂ)) (Ici 0) (β : ℝ))
    (bound : ℝ) (he : ContDiffAt ℝ 2 (remainder L β n) 0)
    (he' : ‖laplacian (remainder L β n) 0‖ /
      (gx L β * cycleUnitU L β (n+1) * corrLength L β ^ 2) ≤ bound) :
    let a := (n : ℝ) + ((n : ℝ) + 1) * gRate L β +
      timeDeriv L (flowLambda L) β / flowLambda L β
    let h (b : ℝ) (r : ℕ) [NeZero r] := normalizedPathDeficit L b.toNNReal r
    let hξ (b : ℝ) (r : ℕ) [NeZero r] := spatialPathDeficitCoeff L b.toNNReal r
    let u := uRate L β
    let eξ := timeDeriv L (fun b => hξ b n) β + (a + 1 + u) * hξ β n -
      (((n : ℝ) + 2) * hξ β (n + 1) + spatialCycleCoeff L β (n + 2) 1 +
        2 * (1 + u) * h β n)
    DifferentiableAt ℝ (fun b => hξ b n) (β : ℝ) ∧
    ContDiffAt ℝ 2 (phasedCycleSum L β (n + 2) 1) 0 ∧
    |eξ| ≤ bound := by
  intro a h hξ u eξ
  obtain ⟨hcy,D,hD,hD',hl⟩ := mixed_path hL hb hx n
  have heq := lap_equation hL hb ha hs (2 * gx L β) ((n : ℝ) + 2)
    hD.contDiffAt hh.contDiffAt hn.contDiffAt hcy.contDiffAt he (fun k => by
      rw [(hD' k).unique ((hd k).hasDerivAt (Ici_mem_nhds hx)), remainder,
        Complex.ofReal_add, Complex.ofReal_natCast, Complex.ofReal_ofNat]
      abel)
  have hc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hG := Auxiliary243.flowG_pos hL hb
  have hχ := chiReal_pos hc
  have hg : 0 < gx L β := mul_pos hG hχ
  have hp : 0 < cycleUnitU L (β : ℝ).toNNReal (n+1) * xiSqReal L (β : ℝ).toNNReal := by
    simpa using mul_pos hu hz
  obtain ⟨diff, de⟩ := Auxiliary564.divide hx hc hg (spatial_unit hL hb hx hg n) hp hl.neg
  refine ⟨diff,hcy.contDiffAt,?_⟩
  have heξ : eξ = -(laplacian (remainder L β n) 0).re /
      (gx L β * cycleUnitU L β (n+1) * xiSqReal L β) := by
    unfold eξ hξ h spatialPathDeficitCoeff spatialCycleCoeff normalizedPathDeficit a u
    simp only [Pi.neg_apply] at de
    rw [de, heq]
    simp only [Real.toNNReal_coe, cycleUnitU_succ L β (n+1), gx, pathDeficit]
    field_simp
    ring
  rw [heξ, abs_div, abs_neg, abs_of_pos (mul_pos (mul_pos hg hu) hz)]
  rw [corrLength_sq] at he'
  exact (div_le_div_of_nonneg_right (Complex.abs_re_le_norm _) (mul_pos (mul_pos hg hu) hz).le).trans he'

private theorem lower {I : Type} [Fintype I] (v : I → ℝ) (hv : ∀ i, 0 < v i) :
    ∃ m > (0 : ℝ), ∀ i, m ≤ v i := by
  suffices h : ∀ s : Finset I, ∃ m > (0 : ℝ), ∀ i ∈ s, m ≤ v i by
    obtain ⟨m,hm,h⟩ := h Finset.univ
    exact ⟨m,hm,fun i => h i (Finset.mem_univ _)⟩
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_pos,by simp⟩
  | @insert i s _ ih =>
    obtain ⟨m,hm,h⟩ := ih
    refine ⟨min (v i) m, lt_min (hv i) hm, fun j hj => ?_⟩
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_left _ _
    exact (min_le_right _ _).trans (h j hj)

end Auxiliary565
open Auxiliary565

theorem normalized_spatial_path_deficit_equation_of_inputs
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
    (h_path_deficit_families_nonneg_and_reflection : ∀
    (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (n : ℕ) (_inst : NeZero n),
    let mass (d : Fin 6 → ℤ) := rootBracket L β fun ω K =>
      ∑' A : {A : Fin n → Finset (Fin 6 → ℤ) //
          (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples n ω K},
        pathWeight L A.val *
          ∑' u : Fin 6 → ℤ, ∑' v : Fin 6 → ℤ, ∑' z : Fin 6 → ℤ,
            ENNReal.ofReal (attachWeight L (A.val 0) u * attachWeight L (A.val (Fin.rev 0)) v *
              vertexDeficit L β (pathUnion A.val) u z v (z + d))
    (∑' d, mass d * ENNReal.ofReal (1 + ‖latticeEuclid d‖ ^ 2)) < ⊤ ∧
    (∀ d e, mass (Function.update d e (-d e)) = mass d) ∧
    (∀ k, phasedPathDeficit L β n k = ∑' d, (mass d).toReal * F16.latticePhase k d) ∧
    ContDiff ℝ 2 (phasedPathDeficit L β n) ∧
    0 ≤ pathDeficit L β n ∧ 0 ≤ secondMomentPathDeficit L β n ∧
    (∀ i, 0 ≤ markedPathDeficit L β n i) ∧
    (0 < β → 0 < cycleUnitU L β (n + 1) ∧ 0 < zetaReal L β ∧ 0 < xiSqReal L β ∧
      0 ≤ normalizedPathDeficit L β n ∧ 0 ≤ normalizedSecondMomentPathDeficit L β n ∧
      0 ≤ spatialPathDeficitCoeff L β n ∧ ∀ i, 0 ≤ normalizedMarkedPathDeficit L β n i))
    (h_normalized_scalar_path_deficit_equations : ∀ (nMax : ℕ) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
          |eH| + |eK| + |eA| ≤ C * flowLambda L β ^ c)
    (h_phased_path_remainder_spatial_bounds : ∀ (n : ℕ) (_inst : NeZero n) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀)
    (_hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ j : ℕ, 1 ≤ j → ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let Site := Fin 6 → ℤ
        let Shape := Finset Site
        let Tuple := Fin n → Shape
        let Test := Site → ℂ
        let LabelWeight := (Bond → Bool) → Tuple → Site → Site → ℝ≥0
        let one : LabelWeight := fun _ _ _ _ => 1
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let lam := flowLambda L β
        let U := fun A : Tuple => pathUnion A
        let path := fun (w : LabelWeight)
            (f : (A : Tuple) → {u : Site // u ∉ U A} → {v : Site // v ∉ U A} → ℂ) =>
          rootBracketComplex L β fun η => finLift fun F =>
            ∑' A : {A : Tuple // (fun i => (A i : Set Site)) ∈ cycleTuples n η F},
              ((pathWeight L A.val).toReal : ℂ) *
              ∑ b ∈ A.val 0, ∑ c ∈ A.val (Fin.rev 0),
                (w η A.val b c : ℂ) *
                ∑' u : {u : Site // u ∉ U A.val}, ∑' v : {v : Site // v ∉ U A.val},
                  (interaction L (u.val - b) : ℂ) * (interaction L (v.val - c) : ℂ) * f A.val u v
        let phased := fun (k : EuclideanSpace ℝ (Fin 6)) => F16.latticePhase k
        let r := fun (k : EuclideanSpace ℝ (Fin 6)) =>
          markRayleigh L β (fun i => ((k i / (2 * Real.pi) : ℝ) : UnitAddCircle))
        let D := fun (f : Test) (U : Shape) (u v : Site) =>
          ∑' z, ∑' y, f (y - z) * (vertexDeficit L β U u z v y : ℂ)
        let H := fun (w : LabelWeight) (f : Test) => path w fun A u v => D f (U A) u v
        let X := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η u v f ∂percolationMeasure L β
        let Y := fun (w : LabelWeight) (f : Test) =>
          path w fun A u v => ∫ η, labelledRootAttachment L β (U A) η v u
            (fun z => f (-z)) ∂percolationMeasure L β
        let Ch := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          D f (U A) u v * (∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j => i < j),
            ((mergeRate L (A i) (A j)).toReal : ℂ))
        let DD := fun (w : LabelWeight) (f : Test) => path w fun A u v =>
          ∫ η, ∑' C : clustersOff (U A) η,
            ((mergeRate L (U A) C.val).toReal : ℂ) * finLift (fun B =>
              ∑' z, ∑' y, f (y - z) *
                ((vertexDeficit L β (U A) u z v y - vertexDeficit L β (U A ∪ B) u z v y : ℝ) : ℂ))
              C.val ∂percolationMeasure L β
        let E := fun (w : LabelWeight) (k : EuclideanSpace ℝ (Fin 6)) =>
          X w (phased k) + Y w (phased k) - (2 * G * χ : ℝ) * r k * H w (phased k) -
            Ch w (phased k) - DD w (phased k)
        let line := fun (k : EuclideanSpace ℝ (Fin 6)) (e : Fin 6) (z : ℝ) =>
          k + z • EuclideanSpace.single e (1 : ℝ)
        ∀ w : LabelWeight, (∀ η A b c, w η A b c ≤ 1) →
          (∀ A b c, Measurable (fun η => w η A b c)) → (n ≠ 1 → w = one) →
          ContDiffAt ℝ 2 (E w) 0 ∧
          ‖Laplacian.laplacian (E w) 0‖ / (G * χ * cycleUnitU L β (n + 1) * ξ ^ 2) ≤ C * lam ^ c ∧
          ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
            ContDiffAt ℝ (2 * j : ℕ) (E w) k ∧
            ∀ e : Fin 6, ‖iteratedDeriv (2 * j) (fun z => E w (line k e z)) 0‖ ≤
              C * G * χ * cycleUnitU L β (n + 1) * ξ ^ (2 * j) * lam ^ (-(2 : ℤ)))
    (h_cycle_rayleigh_rate_curvature : ∀
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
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
        let hξ (b : ℝ) (r : ℕ) [NeZero r] := spatialPathDeficitCoeff L b.toNNReal r
        let u := uRate L β
        let eξ := timeDeriv L (fun b => hξ b n) β + (a + 1 + u) * hξ β n -
          (((n : ℝ) + 2) * hξ β (n + 1) + spatialCycleCoeff L β (n + 2) 1 +
            2 * (1 + u) * h β n)
        DifferentiableAt ℝ (fun b => hξ b n) (β : ℝ) ∧
        ContDiffAt ℝ 2 (phasedCycleSum L β (n + 2) 1) 0 ∧
        |eξ| ≤ C * flowLambda L β ^ c := by
  -- The direct mixed derivative argument already provides the differentiability
  -- needed here, so the scalar estimates are redundant.
  have _scalar := h_normalized_scalar_path_deficit_equations
  let I := ↥(Finset.Icc 1 nMax)
  have hi (i : I) : NeZero i.val := ⟨Nat.ne_of_gt (Finset.mem_Icc.mp i.property).1⟩
  choose c hc hr using fun i : I =>
    h_phased_path_remainder_spatial_bounds i.val (hi i) Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨c',hc',hcc⟩ := lower c hc
  refine ⟨c',hc',fun M => ?_⟩
  choose τ hτ ht using fun i => hr i M
  obtain ⟨τ',hτ',htt⟩ := lower τ hτ
  refine ⟨τ',hτ',?_⟩
  intro τe hτe hτe' Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  choose C hC hw using fun i => ht i τe hτe (hτe'.trans (htt i))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst 1 le_rfl
  choose L₀ h₀ using hw
  obtain ⟨C',hC'⟩ := (Set.finite_range C).bddAbove
  obtain ⟨N,hN⟩ := (Set.finite_range L₀).bddAbove
  obtain ⟨A,hA⟩ := h_cycle_rayleigh_rate_curvature δ M c₀ K K' hc₀ hc₀₁
  refine ⟨max 1 C',lt_of_lt_of_le one_pos (le_max_left _ _),
    max (max 1 ⌈c₀⁻¹⌉₊) (max N A),?_⟩
  intro L hL' T H β hb hs hT n inst hn
  obtain ⟨ha,hb'⟩ := max_le_iff.mp hL'
  obtain ⟨hL,hLc⟩ := max_le_iff.mp ha
  obtain ⟨hNL,hAL⟩ := max_le_iff.mp hb'
  let i : I := ⟨n,Finset.mem_Icc.mpr ⟨NeZero.pos n,hn⟩⟩
  have hx : 0 < (β : ℝ) := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
    (Auxiliary269.lambda_le_of_stopped hL H.1 hb hs hT).1
  have hLam := Auxiliary242.lambda_le_one hL hLc H.1 hb hs hT
  have hax := (hA L hAL T H.1 β hb hs hT).2
  have hf (r : ℕ) [NeZero r] :=
    (h_path_deficit_families_nonneg_and_reflection L hL β hb r inferInstance).2.2.2
  have hp := (hf n).2.2.2.2 (by exact_mod_cast hx)
  have hw' := h₀ i L ((hN (Set.mem_range_self i)).trans hNL) T H β hb hs hT
    (fun _ _ _ _ => 1) (fun _ _ _ _ => le_rfl) (fun _ _ _ => measurable_const) (fun _ => rfl)
  have he := error_eq hL hb n
  refine point hL hb hx n hp.1 hp.2.2.1 hax.1 hax.2 (hf n).1 (hf (n+1)).1
    (fun k => ((h_exact_positive_deficit_path_hierarchy L hL β hb n inst).1 k).2.2.2) _ ?_ ?_
  · rw [← he]
    exact hw'.1
  rw [← he]
  refine hw'.2.1.trans (mul_le_mul ((hC' (Set.mem_range_self i)).trans (le_max_right _ _))
    (Real.rpow_le_rpow_of_exponent_ge hLam.1 hLam.2 (hcc i))
    (Real.rpow_nonneg hLam.1.le _) (le_trans zero_le_one (le_max_left _ _)))

end Z6
