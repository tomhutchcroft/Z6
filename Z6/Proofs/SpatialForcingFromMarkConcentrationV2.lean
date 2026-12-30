module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.SquareDiagram
import Z6.Assembly.SpatialMassFirstDerivative
import Z6.Evolution.DeficitPositivity
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.ThreeMarkSpatialTailAndUniformContinuityAtZeroAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Spatial.AttachmentSquareCurvatureAux

/-!
# Spatial forcing from mark concentration

The spatial mass formula supplies both integrable terms in the centering correction. The curvature
identity then reduces the estimate to interpolation and active variance.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1340

open Auxiliary105

private theorem shifted_second_lt_top {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) (x : Site) :
    (∑' z, ENNReal.ofReal (‖latticeEuclid z - clusterCentre A‖ ^ 2) *
      twoPointOff L β A x z) < ⊤ := by
  let b := ‖clusterCentre A - latticeEuclid x‖ ^ 2
  let q (z : Site) := ENNReal.ofReal (‖latticeEuclid z‖ ^ 2)
  have hd (z : Site) : ENNReal.ofReal (‖latticeEuclid z - clusterCentre A‖ ^ 2) ≤
      2 * (q (z - x) + ENNReal.ofReal b) := by
    have he : latticeEuclid z - clusterCentre A =
        latticeEuclid (z - x) - (clusterCentre A - latticeEuclid x) := by
      rw [lattice_sub]
      abel
    rw [he]
    refine (ENNReal.ofReal_le_ofReal (sub_norm_sq_le _ _)).trans_eq ?_
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (sq_nonneg _) (sq_nonneg _)]
    norm_num [q, b]
  have ht (z : Site) : twoPointOff L β A x z ≤ twoPoint L β (z - x) := by
    rw [← Auxiliary214.measure_mem_cluster]
    exact measure_mono fun ω h => Auxiliary214.clusterOff_subset A ω x h
  refine (tsum_le_tsum fun z => mul_le_mul' (hd z) (ht z)).trans_lt ?_
  refine ((Equiv.subRight x).tsum_eq (fun u =>
    2 * (q u + ENNReal.ofReal b) * twoPoint L β u)).trans_lt ?_
  simp_rw [mul_assoc, add_mul, ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left,
    tsum_twoPoint]
  have hq : (∑' z, q z * twoPoint L β z) < ⊤ :=
    (Auxiliary853.spatialSecondMoment_eq_tsum L β).symm.trans_lt (spatialSecondMoment_lt_top hβ)
  exact ENNReal.mul_lt_top (by norm_num)
    (ENNReal.add_lt_top.mpr ⟨hq, ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      (susceptibility_lt_top hβ)⟩)

private theorem second_lt_top {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site) :
    attachSecondMoment L β A < ⊤ := by
  unfold attachSecondMoment attachMeasure
  simp_rw [← ENNReal.tsum_mul_left]
  rw [tsum_comm, tsum_eq_sum (s := Auxiliary47.attachCandidatesOff L A)
    (fun x hx => by simp [Auxiliary47.attachWeight_zero_of_notMem_off L A x hx])]
  refine ENNReal.sum_lt_top.mpr fun x _ => ?_
  simp_rw [mul_left_comm _ (ENNReal.ofReal (attachWeight L A x)), ENNReal.tsum_mul_left]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (shifted_second_lt_top hβ A x)

private theorem first_moment {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site)
    (hT : attachSecondMoment L β A ≠ ⊤) :
    Summable (fun z => (attachMeasure L β A z).toReal • (latticeEuclid z - clusterCentre A)) ∧
    ‖attachFirstMoment L β A‖ ^ 2 ≤
      (attachMoment L β A 1).toReal * (attachSecondMoment L β A).toReal := by
  let s (z : Site) := (attachMeasure L β A z).toReal
  let x (z : Site) := latticeEuclid z - clusterCentre A
  have hS : (∑' z, attachMeasure L β A z) ≠ ⊤ := by
    rw [tsum_attachMeasure]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (susceptibility_lt_top hβ).ne) (Auxiliary49.attachMoment_one_le hL β A)
  have hs : Summable s := ENNReal.summable_toReal hS
  have hst : (∑' z, s z) = (attachMoment L β A 1).toReal := by
    dsimp only [s]
    rw [← ENNReal.tsum_toReal_eq (attachMeasure_ne_top hL hβ A), tsum_attachMeasure]
  have hts (z : Site) :
      (ENNReal.ofReal (‖x z‖ ^ 2) * attachMeasure L β A z).toReal = s z * ‖x z‖ ^ 2 := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), mul_comm]
  have hl := ENNReal.summable_toReal hT
  change Summable (fun z => (ENNReal.ofReal (‖x z‖ ^ 2) * attachMeasure L β A z).toReal) at hl
  simp only [hts] at hl
  have hv : (∑' z, s z * ‖x z‖ ^ 2) = (attachSecondMoment L β A).toReal := by
    simp_rw [← hts]
    exact (ENNReal.tsum_toReal_eq fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (attachMeasure_ne_top hL hβ A _)).symm
  have hn (z : Site) : 0 ≤ s z := ENNReal.toReal_nonneg
  have hi : Summable fun z => s z * ‖x z‖ := by
    apply (hs.add hl).of_nonneg_of_le (fun z => mul_nonneg (hn z) (norm_nonneg _))
    intro z
    change s z * ‖x z‖ ≤ s z + s z * ‖x z‖ ^ 2
    simpa only [mul_add, mul_one] using
      mul_le_mul_of_nonneg_left (show ‖x z‖ ≤ 1 + ‖x z‖ ^ 2 by
        nlinarith only [sq_nonneg (‖x z‖ - 1)]) (hn z)
  have hk : (∑' z, s z * ‖x z‖)^2 ≤
      (∑' z, s z) * (∑' z, s z * ‖x z‖ ^ 2) := by
    have hs' : Tendsto (fun t : Finset Site => ∑ z ∈ t, s z) atTop (𝓝 (∑' z, s z)) := hs.hasSum
    have hl' : Tendsto (fun t : Finset Site => ∑ z ∈ t, s z * ‖x z‖ ^ 2) atTop
        (𝓝 (∑' z, s z * ‖x z‖ ^ 2)) := hl.hasSum
    apply le_of_tendsto_of_tendsto (hi.hasSum.pow 2) (hs'.mul hl')
    exact Eventually.of_forall fun t => Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul t
      (f := s) (g := fun z => s z * ‖x z‖ ^ 2)
      (fun z _ => hn z) (fun z _ => mul_nonneg (hn z) (sq_nonneg _))
      (fun z _ => le_of_eq (by ring))
  rw [hst, hv] at hk
  have hn' (z : Site) : ‖s z • x z‖ = s z * ‖x z‖ := by
    rw [norm_smul, Real.norm_of_nonneg (hn z)]
  have hsn : Summable fun z => ‖s z • x z‖ := by simpa only [hn'] using hi
  refine ⟨hsn.of_norm, le_trans (pow_le_pow_left₀ (norm_nonneg _) ?_ 2) hk⟩
  change ‖∑' z, s z • x z‖ ≤ _
  exact (norm_tsum_le_tsum_norm hsn).trans_eq (tsum_congr hn')

private theorem integrable_bracket {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (f : Finset Site → ℝ≥0∞)
    (hf : clusterAverage L β (finLift f) < ⊤) :
    Integrable (fun ω => finLift (fun A => (f A).toReal) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) := by
  let F := fun C : Set Site => finLift f C / (C.encard : ℝ≥0∞)
  have hm := aemeasurable_comp_cluster' hβ F
  have he (ω : Bond → Bool) : (F (cluster ω 0)).toReal =
      finLift (fun A => (f A).toReal) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal := by
    simp only [F, ENNReal.toReal_div, finLift]
    split_ifs <;> simp
  simpa only [he] using integrable_toReal_of_lintegral_ne_top hm hf.ne

private theorem centered_integrable {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (c : ℝ) :
    Integrable (fun ω => finLift (fun A =>
        ((attachMoment L β A 1).toReal - c * A.card) *
          ((attachSecondMoment L β A).toReal - c * clusterInertia A) -
          ‖attachFirstMoment L β A‖ ^ 2) (cluster ω 0) /
        ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) := by
  let S := fun A => attachMoment L β A 1
  let T := attachSecondMoment L β
  let I := clusterInertia
  let Q := fun A => (S A).toReal * (T A).toReal - ‖attachFirstMoment L β A‖ ^ 2
  let B := fun A => ENNReal.ofReal (I A) * S A + (A.card : ℝ≥0∞) * T A
  let H := fun A : Finset Site => (A.card : ℝ≥0∞) * ENNReal.ofReal (I A)
  let μ := percolationMeasure L β
  let g (f : Finset Site → ℝ) (ω : Bond → Bool) :=
    finLift f (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal
  obtain ⟨hsH, hsB, _⟩ := spatial_mass_first_derivative hL hβ
  have hH : clusterAverage L β (finLift H) < ⊤ := by
    have hf := spatialSecondMoment_lt_top hβ
    rw [hsH] at hf
    exact (le_mul_of_one_le_left' (by norm_num : (1 : ℝ≥0∞) ≤ 2)).trans_lt hf
  have hb : Integrable (g fun A => (B A).toReal) μ := integrable_bracket hβ B hsB
  have hh : Integrable (g fun A => (H A).toReal) μ := integrable_bracket hβ H hH
  have hS (A : Finset Site) : S A ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (susceptibility_lt_top hβ).ne) (Auxiliary49.attachMoment_one_le hL β A)
  have hI (A : Finset Site) : 0 ≤ I A := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hB (A : Finset Site) : (B A).toReal =
      I A * (S A).toReal + A.card * (T A).toReal := by
    unfold B
    rw [ENNReal.toReal_add
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hS A))
      (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (second_lt_top hβ A).ne)]
    simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (hI A), ENNReal.toReal_natCast, T]
  have hQ : Integrable (g Q) μ := by
    refine (hb.const_mul (susceptibility L β).toReal).mono'
      ((((Auxiliary52.meas_finLift Q).comp (Bridge.measurable_cluster 0)).aemeasurable.div
        (measurable_encard_cluster.ennreal_toReal.aemeasurable)).aestronglyMeasurable) ?_
    refine Eventually.of_forall fun ω => ?_
    simp only [g, finLift]
    split_ifs with hf
    · let A := hf.toFinset
      have hq : 0 ≤ Q A := sub_nonneg.mpr (first_moment hL hβ A (second_lt_top hβ A).ne).2
      rw [Real.norm_of_nonneg (div_nonneg hq ENNReal.toReal_nonneg), ← mul_div_assoc]
      refine div_le_div_of_nonneg_right ?_ ENNReal.toReal_nonneg
      have hle := ENNReal.toReal_mono
        (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _) (susceptibility_lt_top hβ).ne)
        (Auxiliary49.attachMoment_one_le hL β A)
      rw [ENNReal.toReal_mul, ENNReal.toReal_natCast, mul_comm] at hle
      calc
        Q A ≤ (S A).toReal * (T A).toReal := sub_le_self _ (sq_nonneg _)
        _ ≤ ((susceptibility L β).toReal * A.card) * (T A).toReal :=
          mul_le_mul_of_nonneg_right hle ENNReal.toReal_nonneg
        _ ≤ (susceptibility L β).toReal * (B A).toReal := by
          rw [mul_assoc, hB]
          exact mul_le_mul_of_nonneg_left
            (le_add_of_nonneg_left (mul_nonneg (hI A) ENNReal.toReal_nonneg)) ENNReal.toReal_nonneg
    · simp
  refine ((hQ.sub (hb.const_mul c)).add (hh.const_mul (c ^ 2))).congr ?_
  refine Eventually.of_forall fun ω => ?_
  simp only [g, finLift, Pi.add_apply, Pi.sub_apply]
  split_ifs with hf
  · rw [hB]
    simp only [H, Q, ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (hI _)]
    dsimp only [S, T, I]
    ring
  · simp

private theorem forcing_estimate {d η X G χ ξ lam D E ca c : ℝ}
    (hcurv : -6 * d = η + 4 * X / (2 * G ^ 2 * χ ^ 3 * ξ))
    (hd : |d| ≤ D * lam ^ (1 + ca / 2)) (hη : η ≤ E * lam ^ (1 + ca))
    (hη0 : 0 ≤ η) (hl : 0 < lam) (hl1 : lam ≤ 1) (hD : 0 < D) (hE : 0 < E)
    (hc : c ≤ ca / 2) (hca : 0 ≤ ca) :
    |X / (G ^ 2 * χ ^ 3 * ξ)| ≤ (3 * D + E / 2) * lam ^ (1 + c) := by
  have he : -6 * d = η + 2 * (X / (G ^ 2 * χ ^ 3 * ξ)) := by
    rw [hcurv]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring
  have hD' : |d| ≤ D * lam ^ (1 + c) :=
    hd.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hl hl1 (by linarith only [hc])) hD.le)
  have hE' : η ≤ E * lam ^ (1 + c) :=
    hη.trans (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hl hl1 (by linarith only [hc, hca])) hE.le)
  obtain ⟨hlo, hhi⟩ := abs_le.mp hD'
  rw [abs_le]
  constructor <;> linarith only [he, hlo, hhi, hE', hη0]

end Auxiliary1340

open Auxiliary1340

/-- C is the same displayed witness as in the main concentration bound. The finite spatial moment is
supplied by the stopped history. -/
theorem spatial_forcing_from_mark_concentration_of_inputs_v2
    (h_curvature_identity : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ0 : 0 < β)
      (_hβ : (β : ℝ≥0∞) < criticalIntensity L),
      -6 * iteratedDeriv 2 (markProfileF L β) 0 =
        (eta1 L β).toReal +
          4 * clusterAverageReal L β (finLift fun A =>
              ((attachMoment L β A 1).toReal - flowG L β * chiReal L β * A.card) *
                  ((attachSecondMoment L β A).toReal -
                    flowG L β * chiReal L β * clusterInertia A) -
                ‖attachFirstMoment L β A‖ ^ 2) /
            (2 * flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β))
    (h_axis_mark_profile_curvature_interpolation_bound :
      ∀ (j : ℕ) (_hj : Even j) (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1)
    (_hδ : δ ≤ 1e-8) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
    4 * (1 + ca + (2 / 7 + 8 * δ)) / ca < (j : ℝ) →
    ∃ C > (0 : ℝ), ∃ Cj > (0 : ℝ), ∃ L₀ : ℕ,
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
          let F := markProfileF L β
          let U := Set.Icc (-1 : ℝ) 1
          let supF := ⨆ w : U, |F w|
          let supDeriv := ⨆ w : U, |iteratedDeriv j F w|
          let interp := Cj * supF ^ (1 - 2 / (j : ℝ)) * flowG L β ^ (-(2 / (j : ℝ))) + Cj * supF
          ContDiffOn ℝ j F U ∧ supF ≤ C * lam ^ (1 + ca) ∧
          supDeriv ≤ Cj * (flowG L β)⁻¹ ∧
          |iteratedDeriv 2 F 0| ≤ interp ∧ interp ≤ C * lam ^ (1 + ca / 2))
    (h_integrated_active_variance_bound :
      ∀ (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
            ENNReal.ofReal (C * lam ^ (1 + ca)))
    (Cb CopAbs : ℝ) (δ M c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        EntryStrictVariance Ce L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let c : ℝ := ((1 / 250 : ℝ) / 8) / 32
          let f := finLift (fun A =>
            ((attachMoment L β A 1).toReal - G * χ * A.card) *
              ((attachSecondMoment L β A).toReal - G * χ * clusterInertia A) -
              ‖attachFirstMoment L β A‖ ^ 2)
          (∀ A : Finset Site, attachSecondMoment L β A < ⊤ ∧
            Summable (fun z => (attachMeasure L β A z).toReal • (latticeEuclid z - clusterCentre A))) ∧
          Integrable (fun ω => f (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
            (percolationMeasure L β) ∧
          |clusterAverageReal L β f / (G ^ 2 * χ ^ 3 * xiSqReal L β)| ≤ C * lam ^ (1 + c) := by
  let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
  obtain ⟨n, hn⟩ := exists_nat_gt (4 * (1 + ca + (2 / 7 + 8 * δ)) / ca)
  have hj : 4 * (1 + ca + (2 / 7 + 8 * δ)) / ca < ((n + n : ℕ) : ℝ) := by
    rw [Nat.cast_add]
    exact hn.trans_le (le_add_of_nonneg_right (Nat.cast_nonneg _))
  obtain ⟨τa, hτa, hax⟩ :=
    h_axis_mark_profile_curvature_interpolation_bound (n + n) ⟨n, rfl⟩ Cb CopAbs
      δ M c₀ Ce K K' hc₀ hc₀₁ hδ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τv, hτv, hvar⟩ :=
    h_integrated_active_variance_bound Cb CopAbs δ M c₀ Ce K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τa τv, lt_min hτa hτv, ?_⟩
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨D, hD, _, _, Ld, hdiff⟩ :=
    hax τe hτe (hτle.trans (min_le_left _ _)) Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hj
  obtain ⟨_, _, E, hE, Le, hvar'⟩ :=
    hvar τe hτe (hτle.trans (min_le_right _ _)) Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  refine ⟨3 * D + E / 2, by positivity, max (max 1 ⌈c₀⁻¹⌉₊) (max Ld Le), ?_⟩
  intro L hL T H hstrict β hβ hs hT
  obtain ⟨h₁, h₂⟩ := max_le_iff.mp hL
  obtain ⟨hL1, hLc⟩ := max_le_iff.mp h₁
  obtain ⟨hLd, hLe⟩ := max_le_iff.mp h₂
  have hβ0 : 0 < β := by
    have hb := (Auxiliary269.lambda_le_of_stopped hL1 H.1 hβ hs hT).1
    exact NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2) hb)
  obtain ⟨hl, hl1⟩ := Auxiliary242.lambda_le_one hL1 hLc H.1 hβ hs hT
  have hd := (hdiff L hLd T H hstrict β hβ hs hT).2.2.2
  have hη : eta1 L β ≤ ENNReal.ofReal (E * flowLambda L β ^ (1 + ca)) :=
    le_trans le_self_add (hvar' L hLe T H hstrict β hβ hs hT).2.2
  have hη' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hη
  rw [ENNReal.toReal_ofReal (by positivity)] at hη'
  refine ⟨fun A => ?_, centered_integrable hL1 hβ _, ?_⟩
  · have ht := second_lt_top hβ A
    exact ⟨ht, (first_moment hL1 hβ A ht.ne).1⟩
  · exact forcing_estimate (h_curvature_identity L hL1 β hβ0 hβ)
      (hd.1.trans hd.2) hη' ENNReal.toReal_nonneg hl hl1 hD hE
      (by norm_num) (by norm_num)

end Z6
