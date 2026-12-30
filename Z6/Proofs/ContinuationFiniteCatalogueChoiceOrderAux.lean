module

public import Mathlib
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.EntryStanding
import all Z6.Common.SeededScore
import Z6.Common.SeededGeneratorOffset
import all Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Common.SeededScoreAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.TwoContactRerootingWithInverseCollapsedVolumeAux2
import all Z6.Evolution.StoppedFutureVolumeMarks
import all Z6.Foundations.ClusterConditioning
import Z6.Assembly.ExplorationScore
import all Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Assembly.AttachmentNormalization
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Assembly.TwoPointDerivPivotal
import Z6.Evolution.SwitchingLemma
import Z6.Proofs.GhostPivotalFactorialRecursion
import Z6.Proofs.GhostHittingScoreDerivativeBound
import Z6.Proofs.GhostPivotalFactorialBound
import Z6.Proofs.PivotalTruncatedExponentialBound
import Z6.Proofs.PivotalVolumeMomentBound
import Z6.Proofs.ClockConstantBLastUnitImprovementAux
import Z6.Proofs.ClockTransportIntegralsContDiffNearZero
import Z6.Proofs.ClockFilteredIntegratedTransportIdentityAux
import all Z6.Proofs.StoppedSpatialClockExactForcing
import all Z6.Proofs.RankOnePathDeficitLossIdentities
import all Z6.Proofs.ClockScalarForcingExpansions
import all Z6.Proofs.ClockGeometricFilterBinomialMass
import all Z6.Evolution.DeficitPositivity
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.StoppedNormalizedVolumeMoments
import Z6.Evolution.StoppedVolumeMomentFinalInduction
import Z6.Assembly.DeficitPositivity
import Z6.Assembly.MomentGenerator
import Z6.Evolution.NormalizedVolumeMomentEvolution
import Z6.Assembly.GForcingIdentity
import Z6.Assembly.LambdaFlow
import Z6.Assembly.ChiBijection
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Evolution.StoppedHistoryComparisons
import Z6.Evolution.StoppedHistoryAvailability
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.StoppedScalarRatios
import Z6.Evolution.StoppedScaleWindow
import Z6.Evolution.StoppedPositiveLossBounds
import Z6.Evolution.StoppedRangeSmallness
public import Z6.Evolution.StoppedRefinedPairVolumeMomentBound
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.PhiBounds
import Z6.Assembly.SpatialMassIdentities
import Z6.Assembly.BoxTruncation
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.UniformIntegrability
import Z6.Evolution.Generator
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumeSemigroupMean
import Z6.Evolution.FutureVolumeSprinkling
public import Z6.Evolution.FutureVolumeErrorNorms
import Z6.Evolution.FutureVolumeTransport
import Z6.Evolution.FutureFourierMarkTransport
import Z6.Evolution.FutureSeedVolumeMomentBound
import Z6.Evolution.FutureSeedMomentRemainderPairs
import Z6.Evolution.StoppedTreeNormalizedVolumeBound
import Z6.Evolution.FutureWiredSeedTupleDomination
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.FutureSeedPairMassError
import Z6.Evolution.FutureWiredSeedPairComparison
import Z6.Evolution.FutureVolumePairMomentUpper
public import Z6.Evolution.StoppedPairVolumeMomentBounds
import Z6.Evolution.StoppedCrudeVolumeMomentInduction
import Z6.Evolution.StoppedLowNormalizedVolumeMoments
import Z6.Evolution.MarkedAttachmentMeans
import Z6.Proofs.PhiTimeDerivativeRayleigh
import Z6.Proofs.SigmaTransformEqRayleigh
import Z6.Proofs.SpatialMomentFlow
import Z6.Foundations.SmallFrequency
import Z6.Spatial.SpatialMomentsExitClosure
import Z6.Spatial.SpatialMomentsPureDelayed
import Z6.Spatial.SeedMomentLogConvexity
import Z6.Spatial.SpatialMomentsBadEventMixed
import Z6.Spatial.SpatialMomentsStoppingSetup
import Z6.Spatial.SpatialReroot
import Z6.Spatial.SpatialPurePairBound
import Z6.Spatial.SpatialMomentsBadEventProb
import all Z6.Spatial.SpatialSeedBound
import Z6.Spatial.CrudeSpatialMomentBound
import Z6.Spatial.CrudeSpatialWindowTransport
import Z6.Spatial.CrudeSpatialGronwallClosure
public import Z6.Spatial.CrudeSpatialSigmaRecursion
import Z6.Spatial.SpatialOneEndPairBound
import Z6.Spatial.SpatialMixedPairBound
import Z6.Spatial.RangeLeCorrlengthHistory
import Z6.Spatial.ConditionalSecondConcentration
import Z6.Spatial.ConditionalSecondInterpolation
import Z6.Spatial.ConditionalSecondHighDerivative
import Z6.Spatial.ConditionalSecondBadEvent
import Z6.Spatial.ConditionalSecondPlaneWave
import Z6.Spatial.ConditionalSecondTransformError
/-!
# Finite catalogue choices for continuation

boot:continuation
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped BigOperators ComplexConjugate Pointwise
namespace Z6
namespace Auxiliary1098

/-- Join the two closed windows. Only the provisional bounds depend on the endpoint. -/
theorem extend {δ M c₀ T : ℝ} {L : ℕ} {K K' : ℕ → ℝ} (h : EntryHistory L δ M c₀ K K' (entryS0 L)) (hs : ClockStoppedBounds L δ M (entryS0 L) T) :
    EntryHistory L δ M c₀ K K' T := by
  obtain ⟨⟨hd, hd', hM, he⟩, hrest⟩ := h; have hp := hs.1
  rw [max_eq_right hM] at hp; refine ⟨⟨hd, hd', hM, ?_⟩, hrest⟩
  intro b hb hc ht ht'; rcases le_total (flowTime L b) (entryS0 L) with hx | hx
  · exact he b hb hc ht hx
  · exact hp.2.2.2 b hb hc hx ht'

theorem positive {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L / 2 ≤ flowTime L β) :
    0 < β ∧ 0 < flowLambda L β ∧ 0 < corrLength L β ∧ 0 < xiSqReal L β := by
  have h0 := Auxiliary755.pos_of_flowTime_pos β.coe_nonneg (lt_of_lt_of_le (by unfold entryS0; nlinarith [one_le_entryR hL]) hs)
  have hc : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hb
  have hξ : 0 < xiSqReal L β := by
    unfold xiSqReal
    simpa using div_pos (ENNReal.toReal_pos (spatialSecondMoment_pos hL
      (NNReal.coe_pos.mp h0)).ne' (spatialSecondMoment_lt_top hb).ne) (chiReal_pos hc)
  exact ⟨NNReal.coe_pos.mp h0, flowLambda_pos hL h0 hc, Real.sqrt_pos.mpr hξ, hξ⟩

/-- Combine the ghost bounds once for all the requested pivotal orders. -/
theorem pivotal (n : ℕ) : ∃ C > (0 : ℝ), ∀ L : ℕ, 1 ≤ L → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β →
    ∀ j : ℕ, 1 ≤ j → j ≤ n → ∀ U : Finset Site, ∀ u : Site,
      let A := (β : ℝ) * switchingFactor L β
      let z := volumeBiased L β (fun D =>
        ((D.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
      (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal ((A * pivotalDist (closeAt U ω) u v) ^ j) ∂percolationMeasure L β) ≤
        ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β * (1 + z) ^ (1 / 2 : ℝ) := by
  have hr := @ghost_pivotal_factorial_recursion_of_inputs (@switching_lemma_of_inputs @twoPoint_deriv_pivotal)
  have hd := @ghost_hitting_score_derivative_bound_of_inputs @exploration_score @hr; have hf := @ghost_pivotal_factorial_bound_of_inputs @hr @hd
  have ht := @pivotal_truncated_exponential_bound_of_inputs @hf @pivotal_path_order
  have h := @pivotal_volume_moment_bound_of_inputs ht; let C (j : ℕ) := (h j.succ j.succ_pos).choose
  obtain ⟨B, hB⟩ := (((Finset.range n).finite_toSet).image C).bddAbove; refine ⟨max 1 B, zero_lt_one.trans_le (le_max_left _ _), ?_⟩
  intro L hL β hb hs j h1 hj U u; obtain ⟨i, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hi : C i ≤ max 1 B := (hB ⟨i, Finset.mem_range.mpr (show i < n by omega), rfl⟩).trans (le_max_right _ _)
  have hz := one_le_zetaReal (L := L) (β := β) (by simpa using hb)
  refine ((h i.succ i.succ_pos).choose_spec L hL β (positive hL hb hs).1 U u hb).trans ?_
  exact mul_le_mul_left (mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hi (Real.rpow_nonneg (zero_le_one.trans hz) _))) _) _

/-- Transferring a smaller common tolerance to the prescribed entry data. -/
theorem relax {δ M c₀ Ce Cboundary Cb CopAbs ν ε ς τ' τ W P wide : ℝ} {rankMax h : ℕ} {γ c : ℝ} {r N order : ℕ} {K K' : ℕ → ℝ}
    {Klook : ℝ} {profileOrder : ℕ} {Cσ Cop Cprofile Cmark : ℝ} {Cform : ℕ → ℝ}
    {CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed : ℝ}
    {L : ℕ} {T : ℝ} (ht : τ' ≤ τ) (he : EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs ν ε ς τ' W P wide
        rankMax h γ c r N order K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T) :
    EntryHistoryFull δ M c₀ Ce Cboundary Cb CopAbs ν ε ς τ W P wide rankMax h γ c r N order K K' Klook profileOrder Cσ Cop Cprofile Cmark Cform
        CI Cweak radius₁ a₁ radius₂ a₂ cut Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv Chs Cfixed L T := by
  obtain ⟨hist, g, en, weak, sig, op, ⟨ht', hr, ha, hth⟩, rows, rest⟩ := he
  refine ⟨hist, g, en, weak, sig, op, ⟨ht'.trans_le ht, hr, ha, ?_⟩, ?_, rest⟩
  · exact fun b hb hs he θ hθ hu => (hth b hb hs he θ hθ hu).trans ht
  intro b hb hs he; obtain ⟨y₁, y₂, y₃, y₄, y₅, y₆, env, y₇⟩ := rows b hb hs he
  exact ⟨y₁, y₂, y₃, y₄, y₅, y₆, fun θ =>
    ⟨fun ha hb => ((env θ).1 ha hb).trans ht, (env θ).2⟩, y₇⟩

theorem spatialSeries {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ) :
    Summable (fun z => ‖latticeEuclid z‖ ^ p * normalizedTwoPoint L β z) ∧
    Summable (fun z => ‖latticeEuclid z‖ ^ p * sigmaLaw L β z) ∧
    0 ≤ sigmaMoment L β p := by
  have hg := Auxiliary774.flowG_pos' hL β.coe_nonneg (by simpa using hβ : ENNReal.ofReal (β : ℝ) < criticalIntensity L)
  have hm := (attachment_normalization hL hβ).2.2.2.1; have hs := Auxiliary103.sigma_nonneg hL hβ hg hm
  refine ⟨?_, ?_, tsum_nonneg fun z => mul_nonneg (by positivity) (hs z)⟩
  · simpa only [Auxiliary103.radial, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg
      (norm_nonneg _) _), ENNReal.toReal_ofReal (normalizedTwoPoint_nonneg _ _ _)] using
      ENNReal.summable_toReal (Auxiliary103.twoPoint_weighted hL hβ p).ne
  · simpa only [Auxiliary103.radial, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _), ENNReal.toReal_ofReal (hs _)] using
      ENNReal.summable_toReal (Auxiliary103.sigma_radial_lt_top hL hβ hg hm p).ne

/-- Averaging over a pair of vertices costs at most a factor 16 in the
fourth moment when both displacements are measured from the root. -/
private theorem spreadFinite {L : ℕ} {β : ℝ≥0} (hξ : 0 < xiSqReal L β) (A : Finset Site) (hA : A.Nonempty) :
    (A.card : ℝ) * shapeSpread L β A ^ 2 ≤ 16 / (corrLength L β ^ 4) * ∑ x ∈ A, ‖latticeEuclid x‖ ^ 4 := by
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.mpr hA
  let f (x : Site) := ‖latticeEuclid x‖ ^ 2
  have hpair (x y : Site) : ‖latticeEuclid (x - y)‖ ^ 2 ≤ 2 * f x + 2 * f y := by
    have he : latticeEuclid (x - y) = latticeEuclid x - latticeEuclid y := by
      ext i
      simp [latticeEuclid]
    rw [he]; unfold f
    nlinarith [sq_nonneg (‖latticeEuclid x‖ - ‖latticeEuclid y‖),
      pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le (latticeEuclid x) (latticeEuclid y)) 2]
  have ht : shapeSpread L β A ≤ 4 * (∑ x ∈ A, f x) / ((A.card : ℝ) * xiSqReal L β) := by
    unfold shapeSpread; apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
    refine (mul_le_mul_of_nonneg_right (Finset.sum_le_sum fun x _ =>
      Finset.sum_le_sum fun y _ => hpair x y) (by positivity)).trans_eq ?_
    simp only [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum]; ring
  have hn : 0 ≤ shapeSpread L β A := by unfold shapeSpread; positivity
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hn ht 2) hc.le).trans ?_; have hcs := sq_sum_le_card_mul_sum_sq (s := A) (f := f)
  rw [show corrLength L β ^ 4 = xiSqReal L β ^ 2 by
    rw [show 4 = 2 * 2 by decide, pow_mul, corrLength, Real.sq_sqrt hξ.le]]
  simp only [f, ← pow_mul, show 2 * 2 = 4 by decide] at hcs; unfold f
  field_simp
  nlinarith only [hcs]

private theorem spreadBound {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hξ : 0 < xiSqReal L β) {D : ℝ}
    (h : twoPointMoment L β 4 ≤ D * corrLength L β ^ 4) :
    volumeBiased L β (finLift fun A => ENNReal.ofReal (shapeSpread L β A ^ 2)) ≤ ENNReal.ofReal (16 * D) := by
  let W (x : Site) := ‖latticeEuclid x‖ ^ 4; let c := 16 / corrLength L β ^ 4
  let g (x : Site) (ω : Bond → Bool) := {η : Bond → Bool | x ∈ cluster η 0}.indicator (fun _ => ENNReal.ofReal (c * W x)) ω
  have hξ0 : 0 < corrLength L β := Real.sqrt_pos.mpr hξ
  have hc : 0 ≤ c := by unfold c; positivity
  have hw (x) : 0 ≤ W x := by unfold W; positivity
  have ht : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  calc
    _ ≤ (∫⁻ ω, ∑' x, g x ω ∂percolationMeasure L β) / susceptibility L β := by
      apply ENNReal.div_le_div_right; apply lintegral_mono
      intro ω
      have he : (∑' x, g x ω) = ∑' x : cluster ω 0, ENNReal.ofReal (c * W x) := by
        rw [tsum_subtype (cluster ω 0) (fun x => ENNReal.ofReal (c * W x))]; exact tsum_congr fun x => by simp [g, Set.indicator_apply]
      dsimp only; rw [he]
      have h0 := mem_cluster_self ω 0; generalize cluster ω 0 = K at *
      by_cases hf : K.Finite
      · obtain ⟨A, rfl⟩ := hf.exists_finset_coe
        erw [finLift_coe, Finset.tsum_subtype A (fun x => ENNReal.ofReal (c * W x)),
          ← ENNReal.ofReal_sum_of_nonneg (fun x _ => mul_nonneg hc (hw x)), ← Finset.mul_sum]
        have hA : A.Nonempty := ⟨0, h0⟩; have hs := ENNReal.ofReal_le_ofReal (spreadFinite hξ A hA)
        simpa only [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] using hs
      · simp [finLift, hf]
    _ = ENNReal.ofReal (c * twoPointMoment L β 4) := by
      rw [lintegral_tsum fun x => (measurable_const.indicator (measurableSet_mem_cluster x)).aemeasurable, ENNReal.ofReal_mul hc,
        twoPointMoment, ENNReal.ofReal_tsum_of_nonneg (fun x =>
          mul_nonneg (by positivity) (normalizedTwoPoint_nonneg _ _ _)) (spatialSeries hL hβ 4).1,
        ← ENNReal.tsum_mul_left, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
      apply tsum_congr; intro x
      rw [normalizedTwoPoint, ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _),
        ENNReal.ofReal_div_of_pos ht, ENNReal.ofReal_toReal (twoPoint_ne_top L β _),
        chiReal_coe, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
      simp only [lintegral_indicator_const (measurableSet_mem_cluster _), twoPoint, ENNReal.ofReal_mul hc, div_eq_mul_inv, mul_assoc, W]
    _ ≤ _ := by
      apply ENNReal.ofReal_le_ofReal; refine (mul_le_mul_of_nonneg_left h hc).trans_eq ?_
      unfold c; field_simp

/-- Low-order estimates can be fixed from just the first six volume moments
and the fourth spatial moment, before any higher orders are chosen. -/
theorem low {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < xiSqReal L β) {V D : ℝ} (hV : 0 < V) (hD : 0 < D) (hv : ∀ k : ℕ, 1 ≤ k → k ≤ 6 →
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ V)
    (hs : twoPointMoment L β 4 ≤ D * corrLength L β ^ 4) :
    let C := V + 16 * D
    (∀ k : ℕ, k ≤ 5 → volumeBiased L β (fun A =>
      ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤ ENNReal.ofReal C) ∧
    volumeBiased L β (finLift fun A => ENNReal.ofReal ((shapeSpread L β A) ^ 2)) ≤ ENNReal.ofReal C ∧
    volumeBiased L β (finLift fun A => ENNReal.ofReal ((normalizedVolume L β A : ℝ) ^ 2 * shapeSpread L β A)) ≤ ENNReal.ofReal C := by
  have hZ (k : ℕ) (hk : k ≤ 5) : volumeBiased L β (fun A =>
      ENNReal.ofReal (normalizedVolume L β A) ^ k) ≤ ENNReal.ofReal V := by
    rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hβ]; exact ENNReal.ofReal_le_ofReal (hv (k+1) (by omega) (by omega))
  have hS := spreadBound hL hβ hξ hs
  refine ⟨fun k hk => (hZ k hk).trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_right (by positivity))),
    hS.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left hV.le)), ?_⟩
  rw [ENNReal.ofReal_add hV.le (by positivity)]; apply le_trans _ (add_le_add (hZ 4 (by decide)) hS)
  rw [← Auxiliary2967.vb_add hβ]; apply ENNReal.div_le_div_right
  apply lintegral_mono; intro ω
  apply mul_le_mul_right; generalize cluster ω 0 = K
  by_cases hf : K.Finite
  · obtain ⟨A, rfl⟩ := hf.exists_finset_coe
    have hZ0 : 0 ≤ normalizedVolume L β A := div_nonneg ENNReal.toReal_nonneg (zero_le_one.trans (one_le_zetaReal (by simpa using hβ))); dsimp only
    rw [finLift_coe, finLift_coe, ← ENNReal.ofReal_pow hZ0, ← ENNReal.ofReal_add (by positivity) (by positivity)]; apply ENNReal.ofReal_le_ofReal
    nlinarith [sq_nonneg (normalizedVolume L β A ^ 2 - shapeSpread L β A), sq_nonneg (shapeSpread L β A), pow_nonneg hZ0 4]
  · simp [finLift, hf]

theorem ell_nonneg {L : ℕ} (hL : 1 ≤ L) {s t : ℝ≥0} (hst : s ≤ t) (ht : (t : ℝ≥0∞) < criticalIntensity L) (hs : entryS0 L ≤ flowTime L s) :
    0 ≤ F18.weightedTimeIntegral L (flowTime L s) (flowTime L t) (fun _ => 1) := by
  have ht' : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have hs0 := NNReal.coe_pos.mpr (Auxiliary706.weight_int hL hst ht hs).1; rw [Auxiliary774.wti_one_eq_integral hL s.coe_nonneg (NNReal.coe_le_coe.mpr hst) ht']
  apply intervalIntegral.integral_nonneg (NNReal.coe_le_coe.mpr hst); intro b hb
  have hb' := (ENNReal.ofReal_le_ofReal hb.2).trans_lt ht'; have hb0 := hs0.trans_le hb.1
  exact (mul_pos (flowLambda_pos hL hb0 hb') (mul_pos (Auxiliary774.flowG_pos' hL hb0.le hb') (chiReal_pos hb'))).le

theorem enlarge {m : ℕ} {X H B C E ℓ : ℝ} (h : X ≤ B / (m : ℝ) * |H| + B * ℓ / (m : ℝ) ^ (3 / 2 : ℝ) + E) (hBC : B ≤ C) (hℓ : 0 ≤ ℓ) :
    X ≤ C / (m : ℝ) * |H| + C * ℓ * (m : ℝ) ^ (-3 / 2 : ℝ) + E := by
  rw [neg_div, Real.rpow_neg (Nat.cast_nonneg _), ← div_eq_mul_inv]
  exact h.trans (add_le_add_left (add_le_add (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hBC (Nat.cast_nonneg _)) (abs_nonneg _))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hBC hℓ) (by positivity))) E)

/-- A uniform bound for the filtered mass, from the zero-frequency losses. -/
theorem coarse {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hU : 0 < cycleUnitU L β 2)
    (hξ : 0 < xiSqReal L β) (hn : 1 ≤ clockScale L β) (hs : Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z))
    {x y z : ℝ}
    (hab : |x| + |y| + |z| +
      |markedPathDeficit L β 1 0 / (cycleUnitU L β 2 * zetaReal L β) - 1 / 4| +
      |secondMomentPathDeficit L β 1 / (cycleUnitU L β 2 * zetaReal L β) - 3 / 2| < 1)
    (hR : |(∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) / (cycleUnitU L β 2 * xiSqReal L β) - 13 / 2| < 1) (m : ℕ) (hm : 1 ≤ m) :
    let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest (clockScale L β) z N); let D (z : Site) := ‖latticeEuclid z‖ ^ 2 / xiSqReal L β
    (∫ N, W N ∂clockK L β) + clockLabelledH L β D W / cycleUnitU L β 2 ≤ 10 := by
  intro W D; have hw (N) : 0 ≤ W N ∧ W N ≤ 1 := (Auxiliary672.core _ hn m N hm).2.2.2.2
  obtain ⟨-, hP, -, -, -, hmi, heq, -⟩ := rank_one_path_deficit_loss_identities L β hβ 0
  have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hmM := Auxiliary732.mass_M hβ hmi (mul_pos hU hz); rw [heq, add_div] at hmM
  have hM : clockMTransform L β (0 : ℝ) ≤ 4 := by
    rw [hmM]; have ha := le_abs_self (markedPathDeficit L β 1 0 / (cycleUnitU L β 2 * zetaReal L β) - 1 / 4)
    have hb := le_abs_self (secondMomentPathDeficit L β 1 / (cycleUnitU L β 2 * zetaReal L β) - 3 / 2)
    linarith only [ha, hb, hab, abs_nonneg x, abs_nonneg y, abs_nonneg z]
  obtain ⟨ε, hε, hreg, -⟩ := clock_transport_integrals_contDiff_near_zero L hL β β hβ₀ le_rfl hβ
  have hint : Integrable (fun _ : ℕ => (1 : ℝ)) (clockM L β) := by
    rw [show (fun _ : ℕ => (1 : ℝ)) = clockTest (clockScale L β) (0 : ℝ) by
      funext n; simp [clockTest]]
    exact ((hreg β ⟨le_rfl, le_rfl⟩).2.2 0 ⟨neg_lt_zero.mpr hε, hε⟩).2
  have hkm : clockK L β ≤ clockM L β := by
    unfold clockM; exact le_add_of_nonneg_left (Measure.zero_le _)
  have hk : (∫ N, W N ∂clockK L β) ≤ 4 := by
    have hk1 := hint.mono_measure hkm
    have hi : Integrable W (clockK L β) := hk1.mono' (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun N => by
        rw [Real.norm_of_nonneg (hw N).1]; exact (hw N).2)
    refine (integral_mono hi hk1 (fun N => (hw N).2)).trans ((integral_mono_measure hkm (ae_of_all _ fun _ => zero_le_one) hint).trans ?_)
    simpa [clockMTransform, clockTest] using hM
  have hbd : Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
      ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) := by
    apply Auxiliary555.integrable_fin hβ ((volumeMoment L β 1).toReal * (volumeMoment L β 1).toReal)
      (by positivity) (fun A => Auxiliary555.bd_nonneg hβ A 1 1 le_rfl le_rfl)
    intro A; refine (Auxiliary555.bd_le hβ A one_ne_zero one_ne_zero).trans ?_
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Auxiliary555.sq_le_cube _) (by positivity)
  have hnq := Auxiliary47.lossQDisp_nonneg L β; obtain ⟨-, hq, hsplit⟩ := Auxiliary750.split_loss hP (Auxiliary47.lossPDisp_mass hβ) hnq hs
  obtain ⟨hil, hsig⟩ := Auxiliary750.sigma_zero hβ hbd hnq hq
  have hσ : clockSigma L β (0 : ℝ) ≤ 4 := by
    rw [hsplit, add_div, mul_div_assoc] at hR; rw [hsig]
    linarith only [(abs_lt.mp hR).2, div_nonneg (show 0 ≤ (lossPSpatial L β).toReal from ENNReal.toReal_nonneg) (mul_pos hU hξ).le]
  have hlabel : clockLabelledH L β D W / cycleUnitU L β 2 ≤ 4 := by
    apply le_trans _ hσ; simp only [clockSigma, clockLabelledH, clockTest, zero_div, sub_zero, one_pow, mul_one, RCLike.ofReal_real_eq_id, id_eq]
    rw [mul_comm (cycleUnitU L β 2), ← div_div]; apply div_le_div_of_nonneg_right _ hU.le
    rw [← integral_div]
    refine integral_mono_of_nonneg (ae_of_all _ fun p =>
      mul_nonneg (div_nonneg (sq_nonneg _) hξ.le) (hw _).1) (hil.div_const _) ?_
    exact ae_of_all _ fun p => mul_le_of_le_one_right (div_nonneg (sq_nonneg _) hξ.le) (hw _).2
  linarith only [hk, hlabel]

open Auxiliary103 (radial radial_add) in
private theorem triple (T J : Site → ℝ≥0∞) (j : ℕ) :
    let k := ENNReal.ofReal ((2 : ℝ) ^ j / 2); let χ := ∑' z, T z
    let m := ∑' z, radial j z * T z; let r := ∑' z, radial j z * J z
    let s := ∑' z, J z
    (∑' z, radial j z * ∑' a, ∑' d, T a * J d * T (z-a-d)) ≤ k * (k * (m * s * χ + χ * r * χ) + χ * s * m) := by
  intro k χ m r s; let R := radial j
  simp_rw [← ENNReal.tsum_mul_left]; rw [tsum_comm (f := fun z a => ∑' d : Site, radial j z * (T a * J d * T (z-a-d)))]
  refine le_trans (b := ∑' a, ∑' d, ∑' v, k * (k * (R a * T a * J d * T v + T a * (R d * J d) * T v) + T a * J d * (R v * T v))) ?_ ?_
  · refine tsum_le_tsum fun a => ?_
    rw [tsum_comm]; refine tsum_le_tsum fun d => ?_
    rw [← (Equiv.addLeft (a+d)).tsum_eq (fun z => radial j z * (T a * J d * T (z-a-d)))]; refine tsum_le_tsum fun v => ?_
    simp only [Equiv.coe_addLeft, show a+d+v-a-d = v by abel]
    have hu : R (a+d+v) ≤ k * (k * (R a + R d) + R v) := (radial_add j _ _).trans (mul_le_mul_right (add_le_add_left (radial_add j _ _) _) _)
    refine (mul_le_mul_left hu (T a * J d * T v)).trans_eq ?_; simp only [mul_add, add_mul]
    ac_rfl
  · simp only [ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_right, m, χ, r, s, R, le_refl]

open Auxiliary103 (radial) in
/-- The pivotal convolution controls the joining-pair law throughout the history with one inverse
power of G. -/
theorem sigmaBound {L : ℕ} (hL : 1 ≤ L) {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (hstep : ∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L b) (j : ℕ) (hj : 2 ≤ j) :
    let k := (2 : ℝ)^j / 2
    sigmaMoment L b j ≤ k * (k * (1 + 1) + 1) * twoPointMoment L b j / flowG L b := by
  intro k; let X := twoPointMoment L b j
  have hmin : corrLength L b ^ j ≤ X := corrLength_pow_le_moment hL hb hj
  let χ := chiReal L b; let J (z : Site) := ENNReal.ofReal (interaction L z)
  let T := twoPoint L b; let E := ENNReal.ofReal (flowG L b * χ ^ 2)
  have hg := Auxiliary774.flowG_pos' hL b.coe_nonneg (by simpa using hb : ENNReal.ofReal (b : ℝ) < criticalIntensity L)
  have hχ : 0 < χ := chiReal_pos (by simpa using hb); have hx : 0 ≤ X := (pow_nonneg (Real.sqrt_nonneg _) _).trans hmin
  have hk : 0 ≤ k := by unfold k; positivity
  have he : 0 < E := ENNReal.ofReal_pos.mpr (by positivity); have ha := (attachment_normalization hL hb).2.2.2.1
  have hj : ∑' z, J z ≤ 1 := Auxiliary555.tsum_interaction_le_one L
  have hj' : ∑' z, radial j z * J z ≤ ENNReal.ofReal X := by
    refine le_trans (b := ∑' z, ENNReal.ofReal X * J z) (tsum_le_tsum fun z => ?_) ?_
    · by_cases hd : 0 < interaction L z
      · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal ((pow_le_pow_left₀ (norm_nonneg _) (hstep _ hd) j).trans hmin)) _
      · simp [J, ENNReal.ofReal_eq_zero.mpr (not_lt.mp hd)]
    · rw [ENNReal.tsum_mul_left]
      exact mul_le_of_le_one_right (bot_le) hj
  have ht : ∑' z, T z = ENNReal.ofReal χ := by
    simp [T, tsum_twoPoint, χ, chiReal, ENNReal.ofReal_toReal (susceptibility_lt_top hb).ne]
  have ht' : ∑' z, radial j z * T z ≤ ENNReal.ofReal (1 * X * χ) := by
    apply (ENNReal.toReal_le_toReal (Auxiliary103.twoPoint_radial_lt_top hL hb j).ne ENNReal.ofReal_ne_top).mp
    rw [ENNReal.toReal_ofReal (by positivity), ← div_le_iff₀ hχ]; unfold radial
    rw [ENNReal.tsum_toReal_eq (fun z => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (twoPoint_ne_top L b z)), ← tsum_div_const]
    simpa only [radial, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _), div_eq_mul_inv, mul_assoc, T, X, χ,
      twoPointMoment, normalizedTwoPoint, one_mul] using (le_refl X)
  let B := k * (k * (1 + 1) + 1) * X
  have hraw : (∑' z, radial j z * ∑' a, ∑' d, T a * J d * T (z-a-d)) ≤ ENNReal.ofReal (B * χ^2) := by
    refine (triple T J j).trans ?_; rw [ht]
    have step := add_le_add (mul_le_mul_left (mul_le_mul' ht' hj) (ENNReal.ofReal χ))
      (mul_le_mul_left (mul_le_mul_right hj' (ENNReal.ofReal χ)) (ENNReal.ofReal χ))
    refine (mul_le_mul_right (add_le_add (mul_le_mul_right step (ENNReal.ofReal k))
      (mul_le_mul' (mul_le_mul_right hj (ENNReal.ofReal χ)) ht')) (ENNReal.ofReal k)).trans_eq ?_
    simp only [mul_one]; simp (disch := positivity) only [← ENNReal.ofReal_mul, ← ENNReal.ofReal_add]
    congr 1
    unfold B k; ring
  have hs : ENNReal.ofReal (sigmaMoment L b j) ≤ ENNReal.ofReal (B * χ^2) / E := by
    rw [sigmaMoment, ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg
      (pow_nonneg (norm_nonneg _) _) (Auxiliary103.sigma_nonneg hL hb hg ha z)) (spatialSeries hL hb j).2.1]
    refine le_trans ?_ (ENNReal.div_le_div_right hraw _); rw [div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    refine tsum_le_tsum fun z => ?_; rw [ENNReal.ofReal_mul (pow_nonneg (norm_nonneg _) _), (Auxiliary103.sigma_eq_atoms hL hb hg ha z).2]
    simp_rw [Auxiliary103.root_attachment hb hg, div_eq_mul_inv, ENNReal.tsum_mul_right]; rw [← mul_assoc]
    exact mul_le_mul_left (mul_le_mul_right (Auxiliary103.joining_upper hb z) _) _
  rw [← ENNReal.ofReal_div_of_pos (show 0 < flowG L b * χ ^ 2 by positivity)] at hs
  refine ((ENNReal.ofReal_le_ofReal_iff (by unfold B; positivity)).mp hs).trans_eq ?_
  exact mul_div_mul_right B _ (pow_ne_zero 2 hχ.ne')

/-- Extend each stopped moment to the half window and take finite maxima. -/
theorem moments {δ M c₀ : ℝ} {K K' : ℕ → ℝ} (vol : ∀ n : ℕ, 1 ≤ n → ∃ V > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        (volumeMoment L β n).toReal / (chiReal L β * zetaReal L β ^ (n - 1)) ≤ V)
    (spat : ∀ n : ℕ, 1 ≤ n → ∃ D : ℝ, ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        twoPointMoment L β (2 * n) + sigmaMoment L β (2 * n) ≤ D * corrLength L β ^ (2 * n)) :
    ∀ n : ℕ, ∃ V > (0 : ℝ), ∃ D > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T → (∀ k : ℕ, 1 ≤ k → k ≤ n →
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ V) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ n → twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ D * corrLength L β ^ (2 * k)) := by
  intro n
  induction n with
  | zero =>
    refine ⟨1, one_pos, 1, one_pos, 1, ?_⟩; intro L _ T _ β _ _ _
    constructor <;> intro k hk hk' <;> omega
  | succ n ih =>
    obtain ⟨V, hv, D, hd, L₀, hist⟩ := ih; obtain ⟨V', _, Lv, vol⟩ := vol (n+1) (by omega)
    obtain ⟨D', Ld, spat⟩ := spat (n+1) (by omega); let A := max (K (n+1)) 0
    let k := (2 : ℝ) ^ (2 * (n+1)) / 2; let B := 2 * (k * (k * (1 + 1) + 1)) * A
    let V₁ := max V (max V' (K' (n+1))); let D₁ := max D (max D' (A + B))
    refine ⟨V₁, hv.trans_le (le_max_left _ _), D₁, hd.trans_le (le_max_left _ _), L₀ + Lv + Ld + 1, ?_⟩
    intro L hL T entry b hb hleft hright; obtain ⟨iv, is⟩ := hist L (by omega) T entry b hb hleft hright
    have hX (j : ℕ) : 0 ≤ corrLength L b ^ j := pow_nonneg (Real.sqrt_nonneg _) _; constructor
    · intro j hj hj'
      by_cases h : j ≤ n
      · exact (iv j hj h).trans (le_max_left _ _)
      obtain rfl : j = n+1 := by omega
      rcases le_total (flowTime L b) (entryS0 L) with h | h
      · exact ((entry.2 b hb hleft h).2.2.2.2.2.2.2 _ hj).trans ((le_max_right _ _).trans (le_max_right _ _))
      · exact (vol L (by omega) T entry b hb h hright).trans ((le_max_left _ _).trans (le_max_right _ _))
    · intro j hj hj'
      by_cases h : j ≤ n
      · exact (is j hj h).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hX _))
      obtain rfl : j = n+1 := by omega
      rcases le_total (flowTime L b) (entryS0 L) with h | h
      · obtain ⟨hg, -, -, -, -, hstep, ht, -⟩ := entry.2 b hb hleft h
        have ht' := (ht (n+1)).trans (mul_le_mul_of_nonneg_right (le_max_left _ 0) (hX _))
        have hs : sigmaMoment L b (2 * (n+1)) ≤ B * corrLength L b ^ (2 * (n+1)) := by
          refine (sigmaBound (by omega : 1 ≤ L) hb hstep _ (by omega)).trans ?_; apply (div_le_iff₀ (by linarith : 0 < flowG L b)).mpr
          have hA : 0 ≤ A := le_max_right _ _; refine (mul_le_mul_of_nonneg_left ht' (by positivity)).trans ?_
          refine le_trans ?_ (mul_le_mul_of_nonneg_left hg (by unfold B k; have := hX (2 * (n+1)); positivity))
          unfold B k A; exact le_of_eq (by ring)
        exact (add_le_add ht' hs).trans ((add_mul A B _).symm.le.trans
          (mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (hX _)))
      · exact (spat L (by omega) T entry b hb h hright).trans (mul_le_mul_of_nonneg_right ((le_max_left _ _).trans (le_max_right _ _)) (hX _))

set_option linter.unusedVariables false in
/-- Assemble the stopped moment estimates, including the spatial first-exit argument.
The single-mark argument can use transport and the stopped scale window, both obtained below. -/
theorem stoppedMoments (h_future_volume_terminal_derivative : (fun {P Q : Prop} (_ : P → Q) => P) @future_volume_error_norms_of_inputs)
    (single : (fun {P Q R S T U : Prop} (_ : P → Q → R → S → T → U) => S → T →
      (fun {V W : Prop} (_ : V → W) => V) @stopped_refined_pair_volume_moment_bound_of_inputs) @stopped_pair_volume_moment_bounds_of_inputs)
    (three : (fun {P Q : Prop} (_ : P → Q) => P) @crude_spatial_sigma_recursion_of_inputs)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∀ n : ℕ, ∃ V > (0 : ℝ), ∃ D > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T → (∀ k : ℕ, 1 ≤ k → k ≤ n →
          (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ V) ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ n → twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ D * corrLength L β ^ (2 * k)) := by
  have ratios := stopped_scalar_ratios_of_inputs @lambda_flow
  have avail := stopped_history_availability_of_inputs stopped_reciprocal_coupling stopped_growth_lower_bound @chi_bijection
  have compare := stopped_history_comparisons_of_inputs stopped_reciprocal_coupling ratios
  have losses := stopped_positive_loss_bounds_of_inputs @g_forcing_identity @deficit_positivity @moment_generator @exterior_deletion_loss_nonneg
  have small := stopped_range_smallness_of_inputs stopped_growth_lower_bound
    stopped_reciprocal_coupling avail (@switching_lemma_of_inputs @twoPoint_deriv_pivotal)
  have window := stopped_scale_window_of_inputs stopped_reciprocal_coupling ratios
    stopped_growth_lower_bound @exploration_score compare avail losses small
  have sig := @sigma_transform_eq_rayleigh_of_inputs @contactOperator_self_adjoint @fourier_mark_norm
    @merger_generator_deriv.{0} box_truncation @subcritical_uniform_integrability
  have phiDer := @phi_time_derivative_rayleigh_of_inputs @fourier_mark_norm @sig box_truncation @subcritical_uniform_integrability
  have ext := @future_volume_exterior_formula_of_inputs cluster_conditioning_indep @chi_bijection
  have semi := @future_volume_semigroup_mean_of_inputs @merger_generator_deriv.{0} cluster_conditioning_indep @chi_bijection
  have spr := @future_volume_sprinkling_of_inputs @chi_bijection @flowG_flowV_bounds
  have norm := @future_volume_error_norms_of_inputs h_future_volume_terminal_derivative @semi @spr @moment_generator
  have tr := @future_fourier_mark_transport_of_inputs h_future_volume_terminal_derivative @phiDer @semi @phi_bounds
  have transport := @future_volume_transport_of_inputs @semi @spr h_future_volume_terminal_derivative @norm @tr
  have tuples := @future_wired_seed_tuple_domination_of_inputs cluster_conditioning_indep @ext @spr
  have mass := @future_distinct_seed_mean_mass_of_inputs @moment_generator
  have pairErr := @future_seed_pair_mass_error_of_inputs @tuples @mass @transport @moment_generator window
  have pair := @future_wired_seed_pair_comparison_of_inputs @tuples @mass @pairErr
  have marks := @stopped_future_volume_marks_of_inputs window @transport; have upper := @future_volume_pair_moment_upper_of_inputs @pair @marks
  have tree := @stopped_tree_normalized_volume_bound_of_inputs @exploration_score window
  have seed := @future_seed_volume_moment_bound_of_inputs @ext @spr window @tree
  have rem := @future_seed_moment_remainder_pairs_of_inputs @seed @first_second_attach_rate_bounds @moment_generator window
  have pairBd := @stopped_pair_volume_moment_bounds_of_inputs @upper @seed @rem @transport window
  have evol := @normalized_volume_moment_evolution_of_inputs @moment_generator
  have crude := @stopped_crude_volume_moment_induction_of_inputs @evol @pairBd window
  have means := @marked_attachment_means_of_inputs @moment_generator cluster_conditioning_indep @spatial_mass_identities
  have lowVol := @stopped_low_normalized_volume_moments_of_inputs @evol @first_second_attach_rate_bounds window @means @moment_generator @crude
  have volumes := stopped_normalized_volume_moments_of_inputs (stopped_volume_moment_final_induction_of_inputs
      (stopped_refined_pair_volume_moment_bound_of_inputs (single @transport window)
        @upper @seed @rem @moment_generator window) @evol @lowVol window)
  have flow := @spatial_moment_flow_of_inputs box_truncation @subcritical_uniform_integrability
  have range := @range_le_corrLength_history_of_inputs @flow window; have root := @spatial_reroot_of_inputs @transport
  have steps := @spatial_seed_bound_of_inputs @range @root @spr window
  have trans := @crude_spatial_window_transport_of_inputs window @moment_generator @transport
  have one := @spatial_one_end_pair_bound_of_inputs @root @steps @trans; have pure := @spatial_pure_pair_bound_of_inputs @one @steps @trans @root
  have mixed := @spatial_mixed_pair_bound_of_inputs @steps @trans @root
  have recu := @crude_spatial_sigma_recursion_of_inputs three @pure @mixed window
  have gr := @crude_spatial_gronwall_closure_of_inputs @recu @flow window; have cr := @crude_spatial_moment_bound_of_inputs @gr @flow
  have wave := @conditional_second_plane_wave_of_inputs @one_sub_phi_le @tr @transport window
  have err := @conditional_second_transform_error_of_inputs @wave @root @cr window
  have high := @conditional_second_high_derivative_of_inputs @steps @root @cr window
  have interp := @conditional_second_interpolation_of_inputs @err @high window @flow
  have bad := @conditional_second_bad_event_of_inputs @interp @moment_generator window
  have conc := @conditional_second_concentration_of_inputs @interp @bad; have setup := @spatial_moments_stopping_setup_of_inputs @flow
  have prob := @spatial_moments_bad_event_prob_of_inputs @conc @setup
  have mix := @spatial_moments_bad_event_mixed_of_inputs @prob @steps @root @cr window @setup @trans
  have delay := @spatial_moments_pure_delayed_of_inputs three @pure @cr window; have logcv := @seed_moment_log_convexity_of_inputs @one
  have closure := @spatial_moments_exit_closure_of_inputs @delay @logcv @mix @flow window @setup three; apply moments
  · intro n hn
    obtain ⟨V, hv, L₀, bound⟩ := volumes n δ M c₀ K K' hc₀ hc₀1
    exact ⟨V, hv, L₀, fun L hL T hist b hb hs ht => (bound L hL T hist b hb hs ht n hn le_rfl).2.1⟩
  · intro n hn
    obtain ⟨A, close⟩ := closure (max n 12) (le_max_right _ _) δ M c₀ K K' hc₀ hc₀1; obtain ⟨B, hB⟩ := exists_gt (max (4 * A) (2 * K (max n 12)))
    obtain ⟨D, L₀, bound⟩ := close B ((le_max_left _ _).trans_lt hB) ((le_max_right _ _).trans_lt hB)
    exact ⟨D, L₀, fun L hL T hist => (bound L hL T hist).2.2 n hn (le_max_left _ _)⟩

section
open Auxiliary52 hiding Site
open Common.SeededGenerator
/-- Condition the seeded process on its later cluster, using the exterior law at t. -/
private theorem cond {L : ℕ} (s t : ℝ≥0) {A : Finset Site} (hA : A.Nonempty) (B : Finset Site) (Q : (Bond → Bool) → ℝ≥0∞) (hQ : Measurable Q) :
    let E := {q | later A q = (B : Set Site)}
    (∫⁻ q in E, Q (closeAt B (Auxiliary924.seed A q)) ∂seedLaw L s t) = seedLaw L s t E * (∫⁻ ω, Q (closeAt B ω) ∂percolationMeasure L t) := by
  intro E
  by_cases h : A ⊆ B
  · let x := hA.choose
    have hx : x ∈ A := hA.choose_spec; let D := {ω | cluster ω x = (B : Set Site)}
    have hD : MeasurableSet D := measurableSet_cluster_eq x B
    have he : E = Auxiliary924.seed A ⁻¹' D := by ext q; simp [E,D,later,Auxiliary57.later_eq_cluster _ _ _ hx,Auxiliary924.seed]
    have hseed : Measurable (Auxiliary924.seed A) := Auxiliary57.measurable_seedConfig A; have hm := (measurable_closeAt B).comp hseed
    have hf : ∀ q : Sample, closeAt B (Auxiliary924.seed A q) = closeAt B q.1 := by
      intro q; funext e; unfold closeAt
      split
      · rfl
      · rename_i hn; unfold Auxiliary924.seed seedConfig; exact ite_eq_right (by rintro ⟨z,hz,hze⟩; exact hn ⟨z,h hz,hze⟩)
    have hm' : (seedLaw L s t).map (closeAt B ∘ Auxiliary924.seed A) = (percolationMeasure L t).map (closeAt B) := by
      rw [show closeAt B ∘ Auxiliary924.seed A = closeAt B ∘ Prod.fst from funext hf,
        ← Measure.map_map (measurable_closeAt B) measurable_fst, seedLaw, measurePreserving_fst.map_eq]
    have hp : ((seedLaw L s t).restrict E).map (closeAt B ∘ Auxiliary924.seed A) = seedLaw L s t E • (percolationMeasure L t).map (closeAt B) := by
      ext W hW
      have hw := hW.preimage (measurable_closeAt B)
      rw [← hm', Measure.map_apply hm hW, Measure.restrict_apply (hW.preimage hm), inter_comm, smul_apply, smul_eq_mul, Measure.map_apply hm hW, he,
        preimage_comp, ← preimage_inter, ← Measure.map_apply hseed (hD.inter hw),
        ← Measure.map_apply hseed hD, ← Measure.map_apply hseed hw]
      change (Auxiliary924.law L s t).map _ _ = (Auxiliary924.law L s t).map _ _ * (Auxiliary924.law L s t).map _ _
      rw [Auxiliary924.seed_map, Measure.map_apply Bridge.measurable_toBondConfig (hD.inter hw),
        Measure.map_apply Bridge.measurable_toBondConfig hD, Measure.map_apply Bridge.measurable_toBondConfig hw,
        preimage_inter, show Bridge.toBondConfig ⁻¹' D = {ω | PercLib.Percolation.Bond.cluster ω x = (B : Set Site)} by
            ext; simp [D,Bridge.cluster_toBondConfig]]
      apply PercLib.Percolation.Bond.law_cluster_eq_inter _ x B (h hx) (hw.preimage Bridge.measurable_toBondConfig); intro ω η hag
      simp only [mem_preimage, closeAt_toBondConfig_eq_of_agree B ω η hag]
    erw [← lintegral_map hQ hm, hp, lintegral_smul_measure, lintegral_map hQ (measurable_closeAt B)]; rfl
  · have he : E = ∅ := eq_empty_of_forall_notMem fun q hq => h (by
      have hu : (A : Set Site) ⊆ later A q := Auxiliary57.seed_subset_later A q.1 q.2
      rwa [show later A q = (B : Set Site) from hq, Finset.coe_subset] at hu)
    simp [he]

private theorem off {ω : Bond → Bool} {x : Site} {B : Finset Site} (hb : cluster ω x = (B : Set Site)) :
    {C : Set Site | C ∈ clusters ω ∧ C ≠ (B : Set Site)} = clustersOff B ω := by
  have he {y : Site} (hy : y ∉ B) : cluster (closeAt B ω) y = cluster ω y := by
    apply Auxiliary538.cluster_closeAt_eq; intro z hz hz'
    have hu := (cluster_eq_of_mem hz).symm.trans (cluster_eq_of_mem (show z ∈ cluster ω x by rwa [hb]))
    exact hy (show y ∈ (B : Set Site) by rw [← hb, ← hu]; exact mem_cluster_self _ _)
  ext C
  constructor
  · rintro ⟨⟨y,rfl⟩,h⟩
    have hy : y ∉ B := fun h' => h ((cluster_eq_of_mem (show y ∈ cluster ω x by rwa [hb])).trans hb); exact ⟨y,hy,(he hy).symm⟩
  · rintro ⟨y,hy,rfl⟩
    rw [he hy]
    exact ⟨⟨y,rfl⟩,fun e => hy (show y ∈ (B : Set Site) by rw [← e]; exact mem_cluster_self _ _)⟩

/-- Normalize the seeded volume flux and integrate the derivative on the closed window. -/
private theorem terminal (condition : ∀ (L : ℕ), 1 ≤ L → ∀ s t : ℝ≥0, s ≤ t → (t : ℝ≥0∞) < criticalIntensity L → ∀ A : Finset Auxiliary52.Site, A.Nonempty →
      let X (q : Sample) := later A q; let f (q : Sample) := (Auxiliary52.mass (X q)).toReal * finLift (fun B => attachRate L t 1 B - 1) (X q)
      Integrable f (seedLaw L s t) ∧ (∫ q, ∑' B : {B : Set Auxiliary52.Site // B ∈ clusters (seedConfig A q.1 q.2) ∧ B ≠ X q},
        (mergeRate L (X q) B).toReal * ((Auxiliary52.mass (X q ∪ B)).toReal - (Auxiliary52.mass (X q)).toReal) ∂seedLaw L s t) =
        flowG L t * chiReal L t * ((∫ q, f q ∂seedLaw L s t) + ∫ q, (Auxiliary52.mass (X q)).toReal ∂seedLaw L s t)) :
    (fun {P Q : Prop} (_ : P → Q) => P) @future_volume_error_norms_of_inputs := by
  intro L hL s t hst ht S law later' D P err A hA; let X (x : ℝ) := ∫ q, (Auxiliary52.mass (later A q)).toReal ∂seedLaw L s x.toNNReal
  let Y (x : ℝ) := ∫ q, ∑' B : {B : Set Auxiliary52.Site // B ∈ clusters (seedConfig A q.1 q.2) ∧ B ≠ later A q},
    (mergeRate L (later A q) B).toReal * ((Auxiliary52.mass (later A q ∪ B)).toReal - (Auxiliary52.mass (later A q)).toReal) ∂seedLaw L s x.toNNReal
  have gen := seededScore_hasDerivWithinAt_of_inputs @merger_generator_deriv_offset.{0} hL 1 le_rfl A hA s hst ht; obtain ⟨C,hC⟩ := gen
  obtain ⟨dx, -, cy, -⟩ := hC (fun B => (Auxiliary52.mass B).toReal) (by intro B; simp)
  let I := Icc (s : ℝ) (t : ℝ); let J (x : ℝ) := flowG L x * chiReal L x * P s x.toNNReal (err x.toNNReal) A
  have ht' {x : ℝ} (hx : x ∈ I) : ENNReal.ofReal x < criticalIntensity L := (ENNReal.ofReal_le_ofReal hx.2).trans_lt (by simpa using ht)
  have pos {x : ℝ} (hx : x ∈ I) := Auxiliary774.flowG_pos' hL (s.coe_nonneg.trans hx.1) (ht' hx); have ch {x : ℝ} (hx : x ∈ I) := chiReal_pos (ht' hx)
  have dχ {x : ℝ} (hx : x ∈ I) := (Auxiliary2967.chi_deriv_of_pos (pos hx) (ch hx)).mono (Ici_subset_Ici.mpr s.coe_nonneg)
  have hm (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) : D s b A = chiReal L s / (chiReal L b * A.card) * X b := by
    let a := hA.choose; have ha : a ∈ A := hA.choose_spec
    have hft : ∀ᵐ q ∂seedLaw L s b, Auxiliary52.mass (later A q) < ⊤ := by
      filter_upwards [Auxiliary924.ae_seed_finite hb s A] with q h
      rw [later, Auxiliary57.later_eq_cluster _ _ _ ha]; simpa [Auxiliary52.mass] using h a
    simp only [D, ← posOp_one L s b hA, posOp, Pi.one_apply, mul_one, X, Real.toNNReal_coe,
      ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.toReal_natCast, chiReal_coe]
    exact congrArg (_ * ·) (integral_toReal (Auxiliary52.measurable_mass.comp (Auxiliary52.later_measurable A)).aemeasurable hft).symm
  have pairs (x : ℝ) (hx : x ∈ I) : s ≤ x.toNNReal ∧ x.toNNReal ≤ t :=
    ⟨by exact_mod_cast (show (s : ℝ) ≤ x.toNNReal by rw [Real.coe_toNNReal _ (s.coe_nonneg.trans hx.1)]; exact hx.1),
     by simpa using Real.toNNReal_le_toNNReal hx.2⟩
  have dX (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt X (Y x) (Ici (s : ℝ)) x := by
    have h := dx _ (pairs x hx).1 (pairs x hx).2; rw [Real.coe_toNNReal _ (s.coe_nonneg.trans hx.1)] at h
    exact h
  let m := chiReal L s / A.card; let U (x : ℝ) := m * X x / chiReal L x
  have eqD {x : ℝ} (hx : x ∈ I) : U x = D s x.toNNReal A := by
    have H := hm _ (ht' hx); rw [Real.coe_toNNReal _ (s.coe_nonneg.trans hx.1)] at H
    rw [H]; unfold U m; ring
  have fm {x : ℝ} (hx : x ∈ I) : m * Y x / chiReal L x - flowG L x * chiReal L x ^ 2 * (m * X x / chiReal L x ^ 2) = J x := by
    have H := (condition L hL s x.toNNReal (pairs x hx).1 (ht' hx) A hA).2
    simp only [J,P,err,law,later', smul_eq_mul, Real.coe_toNNReal _ (s.coe_nonneg.trans hx.1)]
    rw [Real.coe_toNNReal _ (s.coe_nonneg.trans hx.1)] at H; unfold m Y X
    rw [H]; have hh := (ch hx).ne'
    have aa : (A.card : ℝ) ≠ 0 := by exact_mod_cast hA.card_pos.ne'
    field_simp
    ring_nf
    rfl
  have dU (x : ℝ) (hx : x ∈ I) : HasDerivWithinAt U (J x) (Ici (s : ℝ)) x := by
    rw [← fm hx]; convert ((dX x hx).const_mul m).div (dχ hx) (ch hx).ne' using 1
    have hh := (ch hx).ne'; field_simp
  have ij : IntervalIntegrable J volume (s : ℝ) t := by
    have hst' : (s : ℝ) ≤ t := hst; have cχ : ContinuousOn (chiReal L) I := fun x hx => (dχ hx).continuousWithinAt.mono Icc_subset_Ici_self
    have cx : ContinuousOn X I := fun x hx => (dX x hx).continuousWithinAt.mono Icc_subset_Ici_self; have cY : ContinuousOn Y I := cy
    have iχ : IntervalIntegrable (fun x => flowG L x * chiReal L x ^ 2) volume (s : ℝ) t := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hst']
      exact intervalIntegral.integrableOn_deriv_right_of_nonneg cχ (fun _ hx => (dχ (Ioo_subset_Icc_self hx)).mono (Ioi_subset_Ici_iff.mpr hx.1.le))
        fun _ hx => mul_nonneg (pos (Ioo_subset_Icc_self hx)).le (sq_nonneg _)
    have c1 := ((continuousOn_const (c := m)).mul cY).div cχ (fun x hx => (ch hx).ne')
    have c2 := ((continuousOn_const (c := m)).mul cx).div (cχ.pow 2) (fun x hx => pow_ne_zero _ (ch hx).ne')
    rw [← intervalIntegrable_congr (f := fun x => m * Y x / chiReal L x - flowG L x * chiReal L x ^ 2 * (m * X x / chiReal L x ^ 2))
      (g := J) (a := (s : ℝ)) (b := (t : ℝ)) (by rw [uIoc_of_le hst']; exact fun x hx => fm (Ioc_subset_Icc_self hx))]
    exact (c1.intervalIntegrable_of_Icc hst').sub (iχ.mul_continuousOn (by rwa [uIcc_of_le hst']))
  have hs := (ENNReal.coe_le_coe.mpr hst).trans_lt ht; refine ⟨(condition L hL s t hst ht A hA).1, ?_, ij, ?_⟩
  · have hder := dU t ⟨hst,le_rfl⟩
    have e : U =ᶠ[𝓝[Ici (s : ℝ)] (t : ℝ)] fun x => D s x.toNNReal A := by
      have sub : ∀ᶠ y : ℝ in 𝓝 (t : ℝ), ENNReal.ofReal y < criticalIntensity L :=
        ENNReal.continuous_ofReal.continuousAt.eventually (gt_mem_nhds (by simpa using ht))
      filter_upwards [self_mem_nhdsWithin, sub.filter_mono nhdsWithin_le_nhds] with x hx hx'
      have H := hm x.toNNReal hx'; rw [Real.coe_toNNReal _ (s.coe_nonneg.trans hx)] at H
      rw [H]; unfold U m; ring
    simpa only [J, Real.toNNReal_coe] using hder.congr_of_eventuallyEq e.symm (eqD ⟨hst, le_rfl⟩).symm
  · rw [intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le (show (s : ℝ) ≤ t from hst)
      (show ContinuousOn U I from fun x hx => (dU x hx).continuousWithinAt.mono Icc_subset_Ici_self)
      (fun _ hx => (dU _ (Ioo_subset_Icc_self hx)).mono (Ioi_subset_Ici_iff.mpr hx.1.le)) ij,
      eqD (x := (t : ℝ)) ⟨hst,le_rfl⟩, eqD (x := (s : ℝ)) ⟨le_rfl,hst⟩, Real.toNNReal_coe, Real.toNNReal_coe]
    have hd := (Auxiliary57.scalar_exterior_formula hL le_rfl hs A hA).2.2
    simp [D, hd, div_self (chiReal_pos (by simpa using hs : ENNReal.ofReal (s : ℝ) < criticalIntensity L)).ne']
/-- The raw generator on a wired seed, including the squared score needed for the single volume mark. -/
private theorem powerFlux {L : ℕ} (hL : 1 ≤ L) (s t : ℝ≥0) (ht : (t : ℝ≥0∞) < criticalIntensity L)
    (A : Finset Site) (hA : A.Nonempty) (p : ℕ) (hp : p = 1 ∨ p = 2) :
    let X := later A; let gain (B : Finset Site) := (if p = 1 then 0 else 2 * (B.card : ℝ≥0∞)) * attachMoment L t B 1 + attachMoment L t B p
    let f (q : Sample) := (finLift gain (X q)).toReal
    Integrable f (seedLaw L s t) ∧ (∫ q, ∑' B : {B : Set Site // B ∈ clusters (seedConfig A q.1 q.2) ∧ B ≠ X q}, (mergeRate L (X q) B).toReal *
        ((Auxiliary52.mass (X q ∪ B)).toReal ^ p - (Auxiliary52.mass (X q)).toReal ^ p) ∂seedLaw L s t) = ∫ q, f q ∂seedLaw L s t := by
  intro X gain f; let μ := seedLaw L s t
  let E (B : Finset Site) := {q | X q = (B : Set Site)}; let a₁ (B : Finset Site) := if p = 1 then 0 else 2 * (B.card : ℝ≥0∞)
  let R (B : Finset Site) (ω : Bond → Bool) (k : ℕ) := ∑' C : clustersOff B ω, Auxiliary52.mass C ^ k * mergeRate L B C
  have mr (B : Finset Site) (k : ℕ) (hk : k = 1 ∨ k = 2) :
      Measurable (fun ω => R B ω k) ∧ (∫⁻ ω, R B ω k ∂percolationMeasure L t) = attachMoment L t B k := by
    rcases hk with rfl|rfl
    · simp only [R,pow_one]; exact ⟨Auxiliary57.measurable_exterior_first_rate L B, Auxiliary57.lintegral_exterior_first_rate_eq_attachMoment L t B⟩
    exact ⟨Auxiliary49.measurable_pair_sum_off L B, Auxiliary49.lintegral_pair_sum_off_eq_attachMoment L t B⟩
  let F (B : Finset Site) (ω : Bond → Bool) := a₁ B * R B ω 1 + R B ω p
  have mf (B) : Measurable (F B) := (measurable_const.mul (mr B 1 (.inl rfl)).1).add (mr B p hp).1
  let Y (q : Sample) := ∑' B : Finset Site, (E B).indicator (fun r => F B (Auxiliary924.seed A r)) q; let T (q : Sample) := finLift gain (X q)
  have hE (B) : MeasurableSet (E B) := (measurableSet_singleton (B : Set Site)).preimage (later_measurable A)
  have hY (B) : Measurable ((E B).indicator (fun q => F B (Auxiliary924.seed A q))) := ((mf B).comp (Auxiliary57.measurable_seedConfig A)).indicator (hE B)
  have sym (q : Sample) (B : Finset Site) (hq : X q = B) (G : Finset Site → Sample → ℝ≥0∞) :
      ∑' D : Finset Site, (E D).indicator (G D) q = G B q := by
    rw [tsum_eq_single B, indicator_of_mem (show q ∈ E B from hq)]
    exact fun D h => indicator_of_notMem (fun h' => h (Finset.coe_inj.mp ((show X q = D from h').symm.trans hq))) _
  have hfin : ∀ᵐ q ∂μ, ∀ x, (cluster (Auxiliary924.seed A q) x).Finite := Auxiliary924.ae_seed_finite ht s A; let a := hA.choose
  have ha : a ∈ A := hA.choose_spec; have hX (q) : X q = cluster (Auxiliary924.seed A q) a := Auxiliary57.later_eq_cluster _ _ _ ha
  have hm : (∫⁻ q, Y q ∂μ) = ∫⁻ q, T q ∂μ := by
    let G (B : Finset Site) (_ : Sample) := gain B
    have hg : T =ᵐ[μ] fun q => ∑' B, (E B).indicator (G B) q := by
      filter_upwards [hfin] with q h
      obtain ⟨B,hB⟩ := (show (X q).Finite by rw [hX]; exact h a).exists_finset_coe
      rw [sym q B hB.symm G]; simp [T,G,← hB,finLift_coe]
    rw [lintegral_congr_ae hg]; unfold Y
    rw [lintegral_tsum fun i => (hY i).aemeasurable, lintegral_tsum fun i =>
      (show Measurable ((E i).indicator (G i)) from measurable_const.indicator (hE i)).aemeasurable]
    refine tsum_congr fun B => ?_; rw [lintegral_indicator (hE B), lintegral_indicator (hE B), setLIntegral_const, mul_comm _ (μ _)]
    have HQ (ω) : F B (closeAt B ω) = F B ω := by unfold F R; rw [Auxiliary49.clustersOff_closeAt]
    have H := cond (L := L) s t hA B (F B) (mf B)
    have hi : (∫⁻ ω, F B ω ∂percolationMeasure L t) = gain B := by
      unfold F; rw [lintegral_add_right _ (mr B p hp).1, lintegral_const_mul _ (mr B 1 (.inl rfl)).1, (mr B 1 (.inl rfl)).2, (mr B p hp).2]
    simpa only [HQ, hi, μ, E, X, G] using H
  have hTf : (∫⁻ q, T q ∂μ) < ⊤ := by
    have mm : Measurable (fun q => Auxiliary52.mass (X q)) := measurable_mass.comp (later_measurable A)
    refine lt_of_le_of_lt (b := ∫⁻ q, Auxiliary52.mass (X q) ^ 2 * (2 * volumeMoment L t 1) + Auxiliary52.mass (X q) * volumeMoment L t p ∂μ)
      (lintegral_mono_ae ?_) ?_
    · filter_upwards [hfin] with q h
      obtain ⟨B,hB⟩ := (show (X q).Finite by rw [hX]; exact h a).exists_finset_coe
      simp only [T, ← hB, finLift_coe, Auxiliary52.mass, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,gain]
      refine add_le_add ((mul_le_mul' (show a₁ B ≤ 2 * B.card by unfold a₁; split <;> simp)
        (Auxiliary49.attachMoment_le hL t B 1)).trans_eq ?_) (Auxiliary49.attachMoment_le hL t B p)
      ring
    · erw [lintegral_add_right _ (show Measurable (fun q => Auxiliary52.mass (X q) * volumeMoment L t p) from mm.mul measurable_const), lintegral_mul_const _ (mm.pow_const 2), lintegral_mul_const _ mm]
      have ff (i) : (∫⁻ q, Auxiliary52.mass (X q) ^ (i+1) ∂μ) < ⊤ := Auxiliary63.later_power_finite L s t ht A i
      exact ENNReal.add_lt_top.mpr ⟨ENNReal.mul_lt_top (ff 1) (ENNReal.mul_lt_top (by norm_num) (volumeMoment_lt_top ht _)),
        ENNReal.mul_lt_top (by simpa using ff 0) (volumeMoment_lt_top ht _)⟩
  have my : Measurable Y := Measurable.tsum hY; have mt : Measurable T := (meas_finLift _).comp (later_measurable A)
  have hYf : (∫⁻ q, Y q ∂μ) < ⊤ := by rwa [hm]
  have eq : (∫ q, (Y q).toReal ∂μ) = ∫ q, (T q).toReal ∂μ := by
    rw [integral_toReal my.aemeasurable (ae_lt_top my hYf.ne), integral_toReal mt.aemeasurable (ae_lt_top mt hTf.ne), hm]
  refine ⟨integrable_toReal_of_lintegral_ne_top mt.aemeasurable hTf.ne, Eq.trans (integral_congr_ae ?_) eq⟩
  · filter_upwards [hfin, ae_lt_top my hYf.ne] with q h hy
    obtain ⟨B,hB⟩ := (show (X q).Finite by rw [hX]; exact h a).exists_finset_coe
    have hh := (hX q).symm.trans hB.symm; have hf : Y q = F B (Auxiliary924.seed A q) := sym q B hB.symm (fun D r => F D (Auxiliary924.seed A r))
    rw [hf] at hy ⊢; unfold F at hy ⊢
    simp only [R, ← ENNReal.tsum_mul_left, ← tsum_add] at hy ⊢
    rw [ENNReal.tsum_toReal_eq (fun C => (le_tsum _ C).trans_lt hy |>.ne)]; rw [← hB, ← off hh]
    refine tsum_congr fun C => ?_
    have hdis := (Auxiliary57.clustersOff_disjoint_seed B (Auxiliary924.seed A q)
      (show C.val ∈ clustersOff B (Auxiliary924.seed A q) by rw [← off hh]; exact C.property)).symm
    have hcf : C.val.Finite := by obtain ⟨i,hi⟩ := C.property.1; rw [← hi]; exact h i
    rw [Auxiliary52.mass, Auxiliary52.mass, Set.encard_union_eq hdis, ENat.toENNReal_add, ENNReal.toReal_add (by simp) (by simpa using hcf)]
    have hm : Auxiliary52.mass C.val ≠ ⊤ := by simp [Auxiliary52.mass, hcf]
    have hr : mergeRate L B C.val ≠ ⊤ := (Auxiliary57.mergeRate_lt_top L B C.val).ne
    have hb : a₁ B ≠ ⊤ := by unfold a₁; split <;> simp [ENNReal.mul_eq_top]
    rw [ENNReal.toReal_add (ENNReal.mul_ne_top hb (ENNReal.mul_ne_top (ENNReal.pow_ne_top hm) hr)) (ENNReal.mul_ne_top (ENNReal.pow_ne_top hm) hr)]
    rcases hp with rfl | rfl <;> simp [a₁,Auxiliary52.mass] <;> ring

private theorem flux : (fun {A B : Prop} (_ : A → B) => A) terminal := by
  intro L hL s t _ ht A hA X f; let μ := seedLaw L s t
  let T (q : Sample) := finLift (fun B => attachMoment L t B 1) (X q)
  have hfin : ∀ᵐ q ∂μ, ∀ x, (cluster (Auxiliary924.seed A q) x).Finite := Auxiliary924.ae_seed_finite ht s A; let a := hA.choose
  have ha : a ∈ A := hA.choose_spec; have hX (q) : X q = cluster (Auxiliary924.seed A q) a := Auxiliary57.later_eq_cluster _ _ _ ha
  have hmass : (∫⁻ q, Auxiliary52.mass (X q) ∂μ) < ⊤ := by
    simpa only [Nat.zero_add, pow_one] using! Auxiliary63.later_power_finite L s t ht A 0
  have hf := powerFlux hL s t ht A hA 1 (.inl rfl); simp only [ite_true, zero_mul, zero_add, pow_one] at hf
  have it : Integrable (fun q => (T q).toReal) μ := hf.1; have hst : ENNReal.ofReal (t : ℝ) < criticalIntensity L := by simpa using ht
  have hG := Auxiliary774.flowG_pos' hL t.coe_nonneg hst
  have hc := chiReal_pos hst; let w := flowG L t * chiReal L t
  have he : f =ᵐ[μ] fun q => (T q).toReal / w - (Auxiliary52.mass (X q)).toReal := by
    filter_upwards [hfin] with q h
    obtain ⟨B,hB⟩ := (show (X q).Finite by rw [hX]; exact h a).exists_finset_coe
    have hn : (B.card : ℝ) ≠ 0 := by
      have ha' : a ∈ B := show a ∈ (B : Set Site) by rw [hB,hX]; exact mem_cluster_self _ _
      exact_mod_cast (Finset.card_pos.mpr ⟨a,ha'⟩).ne'
    simp only [f,T,← hB,finLift_coe,attachRate,volumeMoment_one, ← chiReal_coe,Auxiliary52.mass,
      Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,w]
    field_simp
  have im : Integrable (fun q => (Auxiliary52.mass (X q)).toReal) μ :=
    integrable_toReal_of_lintegral_ne_top (measurable_mass.comp (later_measurable A)).aemeasurable hmass.ne
  refine ⟨(((it.div_const w).sub im).congr he.symm),hf.2.trans ?_⟩; change (∫ q, (T q).toReal ∂μ) = w * ((∫ q, f q ∂μ) + _)
  rw [integral_congr_ae he, integral_sub (it.div_const w) im, sub_add_cancel, integral_div]; exact (mul_div_cancel₀ _ (mul_pos hG hc).ne').symm

/-- Terminal derivative and integrated identity, in the exact form required by the first premise of
the future volume error norm estimate. -/
theorem terminalDerivative : (fun {A B : Prop} (_ : A → B) => A) @future_volume_error_norms_of_inputs := terminal flux

end
end Auxiliary1098
end Z6
