module

public import Mathlib
public import Z6.Proofs.DecoratedCycleFourMarkCapAndTailAux
public import Z6.Proofs.DecoratedCycleFourMarkCapAndTailAux2
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.TripleContactPairMoments
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux3
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Defs.Sec7
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Proofs.CycleGeneratorRootResidualBoundAux
import Z6.Proofs.OddFirstCycleSmallRateBoundaryAux
import all Z6.Proofs.GenuineParityIdentificationMass
import all Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux

import Z6.Assembly.BoxTruncation
import Z6.Assembly.ExplorationScore
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Assembly.FutureVolumeExteriorFormula
import Z6.Assembly.FutureVolumeSemigroupMean
import Z6.Assembly.FutureVolumeSprinkling
import Z6.Assembly.FutureWiredSeedTupleDomination
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Assembly.MomentGenerator
import Z6.Assembly.NormalizedVolumeMomentEvolution
import Z6.Assembly.PhiBounds
import Z6.Assembly.PhiTimeDerivativeRayleigh
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.FutureFourierMarkTransport
import Z6.Evolution.FutureSeedMomentRemainderPairs
import Z6.Evolution.FutureSeedPairMassError
import Z6.Evolution.FutureSeedVolumeMomentBound
import Z6.Evolution.FutureVolumeErrorNorms
import Z6.Evolution.FutureVolumePairMomentUpper
import Z6.Evolution.FutureVolumeTransport
import Z6.Evolution.FutureWiredSeedPairComparison
import Z6.Evolution.Generator
import Z6.Evolution.StoppedCrudeVolumeMomentInduction
import Z6.Evolution.StoppedFutureVolumeMarks
import Z6.Evolution.StoppedLowNormalizedVolumeMoments
public import Z6.Evolution.StoppedNormalizedVolumeMoments
import Z6.Evolution.StoppedPairVolumeMomentBounds
import Z6.Evolution.StoppedRefinedPairVolumeMomentBound
import Z6.Evolution.StoppedTreeNormalizedVolumeBound
import Z6.Evolution.StoppedVolumeMomentFinalInduction
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.FutureVolumeTerminalDerivative
import Z6.Proofs.StoppedSingleFutureVolumeMarkEvolution
import Z6.Assembly.StoppedScaleWindow
import all Z6.Proofs.EntryDeletionIncrementKernel
import all Z6.Proofs.GenuineGraphLeafSumsAndTruncation
import Z6.Proofs.ContinuationFiniteCatalogueChoiceOrderAux
import Z6.Proofs.JoiningPairMomentsAndPowerTails
import Z6.Proofs.PivotalPairAllPowerTail
import Z6.Proofs.SelectingContactPivotalVolumeTail
import Z6.Proofs.ResolvedOneContactPolynomialMomentsAux2

/-! # Four-mark reduction -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
open Auxiliary1457

namespace Auxiliary1457

theorem stoppedVolumeData :
    (fun {P Q : Prop} (_ : P → Q) => Q) @stopped_normalized_volume_moments_of_inputs := by
  have h_future_volume_error_norms := future_volume_error_norms_of_inputs
    @future_volume_terminal_derivative @future_volume_semigroup_mean @future_volume_sprinkling
    @moment_generator
  have h_future_fourier_mark_transport := fun L hL s t => @future_fourier_mark_transport_of_inputs
    @future_volume_terminal_derivative @phi_time_derivative_rayleigh @future_volume_semigroup_mean
    @phi_bounds L hL s t
  have h_future_volume_transport := future_volume_transport_of_inputs
    @future_volume_semigroup_mean @future_volume_sprinkling @future_volume_terminal_derivative
    h_future_volume_error_norms h_future_fourier_mark_transport
  have h_future_distinct_seed_mean_mass := fun L hL s t => @future_distinct_seed_mean_mass_of_inputs
    @moment_generator L hL s t
  have h_future_seed_pair_mass_error := future_seed_pair_mass_error_of_inputs
    @future_wired_seed_tuple_domination h_future_distinct_seed_mean_mass h_future_volume_transport
    @moment_generator stopped_scale_window
  have h_future_wired_seed_pair_comparison := future_wired_seed_pair_comparison_of_inputs
    @future_wired_seed_tuple_domination h_future_distinct_seed_mean_mass h_future_seed_pair_mass_error
  have h_stopped_future_volume_marks := stopped_future_volume_marks_of_inputs
    stopped_scale_window h_future_volume_transport
  have h_future_volume_pair_moment_upper := future_volume_pair_moment_upper_of_inputs
    h_future_wired_seed_pair_comparison h_stopped_future_volume_marks
  have h_stopped_tree_normalized_volume_bound := stopped_tree_normalized_volume_bound_of_inputs
    @exploration_score stopped_scale_window
  have h_future_seed_volume_moment_bound := future_seed_volume_moment_bound_of_inputs
    @future_volume_exterior_formula @future_volume_sprinkling stopped_scale_window
    h_stopped_tree_normalized_volume_bound
  have h_future_seed_moment_remainder_pairs := future_seed_moment_remainder_pairs_of_inputs
    h_future_seed_volume_moment_bound @first_second_attach_rate_bounds @moment_generator
    stopped_scale_window
  have h_stopped_pair_volume_moment_bounds := stopped_pair_volume_moment_bounds_of_inputs
    h_future_volume_pair_moment_upper h_future_seed_volume_moment_bound
    h_future_seed_moment_remainder_pairs h_future_volume_transport stopped_scale_window
  have h_stopped_crude_volume_moment_induction := stopped_crude_volume_moment_induction_of_inputs
    @normalized_volume_moment_evolution h_stopped_pair_volume_moment_bounds stopped_scale_window
  have h_stopped_low_normalized_volume_moments := stopped_low_normalized_volume_moments_of_inputs
    @normalized_volume_moment_evolution @first_second_attach_rate_bounds stopped_scale_window
    @marked_attachment_means @moment_generator h_stopped_crude_volume_moment_induction
  have h_stopped_single_future_volume_mark_evolution := stopped_single_future_volume_mark_evolution_of_inputs.{0}
    @merger_generator_deriv h_future_volume_transport h_stopped_low_normalized_volume_moments
    stopped_scale_window h_stopped_future_volume_marks @box_truncation
    @subcritical_uniform_integrability
  have h_stopped_refined_pair_volume_moment_bound := stopped_refined_pair_volume_moment_bound_of_inputs
    h_stopped_single_future_volume_mark_evolution h_future_volume_pair_moment_upper
    h_future_seed_volume_moment_bound h_future_seed_moment_remainder_pairs @moment_generator
    stopped_scale_window
  have h_stopped_volume_moment_final_induction := stopped_volume_moment_final_induction_of_inputs
    h_stopped_refined_pair_volume_moment_bound @normalized_volume_moment_evolution
    h_stopped_low_normalized_volume_moments stopped_scale_window
  exact stopped_normalized_volume_moments_of_inputs h_stopped_volume_moment_final_induction

-- The shape sum and the resolved bracket have the same unnormalized shape marginal.
theorem shape_pair_eq {L : ℕ} {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (F : Set Site → Set Site → ℝ≥0∞) :
    Auxiliary1205.pair L β (fun A B => F A B) =
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          (A.encard : ℝ≥0∞) * (B.val.encard : ℝ≥0∞) * mergeRate L A B * F A B) := by
  let f (A : Finset Site) (B : Set Site) :=
    if B.Finite then (B.encard : ℝ≥0∞) * mergeRate L A B * F A B else 0
  let row (A : Finset Site) (ω : Bond → Bool) := ∑' B : clustersOff A ω, f A B
  have hrow (A : Finset Site) (ω : Bond → Bool) :
      row A ω = ∑' B : Finset Site, if (B : Set Site) ∈ clustersOff A ω then
        (B.card : ℝ≥0∞) * mergeRate L A B * F A B else 0 := by
    dsimp only [row]
    rw [Auxiliary45.tsum_clustersOff_eq_finset A ω (f A) (fun B hB => ite_eq_right hB)]
    exact tsum_congr fun B => by simp [Set.indicator_apply, f, Set.encard_coe_eq_coe_finsetCard]
  have hm (A : Finset Site) : Measurable (row A) := by
    rw [funext (hrow A)]
    exact Measurable.tsum fun B => Measurable.ite (Auxiliary45.measurableSet_mem_clustersOff A B)
      measurable_const measurable_const
  let V (A : Set Site) (B : Set Site) := if B.Finite then F A B else 0
  have he (A : Finset Site) : Auxiliary468.row L V A = row A := by
    funext ω
    refine tsum_congr fun B => ?_
    by_cases hB : B.val.Finite <;> simp [V, f, hB]
  have hz := Auxiliary468.condition_row hβ V (fun A => by rw [he]; exact hm A)
  have hb : (∫⁻ ω, finLift (fun A => ∫⁻ η, row A η ∂percolationMeasure L β)
      (cluster ω 0) ∂percolationMeasure L β) = Auxiliary1205.pair L β (fun A B => F A B) := by
    rw [lintegral_comp_cluster_eq_tsum hβ, Auxiliary1205.pair]
    refine tsum_congr fun A => ?_
    rw [finLift_coe, Auxiliary93.rootProb]
    simp_rw [hrow A, Auxiliary93.shape_lintegral L β A]
    exact congrArg (_ * ·) (tsum_congr fun B => by unfold Auxiliary93.edge; ring)
  rw [show (∫⁻ ω, finLift (fun A => ∫⁻ η, Auxiliary468.row L V A η ∂percolationMeasure L β)
      (cluster ω 0) ∂percolationMeasure L β) = _ by simp_rw [he]; exact hb] at hz
  refine hz.trans ?_
  unfold rootBracket
  apply lintegral_congr_ae
  filter_upwards [Auxiliary45.ae_all_clusters_finite hβ] with ω hω
  apply congrArg (· / _)
  refine tsum_congr fun B => ?_
  obtain ⟨x, hx⟩ := B.property.1
  unfold V
  rw [ite_eq_left (hx ▸ hω x)]

theorem pivotal_mark_moment {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hb : 1 / 2 ≤ (β : ℝ)) (hG : 0 < flowG L β)
    (hχ : 0 < chiReal L β) (hζ : 0 < zetaReal L β) {M B : ℝ} (hB : 0 < B)
    (hBM : flowB L β ≤ M) (m : ℕ) {Cp : ℝ}
    (hp : 0 < Cp)
    (hvol : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ (m+1)) ≤
      ENNReal.ofReal B)
    (hpiv : ∀ U : Finset Site, ∀ u : Site,
      (∫⁻ ω, ∑' v : clusterOff U ω u,
        ENNReal.ofReal (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ m)
        ∂percolationMeasure L β) ≤
        ENNReal.ofReal (Cp * zetaReal L β ^ ((m : ℝ) / 2)) * susceptibility L β *
          (1 + volumeBiased L β (fun D =>
            ((D.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (m + 1))) ^ (1 / 2 : ℝ)) :
    Auxiliary366.oneContact L β (fun ω _ _ x v =>
      ENNReal.ofReal ((pivotalDist ω x v : ℝ) / clockScale L β) ^ m) ≤
      ENNReal.ofReal (((2 * |M|) ^ m * Cp * (1 + B) ^ (1 / 2 : ℝ)) / flowG L β) := by
  let a := switchingFactor L β
  let G := flowG L β
  let χ := chiReal L β
  let D := (β : ℝ) * G * χ
  let C := (2 * |M|) ^ m * Cp * (1 + B) ^ (1 / 2 : ℝ)
  have hD : 0 < D := by unfold D; positivity
  have ha : 0 < a := div_pos (entryJ_pos hL)
    (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by linarith) (entryJ_pos hL))))
  have hn : 0 < clockScale L β := div_pos (mul_pos hG hχ) ha
  have hEq : (β : ℝ) * a * clockScale L β = D := by
    change (β : ℝ) * a * (G * χ / a) = _
    unfold D
    field_simp
  have hz : (1 + volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) /
      ENNReal.ofReal (zetaReal L β)) ^ (m+1))) ^ (1 / 2 : ℝ) ≤
      ENNReal.ofReal ((1+B) ^ (1/2 : ℝ)) := by
    rw [← ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
      ENNReal.ofReal_add zero_le_one hB.le, ENNReal.ofReal_one, Auxiliary1005.zbound hβ hζ rfl m]
    gcongr
    simpa only [show m + 2 - 1 = m + 1 by omega] using hvol
  have hh : ∀ (A : Finset Site) (x : Site), x ∉ A →
      (∫⁻ ω, ∑' v : clusterOff A ω x, ENNReal.ofReal
        ((pivotalDist (closeAt A ω) x v : ℝ) / clockScale L β) ^ (m : ℝ)
        ∂percolationMeasure L β) ≤ susceptibility L β * ENNReal.ofReal C := by
    intro A x _
    simp only [ENNReal.rpow_natCast]
    rw [Auxiliary1005.red3 L β A x a _ hn ha (by rwa [hEq]) m, hEq]
    have hbound := (hpiv A x).trans (mul_le_mul_right hz
      (ENNReal.ofReal (Cp * zetaReal L β ^ ((m : ℝ) / 2)) * susceptibility L β))
    refine (mul_le_mul_right hbound (ENNReal.ofReal (D⁻¹ ^ m))).trans ?_
    have hR := Auxiliary1005.real_bound (m := m) hζ hG hχ hb hBM
    calc
      _ = susceptibility L β *
          (ENNReal.ofReal (D⁻¹ ^ m) * ENNReal.ofReal (Cp * zetaReal L β ^ ((m : ℝ) / 2)) *
            ENNReal.ofReal ((1+B) ^ (1/2 : ℝ))) := by ring
      _ ≤ _ := by
        apply mul_le_mul_right
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
        apply ENNReal.ofReal_le_ofReal
        calc
          _ = (D⁻¹ ^ m * zetaReal L β ^ ((m : ℝ) / 2)) * Cp * (1+B) ^ (1/2 : ℝ) := by ring
          _ ≤ _ := by unfold C; gcongr
  have hS : susceptibility L β = ENNReal.ofReal χ := by
    rw [show χ = (susceptibility L β).toReal from chiReal_coe L β,
      ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  unfold Auxiliary366.oneContact
  simp_rw [← ENNReal.rpow_natCast]
  rw [Auxiliary1197.single_eq_marked hβ (clockScale L β) (fun x => x ^ (m : ℝ))]
  refine (ENNReal.div_le_div_right (Auxiliary1005.key L hL β hβ _ m C hh) _).trans_eq ?_
  rw [hS, ← ENNReal.ofReal_mul hχ.le, ← ENNReal.ofReal_mul hχ.le,
    ← ENNReal.ofReal_div_of_pos (by positivity)]
  congr 1
  dsimp only [C, G, χ]
  field_simp [hG.ne', hχ.ne']

theorem unrestricted_two_contact_tail (r : ℕ) (hr : 2 ≤ r) (ν Q : ℝ)
    (hν : 0 < ν) (hQ : 0 < Q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ B > (0 : ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T,
      EntryHistory L δ M c₀ K K' T → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ m : ℕ, m ≤ 1 →
          Auxiliary366.contactBracket L β (tailTest L β r (flowLambda L β ^ (-ν)) m) ≤
            ENNReal.ofReal (B * flowLambda L β ^ Q) := by
  let p : ℝ := (Q + 1) / ν
  have hp : 0 ≤ p := by unfold p; positivity
  have hνp : ν * p = Q + 1 := by unfold p; field_simp [hν.ne']
  obtain ⟨k, hk⟩ := exists_nat_ge ((r : ℝ) + 1 + p)
  let n := k + 1
  let j := 2 * n
  have hn : 1 ≤ n := by unfold n; omega
  have hj : 1 ≤ j := by unfold j; omega
  have hnj : n ≤ j := by unfold j; omega
  have hjr : (r : ℝ) + 1 + p ≤ j := hk.trans (by exact_mod_cast (show k ≤ j by unfold j n; omega))
  obtain ⟨B, hB, Lv, hv⟩ := stoppedVolumeData (j+2) δ M c₀ K K' hc₀ hc₀₁
  obtain ⟨Cp, hCp, hpiv⟩ := Auxiliary1098.pivotal j
  obtain ⟨Kr, hKr, hrate⟩ := Auxiliary1205.pair_score n hn
  obtain ⟨cg, hcg, _, _, _, _, _, _, Lg, hg⟩ :=
    stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀₁
  let V := Kr * B * M ^ j
  let H := (2 * |M|) ^ j * Cp * (1 + B) ^ (1 / 2 : ℝ)
  let S := (5 : ℝ) ^ ((j : ℝ) - 1) * (1 + B + B + V + H)
  have hV : 0 ≤ V := by unfold V j; rw [pow_mul]; positivity
  have hS : 0 < S := by unfold S H; positivity
  let C := (2 : ℝ) ^ (r - 2) * 2 * (S / cg)
  refine ⟨C, by unfold C; positivity, max (max Lv Lg) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T hist β hβ hs hT m hm
  obtain ⟨⟨hLv, hLg⟩, hL₁, hLc⟩ := by simpa only [max_le_iff] using hL
  let lam := flowLambda L β
  let G := flowG L β
  let χ := chiReal L β
  let ζ := zetaReal L β
  let μ := Auxiliary366.marksLaw L β (clockScale L β)
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hs' : entryS0 L / 2 ≤ flowTime L β := by linarith [Auxiliary269.one_le_entryS0 hL₁]
  obtain ⟨hl, hl₁⟩ := Auxiliary242.lambda_le_one hL₁ hLc hist hβ hs hT
  obtain ⟨hG, hχ, _, _, _, hclock, hBM, _, _⟩ := Auxiliary530.stopped_facts hL₁ hist hc₀ hβ hs hT
  have hζ : 0 < ζ := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hhalf := (hg L hLg T hist).2.2 β hβ hs' hT
  have hglo : cg * lam ≤ G := by
    refine (mul_le_mul_of_nonneg_left ?_ hcg.le).trans hhalf.2.2.2.1
    simpa only [Real.rpow_one] using
      Real.rpow_le_rpow_of_exponent_ge hl hl₁ (by norm_num : (0.287:ℝ) ≤ 1)
  have hscale : ζ ≤ (M * (G * χ))^2 := by
    unfold flowB flowV at hBM
    rw [Real.sqrt_div hζ.le, Real.sqrt_sq hχ.le, div_le_iff₀ hG, div_le_iff₀ hχ, mul_assoc] at hBM
    exact (Real.sqrt_le_iff.mp hBM).2
  have hM : 0 < M := by linarith [hist.1.2.2.1]
  have vol (i : ℕ) (hi : i ≤ j+1) :
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)^i) ≤ ENNReal.ofReal B := by
    obtain ⟨_, h₁, h₂⟩ := hv L hLv T hist β hβ hs hT (i+1) (by omega) (by omega)
    rw [show i = i + 1 - 1 by omega, h₂]
    exact ENNReal.ofReal_le_ofReal h₁
  have rate := Auxiliary1205.rate_moment hL₁ hβ hG hM hKr hB hscale n (hrate hL₁ hhalf.1 hβ)
    (hv L hLv T hist β hβ hs hT (n+1) (by omega) (by omega)).2.1
  have clock := pivotal_mark_moment hL₁ hβ hhalf.1 hG hχ hζ hB hBM j hCp
    (vol _ le_rfl) (hpiv L hL₁ β hβ hs' j hj le_rfl)
  have sreal : susceptibility L β = ENNReal.ofReal χ := by
    rw [show χ = _ from chiReal_coe L β, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have norm_bound (X : ℝ≥0∞) (D : ℝ) (hD : 0 ≤ D)
      (h : X ≤ susceptibility L β ^ 2 * ENNReal.ofReal D) :
      X / ENNReal.ofReal (G * χ ^ 2) ≤ ENNReal.ofReal (D / G) := by
    refine (ENNReal.div_le_div_right h _).trans_eq ?_
    rw [sreal, ← ENNReal.ofReal_pow hχ.le, ← ENNReal.ofReal_mul (pow_nonneg hχ.le _),
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    change χ ^ 2 * D / (G * χ ^ 2) = D / G
    exact (div_eq_div_iff (mul_ne_zero hG.ne' (pow_ne_zero _ hχ.ne')) hG.ne').2 (by ring)
  have shape (F : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ → ℝ≥0∞) (hF : Measurable F) :
      (∫⁻ z, F (z.1, z.2.1, z.2.2.1) ∂μ) =
        Auxiliary1205.pair L β (fun A B => F (ENNReal.ofReal (Auxiliary1205.Z L β A),
          ENNReal.ofReal (Auxiliary1205.Z L β B), ENNReal.ofReal (Auxiliary1205.Y L β A B))) /
          ENNReal.ofReal (G * χ ^ 2) := by
    let F' (A B : Set Site) := F ((A.encard : ℝ≥0∞) / ENNReal.ofReal ζ,
      (B.encard : ℝ≥0∞) / ENNReal.ofReal ζ, mergeRate L A B / ENNReal.ofReal (G * χ))
    have hf : Measurable (fun z : Auxiliary366.Marks => F (z.1, z.2.1, z.2.2.1)) :=
      hF.comp (measurable_fst.prodMk (measurable_snd.fst.prodMk measurable_snd.snd.fst))
    change (∫⁻ z, F (z.1,z.2.1,z.2.2.1) ∂Auxiliary366.marksLaw L β (clockScale L β)) = _
    rw [Auxiliary366.marks_integral hβ (clockScale L β) (fun z => F (z.1,z.2.1,z.2.2.1)) hf]
    change Auxiliary366.oneContact L β (fun _ A B _ _ => F' A B) = _
    rw [Auxiliary366.oneContact_base, ← shape_pair_eq hβ F']
    congr 1
    apply congrArg (Auxiliary1205.pair L β)
    funext A B
    simp only [F', Auxiliary1205.Z, Auxiliary1205.Y, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.ofReal_div_of_pos (mul_pos hG hχ),
      ENNReal.ofReal_toReal (ne_top_of_le_ne_top (ENNReal.natCast_ne_top _)
        (Auxiliary243.mergeRate_le_card hL₁ A B))]
    rw [ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_div_of_pos hζ,
      ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
  have h₀ : (∫⁻ _ : Auxiliary366.Marks, (1 : ℝ≥0∞) ∂μ) ≤ ENNReal.ofReal (1 / G) := by
    rw [show (∫⁻ _ : Auxiliary366.Marks, (1 : ℝ≥0∞) ∂μ) =
        (∫⁻ z, (fun _ : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => (1 : ℝ≥0∞)) (z.1,z.2.1,z.2.2.1) ∂μ) from rfl,
      shape _ measurable_const]
    apply norm_bound _ 1 (by norm_num)
    rw [ENNReal.ofReal_one, mul_one, pow_two]
    exact (Auxiliary1205.first hL₁ β (fun _ => 1)).trans
      (by simp [Auxiliary1205.avg, Auxiliary93.root_mass_total hβ])
  let W (A : Finset Site) := ENNReal.ofReal (Auxiliary1205.Z L β A) ^ j
  have hW : Auxiliary1205.avg L β W ≤ susceptibility L β * ENNReal.ofReal B :=
    Auxiliary1205.avg_vol hβ (vol _ (by omega))
  have h₁ : (∫⁻ z, z.1 ^ (j : ℝ) ∂μ) ≤ ENNReal.ofReal (B / G) := by
    simp only [ENNReal.rpow_natCast]
    rw [shape (fun x => x.1 ^ j) (by fun_prop)]
    exact norm_bound _ B hB.le ((Auxiliary1205.first hL₁ β W).trans (by rw [pow_two, mul_assoc]; gcongr))
  have h₁' : (∫⁻ z, z.2.1 ^ (j : ℝ) ∂μ) ≤ ENNReal.ofReal (B / G) := by
    simp only [ENNReal.rpow_natCast]
    rw [shape (fun x => x.2.1 ^ j) (by fun_prop)]
    have h := Auxiliary1205.second hL₁ β W (fun A z => by
      simp only [W, Auxiliary1205.Z, Finset.card_image_of_injective _ (add_left_injective z)])
    exact norm_bound _ B hB.le (h.trans (by rw [pow_two, mul_assoc]; gcongr))
  have h₂ : (∫⁻ z, z.2.2.1 ^ (j : ℝ) ∂μ) ≤ ENNReal.ofReal (V / G) := by
    simp only [ENNReal.rpow_natCast]
    rw [shape (fun x => x.2.2 ^ j) (by fun_prop)]
    exact norm_bound _ V hV rate
  have h₃ (i : Fin 1) : (∫⁻ z, z.2.2.2 i ^ (j : ℝ) ∂μ) ≤ ENNReal.ofReal (H / G) := by
    rw [Auxiliary366.marks_integral hβ _ _ (by fun_prop)]
    simpa only [Auxiliary366.marks, ENNReal.rpow_natCast] using clock
  have htail := Auxiliary1006.tail_bound 1 (μ.map Auxiliary1197.regroup) lam ν (r + 1) 0 p j G 0 hl
    (by positivity) le_rfl hp (by simpa using hjr) (by exact_mod_cast hj) _ _ _ _
    ((Auxiliary1197.group_pair μ (f := fun _ => 1) measurable_const).trans_le h₀)
    ((Auxiliary1197.group_pair μ (f := fun x => x.1 ^ (j : ℝ)) (by fun_prop)).trans_le h₁)
    ((Auxiliary1197.group_pair μ (f := fun x => x.2.1 ^ (j : ℝ)) (by fun_prop)).trans_le h₁')
    ((Auxiliary1197.group_pair μ (f := fun x => x.2.2 ^ (j : ℝ)) (by fun_prop)).trans_le h₂)
    (fun i => (Auxiliary1197.group_single μ i (f := fun x => x ^ (j : ℝ)) (by fun_prop)).trans_le (h₃ i))
  have hH : 0 ≤ H := by unfold H; positivity
  have htail' : (∫⁻ z in {z | ENNReal.ofReal (lam ^ (-ν)) < Auxiliary366.markSize z},
      Auxiliary366.markSize z ^ r * z.2.2.1 ∂μ) ≤ ENNReal.ofReal ((S / cg) * lam ^ Q) := by
    have ht := Auxiliary1197.tail_transport μ G r 1 0 hG.le (by positivity) zero_le_one
      (ENNReal.ofReal (lam ^ (-ν)))
    have he := Auxiliary1006.assemble 1 (lam ^ (ν*p)) 1 j (1/G) (B/G) (V/G) (H/G)
      (Real.rpow_nonneg hl.le _) zero_le_one (by exact_mod_cast hj)
      (by positivity) (by positivity) (div_nonneg hV hG.le) (div_nonneg hH hG.le)
    simp only [ENNReal.rpow_natCast, ENNReal.rpow_one, Real.rpow_zero,
      ENNReal.ofReal_one, mul_one, ENNReal.rpow_zero] at ht
    simp only [Real.rpow_zero, ENNReal.rpow_zero, ENNReal.ofReal_one, mul_one] at htail
    have hscalar : lam ^ (ν * p) * 1 * (((1 + 4 : ℕ) : ℝ) ^ ((j : ℝ)-1) *
        (1/G + B/G + B/G + V/G + (1 : ℕ) * (H/G))) ≤ (S / cg) * lam ^ Q := by
      norm_num only [Nat.reduceAdd, Nat.cast_ofNat, Nat.cast_one, one_mul]
      rw [hνp, Real.rpow_add hl, Real.rpow_one]
      calc
        _ = (lam * (S / G)) * lam ^ Q := by unfold S; ring
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hl.le _)
          rw [show lam * (S / G) = (lam * S) / G by ring, div_le_div_iff₀ hG hcg]
          nlinarith [mul_le_mul_of_nonneg_right hglo hS.le]
    have hfirst := ht.trans (htail.trans ((by simpa only [ENNReal.ofReal_one, mul_one] using he :
      _ = _).trans_le (ENNReal.ofReal_le_ofReal hscalar)))
    simpa only [Auxiliary366.markSize, ENNReal.rpow_natCast, ENNReal.rpow_one, neg_zero, Real.rpow_zero, ENNReal.ofReal_one,
      mul_one] using hfirst
  refine (tail_reduction hr (hm.trans (by decide)) hζ hclock hG hχ _
    (Real.rpow_nonneg hl.le _) htail' hβ).trans_eq ?_
  unfold C
  rw [mul_assoc, ← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_pow (by norm_num),
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  ring

def insertMark {g : ContactGraph} (a : Fin g.n → ℕ) (j : Fin g.n) (i : Fin g.n) :=
  a i + if i = j then 1 else 0

theorem sum_insertMark {g : ContactGraph} (a : Fin g.n → ℕ) (j : Fin g.n) :
    ∑ i, insertMark a j i = (∑ i, a i) + 1 := by
  simp [insertMark, Finset.sum_add_distrib]

theorem inserted_raw {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {root : Fin g.n}
    (law η) (a : Fin g.n → ℕ) (j : Fin g.n) (hζ : 0 < zetaReal L β)
    (f : (Fin g.n → Finset Site) → ℝ≥0∞) :
    exposureSum L β g root law η a
      (fun _ A _ _ => ENNReal.ofReal (normalizedVolume L β (A j)) * f A) =
    exposureSum L β g root law η (insertMark a j) (fun _ A _ _ => f A) /
      ENNReal.ofReal (zetaReal L β) := by
  let ζ := ENNReal.ofReal (zetaReal L β)
  have hζ₀ : ζ ≠ 0 := (ENNReal.ofReal_pos.mpr hζ).ne'
  unfold exposureSum
  rw [div_eq_mul_inv, ← lintegral_mul_const' _ _ (ENNReal.inv_ne_top.mpr hζ₀)]
  apply lintegral_congr fun ω => ?_
  rw [← ENNReal.tsum_mul_right]
  apply tsum_congr
  intro A
  rw [Auxiliary164.label_identity L g a _ A (fun B => ENNReal.ofReal (normalizedVolume L β (B j)) * f B),
    Auxiliary164.label_identity L g (insertMark a j) _ A f]
  split_ifs
  · have hcard : ENNReal.ofReal (normalizedVolume L β (A j)) =
        (A j).card / ζ := by
      rw [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
        ENNReal.toReal_natCast, ENNReal.ofReal_div_of_pos hζ, ENNReal.ofReal_natCast]
    have hins : (∏ i, ((A i).card : ℝ≥0∞) ^ insertMark a j i) =
        (∏ i, ((A i).card : ℝ≥0∞) ^ a i) * (A j).card := by
      simp only [insertMark, pow_add, Finset.prod_mul_distrib, pow_ite, pow_one, pow_zero,
        Finset.prod_ite_eq', Finset.mem_univ, ite_true]
    rw [hcard, hins]
    simp only [div_eq_mul_inv]
    ac_rfl
  · simp

theorem inserted_unit {L : ℕ} {β : ℝ≥0} {g : ContactGraph}
    (a : Fin g.n → ℕ) (j : Fin g.n) (hζ : 0 < zetaReal L β) :
    exposureUnit L β g (insertMark a j) = exposureUnit L β g a * zetaReal L β := by
  unfold exposureUnit
  rw [sum_insertMark, Nat.cast_add, Nat.cast_one, show
    ((∑ i, a i : ℕ) : ℤ) + 1 - 2 = (((∑ i, a i : ℕ) : ℤ) - 2) + 1 by ring,
    zpow_add₀ hζ.ne', zpow_one, mul_assoc]

theorem normalized_insert_le {L : ℕ} {β : ℝ≥0} {g : ContactGraph} {root : Fin g.n}
    (law η) (a : Fin g.n → ℕ) (j : Fin g.n) (hζ : 0 < zetaReal L β)
    (hu : 0 ≤ exposureUnit L β g a) (F : LabelledTest g a)
    (f : (Fin g.n → Finset Site) → ℝ≥0∞)
    (hF : ∀ e A ℓ v, F e A ℓ v ≤ ENNReal.ofReal (normalizedVolume L β (A j)) * f A)
    (hf : exposureSum L β g root law η (insertMark a j) (fun _ A _ _ => f A) < ⊤) :
    (exposureSum L β g root law η a F).toReal / exposureUnit L β g a ≤
      (exposureSum L β g root law η (insertMark a j) (fun _ A _ _ => f A)).toReal /
        exposureUnit L β g (insertMark a j) := by
  have h := Auxiliary164.exposure_mono L β g root law η a F _ hF
  rw [inserted_raw law η a j hζ f] at h
  have hz₀ : ENNReal.ofReal (zetaReal L β) ≠ 0 := (ENNReal.ofReal_pos.mpr hζ).ne'
  have h' := ENNReal.toReal_mono (ENNReal.div_ne_top hf.ne hz₀) h
  rw [ENNReal.toReal_div, ENNReal.toReal_ofReal hζ.le] at h'
  rw [inserted_unit a j hζ, ← div_div, div_right_comm]
  exact div_le_div_of_nonneg_right h' hu

theorem graph_good_volume_tail {L r v : ℕ} {β : ℝ≥0}
    (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (u w : Fin r → Fin v) (root t : Fin v) (a : Fin v → ℕ) (ha : ∑ i, a i = 4)
    (hloop : ∀ e, u e ≠ w e)
    (hconn : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ e, (u e = a ∧ w e = b) ∨ (u e = b ∧ w e = a)) i j)
    (γ ν : ℝ) (hγ : 0 < γ) (hν : 0 < ν) (n : ℕ) {C : ℝ} (hC : 0 < C)
    (hG : 0 < flowG L β) (hG₁ : flowG L β ≤ 1)
    (hl : 0 < flowLambda L β) (hl₁ : flowLambda L β ≤ 1)
    (hvolume : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) ≤
      ENNReal.ofReal C) :
    let g : ContactGraph := ⟨v, r, fun e => (u e, w e), fun _ => false, false⟩
    exposureG L β g root a (withCutoff L β g a γ fun _ A _ _ =>
      if flowLambda L β ^ (-ν) < normalizedVolume L β (A t) ∧
        ¬ Auxiliary1033.badShape L β g γ A then 1 else 0) ≤
      C * flowLambda L β ^ ((4 + 2 * (r : ℝ)) * (-γ) + ν * n) / flowG L β ^ r := by
  intro g
  let lam := flowLambda L β
  let χ := chiReal L β
  let ζ := zetaReal L β
  let G := flowG L β
  let x := lam ^ (-γ)
  let c := lam ^ (-ν)
  have hx : 1 ≤ x := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl₁ (neg_nonpos.mpr hγ.le)
  have hc : 1 ≤ c := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hl hl₁ (neg_nonpos.mpr hν.le)
  have hζ : 0 < ζ := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))
  have hχ : 0 < χ := chiReal_pos (by simpa using hβ)
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hx' : lam ^ γ = x⁻¹ := by dsimp only [x]; rw [Real.rpow_neg hl.le, inv_inv]
  let R := ENNReal.ofReal (χ * x ^ 2)
  let M := ENNReal.ofReal ((x * ζ) ^ 4)
  let V (A : Finset Site) := if c < normalizedVolume L β A then (1 : ℝ≥0∞) else 0
  let cap (A : Auxiliary1205.Tup v) := (∀ i, x⁻¹ ≤ normalizedVolume L β (A i) ∧
      normalizedVolume L β (A i) ≤ x) ∧
      ∀ e, mergeRate L (A (u e)) (A (w e)) ≤ ENNReal.ofReal (G * χ * x)
  have hcap (z A) : cap (Auxiliary1102.translateTuple z A) ↔ cap A := by
    simp only [cap, Auxiliary1205.normalized_finset, Auxiliary1102.translateTuple_coe, Auxiliary45.mergeRate_shift,
      show ∀ i, (Auxiliary1102.translateTuple z A i).card = (A i).card from fun _ => Finset.card_map _]
  have hv (z A) : V (A.image (· + z)) = V A := by
    simp only [V, Auxiliary1205.normalized_finset, Finset.card_image_of_injective _ (add_left_injective z)]
  have hxζ : 0 < x⁻¹ * ζ := by positivity
  have hχe : ENNReal.ofReal χ = susceptibility L β := by
    rw [show χ = _ from chiReal_coe L β, ENNReal.ofReal_toReal (susceptibility_lt_top hβ).ne]
  have h := capped_genuine_row (β := β) hL u w root t a hloop hconn
    (d := ENNReal.ofReal (x⁻¹ * ζ)) (R := R) (M := M) (ENNReal.ofReal_pos.mpr hxζ).ne'
    ENNReal.ofReal_ne_top cap V hcap hv (by
      intro A hA
      have hlo (i) := (le_div_iff₀ hζ).mp (by simpa only [Auxiliary1205.normalized_finset] using (hA.1 i).1)
      have hhi (i) := (div_le_iff₀ hζ).mp (by simpa only [Auxiliary1205.normalized_finset] using (hA.1 i).2)
      refine ⟨fun i => ⟨?_, ?_⟩, fun e => (hA.2 e).trans (ENNReal.ofReal_le_ofReal ?_), ?_⟩
      · exact ENNReal.ofReal_le_natCast.mpr (hlo i)
      · dsimp only [R]
        rw [← hχe, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
        exact ENNReal.ofReal_le_ofReal ((mul_le_mul_of_nonneg_right (hhi i) hχ.le).trans_eq
          (by field_simp))
      · nlinarith [mul_le_mul_of_nonneg_right hG₁ (show 0 ≤ χ * x by positivity),
          mul_le_mul_of_nonneg_right hx (show 0 ≤ χ * x by positivity)]
      · unfold M
        rw [ENNReal.ofReal_pow (by positivity), ← ha, ← Finset.prod_pow_eq_pow_sum]
        gcongr with i
        rw [← ENNReal.ofReal_natCast]
        exact ENNReal.ofReal_le_ofReal (hhi i)
    )
  have hn := volume_share_tail hβ hζ n hc hvolume
  let f (A : Auxiliary1205.Tup v) := cutoffWeight L β g γ A *
    if c < normalizedVolume L β (A t) ∧ ¬ Auxiliary1033.badShape L β g γ A then 1 else 0
  have hm : Auxiliary1205.mass L β root (fun A => Auxiliary1205.weight L u w a A * f A) ≤
      (M * R ^ r) * (ENNReal.ofReal ((c ^ n * ζ ^ 2)⁻¹) *
        susceptibility L β * ENNReal.ofReal C) := by
    refine le_trans ?_ (h.trans (mul_le_mul_right hn _))
    unfold Auxiliary1205.mass
    refine tsum_le_tsum fun A => mul_le_mul_left (mul_le_mul_right ?_ _) _
    by_cases hcond : c < normalizedVolume L β (A t) ∧ ¬ Auxiliary1033.badShape L β g γ A
    · by_cases hall : ∀ i, lam ^ γ ≤ normalizedVolume L β (A i)
      · have hcapA : cap A := by
          refine ⟨fun i => ⟨(hx'.symm ▸ hall i), le_of_not_gt ?_⟩, fun i => le_of_not_gt ?_⟩
          · exact fun h => hcond.2 (Or.inl ⟨i, h⟩)
          · exact fun h => hcond.2 (Or.inr (Or.inr ⟨i, h⟩))
        simp only [f, V, hcond, hcapA, ite_true, mul_one, not_false_eq_true, and_self]
        exact mul_le_of_le_one_right' (Auxiliary164.cutoffWeight_le_one L β g γ A)
      · push Not at hall
        obtain ⟨i, hi⟩ := hall
        have hzero : cutoffWeight L β g γ A = 0 := by
          unfold cutoffWeight
          exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi.not_ge)
        simp [f, hzero]
    · simp only [f, hcond, ite_false, mul_zero, zero_le]
  have hfin : (M * R ^ r) * (ENNReal.ofReal ((c ^ n * ζ ^ 2)⁻¹) *
      susceptibility L β * ENNReal.ofReal C) ≠ ⊤ := by
    unfold M R
    have := (susceptibility_lt_top hβ).ne
    finiteness
  have hreal := ENNReal.toReal_mono hfin hm
  rw [show exposureG L β g root a (withCutoff L β g a γ fun _ A _ _ =>
      if lam ^ (-ν) < normalizedVolume L β (A t) ∧ ¬ Auxiliary1033.badShape L β g γ A then 1 else 0) =
      (Auxiliary1205.mass L β root (fun A => Auxiliary1205.weight L u w a A * f A)).toReal /
        exposureUnit L β g a by
      unfold exposureG
      change (exposureSum L β g root _ _ a (fun _ A _ _ => f A)).toReal / _ = _
      exact congrArg (fun x : ℝ≥0∞ => x.toReal / exposureUnit L β g a)
        (Auxiliary1205.exposure_eq L β u w a root f)]
  have hU : exposureUnit L β g a = χ * (G * χ) ^ r * ζ ^ 2 := by
    simp only [g, exposureUnit, Bool.false_eq_true, ite_false, cycleUnitT, ha]
    change χ * (G * χ) ^ r * ζ ^ ((4 : ℤ) - 2) = _
    norm_num [zpow_ofNat]
  rw [hU, div_le_iff₀ (by positivity)]
  rw [← hχe, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul,
    ENNReal.toReal_mul, ENNReal.toReal_pow] at hreal
  simp only [M, R, ENNReal.toReal_ofReal (by positivity : 0 ≤ (x * ζ) ^ 4),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ χ * x ^ 2),
    ENNReal.toReal_ofReal (by positivity : 0 ≤ (c ^ n * ζ ^ 2)⁻¹),
    ENNReal.toReal_ofReal hχ.le, ENNReal.toReal_ofReal hC.le] at hreal
  refine hreal.trans_eq ?_
  rw [Real.rpow_add hl]
  have hxpow : lam ^ ((4 + 2 * (r : ℝ)) * (-γ)) = x ^ 4 * (x ^ 2) ^ r := by
    rw [mul_comm, Real.rpow_mul hl.le, Real.rpow_add hx0, Real.rpow_ofNat,
      mul_comm 2, Real.rpow_mul hx0.le, Real.rpow_natCast, Real.rpow_two]
    rw [← pow_mul, mul_comm r 2, pow_mul]
  have hcpow : lam ^ (ν * n) = (c ^ n)⁻¹ := by
    dsimp only [c]
    rw [Real.rpow_neg hl.le, inv_pow, inv_inv, Real.rpow_mul_natCast hl.le]
  rw [hxpow, hcpow]
  field_simp [ne_of_gt hx0, ne_of_gt (zero_lt_one.trans_le hc), hG.ne', hζ.ne']
  ring

theorem volume_split {L : ℕ} {β : ℝ≥0} {g : ContactGraph}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (root t : Fin g.n) (a : Fin g.n → ℕ) (γ ν : ℝ)
    (law η) (hm : ∀ A, MeasurableSet {ω | law ω A})
    (hfin : exposureSum L β g root law η a (fun _ _ _ _ => 1) < ⊤) :
    let E (f : (Fin g.n → Finset Site) → ℝ≥0∞) :=
      (exposureSum L β g root law η a (fun _ A _ _ => cutoffWeight L β g γ A * f A)).toReal /
        exposureUnit L β g a
    E (fun A => if flowLambda L β ^ (-ν) < normalizedVolume L β (A t) then 1 else 0) ≤
    E (Auxiliary1033.badTest L β g γ) +
    E (fun A => if flowLambda L β ^ (-ν) < normalizedVolume L β (A t) ∧
        ¬ Auxiliary1033.badShape L β g γ A then 1 else 0) := by
  intro E
  let T (A : Fin g.n → Finset Site) := flowLambda L β ^ (-ν) < normalizedVolume L β (A t)
  let X (A : Fin g.n → Finset Site) := Auxiliary1033.badShape L β g γ A
  let W (E : (Fin g.n → Finset Site) → Prop) (A : Fin g.n → Finset Site) :=
    cutoffWeight L β g γ A * if E A then (1 : ℝ≥0∞) else 0
  let S (f : (Fin g.n → Finset Site) → ℝ≥0∞) := exposureSum L β g root law η a (fun _ A _ _ => f A)
  let B := W X
  let D := W (fun A => T A ∧ ¬ X A)
  have hB (A) : W T A ≤ B A + D A := by
    unfold B D W
    by_cases hx : X A <;> by_cases ht : T A <;> simp [hx, ht]
  have hD (A) : B A + D A ≤ 1 := by
    have h : cutoffWeight L β g γ A ≤ 1 := Auxiliary164.cutoffWeight_le_one L β g γ A
    unfold B D W
    by_cases hx : X A <;> by_cases ht : T A <;> simp [hx, ht, h]
  have hle := Auxiliary164.exposure_mono L β g root law η a _ _ (fun _ A _ _ => hB A)
  have ht := (Auxiliary164.exposure_mono L β g root law η a _ _ (fun _ A _ _ => hD A)).trans_lt hfin
  have hE : E (Auxiliary1033.badTest L β g γ) = (S B).toReal / exposureUnit L β g a := by
    apply congrArg (fun f => (S f).toReal / exposureUnit L β g a)
    funext A
    by_cases hx : X A <;> simp [B, W, Auxiliary1033.badTest, ← show X A = Auxiliary1033.badShape L β g γ A from rfl, hx]
  have hE₁ : E (fun A => if T A then 1 else 0) = (S (W T)).toReal / exposureUnit L β g a := by rfl
  have hE₂ : E (fun A => if T A ∧ ¬ X A then 1 else 0) =
      (S D).toReal / exposureUnit L β g a := by
    apply congrArg (fun f => (S f).toReal / exposureUnit L β g a)
    funext A
    by_cases hh : T A ∧ ¬ X A <;> simp [D, W, hh]
  change E (fun A => if T A then 1 else 0) ≤
    E (Auxiliary1033.badTest L β g γ) + E (fun A => if T A ∧ ¬ X A then 1 else 0)
  rw [hE, hE₁, hE₂]
  rw [← add_div]
  apply div_le_div_of_nonneg_right _ (Auxiliary164.exposureUnit_nonneg hβ g a)
  refine (ENNReal.toReal_mono ht.ne hle).trans ?_
  rw [Auxiliary457.raw_add L β root hm η B (fun _ A _ _ => D A)]
  exact ENNReal.toReal_add_le

theorem absorb_volume {d G c C p q : ℝ} {s : ℕ} (hd : 0 < d) (hd₁ : d ≤ 1)
    (hG : 0 < G) (hc : 0 < c) (hCG : c * d ≤ G) (hC : 0 ≤ C)
    (hq : p + s ≤ q) : C * d ^ q / G ^ s ≤ (C / c ^ s) * d ^ p := by
  have hp : d ^ q ≤ d ^ p * d ^ s := by
    rw [← Real.rpow_natCast d s, ← Real.rpow_add hd]
    exact Real.rpow_le_rpow_of_exponent_ge hd hd₁ hq
  rw [div_le_iff₀ (pow_pos hG _)]
  calc
    _ ≤ C * (d ^ p * d ^ s) := mul_le_mul_of_nonneg_left hp hC
    _ = (C / c ^ s) * d ^ p * (c * d) ^ s := by rw [mul_pow]; field_simp
    _ ≤ _ := by gcongr

end Auxiliary1457
end Z6
