module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Proofs.ConditionalContactRowSecondMoment
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.FlowVariables
import Z6.Assembly.MomentGenerator
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.TruncatePairContactLossVolumeMarks

import Z6.Assembly.ChiBijection
import Z6.Assembly.ContactOperatorSelfAdjoint
import Z6.Assembly.BoxTruncation
import Z6.Foundations.FourierMarkNorm
import Z6.Foundations.UniformIntegrability
import Z6.Assembly.DeficitPositivity
import Z6.Assembly.ExplorationScore
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Assembly.FirstSecondAttachRateBounds
import Z6.Assembly.FlowGFlowVBounds
import Z6.Assembly.GForcingIdentity
import Z6.Assembly.LambdaFlow
import Z6.Assembly.PhiBounds
import Z6.Assembly.SpatialMassIdentities
import Z6.Assembly.TwoPointDerivPivotal
import Z6.Evolution.FutureDistinctSeedMeanMass
import Z6.Evolution.FutureFourierMarkTransport
import Z6.Evolution.FutureSeedMomentRemainderPairs
import Z6.Evolution.FutureSeedPairMassError
import Z6.Evolution.FutureSeedVolumeMomentBound
import Z6.Evolution.FutureVolumeErrorNorms
import Z6.Evolution.FutureVolumeExteriorFormula
import Z6.Evolution.FutureVolumePairMomentUpper
import Z6.Evolution.FutureVolumePairMomentUpperAux
import Z6.Evolution.FutureVolumeSemigroupMean
import Z6.Evolution.FutureVolumeSemigroupMeanAux
import Z6.Evolution.StoppedLowNormalizedVolumeMomentsAux
import Z6.Evolution.FutureVolumeSprinkling
import Z6.Evolution.FutureVolumeTransport
import Z6.Evolution.FutureWiredSeedPairComparison
import Z6.Evolution.FutureWiredSeedTupleDomination
import Z6.Evolution.Generator
import Z6.Evolution.MarkedAttachmentMeans
import Z6.Evolution.NormalizedVolumeMomentEvolution
import Z6.Evolution.StoppedCrudeVolumeMomentInduction
import Z6.Evolution.StoppedFutureVolumeMarks
import Z6.Evolution.StoppedHistoryAvailability
import Z6.Evolution.StoppedHistoryComparisons
import Z6.Evolution.StoppedLowNormalizedVolumeMoments
import Z6.Evolution.StoppedNormalizedVolumeMoments
import Z6.Evolution.StoppedPairVolumeMomentBounds
import Z6.Evolution.StoppedPositiveLossBounds
import Z6.Evolution.StoppedRangeSmallness
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.StoppedRefinedPairVolumeMomentBound
import Z6.Evolution.StoppedScalarRatios
import Z6.Evolution.StoppedScaleWindow
import Z6.Evolution.StoppedTreeNormalizedVolumeBound
import Z6.Evolution.StoppedVolumeMomentFinalInduction
import Z6.Evolution.SwitchingLemma
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.PhiTimeDerivativeRayleigh
import Z6.Proofs.SigmaTransformEqRayleigh
import Z6.Proofs.MarkedSameEndPairTestContactBoundAux
import Z6.Proofs.MarkedSameEndPairTestContactBoundAux2

/-!
# Same-end contact estimate for shape tests

ana:pair-forcing
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary1038 (half_power_mul le_half_power_of_sq_le marked_pointwise
  seeded_error_norm seeded_mark_final_bound)

private theorem attachmentRow_mul_left (L : ℕ) (β : ℝ≥0)
    (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (g : Set (Fin 6 → ℤ) → ℝ≥0∞) (A : Finset (Fin 6 → ℤ)) (hg : g A ≠ ⊤) :
    attachmentRow L β (fun B C => g B * F B C) A = g A * attachmentRow L β F A := by
  simp_rw [attachmentRow_coe, mul_comm (g (↑A : Set (Fin 6 → ℤ))) (F ↑A _)]
  exact Auxiliary301.num_mul_const L β A (F A) (g A) _ hg

private theorem attachmentRow_mul_left_at_root (L : ℕ) (β : ℝ≥0)
    (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞)
    (g : Set (Fin 6 → ℤ) → ℝ≥0∞)
    (hg : ∀ A : Finset (Fin 6 → ℤ), A.Nonempty → g A ≠ ⊤) :
    volumeBiased L β (attachmentRow L β (fun A C => g A * F A C)) =
      volumeBiased L β (fun A => g A * attachmentRow L β F A) := by
  unfold volumeBiased
  congr 1
  apply lintegral_congr
  intro ω
  beta_reduce
  by_cases hfin : (cluster ω 0).Finite
  · let A := hfin.toFinset
    have hA : (A : Set (Fin 6 → ℤ)) = cluster ω 0 := hfin.coe_toFinset
    have hne : A.Nonempty := ⟨0, by change 0 ∈ (A : Set (Fin 6 → ℤ)); rw [hA]; exact mem_cluster_self ω 0⟩
    rw [← hA, attachmentRow_mul_left L β F g A (hg A hne)]
  · simp [attachmentRow, finLift, hfin]

private theorem ofReal_half_power {a C t : ℝ} (hC : 0 ≤ C) (ht : 0 ≤ t) :
    ENNReal.ofReal (C * t ^ a) ^ (1 / 2 : ℝ) =
      ENNReal.ofReal (C ^ (1 / 2 : ℝ) * t ^ (a / 2)) := by
  rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by norm_num),
    Real.mul_rpow hC (Real.rpow_nonneg ht _), ← Real.rpow_mul ht]
  congr 3
  ring

/-- Stopped volume-moment bound in the extended volume normalization. -/
private theorem stopped_mark_moment (n : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ D > (0 : ℝ), ∃ Lm : ℕ, ∀ L : ℕ, Lm ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ n) ≤
          ENNReal.ofReal D := by
  let generator := fun (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) =>
    moment_generator hL hβ
  let conditioning := fun (L : ℕ) (β : ℝ≥0) A x E hE => cluster_conditioning_indep L β A x (E := E) hE
  let bijection := fun (L : ℕ) (hL : 1 ≤ L) => chi_bijection (L := L) hL
  let flowBounds := fun (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) =>
    flowG_flowV_bounds hL hβ
  let gen := fun (Λ : Type) F D J hJ f β hβ => @merger_generator_deriv Λ F D J hJ f β hβ
  let score := fun (L : ℕ) (hL : 1 ≤ L) => exploration_score (L := L) hL
  let reciprocals := stopped_reciprocal_coupling
  let scalarRatios := stopped_scalar_ratios_of_inputs (fun _ hL _ hp hβ => lambda_flow hL hp hβ)
  let growth := stopped_growth_lower_bound
  let history := stopped_history_comparisons_of_inputs reciprocals scalarRatios
  let availability := stopped_history_availability_of_inputs reciprocals growth bijection
  let losses := stopped_positive_loss_bounds_of_inputs
    (fun _ hL _ hβ => g_forcing_identity hL hβ)
    (fun _ hL _ hβ => deficit_positivity hL hβ)
    generator
    (fun _ hL _ hβ => exterior_deletion_loss_nonneg hL hβ)
  let switching := fun (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hp : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) =>
      switching_lemma_of_inputs (fun _ hL _ hβ => twoPoint_deriv_pivotal hL hβ) hL hp hβ
  let smallness := stopped_range_smallness_of_inputs growth reciprocals availability switching
  let window := stopped_scale_window_of_inputs reciprocals scalarRatios growth score history availability losses smallness
  let offLaw := fun (L : ℕ) (hL : 1 ≤ L) (s t : ℝ≥0) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) =>
      future_volume_exterior_formula_of_inputs conditioning bijection hL hst ht
  let sprinkling := future_volume_sprinkling_of_inputs bijection flowBounds
  let semigroup := fun (L : ℕ) (hL : 1 ≤ L) (s t : ℝ≥0) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) =>
      future_volume_semigroup_mean_of_inputs gen conditioning bijection hL hst ht
  let fourier := fun (L : ℕ) (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) θ =>
    fourier_mark_norm hb θ
  let sigma := fun (L : ℕ) (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) θ =>
    sigma_transform_eq_rayleigh_of_inputs
      (fun L hL b hβ θ f g hf hg hf2 hg2 =>
        @contactOperator_self_adjoint L hL b hβ θ f g hf hg hf2 hg2) fourier gen box_truncation
      (fun {_} hL {_} hβ => subcritical_uniform_integrability hL hβ) hb θ
  let phiFlow := fun (L : ℕ) (hL : 1 ≤ L) (b : ℝ≥0) (hb : (b : ℝ≥0∞) < criticalIntensity L) θ =>
    phi_time_derivative_rayleigh_of_inputs fourier sigma box_truncation
      (fun _ hL _ hβ => subcritical_uniform_integrability hL hβ) hL hb θ
  let transport := future_volume_transport_of_inputs semigroup sprinkling
    (fun L hL s t hst ht => Auxiliary1038.terminal_derivative L hL s t hst ht)
    (future_volume_error_norms_of_inputs (fun L hL s t hst ht => Auxiliary1038.terminal_derivative L hL s t hst ht) semigroup sprinkling generator)
    (fun _ hL _ _ hst ht => future_fourier_mark_transport_of_inputs (fun L hL s t hst ht => Auxiliary1038.terminal_derivative L hL s t hst ht)
      phiFlow semigroup (fun _ hL _ hβ => phi_bounds hL hβ) hL hst ht)
  let seedTuple := fun (L : ℕ) (hL : 1 ≤ L) (s t : ℝ≥0) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) =>
      future_wired_seed_tuple_domination_of_inputs conditioning offLaw sprinkling hL hst ht
  let seedMass := fun (L : ℕ) (hL : 1 ≤ L) (s t : ℝ≥0) (hst : s ≤ t)
    (ht : (t : ℝ≥0∞) < criticalIntensity L) =>
      future_distinct_seed_mean_mass_of_inputs generator hL hst ht
  let pairError := future_seed_pair_mass_error_of_inputs seedTuple seedMass transport generator window
  let pairComparison := future_wired_seed_pair_comparison_of_inputs seedTuple seedMass pairError
  let pairUpper := future_volume_pair_moment_upper_of_inputs pairComparison
    (stopped_future_volume_marks_of_inputs window transport)
  let tree := stopped_tree_normalized_volume_bound_of_inputs score window
  let seedUpper := future_seed_volume_moment_bound_of_inputs offLaw sprinkling window tree
  let rateCaps := fun (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) =>
    first_second_attach_rate_bounds hL hβ
  let residual := future_seed_moment_remainder_pairs_of_inputs seedUpper rateCaps generator window
  let pairBounds := stopped_pair_volume_moment_bounds_of_inputs pairUpper seedUpper residual transport window
  let evolution := fun (L : ℕ) (hL : 1 ≤ L) (b : ℝ≥0)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) =>
      normalized_volume_moment_evolution_of_inputs generator hL hb
  let crude := stopped_crude_volume_moment_induction_of_inputs evolution pairBounds window
  let means := fun (L : ℕ) (hL : 1 ≤ L) (b : ℝ≥0)
    (hb : (b : ℝ≥0∞) < criticalIntensity L) =>
      marked_attachment_means_of_inputs generator conditioning (fun _ _ hβ => spatial_mass_identities hβ) hL hb
  let low := stopped_low_normalized_volume_moments_of_inputs evolution rateCaps window means generator crude
  let refined := stopped_refined_pair_volume_moment_bound_of_inputs
    (by
      intro n δ M c₀ K K' hc₀ hc₀₁
      let W : ℝ := 10 * ((n : ℝ) + 1)
      obtain ⟨_, _, _, _, _, _, _, _, Lw, hwin⟩ := window W 1 (by dsimp [W]; positivity)
        zero_lt_one δ M c₀ K K' hc₀ hc₀₁
      obtain ⟨Cz, hCz, Lz, hz⟩ := low δ M c₀ K K' hc₀ hc₀₁
      obtain ⟨Ld, hd⟩ := Auxiliary269.exists_entryJ_small hc₀ (by norm_num : (0 : ℝ) < 1 / 64)
      let B := 1 + Cz + |K' 3|
      let C := 100 * (1 + Real.sqrt B)
      refine ⟨C, by dsimp [C]; positivity, max 1 (max Lw (max Lz Ld)), ?_⟩
      intro L hL T H t ht hs htT d h s b hb Site seedLaw later U D P err U1 D0
      have hL₁ : 1 ≤ L := by omega
      have hw := hwin L (by omega) T H
      have htW := hw.2.1 t ht hs htT
      obtain ⟨b', hb't, hb'lo, hb'time⟩ := htW.2.2.2.2
      have hbpos : 0 < flowTime L b := by
        linarith only [Auxiliary269.one_le_entryS0 hL₁, hb'lo, hb.trans hb'time.symm]
      have hbEq : b = b' := Auxiliary64.eq_of_flowTime_eq hL₁
        (fun c hc => (generator L hL₁ c hc).2.1)
        ((ENNReal.coe_le_coe.mpr hb't).trans_lt ht) hbpos (hb.trans hb'time.symm)
      have hbt : b ≤ t := hbEq.le.trans hb't
      have hbsub : (b : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.mpr hbt).trans_lt ht
      have hb₀ : entryS0 L / 2 ≤ flowTime L b := hbEq.symm ▸ hb'lo
      have hdpos : 0 < d := by
        have hbh := (Auxiliary269.lambda_le_of_stopped hL₁ H ht hs htT).1
        exact flowLambda_pos hL₁ (by linarith) (by simpa using ht)
      have hdsmall : d ≤ 1 / 64 := (Auxiliary269.lambda_le_of_stopped hL₁ H ht hs htT).2.trans
        (hd L (by omega) hL₁)
      have hh : 0 ≤ h := by
        change 0 ≤ 10 * ((n : ℝ) + 1) * Real.log (1 / d)
        exact mul_nonneg (by positivity) (Real.log_nonneg ((le_div_iff₀ hdpos).mpr (by linarith)))
      have point (c : ℝ≥0) (hbc : b ≤ c) (hct : c ≤ t) :
          (c : ℝ≥0∞) < criticalIntensity L ∧ flowLambda L c ≤ 2 * d ∧
          |vRate L c| ≤ 14 * d ∧ |gRate L c| ≤ 8 * d ∧
          eta1 L c ≤ ENNReal.ofReal (2 * d) ∧ eta2 L c ≤ ENNReal.ofReal (2 * d) ∧
          volumeBiased L c (fun A => ENNReal.ofReal (normalizedVolume L c A) ^ 2) ≤ ENNReal.ofReal B := by
        have hsub := (ENNReal.coe_le_coe.mpr hct).trans_lt ht
        have hcb := Auxiliary269.time_mono hbc (susceptibility_lt_top hsub).ne
        have hct' := Auxiliary269.time_mono hct (susceptibility_lt_top ht).ne
        have hclo := hb₀.trans hcb
        have hchi := hct'.trans htT
        have hlam : flowLambda L c ≤ 2 * d := (htW.2.2.2.1 c hct (by
          change flowTime L t - flowTime L c ≤ h
          linarith only [hb, hcb])).1
        obtain ⟨_, hδ₅, _, hist⟩ := H.1
        have hdata := hist c c.coe_nonneg (by simpa using hsub) hclo hchi
        have hp : 0 < flowLambda L c := flowLambda_pos hL₁
          (by linarith [(hw.2.2 c hsub hclo hchi).1]) (by simpa using hsub)
        have hv := (abs_le.mp hdata.2.1).1
        have hv' := (abs_le.mp hdata.2.1).2
        have hg := (abs_le.mp hdata.1).1
        have hg' := (abs_le.mp hdata.1).2
        have hδ' : δ ≤ 1 := by linarith
        have hvb : |vRate L c| ≤ 14 * d := abs_le.mpr ⟨by
          have := (le_div_iff₀ hp).mp (show -(7 : ℝ) ≤ vRate L c / flowLambda L c by linarith)
          linarith, by
          have := (div_le_iff₀ hp).mp (show vRate L c / flowLambda L c ≤ 0 by linarith)
          linarith⟩
        have hgb : |gRate L c| ≤ 8 * d := abs_le.mpr ⟨by
          have := (le_div_iff₀ hp).mp (show -(4 : ℝ) ≤ gRate L c / flowLambda L c by linarith)
          linarith, by
          have := (div_le_iff₀ hp).mp (show gRate L c / flowLambda L c ≤ 0 by linarith)
          linarith⟩
        have heta := hdata.2.2.2.1.trans (ENNReal.ofReal_le_ofReal hlam)
        rw [Real.toNNReal_coe] at heta
        have heta' : eta1 L c + eta2 L c ≤ ENNReal.ofReal (2 * d) := le_self_add.trans heta
        refine ⟨hsub, hlam, hvb, hgb, le_self_add.trans heta', le_add_self.trans heta', ?_⟩
        rw [Auxiliary2967.volumeBiased_normalizedVolume_pow hsub 2]
        apply ENNReal.ofReal_le_ofReal
        by_cases hc : flowTime L c ≤ entryS0 L
        · exact (Auxiliary2967.entry_volume_moment_le H hsub hclo hc 3 (by norm_num)).trans
            (by dsimp [B]; linarith [le_abs_self (K' 3)])
        · exact (hz L (by omega) T H c hsub (le_of_not_ge hc) hchi 3 (by norm_num)
            (by norm_num)).trans (by dsimp [B]; linarith [abs_nonneg (K' 3)])
      let jac := fun x : ℝ => flowG L x * chiReal L x
      have realPoint (x : ℝ) (hx : x ∈ Set.Icc (b : ℝ) t) :
          (x.toNNReal : ℝ) = x ∧ b ≤ x.toNNReal ∧ x.toNNReal ≤ t := by
        have hcoe := Real.coe_toNNReal x (b.coe_nonneg.trans hx.1)
        exact ⟨hcoe, by exact_mod_cast hx.1.trans hcoe.ge, by exact_mod_cast hcoe.trans_le hx.2⟩
      have hclock (x : ℝ) (hx : x ∈ Set.Icc (b : ℝ) t) :
          HasDerivWithinAt (flowTime L) (jac x) (Set.Ici 0) x := by
        obtain ⟨he, hbx, hxt⟩ := realPoint x hx
        have hsub := (point x.toNNReal hbx hxt).1
        have hχ := Auxiliary2967.chi_pos_at hsub
        have hG := (flowG_flowV_bounds hL₁ hsub).1
        rw [he] at hχ hG
        have hd := (Auxiliary2967.chi_deriv_of_pos hG hχ).log hχ.ne'
        refine hd.congr_deriv ?_
        change flowG L x * chiReal L x ^ 2 / chiReal L x = flowG L x * chiReal L x
        field_simp
      have hspeed (x : ℝ) (hx : x ∈ Set.Icc (b : ℝ) t) : 0 ≤ jac x ∧ jac x ≤ chiReal L t := by
        obtain ⟨he, hbx, hxt⟩ := realPoint x hx
        have hsub := (point x.toNNReal hbx hxt).1
        obtain ⟨hg, hg1, _, _⟩ := flowG_flowV_bounds hL₁ hsub
        have hχ := (Auxiliary2967.chi_pos_at hsub).le
        have hm := Auxiliary2967.chi_mono_at hxt ht
        rw [he] at hg hg1 hχ hm
        exact ⟨mul_nonneg hg.le hχ, (mul_le_of_le_one_left hχ hg1).trans hm⟩
      obtain ⟨_, _, htransport⟩ := transport (1 / 2) (by norm_num)
      have hD0 : ∀ c : ℝ≥0, b ≤ c → c ≤ t →
          eLpNorm (fun q => finLift (fun A => D0 c A - 1) q.1) 1 (rootedLaw L b) ≤
            ENNReal.ofReal (2 * h * Real.sqrt d) := by
        intro c hbc hct
        have hc := (point c hbc hct).1
        have hsub (x : ℝ) (hx : x ∈ Set.Icc (b : ℝ) c) : x ∈ Set.Icc (b : ℝ) t :=
          ⟨hx.1, hx.2.trans (by exact_mod_cast hct)⟩
        obtain ⟨_, _, hJ, hN, _⟩ := (htransport L hL₁ b c hbc hc).2.2.2.2.2 fun x hbx hxc =>
          (point x hbx (hxc.trans hct)).2.2.2.1.trans (by linarith)
        have hrr (x : ℝ) (hx : x ∈ Set.Ioo (b : ℝ) c) :
            HasDerivWithinAt (flowTime L) (jac x) (Set.Ioi x) x :=
          (hclock x (hsub x (Set.Ioo_subset_Icc_self hx))).mono (fun y hy =>
            b.coe_nonneg.trans (hx.1.le.trans hy.le))
        have hji := Auxiliary1038.right_derivative_integrable (by exact_mod_cast hbc)
          (flowTime L) jac hrr (chiReal L t) (fun x hx => by
            obtain ⟨h₀, h₁⟩ := hspeed x (hsub x (Set.Ioo_subset_Icc_self hx))
            simpa only [Real.norm_of_nonneg h₀] using h₁)
        have hsint := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le
          (by exact_mod_cast hbc) (fun x hx => (hclock x (hsub x hx)).continuousWithinAt.mono
            (fun y hy => b.coe_nonneg.trans hy.1)) hrr hji
        refine hN.trans (ENNReal.ofReal_le_ofReal ?_)
        calc
          _ ≤ ∫ x in (b : ℝ)..(c : ℝ), Real.sqrt (2 * d) * jac x := by
            apply intervalIntegral.integral_mono_on (by exact_mod_cast hbc) hJ
              (hji.const_mul (Real.sqrt (2 * d)))
            intro x hx
            obtain ⟨_, hbx, _⟩ := realPoint x (hsub x hx)
            have hxct : x.toNNReal ≤ c := by
              exact_mod_cast (Real.coe_toNNReal x (b.coe_nonneg.trans hx.1)).trans_le hx.2
            rw [mul_comm (Real.sqrt (2 * d))]
            exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt
              (ENNReal.toReal_le_of_le_ofReal (by positivity) (point x.toNNReal hbx (hxct.trans hct)).2.2.2.2.1))
              (hspeed x (hsub x hx)).1
          _ = Real.sqrt (2 * d) * (flowTime L c - flowTime L b) := by
            rw [intervalIntegral.integral_const_mul, hsint]
          _ ≤ _ := by
            rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
            have hsr : Real.sqrt 2 ≤ 2 := by nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            have hspan := Auxiliary269.time_mono hct (susceptibility_lt_top ht).ne
            have hspan' := Auxiliary269.time_mono hbc (susceptibility_lt_top hc).ne
            have hhspan : flowTime L c - flowTime L b ≤ h := by linarith only [hb, hspan]
            calc
              _ ≤ 2 * Real.sqrt d * h := mul_le_mul
                (mul_le_mul_of_nonneg_right hsr (Real.sqrt_nonneg d)) hhspan
                (sub_nonneg.mpr hspan') (by positivity)
              _ = _ := by ring
      have herr : ∀ c : ℝ≥0, b ≤ c → c ≤ t →
          eLpNorm (fun q => finLift (P b c (err c)) q.1) 1 (rootedLaw L b) ≤
            ENNReal.ofReal ((10 + 4 * Real.sqrt B) * Real.sqrt d) := by
        intro c hbc hct
        obtain ⟨hc, _, hv, _, hη₁, hη₂, hZ⟩ := point c hbc hct
        have hmean := means L hL₁ c hc
        exact seeded_error_norm hbc hc d B hdpos (by linarith) (by dsimp [B]; positivity)
          hv hη₁ hη₂ hZ hmean.2.2 hmean.2.1
      refine ⟨fun c hbc hct => ⟨?_, ?_⟩, ?_, ?_⟩
      · intro A hA
        exact Auxiliary1038.seed_volume_derivative hL₁ hbc (point c hbc hct).1 A hA 1 (Or.inr rfl)
      · exact (herr c hbc hct).trans (ENNReal.ofReal_le_ofReal (by dsimp [C]; gcongr; linarith [Real.sqrt_nonneg B]))
      · exact seeded_mark_final_bound hL₁ hbt d h B hdpos hdsmall hh hbsub hb
          (fun c hbc hct => (point c hbc hct).1) (fun c hbc hct => (point c hbc hct).2.2.1) hD0 herr
          hclock (fun x hx => (hspeed x hx).1)
      · refine (hD0 t hbt le_rfl).trans (ENNReal.ofReal_le_ofReal ?_)
        apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg d)
        dsimp only [C]
        nlinarith [Real.sqrt_nonneg B, mul_nonneg hh (Real.sqrt_nonneg B)])
    pairUpper seedUpper residual generator window
  let finalMoments := stopped_volume_moment_final_induction_of_inputs refined evolution low window
  obtain ⟨D, hD, Lm, hMom⟩ := stopped_normalized_volume_moments_of_inputs finalMoments
    (n + 1) δ M c₀ K K' hc₀ hc₀₁
  refine ⟨D, hD, Lm, fun L hL T hH β hβ hs hT => ?_⟩
  obtain ⟨_, hbound, heq⟩ := hMom L hL T hH β hβ hs hT (n + 1) (by omega) le_rfl
  have hvolume : volumeBiased L β (fun A => ((A.encard : ℝ≥0∞) /
      ENNReal.ofReal (zetaReal L β)) ^ n) =
      volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) := by
    unfold volumeBiased
    congr 1
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
    simp only [normalizedVolume]
    rw [ENNReal.ofReal_div_of_pos (Auxiliary214.zetaReal_pos' hβ), ENNReal.ofReal_toReal hω]
  rw [hvolume, ← Nat.add_sub_cancel n 1, heq]
  exact ENNReal.ofReal_le_ofReal hbound

-- The shape-test tail uses stopped volume moments.
set_option linter.unusedVariables false in
theorem marked_same_end_pair_test_contact_bound_of_inputs
    (h_attachment_row_marginal_and_loss_bounds :
      ∃ C : ℝ, 0 < C ∧ ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let G := flowG L β
          let χ := chiReal L β
          let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                  mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
          (∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
            attachmentRow L β (fun _ _ => 1) A = ENNReal.ofReal (attachRate L β 1 A)) ∧
          (∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
            volumeBiased L β (attachmentRow L β f) = pair f) ∧
          ∀ (A B : Finset (Fin 6 → ℤ)) (m : ℕ), A.Nonempty → Disjoint A B → m = 1 ∨ m = 2 →
            attachRate L β m A ≤ G⁻¹ ∧ 0 ≤ contactLoss L β m A B ∧ contactLoss L β m A B ≤ C / G)
    (h_weighted_triple_contact_bound :
      ∀
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
        (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let Site := Fin 6 → ℤ
              let G := flowG L β
              let χ := chiReal L β
              let lam := flowLambda L β
              let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
                rootBracket L β (fun ω A =>
                  ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                    (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                  ENNReal.ofReal (G * χ ^ 2)
              let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
              let D (m : ℕ) := finLift (attachRate L β m)
              let Dstar := fun A => 1 + D 1 A + D 2 A
              let κ : ℝ := (1 / 250 : ℝ) / 8
              E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A ^ 2)) +
                  E (fun A C => Y A C ^ 2 * ENNReal.ofReal (Dstar A * Dstar C)) ≤
                ENNReal.ofReal (C * lam ^ (1 + κ)))
    (h_truncate_pair_contact_loss_volume_marks :
      ∀ (i j : ℕ) (ρ P : ℝ) (hρ : 0 < ρ) (hP : 0 < P)
        (hcost : ρ * (i + j : ℝ) < ((1 / 250 : ℝ) / 8) / 8)
        (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
        (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8),
        ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
          ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
            ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
              entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
              let Site := Fin 6 → ℤ
              let G := flowG L β
              let χ := chiReal L β
              let ζ := zetaReal L β
              let lam := flowLambda L β
              let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
                rootBracket L β (fun ω A =>
                  ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                    (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
                  ENNReal.ofReal (G * χ ^ 2)
              let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
              let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
              let ell (m : ℕ) (A C : Finset Site) :=
                ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
                  (offMoment L β A m x - offMoment L β (A ∪ C) m x)
              let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
                ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
              let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
              ∀ m : ℕ, (m = 1 ∨ m = 2) →
                let good := fun A B => Z A ≤ ENNReal.ofReal (lam ^ (-ρ)) ∧
                  Z B ≤ ENNReal.ofReal (lam ^ (-ρ))
                let F := fun A B => mark i j A B * Y A B * loss m A B
                E (fun A B => if good A B then F A B else 0) ≤
                  ENNReal.ofReal (lam ^ (-ρ * (i + j : ℝ))) * E (fun A B => Y A B * loss m A B) ∧
                E (fun A B => if good A B then 0 else F A B) ≤ ENNReal.ofReal (C * lam ^ P))
    (C_f : ℝ) (hC_f : 0 ≤ C_f)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let ζ := zetaReal L β
          let lam := flowLambda L β
          let E (f : Set Site → Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            rootBracket L β (fun ω A =>
              ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
                (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C * f A C) /
              ENNReal.ofReal (G * χ ^ 2)
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
            (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          let mark (i j : ℕ) (A C : Set Site) := Z A ^ i * Z C ^ j
          let D₁ := finLift (attachRate L β 1)
          let κ : ℝ := (1 / 250 : ℝ) / 8
          let ca := κ / 4
          ∀ f : Finset Site → ℝ≥0∞,
            (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
            (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
            volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal lam →
            let q := finLift (fun A => R A (Y A))
            let Q₂ := volumeBiased L β (fun A => q A ^ 2)
            E (fun A C => finLift f A * Y A C) = volumeBiased L β (fun A => finLift f A * q A) ∧
            Q₂ ≤ E (fun A C => ENNReal.ofReal (D₁ A) * Y A C ^ 2) ∧
            E (fun A C => ENNReal.ofReal (D₁ A) * Y A C ^ 2) ≤ ENNReal.ofReal (C * lam ^ (1 + κ)) ∧
            E (fun A C => finLift f A * Y A C) ≤
              ENNReal.ofReal (C * lam ^ ((1 + κ) / 2)) *
                (volumeBiased L β (fun A => finLift f A ^ 2)) ^ (1 / 2 : ℝ) ∧
            E (fun A C => finLift f A * Y A C) ≤ ENNReal.ofReal (C * lam ^ (1 + κ / 2)) ∧
            ∀ i j : ℕ, i + j ≤ 2 →
              E (fun A C => mark i j A C * finLift f A * Y A C) ≤
                ENNReal.ofReal (C * lam ^ (1 + ca)) := by
  obtain ⟨_, _, hrow⟩ := h_attachment_row_marginal_and_loss_bounds
  obtain ⟨Lr, hrow⟩ := hrow δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨Cw, hCw, Lw, hweight⟩ := h_weighted_triple_contact_bound δ M c₀ K K' hc₀ hc₀₁ hδ
  obtain ⟨Ls, hsmall⟩ := Auxiliary269.exists_entryJ_small hc₀ (by norm_num : (0 : ℝ) < 1)
  obtain ⟨g₀, hg₀, Lg, hgrowth⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₀₁
  let N : ℕ := 128004
  obtain ⟨D, hD, Lm, hMoments⟩ := stopped_mark_moment N δ M c₀ K K' hc₀ hc₀₁
  let Ctail : ℝ := 2 * D * C_f ^ 2 * g₀⁻¹ ^ 3
  have htail₀ : 0 ≤ Ctail := by dsimp [Ctail]; positivity
  let Cout : ℝ := Cw + 1 + Cw + Ctail
  have hCout : Cw + 1 ≤ Cout := by dsimp [Cout]; linarith
  refine ⟨Cout, by linarith, max (max (max Lr Lw) (max Ls Lg)) (max Lm 1), ?_⟩
  intro L hL T hH β hβ hs hT Site G χ ζ lam E Y Z R mark D₁ κ ca f _ hf hf₂ q Q₂
  have ⟨hr₁, hr₂, hr₃⟩ := hrow L (by omega) T hH β hβ hs hT
  have hw := hweight L (by omega) T hH β hβ hs hT
  change ∀ F, volumeBiased L β (attachmentRow L β F) = E F at hr₂
  have hG : 0 < G := Auxiliary282.flowG_pos_stopped (by omega) hH hβ hs hT
  have hq : q = attachmentRow L β Y := rfl
  have hf_fin (A : Finset Site) (hA : A.Nonempty) : finLift f (A : Set Site) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((finLift_coe f A).trans_le (hf A hA))
  have hmono {F F' : Set Site → Set Site → ℝ≥0∞}
      (h : ∀ A C, A.Nonempty → F A C ≤ F' A C) :
      E F ≤ E F' := by
    dsimp only [E]
    unfold rootBracket
    exact ENNReal.div_le_div_right (lintegral_mono fun ω => ENNReal.div_le_div_right
      (tsum_le_tsum fun C => mul_le_mul_right (h _ _ ⟨0, mem_cluster_self ω 0⟩) _) _) _
  have hId : E (fun A C => finLift f A * Y A C) =
      volumeBiased L β (fun A => finLift f A * q A) := by
    rw [hq]
    exact (hr₂ (fun A C => finLift f A * Y A C)).symm.trans
      (attachmentRow_mul_left_at_root L β Y (finLift f) hf_fin)
  have hQ : Q₂ ≤ E (fun A C => ENNReal.ofReal (D₁ A) * Y A C ^ 2) := by
    change volumeBiased L β (fun A => q A ^ 2) ≤ _
    rw [← hr₂ (fun A C => ENNReal.ofReal (D₁ A) * Y A C ^ 2),
      attachmentRow_mul_left_at_root L β (fun A C => Y A C ^ 2)
      (fun A => ENNReal.ofReal (D₁ A)) (fun _ _ => ENNReal.ofReal_ne_top)]
    apply Auxiliary301.volumeBiased_mono_root
    intro A hA
    by_cases hfin : A.Finite
    · let B := hfin.toFinset
      have hB : (B : Set Site) = A := hfin.coe_toFinset
      have hBne : B.Nonempty := ⟨0, by change 0 ∈ (B : Set Site); rwa [hB]⟩
      rw [← hB, hq]
      rw [attachmentRow_coe L β Y B, attachmentRow_coe L β (fun A C => Y A C ^ 2) B]
      change _ ≤ ENNReal.ofReal (finLift (attachRate L β 1) (B : Set Site)) * _
      rw [finLift_coe]
      have hmass := hr₁ B hBne
      rw [attachmentRow_coe] at hmass
      simp only [mul_one] at hmass
      exact (Auxiliary301.sq_row_le L β (ENNReal.ofReal (G * χ))
        (ENNReal.ofReal (G * χ * B.card)) B).trans_eq (congrArg (· * _) hmass)
    · simp [q, finLift, hfin]
  have hW : E (fun A C => ENNReal.ofReal (D₁ A) * Y A C ^ 2) ≤
      ENNReal.ofReal (Cw * lam ^ (1 + κ)) := by
    refine le_trans ?_ (le_self_add.trans hw)
    refine hmono (F := fun A C => ENNReal.ofReal (D₁ A) * Y A C ^ 2) (F' := fun A C =>
      Y A C ^ 2 * ENNReal.ofReal ((1 + D₁ A + finLift (attachRate L β 2) A) ^ 2)) ?_
    intro A C _
    rw [mul_comm]
    gcongr
    have hD (k : ℕ) : 0 ≤ finLift (attachRate L β k) A := by
      unfold finLift
      split_ifs with hfin
      · unfold attachRate
        exact div_nonneg ENNReal.toReal_nonneg (by positivity)
      · exact le_rfl
    nlinarith [hD 1, hD 2, sq_nonneg (finLift (attachRate L β 1) A +
      finLift (attachRate L β 2) A)]
  have hlam : 0 < lam := by
    obtain ⟨hβhalf, _⟩ := Auxiliary269.lambda_le_of_stopped (by omega) hH hβ hs hT
    exact flowLambda_pos (by omega) (by linarith) (by simpa using hβ)
  have hCw' : Cw ^ (1 / 2 : ℝ) ≤ Cw + 1 := by
    rw [← Real.sqrt_eq_rpow]
    nlinarith [Real.sq_sqrt hCw.le, sq_nonneg (Real.sqrt Cw - 1)]
  have htest : E (fun A C => finLift f A * Y A C) ≤
      ENNReal.ofReal (Cw ^ (1 / 2 : ℝ) * lam ^ ((1 + κ) / 2)) *
        volumeBiased L β (fun A => finLift f A ^ 2) ^ (1 / 2 : ℝ) := by
    rw [hId]
    calc _ ≤ (volumeBiased L β (fun A => finLift f A ^ 2) * Q₂) ^ (1 / 2 : ℝ) :=
          le_half_power_of_sq_le (Auxiliary214.volumeBiased_cs hβ (finLift f) q)
      _ ≤ _ := by
        rw [half_power_mul, mul_comm, ← ofReal_half_power hCw.le hlam.le]
        gcongr
        exact hQ.trans hW
  have hunmarked : E (fun A C => finLift f A * Y A C) ≤
      ENNReal.ofReal (Cw ^ (1 / 2 : ℝ) * lam ^ (1 + κ / 2)) := by
    refine htest.trans ?_
    calc _ ≤ ENNReal.ofReal (Cw ^ (1 / 2 : ℝ) * lam ^ ((1 + κ) / 2)) *
          ENNReal.ofReal lam ^ (1 / 2 : ℝ) := by gcongr
      _ = _ := by
        rw [ENNReal.ofReal_rpow_of_nonneg hlam.le (by norm_num),
          ← ENNReal.ofReal_mul (by positivity), mul_assoc, ← Real.rpow_add hlam]
        congr 3
        ring
  refine ⟨hId, hQ, hW.trans ?_, htest.trans ?_, hunmarked.trans ?_, ?_⟩
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      ((by linarith : Cw ≤ Cw + 1).trans hCout) (Real.rpow_nonneg hlam.le _))
  · exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (hCw'.trans hCout) (Real.rpow_nonneg hlam.le _))) _
  · exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
      (hCw'.trans hCout) (Real.rpow_nonneg hlam.le _))
  · have hL₁ : 1 ≤ L := by omega
    obtain ⟨_, hlam0⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hH hβ hs hT
    have hlam₁ : lam ≤ 1 := hlam0.trans (hsmall L (by omega) hL₁)
    obtain ⟨β₀, hβ₀lo, hβ₀le, hentry⟩ := Auxiliary269.exists_entry_time hL₁ hβ hs
    let b₀ : ℝ≥0 := ⟨β₀, by linarith⟩
    have hb₀ : (b₀ : ℝ≥0∞) < criticalIntensity L := by
      exact (ENNReal.coe_le_coe.mpr (show b₀ ≤ β from hβ₀le)).trans_lt hβ
    have hgrowth' : g₀ * lam ^ (0.287 : ℝ) ≤ G :=
      (hgrowth L (by omega) T hH b₀ hb₀ hentry β hβ hs hT).2.2
    have hden : 0 < G * χ ^ 2 := mul_pos hG (sq_pos_of_pos (Auxiliary214.chiReal_pos' hβ))
    have hgen := moment_generator hL₁ hβ
    have hleft (F : Set Site → ℝ≥0∞) :
        E (fun A _ => F A) = volumeBiased L β (fun A => ENNReal.ofReal (D₁ A) * F A) := by
      dsimp only [E]
      rw [hgen.2.2.1 F, mul_comm, ENNReal.mul_div_cancel_right
        (ENNReal.ofReal_pos.mpr hden).ne' ENNReal.ofReal_ne_top]
    have hright (F : Set Site → ℝ≥0∞)
        (hF : ∀ (z : Site) (A : Set Site), F ((· + z) '' A) = F A) :
        E (fun _ C => F C) = volumeBiased L β (fun A => ENNReal.ofReal (D₁ A) * F A) := by
      dsimp only [E]
      rw [hgen.2.2.2.1 F hF, mul_comm, ENNReal.mul_div_cancel_right
        (ENNReal.ofReal_pos.mpr hden).ne' ENNReal.ofReal_ne_top]
    have hadd (F F' : Set Site → Set Site → ℝ≥0∞) :
        E (fun A C => F A C + F' A C) = E F + E F' := by
      dsimp only [E]
      rw [← ENNReal.add_div]
      congr 1
      simpa only [mul_add] using Auxiliary45.rootBracket_pair_add hβ
        (fun A C => (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C * F A C)
        (fun A C => (A.encard : ℝ≥0∞) * (C.encard : ℝ≥0∞) * mergeRate L A C * F' A C)
    have hmul (c : ℝ≥0∞) (hc : c ≠ ⊤) (F : Set Site → Set Site → ℝ≥0∞) :
        E (fun A C => c * F A C) = c * E F := by
      dsimp only [E]
      unfold rootBracket
      rw [← mul_div_assoc, ← lintegral_const_mul' c _ hc]
      congr 2
      funext ω
      simp_rw [mul_left_comm (_ * _ * _) c, ENNReal.tsum_mul_left, mul_div_assoc]
    have hDcap {A : Set Site} (hA : A.Nonempty) : ENNReal.ofReal (D₁ A) ≤ ENNReal.ofReal G⁻¹ := by
      unfold D₁ finLift
      split_ifs with hfin
      · apply ENNReal.ofReal_le_ofReal
        have hF : hfin.toFinset.Nonempty := Finset.coe_nonempty.mp (hfin.coe_toFinset.symm ▸ hA)
        exact (hr₃ _ ∅ 1 hF (by simp) (Or.inl rfl)).1
      · simp
    have hfcap {A : Set Site} (hA : A.Nonempty) : finLift f A ≤ ENNReal.ofReal (C_f / G) := by
      unfold finLift
      split_ifs with hfin
      · exact hf _ (Finset.coe_nonempty.mp (hfin.coe_toFinset.symm ▸ hA))
      · exact bot_le
    have hZM : volumeBiased L β (fun A => Z A ^ N) ≤ ENNReal.ofReal D :=
      hMoments L (by omega) T hH β hβ hs hT
    have hmarginal : volumeBiased L β (fun A => ENNReal.ofReal (D₁ A) * Z A ^ N) ≤
        ENNReal.ofReal G⁻¹ * ENNReal.ofReal D := by
      refine (Auxiliary301.volumeBiased_mono_root L β (F' :=
        fun A => ENNReal.ofReal G⁻¹ * Z A ^ N) ?_).trans ?_
      · intro A hA
        exact mul_le_mul_left (hDcap ⟨0, hA⟩) _
      · rw [Auxiliary214.volumeBiased_const_mul' L β _ ENNReal.ofReal_ne_top]
        exact mul_le_mul_right hZM _
    have hmass : E (fun A C => Z A ^ N + Z C ^ N) ≤ ENNReal.ofReal (2 * D * G⁻¹) := by
      rw [hadd (fun A _ => Z A ^ N) (fun _ C => Z C ^ N), hleft (fun A => Z A ^ N),
        hright (fun A => Z A ^ N)]
      · refine (add_le_add hmarginal hmarginal).trans_eq ?_
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
        congr 1
        ring
      · intro z A
        dsimp only [Z]
        rw [(add_left_injective z).encard_image]
    have hcontact : E (fun A C => Y A C ^ 2) ≤ ENNReal.ofReal (Cw * lam ^ (1 + κ)) := by
      refine (hmono (F := fun A C => Y A C ^ 2) (F' := fun A C =>
        Y A C ^ 2 * ENNReal.ofReal ((1 + D₁ A + finLift (attachRate L β 2) A) ^ 2)) ?_).trans
        (le_self_add.trans hw)
      intro A C _
      have hD (k : ℕ) : 0 ≤ finLift (attachRate L β k) A := by
        unfold finLift
        split_ifs with hfin
        · unfold attachRate
          exact div_nonneg ENNReal.toReal_nonneg (by positivity)
        · exact le_rfl
      refine le_mul_of_one_le_right' ?_
      rw [← ENNReal.ofReal_one]
      have hsum := sq_nonneg (finLift (attachRate L β 1) A + finLift (attachRate L β 2) A)
      exact ENNReal.ofReal_le_ofReal (by nlinarith [hD 1, hD 2])
    let ρ : ℝ := 1 / 64000
    let b := ENNReal.ofReal (lam ^ (-ρ))
    let a := ENNReal.ofReal (lam ^ (2 : ℝ))
    let B := ENNReal.ofReal (C_f / G)
    have hb : 1 ≤ b := by
      rw [← ENNReal.ofReal_one]
      exact ENNReal.ofReal_le_ofReal (Real.one_le_rpow_of_pos_of_le_one_of_nonpos hlam hlam₁ (by norm_num [ρ]))
    have hab : a * b ^ (128000 : ℕ) = 1 := by
      dsimp only [a, b]
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hlam.le _),
        ← ENNReal.ofReal_mul (Real.rpow_nonneg hlam.le _), ← Real.rpow_natCast,
        ← Real.rpow_mul hlam.le, ← Real.rpow_add hlam]
      norm_num [ρ]
    have hb₂ : b ^ (2 : ℕ) = ENNReal.ofReal (lam ^ (-(2 * ρ))) := by
      dsimp only [b]
      rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hlam.le _), ← Real.rpow_natCast,
        ← Real.rpow_mul hlam.le]
      norm_num
    have hgood : b ^ (2 : ℕ) * E (fun A C => finLift f A * Y A C) ≤
        ENNReal.ofReal ((Cw + 1) * lam ^ (1 + ca)) := by
      rw [hb₂]
      refine (mul_le_mul_right hunmarked _).trans ?_
      rw [← ENNReal.ofReal_mul (by positivity),
        show lam ^ (- (2 * ρ)) * (Cw ^ (1 / 2 : ℝ) * lam ^ (1 + κ / 2)) =
          Cw ^ (1 / 2 : ℝ) * (lam ^ (- (2 * ρ)) * lam ^ (1 + κ / 2)) by ring,
        ← Real.rpow_add hlam]
      apply ENNReal.ofReal_le_ofReal
      have hpow : lam ^ (-(2 * ρ) + (1 + κ / 2)) ≤ lam ^ (1 + ca) :=
        Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (by norm_num [ρ, ca, κ])
      exact (mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hCw.le _)).trans
        (mul_le_mul_of_nonneg_right hCw' (Real.rpow_nonneg hlam.le _))
    have htail : (a * B ^ 2) * ENNReal.ofReal (2 * D * G⁻¹) ≤
        ENNReal.ofReal (Ctail * lam ^ (1 + ca)) := by
      have hGi : G⁻¹ ≤ g₀⁻¹ * lam ^ (-(0.287 : ℝ)) := by
        rw [Real.rpow_neg hlam.le, ← mul_inv]
        exact inv_anti₀ (by positivity) hgrowth'
      have hGi₀ : 0 ≤ G⁻¹ := by positivity
      dsimp only [a, B]
      rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      calc lam ^ (2 : ℝ) * (C_f / G) ^ 2 * (2 * D * G⁻¹) =
          (2 * D * C_f ^ 2) * (lam ^ (2 : ℝ) * G⁻¹ ^ 3) := by rw [div_eq_mul_inv]; ring
        _ ≤ (2 * D * C_f ^ 2) * (lam ^ (2 : ℝ) * (g₀⁻¹ * lam ^ (-(0.287 : ℝ))) ^ 3) := by
          gcongr
        _ = Ctail * lam ^ (2 - 0.287 * 3 : ℝ) := by
          rw [mul_pow, ← Real.rpow_natCast (lam ^ (-(0.287 : ℝ))), ← Real.rpow_mul hlam.le]
          dsimp only [Ctail]
          have hr : (2 - 0.287 * 3 : ℝ) = 2 + (-(0.287 : ℝ)) * (↑(3 : ℕ) : ℝ) := by norm_num
          rw [hr, Real.rpow_add hlam]
          ring
        _ ≤ _ := mul_le_mul_of_nonneg_left
          (Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (by norm_num [ca, κ])) htail₀
    intro i j hij
    calc E (fun A C => mark i j A C * finLift f A * Y A C)
        ≤ E (fun A C => (b ^ (2 : ℕ) * (finLift f A * Y A C) + Y A C ^ 2) +
          (a * B ^ 2) * (Z A ^ N + Z C ^ N)) := by
          exact hmono (F := fun A C => mark i j A C * finLift f A * Y A C)
            (F' := fun A C => (b ^ (2 : ℕ) * (finLift f A * Y A C) + Y A C ^ 2) +
              (a * B ^ 2) * (Z A ^ N + Z C ^ N)) fun A C hA =>
                marked_pointwise (Z A) (Z C) (finLift f A) (Y A C) b a B i j hij hb hab (hfcap hA)
      _ = b ^ (2 : ℕ) * E (fun A C => finLift f A * Y A C) + E (fun A C => Y A C ^ 2) +
          (a * B ^ 2) * E (fun A C => Z A ^ N + Z C ^ N) := by
          let F := fun A C => finLift f A * Y A C
          let U := fun A C => Y A C ^ 2
          let V := fun A C => Z A ^ N + Z C ^ N
          change E (fun A C => (b ^ (2 : ℕ) * F A C + U A C) + (a * B ^ 2) * V A C) =
            b ^ (2 : ℕ) * E F + E U + (a * B ^ 2) * E V
          rw [hadd (fun A C => b ^ (2 : ℕ) * F A C + U A C) (fun A C => (a * B ^ 2) * V A C),
            hadd (fun A C => b ^ (2 : ℕ) * F A C) U, hmul _ (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) F,
            hmul _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.pow_ne_top ENNReal.ofReal_ne_top)) V]
      _ ≤ ENNReal.ofReal ((Cw + 1) * lam ^ (1 + ca)) +
          ENNReal.ofReal (Cw * lam ^ (1 + ca)) +
          ENNReal.ofReal (Ctail * lam ^ (1 + ca)) := by
          refine add_le_add (add_le_add hgood (hcontact.trans ?_))
            ((mul_le_mul_right hmass _).trans htail)
          apply ENNReal.ofReal_le_ofReal
          exact mul_le_mul_of_nonneg_left
            (Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (by norm_num [ca, κ])) hCw.le
      _ = _ := by
          rw [← ENNReal.ofReal_add (by positivity) (by positivity),
            ← ENNReal.ofReal_add (by positivity) (by positivity)]
          congr 1
          dsimp only [Cout]
          ring

end Z6

end
