module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.SquareDiagram
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters

import Z6.Assembly.BoxTruncation
import Z6.Evolution.DeficitPositivityAux
import Z6.Evolution.Generator
import Z6.Foundations.ClusterConditioning
import Z6.Foundations.FlowVariables
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.EntryCalibratedScalarSlopesAux2
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.PathDeficitsLeClosingCycle
import all Z6.Proofs.RankOnePathDeficitLossIdentities
import Z6.Proofs.SpatialForcingDefinitionIdentity
import Z6.Proofs.SpatialForcingIdentity
import Z6.Proofs.SpatialMassFirstDerivative
import Z6.Proofs.StoppedOneLoopCoefficientsAndForcings

/-!
# Stopped one-loop loss coefficients

Combine the rank-two cycle laws with the rank-one path deficit estimates. The Fourier identity
converts the second displacement moment to two curvatures.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators
open scoped RealInnerProductSpace

namespace Z6

private theorem entry_power_bound {c₀ C p η : ℝ} (hC : 0 < C) (hp : 0 < p) (hη : 0 < η) :
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ x : ℝ, 0 ≤ x → x ≤ c₀⁻¹ * entryJ L → C * x ^ p ≤ η := by
  have hj : Tendsto (fun L => c₀⁻¹ * entryJ L) atTop (𝓝 0) := by
    simpa only [mul_zero] using (tendsto_const_nhds (x := c₀⁻¹)).mul Auxiliary603.tendsto_entryJ
  have hc : ContinuousAt (fun y : ℝ => C * y ^ p) 0 :=
    continuousAt_const.mul (Real.continuousAt_rpow_const 0 p (Or.inr hp.le))
  have ht : Tendsto (fun L => C * (c₀⁻¹ * entryJ L) ^ p) atTop (𝓝 0) := by
    have hz : C * (0 : ℝ) ^ p = 0 := by simp [Real.zero_rpow hp.ne']
    have ht := hc.tendsto.comp hj
    rw [hz] at ht
    exact ht
  obtain ⟨L₀, hL₀⟩ := eventually_atTop.mp (ht.eventually (gt_mem_nhds hη))
  exact ⟨L₀, fun L hL x hx hle =>
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hle hp.le) hC.le).trans (hL₀ L hL).le⟩

private abbrev Site := Fin 6 → ℤ

private abbrev Wave := EuclideanSpace ℝ (Fin 6)

-- Take the summability projection of the spatial forcing estimate.
private theorem displacement_summable {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) :=
  (spatial_forcing_identity_of_inputs.{0}
    (fun _ _ _ J hJ f _ hb => merger_generator_deriv J hJ f hb)
    (fun l b A x _ hE => cluster_conditioning_indep l b A x hE)
    (fun _ hl _ hb₀ hb => spatial_forcing_definition_identity hl hb₀ hb)
    box_truncation (fun _ hl _ hb => subcritical_uniform_integrability hl hb)
    (fun _ hl _ hb => spatial_mass_first_derivative_of_inputs.{0}
      (fun _ _ _ J hJ f _ hb' => merger_generator_deriv J hJ f hb')
      (fun l b A x _ hE => cluster_conditioning_indep l b A x hE)
      box_truncation (fun _ hl' _ hb' => subcritical_uniform_integrability hl' hb') hl hb)
    hL hβ₀ hβ).2.2.2.1

-- The displacement measure is atomic, so its squared-norm integral is the weighted series.
private theorem fourier_curvature {f : Site → ℝ} {F : Wave → ℂ} (hf : ∀ z, 0 ≤ f z)
    (hm : Summable f) (hs : Summable (fun z => ‖latticeEuclid z‖ ^ 2 * f z))
    (hF : ∀ k, F k = ∑' z, (f z : ℂ) * F16.latticePhase k z) :
    ContDiffAt ℝ 2 F 0 ∧
      -(Laplacian.laplacian F 0).re = ∑' z, ‖latticeEuclid z‖ ^ 2 * f z := by
  let μ : Measure Wave := Measure.sum fun z => ENNReal.ofReal (f z) • Measure.dirac (latticeEuclid z)
  have hmass : μ univ < ⊤ := by
    simp only [μ, Measure.sum_apply_of_countable, smul_apply, smul_eq_mul,
      Measure.dirac_apply_of_mem (mem_univ _), mul_one]
    rw [← ENNReal.ofReal_tsum_of_nonneg hf hm]
    exact ENNReal.ofReal_lt_top
  have hmoment : (∫⁻ x, ENNReal.ofReal (‖x‖ ^ 2) ∂μ) =
      ENNReal.ofReal (∑' z, ‖latticeEuclid z‖ ^ 2 * f z) := by
    simp only [μ, lintegral_sum_measure, lintegral_smul_measure, smul_eq_mul, lintegral_dirac]
    simp_rw [mul_comm (ENNReal.ofReal (f _)), ← ENNReal.ofReal_mul (sq_nonneg _)]
    exact (ENNReal.ofReal_tsum_of_nonneg (fun z => mul_nonneg (sq_nonneg _) (hf z)) hs).symm
  have hchar : F = charFun μ := by
    let : IsFiniteMeasure μ := ⟨hmass⟩
    funext k
    rw [hF, charFun_apply]
    unfold μ
    rw [integral_sum_measure]
    · refine tsum_congr fun z => ?_
      rw [integral_smul_measure, integral_dirac, Complex.real_smul, real_inner_comm,
        ENNReal.toReal_ofReal (hf z), F16.latticePhase, mul_comm Complex.I]
    · refine (integrable_const (μ := μ) (1 : ℝ)).mono' (by fun_prop) (ae_of_all _ fun x => ?_)
      simp
  obtain ⟨hC, hΔ⟩ := Auxiliary574.curvature hmass (hmoment ▸ ENNReal.ofReal_lt_top)
  rw [hchar, hΔ, hmoment, ENNReal.toReal_ofReal (tsum_nonneg fun z => mul_nonneg (sq_nonneg _) (hf z))]
  exact ⟨hC, rfl⟩

private theorem displacement_curvature {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hP : lossP L β < ⊤)
    (hFourier : ∀ k, (∑' z, (lossRDisp L β z : ℂ) * F16.latticePhase k z) =
      phasedCycleSum L β 2 1 k + 2 * phasedPathDeficit L β 1 k) :
    Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) ∧
    ContDiffAt ℝ 2 (phasedCycleSum L β 2 1) 0 ∧
    ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0 ∧
    (∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) / (cycleUnitU L β 2 * xiSqReal L β) =
      spatialCycleCoeff L β 2 1 + 2 * spatialPathDeficitCoeff L β 1 := by
  have hR₂ := displacement_summable hL hβ₀ hβ
  have hQ₀ := Auxiliary47.lossQDisp_nonneg L β
  have hR₀ (z : Site) : 0 ≤ lossRDisp L β z :=
    add_nonneg ENNReal.toReal_nonneg (mul_nonneg (by norm_num) (hQ₀ z))
  have hQ := (Auxiliary555.hQ_all hβ).1
  have hPsum := ENNReal.summable_toReal ((Auxiliary47.lossPDisp_mass hβ) ▸ hP.ne)
  have hR : Summable (lossRDisp L β) := hPsum.add (hQ.mul_left 2)
  have hQ₂ : Summable (fun z => ‖latticeEuclid z‖ ^ 2 * lossQDisp L β z) :=
    Summable.of_nonneg_of_le (fun z => mul_nonneg (sq_nonneg _) (hQ₀ z))
      (fun z => mul_le_mul_of_nonneg_left
        (by unfold lossRDisp; linarith [hQ₀ z, ENNReal.toReal_nonneg (a := lossPDisp L β z)])
        (sq_nonneg _)) hR₂
  have hH := (fourier_curvature hQ₀ hQ hQ₂ (Auxiliary555.phasedPath_one hβ hQ)).1
  let H := phasedPathDeficit L β 1
  let C := phasedCycleSum L β 2 1
  have hE : (C + (2 : ℂ) • H) =
      fun k => ∑' z, (lossRDisp L β z : ℂ) * F16.latticePhase k z :=
    funext fun k => (hFourier k).symm
  obtain ⟨hTotal, hMoment⟩ := fourier_curvature hR₀ hR hR₂ (congrFun hE)
  have h2H : ContDiffAt ℝ 2 ((2 : ℂ) • H) 0 := by
    change ContDiffAt ℝ 2 (fun k => (2 : ℂ) • H k) 0
    exact hH.const_smul (2 : ℂ)
  have hC : ContDiffAt ℝ 2 C 0 := by
    simpa only [Pi.add_apply, add_sub_cancel_right] using hTotal.sub h2H
  rw [hC.laplacian_add h2H, InnerProductSpace.laplacian_smul (2 : ℂ) hH] at hMoment
  refine ⟨hR₂, hC, hH, ?_⟩
  rw [← hMoment]
  have hre (w : ℂ) : ((2 : ℂ) • w).re = 2 * w.re := by
    norm_num [smul_eq_mul, Complex.mul_re]
  simp only [spatialCycleCoeff, spatialPathDeficitCoeff, Complex.add_re, hre, C]
  ring

theorem stopped_one_loop_loss_coefficient_bounds_of_inputs_v3
    (h_fixed_rank_scalar_cycle_laws :
    ∀ (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r) (R : ℕ) (_hR : max r 2700 ≤ R) (_hReven : Even R) (Cb CopAbs : ℝ)
    (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c ce) ∧
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let c₂ := fun (b : ℝ) (r : ℕ) [NeZero r] (i : Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector [0, i])
        let c₃ := fun (b : ℝ) (r : ℕ) [NeZero r] (m : Fin 3 → Fin r) =>
          normalizedCycleSum L b.toNNReal r (markVector (List.ofFn m))
        let target := fun (r : ℕ) (m : Fin 3 → Fin r) =>
          if Function.Injective m then threeMarkConstDistinct r else threeMarkConstDoubled r
        (∀ (i : Fin r), i ≠ 0 → ∀ m : Fin 3 → Fin r, 2 ≤ (Finset.univ.image m).card →
          |c₂ β r i - cycleConst r| + |c₃ β r m - target r m| ≤ C * lam ^ (c ce)) ∧
        (2700 ≤ r → Even r →
          |c₂ β r 0 - (cycleConst (r - 1) + 2 * cycleConst r)| ≤ C * lam ^ (c ce)))
    (h_fixed_rank_spatial_cycle_laws :
    ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (_hδ : δ ≤ 1e-8)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ (r : ℕ) (_ : NeZero r), 2 ≤ r → ∀ (R : ℕ) (_ : NeZero R), max r 2700 ≤ R → Even R →
    ∃ c₁ : ℝ → ℝ, (∀ ce : ℝ, 0 < ce → 0 < c₁ ce) ∧
    ∃ c₂ > (0 : ℝ),
    ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    (∀ ce Ce : ℝ, 0 < ce → 0 < Ce →
      ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      (∀ βe : ℝ≥0, (βe : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 8 ≤ flowTime L βe → flowTime L βe ≤ entryS0 L →
        F20b.EarlyCycleSystem R (1 / 2) ce 1 Ce L βe) →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ i : Fin r, i ≠ 0 →
          |spatialCycleCoeff L β r i - spatialCycleConst r i.val| ≤ C * flowLambda L β ^ (c₁ ce)) ∧
    (∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let ξ := corrLength L β
        let profile := fun (r : ℕ) (i : ℕ) (w : EuclideanSpace ℝ (Fin 6)) =>
          profilePsi w ^ 2 *
            ∫ p, profilePsi p ^ (r - i + 1) * profilePsi (p + w) ^ (i + 1) ∂omegaMeasure
        ∀ i : Fin R, i ≠ 0 → ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
          Integrable (fun p => profilePsi p ^ (R - i.val + 1) *
            profilePsi (p + w) ^ (i.val + 1)) omegaMeasure ∧
          ‖phasedCycleSum L β R i (ξ⁻¹ • w) / (cycleUnitU L β R : ℂ) -
              (profile R i.val w : ℂ)‖ ≤ C * lam ^ c₂))
    (h_uniform_finite_rank_path_deficit_descent :
    ∀ (Cboundary : ℝ) (_hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∀ M : ℝ, ∃ CM > (0 : ℝ), ∀ n₀ : ℕ, ∀ ε > (0 : ℝ),
    ∃ N : ℕ, Odd N ∧ max 2701 (n₀ + 1) ≤ N ∧ CM / ε ≤ (N : ℝ) ∧
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
    ∃ L₀ : ℕ,
      ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let eH (n : ℕ) [NeZero n] := normalizedPathDeficit L β n - cycleConst (n + 1)
        let eA (n : ℕ) [NeZero n] (i : Fin n) :=
          normalizedMarkedPathDeficit L β n i - cycleConst (n + 2)
        let eK (n : ℕ) [NeZero n] :=
          normalizedSecondMomentPathDeficit L β n - cycleConst (n + 1) - 2 * cycleConst (n + 2)
        let eξ (n : ℕ) [NeZero n] :=
          spatialPathDeficitCoeff L β n -
            (2 * cycleConst (n + 1) + ((n : ℝ) + 2) * spatialConst (n + 3))
        ∀ (n : ℕ) [NeZero n], n ≤ n₀ → ∀ i : Fin n,
          |eH n| + |eA n i| + |eK n| + |eξ n| ≤ ε)
    (h_rank_one_path_deficit_loss_identities :
    ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : EuclideanSpace ℝ (Fin 6)),
    let f := finLift fun A => (A.card : ℝ) * boundaryDeficit L β A 1 1 + boundaryDeficit L β A 1 2
    let transform := fun z => (lossRDisp L β z : ℂ) * F16.latticePhase k z
    lossP L β = cycleSum L β 2 (markVector [0, 1]) ∧ lossP L β < ⊤ ∧
    lossQ L β = pathDeficit L β 1 ∧
    lossP2 L β = cycleSum L β 2 (markVector [0, 0, 1]) ∧ lossP2 L β < ⊤ ∧
    Integrable (fun ω => f (cluster ω 0) / ((cluster ω 0).encard : ℝ≥0∞).toReal)
      (percolationMeasure L β) ∧
    clusterAverageReal L β f = markedPathDeficit L β 1 0 + secondMomentPathDeficit L β 1 ∧
    Summable transform ∧
    (∑' z, transform z) = phasedCycleSum L β 2 1 k + 2 * phasedPathDeficit L β 1 k)
    (h_one_loop_loss_constants_rational_values :
        cycleConst 2 = 1 ∧ cycleConst 3 = 1 / 4 ∧ spatialConst 4 = 1 / 20 ∧
    2 * cycleConst 2 + 3 * spatialConst 4 = 43 / 20 ∧ spatialCycleConst 2 1 = 11 / 5 ∧
    (1 : ℝ) + 2 = 3 ∧ (3 : ℝ) * (3 / 2) + 6 * (1 / 4 + 3 / 2) = 15 ∧
    (11 : ℝ) / 5 + 2 * (43 / 20) = 13 / 2)
    (Cboundary : ℝ) (hCboundary : 0 < Cboundary) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ ε > (0 : ℝ), ∃ N : ℕ, 2701 ≤ N ∧ Odd N ∧
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∀ γ ce Ce : ℝ, 0 < γ → 0 < ce → 0 < Ce →
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      EntryFixedRank Cboundary (N + 3) (1 / 2) γ ce 1 Ce L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let U := cycleUnitU L β 2
        let ζ := zetaReal L β
        let P := (lossP L β).toReal
        let Q := lossQ L β
        let P₂ := (lossP2 L β).toReal
        let A := markedPathDeficit L β 1 0
        let H₂ := secondMomentPathDeficit L β 1
        let r₂ := fun z => ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z
        lossP L β < ⊤ ∧ lossP2 L β < ⊤ ∧ Summable r₂ ∧
        ContDiffAt ℝ 2 (phasedCycleSum L β 2 1) 0 ∧
        ContDiffAt ℝ 2 (phasedPathDeficit L β 1) 0 ∧
        |P / U - 1| + |Q / U - 1| + |P₂ / (U * ζ) - 3 / 2| +
          |A / (U * ζ) - 1 / 4| + |H₂ / (U * ζ) - 3 / 2| < ε ∧
        |spatialCycleCoeff L β 2 1 - 11 / 5| + |spatialPathDeficitCoeff L β 1 - 43 / 20| < ε ∧
        |(P + 2 * Q) / U - 3| < ε ∧
        |(3 * P₂ + 6 * (A + H₂)) / (U * ζ) - 15| < ε ∧
        |(∑' z, r₂ z) / (U * xiSqReal L β) - 13 / 2| < ε := by
  intro ε hε
  let η := ε / 20
  have hη : 0 < η := by dsimp [η]; positivity
  obtain ⟨_, _, descent⟩ :=
    h_uniform_finite_rank_path_deficit_descent Cboundary hCboundary Cb CopAbs δ c₀ K K'
      hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth M
  obtain ⟨N, hNodd, hN, _, τd, hτd, descent⟩ := descent 1 η hη
  have hNlarge : 2701 ≤ N := (le_max_left _ _).trans hN
  have hR : max 2 2700 ≤ 2700 := by decide
  have hEven : Even (2700 : ℕ) := ⟨1350, rfl⟩
  obtain ⟨cS, hcS, scalar⟩ :=
    h_fixed_rank_scalar_cycle_laws 2 inferInstance (by decide) 2700 hR hEven Cb CopAbs
      δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τs, hτs, scalar⟩ := scalar M
  obtain ⟨cX, hcX, _, _, spatial⟩ :=
    h_fixed_rank_spatial_cycle_laws Cb CopAbs δ c₀ K K' hc₀ hc₀₁ hδ
      rowLoss rowDecay rowWindow rowPower rowWidth 2 inferInstance
      (by decide) 2700 inferInstance hR hEven
  obtain ⟨τx, hτx, spatial⟩ := spatial M
  refine ⟨N, hNlarge, hNodd, min τd (min τs τx), lt_min hτd (lt_min hτs hτx), ?_⟩
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo γ ce Ce hγ hce hCe
  have hτed := hτle.trans (min_le_left _ _)
  have hτes := hτle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hτex := hτle.trans ((min_le_right _ _).trans (min_le_right _ _))
  obtain ⟨Ld, descent⟩ := descent τe hτe hτed Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo γ ce Ce hγ hce hCe
  obtain ⟨Cs, hCs, Ls, scalar⟩ := scalar τe hτe hτes Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo ce Ce hce hCe
  obtain ⟨Cx, hCx, Lx, spatial⟩ := (spatial τe hτe hτex Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo).1 ce Ce hce hCe
  obtain ⟨LeS, errorS⟩ := entry_power_bound (c₀ := c₀) hCs (hcS ce hce) hη
  obtain ⟨LeX, errorX⟩ := entry_power_bound (c₀ := c₀) hCx (hcX ce hce) hη
  refine ⟨max 1 (max (max Ld (max Ls Lx)) (max LeS LeX)), ?_⟩
  intro L hL T hStanding hFixed β hβ hs hT
  have hLpos : 1 ≤ L := le_trans (le_max_left _ _) hL
  have hLd : Ld ≤ L := by omega
  have hLs : Ls ≤ L := by omega
  have hLx : Lx ≤ L := by omega
  have hLeS : LeS ≤ L := by omega
  have hLeX : LeX ≤ L := by omega
  have hFixed' := Auxiliary572.entryFixedRank_antitone (show 2700 ≤ N + 3 by omega) hFixed
  have hEarly := fun βe hb he ht => (hFixed'.2.2.2.2 βe hb he ht).2.1
  have hD := (descent L hLd T hStanding hFixed β hβ hs hT) 1 (by decide) 0
  let marks : Fin 3 → Fin 2 := ![0, 0, 1]
  have hS := (scalar L hLs T hStanding hEarly β hβ hs hT).1 (1 : Fin 2)
    (by decide) marks (by decide)
  have hX := spatial L hLx T hStanding hEarly β hβ hs hT (1 : Fin 2) (by decide)
  have hSmall := Auxiliary269.lambda_le_of_stopped hLpos hStanding.1 hβ hs hT
  have hβpos : 0 < β := by exact_mod_cast (show 0 < (β : ℝ) by linarith [hSmall.1])
  have hlam : 0 ≤ flowLambda L β :=
    (flowLambda_pos hLpos (by exact_mod_cast hβpos) (by simpa using hβ)).le
  have hErrS := errorS L hLeS _ hlam hSmall.2
  have hErrX := errorX L hLeX _ hlam hSmall.2
  obtain ⟨hP, hPfin, hQ, hP₂, hP₂fin, _, _, _, _⟩ := h_rank_one_path_deficit_loss_identities L β hβ 0
  have hFourier (k : Wave) :
      (∑' z, (lossRDisp L β z : ℂ) * F16.latticePhase k z) =
        phasedCycleSum L β 2 1 k + 2 * phasedPathDeficit L β 1 k := by
    obtain ⟨_, _, _, _, _, _, _, _, hk⟩ := h_rank_one_path_deficit_loss_identities L β hβ k
    exact hk
  obtain ⟨hR, hCycle, hPath, hCurv⟩ := displacement_curvature hLpos hβpos hβ hPfin hFourier
  obtain ⟨hk₂, hk₃, _, hDeficitConst, hCycleConst, hMassConst, hVolumeConst, hSpatialConst⟩ :=
    h_one_loop_loss_constants_rational_values
  intro U ζ P Q P₂ A H₂ r₂
  have hThree : normalizedCycleSum L β 2 (markVector (List.ofFn marks)) = P₂ / (U * ζ) := by
    rw [normalizedCycleSum, sum_markVector, List.length_ofFn]
    change _ = (lossP2 L β).toReal / _
    rw [hP₂]
    have hMarks : List.ofFn marks = [0, 0, 1] := by decide
    rw [hMarks]
    norm_num [U, ζ]
  have hTwo : normalizedCycleSum L β 2 (markVector [0, 1]) = P / U := by
    rw [normalizedCycleSum_two_marks]
    exact congrArg (fun p : ℝ≥0∞ => p.toReal / U) hP.symm
  have hScalar : |P / U - 1| + |P₂ / (U * ζ) - 3 / 2| ≤ η := by
    have hNotInjective : ¬ Function.Injective marks := by decide
    have hTarget : threeMarkConstDoubled 2 = 3 / 2 := by
      simp [threeMarkConstDoubled, hk₂, hk₃]
      norm_num
    have h := hS.trans hErrS
    simpa only [Real.toNNReal_coe, hNotInjective, ite_false, hThree, hTwo, hk₂, hTarget] using h
  have hDeficit :
      |Q / U - 1| + |A / (U * ζ) - 1 / 4| + |H₂ / (U * ζ) - 3 / 2| +
        |spatialPathDeficitCoeff L β 1 - 43 / 20| ≤ η := by
    have hK (x : ℝ) : x - 1 - 2 * (1 / 4) = x - 3 / 2 := by ring
    norm_num only [Nat.cast_one] at hD
    rw [hDeficitConst] at hD
    simpa only [normalizedPathDeficit, normalizedMarkedPathDeficit, normalizedSecondMomentPathDeficit,
      ← hQ, hk₂, hk₃, hK, U, ζ, Q, A, H₂] using hD
  have hSpatial : |spatialCycleCoeff L β 2 1 - 11 / 5| ≤ η := by
    have hIndex : (1 : Fin 2).val = 1 := rfl
    simpa only [hIndex, hCycleConst] using hX.trans hErrX
  have hMassRewrite : (P + 2 * Q) / U - 3 = (P / U - 1) + 2 * (Q / U - 1) := by
    rw [← hMassConst, add_div, mul_div_assoc]; ring
  have hVolumeRewrite : (3 * P₂ + 6 * (A + H₂)) / (U * ζ) - 15 =
      3 * (P₂ / (U * ζ) - 3 / 2) +
        6 * ((A / (U * ζ) - 1 / 4) + (H₂ / (U * ζ) - 3 / 2)) := by
    rw [← hVolumeConst, add_div, mul_div_assoc, mul_div_assoc, add_div]; ring
  have hSpatialRewrite : (∑' z, r₂ z) / (U * xiSqReal L β) - 13 / 2 =
      (spatialCycleCoeff L β 2 1 - 11 / 5) + 2 * (spatialPathDeficitCoeff L β 1 - 43 / 20) := by
    change (∑' z, ‖latticeEuclid z‖ ^ 2 * lossRDisp L β z) /
      (cycleUnitU L β 2 * xiSqReal L β) - 13 / 2 = _
    rw [hCurv, ← hSpatialConst]; ring
  have hηeq : η = ε / 20 := rfl
  refine ⟨hPfin, hP₂fin, hR, hCycle, hPath, ?_, ?_, ?_, ?_, ?_⟩
  · linarith [abs_nonneg (spatialPathDeficitCoeff L β 1 - 43 / 20)]
  · linarith [abs_nonneg (Q / U - 1), abs_nonneg (A / (U * ζ) - 1 / 4),
      abs_nonneg (H₂ / (U * ζ) - 3 / 2)]
  · rw [hMassRewrite]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_nonneg (P₂ / (U * ζ) - 3 / 2), abs_nonneg (A / (U * ζ) - 1 / 4),
      abs_nonneg (H₂ / (U * ζ) - 3 / 2), abs_nonneg (spatialPathDeficitCoeff L β 1 - 43 / 20)]
  · rw [hVolumeRewrite]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 3),
      abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6)]
    linarith [abs_add_le (A / (U * ζ) - 1 / 4) (H₂ / (U * ζ) - 3 / 2),
      abs_nonneg (P / U - 1), abs_nonneg (Q / U - 1),
      abs_nonneg (spatialPathDeficitCoeff L β 1 - 43 / 20)]
  · rw [hSpatialRewrite]
    refine (abs_add_le _ _).trans_lt ?_
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    linarith [abs_nonneg (Q / U - 1), abs_nonneg (A / (U * ζ) - 1 / 4),
      abs_nonneg (H₂ / (U * ζ) - 3 / 2)]

end Z6
