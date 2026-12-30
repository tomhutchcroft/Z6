module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Assembly.ChiBijection
import Z6.Assembly.DeficitPositivity
import Z6.Assembly.ExplorationScore
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Assembly.GForcingIdentity
import Z6.Assembly.LambdaFlow
import Z6.Assembly.MomentGenerator
import Z6.Assembly.TwoPointDerivPivotal
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Evolution.StoppedHistoryAvailability
import Z6.Evolution.StoppedHistoryComparisons
import Z6.Evolution.StoppedPositiveLossBounds
import Z6.Evolution.StoppedRangeSmallness
import Z6.Evolution.StoppedReciprocalCoupling
import Z6.Evolution.StoppedScalarRatios
import Z6.Evolution.StoppedScaleWindow
import Z6.Evolution.SwitchingLemma
import Z6.Proofs.ClockEntryReciprocalCouplingAndLogWindow
import Z6.Proofs.ClockStoppedGrowthLowerBound
import Z6.Proofs.ClockStoppedScaleConsequences
import Z6.Proofs.ClockThinningExactIntensityShift
import Z6.Proofs.ClockThinningPastLogTimeWindow
import all Z6.Proofs.ClockThinnedTwoPointProfile
import Z6.Assembly.PhiBounds
import all Z6.Proofs.ClockGenuineTwoContactPathIdentity
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import all Z6.Proofs.DecoratedCycleDominatedEvenMarkClockLawOfInputsAux3
import Z6.Assembly.BoxTruncation
import Z6.Assembly.ClockDisplacementPairLossAndMass
import Z6.Assembly.ClockFiniteOpenBondExpectationDerivative
import Z6.Assembly.SwitchingLemma
import Z6.Foundations.UniformIntegrability
import Z6.Proofs.ClockConnectionThinningInequality
import Z6.Proofs.ClockExpectedOrderedTwoBondCutCount
import Z6.Proofs.ClockOrderedContactSwitchingAlt
import Z6.Proofs.ClockThinningInequalityFreeBoxLimit
import Z6.Proofs.ThinnedConnectionScaleAndErrorMass
import all Z6.Proofs.SequentialClusterExposureCoupling
import Z6.Proofs.IncreasingDistinctClusterComparisonAlt
import all Z6.Proofs.AlternatingCycleLocalPathTestBoundAux2
import all Z6.Proofs.CutoffCyclePositiveSandwichAux3
import all Z6.Proofs.CappedClosingCycleParityBoundAux
import Z6.Evolution.FutureVolumeExteriorFormulaAux

/-! # Dominated even marks on decorated cycles -/
public section
open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology BigOperators Pointwise ComplexConjugate
namespace Z6
namespace Auxiliary2131.DecoratedCycleDominatedEvenMarkClockLawPartB

noncomputable section
variable {L k d : ℕ} [NeZero k] {β : ℝ≥0}
open Auxiliary727 (bounds)

private lemma product_mono {n : ℝ} (hn : 1 ≤ n) {x y : Fin d → ℝ} (hy : ∀ i, Auxiliary727.Small (y i))
    (h : x ≤ y) (v : Fin d → ℕ) :
    ENNReal.ofReal (∏ i, clockTest n (y i) (v i)) ≤ ENNReal.ofReal (∏ i, clockTest n (x i) (v i)) := by
  refine ENNReal.ofReal_le_ofReal (Finset.prod_le_prod₀ (fun i _ => (bounds hn (hy i) _).1) ?_)
  intro i _; have hn0 : 0 < n := by linarith
  simp only [clockTest,RCLike.ofReal_real_eq_id,id_eq]
  exact pow_le_pow_left₀ (sub_nonneg.mpr ((div_le_one hn0).mpr (by linarith [(hy i).2])))
    (sub_le_sub_left (div_le_div_of_nonneg_right (h i) hn0.le) _) _

-- The pointwise union c + (1-c)w is increasing in both c and w. Comparison
-- for this union and the two marginals gives the reverse comparison for cw.
private def unionTest {g : ContactGraph} {a : Fin g.n → ℕ} (F W : LabelledTest g a) :
    LabelledTest g a := fun η Y ℓ v => F η Y ℓ v + (1 - F η Y ℓ v) * W η Y ℓ v
private lemma union_balance {g : ContactGraph} {r : Fin g.n} {a : Fin g.n → ℕ} {F W : LabelledTest g a}
    (hF : ∀ η Y ℓ v, F η Y ℓ v ≤ 1) (hW : ∀ η Y ℓ v, W η Y ℓ v ≤ 1)
    (mf : ∀ Y ℓ v, Measurable (fun ξ => F ξ Y ℓ v))
    (mw : ∀ Y ℓ v, Measurable (fun ξ => W ξ Y ℓ v))
    (law η) (hlaw : ∀ Y, MeasurableSet {ω | law ω Y}) (hη : ∀ Y, Measurable (fun ω => η ω Y))
    (hf : exposureSum L β g r law η a (fun _ _ _ _ => 1) < ⊤) :
    let E (X : LabelledTest g a) := (exposureSum L β g r law η a X).toReal / exposureUnit L β g a
    E (fun ξ Y ℓ v => F ξ Y ℓ v * W ξ Y ℓ v) + E (unionTest F W) = E W + E F := by
  intro E
  let Q : LabelledTest g a := fun ξ Y ℓ v => (1 - F ξ Y ℓ v) * W ξ Y ℓ v
  have h₁ : E F + E Q = E (unionTest F W) := by
    refine Auxiliary2131.DecoratedCycleDominatedEvenMarkClockLawPartB.split law η hlaw hη hf mf (fun _ _ _ _ => rfl) ?_
    intro ξ Y ℓ v
    exact (add_le_add le_rfl (mul_le_of_le_one_right' (hW ξ Y ℓ v))).trans_eq
      (add_tsub_cancel_of_le (hF ξ Y ℓ v))
  have h₂ : E (fun ξ Y ℓ v => F ξ Y ℓ v * W ξ Y ℓ v) + E Q = E W := by
    refine Auxiliary2131.DecoratedCycleDominatedEvenMarkClockLawPartB.split law η hlaw hη hf (fun Y ℓ v => (mf Y ℓ v).mul (mw Y ℓ v)) ?_ hW
    intro ξ Y ℓ v; simp only [Q, ← add_mul, add_tsub_cancel_of_le (hF ξ Y ℓ v), one_mul]
  rw [← h₁,← h₂]; ring

private lemma lower (hb : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ)
    {g : ContactGraph} {r : Fin g.n} {a : Fin g.n → ℕ} {F W : LabelledTest g a}
    (hF : ∀ η Y ℓ v, F η Y ℓ v ≤ 1) (hW : ∀ η Y ℓ v, W η Y ℓ v ≤ 1)
    (mf : ∀ Y ℓ v, Measurable (fun ξ => F ξ Y ℓ v))
    (mw : ∀ Y ℓ v, Measurable (fun ξ => W ξ Y ℓ v))
    (finG : exposureSum L β g r (Auxiliary457.common Function.Injective) (fun ω _ _ => ω none)
      a (fun _ _ _ _ => 1) < ⊤)
    (finI : exposureSum L β g r (Auxiliary457.alt g) (Auxiliary457.altEff g) a (fun _ _ _ _ => 1) < ⊤) :
    let G := exposureG L β g r a
    let A := exposureIe L β g r a
    let V := unionTest F W
    let T := fun ξ Y ℓ v => F ξ Y ℓ v * W ξ Y ℓ v
    A T - G T ≤ (A F - G F) + (A W - G W) +
      (G (Auxiliary457.small L β g a γ) + G (withCutoff L β g a γ V) - A V) := by
  intro G A V T
  have hg : G T + G V = G W + G F :=
    union_balance hF hW mf mw _ _ Auxiliary663.genuine_event
      (fun _ => Measurable.of_eval (fun _ => measurable_pi_apply none)) finG
  have hi : A T + A V = A W + A F := by
    refine union_balance hF hW mf mw _ _ Auxiliary663.alternating_event ?_ finI
    intro Y; apply Measurable.of_eval; intro i; split_ifs
    · exact (measurable_closeAt _).comp (measurable_pi_apply _)
    · exact measurable_pi_apply _
  have hv : ∀ ξ Y ℓ v, V ξ Y ℓ v ≤ 1 := fun ξ Y ℓ v =>
    (add_le_add le_rfl (mul_le_of_le_one_right' (hW ξ Y ℓ v))).trans_eq
      (add_tsub_cancel_of_le (hF ξ Y ℓ v))
  have hu : G V ≤ G (Auxiliary457.small L β g a γ) + G (withCutoff L β g a γ V) :=
    Auxiliary457.uncut hb γ r Auxiliary663.genuine_event _ finG V hv
  linarith only [hg,hi,hu]

private lemma exposure_order {g : ContactGraph} {r : Fin g.n} {a : Fin g.n → ℕ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) {F W : LabelledTest g a}
    (hF : ∀ η Y ℓ v, F η Y ℓ v ≤ 1) (hW : ∀ η Y ℓ v, W η Y ℓ v ≤ F η Y ℓ v)
    (finG : exposureSum L β g r (Auxiliary457.common Function.Injective) (fun ω _ _ => ω none)
      a (fun _ _ _ _ => 1) < ⊤)
    (finI : exposureSum L β g r (Auxiliary457.alt g) (Auxiliary457.altEff g) a (fun _ _ _ _ => 1) < ⊤) :
    exposureG L β g r a W ≤ exposureG L β g r a F ∧ exposureIe L β g r a W ≤ exposureIe L β g r a F := by
  constructor
  · exact div_le_div_of_nonneg_right (ENNReal.toReal_mono
      ((Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ hF).trans_lt finG).ne
      (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ hW)) (Auxiliary164.exposureUnit_nonneg hb _ _)
  · exact div_le_div_of_nonneg_right (ENNReal.toReal_mono
      ((Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ hF).trans_lt finI).ne
      (Auxiliary164.exposure_mono _ _ _ _ _ _ _ _ _ hW)) (Auxiliary164.exposureUnit_nonneg hb _ _)
omit [NeZero k] in
private lemma clock_meas (pos : Fin d ↪ Fin (2*k))
    (w : (Fin d → ℕ) → ℝ≥0∞) (ℓ : Fin (2*k) → Site × Site) :
    Measurable (fun η : Fin (2*k) → Bond → Bool => (1 : ℝ≥0∞) *
      w (fun i => pivotalDist (η (pos i)) (ℓ ((finRotate (2*k)).symm (pos i))).2 (ℓ (pos i)).1)) :=
  measurable_const.mul ((measurable_of_countable w).comp
    (Auxiliary663.read_measurable (g := .cycle k) pos (fun i => (ℓ ((finRotate _).symm (pos i))).2)
      (fun i => (ℓ (pos i)).1)))

private abbrev full_window :=
  let hs := stopped_scalar_ratios_of_inputs (@lambda_flow)
  let ha := stopped_history_availability_of_inputs stopped_reciprocal_coupling
    stopped_growth_lower_bound (@chi_bijection)
  let hl := stopped_positive_loss_bounds_of_inputs (@g_forcing_identity) (@deficit_positivity)
    (@moment_generator) (@exterior_deletion_loss_nonneg)
  stopped_scale_window_of_inputs stopped_reciprocal_coupling hs stopped_growth_lower_bound
    (@exploration_score) (stopped_history_comparisons_of_inputs stopped_reciprocal_coupling hs)
    ha hl (stopped_range_smallness_of_inputs stopped_growth_lower_bound stopped_reciprocal_coupling
      ha (@switching_lemma_of_inputs (@twoPoint_deriv_pivotal)))
private abbrev full_scales := clock_stopped_scale_consequences_of_inputs full_window
  (clock_stopped_growth_lower_bound_of_inputs full_window)
private abbrev past := clock_thinning_past_log_time_window_of_inputs full_scales
  (clock_entry_reciprocal_coupling_and_log_window_of_inputs full_window) (@clock_thinning_exact_intensity_shift)

-- Entry covers all earlier frequencies.
private theorem earlier_profile {L : ℕ} (hL : 1 ≤ L) {δ M c T : ℝ} {K K' : ℕ → ℝ}
    (hc : 0 < c) (H : EntryHistory L δ M c K K' T)
    {a : ℝ≥0} (ha : (a : ℝ≥0∞) < criticalIntensity L) (ht : entryS0 L / 2 ≤ flowTime L a)
    {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hd2 : d ≤ (c/2)^2) (hl : 0 < flowLambda L a) (hld : flowLambda L a ≤ 2*d)
    {θ : UnitAddTorus (Fin 6)} {y : ℝ} (hy : y = torusFreqNorm θ * corrLength L a)
    (hy₁ : y ≤ 2 * d ^ (-(1/1000000 : ℝ))) (hy₂ : y ≤ 2 * flowLambda L a ^ (-(1/1000000 : ℝ)))
    {Cb Ca Kl Co Cs : ℝ} (hCs : 0 < Cs) (hop : EntryOperatorProfiles Cb Ca Kl Co L)
    (hs : entryS0 L ≤ flowTime L a → torusFreqNorm θ * corrLength L a ≤
      2 * flowLambda L a ^ (-(1/1000000 : ℝ)) →
      |(phi L a θ)⁻¹ - 1 - y^2/12| ≤ Cs * flowLambda L a ^ (2/100000 : ℝ)) :
    |(phi L a θ)⁻¹ - 1 - y^2/12| ≤ (2*Cs + 16*|Co|) * d ^ (2/100000 : ℝ) := by
  have hl' : flowLambda L a ^ (2/100000 : ℝ) ≤ 2 * d ^ (2/100000 : ℝ) := by
    refine (Real.rpow_le_rpow hl.le hld (by norm_num : (0:ℝ) ≤ 2/100000)).trans ?_
    rw [Real.mul_rpow (by norm_num) hd.le]
    exact mul_le_mul_of_nonneg_right (by
      simpa using Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
        (by norm_num : (2/100000:ℝ) ≤ 1)) (by positivity)
  have hpos : 0 < d ^ (2/100000 : ℝ) := by positivity
  rcases le_total (entryS0 L) (flowTime L a) with hs₀ | hs₀
  · linarith only [hs hs₀ (hy ▸ hy₂), mul_le_mul_of_nonneg_left hl' hCs.le, mul_nonneg (abs_nonneg Co) hpos.le]
  have hj := (H.2 a ha ht hs₀).2.1.trans hld
  obtain ⟨hball, hbound⟩ := Auxiliary737.entry_profile (C := Co) hd hd1 hd2 hc (entryJ_pos hL) hj hy₁
  subst y
  have h := ((hop a ha (by linarith only [ht, Auxiliary643.two_le_entryS0 hL]) hs₀).2.2.1 θ hball).2.2.2.2.1
  linarith only [h, hbound, mul_pos hCs hpos]

-- Only these estimates from the scale and mass argument are needed here.
private def Thinning (δ M c : ℝ) (K K' : ℕ → ℝ) (C : ℝ) (N : ℕ) : Prop :=
  ∀ L ≥ N, ∀ T, EntryHistory L δ (max 2 M) c K K' T → ClockStoppedBounds L δ M (entryS0 L) T →
  ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
  ∀ z : ℝ, 0 ≤ z → z ≤ flowLambda L β ^ (-(1/10 : ℝ)) → ∀ γ : ℝ≥0, 0 < γ → γ ≤ β →
  let p (b : ℝ≥0) := 1 - Real.exp (-((b : ℝ) * entryJ L))
  p γ = p β * (1 - z/clockScale L β) →
  let test (x : Site) (ω : Bond → Bool) := clockTest (clockScale L β) z (pivotalDist ω 0 x)
  let err (x : Site) := (∫ ω in {ω | x ∈ cluster ω 0}, test x ω ∂percolationMeasure L β) - (twoPoint L γ x).toReal
  let r := chiReal L β / chiReal L γ
  (∃ g, 0 ≤ g ∧ g ≤ C * flowLambda L β ∧ |r - 1 - z| ≤ 4*g*Real.log r*z +
    z^2 / (2 * (rangeCount L : ℝ) * flowG L β * chiReal L β)) ∧
  (∀ x, 0 ≤ err x) ∧ (∑' x, err x) / chiReal L β ≤ C * flowLambda L β * z * min 1 (4 * z)

/-- The scale and error-mass estimate projected to the fields used in thinning. -/
private lemma thinning_mass (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C > 0, ∃ N, Thinning δ M c₀ K K' C N := by
  have cutCount := @clock_expected_ordered_two_bond_cut_count_of_inputs
    (fun _ hL _ hb allowed hv j r hr x y =>
      clock_ordered_contact_switching hL hb allowed hv j r hr x y)
    (fun _ hL _ hb hc => switching_lemma hL hb hc)
    clock_displacement_pair_loss_and_mass
  have finiteBox := @clock_thinning_inequality_free_box_limit_of_inputs box_truncation
    (fun _ hL _ hb => subcritical_uniform_integrability hL hb)
  have thinning := @clock_connection_thinning_inequality_of_inputs
    (fun _ hL E hE f _ hb => clock_finite_open_bond_expectation_derivative hL E hE f hb)
    (fun L hL β hb E hE x => @cutCount L hL β hb E hE x)
    (fun L hL γ β hg hgb hb x => @finiteBox L hL γ β hg hgb hb x)
  obtain ⟨C, hC, N, H⟩ := thinned_connection_scale_and_error_mass_of_inputs past
    (fun _ hL _ _ => clock_thinning_exact_intensity_shift hL)
    (fun L hL γ β hg hgb hb x => @thinning L hL γ β hg hgb hb x) clock_displacement_pair_loss_and_mass full_scales
    δ M c₀ K K' hc₀ hc₀₁
  refine ⟨C, hC, N, ?_⟩
  intro L hL T he hs β hb ht hT z hz hz' γ hγ hγ' p heq test err r
  have H := H L hL T he hs β hb ht hT z hz hz' γ hγ hγ' heq
  obtain ⟨⟨g, gS, hg, hgS, hgs, _, _, _, hratio⟩, _, _, _, hx, _, _, hm⟩ := H
  exact ⟨⟨g, hg, (le_add_of_nonneg_right hgS).trans hgs, hratio⟩, fun x => (hx x).2, hm⟩

open Auxiliary737 in
private lemma thin {δ M_B c₀ C Cs Cb Ca Kl Cop : ℝ} {K K' : ℕ → ℝ} {Lm : ℕ}
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hC : 0 < C) (Hm : Thinning δ M_B c₀ K K' C Lm)
    (hCs : 0 < Cs) : ∃ D > (0 : ℝ), ∃ N, ∀ L ≥ N, ∀ T, EntryHistory L δ (max 2 M_B) c₀ K K' T →
    ClockStoppedBounds L δ M_B (entryS0 L) T → EntryOperatorProfiles Cb Ca Kl Cop L →
    (∀ γ : ℝ≥0, (γ : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L γ → flowTime L γ ≤ T →
      ∀ θ, torusFreqNorm θ * corrLength L γ ≤ 2 * flowLambda L γ ^ (-(1/1000000 : ℝ)) →
      |(phi L γ θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L γ)^2/12| ≤ Cs * flowLambda L γ ^ (2/100000 : ℝ)) →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ (z : ℝ) (k : Space), 0 ≤ z → z ≤ flowLambda L β ^ (-(1/10 : ℝ)) →
      ‖k‖ * corrLength L β ≤ flowLambda L β ^ (-(1/1000000 : ℝ)) →
      let f (x : Site) (ω : Bond → Bool) := if x ∈ cluster ω 0 then clockTest (clockScale L β) z (pivotalDist ω 0 x) else 0
      let t (x : Site) := F16.latticePhase k x * ((∫ ω, f x ω ∂percolationMeasure L β) : ℂ)
      0 < chiReal L β ∧ 0 < flowLambda L β ∧ z < clockScale L β ∧
      (∀ x, Integrable (f x) (percolationMeasure L β)) ∧ Summable t ∧
      ‖(∑' x, t x) / (chiReal L β : ℂ) - (1 / (1 + z + (‖k‖ * corrLength L β)^2 / 12) : ℝ)‖ ≤
        D * flowLambda L β ^ (2/100000 : ℝ) * (1 + z)^2 := by
  obtain ⟨_, _, _, _, scales⟩ := full_scales δ M_B c₀ K K' hc₀ hc₀₁; obtain ⟨A, hA, La, Ha⟩ := scales 1
  obtain ⟨Lw, Hw⟩ := past δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨Lj, Hj⟩ := Auxiliary269.exists_entryJ_small hc₀ (show 0 < min (1/1000000 : ℝ) ((c₀/2)^2) by positivity)
  let B := 2*Cs + 16*|Cop|
  have hB : 0 < B := by unfold B; positivity
  refine ⟨B + 9*(2*C) + A + 16, by positivity, La + Lm + Lw + Lj + 1, ?_⟩
  intro L hL T H Hstop hop Hs β hβ hs ht z k hz hz' hk; have hL : 1 ≤ L := by omega
  have hb : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ := chiReal_pos hb; obtain ⟨hb0, hlj⟩ := Auxiliary269.lambda_le_of_stopped hL H hβ hs ht
  have hβ0 : (0 : ℝ) < β := by linarith only [hb0]
  have hS := flowS_pos hL hβ0 hb; have hd := flowLambda_pos hL hβ0 hb
  obtain ⟨hd0, hd2⟩ := le_min_iff.mp (hlj.trans (Hj L (by omega) hL))
  have hd1 : flowLambda L β ≤ 1 := by linarith only [hd0]
  specialize Hw L (by omega) T H Hstop β hβ hs ht; let θ := F19.rescaledTorusFrequency 1 k
  have hθ : torusFreqNorm θ = ‖k‖ := by
    obtain ⟨-, a, haβ, hat, hw, -⟩ := Hw _ (by positivity) le_rfl
    have ha := (ENNReal.coe_le_coe.mpr haβ).trans_lt hβ
    obtain ⟨hl, -, -, hq, -⟩ := window hL hδ H hβ ht rfl hd hd0 (by positivity) le_rfl hat hw le_rfl haβ
    exact physical hL ha hb hS hd hd1 hat hl hq k hk
  obtain ⟨hzn, s, -, hst, hw, -, γ, hγ0, hsγ, hγβ, hp⟩ := Hw z hz hz'
  have hγ := (ENNReal.coe_le_coe.mpr hγβ).trans_lt hβ
  have hγχ : 0 < chiReal L γ := chiReal_pos (by simpa using hγ)
  have hγT := (Auxiliary269.time_mono hγβ (susceptibility_lt_top hβ).ne).trans ht
  obtain ⟨hγt, hld, hr, hq, hq'⟩ := window hL hδ H hβ ht rfl hd hd0 hz hz' hst hw hsγ hγβ
  have hl := Auxiliary383.flowLambda_pos' hL hγ0 hγ
  have he : chiReal L β / chiReal L γ * (‖k‖ * corrLength L γ)^2 =
      flowS L γ / flowS L β * (‖k‖ * corrLength L β)^2 := by
    rw [mul_pow, mul_pow]; linear_combination ‖k‖ ^ 2 * scale_id hγχ hχ hS
  obtain ⟨hy₁, hy₂⟩ := earlier_frequency hd hl hld (mul_nonneg (norm_nonneg _) (corrLength_nonneg L β)) hk hr hq he
  have hprof := earlier_profile hL hc₀ H hγ hγt hd hd1 hd2 hl hld (θ := θ)
    (by rw [hθ] : ‖k‖ * corrLength L γ = torusFreqNorm θ * corrLength L γ)
    hy₁ hy₂ hCs hop (by intro hlate hball; simpa only [hθ] using Hs γ hγ hlate hγT θ hball)
  obtain ⟨-, -, -, -, -, hnpos, hD, -, -, -, -, hi⟩ := Ha L (by omega) T H Hstop β hβ hs ht
  rw [Real.rpow_one] at hi; have hi' := (le_add_of_nonneg_left (inv_nonneg.mpr hnpos.le)).trans hi
  obtain ⟨⟨g,hg,hgs,hratio⟩,hpos,hmass⟩ := Hm L (by omega) T H Hstop β hβ hs ht z hz hz' γ hγ0 hγβ hp
  have hσ : z / clockScale L β ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg hz (hz.trans hzn.le), (div_le_one (hz.trans_lt hzn)).mpr hzn.le⟩
  have hint x := Auxiliary678.test_integral L β hσ x
  have hsum := ENNReal.summable_toReal (Auxiliary678.finite_test hβ (Auxiliary678.weight_le hσ)).ne
  have herr := Auxiliary269.fourier_facts _ hpos (Summable.of_nonneg_of_le hpos (fun x =>
    (sub_le_self _ ENNReal.toReal_nonneg).trans_eq (hint x).2) hsum)
  have hv : Real.log (chiReal L β / chiReal L γ) / 2 ≤ Real.log (1 + 2*z) := by
    have hmin := Auxiliary269.time_mono hsγ (susceptibility_lt_top hγ).ne
    have hsqr := Real.log_le_log (show 0 < 1+4*z by positivity)
      (show 1+4*z ≤ (1+2*z)^2 by linarith only [sq_nonneg z])
    rw [Real.log_pow, Nat.cast_ofNat] at hsqr
    rw [Real.log_div hχ.ne' hγχ.ne']
    change (flowTime L β - flowTime L γ) / 2 ≤ _
    linarith only [hst,hmin,hsqr]
  have hrz := ratio_error (r := chiReal L β / chiReal L γ) hz (show 0 ≤ 2*g by positivity)
    (show 2*g ≤ 2*C*flowLambda L β by linarith only [hgs]) hv hD hi' (by linarith only [hratio])
  obtain ⟨hf, hsum, hferr⟩ := fourier_error hγ hχ k
    (fun x ω => clockTest (clockScale L β) z (pivotalDist ω 0 x))
    (2*C*flowLambda L β*z*min 1 (4*z)) (fun x => ⟨(hint x).1,hpos x⟩)
    (herr.1 θ) (herr.2.2 θ) (hmass.trans (by gcongr; linarith only [hC]))
  have hφ := phi_bounds hL hγ θ
  exact ⟨hχ, hd, hzn, hf, hsum, total_error hd hd1 hz hr (hφ.2.2.1.trans_le hφ.2.2.2)
    hφ.2.1 hA (mul_pos two_pos hC) hB he hferr hprof hrz hq'⟩

-- The conditional comparison uses the joint law of the odd cluster shapes and their open bonds, with
-- the even tuple held fixed.
section ConditionalShapes

private abbrev FiniteShape := Finset Site × Finset Bond
private abbrev Shape := Set Site × Set Bond

private def shapeSet (A : FiniteShape) : Shape := (A.1, A.2)

private def extendShapeWeight {ι : Type*} (w : (ι → FiniteShape) → ℝ≥0∞) (S : ι → Shape) :=
  ⨆ A : ι → FiniteShape, if ∀ i, shapeSet (A i) ≤ S i then w A else 0

private theorem extendShapeWeight_mono {ι : Type*} (w : (ι → FiniteShape) → ℝ≥0∞) :
    Monotone (extendShapeWeight w) := by
  intro S T h
  refine iSup_le fun A => ?_
  by_cases hA : ∀ i, shapeSet (A i) ≤ S i
  · exact (ite_eq_left hA).le.trans
      (le_iSup_of_le A (ite_eq_left (fun i => (hA i).trans (h i))).ge)
  · simp [hA]

private theorem extendShapeWeight_measurable {ι : Type*} [Fintype ι]
    (w : (ι → FiniteShape) → ℝ≥0∞) : Measurable (extendShapeWeight w) := by
  refine Measurable.iSup fun A => Measurable.ite ?_ measurable_const measurable_const
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have h₁ : MeasurableSet {S : ι → Shape | (shapeSet (A i)).1 ⊆ (S i).1} :=
    ((measurable_const (a := (shapeSet (A i)).1)).subset
      (measurable_fst.comp (measurable_pi_apply i))).setOf
  have h₂ : MeasurableSet {S : ι → Shape | (shapeSet (A i)).2 ⊆ (S i).2} :=
    ((measurable_const (a := (shapeSet (A i)).2)).subset
      (measurable_snd.comp (measurable_pi_apply i))).setOf
  exact h₁.inter h₂

private theorem extendShapeWeight_eq {ι : Type*} {w : (ι → FiniteShape) → ℝ≥0∞}
    (hw : Monotone w) (A : ι → FiniteShape) : extendShapeWeight w (shapeSet ∘ A) = w A := by
  apply le_antisymm (iSup_le fun B => ?_) (le_iSup_of_le A (by simp))
  split_ifs with h
  · exact hw (fun i => ⟨Finset.coe_subset.mp (h i).1, Finset.coe_subset.mp (h i).2⟩)
  · exact zero_le

private theorem shapeSet_injective : Function.Injective shapeSet := by
  intro A B h
  exact Prod.ext (Finset.coe_injective (congrArg Prod.fst h))
    (Finset.coe_injective (congrArg Prod.snd h))

private theorem shapeWeight_fibers {ι Ω : Type*} [Fintype ι] [MeasurableSpace Ω] (μ : Measure Ω)
    (E : Set Ω) (S : Ω → ι → Shape) (hS : Measurable S)
    (hf : ∀ᵐ ω ∂μ, ∀ i, ((S ω i).1).Finite ∧ ((S ω i).2).Finite)
    (w : (ι → FiniteShape) → ℝ≥0∞) (hw : Monotone w) :
    (∑' A : ι → FiniteShape, μ.restrict E {ω | S ω = shapeSet ∘ A} * w A) =
      ∫⁻ ω in E, extendShapeWeight w (S ω) ∂μ := by
  let fiber (A : ι → FiniteShape) := {ω | S ω = shapeSet ∘ A}
  have hm (A : ι → FiniteShape) : MeasurableSet (fiber A) :=
    hS (measurableSet_singleton _)
  change (∑' A, μ.restrict E (fiber A) * w A) = _
  have hin (A : ι → FiniteShape) :
      μ.restrict E (fiber A) * w A = ∫⁻ ω in E, (fiber A).indicator (fun _ => w A) ω ∂μ := by
    rw [lintegral_indicator_const (hm A), mul_comm]
  simp_rw [hin]
  rw [← lintegral_tsum (fun A => (measurable_const.indicator (hm A)).aemeasurable)]
  refine lintegral_congr_ae ((ae_restrict_of_ae hf).mono fun ω hω => ?_)
  let A : ι → FiniteShape := fun i => ((hω i).1.toFinset, (hω i).2.toFinset)
  have hA : shapeSet ∘ A = S ω := by
    funext i
    exact Prod.ext (hω i).1.coe_toFinset (hω i).2.coe_toFinset
  change (∑' B, (fiber B).indicator (fun _ => w B) ω) = extendShapeWeight w (S ω)
  rw [tsum_eq_single A, Set.indicator_of_mem (show ω ∈ fiber A from hA.symm), ← hA,
    extendShapeWeight_eq hw A]
  intro B hB
  refine Set.indicator_of_notMem (fun h => hB ?_) _
  exact funext fun i => shapeSet_injective (congrFun ((show S ω = shapeSet ∘ B from h).symm.trans hA.symm) i)

private theorem finite_exposedShape (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (D : Set Site) (r : Site) :
    ∀ᵐ ω ∂percolationMeasure L β,
      (exposedShape D ω r).1.Finite ∧ (exposedShape D ω r).2.Finite := by
  filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
  have ha : (exposedShape D ω r).1.Finite := by
    by_cases hr : r ∈ D
    · rw [exposedShape_fst_of_mem hr]
      exact (hω r).subset (cluster_mono (cut_mono_domain (Set.subset_univ D) ω) r |>.trans
        (by rw [show Auxiliary839.cut Set.univ ω = ω from funext fun e => by simp [Auxiliary839.cut]]))
    · simp [exposedShape, Auxiliary78.Domain.domainCluster, hr]
  refine ⟨ha, ?_⟩
  apply ((ha.toFinset.sym2.finite_toSet).preimage Subtype.val_injective.injOn).subset
  intro e he
  apply Finset.mem_sym2_iff.mpr
  exact fun x hx => ha.mem_toFinset.mpr (he.2 x hx)

/-- Conditional sequential comparison with enlargement of the independent domains. -/
private theorem conditional_marked_shapes {m : ℕ} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (D : Set Site) (E : Fin m → Set Site) (hDE : ∀ i, D ⊆ E i)
    (r : Fin m → Site) (hr : ∀ i, r i ∈ D)
    (w : (Fin m → FiniteShape) → ℝ≥0∞) (hw : Monotone w) :
    let μ := percolationMeasure L β
    let μp := Measure.pi (fun _ : Fin m => μ)
    let S := fun ω i => exposedShape D ω (r i)
    let T := fun (ω : Fin m → Bond → Bool) i => exposedShape (E i) (ω i) (r i)
    let distinct := {ω | Function.Injective fun i => (S ω i).1}
    (∑' A, μ.restrict distinct {ω | S ω = shapeSet ∘ A} * w A) ≤
      ∑' A, μp {ω | T ω = shapeSet ∘ A} * w A := by
  intro μ μp S T distinct
  have hS : Measurable S := Measurable.of_eval (fun i => measurable_exposedShape D (r i))
  have hT : Measurable T := Measurable.of_eval (fun i =>
    (measurable_exposedShape (E i) (r i)).comp (measurable_pi_apply i))
  have hfS := ae_all_iff.mpr (fun i => finite_exposedShape hb D (r i))
  have hfT : ∀ᵐ ω ∂μp, ∀ i, (T ω i).1.Finite ∧ (T ω i).2.Finite := by
    rw [ae_all_iff]
    intro i
    exact (measurePreserving_eval (fun _ : Fin m => μ) i).quasiMeasurePreserving.ae
      (finite_exposedShape hb (E i) (r i))
  rw [shapeWeight_fibers μ distinct S hS hfS w hw, ← Measure.restrict_univ (μ := μp),
    shapeWeight_fibers μp Set.univ T hT hfT w hw, Measure.restrict_univ]
  have heq (ω) (i) : S ω i =
      (cluster (Auxiliary839.cut D ω) (r i),
        {e | Auxiliary839.cut D ω e = true ∧ ∀ x ∈ e.1, x ∈ cluster (Auxiliary839.cut D ω) (r i)}) := by
    apply Prod.ext
    · exact exposedShape_fst_of_mem (hr i) ω
    · change {e | Auxiliary839.cut D ω e = true ∧ ∀ x ∈ e.1, x ∈ (S ω i).1} = _
      rw [show (S ω i).1 = _ from exposedShape_fst_of_mem (hr i) ω]
  have h₁ := (increasing_distinct_cluster_comparison L β hb D r hr).1
    (extendShapeWeight w) (extendShapeWeight_mono w) (extendShapeWeight_measurable w)
  dsimp only at h₁
  have h₁' : (∫⁻ ω in distinct, extendShapeWeight w (S ω) ∂μ) ≤
      ∫⁻ ω, extendShapeWeight w (fun i => S (ω i) i) ∂μp := by
    have hS' : S = fun ω i =>
        (cluster (Auxiliary839.cut D ω) (r i),
          {e | Auxiliary839.cut D ω e = true ∧ ∀ x ∈ e.1, x ∈ cluster (Auxiliary839.cut D ω) (r i)}) :=
      funext fun ω => funext (heq ω)
    unfold distinct
    rw [hS']
    unfold Auxiliary839.cut
    exact h₁
  exact h₁'.trans (lintegral_mono fun ω =>
    extendShapeWeight_mono w fun i => exposedShape_mono (hDE i) (ω i) (r i))

private theorem fiber_eq_cell (D : Set Site) (A : FiniteShape) (r : Site)
    (hr : r ∈ A.1) (ω : Bond → Bool) :
    exposedShape D ω r = shapeSet A ↔ ω ∈ Auxiliary164.Ex.cell D A.1 A.2 := by
  let τ := Auxiliary164.Ex.cut D ω
  have hcut : Auxiliary839.cut D ω = τ := by ext e; simp [τ, Auxiliary839.cut, Auxiliary164.Ex.cut]
  constructor
  · intro h
    have hA : (exposedShape D ω r).1 = A.1 := congrArg Prod.fst h
    have hrD := exposedShape_subset (S := D) ω r (show r ∈ (exposedShape D ω r).1 by
      rw [hA]; exact hr)
    have hc : cluster τ r = A.1 := ((exposedShape_fst_of_mem hrD ω).trans (by rw [hcut])).symm.trans hA
    have hp := Auxiliary164.Ex.rep hc
    have hpD := exposedShape_subset (S := D) ω r (show Auxiliary164.Ex.pick A.1 ∈ (exposedShape D ω r).1 by
      rw [hA, ← hc]; exact hp)
    refine ⟨hpD, (cluster_eq_of_mem hp).trans hc, ?_⟩
    intro e
    have he : (e ∈ ((exposedShape D ω r).2)) ↔ e ∈ (A.2 : Set Bond) :=
      Iff.of_eq (congrArg (fun S : Shape => e ∈ S.2) h)
    change e ∈ A.2 ↔ (∀ x ∈ e.1, x ∈ A.1) ∧ τ e = true
    change e ∈ (exposedShape D ω r).2 ↔ e ∈ A.2 at he
    rw [← he]
    change (Auxiliary839.cut D ω e = true ∧ ∀ x ∈ e.1, x ∈ (exposedShape D ω r).1) ↔ _
    rw [hA, hcut, and_comm]
    rfl
  · rintro ⟨hp, hA, hB⟩
    have hr' : r ∈ cluster τ (Auxiliary164.Ex.pick A.1) := hA ▸ hr
    have hrD : r ∈ D := Auxiliary843.cutCluster_subset hp hr'
    have hc : (exposedShape D ω r).1 = A.1 :=
      (exposedShape_fst_of_mem hrD ω).trans ((cluster_eq_of_mem hr').trans hA)
    apply Prod.ext hc
    ext e
    change (Auxiliary839.cut D ω e = true ∧ ∀ x ∈ e.1, x ∈ (exposedShape D ω r).1) ↔ e ∈ A.2
    rw [hc, hcut, hB, and_comm]
    rfl

private theorem compare_marked_atoms {m : ℕ} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (D : Set Site) (E : Fin m → Set Site) (hDE : ∀ i, D ⊆ E i)
    (r : Fin m → Site) (w : (Fin m → FiniteShape) → ℝ≥0∞) (hw : Monotone w)
    (hr : ∀ A, w A ≠ 0 → ∀ i, r i ∈ (A i).1) :
    (∑' A, percolationMeasure L β (distinctCells D A) * w A) ≤
      ∑' A, (∏ i, percolationMeasure L β (Auxiliary164.Ex.cell (E i) (A i).1 (A i).2)) * w A := by
  by_cases hD : ∀ i, r i ∈ D
  · refine le_of_eq ?_ |>.trans ((conditional_marked_shapes hb D E hDE r hD w hw).trans (le_of_eq ?_))
    · refine tsum_congr fun A => ?_
      by_cases hA : w A = 0
      · simp [hA]
      congr 1
      have hmeas : MeasurableSet {ω | (fun i => exposedShape D ω (r i)) = shapeSet ∘ A} :=
        (Measurable.of_eval fun i => measurable_exposedShape D (r i)) (measurableSet_singleton _)
      rw [Measure.restrict_apply hmeas]
      congr 1
      ext ω
      let S := fun i => exposedShape D ω (r i)
      change (Function.Injective (fun i => (A i).1) ∧
        ∀ i, ω ∈ Auxiliary164.Ex.cell D (A i).1 (A i).2) ↔
        S = shapeSet ∘ A ∧ Function.Injective (fun i => (S i).1)
      have h : S = shapeSet ∘ A ↔ ∀ i, ω ∈ Auxiliary164.Ex.cell D (A i).1 (A i).2 :=
        funext_iff.trans (forall_congr' (fun i => fiber_eq_cell D (A i) (r i) (hr A hA i) ω))
      constructor
      · intro ha
        refine ⟨h.mpr ha.2, ?_⟩
        rw [h.mpr ha.2]
        exact fun i j hij => ha.1 (Finset.coe_injective hij)
      · intro ha
        have hs := ha.2
        rw [ha.1] at hs
        exact ⟨fun i j hij => hs (congrArg (fun A : Finset Site => (A : Set Site)) hij), h.mp ha.1⟩
    · refine tsum_congr fun A => ?_
      by_cases hA : w A = 0
      · simp [hA]
      congr 1
      have h : {ω : Fin m → Bond → Bool | (fun i => exposedShape (E i) (ω i) (r i)) = shapeSet ∘ A} =
          Set.univ.pi (fun i => Auxiliary164.Ex.cell (E i) (A i).1 (A i).2) := by
        ext ω
        simp only [Set.mem_ofPred_eq, funext_iff, Set.mem_pi, Set.mem_univ, true_implies]
        exact forall_congr' fun i => fiber_eq_cell (E i) (A i) (r i) (hr A hA i) (ω i)
      rw [h, Measure.pi_pi]
  · simp only [not_forall] at hD
    obtain ⟨i, hi⟩ := hD
    refine le_of_eq ?_ |>.trans zero_le
    apply tsum_eq_zero_iff.mpr
    intro A
    by_cases hA : w A = 0
    · simp [hA]
    have he : distinctCells D A = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.mpr
      intro ω h
      have hf := (fiber_eq_cell D (A i) (r i) (hr A hA i) ω).mpr (h.2 i)
      apply hi
      apply exposedShape_subset (S := D) ω (r i)
      rw [congrArg Prod.fst hf]
      exact hr A hA i
    simp [he]

private def combineParity (k : ℕ) (oddFirst : Bool) :
    ((Fin k → FiniteShape) × (Fin k → FiniteShape)) ≃ (Fin (2 * k) → FiniteShape) where
  toFun S i := if (ContactGraph.cycle k).odd i = oddFirst then S.1 (Auxiliary170.half i) else S.2 (Auxiliary170.half i)
  invFun A := if oddFirst then (A ∘ Auxiliary170.odd, A ∘ Auxiliary170.even) else (A ∘ Auxiliary170.even, A ∘ Auxiliary170.odd)
  left_inv S := by
    cases oddFirst <;> apply Prod.ext <;> funext i <;>
      simp [ContactGraph.cycle, Auxiliary170.even, Auxiliary170.odd, Auxiliary170.half,
        show (2 * i.val + 1) / 2 = i.val by omega]
  right_inv A := by
    funext i
    cases oddFirst
    · by_cases hi : i.val % 2 = 0
      · have he : Auxiliary170.even (Auxiliary170.half i) = i := Fin.ext (by simp [Auxiliary170.even, Auxiliary170.half]; omega)
        simpa [ContactGraph.cycle, hi, show ¬i.val % 2 = 1 by omega] using congrArg A he
      · have ho : Auxiliary170.odd (Auxiliary170.half i) = i := Fin.ext (by simp [Auxiliary170.odd, Auxiliary170.half]; omega)
        simpa [ContactGraph.cycle, hi, show i.val % 2 = 1 by omega] using congrArg A ho
    · by_cases hi : i.val % 2 = 0
      · have he : Auxiliary170.even (Auxiliary170.half i) = i := Fin.ext (by simp [Auxiliary170.even, Auxiliary170.half]; omega)
        simpa [ContactGraph.cycle, hi, show ¬i.val % 2 = 1 by omega] using congrArg A he
      · have ho : Auxiliary170.odd (Auxiliary170.half i) = i := Fin.ext (by simp [Auxiliary170.odd, Auxiliary170.half]; omega)
        simpa [ContactGraph.cycle, hi, show i.val % 2 = 1 by omega] using congrArg A ho

private lemma compare_layers {k : ℕ} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (oddFirst : Bool) (r : Fin k → Site)
    (D : (Fin k → FiniteShape) → Set Site) (V : (Fin k → FiniteShape) → Fin k → Set Site)
    (hd : ∀ B i, D B ⊆ V B i) (p : (Fin k → FiniteShape) → ℝ≥0∞)
    (J I : (Fin (2 * k) → FiniteShape) → ℝ≥0∞)
    (hJ : ∀ B C, J (combineParity k oddFirst (B, C)) =
      p B * percolationMeasure L β (distinctCells (D B) C))
    (hI : ∀ B C, I (combineParity k oddFirst (B, C)) =
      p B * ∏ i, percolationMeasure L β (Auxiliary164.Ex.cell (V B i) (C i).1 (C i).2))
    (w : (Fin (2 * k) → FiniteShape) → ℝ≥0∞)
    (hw : ∀ B, Monotone fun C => w (combineParity k oddFirst (B, C)))
    (hr : ∀ B C, w (combineParity k oddFirst (B, C)) ≠ 0 → ∀ i, r i ∈ (C i).1) :
    (∑' A, J A * w A) ≤ ∑' A, I A * w A := by
  rw [← (combineParity k oddFirst).tsum_eq, ← (combineParity k oddFirst).tsum_eq]
  simp only [tsum_prod', hJ, hI, mul_assoc, ENNReal.tsum_mul_left]
  exact tsum_le_tsum fun B => mul_le_mul_right
    (compare_marked_atoms hb (D B) (V B) (hd B) r _ (hw B) (hr B)) _

private lemma exposureAtom_measurable {g : ContactGraph} (law η)
    (hlaw : ∀ A, MeasurableSet {ω : EN g | law ω A})
    (hη : ∀ A, Measurable (fun ω : EN g => η ω A)) (S : Fin g.n → FiniteShape) :
    MeasurableSet (exposureAtom law η S) := by
  unfold exposureAtom
  rw [Set.ofPred_and, Set.ofPred_forall]
  refine (hlaw _).inter (MeasurableSet.iInter fun i => ?_)
  have hr : MeasurableSet {ω : Bond → Bool | Auxiliary164.Ex.records (S i).1 (S i).2 ω} := by
    unfold Auxiliary164.Ex.records
    rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun e => ?_
    apply MeasurableSet.iff (MeasurableSet.const _)
    rw [Set.ofPred_and]
    exact (MeasurableSet.const _).inter
      (measurableSet_eq_fun (measurable_pi_apply e) measurable_const)
  exact hr.preimage ((measurable_pi_apply i).comp (hη _))
private lemma combineParity_even {k : ℕ} (B C : Fin k → FiniteShape) (i : Fin k) :
    combineParity k false (B, C) (Auxiliary170.even i) = B i := by
  simp [combineParity, ContactGraph.cycle, Auxiliary170.even, Auxiliary170.half]
private lemma combineParity_odd {k : ℕ} (B C : Fin k → FiniteShape) (i : Fin k) :
    combineParity k false (B, C) (Auxiliary170.odd i) = C i := by
  simp [combineParity, ContactGraph.cycle, Auxiliary170.odd, Auxiliary170.half,
    show (2 * i.val + 1) / 2 = i.val by omega]
private lemma evenUnion_combine {k : ℕ} (B C : Fin k → FiniteShape) :
    (ContactGraph.cycle k).evenUnion (fun i => (combineParity k false (B, C) i).1) =
      Finset.univ.biUnion (fun i => (B i).1) := by
  ext x
  simp only [ContactGraph.evenUnion, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨i, hi, hx⟩
    have he : Auxiliary170.even (Auxiliary170.half i) = i := Fin.ext (by
      simp [Auxiliary170.even, Auxiliary170.half] at *; simp [ContactGraph.cycle] at hi; omega)
    refine ⟨Auxiliary170.half i, ?_⟩
    rw [← he, combineParity_even] at hx
    exact hx
  · exact fun ⟨i, hi⟩ => ⟨Auxiliary170.even i, by simp [ContactGraph.cycle, Auxiliary170.even],
      by simpa only [combineParity_even] using hi⟩
private lemma neighbours_subset_evenUnion {g : ContactGraph} (A : Fin g.n → Finset Site) (i : Fin g.n) :
    g.evenNeighbourUnion A i ⊆ g.evenUnion A := by
  intro x hx
  obtain ⟨j, hj, hx⟩ := Finset.mem_biUnion.mp hx
  exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    (Finset.mem_filter.mp hj).2.1⟩, hx⟩
private lemma joint_eq_distinctCells {k : ℕ} (D : Set Site) (B C : Fin k → FiniteShape) :
    let S := combineParity k false (B,C)
    Auxiliary164.Ex.joint (ContactGraph.cycle k) D (fun i => (S i).1) (fun i => (S i).2) =
      distinctCells D C := by
  intro S
  ext ω
  have parity_mem (g : ContactGraph) (i : Fin g.n) :
      i ∈ g.parityClass true ↔ g.odd i = true := by simp [ContactGraph.parityClass]
  have odd_iff (i : Fin (2 * k)) :
      i ∈ (ContactGraph.cycle k).parityClass true ↔ ∃ j, i = Auxiliary170.odd j := by
    erw [parity_mem]
    change (decide (i.val % 2 = 1) = true) ↔ _
    rw [decide_eq_true_eq]
    constructor
    · intro hi
      exact ⟨Auxiliary170.half i, (Fin.ext (by simp [Auxiliary170.odd, Auxiliary170.half]; omega)).symm⟩
    · rintro ⟨j,rfl⟩
      simp [Auxiliary170.odd]
  have odd_inj : Function.Injective (Auxiliary170.odd (m := k)) := by
    intro i j h
    have := congrArg Fin.val h
    simp only [Auxiliary170.odd] at this
    exact Fin.ext (by omega)
  simp only [Auxiliary164.Ex.joint, Set.mem_ofPred_eq, distinctCells]
  constructor
  · rintro ⟨h₁,h₂⟩
    refine ⟨fun i j h => odd_inj (h₁ ((odd_iff _).mpr ⟨i,rfl⟩) ((odd_iff _).mpr ⟨j,rfl⟩)
      (by simpa only [S, combineParity_odd] using h)), fun i => ?_⟩
    simpa only [S, combineParity_odd] using h₂ _ ((odd_iff _).mpr ⟨i,rfl⟩)
  · rintro ⟨h₁,h₂⟩
    refine ⟨?_, ?_⟩
    · intro i hi j hj h
      obtain ⟨i,rfl⟩ := (odd_iff _).mp hi
      obtain ⟨j,rfl⟩ := (odd_iff _).mp hj
      exact congrArg Auxiliary170.odd (h₁ (by simpa only [S, combineParity_odd] using h))
    · intro i hi
      obtain ⟨i,rfl⟩ := (odd_iff _).mp hi
      simpa only [S, combineParity_odd] using h₂ i
open Auxiliary164.Ex (atom cell cut cut_all cut_off hit_all hit_off joint mem_atom mem_cell sides)
open Auxiliary2976.AlternatingCycleLocalPathTestBound (lawIe)

private abbrev lawI (g : ContactGraph) : EN g → (Fin g.n → Finset Site) → Prop :=
  fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
    (∀ i, g.odd i = true → (A i : Set Site) ∈ clustersOff (g.evenUnion A) (ω none)) ∧
    ∀ i j, g.odd i = true → g.odd j = true → A i = A j → i = j
private abbrev etaI (g : ContactGraph) (ω : EN g) (A : Fin g.n → Finset Site) : Effective g :=
  fun i => if g.odd i then closeAt (g.evenUnion A) (ω none) else ω (some i)
private lemma I_atom {g : ContactGraph} (S : Fin g.n → FiniteShape) :
    exposureAtom (lawI g) (etaI g) S =
      atom g Set.univ (Set.univ \ (g.evenUnion (fun i => (S i).1) : Set Site))
        (fun i => (S i).1) (fun i => (S i).2) := by
  ext ω
  rw [mem_atom]
  rw [show Auxiliary164.Ex.effective g Set.univ (Set.univ \ (g.evenUnion (fun i => (S i).1) : Set Site)) ω =
      etaI g ω (fun i => (S i).1) from by
    funext i; cases h : g.odd i <;> simp [Auxiliary164.Ex.effective, etaI, h, cut_all, cut_off]]
  apply and_congr_left
  intro _
  unfold Auxiliary164.Ex.valid lawI
  rw [Auxiliary164.Ex.inj]
  simp only [ContactGraph.parityClass, Finset.mem_filter, Finset.mem_univ, true_and, hit_all, hit_off]
private lemma Ie_atom {g : ContactGraph} (S : Fin g.n → FiniteShape) :
    exposureAtom (lawIe g) (Auxiliary457.altEff g) S = Set.univ.pi
      (fun j => match j with
      | none => Set.univ
      | some i => cell (if g.odd i then Set.univ \ (g.evenNeighbourUnion (fun i => (S i).1) i : Set Site)
          else Set.univ) (S i).1 (S i).2) := by
  ext ω
  have he (i : Fin g.n) :
      ω (some i) ∈ cell (if g.odd i then Set.univ \ (g.evenNeighbourUnion (fun i => (S i).1) i : Set Site)
          else Set.univ) (S i).1 (S i).2 ↔
        ((if g.odd i then ((S i).1 : Set Site) ∈ clustersOff (g.evenNeighbourUnion (fun i => (S i).1) i) (ω (some i))
          else ((S i).1 : Set Site) ∈ clusters (ω (some i))) ∧
          Auxiliary164.Ex.records (S i).1 (S i).2 (Auxiliary457.altEff g ω (fun j => (S j).1) i)) := by
    cases h : g.odd i <;> simp [h, mem_cell, hit_all, hit_off, cut_all, cut_off, Auxiliary457.altEff]
  simp only [exposureAtom, Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, true_implies]
  constructor
  · rintro ⟨h₁,h₂⟩ (_ | i)
    · trivial
    · refine (he i).mpr ⟨?_, h₂ i⟩
      cases hi : g.odd i
      · exact h₁.1 i hi
      · exact h₁.2 i hi
  · intro h
    have hc (i) := (he i).mp (h (some i))
    refine ⟨⟨fun i hi => ?_, fun i hi => ?_⟩, fun i => (hc i).2⟩
    · simpa [hi] using (hc i).1
    · simpa [hi] using (hc i).1
private lemma cutoff_I_le_Ie (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (r : Fin g.n) (a : Fin g.n → ℕ)
    (F : LabelledTest g a)
    (hfin : exposureSum L β g r (Auxiliary457.alt g) (Auxiliary457.altEff g) a F < ⊤)
    (hraw : exposureSum L β g r (lawI g) (etaI g) a F ≤
      exposureSum L β g r (Auxiliary457.alt g) (Auxiliary457.altEff g) a F) :
    exposureI L β g r a F ≤ exposureIe L β g r a F :=
  div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin.ne hraw) (Auxiliary164.exposureUnit_nonneg hb g a)
private lemma I_le_Ie_of_marked_monotonicity {k : ℕ}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) {a : Fin (2*k) → ℕ} {r : Fin (2*k)}
    (F : LabelledTest (.cycle k) a) (hF : Auxiliary164.Ex.Internal F)
    (hfin : exposureSum L β (.cycle k) r (Auxiliary457.alt (.cycle k)) (Auxiliary457.altEff (.cycle k)) a F < ⊤)
    (hw : ∀ ℓ v B, Monotone fun C => atomWeights L r F ℓ v (combineParity k false (B, C))) :
    exposureI L β (.cycle k) r a F ≤ exposureIe L β (.cycle k) r a F := by
  apply cutoff_I_le_Ie hb _ _ _ F hfin
  let g := ContactGraph.cycle k
  have hmI (S) : MeasurableSet (exposureAtom (lawI g) (etaI g) S) := by
    rw [I_atom]; exact Auxiliary164.Ex.meas_atom .. 
  have hmIe (S) : MeasurableSet (exposureAtom (lawIe g) (Auxiliary457.altEff g) S) := by
    rw [Ie_atom]; apply MeasurableSet.univ_pi
    intro i
    cases i <;> first | exact MeasurableSet.univ | exact Auxiliary164.Ex.meas_cell ..
  change exposureSum L β (.cycle k) r (lawI (.cycle k)) (etaI (.cycle k)) a F ≤
    exposureSum L β (.cycle k) r (lawIe (.cycle k)) (Auxiliary457.altEff (.cycle k)) a F
  erw [exposure_atoms (L := L) (β := β) _ _ F hF hmI, exposure_atoms (L := L) (β := β) _ _ F hF hmIe]
  refine tsum_le_tsum fun ℓ => tsum_le_tsum fun v => ?_
  let D (B : Fin k → FiniteShape) := Set.univ \ (Finset.univ.biUnion (fun j => (B j).1) : Set Site)
  let B₀ : Fin k → FiniteShape := fun _ => (∅,∅)
  let V (B : Fin k → FiniteShape) (i : Fin k) :=
    Set.univ \ (g.evenNeighbourUnion (fun j => (combineParity k false (B,B₀) j).1) (Auxiliary170.odd i) : Set Site)
  refine compare_layers hb false (fun i => (ℓ (Auxiliary170.odd i)).1) D V ?_
    (fun B => ∏ i, percolationMeasure L β (cell Set.univ (B i).1 (B i).2)) _ _ ?_ ?_ _ (hw ℓ v) ?_
  · intro B i
    exact Set.sdiff_subset_sdiff_right (by rw [← evenUnion_combine B B₀]; exact neighbours_subset_evenUnion _ _)
  · intro B C
    erw [I_atom, Auxiliary164.Ex.atom, Measure.pi_pi, Fintype.prod_option, mul_comm, Auxiliary170.prod_pairs]
    have he (i) : (ContactGraph.cycle k).odd (Auxiliary170.even i) = false := by simp [ContactGraph.cycle, Auxiliary170.even]
    have ho (i) : (ContactGraph.cycle k).odd (Auxiliary170.odd i) = true := by simp [ContactGraph.cycle, Auxiliary170.odd]
    simp only [sides, he, ho, Bool.true_eq_false, ite_false, ite_true, measure_univ, mul_one, combineParity_even]
    erw [evenUnion_combine, joint_eq_distinctCells]
  · intro B C
    erw [Ie_atom, Measure.pi_pi, Fintype.prod_option, measure_univ, one_mul, Auxiliary170.prod_pairs, Finset.prod_mul_distrib]
    have he (i) : (ContactGraph.cycle k).odd (Auxiliary170.even i) = false := by simp [ContactGraph.cycle, Auxiliary170.even]
    have ho (i) : (ContactGraph.cycle k).odd (Auxiliary170.odd i) = true := by simp [ContactGraph.cycle, Auxiliary170.odd]
    simp only [he, ho, Bool.false_eq_true, ite_false, ite_true, combineParity_even, combineParity_odd]
    congr 1
    refine Finset.prod_congr rfl fun i _ => ?_
    apply congrArg (fun A : Finset Site => percolationMeasure L β
      (cell (Set.univ \ (A : Set Site)) (C i).1 (C i).2))
    unfold ContactGraph.evenNeighbourUnion
    apply Finset.biUnion_congr rfl
    intro j hj
    have h : g.odd j = false := (Finset.mem_filter.mp hj).2.1
    simp [combineParity, show (ContactGraph.cycle k).odd j = false from h]
  · intro B C h i
    simpa only [ContactGraph.cycle, combineParity_odd] using (atomWeights_contact F ℓ v h (Auxiliary170.odd i)).1

end ConditionalShapes

end
end Auxiliary2131.DecoratedCycleDominatedEvenMarkClockLawPartB
end Z6
