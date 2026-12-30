module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
public import Z6.Foundations.FlowVariables
import Z6.Assembly.AlternatingCycleFarDeletionCharge
import Z6.Assembly.AlternatingMarkedTraceProfiles
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.CutoffCyclePositiveSandwich
import Z6.Assembly.DecoratedCycleFourMarkCapAndTail
import Z6.Assembly.GenuineParityIdentificationMass
import Z6.Assembly.IndividualOpenPathLaws
import Z6.Assembly.JoiningPairMomentsAndPowerTails
import Z6.Assembly.LongAlternatingRunRowBounds
import Z6.Assembly.OddFirstLongCycleBoundaryBound
import Z6.Assembly.PositiveTwoContactKernelAndBoundary
import Z6.Assembly.SmallClusterDoubleMarkedCycle
import Z6.Assembly.SmallClusterSeededCycleAndPath
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Proofs.AlternatingCycleAllEvenDeletionBound
import Z6.Proofs.AlternatingCycleLocalPathTestBoundOfInputs
import Z6.Proofs.AlternatingCycleNearDeletionChargeV2
import Z6.Proofs.AlternatingCycleSmallVolumeMassAlt
import Z6.Proofs.AlternatingSmallSeedScaleAlt
import Z6.Proofs.AlternatingVolumeBlockHilbertSchmidtAlt
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsV2

/-! # `finite_decorated_cycle_catalogue_bounds` -/

public section

namespace Z6

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

/-- The common cutoff needs alternating_cycle_small_volume_mass and
alternating_cycle_all_even_deletion_bound. -/
theorem finite_decorated_cycle_catalogue_bounds (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ γ₀ > (0 : ℝ), γ₀ ≤ γstar ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        ∀ (k : ℕ) (hk : k ∈ ranks),
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by exact Nat.mul_pos two_pos (by have := hranks k hk; omega)⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
        let one : LabelledTest g a := fun _ _ _ _ => 1
        let small : LabelledTest g a :=
          fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
        exposureG L β g root a small ≤ C * lam ^ c ∧
        exposureIe L β g root a small ≤ C * lam ^ c ∧
        identificationError L β g root a γ ≤ C * lam ^ c ∧
        boundaryError L β g root a γ ≤ C * lam ^ c ∧
        deletionError L β g root a γ ≤ C * lam ^ c ∧
        exposureIe L β g root a one - C * lam ^ c ≤ exposureG L β g root a one ∧
        ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
          (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
          (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * k) (finRotate (2 * k) (testPos i))) →
        ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
        ∀ b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) →
            ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞,
          (∀ ℓ v, b ℓ v ≤ 1) →
        let test : LabelledTest g a := fun η _ ℓ v =>
          b ℓ v * F (fun j => pivotalDist (η (testPos j))
            (ℓ ((finRotate (2 * k)).symm (testPos j))).2 (ℓ (testPos j)).1)
        exposureG L β g root a test ≤ exposureIe L β g root a test + C * lam ^ c := by
  exact
    have h_positive_two_contact_kernel_and_boundary := @Z6.positive_two_contact_kernel_and_boundary
    have h_joining_pair_moments_and_power_tails := @Z6.joining_pair_moments_and_power_tails
    have h_stopped_normalized_volume_moments := @Z6.stopped_normalized_volume_moments
    have h_attachment_row_marginal_and_loss_bounds := @Z6.attachment_row_marginal_and_loss_bounds
    have h_alternating_marked_trace_profiles := @Z6.alternating_marked_trace_profiles
    have h_alternating_small_seed_scale := @Z6.alternating_small_seed_scale
    have h_long_alternating_run_row_bounds := @Z6.long_alternating_run_row_bounds
    have h_individual_open_path_laws := @Z6.individual_open_path_laws
    have h_alternating_cycle_far_deletion_charge := @Z6.alternating_cycle_far_deletion_charge
    have h_small_cluster_seeded_cycle_and_path := @Z6.small_cluster_seeded_cycle_and_path
    have h_small_cluster_double_marked_cycle := @Z6.small_cluster_double_marked_cycle
    have h_genuine_parity_identification_mass := @Z6.genuine_parity_identification_mass
    have h_odd_first_long_cycle_boundary_bound := @Z6.odd_first_long_cycle_boundary_bound
    have h_decorated_cycle_four_mark_cap_and_tail := @Z6.decorated_cycle_four_mark_cap_and_tail
    have h_cutoff_cycle_positive_sandwich := @Z6.cutoff_cycle_positive_sandwich
    have h_alternating_volume_block_hilbert_schmidt := @Z6.alternating_volume_block_hilbert_schmidt_of_inputs
        (@h_positive_two_contact_kernel_and_boundary) (@h_joining_pair_moments_and_power_tails)
        (@h_stopped_normalized_volume_moments) (@h_attachment_row_marginal_and_loss_bounds)
    have h_alternating_cycle_small_volume_mass := @Z6.alternating_cycle_small_volume_mass_of_inputs
        (@h_alternating_volume_block_hilbert_schmidt) (@h_alternating_marked_trace_profiles)
        (@h_alternating_small_seed_scale)
    have h_alternating_cycle_local_path_test_bound := @Z6.alternating_cycle_local_path_test_bound_of_inputs
        (@h_alternating_volume_block_hilbert_schmidt) (@h_alternating_marked_trace_profiles)
        (@h_long_alternating_run_row_bounds)
    have h_alternating_cycle_near_deletion_charge := @Z6.alternating_cycle_near_deletion_charge_of_inputs_v2
        (@h_individual_open_path_laws) (@h_alternating_cycle_local_path_test_bound)
    have h_alternating_cycle_all_even_deletion_bound := @Z6.alternating_cycle_all_even_deletion_bound_of_inputs
        (@h_alternating_cycle_small_volume_mass) (@h_alternating_cycle_near_deletion_charge)
        (@h_alternating_cycle_far_deletion_charge)
    @Z6.finite_decorated_cycle_catalogue_bounds_of_inputs_v2
        (@h_small_cluster_seeded_cycle_and_path) (@h_small_cluster_double_marked_cycle)
        (@h_alternating_cycle_small_volume_mass) (@h_genuine_parity_identification_mass)
        (@h_odd_first_long_cycle_boundary_bound) (@h_alternating_cycle_all_even_deletion_bound)
        (@h_decorated_cycle_four_mark_cap_and_tail) (@h_cutoff_cycle_positive_sandwich) ranks hranks
        Cb CopAbs δ c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
