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
import Z6.Assembly.AlternatingMiddlePathVertexEstimates
import Z6.Assembly.AttachmentRowMarginalAndLossBounds
import Z6.Assembly.JoiningPairMomentsAndPowerTails
import Z6.Assembly.LongAlternatingRunRowBounds
import Z6.Assembly.PositiveTwoContactKernelAndBoundary
import Z6.Assembly.StoppedNormalizedVolumeMoments
import Z6.Assembly.StoppedScaleWindow
import Z6.Proofs.AlternatingCycleFarDeletionChargeV2
import Z6.Proofs.AlternatingCycleSeparatedPathIntersectionAlternateV2
import Z6.Proofs.AlternatingVolumeBlockHilbertSchmidtAlt

/-! # `alternating_cycle_far_deletion_charge` -/

public section

namespace Z6

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

/-- Each far set carries a contact-and-label intersection test plus the charge obtained by summing an
extra vertex. The loss is restricted to clusters that passed the local test and retained at least
2m vertices.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem alternating_cycle_far_deletion_charge (k : ℕ) (hk : 2700 ≤ 2 * k) (γ : ℝ) (hγ : 0 < γ) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
        let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
        let cTrace : ℝ := 2e-6
        let γstar : ℝ := min cTrace (min (cPath / 2) (1 / 1000))
        γ ≤ γstar →
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
        let arc := fun (i j : Fin g.n) => ((j.val + 2 * k) - i.val) % (2 * k)
        let near := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) (j : Fin g.n) =>
          (Finset.univ.filter fun i => g.odd i = false ∧ min (arc i j) (arc j i) ≤ 897).biUnion A
        let m := lam ^ γ * zetaReal L β
        let left := fun (j : Fin g.n) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) =>
          (ℓ ((finRotate (2 * k)).symm j)).2
        let onPath := fun (η : Bond → Bool) (x y z : Fin 6 → ℤ) =>
          ∃ p : (TreeWitnesses.openGraph η).Walk x y, p.IsPath ∧ z ∈ p.support
        let hit := fun (η : Bond → Bool) (V B : Finset (Fin 6 → ℤ)) =>
          ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ B, onPath η x y z
        let labels := fun (i : Fin g.n) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
            (v : (p : Fin g.n) → Fin (a p) → Fin 6 → ℤ) =>
          insert (ℓ ((finRotate (2 * k)).symm i)).2
            (insert (ℓ i).1 (Finset.univ.image (v i)))
        ∀ j : Fin g.n, g.odd j = true →
        let far := Finset.univ.filter (fun l : Fin g.n => g.odd l = false ∧ 897 < min (arc j l) (arc l j))
        let charge := fun (l : Fin g.n) =>
          exposureIe L β g root a (fun η A ℓ v =>
            (if hit (η j) (labels j ℓ v) (A l) then (1 : ℝ≥0∞) else 0) +
            ENNReal.ofReal (lam ^ (-γ) / zetaReal L β) *
              ∑ w ∈ A j, if hit (η j) (insert w (labels j ℓ v)) (A l) then 1 else 0)
        let loss := exposureIe L β g root a (fun η A ℓ v =>
          let B := clusterOff (near A j) (η j) (left j ℓ)
          let H := clusterOff (g.evenUnion A) (η j) (left j ℓ)
          if (↑(labels j ℓ v) : Set (Fin 6 → ℤ)) ⊆ B ∧
            ENNReal.ofReal (2 * m) ≤ (B.encard : ℝ≥0∞) ∧
            (¬ (↑(labels j ℓ v) : Set (Fin 6 → ℤ)) ⊆ H ∨
              (H.encard : ℝ≥0∞) < ENNReal.ofReal m)
          then 1 else 0)
        loss ≤ ∑ l ∈ far, charge l ∧
        ∀ l ∈ far, charge l ≤ C * lam ^ (2 / 5 - 22 * γ) := by
  exact
    have h_positive_two_contact_kernel_and_boundary := @Z6.positive_two_contact_kernel_and_boundary
    have h_joining_pair_moments_and_power_tails := @Z6.joining_pair_moments_and_power_tails
    have h_stopped_normalized_volume_moments := @Z6.stopped_normalized_volume_moments
    have h_attachment_row_marginal_and_loss_bounds := @Z6.attachment_row_marginal_and_loss_bounds
    have h_long_alternating_run_row_bounds := @Z6.long_alternating_run_row_bounds
    have h_alternating_middle_path_vertex_estimates := @Z6.alternating_middle_path_vertex_estimates
    have h_stopped_scale_window := @Z6.stopped_scale_window
    have h_alternating_volume_block_hilbert_schmidt := @Z6.alternating_volume_block_hilbert_schmidt_of_inputs
        (@h_positive_two_contact_kernel_and_boundary) (@h_joining_pair_moments_and_power_tails)
        (@h_stopped_normalized_volume_moments) (@h_attachment_row_marginal_and_loss_bounds)
    have h_alternating_cycle_separated_path_intersection := @Z6.alternating_cycle_separated_path_intersection_of_inputs_v2
        (@h_alternating_volume_block_hilbert_schmidt) (@h_long_alternating_run_row_bounds)
        (@h_alternating_middle_path_vertex_estimates) (@h_stopped_normalized_volume_moments)
        (@h_stopped_scale_window)
    @Z6.alternating_cycle_far_deletion_charge_of_inputs_v2
        (@h_alternating_cycle_separated_path_intersection) k hk γ hγ Cb CopAbs δ M c₀ K K' hδ hc₀
        hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
