module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
import Z6.Assembly.AlternatingVolumeBlockHilbertSchmidtOnHistory
import Z6.Assembly.ClusterGraphTruncationBoundsOnHistory
import Z6.Assembly.ConditionalAlternatingExposureChain
import Z6.Assembly.CutoffCyclePositiveSandwich
import Z6.Assembly.EndpointMarkedPathPivotalCutsOnHistory
import Z6.Assembly.FutureVolumeTransport
import Z6.Assembly.LabelledParityExchange
import Z6.Assembly.MarkedAttachmentMeans
import Z6.Assembly.MomentGenerator
import Z6.Assembly.OddFirstDistinctGraphComparison
import Z6.Assembly.OddFirstPathSmallNeighbourBoundaryOnHistory
import Z6.Assembly.OddFirstPathSubpathBoundOnHistory
import Z6.Assembly.PivotalVolumeMomentBound
import Z6.Assembly.SmallClusterSeededCycleAndPathOnHistory
import Z6.Assembly.SwitchingLemma
import Z6.Cycles.ForwardDifference
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationOnHistoryOfInputs
import Z6.Proofs.IndividualOpenPathLawsOnHistoryOfInputs
import Z6.Proofs.OddFirstPathLargeNeighbourBoundaryOnHistoryOfInputs
import Z6.Proofs.OddFirstPathSharedBoundaryBoundOnHistoryOfInputs
import Z6.Proofs.PositiveTwoContactKernelAndBoundaryOnHistory
import Z6.Proofs.ScaleWindowComparisonsOnHistory

/-! # `individual_open_path_laws_on_history` -/

public section

namespace Z6

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

/-- The statement does not involve the entry history, the entry time, `δ` or a threshold on `L`. -/
theorem individual_open_path_laws_on_history
    (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    (K₀ c₀ C₀ : ℝ) (hK₀ : 1 ≤ K₀) (hc₀ : 0 < c₀) (hC₀ : 0 < C₀)
    (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ) :
    ∀ M : ℝ,
    ∃ J : ℕ, 1 ≤ J ∧ ∃ K₁ > (0 : ℝ), ∃ C > (0 : ℝ), ∃ j₀ ∈ Set.Ioo (0 : ℝ) 1,
    ∀ (L : ℕ), 1 ≤ L → ∀ (a b j : ℝ), a ≤ b → 0 < j → j < j₀ →
      1 + b ≤ j ^ (-K₀) →
      let Site := Fin 6 → ℤ
      let S := fun (β : ℝ≥0) => (β : ℝ≥0∞) < criticalIntensity L ∧ flowTime L β ∈ Set.Icc a b
      (∀ β : ℝ≥0, S β →
        let G := flowG L β
        let χ := chiReal L β
        let ξ := corrLength L β
        let ζ := zetaReal L β
        let lam := flowLambda L β
        let w := fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * ξ
        let Ω := j ^ (-(1 / 1000000 : ℝ))
        let Ωplus := j ^ (-(1 / 128 : ℝ))
        let ψ := F22.psiAtFrequency L β
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let hs (θ : UnitAddTorus (Fin 6)) := volumeBiased L β (finLift fun A =>
          volumeBiased L β (finLift fun D => ‖(∑' z : Site, mFourier z θ *
            markedContactKernel L β (fun _ _ _ _ => 1) A (D.image (· + z))) /
            ((G ^ 2 * χ * A.card * D.card : ℝ) : ℂ)‖ₑ ^ 2))
        let H (A D : Set Site) : ℝ≥0∞ :=
          (∑' x : Site, let W := mergeRate L A ((· + x) '' D)
            if ENNReal.ofReal (Real.sqrt G * j ^ (1 / 40 : ℝ) * G * χ) < W then W else 0) /
          (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (D.encard : ℝ≥0∞))
        let P (f : Set Site → Set Site → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' D : {D : Set Site // D ∈ clusters ω ∧ D ≠ A},
              (A.encard : ℝ≥0∞) * (D.val.encard : ℝ≥0∞) * mergeRate L A D.val * f A D.val) /
            ENNReal.ofReal (G * χ ^ 2)
        let Y (A D : Set Site) := mergeRate L A D / ENNReal.ofReal (G * χ)
        let Z (A : Set Site) := (A.encard : ℝ≥0∞) / ENNReal.ofReal ζ
        let loss (m : ℕ) (A D : Set Site) :=
          finLift (fun A' => finLift (fun D' => ENNReal.ofReal (contactLoss L β m A' D')) D) A
        c₀ * j ≤ lam ∧ lam ≤ C₀ * j ∧ c₀ ≤ G ∧ G ≤ C₀ ∧
        c₀ ≤ flowV L β ∧ flowV L β ≤ C₀ ∧ flowB L β ≤ M ∧
        |gRate L β| + |vRate L β| + |uRate L β| + |timeDeriv L (flowLambda L) β / lam| ≤ C₀ * j ∧
        eta1 L β + eta2 L β + (⨆ θ, markVariance L β θ) ≤ ENNReal.ofReal (C₀ * j) ∧
        lossP L β < ⊤ ∧ ((lossP L β).toReal + lossQ L β) / (G ^ 2 * χ ^ 3) ≤ C₀ * j ∧
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧
        (∀ x, 0 < interaction L x → ‖latticeEuclid x‖ ≤ ξ) ∧
        (clockScale L β)⁻¹ + ((entryJ L)⁻¹ * G * χ)⁻¹ ≤ j ^ 20 ∧
        (∀ k : ℕ, 1 ≤ k → k ≤ J →
          volumeMoment L β k < ⊤ ∧ (volumeMoment L β k).toReal / (χ * ζ ^ (k - 1)) ≤ Cmom k ∧
          twoPointMoment L β (2 * k) + sigmaMoment L β (2 * k) ≤ Cmom k * ξ ^ (2 * k)) ∧
        (∀ θ, w θ ≤ 2 * Ω →
          let Φ := volumeBiased L β (fun A =>
            ENNReal.ofReal (normalizedVolume L β A ^ 2 * ‖fourierMark θ A‖ ^ 2))
          let u := normalizedMark L β θ
          let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
          let err := F22.operatorProfileError L β θ
          Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧ Φ < ⊤ ∧ err < ⊤ ∧
          |(phi L β θ)⁻¹ - 1 - w θ ^ 2 / 12| + |F22.scalarAttachmentRatio L β θ - 1| +
            |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
            |Φ.toReal / phi L β θ ^ 2 - 1 - 2 * ψ θ| + err.toReal ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          ‖p 1 - (ψ θ : ℂ)‖ + ‖p 2 - (ψ θ * (1 + 2 * ψ θ) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ) ∧
          markVariance L β θ ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
        (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
          (∀ i, w (k i) ≤ 2 * Ω) →
          let f := fun A : Set Site => (normalizedVolume L β A : ℂ) * ∏ i, fourierMark (k i) A
          Integrable (fun q => f q.1) (rootedLaw L β) ∧
          ‖volumeBiasedComplex L β (fun _ => f) - (∏ i, ψ (k i) : ℝ)‖ ≤ C₀ * j ^ (2 / 100000 : ℝ)) ∧
        (∀ θ, (w θ ≤ 2 * Ωplus → F22.operatorProfileError L β θ ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          (Ωplus < w θ → F22.clusterOperatorNorm L β θ B ≤ ENNReal.ofReal (C₀ * j ^ (1 / 288 : ℝ))) ∧
          F22.clusterOperatorNorm L β θ B ≤ 33 / 32) ∧
        (∫⁻ θ, hs θ ∂nuMeasure L β) ≤ ENNReal.ofReal (C₀ * G ^ (-(4 : ℤ))) ∧
        volumeBiased L β (fun A => volumeBiased L β (fun D => H A D ^ 2)) ≤
          ENNReal.ofReal (C₀ * j ^ (1 / 10 : ℝ)) ∧
        boundaryMass L β ≤ ENNReal.ofReal (C₀ * j ^ (3 / 5 : ℝ)) ∧
        P (fun A D => Y A D ^ 2) ≤ ENNReal.ofReal (C₀ * j ^ (1 + 1 / 250 : ℝ)) ∧
        (∀ C_f ≥ (0 : ℝ), ∀ f : Finset Site → ℝ≥0∞,
          (∀ (A : Set Site) (x : Site), finLift f ((fun a : Site => x + a) '' A) = finLift f A) →
          (∀ A : Finset Site, A.Nonempty → f A ≤ ENNReal.ofReal (C_f / G)) →
          volumeBiased L β (fun A => finLift f A ^ 2) ≤ ENNReal.ofReal j →
          let ca : ℝ := ((1 / 250 : ℝ) / 8) / 4
          P (fun A D => Y A D * (finLift f A + loss 1 A D)) ≤
            ENNReal.ofReal (Cpair C_f * j ^ (1 + ca))) ∧
        (∀ q : ℕ, 1 ≤ q → q ≤ J → ∀ (U : Finset Site) (u : Site),
          (∫⁻ ω, ∑' v : clusterOff U ω u, ENNReal.ofReal
              (((β : ℝ) * switchingFactor L β * pivotalDist (closeAt U ω) u v) ^ q)
            ∂percolationMeasure L β) ≤
          ENNReal.ofReal (Cpiv q * ζ ^ ((q : ℝ) / 2)) * susceptibility L β *
            (1 + volumeBiased L β (fun A => Z A ^ (q + 1))) ^ (1 / 2 : ℝ)) ∧
        (∀ (U : Finset Site) (u : Site) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
          let E (ω : Bond → Bool) (v : Site) :=
            let σ := closeAt U ω
            ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
              ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
                p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                m ≤ ({e ∈ pivotalBonds σ u v |
                  p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                    p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
                  ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                    ℝ≥0∞) ≤ ENNReal.ofReal R
          (∫⁻ ω, ∑' v : clusterOff U ω u,
              (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
            ENNReal.ofReal (128 * Real.exp 1 * Real.exp
              (-((β : ℝ) * switchingFactor L β * m / (8 * Real.sqrt R)))) *
              (susceptibility L β / ENNReal.ofReal (switchingFactor L β * m)) ^ 2) ∧
        (∀ (U : Finset Site) (u : Site) (R : ℝ), 2 ≤ R →
          (∫⁻ ω in {ω | ((clusterOff U ω u).encard : ℝ≥0∞) ≤ ENNReal.ofReal R},
            ∑' v : clusterOff U ω u,
              ENNReal.ofReal (Real.exp ((β : ℝ) * switchingFactor L β *
                pivotalDist (closeAt U ω) u v / (4 * Real.sqrt R))) ∂percolationMeasure L β) ≤
            ENNReal.ofReal (2 * Real.exp 1) * offMoment L β U 1 u)) →
      (∀ βy βx : ℝ≥0, S βy → S βx → βy < βx → ∀ R q : ℝ, 0 ≤ R → 1 < q →
        ((βx : ℝ) - βy) * Real.sqrt R ≤ C₀ →
        ∀ f : Set Site → ℝ≥0∞, (∀ A, f A ≤ 1) →
        volumeBiased L βx (fun A => if (A.encard : ℝ≥0∞) ≤ ENNReal.ofReal R then f A else 0) ≤
          ENNReal.ofReal (Csmall q) * (susceptibility L βy / susceptibility L βx) *
            volumeBiased L βy f ^ (1 - 1 / q)) →
      ∀ βa : ℝ≥0, S βa → flowTime L βa = a →
      ∀ β : ℝ≥0, S β → a + K₁ * Real.log (1 / j) ≤ flowTime L β →
        let lam := flowLambda L β
        ∀ oddStart : Bool,
        let g := ContactGraph.path n oddStart
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun jp => jp.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        let Γ : ℝ := 1 / (1000 * ((n : ℝ) + 1))
        let c := min (Γ / 32) (2e-5 / 4)
        let cut := Γ * Real.log j / Real.log lam
        let mass := fun jp => exposureG L β g root (marks jp) (fun _ _ _ _ => 1)
        let cutoffMass := fun jp =>
          exposureG L β g root (marks jp) (withCutoff L β g (marks jp) cut (fun _ _ _ _ => 1))
        let loss := fun jp => exposureIe L β g root (marks jp) (fun _ _ _ _ => 1) -
            exposureIall L β g root (marks jp) (fun _ _ _ _ => 1)
        (∀ jp : Fin g.n, |mass none - 1| + |mass (some jp) - 1| ≤ C * j ^ c ∧
          |cutoffMass none - 1| + |cutoffMass (some jp) - 1| ≤ C * j ^ c) ∧
        (∀ jp : Option (Fin g.n), (∀ i, jp = some i → g.odd i = true) →
          0 ≤ loss jp ∧ loss jp ≤ C * j ^ c) := by
  exact
    have h_cluster_graph_truncation_bounds_on_history := @Z6.cluster_graph_truncation_bounds_on_history
    have h_odd_first_distinct_graph_comparison := @Z6.odd_first_distinct_graph_comparison
    have h_scale_window_comparisons_on_history := @Z6.scale_window_comparisons_on_history
    have h_odd_first_path_subpath_bound_on_history := @Z6.odd_first_path_subpath_bound_on_history
    have h_odd_first_path_small_neighbour_boundary_on_history := @Z6.odd_first_path_small_neighbour_boundary_on_history
    have h_alternating_volume_block_hilbert_schmidt_on_history := @Z6.alternating_volume_block_hilbert_schmidt_on_history
    have h_small_cluster_seeded_cycle_and_path_on_history := @Z6.small_cluster_seeded_cycle_and_path_on_history
    have h_switching_lemma := @Z6.switching_lemma
    have h_forward_difference_bound := @Z6.forward_difference_bound
    have h_cutoff_cycle_positive_sandwich := @Z6.cutoff_cycle_positive_sandwich
    have h_labelled_parity_exchange := @Z6.labelled_parity_exchange
    have h_conditional_alternating_exposure_chain := @Z6.conditional_alternating_exposure_chain
    have h_future_volume_transport := @Z6.future_volume_transport
    have h_pivotal_volume_moment_bound := @Z6.pivotal_volume_moment_bound
    have h_moment_generator := @Z6.moment_generator
    have h_marked_attachment_means := @Z6.marked_attachment_means
    have h_positive_two_contact_kernel_and_boundary_on_history := @Z6.positive_two_contact_kernel_and_boundary_on_history
    have h_endpoint_marked_path_pivotal_cuts_on_history := @Z6.endpoint_marked_path_pivotal_cuts_on_history
    have h_odd_first_path_large_neighbour_boundary_on_history := @Z6.odd_first_path_large_neighbour_boundary_on_history_of_inputs
        (@h_cluster_graph_truncation_bounds_on_history) (@h_odd_first_distinct_graph_comparison)
    have h_odd_first_path_shared_boundary_bound_on_history := @Z6.odd_first_path_shared_boundary_bound_on_history_of_inputs
        (@h_cluster_graph_truncation_bounds_on_history) (@h_scale_window_comparisons_on_history)
        (@h_odd_first_path_subpath_bound_on_history)
        (@h_odd_first_path_large_neighbour_boundary_on_history)
        (@h_odd_first_path_small_neighbour_boundary_on_history)
    have h_even_cycle_trace_and_volume_truncation_on_history := @Z6.even_cycle_trace_and_volume_truncation_on_history_of_inputs
        (@h_alternating_volume_block_hilbert_schmidt_on_history)
        (@h_scale_window_comparisons_on_history)
    @Z6.individual_open_path_laws_on_history_of_inputs
        (@h_small_cluster_seeded_cycle_and_path_on_history)
        (@h_odd_first_path_shared_boundary_bound_on_history)
        (@h_scale_window_comparisons_on_history)
        (@h_even_cycle_trace_and_volume_truncation_on_history)
        (@h_alternating_volume_block_hilbert_schmidt_on_history) (@h_switching_lemma)
        (@h_forward_difference_bound) (@h_cutoff_cycle_positive_sandwich)
        (@h_labelled_parity_exchange) (@h_odd_first_distinct_graph_comparison)
        (@h_conditional_alternating_exposure_chain) (@h_future_volume_transport)
        (@h_pivotal_volume_moment_bound) (@h_moment_generator) (@h_marked_attachment_means)
        (@h_positive_two_contact_kernel_and_boundary_on_history)
        (@h_endpoint_marked_path_pivotal_cuts_on_history) n hn heven K₀ c₀ C₀ hK₀ hc₀ hC₀ Cmom Cpair
        Csmall Cpiv

end Z6
