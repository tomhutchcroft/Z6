module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Proofs.PairFirstDeletionMeanIdentity
import Z6.Assembly.GForcingIdentity
import Z6.Assembly.StoppedScaleWindow
import Z6.Foundations.ClusterConditioning
import Z6.Assembly.DeficitPositivity
import Z6.Assembly.ExteriorDeletionLossNonneg
import Z6.Assembly.MomentGenerator

/-! # Assembly of the pair first deletion mean identity -/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

theorem pair_first_deletion_mean_identity
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hδ : δ ≤ 1e-8) :
    ∃ L₀ : ℕ,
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
          let ell (m : ℕ) (A C : Finset Site) :=
            ∑' x : Site, ENNReal.ofReal (attachWeight L A x) *
              (offMoment L β A m x - offMoment L β (A ∪ C) m x)
          let loss (m : ℕ) (A C : Set Site) := finLift (fun A' => finLift (fun C' =>
            ell m A' C' / ENNReal.ofReal (G * (volumeMoment L β m).toReal * A'.card)) C) A
          let e := E (loss 1)
          let q := lossQ L β / (G ^ 2 * χ ^ 3)
          let rhs := (eta1 L β).toReal - (gRate L β + (lossP L β).toReal / (G ^ 2 * χ ^ 3)) / 2
          e < ⊤ ∧ lossP L β < ⊤ ∧
          Integrable (fun ω => finLift (fun A => boundaryDeficit L β A 1 1) (cluster ω 0) /
            ((cluster ω 0).encard : ℝ≥0∞).toReal) (percolationMeasure L β) ∧
          e.toReal = q ∧ q = rhs ∧ rhs ≤ 3 * lam := by
  exact pair_first_deletion_mean_identity_of_inputs
    (fun _L hL _β hβ => g_forcing_identity hL hβ)
    stopped_scale_window
    (fun L β A x _E hE => cluster_conditioning_indep L β A x hE)
    (fun _L hL _β hβ => deficit_positivity hL hβ)
    (fun _L hL _β hβ A C hAC m hm =>
      exterior_deletion_loss_nonneg hL hβ A C hAC m hm)
    (fun _L hL _β hβ => moment_generator hL hβ)
    δ M c₀ K K' hc₀ hc₀₁ hδ

end Z6
