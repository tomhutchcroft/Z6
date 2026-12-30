module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Defs.Entry
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux2
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec2
public import Z6.Defs.Sec5
public import Z6.External.Russo
public import Z6.Proofs.GenuineGraphLeafSumsAndTruncationAux
public import Z6.Assembly.ChiBijection
public import Z6.Assembly.MomentGenerator
public import Z6.Assembly.GhostPivotalFactorialRecursion
public import Z6.Assembly.ExplorationScore
public import Z6.Assembly.TranscriptScoreMoment
public import Z6.Assembly.ShapeScoreTruncated
public import Z6.Spatial.ShapeScoreUntruncated
public import Z6.Spatial.MarkProfileDerivativeBoundsAux
public import Z6.Evolution.StoppedHistoryAvailability
public import Z6.Evolution.StoppedGrowthLowerBound
public import Z6.Evolution.StoppedReciprocalCoupling
public import Z6.Evolution.MarkedAttachmentMeansAux
public import Z6.Evolution.ContactoperatorSelfAdjointAux
public import Z6.Evolution.FutureVolumeExteriorFormulaAux
public import Z6.Proofs.ShellSeedGrowthLowerBoundAux
public import Z6.Proofs.EarlierClusterAttachmentException
public import Z6.Proofs.PairSmallClusterContactMomentAux
public import Z6.Proofs.ClusterShapeScoreDifference
public import Z6.Proofs.SmallSeedBiasedComparison
public import Z6.Proofs.SmallSeedStoppedLikelihoodBound
public import Z6.Proofs.SmallSeedTiltedQueryBounds
public import Z6.Proofs.GhostHittingFreeBoxLimit
public import Z6.Proofs.GhostHittingScoreDerivativeBound
public import Z6.Proofs.GhostHittingIntensityComparison
public import Z6.Proofs.LargeRatePartOfAttachmentShell
public import Z6.Proofs.CommonBoundaryWeightForm
public import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Proofs.TruncatePairContactLossVolumeMarks
public import Z6.Proofs.LargeContactLowFrequencyCap
public import Z6.Proofs.PairNormalizedContactMomentAux
import Z6.Proofs.OddFirstCycleTailAux
import Z6.Proofs.OddFirstCycleTailAux2

/-!
# Odd-first tails on even cycles

The graph of the target has no position of degree one, so it is an even cycle with `s = t + 1 ≥ 2`
contacts. Let `e` be a contact of minimal merge rate. No volume label is added, so `∑ a` stays in
`[2, 4]`.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Aux5Split

open Auxiliary2113 (GraphIso)

set_option linter.unusedVariables false in
theorem cycle_tail
    (h_genuine_graph_leaf_sums_and_truncation : ∀ (v s : ℕ) (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v) (loopless : ∀ j, u j ≠ w j) (connected : ∀ i j, Relation.ReflTransGen (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (hd' : (∑ i, a i) ≤ 4) (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P) (k : ℕ) (hk : 1 ≤ k) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, lam ^ (-γ) < Z (A i)) ∨
          (∃ i, lam ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ j, ENNReal.ofReal (Gχ * lam ^ (-γ)) < mergeRate L (A (u j)) (A (w j))
        let event := fun odd => withCutoff L β (graph odd) a γ
          (fun _ A _ _ => if bad A then 1 else 0)
        exposureG L β (graph (fun _ => false)) root a (event (fun _ => false)) ≤ C * lam ^ P ∧
        ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          (∑' y, ENNReal.ofReal (attachWeight L A y) *
            percolationMeasure L β {ω | y ∉ A ∧ ENNReal.ofReal (lam ^ γ * zetaReal L β) ≤
              ((clusterOff A ω y).encard : ℝ≥0∞)}) ≤
                ENNReal.ofReal (Gχ * lam ^ (-γ) * Z A * attachRate L β 1 A) ∧
          attachMoment L β A k ≤ ENNReal.ofReal (C * Gχ * zetaReal L β ^ k * Z A / flowG L β))
    (h_cutoff_cycle_positive_sandwich : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (hγ : 0 < γ) (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c)) (root : Fin g.n) (a : Fin g.n → ℕ),
    let Shape := Finset (Fin 6 → ℤ) × Set Bond
    let Labels := (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) × ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ)
    let state := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) i =>
      (A i, {e : Bond | η i e = true ∧ ∀ x ∈ e.1, x ∈ A i})
    let cut := withCutoff L β g a γ
    let Inv := fun (H : LabelledTest g a) => ∀ (z : Fin 6 → ℤ) (η : Fin g.n → Bond → Bool)
        (A : Fin g.n → Finset (Fin 6 → ℤ)) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
        (v : (i : Fin g.n) → Fin (a i) → Fin 6 → ℤ),
      H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
        (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
    ∀ b : Labels → ℝ≥0∞, (∀ l, b l ≤ 1) →
    ∀ f : Fin g.n → Labels → Shape → ℝ≥0∞,
      (∀ i l, Monotone (f i l)) → (∀ i l S, f i l S ≤ 1) →
      let F : LabelledTest g a := fun η A ℓ v => b (ℓ, v) * ∏ i, f i (ℓ, v) (state η A i)
      let Ie := exposureIe L β g root a (cut F)
      let Iall := exposureIall L β g root a (cut F)
      let G := exposureG L β g root a (cut F)
      (Inv F → Ie - (Ie - Iall) - identificationError L β g root a γ ≤ G) ∧
      ((g.odd root = false ∨ Inv F) → G ≤ Ie + boundaryError L β g root a γ) ∧
      (exposureIe L β g root a (cut (fun _ _ _ _ => 1)) -
        exposureIall L β g root a (cut (fun _ _ _ _ => 1)) = deletionError L β g root a γ) ∧
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        (g.odd root = false ∨ Inv joint) →
        exposureG L β g root a (cut joint) ≤
          exposureIe L β g root a (cut joint) + boundaryError L β g root a γ)
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      let z := fun (b : ℝ≥0) k =>
        (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
      ∀ k : ℕ, 1 ≤ k → k ≤ n →
        volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
        volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
          ENNReal.ofReal (z βt k))
    (h_path_sum : ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
  ∀ (v s : ℕ) (u w : Fin s → Fin v) (root : Fin v), (∀ j, u j ≠ w j) →
    (∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) →
    ∀ (a : Fin v → ℕ) (γ : ℝ) (odd : Fin v → Bool),
    let graph := (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
    let lam := flowLambda L β
    let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
    let degree := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
    (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) → (∃ i, degree i = 1) →
      ∀ (i : Fin v) (g : Finset (Fin 6 → ℤ) → ℝ≥0∞),
        (∀ (z : Fin 6 → ℤ) A, g (A.image (· + z)) = g A) →
        let moment := fun (j : Fin v) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞) =>
          volumeBiased L β (finLift fun A => ENNReal.ofReal
            (Z A ^ ((degree j + a j : ℕ) - (2 : ℤ))) * f A)
        exposureSum L β graph root
          (fun ω A => (∀ j ∈ graph.parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            Set.InjOn A (graph.parityClass true : Set (Fin v)) ∧
            ∀ j ∈ graph.parityClass false,
              (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) (ω (some j)))
          (fun ω A j => if odd j then ω none else closeAt (graph.oddUnion A) (ω (some j))) a
          (withCutoff L β graph a γ fun _ A _ _ => g (A i)) ≤
            ENNReal.ofReal (exposureUnit L β graph a) *
          ENNReal.ofReal (flowG L β ^ (-(s : ℤ))) * moment i g *
            ∏ j ∈ Finset.univ.erase i, moment j (fun A => if lam ^ γ ≤ Z A then 1 else 0))
    (h_pair_sum : ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
  ∀ (v s : ℕ) (u w : Fin s → Fin v) (root : Fin v), (∀ j, u j ≠ w j) →
    (∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) →
    ∀ (a : Fin v → ℕ) (γ : ℝ) (odd : Fin v → Bool),
    let graph := (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
    let lam := flowLambda L β
    let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
    let degree := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
    (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) → (∃ i, degree i = 1) →
      ∀ (k : Fin s) (h : ℝ≥0∞ → ℝ≥0∞), Monotone h →
        let moment := fun (j : Fin v) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞) =>
          volumeBiased L β (finLift fun A => ENNReal.ofReal
            (Z A ^ ((degree j + a j : ℕ) - (2 : ℤ))) * f A)
        exposureSum L β graph root
          (fun ω A => (∀ j ∈ graph.parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            Set.InjOn A (graph.parityClass true : Set (Fin v)) ∧
            ∀ j ∈ graph.parityClass false,
              (A j : Set (Fin 6 → ℤ)) ∈ clustersOff (graph.oddUnion A) (ω (some j)))
          (fun ω A j => if odd j then ω none else closeAt (graph.oddUnion A) (ω (some j))) a
          (withCutoff L β graph a γ fun _ A _ _ => h (mergeRate L (A (u k)) (A (w k)))) ≤
            ENNReal.ofReal (exposureUnit L β graph a) *
          ENNReal.ofReal (flowG L β ^ (-(s : ℤ))) *
          ((∑' A : Finset (Fin 6 → ℤ),
              percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
              ∑' C : Finset (Fin 6 → ℤ),
                percolationMeasure L β {ω | (C : Set (Fin 6 → ℤ)) ∈ clustersOff A ω} *
                  ((C.card : ℝ≥0∞) * mergeRate L A C) *
                  (ENNReal.ofReal (Z A ^ ((degree (u k) + a (u k) : ℕ) - (2 : ℤ))) *
                    (if lam ^ γ ≤ Z A then 1 else 0) *
                    ENNReal.ofReal (Z C ^ ((degree (w k) + a (w k) : ℕ) - (2 : ℤ))) *
                    (if lam ^ γ ≤ Z C then 1 else 0) * h (mergeRate L A C))) /
            susceptibility L β ^ 2) *
            ∏ j ∈ Finset.univ \ {u k, w k}, moment j (fun A => if lam ^ γ ≤ Z A then 1 else 0))
    (h_path_iso :   ∀ (v s : ℕ) (u w : Fin s → Fin v), 0 < s → (∀ j, u j ≠ w j) →
    (∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) →
    ∀ odd : Fin v → Bool, (∀ j, odd (u j) ≠ odd (w j)) →
    (∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2) →
    (∃ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1) →
    ∃ (r : ℕ) (c : Bool) (φ : GraphIso (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
      (ContactGraph.path r c)), ∀ i, (ContactGraph.path r c).odd (φ.pos i) = odd i)
    (h_path_tail :   ∀ (v s : ℕ), 0 < s → ∀ (u w : Fin s → Fin v) (root : Fin v), (∀ j, u j ≠ w j) →
    (∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) → (∃ i : Fin v, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1) →
    ∀ (a : Fin v → ℕ), 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
    ∀ (γ P : ℝ), 0 < γ → 0 < P →
    ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, lam ^ (-γ) < Z (A i)) ∨
          (∃ i, lam ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ j, ENNReal.ofReal (Gχ * lam ^ (-γ)) < mergeRate L (A (u j)) (A (w j))
        let event := fun odd => withCutoff L β (graph odd) a γ
          (fun _ A _ _ => if bad A then 1 else 0)
        let degree := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
        ∀ odd, (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) →
          exposureJo L β (graph odd) root a (event odd) ≤ C * lam ^ P)
    :
    ∀ (v s : ℕ), 0 < s → ∀ (u w : Fin s → Fin v) (root : Fin v), (∀ j, u j ≠ w j) →
    (∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) → (¬ ∃ i : Fin v, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1) →
    ∀ (a : Fin v → ℕ), 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
    ∀ (γ P : ℝ), 0 < γ → 0 < P →
    ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ), 0 < c₀ → c₀ ≤ 1 →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, lam ^ (-γ) < Z (A i)) ∨
          (∃ i, lam ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ j, ENNReal.ofReal (Gχ * lam ^ (-γ)) < mergeRate L (A (u j)) (A (w j))
        let event := fun odd => withCutoff L β (graph odd) a γ
          (fun _ A _ _ => if bad A then 1 else 0)
        let degree := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
        ∀ odd, (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) →
          exposureJo L β (graph odd) root a (event odd) ≤ C * lam ^ P := by
  intro v s hs u w root hl conn hnoleaf a hd hd' γ P hγ hP δ M c₀ K K' hc₀ hc₁
  by_cases hdeg : ∀ i, (Finset.univ.filter fun j => u j = i ∨ w j = i).card ≤ 2
  swap
  · refine ⟨1, one_pos, 0, fun L _ T _ β _ _ _ => ?_⟩
    intro graph lam Gχ Z bad event degree odd _ hd2
    exact absurd hd2 hdeg
  have h2 := Auxiliary2113.degree_eq_two hs u w conn hdeg hnoleaf
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have ht : 0 < t := by
    rcases Nat.eq_zero_or_pos t with rfl | h
    · have h1 := Finset.card_filter_le Finset.univ (fun j : Fin (0 + 1) => u j = u 0 ∨ w j = u 0)
      rw [Finset.card_univ, Fintype.card_fin, h2] at h1
      omega
    · exact h
  have hdp (e : Fin (t + 1)) (i : Fin v) :
      (Finset.univ.filter fun j : Fin t => u (e.succAbove j) = i ∨ w (e.succAbove j) = i).card ≤
        2 := by
    have h₁ := ctl_deg_split u w e i
    have h₂ := hdeg i
    omega
  have hleaf (e : Fin (t + 1)) : ∃ i : Fin v,
      (Finset.univ.filter fun j : Fin t => u (e.succAbove j) = i ∨ w (e.succAbove j) = i).card =
        1 := by
    refine ⟨u e, ?_⟩
    have h := ctl_deg_split u w e (u e)
    rw [h2, ite_eq_left (Or.inl rfl)] at h
    omega
  have hconn := ctl_conn u w hl conn h2
  have hPT (e : Fin (t + 1)) := h_path_tail v t ht (fun j => u (e.succAbove j))
    (fun j => w (e.succAbove j)) root (fun j => hl _) (hconn e) (hleaf e) a hd hd' γ (P + γ) hγ
    (by linarith) δ M c₀ K K' hc₀ hc₁
  choose C1 hC1 L1 hL1 using hPT
  obtain ⟨p, hp⟩ := exists_nat_ge ((P + ((t : ℝ) + 1) + 6 * v * γ) / γ)
  have hp' : P + ((t : ℝ) + 1) + 6 * v * γ ≤ p * γ := (div_le_iff₀ hγ).1 hp
  obtain ⟨W, hW, B, hB, cg, hcg, L2, hA⟩ := ctl_analytic h_stopped_normalized_volume_moments hγ
    p 9 (by norm_num) δ M c₀ K K' hc₀ hc₁
  have hD : 0 ≤ W * B ^ v / cg ^ (t + 1) := by
    have : (0 : ℝ) ≤ B := by linarith
    positivity
  refine ⟨∑ e, C1 e + ((t + 1 : ℕ) : ℝ) * (W * B ^ v / cg ^ (t + 1)), ?_, L2 + ∑ e, L1 e,
    fun L hL T hT β hβ hs1 hs2 => ?_⟩
  · have : 0 < ∑ e, C1 e := Finset.sum_pos (fun e _ => hC1 e) Finset.univ_nonempty
    positivity
  intro graph lam Gχ Z bad event degree odd hbip _
  obtain ⟨hL1', hg, hg1, hl0, hl1, hx2, hglo, hvB, hpair⟩ := hA L (by omega) T hT β hβ hs1 hs2
  have hLe (e : Fin (t + 1)) : L ≥ L1 e :=
    (Finset.single_le_sum (f := L1) (fun _ _ => Nat.zero_le _) (Finset.mem_univ e)).trans
      (by omega)
  have ha (j : Fin v) : a j ≤ 4 :=
    (Finset.single_le_sum (f := a) (fun _ _ => Nat.zero_le _) (Finset.mem_univ j)).trans hd'
  refine ctl_cycle_step hL1' hβ hl0 hD ht u w odd root a
    (fun A => ∃ i, lam ^ (-γ) < Z (A i))
    (fun A => ∃ i, lam ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i)))
    bad _ _ _ hconn C1 (fun e => hL1 e L (hLe e) T hT β hβ hs1 hs2 odd (fun j => hbip _) (hdp e))
    (fun A => Iff.rfl) (fun e A => Iff.rfl) (fun e => ?_)
  · have hps := h_pair_sum L hL1' β hβ v t (fun j => u (e.succAbove j))
      (fun j => w (e.succAbove j)) root (fun j => hl _) (hconn e) a γ odd (fun j => hbip _)
      (hdp e) (hleaf e) ⟨0, ht⟩ (ctlH (ENNReal.ofReal (flowG L β * chiReal L β))
        (ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-γ)))) (ctlH_mono _ _)
    rw [← ctl_sum_law]
    refine le_trans hps ?_
    exact ctl_pair_step hL1' hβ hl0 hl1 hx2 hcg hglo hvB hB hW hpair hp' _ _
      (by beta_reduce; have := hdp e (u (e.succAbove ⟨0, ht⟩)); have := ha (u (e.succAbove ⟨0, ht⟩)); omega)
      (by beta_reduce; have := hdp e (w (e.succAbove ⟨0, ht⟩)); have := ha (w (e.succAbove ⟨0, ht⟩)); omega)
      _ (fun j => by beta_reduce; have := hdp e j; have := ha j; omega) _ (by
        simp only [exposureUnit, cycleUnitT, Bool.false_eq_true, ite_false]
        have hb' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
        have hz : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hb')
        have hχ := chiReal_pos hb'
        positivity)

end Aux5Split
end Z6
