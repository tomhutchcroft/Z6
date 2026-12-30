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
import Z6.Proofs.OddFirstGraphExceptionalShapeBoundOfInputsAux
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
import Z6.Proofs.OddFirstPathSumBound
import Z6.Proofs.OddFirstPairSumBound
import Z6.Proofs.OddFirstPathIsoExists
import Z6.Proofs.OddFirstPathTail
import Z6.Proofs.OddFirstCycleTail

/-!
# Odd-first graph exceptional shape bound, conditional on three inputs

This file proves the merge-rate product conjunct and states the other two conjuncts separately, as
`PathSumBound` (conjunct 2) and `TailBound` (conjunct 1, split into `PathTail` and `CycleTail`).
These are proved in `OddFirstPathSumBound`, `OddFirstPathTail` and `OddFirstCycleTail`, and are
combined by `odd_first_graph_exceptional_shape_bound_of_gaps`.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2113

/-- The merge-rate product conjunct of the odd-first statement. -/
theorem mergeRate_prod_le {v s : ℕ} (u w : Fin s → Fin v) (L : ℕ) (x : ℝ≥0∞)
    (k : Fin s) (A : Fin v → Finset (Fin 6 → ℤ))
    (h : mergeRate L (A (u k)) (A (w k)) ≤ x) :
    (∏ j, mergeRate L (A (u j)) (A (w j))) ≤
      x * ∏ j ∈ Finset.univ.erase k, mergeRate L (A (u j)) (A (w j)) := by
  rw [← Finset.mul_prod_erase Finset.univ (fun j => mergeRate L (A (u j)) (A (w j)))
    (Finset.mem_univ k)]
  gcongr

/-- Conjunct 2 of the statement, which needs no inputs: the odd-first path sum with one exceptional
position retained exactly and every other position dominated by an independent full-space cluster
with the cutoff. Proved in `Z6.Proofs.OddFirstPathSumBound`. -/
def PathSumBound : Prop :=
  ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), (β : ℝ≥0∞) < criticalIntensity L →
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
            ∏ j ∈ Finset.univ.erase i, moment j (fun A => if lam ^ γ ≤ Z A then 1 else 0)

/-- Conjunct 1 of the statement: the odd-first mass of the exceptional event on paths and even
cycles (degree at most two), for the graphs satisfying `Q`. -/
def TailBoundOn (Q : (v s : ℕ) → (Fin s → Fin v) → (Fin s → Fin v) → Prop) : Prop :=
  ∀ (v s : ℕ), 0 < s → ∀ (u w : Fin s → Fin v) (root : Fin v), (∀ j, u j ≠ w j) →
    (∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j) → Q v s u w →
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
          exposureJo L β (graph odd) root a (event odd) ≤ C * lam ^ P

/-- Conjunct 1 of the statement: `TailBoundOn` for every graph. -/
def TailBound : Prop := TailBoundOn fun _ _ _ _ => True

/-- The odd-first tails on paths (some position has degree one). Proved in
`Z6.Proofs.OddFirstPathTail` from the three inputs and `PathSumBound`. -/
def PathTail : Prop := TailBoundOn fun v _ u w =>
  ∃ i : Fin v, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1

/-- The odd-first tails on even cycles (no position has degree one). Proved in
`Z6.Proofs.OddFirstCycleTail`. -/
def CycleTail : Prop := TailBoundOn fun v _ u w =>
  ¬ ∃ i : Fin v, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1

/-- The tail bound splits into paths and cycles. -/
theorem tailBound_of_path_cycle (hp : PathTail) (hc : CycleTail) : TailBound := by
  intro v s hs u w root hl hc' _
  by_cases h : ∃ i : Fin v, (Finset.univ.filter fun j => u j = i ∨ w j = i).card = 1
  · exact hp v s hs u w root hl hc' h
  · exact hc v s hs u w root hl hc' h

set_option linter.unusedVariables false in
/-- The full statement from `PathSumBound` and `TailBound` (the third conjunct is
`mergeRate_prod_le`). -/
theorem odd_first_graph_exceptional_shape_bound_of_gaps (hpath : PathSumBound)
    (htail : TailBound) (v s : ℕ) (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v)
    (loopless : ∀ j, u j ≠ w j)
    (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (hd' : (∑ i, a i) ≤ 4)
    (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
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
          exposureJo L β (graph odd) root a (event odd) ≤ C * lam ^ P ∧
          ((∃ i, degree i = 1) →
            ∀ (i : Fin v) (g : Finset (Fin 6 → ℤ) → ℝ≥0∞),
              (∀ (z : Fin 6 → ℤ) A, g (A.image (· + z)) = g A) →
              let moment := fun (j : Fin v) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞) =>
                volumeBiased L β (finLift fun A => ENNReal.ofReal
                  (Z A ^ ((degree j + a j : ℕ) - (2 : ℤ))) * f A)
              exposureSum L β (graph odd) root
                (fun ω A => (∀ j ∈ (graph odd).parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
                  Set.InjOn A ((graph odd).parityClass true : Set (Fin v)) ∧
                  ∀ j ∈ (graph odd).parityClass false,
                    (A j : Set (Fin 6 → ℤ)) ∈ clustersOff ((graph odd).oddUnion A) (ω (some j)))
                (fun ω A j => if odd j then ω none else closeAt ((graph odd).oddUnion A) (ω (some j))) a
                (withCutoff L β (graph odd) a γ fun _ A _ _ => g (A i)) ≤
                  ENNReal.ofReal (exposureUnit L β (graph odd) a) *
                ENNReal.ofReal (flowG L β ^ (-(s : ℤ))) * moment i g *
                  ∏ j ∈ Finset.univ.erase i, moment j (fun A => if lam ^ γ ≤ Z A then 1 else 0)) ∧
          ((∀ i, degree i = 2) → ∀ (k : Fin s) (A : Fin v → Finset (Fin 6 → ℤ)),
            mergeRate L (A (u k)) (A (w k)) ≤ ENNReal.ofReal (Gχ * lam ^ (-γ)) →
            (∏ j, mergeRate L (A (u j)) (A (w j))) ≤ ENNReal.ofReal (Gχ * lam ^ (-γ)) *
              ∏ j ∈ Finset.univ.erase k, mergeRate L (A (u j)) (A (w j))) := by
  obtain ⟨C, hC, L₀, h⟩ := htail v s hs u w root loopless connected trivial a hd hd' γ P hγ hP
    δ M c₀ K K' hc₀ hc₁
  refine ⟨C, hC, max L₀ 1, fun L hL T hT β hβ h1 h2 => ?_⟩
  intro graph lam Gχ Z bad event degree odd hbip hdeg
  refine ⟨h L (le_of_max_le_left hL) T hT β hβ h1 h2 odd hbip hdeg, fun hleaf i g hg => ?_,
    fun _ k A hk => mergeRate_prod_le u w L _ k A hk⟩
  exact hpath L (le_of_max_le_right hL) β hβ v s u w root loopless connected a γ odd hbip hdeg
    hleaf i g hg

end Auxiliary2113

set_option linter.unusedVariables false in
/-- cyc:graph-truncation -/
theorem odd_first_graph_exceptional_shape_bound_of_inputs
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
    (v s : ℕ) (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v)
    (loopless : ∀ j, u j ≠ w j)
    (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (hd' : (∑ i, a i) ≤ 4)
    (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) :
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
          exposureJo L β (graph odd) root a (event odd) ≤ C * lam ^ P ∧
          ((∃ i, degree i = 1) →
            ∀ (i : Fin v) (g : Finset (Fin 6 → ℤ) → ℝ≥0∞),
              (∀ (z : Fin 6 → ℤ) A, g (A.image (· + z)) = g A) →
              let moment := fun (j : Fin v) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞) =>
                volumeBiased L β (finLift fun A => ENNReal.ofReal
                  (Z A ^ ((degree j + a j : ℕ) - (2 : ℤ))) * f A)
              exposureSum L β (graph odd) root
                (fun ω A => (∀ j ∈ (graph odd).parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
                  Set.InjOn A ((graph odd).parityClass true : Set (Fin v)) ∧
                  ∀ j ∈ (graph odd).parityClass false,
                    (A j : Set (Fin 6 → ℤ)) ∈ clustersOff ((graph odd).oddUnion A) (ω (some j)))
                (fun ω A j => if odd j then ω none else closeAt ((graph odd).oddUnion A) (ω (some j))) a
                (withCutoff L β (graph odd) a γ fun _ A _ _ => g (A i)) ≤
                  ENNReal.ofReal (exposureUnit L β (graph odd) a) *
                ENNReal.ofReal (flowG L β ^ (-(s : ℤ))) * moment i g *
                  ∏ j ∈ Finset.univ.erase i, moment j (fun A => if lam ^ γ ≤ Z A then 1 else 0)) ∧
          ((∀ i, degree i = 2) → ∀ (k : Fin s) (A : Fin v → Finset (Fin 6 → ℤ)),
            mergeRate L (A (u k)) (A (w k)) ≤ ENNReal.ofReal (Gχ * lam ^ (-γ)) →
            (∏ j, mergeRate L (A (u j)) (A (w j))) ≤ ENNReal.ofReal (Gχ * lam ^ (-γ)) *
              ∏ j ∈ Finset.univ.erase k, mergeRate L (A (u j)) (A (w j))) := by
  exact Z6.Auxiliary2113.odd_first_graph_exceptional_shape_bound_of_gaps Z6.Aux5Split.path_sum_bound
    (Z6.Auxiliary2113.tailBound_of_path_cycle (Z6.Aux5Split.path_tail h_genuine_graph_leaf_sums_and_truncation h_cutoff_cycle_positive_sandwich h_stopped_normalized_volume_moments Z6.Aux5Split.path_sum_bound Z6.Aux5Split.pair_sum_bound Z6.Aux5Split.path_iso_exists)
      (Z6.Aux5Split.cycle_tail h_genuine_graph_leaf_sums_and_truncation h_cutoff_cycle_positive_sandwich h_stopped_normalized_volume_moments Z6.Aux5Split.path_sum_bound Z6.Aux5Split.pair_sum_bound Z6.Aux5Split.path_iso_exists (Z6.Aux5Split.path_tail h_genuine_graph_leaf_sums_and_truncation h_cutoff_cycle_positive_sandwich h_stopped_normalized_volume_moments Z6.Aux5Split.path_sum_bound Z6.Aux5Split.pair_sum_bound Z6.Aux5Split.path_iso_exists)))
    v s hs u w root loopless connected a hd hd' γ P hγ hP δ M c₀ K K' hc₀ hc₁

end Z6
