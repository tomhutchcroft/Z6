module

public import Mathlib
public import Z6.Proofs.DecoratedCycleFourMarkCapAndTailAux3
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

public import Z6.Defs.Sec3
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding

/-!
# Four-mark reduction (wide tolerance range)

Conditional form of the statement, with the four inputs as hypotheses.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
open Auxiliary1457
private theorem min_pos {ι : Type} [Finite ι] (u : ι → ℝ) (hu : ∀ i, 0 < u i) :
    ∃ v > (0 : ℝ), ∀ i, v ≤ u i := by
  have h : ∀ᶠ v in 𝓝[>] (0 : ℝ), ∀ i, v ≤ u i :=
    eventually_all.mpr fun i => nhdsWithin_le_nhds (ge_mem_nhds (hu i))
  have hp : ∀ᶠ v in 𝓝[>] (0 : ℝ), 0 < v := self_mem_nhdsWithin
  exact (hp.and h).exists

theorem decorated_cycle_four_mark_cap_and_tail_of_inputs
    (h_two_seeded_cycle_switching : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ₀ : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (r : ℕ) (inst : NeZero r) (hr : 2 ≤ r) (i : Fin r) (hi : i ≠ 0)
    (g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
      (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞)
    (hg : ∀ A H v w x y, Measurable (fun ω => g ω A H v w x y)),
    ∀ k a : Fin r, a ≤ k → k < i →
    let Site := Fin 6 → ℤ
    let last := Fin.rev (0 : Fin r)
    let cycle :=
      (∫⁻ ω, ∑' q : {q : Fin r → Set Site //
          (∀ j, q j ∈ clusters ω) ∧ Function.Injective q},
        let A := ⋃ j : {j : Fin r // j ≤ k}, q.val j.val
        let H := ⋃ j : {j : Fin r // k < j}, q.val j.val
        if 0 ∈ A then
          (∑' (v : q.val a) (w : q.val i)
              (u : (j : Fin r) → q.val j) (z : (j : Fin r) → q.val (finRotate r j)),
            let opened (e : Bond) :=
              if ∃ j, j ≠ k ∧ j ≠ last ∧ e.val = s((u j).val, (z j).val) then true else ω e
            let x (j : Fin 2) : Site := if j = 0 then u k else z last
            let y (j : Fin 2) : Site := if j = 0 then z k else u last
            (∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) *
              g opened A H v w x y) / (A.encard : ℝ≥0∞)
        else 0 ∂percolationMeasure L β) / ENNReal.ofReal (cycleUnitU L β r)
    let contacts := fun
        (f : (Bond → Bool) → Set Site → Set Site →
          Site → Site → (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A},
          ∑' (v : A) (w : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
            (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
              f ω A H v w (fun j => x j) (fun j => y j)) /
        ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
    let nχ := flowG L β * chiReal L β /
      (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
    let count (ω : Bond → Bool) (p q m : Site) :=
      ((pivotalBonds ω p q) ∩ pivotalBonds ω p m).ncard
    cycle = (ENNReal.ofReal (flowLambda L β))⁻¹ * contacts (fun ω A H v w x y =>
      ENNReal.ofReal (nχ ^ (r - 2))⁻¹ *
        ((count ω (x 1) (x 0) v).choose a.val : ℝ≥0∞) *
        ((count ω (x 0) (x 1) v).choose (k.val - a.val) : ℝ≥0∞) *
        ((count ω (y 0) (y 1) w).choose (i.val - k.val - 1) : ℝ≥0∞) *
        ((count ω (y 1) (y 0) w).choose (r - i.val - 1) : ℝ≥0∞) *
        g ω A H v w x y))
    (h_resolved_two_contact_mass_and_marginal : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let contacts := fun
                (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
                  (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
                  ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                    (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) *
                      f ω A C v w (fun j => x j) (fun j => y j)) /
                ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        let pair := fun (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C * f A C) /
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
        let mass := contacts (fun _ _ _ _ _ _ _ => 1)
        mass = lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ∧
          mass ≤ ENNReal.ofReal (6 * flowLambda L β) ∧
          ∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞,
            contacts (fun _ A C _ _ _ _ => f A C) = pair (fun A C =>
              mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) * f A C))
    (h_joining_pair_moments_and_power_tails : ∀ (q : ℝ) (hq : 0 ≤ q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let single (F : ℝ≥0∞ → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) *
                ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                  ENNReal.ofReal (interaction L (x.1 - u.1)) *
                    ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
              ENNReal.ofReal (G * χ ^ 2)
        pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal Cq ∧
        pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq ∧
        single (fun n => n ^ q) ≤ ENNReal.ofReal (Cq / G) ∧
        (0 < q → ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)),
          (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
            Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
            (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pair (fun A B => F (Z A) (Z B) (Y A B))) →
          (∀ (i : Fin k) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
            (∫⁻ p, F (p.2.2.2 i) ∂μ) = single F) →
          let Ξ (p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)) :=
            1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
          (∫⁻ p in {p | ENNReal.ofReal (d ^ (-ν)) < Ξ p},
            Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)))
(h_cluster_graph_truncation_bounds : ∀ (v s : ℕ) (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v) (loopless : ∀ j, u j ≠ w j)
    (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (hd' : (∑ i, a i) ≤ 4) (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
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
        let onCycle := fun j => Relation.ReflTransGen
          (fun a b => ∃ k, k ≠ j ∧ ((u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a))) (u j) (w j)
        let full := exposureG L β (graph (fun _ => false)) root a
          (withCutoff L β (graph (fun _ => false)) a γ fun _ _ _ _ => 1)
        let rawG := exposureSum L β (graph (fun _ => false)) root
          (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
          (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        let rawJo := fun odd => exposureSum L β (graph odd) root
          (fun ω A => (∀ i ∈ (graph odd).parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            Set.InjOn A ((graph odd).parityClass true : Set (Fin v)) ∧
            ∀ i ∈ (graph odd).parityClass false,
              (A i : Set (Fin 6 → ℤ)) ∈ clustersOff ((graph odd).oddUnion A) (ω (some i)))
          (fun ω A i => if odd i then ω none else closeAt ((graph odd).oddUnion A) (ω (some i))) a
          (fun _ _ _ _ => 1)
        rawG < ⊤ ∧
        exposureG L β (graph (fun _ => false)) root a (event (fun _ => false)) ≤ C * lam ^ P ∧
        (∀ odd, (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) →
          rawJo odd < ⊤ ∧ exposureJo L β (graph odd) root a (event odd) ≤ C * lam ^ P) ∧
        ((∃ j, onCycle j) → full ≤ C * lam ^ (1 - 30 * s * γ)) ∧
        ((∀ j, onCycle j) → v + 1 ≤ s → full ≤ C * lam ^ (1 + 1 / 2000 - 30 * s * γ)))
    (r : ℕ) [NeZero r] (hr : 2 ≤ r) (heven : Even r) (ν P : ℝ) (hν : 0 < ν) (γ : ℝ) (hγ : 0 < γ)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        let G := flowG L β
        let χ := chiReal L β
        let Z := fun A : Set (Fin 6 → ℤ) => normalizedVolume L β A
        let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / aβ
        let twoContact := fun (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
            (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) =>
          (rootBracket L β fun ω A =>
            ∑' B : {B : clusters ω // (B : Set (Fin 6 → ℤ)) ≠ A},
              (A.encard : ℝ≥0∞) *
              ∑' v : (B : Set (Fin 6 → ℤ)),
                ∑' x : A, ∑' y : (B : Set (Fin 6 → ℤ)),
                  ∑' x' : A, ∑' y' : (B : Set (Fin 6 → ℤ)),
                    ENNReal.ofReal (interaction L ((y : Fin 6 → ℤ) - x)) *
                    ENNReal.ofReal (interaction L ((y' : Fin 6 → ℤ) - x')) * F ω A B y y' v) /
            ENNReal.ofReal (G ^ 2 * χ ^ 3)
        let poly := fun (ω : Bond → Bool) (y y' v : Fin 6 → ℤ) =>
          (1 + ((pivotalDist ω y v + pivotalDist ω y' v : ℕ) : ℝ) / nχ) ^ (r - 2)
        let tail (d : ℕ) := twoContact (fun ω A B y y' v =>
            if lam ^ (-ν) < Z A then
              ENNReal.ofReal (poly ω y y' v * Z A ^ (d - 1) * Z B ^ (3 - d))
            else 0)
        (∀ (d : ℕ), 1 ≤ d → d ≤ 2 →
          tail d < ⊤ ∧ lam⁻¹ * (tail d).toReal ≤ C * lam ^ P) ∧
        ∀ (k : ℕ) (hk : r = 2 * k),
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
          ∀ (a : Fin g.n → ℕ) (j : Fin g.n),
            (∑ i, a i) = 3 → (∀ i, a i ≤ 2) → a j < 2 →
          ∀ F : LabelledTest g a,
            (∀ η A ℓ v, F η A ℓ v ≤ 1) →
          let capped : LabelledTest g a := fun η A ℓ v =>
            if Z (A j) ≤ lam ^ (-ν) then ENNReal.ofReal (Z (A j)) * F η A ℓ v else 0
          let large : LabelledTest g a := fun η A ℓ v =>
            if lam ^ (-ν) < Z (A j) then ENNReal.ofReal (Z (A j)) * F η A ℓ v else 0
          exposureG L β g root a capped ≤ lam ^ (-ν) * exposureG L β g root a F ∧
          exposureJo L β g root a capped ≤ lam ^ (-ν) * exposureJo L β g root a F ∧
          exposureG L β g root a large ≤ C * lam⁻¹ * (tail (a j + 1)).toReal ∧
          exposureJo L β g root a (withCutoff L β g a γ large) ≤ C * lam ^ P ∧
          ∀ (πe : Finpartition (g.parityClass false)) (πo : Finpartition (g.parityClass true)),
            partitionIdentifies πe ∨ partitionIdentifies πo →
          let testedIdentification (test : LabelledTest g a) :=
            (exposureSum L β g root
              (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
                ∀ i j, A i = A j ↔
                  (i = j ∨ (∃ p ∈ πe.parts, i ∈ p ∧ j ∈ p) ∨
                    ∃ p ∈ πo.parts, i ∈ p ∧ j ∈ p))
              (fun ω _ _ => ω none) a (withCutoff L β g a γ test)).toReal /
              exposureUnit L β g a
          testedIdentification capped ≤ lam ^ (-ν) * testedIdentification F ∧
          testedIdentification large ≤ C * lam ^ P := by
  have _ := h_resolved_two_contact_mass_and_marginal
  have _ := h_joining_pair_moments_and_power_tails
  let Q := max (P + 1) 1
  have hQ : 0 < Q := one_pos.trans_le (le_max_right _ _)
  have h_est := unrestricted_two_contact_tail r hr ν Q hν hQ δ M c₀ K K' hc₀ hc₀1
  obtain ⟨m, hrm⟩ := heven
  rw [← two_mul] at hrm
  have hmr := hrm
  let gf := ContactGraph.cycle m
  let I := {b : Fin gf.n → Fin 5 // (∑ i, (b i).val) = 4}
  let _ : Fintype I := Fintype.ofFinite I
  let marks (b : I) : Fin gf.n → ℕ := fun i => (b.val i).val
  let rt : Fin gf.n := ⟨0, by change 0 < 2 * m; omega⟩
  obtain ⟨n, hn⟩ := exists_nat_ge ((Q + (4 + 2 * (2 * m : ℕ)) * γ + (2 * m : ℕ)) / ν)
  have hn' := (div_le_iff₀ hν).mp hn
  obtain ⟨Cv, hCv, Lv, hv⟩ := stoppedVolumeData (n+1) δ M c₀ K K' hc₀ hc₀1
  obtain ⟨cg, hcg, _, _, _, _, _, _, Lg, hg⟩ :=
    stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀1
  let Ldata := max (max Lv Lg) (max 1 ⌈c₀⁻¹⌉₊)
  have data (L : ℕ) (hL : Ldata ≤ L) (T : ℝ) (hist : EntryHistory L δ M c₀ K K' T)
      (β : ℝ≥0) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
      (hs : entryS0 L ≤ flowTime L β) (ht : flowTime L β ≤ T) :
      1 ≤ L ∧ 0 < flowLambda L β ∧ flowLambda L β ≤ 1 ∧ 0 < flowG L β ∧
        cg * flowLambda L β ≤ flowG L β ∧
        volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) ≤ ENNReal.ofReal Cv := by
    obtain ⟨⟨hLv, hLg⟩, hL₁, hLc⟩ := by simpa only [Ldata, max_le_iff] using hL
    obtain ⟨hl, hl₁⟩ := Auxiliary242.lambda_le_one hL₁ hLc hist hβ hs ht
    have hs' : entryS0 L / 2 ≤ flowTime L β := by linarith [Auxiliary269.one_le_entryS0 hL₁]
    have hglo : cg * flowLambda L β ≤ flowG L β :=
      (mul_le_mul_of_nonneg_left (by simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_ge hl hl₁ (by norm_num : (0.287 : ℝ) ≤ 1)) hcg.le).trans
        ((hg L hLg T hist).2.2 β hβ hs' ht).2.2.2.1
    refine ⟨hL₁, hl, hl₁, (Auxiliary1033.scales hL₁ hβ).1, hglo, ?_⟩
    obtain ⟨_, h₁, h₂⟩ := hv L hLv T hist β hβ hs ht (n+1) (by omega) le_rfl
    rw [show n = n + 1 - 1 by omega, h₂]
    exact ENNReal.ofReal_le_ofReal h₁
  let Part := Finpartition (gf.parityClass false) × Finpartition (gf.parityClass true)
  let H := I × Part
  let _ : Fintype H := Fintype.ofFinite H
  let q (h : H) := Auxiliary167.qmap h.2.1 h.2.2
  let qg (h : H) := Auxiliary167.quotGraph gf (q h)
  let qm (h : H) := Auxiliary167.marks gf (q h) (marks h.1)
  have oddLoop (i : Fin (2 * m)) : i ≠ finRotate _ i :=
    fun h => Auxiliary1033.cycle_bipartite m i (congrArg gf.odd h)
  have oddSum (b : I) : ∑ i, marks b i = 4 := b.property
  have oddApp := fun b : I => h_cluster_graph_truncation_bounds (2 * m) (2 * m) (by omega)
    id (finRotate _) rt oddLoop (Auxiliary164.conn_of_hg gf (.inl ⟨m, rfl⟩)) (marks b)
    ((by decide : 2 ≤ 4).trans (oddSum b).ge) (oddSum b).le γ Q hγ hQ Cb CopAbs δ M c₀ K K' hδ
    hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  choose τo hτo hoT using oddApp
  have idLoop (h : H) (i : Fin (2 * m)) : q h i ≠ q h (finRotate _ i) :=
    fun hn => Auxiliary1033.cycle_bipartite m i
      (Auxiliary167.rel_odd h.2.1 h.2.2 ((Auxiliary167.qmap_eq_iff h.2.1 h.2.2 _ _).mp hn))
  have idConn (h : H) := Auxiliary167.connected_cycle (show 0 < 2 * m by omega) (q h) (q h ∘ finRotate _)
    (q h) (fun _ => rfl) (fun _ => rfl) (Auxiliary167.qmap_surj h.2.1 h.2.2)
  have idSum (h : H) : ∑ i, qm h i = 4 :=
    (Finset.sum_fiberwise Finset.univ (q h) (marks h.1)).trans h.1.property
  have idApp := fun h : H => h_cluster_graph_truncation_bounds (qg h).n (2 * m)
    (show 0 < 2 * m by omega) (q h) (q h ∘ finRotate _) (q h rt) (idLoop h) (idConn h) (qm h)
    ((by decide : 2 ≤ 4).trans (idSum h).ge) (idSum h).le γ Q hγ hQ Cb CopAbs δ M c₀ K K' hδ
    hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  choose τi hτi hiT using idApp
  obtain ⟨τ₁, hτ₁, hτ₁'⟩ := min_pos τo hτo
  obtain ⟨τ₂, hτ₂, hτ₂'⟩ := min_pos τi hτi
  refine ⟨min τ₁ τ₂, lt_min hτ₁ hτ₂, ?_⟩
  intro τe hτe hτeτ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  let Std (L : ℕ) (T : ℝ) : Prop := EntryStanding L δ M c₀ K K' T Cb CopAbs Klook profileOrder Cop
    Cprofile Cmark Cform CI Cweak τe Re ae rowLoss rowDecay rowWindow rowPower rowWidth
    rowContactOrder rowMomentOrder rowTailOrder rowRadius rowThreshold rowCut rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  have odd_each (b : I) : ∃ D > (0 : ℝ), ∃ R : ℕ, ∀ L ≥ R, ∀ T : ℝ,
      Std L T → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ t : Fin gf.n,
      exposureJo L β gf rt (marks b) (withCutoff L β gf (marks b) γ fun _ A _ _ =>
        if flowLambda L β ^ (-ν) < normalizedVolume L β (A t) then 1 else 0) ≤
        D * flowLambda L β ^ P := by
    have hm : 0 < m := by omega
    have hmks : ∑ i, marks b i = 4 := b.property
    obtain ⟨D, hD, R, hR⟩ := hoT b τe hτe (hτeτ.trans ((min_le_left _ _).trans (hτ₁' b)))
      Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
    let D' := Cv / cg ^ (2*m-1)
    refine ⟨D+D', by unfold D'; positivity, max R Ldata, ?_⟩
    intro L hL T hist β hβ hs ht t
    let lam := flowLambda L β
    have hR' := (le_max_left _ _).trans hL
    obtain ⟨hL₁, hl, hl₁, hG, hglo, hvol⟩ := data L ((le_max_right _ _).trans hL) T hist.1 β hβ hs ht
    have hfin := Auxiliary164.jo_finite hβ gf (.inl ⟨m,rfl⟩) rt (marks b) _ (fun _ _ _ _ => le_rfl)
    have hsplit := volume_split hβ rt t (marks b) γ ν (Auxiliary164.joLaw gf) (Auxiliary164.joEta gf)
      Auxiliary457.meas_jo hfin
    refine hsplit.trans ?_
    rw [add_mul]
    apply add_le_add
    · change Auxiliary1033.J L β γ gf rt (marks b) (Auxiliary1033.badTest L β gf γ) ≤ D * lam ^ P
      rw [Auxiliary1033.cycle_tail gf rfl rt (marks b)]
      have hbound := ((hR L hR' T hist β hβ hs ht).2.2.1 gf.odd
        (Auxiliary1033.cycle_bipartite m) (Auxiliary1033.cycle_degree m)).2
      change Auxiliary1033.J L β γ (Auxiliary1033.flat gf) rt (marks b) _ ≤ D * lam ^ Q at hbound
      refine (div_le_div_of_nonneg_right hbound hl.le).trans ?_
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hl, ← sub_eq_add_neg]
      exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hl hl₁ (by
        unfold Q; linarith [le_max_left (P + 1) 1])) hD.le
    · refine (odd_good_volume_tail hL₁ hβ m hm (marks b) hmks t ν γ hν hγ n hCv hG hl hl₁ hvol).trans ?_
      refine absorb_volume hl hl₁ hG hcg hglo hCv.le ?_
      have hQp := le_max_left (P+1) 1
      have hnat : ((2 * m - 1 : ℕ) : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast Nat.sub_le _ _
      have hR : (8 : ℝ) ≤ 4 + 2 * ((2 * m : ℕ) : ℝ) := by
        have hm' : (2 : ℝ) ≤ ((2*m : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2*m by omega)
        linarith
      nlinarith [mul_le_mul_of_nonneg_right hR hγ.le]
  obtain ⟨Co, _, Lo, hOdd⟩ := Auxiliary457.collect odd_each
  have each_id (h : H) : ∃ D > (0 : ℝ), ∃ U : ℕ, ∀ L ≥ U, ∀ T : ℝ,
      Std L T → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T → ∀ t : Fin (qg h).n,
      exposureG L β (qg h) (q h rt) (qm h)
        (withCutoff L β (qg h) (qm h) γ (fun _ A _ _ =>
          if flowLambda L β ^ (-ν) < normalizedVolume L β (A t) then 1 else 0)) ≤
        D * flowLambda L β ^ Q := by
    have hm : 0 < 2 * m := by omega
    have hloop := idLoop h
    have hconn := idConn h
    have hsum := idSum h
    obtain ⟨D, hD, U, hU⟩ := hiT h τe hτe (hτeτ.trans ((min_le_right _ _).trans (hτ₂' h)))
      Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
    let D' := Cv / cg ^ (2 * m)
    refine ⟨D+D', by unfold D'; positivity, max U Ldata, ?_⟩
    intro L hL T hist β hβ hs ht t
    have hU' := (le_max_left _ _).trans hL
    obtain ⟨hL₁, hl, hl₁, hG, hglo, hvol⟩ := data L ((le_max_right _ _).trans hL) T hist.1 β hβ hs ht
    have hG₁ := Auxiliary103.flowG_le_one hL₁ hβ hG (moment_generator hL₁ hβ).2.1
    have hTrunc := hU L hU' T hist β hβ hs ht
    have hsplit := volume_split (g := qg h) hβ (q h rt) t (qm h) γ ν
      (fun ω A => (∀ i, (A i : Shape) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) (Auxiliary457.meas_common Function.Injective) hTrunc.1
    refine hsplit.trans ?_
    rw [add_mul]
    apply add_le_add hTrunc.2.1
    refine (graph_good_volume_tail hL₁ hβ (q h) (q h ∘ finRotate _) (q h rt) t (qm h)
      hsum hloop hconn γ ν hγ hν n hCv hG hG₁ hl hl₁ hvol).trans ?_
    refine absorb_volume (s := 2*m) hl hl₁ hG hcg hglo hCv.le ?_
    change Q + ((2*m : ℕ) : ℝ) ≤ (4 + 2 * ((2*m : ℕ) : ℝ)) * (-γ) + ν * n
    linarith only [hn']
  obtain ⟨Ci, _, Li, hId⟩ := Auxiliary457.collect each_id
  obtain ⟨B, hB, N, hN⟩ := h_est
  let C := max (max B (max Co Ci)) 1
  have hC1 : 1 ≤ C := le_max_right _ _
  have hCB : B ≤ C := (le_max_left _ _).trans (le_max_left _ _)
  have hCO : Co ≤ C := (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  have hCI : Ci ≤ C := (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_left _ _))
  refine ⟨C, one_pos.trans_le hC1, max (max N (max Lo Li)) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T hist β hβ hstart hstop lam G χ Z aβ nχ twoContact poly tail
  obtain ⟨⟨hN₁, hLo, hLi⟩, hL₁, hLc⟩ := by simpa only [max_le_iff] using hL
  obtain ⟨hlam, hlam₁⟩ := Auxiliary242.lambda_le_one hL₁ hLc hist.1 hβ hstart hstop
  have hexp : lam ^ (Q - 1) ≤ lam ^ P :=
    Real.rpow_le_rpow_of_exponent_ge hlam hlam₁ (by unfold Q; linarith [le_max_left (P + 1) 1])
  have ht (d : ℕ) (hd₁ : 1 ≤ d) (hd₂ : d ≤ 2) :
      tail d < ⊤ ∧ lam⁻¹ * (tail d).toReal ≤ C * lam ^ P := by
    have h : tail d ≤ ENNReal.ofReal (B * lam ^ Q) := by
      have hm : 3 - d = 2 - (d - 1) := by omega
      have hE : tail d = Auxiliary366.contactBracket L β (tailTest L β r (lam ^ (-ν)) (d - 1)) := by
        simp only [tail, twoContact, poly, nχ, aβ, G, χ, Z, hm]
        rfl
      rw [hE]
      exact hN L hN₁ T hist.1 β hβ hstart hstop (d - 1) (by omega)
    have hf : tail d < ⊤ := h.trans_lt ENNReal.ofReal_lt_top
    refine ⟨hf, ?_⟩
    have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
    rw [ENNReal.toReal_ofReal (by positivity : 0 ≤ B * lam ^ Q)] at hreal
    refine (mul_le_mul_of_nonneg_left hreal (inv_nonneg.mpr hlam.le)).trans ?_
    rw [mul_left_comm, ← Real.rpow_neg_one, ← Real.rpow_add hlam, add_comm (-1), ← sub_eq_add_neg]
    exact mul_le_mul hCB hexp (Real.rpow_nonneg hlam.le _) (one_pos.trans_le hC1).le
  refine ⟨ht, ?_⟩
  intro k hk
  have heq : k = m := by omega
  subst k
  intro g root a j ha ha₂ hj F hF capped large
  have hsub : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hbeta : 0 < (β : ℝ) := by
    have h := Auxiliary269.lambda_le_of_stopped hL₁ hist.1 hβ hstart hstop
    linarith only [h.1]
  have hl : 0 < lam := flowLambda_pos hL₁ hbeta hsub
  have hc : 0 ≤ lam ^ (-ν) := Real.rpow_nonneg hl.le _
  have hu := Auxiliary164.exposureUnit_nonneg hβ g a
  let b : I := ⟨fun i => ⟨insertMark a j i, by
      have h := ha₂ i
      unfold insertMark
      split <;> omega⟩, by simpa [ha] using sum_insertMark a j⟩
  let f (A : Fin g.n → Finset Site) := cutoffWeight L β g γ A *
    if lam ^ (-ν) < Z (A j) then 1 else 0
  have hf (A) : f A ≤ 1 := mul_le_one' (Auxiliary164.cutoffWeight_le_one L β g γ A)
    (by split <;> simp)
  have hle (e A l v) : withCutoff L β g a γ large e A l v ≤
      ENNReal.ofReal (Z (A j)) * f A := by
    change cutoffWeight L β g γ A * large e A l v ≤ _
    unfold large f
    split_ifs <;> simp only [mul_one, mul_zero, zero_le]
    rw [mul_comm (ENNReal.ofReal (Z (A j))) (cutoffWeight L β g γ A)]
    exact mul_le_mul_right (mul_le_of_le_one_right' (hF e A l v)) _
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact exposure_cap _ _ hc hu
      (common_finite hβ g rfl root a Function.Injective F hF) (cap_point F j _)
  · exact exposure_cap _ _ hc hu
      (Auxiliary164.jo_finite hβ g (.inl ⟨m, rfl⟩) root a F hF) (cap_point F j _)
  · subst r
    have : NeZero (2 * m) := ⟨by omega⟩
    change Fin (2 * m) at j root
    change Fin (2 * m) → ℕ at a
    have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hsub)
    have hχ : 0 < χ := chiReal_pos hsub
    have hG : 0 < G := (Auxiliary1033.scales hL₁ hβ).1
    have haβ : 0 < aβ := div_pos (entryJ_pos hL₁)
      (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos hbeta (entryJ_pos hL₁))))
    have hn : 0 < clockScale L β := div_pos (mul_pos hG hχ) haβ
    let b (i : Fin (2 * m)) := a (i + j)
    have hb₀ : b 0 = a j := by simp [b]
    have hb : ∑ i, b i = 3 := (Equiv.sum_comp (Equiv.addRight j) a).trans ha
    obtain ⟨i, hi, hbi⟩ : ∃ i, i ≠ 0 ∧ 0 < b i := by
      by_contra! hh
      have ht : ∑ i, b i = b 0 := Finset.sum_eq_single 0
        (fun i _ hi => Nat.eq_zero_of_le_zero (hh i hi)) (by simp)
      omega
    let c := lam ^ (-ν)
    have hraw := raw_collapse b hb (by omega) i hi hbi hζ c
    let φ : (Fin (2 * m) → Shape) → ℝ≥0∞ := fun q => largeVolume L β c (q j)
    have hh := cycle_rotated_mass (L := L) (β := β) root j a (largeVolume L β c)
      (largeVolume_translate L β c)
    let raw := exposureSum L β g root
      (fun ω A => (∀ i, (A i : Shape) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a large
    have hmono : raw ≤ exposureSum L β g root
      (fun ω A => (∀ i, (A i : Shape) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a (fun _ A _ _ => φ (fun i => A i)) := by
      apply Auxiliary164.exposure_mono
      intro e A l v
      simp only [large, φ, c, Z, largeVolume]
      split_ifs
      · exact mul_le_of_le_one_right' (hF e A l v)
      · exact le_rfl
    have hsw := h_two_seeded_cycle_switching L hL₁ β (NNReal.coe_pos.mp hbeta) hβ
      (2 * m) inferInstance hr i hi (fun _ A H _ _ _ _ => collapsedVolume L β c (b 0) A H)
      (fun _ _ _ _ _ _ => measurable_const) 0 0 le_rfl (Fin.pos_iff_ne_zero.mpr hi)
    simp only [Fin.val_zero, Nat.sub_zero, Nat.choose_zero_right, Nat.cast_one, mul_one] at hsw
    have hbound : switchedCycleIntegral L β i c (b 0) / ENNReal.ofReal (cycleUnitU L β (2 * m)) ≤
        (ENNReal.ofReal lam)⁻¹ * tail (a j + 1) := by
      refine le_trans (le_of_eq hsw) (mul_le_mul_right ?_ _)
      have het : tail (a j + 1) = Auxiliary366.contactBracket L β (tailTest L β (2 * m) c (b 0)) := by
        simp only [tail, twoContact, poly, nχ, aβ, G, χ, c, Z, hb₀, Nat.add_sub_cancel, show 3 - (a j + 1) = 2 - a j by omega]
        rfl
      rw [het, Auxiliary366.contact_eq_arrows]
      apply ENNReal.div_le_div_right
      apply lintegral_mono
      intro ω
      apply ENNReal.div_le_div_right
      refine tsum_le_tsum fun H => tsum_le_tsum fun v => tsum_le_tsum fun w =>
        tsum_le_tsum fun x => tsum_le_tsum fun y => ?_
      exact mul_le_mul_right (switch_polynomial hr i hi hn hζ c (b 0) ω
        (cluster ω 0) H (y 0) (y 1) w) _
    have hunit : exposureUnit L β g a = cycleUnitU L β (2 * m) * zetaReal L β := by
      have hh' : (((∑ i : Fin (2 * m), a i : ℕ) : ℤ) - 2) = 1 := by
        have he : (∑ i : Fin (2 * m), a i) = 3 := ha
        rw [he]
        norm_num
      change cycleUnitU L β (2 * m) * zetaReal L β ^ (((∑ i : Fin (2 * m), a i : ℕ) : ℤ) - 2) = _
      rw [hh', zpow_one]
    have hle : raw / ENNReal.ofReal (exposureUnit L β g a) ≤
        (ENNReal.ofReal lam)⁻¹ * tail (a j + 1) := by
      have huU : 0 < cycleUnitU L β (2 * m) := by unfold cycleUnitU; positivity
      rw [hunit, mul_comm, ENNReal.ofReal_mul hζ.le, div_eq_mul_inv, ENNReal.mul_inv
        (Or.inr ENNReal.ofReal_ne_top) (Or.inr (ENNReal.ofReal_pos.mpr huU).ne'), ← mul_assoc,
        ← div_eq_mul_inv, ← div_eq_mul_inv]
      exact (ENNReal.div_le_div_right ((ENNReal.div_le_div_right (hmono.trans hh.le) _).trans hraw) _).trans hbound
    have htailfinite : tail (a j + 1) < ⊤ := (ht _ (by omega) (by omega)).1
    change raw.toReal / exposureUnit L β g a ≤ C * lam⁻¹ * (tail (a j + 1)).toReal
    have hreal : raw.toReal / exposureUnit L β g a ≤ lam⁻¹ * (tail (a j + 1)).toReal := by
      simpa only [max_eq_left hu] using normalized_comparison hl htailfinite hle
    exact hreal.trans (by
      rw [mul_assoc]
      exact le_mul_of_one_le_left (by positivity) hC1)
  ·
    have hz := zero_lt_one.trans_le (one_le_zetaReal hsub)
    refine (normalized_insert_le (Auxiliary164.joLaw g) (Auxiliary164.joEta g) a j hz hu
      (withCutoff L β g a γ large) f hle
      (Auxiliary164.jo_finite hβ g (.inl ⟨m, rfl⟩) root (insertMark a j) _ (fun _ A _ _ => hf A))).trans ?_
    obtain ⟨D, _, hD, R, hR, htail⟩ := hOdd b
    exact (htail L (hR.trans hLo) T hist β hβ hstart hstop j).trans
      (mul_le_mul_of_nonneg_right (hD.trans hCO) (Real.rpow_nonneg hl.le _))
  intro πe πo _ testedIdentification
  refine ⟨?_, ?_⟩
  · exact exposure_cap _ _ hc hu
      (common_finite hβ g rfl root a _ _ (Auxiliary164.withCutoff_le_one L β g a γ F hF))
      (cutoff_cap_point F j γ _)
  · let h : H := (b, πe, πo)
    let S (A : Fin g.n → Finset Site) := ∀ i j, A i = A j ↔ Auxiliary167.Rel πe πo i j
    let f' (A : Fin (qg h).n → Finset Site) := cutoffWeight L β (qg h) γ A *
      if lam ^ (-ν) < Z (A (q h j)) then 1 else 0
    have hz := zero_lt_one.trans_le (one_le_zetaReal hsub)
    have Hbound := normalized_insert_le
      (fun ω A => (∀ i, (A i : Shape) ∈ clusters (ω none)) ∧ S A)
      (fun ω _ _ => ω none) a j hz hu (withCutoff L β g a γ large) f hle
      (common_finite hβ g rfl root (insertMark a j) S _ (fun _ A _ _ => hf A))
    change (exposureSum L β g root (fun ω A =>
      (∀ i, (A i : Shape) ∈ clusters (ω none)) ∧ S A)
      (fun ω _ _ => ω none) a (withCutoff L β g a γ large)).toReal /
        exposureUnit L β g a ≤ C * lam ^ P
    refine Hbound.trans ?_
    have hs : ∀ i j, q h i = q h j ↔ Auxiliary167.Rel πe πo i j := Auxiliary167.qmap_eq_iff πe πo
    simp_rw [S, ← hs]
    rw [quotient_shape_raw (q h) (Auxiliary167.qmap_surj πe πo) root (insertMark a j) f f']
    · have hu' : exposureUnit L β g (insertMark a j) =
          exposureUnit L β (qg h) (qm h) * lam := by
        unfold exposureUnit
        have he : (∑ i : Fin (qg h).n, qm h i) = ∑ i : Fin g.n, insertMark a j i :=
          Finset.sum_fiberwise Finset.univ _ _
        have hs' := congrArg (fun d : ℕ => (d : ℤ) - 2) he
        change cycleUnitU L β (2 * m) * zetaReal L β ^
            (((∑ i : Fin g.n, insertMark a j i : ℕ) : ℤ) - 2) =
          cycleUnitT L β (2 * m) * zetaReal L β ^
            (((∑ i : Fin (qg h).n, qm h i : ℕ) : ℤ) - 2) * lam
        rw [hs']
        unfold cycleUnitU cycleUnitT
        dsimp only [lam]
        ring
      rw [hu', ← div_div]
      change exposureG L β (qg h) (q h root) (qm h) _ / lam ≤ _
      obtain ⟨D, _, hD, R, hR, htail⟩ := hId h
      refine (div_le_div_of_nonneg_right (htail L (hR.trans hLi) T hist β hβ hstart hstop (q h j))
        hl.le).trans ?_
      rw [div_eq_mul_inv, mul_assoc, ← Real.rpow_neg_one, ← Real.rpow_add hl, ← sub_eq_add_neg]
      exact mul_le_mul (hD.trans hCI) hexp (Real.rpow_nonneg hl.le _) (one_pos.trans_le hC1).le
    · intro A
      unfold f f'
      rw [quotient_cutoff (q h) (Auxiliary167.qmap_surj πe πo)]
      rfl

end Z6
