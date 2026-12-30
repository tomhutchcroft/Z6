module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.External.Russo
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.DecoratedCycleGenuineClockSecondMoment
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux

/-!
# Geometric clock profiles on decorated cycles

The transfer estimate and the tested two-contact block estimate are combined through the
alternating marked trace. The small-parameter step uses monotonicity, so the second moment premise
is redundant here.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate

namespace Z6
open Auxiliary727

set_option linter.unusedVariables false in
theorem decorated_cycle_genuine_geometric_clock_profile_of_inputs_v2
    (h_decorated_cycle_geometric_clock_transfer : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        EntryStrictVariance Ce L →
        EntryPositiveLosses L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
          ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
            (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
            (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
            let n := clockScale L β
            let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
              pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
            let readTest := fun (b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
              (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
            let genuine := exposureG L β g root a
            let alternating := exposureIe L β g root a
            let clockProduct (z : Fin d → ℝ) (v : Fin d → ℕ) :=
              ∏ i, clockTest n (z i) (v i)
            ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc 0 (1 / 2)) →
            ∀ b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
              (∀ ℓ v, b ℓ v ≤ 1) →
              let F := readTest b (fun v => ENNReal.ofReal (clockProduct z v))
              |genuine F - alternating F| ≤ C * flowLambda L β ^ c)
    (h_clock_tested_two_contact_block_profile : ∀ (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ e > (0 : ℝ), ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      ∀ θ : UnitAddTorus (Fin 6),
        let lam := flowLambda L β
        torusFreqNorm θ * corrLength L β ≤ lam ^ (-(1 / 1000000 : ℝ)) →
        let ψ := F22.psiAtFrequency L β θ
        let u := normalizedMark L β θ
        ∀ z : ℝ, z ∈ Set.Ioc 0 (1 / 2) ∨ z ∈ Set.Icc 1 (lam ^ (-(1 / 10 : ℝ))) →
          let B := markedBlock L β (fun η _ x y => clockTest (clockScale L β) (z : ℂ)
            (pivotalDist η x y))
          let target : ℂ := (ψ ^ 2 * clockRadialKernel z ψ : ℝ)
          Integrable (fun ω =>
            let A := cluster ω 0
            ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (u A) * B u A) (percolationMeasure L β) ∧
          (z ∈ Set.Ioc 0 (1 / 2) → ‖clusterInner L β u (B u) - target‖ ≤
            C * lam ^ e / z ^ 2) ∧
          (z ∈ Set.Icc 1 (lam ^ (-(1 / 10 : ℝ))) →
            ‖clusterInner L β u (B u) - target‖ ≤ C * lam ^ e))
    (h_alternating_marked_trace_profiles : ∀ (m : ℕ) (_ : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let graph := ContactGraph.cycle m
        let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let half := fun i : Fin (2 * m) => (⟨i.val / 2, by omega⟩ : Fin m)
        let degrees := fun (a b : Fin m → ℕ) (i : Fin (2 * m)) =>
          if graph.odd i then b (half i) else a (half i)
        let ordinaryMass := fun a b (test : Fin m → ℕ → ℝ≥0) =>
          alternatingCycleMeasure L β m (degrees a b) (fun i n => test (half i) n)
        let mass := fun (fe fo : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (test : Fin m → ℕ → ℝ≥0) =>
          exposureSum L β graph root
            (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
              clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
              else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
            (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) (fun _ => 0)
            (fun η A ℓ _ => ∏ i, if graph.odd i then fo (half i) (A i) *
              (test (half i) (pivotalDist (η i) (ℓ ((finRotate (2 * m)).symm i)).2 (ℓ i).1) : ℝ≥0∞)
              else fe (half i) (A i)) / ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let θw := fun z : EuclideanSpace ℝ (Fin 6) =>
          (fun i => ((z i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle) :
            UnitAddTorus (Fin 6))
        let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
          normalizedMark L β θ A.val
        let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
          (fun η _ x y => (test (pivotalDist η x y) : ℂ))
        let me := fun θ test => clusterInner L β (normalizedMark L β θ)
          (tested test (normalizedMark L β θ))
        let integrand := fun θ test (ω : Bond → Bool) =>
          let A := cluster ω 0
          ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
            tested test (normalizedMark L β θ) A
        let volPoly := fun (k : ℕ) (x : ℝ) => if k = 0 then 1 else if k = 1 then x else x + 2 * x ^ 2
        let Ω₀ := flowLambda L β ^ (-0.000001 : ℝ)
        let moment := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ k)
        let err := fun (ε : ℝ) => C₀ * (ε + flowLambda L β ^ (0.000002 : ℝ))
        (∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
            0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
              ‖me θ (test j) -
                ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
            let model := fun z => profilePsi z ^ (2 * m) *
              (∏ j, volPoly (a j) (profilePsi z) * volPoly (b j) (profilePsi z)) *
              ∏ j ∈ J, profile j z
            let I := mass (fun j => moment (a j)) (fun j => moment (b j)) test
            (∀ j ∈ J, ∀ θ, Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧
            Integrable model omegaMeasure ∧ I < ⊤ ∧
            |ordinaryMass a b test - ∫ z, model z ∂omegaMeasure| ≤ err ε ∧
            ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), 0 < a l → (∀ A, f A ≤ moment (a l) A) →
              (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
              let pf := fun z => ∑' A, prob A * f A * ‖u (θw z) A‖ₑ ^ 2
              let dom := fun z => profilePsi z ^ (2 * m) * (pf z).toReal *
                (∏ j ∈ Finset.univ.erase l, volPoly (a j) (profilePsi z)) *
                (∏ j, volPoly (b j) (profilePsi z)) * ∏ j ∈ J, profile j z
              let If := mass (fun j => if j = l then f else moment (a j)) (fun j => moment (b j)) test
              IntegrableOn dom {z | ‖z‖ ≤ Ω₀} omegaMeasure ∧ If < ⊤ ∧
              |If.toReal - ∫ z in {z | ‖z‖ ≤ Ω₀}, dom z ∂omegaMeasure| ≤ err ε ∧
              ∀ z, ‖z‖ ≤ Ω₀ → pf z ≤ (2 * ∑' A, prob A * f A) / ENNReal.ofReal (profilePsi z)) ∧
        (1408 ≤ 2 * m → ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), (∀ A, f A ≤ 1) →
          (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
          let test := fun j => if j = l then f else fun _ => 1
          let bound := ENNReal.ofReal C₀ * ((∑' A, prob A * f A) + ENNReal.ofReal
            (flowLambda L β ^ (0.000002 : ℝ)))
          mass test (fun _ _ => 1) (fun _ _ => 1) ≤ bound ∧
            mass (fun _ _ => 1) test (fun _ _ => 1) ≤ bound))
    (_h_decorated_cycle_genuine_clock_second_moment : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        EntryStrictVariance Ce L →
        EntryPositiveLosses L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
          ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
            (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
            (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
            let n := clockScale L β
            let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
              pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
            let readTest := fun (b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
              (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
            let genuine := exposureG L β g root a
            let _alternating := exposureIe L β g root a
            let density (w : EuclideanSpace ℝ (Fin 6)) :=
              profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
            let π :=
              ((omegaMeasure.withDensity fun w => ENNReal.ofReal (density w)).prod
                (Measure.pi fun _ : Fin d => ProbabilityTheory.expMeasure 1)).map
                  (fun p : EuclideanSpace ℝ (Fin 6) × (Fin d → ℝ) =>
                    fun i => (profilePsi p.1 * p.2 i).toNNReal)
            let massG := exposureSum L β g root
              (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
              (fun ω _ _ => ω none) a
            ∀ i : Fin d,
              let s (v : Fin d → ℕ) := scaledClock n (v i)
              let first := readTest (fun _ _ => 1) (fun v => ENNReal.ofReal (s v))
              let second := readTest (fun _ _ => 1) (fun v => ENNReal.ofReal (s v ^ 2))
              let companion (w : EuclideanSpace ℝ (Fin 6)) := density w * profilePsi w ^ 2
              Integrable (fun v => (v i : ℝ) ^ 2) π ∧
              Integrable companion omegaMeasure ∧
              massG first < ⊤ ∧ massG second < ⊤ ∧
              (∫ v, (v i : ℝ) ^ 2 ∂π) = 2 * (∫ w, companion w ∂omegaMeasure) ∧
              genuine second ≤ 2 * (∫ w, companion w ∂omegaMeasure) +
                C * flowLambda L β ^ c + n⁻¹ * genuine first ∧
              genuine second ≤ (∫ v, (v i : ℝ) ^ 2 ∂π) + C * flowLambda L β ^ c)
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        EntryStrictVariance Ce L →
        EntryPositiveLosses L →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (k : ℕ) [NeZero k], 2700 ≤ 2 * k → 2 * k ≤ 3 * q + 6 →
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, Nat.mul_pos two_pos (NeZero.pos k)⟩
          ∀ (a : Fin g.n → ℕ) (ha : ∀ i, a i ≤ 2), 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          ∀ (d : ℕ) (pos : Fin d ↪ Fin g.n), d ≤ 3 →
            (∀ i, g.odd (pos i) = true ∧ a (pos i) = 0) →
            (∀ i e j, g.ends e = (pos i, j) ∨ g.ends e = (j, pos i) → a j = 0) →
            (∀ i j, i ≠ j → pos j ≠ finRotate (2 * k) (finRotate (2 * k) (pos i))) →
            let n := clockScale L β
            let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
              pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
            let readTest := fun (b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
              (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
            let genuine := exposureG L β g root a
            let alternating := exposureIe L β g root a
            let density (w : EuclideanSpace ℝ (Fin 6)) :=
              profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
            let clockProduct (z : Fin d → ℝ) (v : Fin d → ℕ) :=
              ∏ i, clockTest n (z i) (v i)
            ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc 0 (1 / 2)) →
              let model (w : EuclideanSpace ℝ (Fin 6)) :=
                density w * ∏ i, clockRadialKernel (z i) (profilePsi w)
              Integrable model omegaMeasure ∧
              |genuine (readTest (fun _ _ => 1) (fun v => ENNReal.ofReal (clockProduct z v))) -
                (∫ w, model w ∂omegaMeasure)| ≤ C * flowLambda L β ^ c := by
  clear _h_decorated_cycle_genuine_clock_second_moment
  choose tt htt Halt using fun i : Fin (3*q+6) =>
    h_alternating_marked_trace_profiles (i.val+1) inferInstance Cb CopAbs δ (max 2 M_B) c₀ K K'
      hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  clear h_alternating_marked_trace_profiles
  have hne : (Finset.univ : Finset (Fin (3*q+6))).Nonempty := ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
  have htmin : 0 < Finset.univ.inf' hne tt := (Finset.lt_inf'_iff hne).2 fun i _ => htt i
  have htle (i : Fin (3*q+6)) : Finset.univ.inf' hne tt ≤ tt i :=
    Finset.inf'_le _ (Finset.mem_univ i)
  choose M hM using (fun i : Fin (3*q+6) => Auxiliary662.bounded (i.val+1))
  obtain ⟨_,_,Ns,Hs⟩ := Auxiliary663.scales δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  obtain ⟨u,hu,t₁,ht₁,Ht⟩ := h_decorated_cycle_geometric_clock_transfer
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  clear h_decorated_cycle_geometric_clock_transfer
  obtain ⟨e,he,Hb⟩ := h_clock_tested_two_contact_block_profile
    Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  clear h_clock_tested_two_contact_block_profile
  obtain ⟨t₂,ht₂,Hb⟩ := Hb M_B
  refine ⟨power u e,by unfold power; positivity,min (min t₁ t₂) (Finset.univ.inf' hne tt),
    lt_min (lt_min ht₁ ht₂) htmin,?_⟩
  intro τ hτ hτ' Klook ro mo to' Re ae rr rt rc CI Cweak Cop Cprofile Cmark Cform
    cc cp ct cv cs cr cl ce pr hpr
  have hτ1 : τ ≤ t₁ := hτ'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ2 : τ ≤ t₂ := hτ'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ3 (i : Fin (3*q+6)) : τ ≤ tt i := hτ'.trans ((min_le_right _ _).trans (htle i))
  have tr : ∀ i : Fin (3*q+6), ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
        Cb CopAbs Klook pr Cop Cprofile Cmark Cform CI Cweak τ Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth ro mo to'
        rr rt rc cc cp ct cv cs cr cl ce →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → 1 ≤ clockScale L β → Ordinary L β (i.val+1) C := by
    intro i
    obtain ⟨C,hC,N,H⟩ := Halt i τ hτ (hτ3 i) Klook pr ro mo to' Re ae rr rt rc CI Cweak Cop
      Cprofile Cmark Cform cc cp ct cv cs cr cl ce hpr
    refine ⟨C,hC,N,?_⟩
    intro L hL T hT β hb hs ht hn hm a ha hsum J y hcard hadj hy hy0 ε he hd
    have hsum' := (Auxiliary662.pair_sum a).trans_le hsum
    have HT := (H L hL T hT β hb hs ht).1 (a ∘ Auxiliary170.even) (a ∘ Auxiliary170.odd) J
      (fun j => test (clockScale L β) (y j)) (fun j => ⟨ha _, ha _⟩) hsum'
      (by change 4 * (∑ j, (a (Auxiliary170.even j) + a (Auxiliary170.odd j))) + 1408 ≤ 2*(i.val+1); omega)
      hcard hadj (fun j k => Real.toNNReal_le_one.mpr (bounds hn (hy j) k).2)
      (fun j hj k => by rw [hy0 j hj, test_one]) ε (fun j => kernel (y j)) he
      (fun j _ => ⟨ker_meas _, ker_bounds (hy j).1⟩) hd
    have hOrd := congrArg (fun b => alternatingCycleMeasure L β (i.val+1) b
      (fun i' k => test (clockScale L β) (y (Auxiliary170.half i')) k)) (Auxiliary662.recombine a)
    rw [← radial_pairs a J y hy0, ← hOrd]
    exact ⟨HT.2.1, HT.2.2.2.1⟩
  clear Halt
  choose C hC N H using tr
  obtain ⟨B,hB⟩ := (Set.finite_range (fun i => max (C i) (M i))).bddAbove
  obtain ⟨R,hR⟩ := (Set.finite_range N).bddAbove
  have hCB (i) : C i ≤ B := (le_max_left _ _).trans (hB (Set.mem_range_self i))
  have hB0 := (hC 0).trans_le (hCB 0)
  obtain ⟨U,hU,Nu,Hu⟩ := Ht τ hτ hτ1 Klook ro mo to' Re ae
    rr rt rc CI Cweak Cop Cprofile Cmark Cform cc cp ct cv cs cr cl ce pr hpr
  clear Ht
  obtain ⟨D,hD,Nd,Hd⟩ := Hb τ hτ hτ2 Klook ro mo to' Re ae
    rr rt rc CI Cweak Cop Cprofile Cmark Cform cc cp ct cv cs cr cl ce pr hpr
  clear Hb
  refine ⟨total U D B,by unfold total; positivity,R+Ns+Nu+Nd,?_⟩
  intro L hL T hentry hstop hv hp β hb hs ht
  obtain ⟨hl,hl1,hn,_⟩ := Hs L (by omega) T hentry.1 β hb hs ht
  have hblock : Block L β (D * flowLambda L β ^ e) := by
    intro θ hθ z hz
    exact (Hd L (by omega) T hentry hstop β hb hs ht θ hθ z (.inl hz)).2.1 hz
  clear Hd
  intro k inst hk hk'
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  let i : Fin (3*q+6) := ⟨n,by omega⟩
  have hN : N i ≤ L := (hR (Set.mem_range_self i)).trans (by omega)
  have ho := H i L hN T hentry β hb hs ht hn
  intro g root a ha ha₂ ha₄ d pos hd hpos hadj hsep n' N' readTest genuine alternating
    density clockProduct z hz f
  have hmass : (∫ w, Auxiliary662.model a w ∂omegaMeasure) ≤ B :=
    (hM i a ha).trans ((le_max_right _ _).trans (hB (Set.mem_range_self i)))
  have htransfer := Hu L (by omega) T hentry hstop hv hp β hb hs ht (n+1) hk hk'
    a ha ha₂ ha₄ d pos hd hpos hadj hsep
  have hresult := Auxiliary727.finish (pos := pos) hu he hU hD (hC i) (hCB i) hmass hb hn hl hl1
    hk ha ha₄ hd ⟨hpos,hadj,hsep⟩ ho hblock
    (fun x hx => htransfer x hx (fun _ _ => 1) (fun _ _ => le_rfl)) z hz
  have heq : density = Auxiliary662.model a := Auxiliary662.model_eq a ha
  unfold f
  rw [heq]
  exact hresult

end Z6
