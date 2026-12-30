module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Proofs.OddFirstPathSharedBoundaryBoundOnHistoryOfInputsAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux2
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux3
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux4
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux5
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux8
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux9
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.LeadingMarkedTraceWordAux
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.ShiftedRunFrequencyTailsAlt
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileOnHistoryOfInputsAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileOnHistoryOfInputsAux2
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileOnHistoryOfInputsAux3
import all Z6.Proofs.TwoFrequencyCycleHistoryPorts
import Z6.Proofs.TwoFrequencyCycleHistoryChart
import all Z6.Proofs.TwoFrequencyCycleHistoryVertex
import Z6.Proofs.TwoFrequencyCycleHistoryMoment
import Z6.Proofs.TwoFrequencyCycleHistoryRates

/-!
# Assembly of the two-frequency marked cycle profile on a history window

Assembly for `two_frequency_marked_cycle_profile_on_history_of_inputs`. `point` applies the argument
of `two_frequency_marked_cycle_profile_alt_of_inputs` with no tested rows and unit tests, at the
history parameter `j` in place of the stopped parameter; `assemble` chooses the common window
constants.
-/

@[expose] public section

open Classical Filter MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2807
noncomputable section

/-- The conclusion of the trace-identity input (cyc:trace-identity#on-history) at a window point. -/
abbrev BaseQ (m : ℕ) [NeZero m] (D : ℝ) (ea ob : Fin m → ℕ) (ν P : ℝ) (C : ℝ) (L : ℕ) (j : ℝ)
    (β : ℝ≥0) : Prop :=
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let graph := ContactGraph.cycle m
        let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
        let half := fun i : Fin (2 * m) => (⟨i.val / 2, by omega⟩ : Fin m)
        let degrees := fun (ea ob : Fin m → ℕ) (i : Fin (2 * m)) =>
          if graph.odd i then ob (half i) else ea (half i)
        let ordinaryMass := fun ea ob (test : Fin m → ℕ → ℝ≥0) =>
          alternatingCycleMeasure L β m (degrees ea ob) (fun i n => test (half i) n)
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
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ jp, ((prob (A jp)).toReal : ℂ) * H jp (A jp) (A (jp + 1))
        let tr := fun H => ∑' A, wordTerm H A
        ∀ test : Fin m → ℕ → ℝ≥0, (∀ jp n, test jp n ≤ 1) →
          let fe := fun jp (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ ea jp)
          let fo := fun jp (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ ob jp)
          let H := fun θ jp (A C : Sh) => ((Z A : ℂ) ^ ea jp) *
            block θ (fun E => (Z E : ℂ) ^ ob jp) (test jp) A C
          let cap := j ^ (-ν)
          let cut := fun (k : Fin m → ℕ) jp (A : Finset (Fin 6 → ℤ)) => if k jp = 0 ∨ Z A ≤ cap
            then ENNReal.ofReal (Z A ^ k jp) else 0
          let ordinary := Finset.univ.filter fun jp => ea jp = 0 ∧ ob jp = 0 ∧ ∀ n, test jp n = 1
          (∀ θ jp A C, Summable (term θ (fun E => (Z E : ℂ) ^ ob jp) (test jp) A C)) ∧
          (∀ θ, Summable (wordTerm (H θ))) ∧ Integrable (fun θ => tr (H θ)) (nuMeasure L β) ∧
          mass fe fo test < ⊤ ∧
          (ordinaryMass ea ob test : ℂ) = (∫ θ, tr (H θ) ∂nuMeasure L β) / (continuumC4 : ℂ) ∧
          ((Finset.univ.filter (fun jp => 0 < ea jp)).card +
              (Finset.univ.filter (fun jp => 0 < ob jp)).card ≤ 4 →
            2 ≤ ordinary.card →
            mass fe fo test ≤ ENNReal.ofReal (C * j ^ (-D)) ∧
            mass fe fo test - mass (cut ea) (cut ob) test ≤ ENNReal.ofReal (C * j ^ P))

/-- The conclusion of the compressed-block input (cyc:compressed-block#on-history). -/
abbrev CompQ (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
        let j := j
        let sq := fun f : Set (Fin 6 → ℤ) → ℂ => volumeBiased L β (fun A => ‖f A‖ₑ ^ 2)
        let good := fun A => boundaryOverlapWeight L β A ≤ ENNReal.ofReal (j ^ (1 / 100 : ℝ))
        let Q := fun (f : Set (Fin 6 → ℤ) → ℂ) A => if good A then f A else 0
        let near := fun θ => torusFreqNorm θ * corrLength L β ≤ 2 * j ^ (-1 / 128 : ℝ)
        let u := normalizedMark L β
        let T := contactOperator L β
        let r := markRayleigh L β
        (∀ θ, near θ → ∀ v ∈ clusterHilbert L β θ,
          sq (fun A => T (Q v) A - r θ * markProjection L β θ (Q v) A) ≤
            ENNReal.ofReal (C ^ 2 * j ^ (1 / 288 : ℝ)) * sq v) ∧
        ∀ θ₁ θ₂, near θ₁ → near θ₂ → ∀ (f : Set (Fin 6 → ℤ) → ℂ) (b : ℝ≥0),
          IsCovariant (θ₁ - θ₂) f → (∀ A : Finset (Fin 6 → ℤ), A.Nonempty → ‖f A‖ ≤ b) →
          ∀ v ∈ clusterHilbert L β θ₂,
            let scalar := r θ₁ * r θ₂ * clusterInner L β (u θ₁) (fun A => f A * u θ₂ A)
            let actual := Q (markedBlock L β (fun _ E _ _ => f E) (Q v))
            let inner := clusterInner L β (Q (u θ₂)) v
            sq (fun A => actual A - scalar * Q (u θ₁) A * inner) ≤
              ENNReal.ofReal ((C * b) ^ 2 * j ^ (1 / 288 : ℝ)) * sq v

/-- The conclusion of the bad-even-removal input (cyc:marked-trace#bad-even-removal#on-history). -/
abbrev CapQ (m : ℕ) [NeZero m] (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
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
        let cap := j ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (j ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ jp, (a jp + b jp)
          (∀ jp, a jp ≤ 2 ∧ b jp ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ jp ∈ J, a jp = 0 ∧ a (jp + 1) = 0 ∧ b jp = 0 ∧ jp + 1 ∉ J) →
          (∀ jp k, test jp k ≤ 1) → (∀ jp ∉ J, ∀ k, test jp k = 1) →
          let full := fun (k : Fin m → ℕ) jp (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ k jp)
          let cut := fun (k : Fin m → ℕ) jp (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (mark (k jp) A).re
          let allowed := fun jp A => if good A then cut a jp A else 0
          (∑' A : Sh, if good A.val then 0 else prob A) ≤ ENNReal.ofReal (C * j ^ (59 / 100 : ℝ)) ∧
          mass (full a) (full b) test < ⊤ ∧
          ENNReal.ofReal (ordinaryMass a b test) - mass (cut a) (cut b) test ≤ ENNReal.ofReal (C * j) ∧
          mass (cut a) (cut b) test - mass allowed (cut b) test ≤
            ENNReal.ofReal (C * j ^ (1 / 100 : ℝ))

/-- The conclusion of the rank-one-expansion input (cyc:marked-trace#rank-one-expansion#on-history). -/
abbrev WideQ (m : ℕ) [NeZero m] (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let Ω := j ^ (-1 / 128 : ℝ)
        let cap := j ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (j ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ jp, ((prob (A jp)).toReal : ℂ) * H jp (A jp) (A (jp + 1))
        let tr := fun H => ∑' A, wordTerm H A
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        let sq := fun (v : Set (Fin 6 → ℤ) → ℂ) => volumeBiased L β (fun A => ‖v A‖ₑ ^ 2)
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let u := fun (θ : UnitAddTorus (Fin 6)) (A : Sh) =>
          normalizedMark L β θ A.val
        let ball := {θ | torusFreqNorm θ * corrLength L β ≤ Ω}
        (∀ θ ∈ ball, ∀ v ∈ clusterHilbert L β θ,
          sq (fun A => B v A - ((profilePsi (w θ) ^ 2 : ℝ) : ℂ) * markProjection L β θ v A)
            ≤ ENNReal.ofReal ((C * j ^ (1 / 288 : ℝ)) ^ 2) * sq v) ∧
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ jp, (a jp + b jp)
          (∀ jp, a jp ≤ 2 ∧ b jp ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ jp ∈ J, a jp = 0 ∧ a (jp + 1) = 0 ∧ b jp = 0 ∧ jp + 1 ∉ J) →
          (∀ jp k, test jp k ≤ 1) → (∀ jp ∉ J, ∀ k, test jp k = 1) →
          let scalar := fun θ (k : ℕ) => ∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * mark k A * u θ A
          let actual := fun θ jp (A C : Sh) => block θ (mark (b jp)) (test jp) A C
          let lead := fun θ jp (A C : Sh) =>
            if jp ∈ J then actual θ jp A C else
              (if b jp = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
               else markRayleigh L β θ ^ 2 * scalar θ (b jp)) * u θ A * conj (u θ C)
          let choices := (Finset.univ \ J).powerset
          let H := fun θ jp (A C : Sh) =>
            if good A ∧ good C then mark (a jp) A * actual θ jp A C else 0
          let word := fun θ (S : Finset (Fin m)) jp (A C : Sh) =>
            if good A ∧ good C then mark (a jp) A *
              (if jp ∈ S then actual θ jp A C - lead θ jp A C else lead θ jp A C) else 0
          (∀ θ ∈ ball, Summable (wordTerm (H θ)) ∧
            (∀ S ∈ choices, Summable (wordTerm (word θ S))) ∧
            tr (H θ) = ∑ S ∈ choices, tr (word θ S)) ∧
          (∑ S ∈ choices.erase ∅, ∫⁻ θ in ball, ‖tr (word θ S)‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (C * j ^ (1 / 576 - (n : ℝ) / 28800))

/-- The conclusion of the shifted-frequency-tails input
(cyc:phased-trace#shifted-frequency-tails#on-history). -/
abbrev TailQ (m : ℕ) (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
        let Sh := {A : Finset (Fin 6 → ℤ) // A.Nonempty}
        let prob := fun A : Sh => ((A.val.card : ℝ≥0∞) *
          percolationMeasure L β {ω | cluster ω 0 = (A.val : Set (Fin 6 → ℤ))}) / susceptibility L β
        let G := flowG L β
        let χ := chiReal L β
        let normBlock := fun (A C : Sh) => G ^ 2 * χ * A.val.card * C.val.card
        let term := fun (θ : UnitAddTorus (Fin 6)) (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) /
            (normBlock A C : ℂ)
        let block := fun θ A C => ∑' z, term θ A C z
        let sq := fun (v : Set (Fin 6 → ℤ) → ℂ) => volumeBiased L β (fun A => ‖v A‖ₑ ^ 2)
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let op := fun θ => ⨆ (v : clusterHilbert L β θ) (_ : sq v.val ≤ 1),
          (sq (B v.val)) ^ (1 / 2 : ℝ)
        let Ω := j ^ (-1 / 128 : ℝ)
        let Ω₀ := j ^ (-0.000001 : ℝ)
        let size := fun θ => torusFreqNorm θ * corrLength L β
        let hs := fun θ => (∑' (A : Sh) (C : Sh), prob A * prob C * ‖block θ A C‖ₑ ^ 2) ^ (1 / 2 : ℝ)
        (∀ θ A C, Summable (term θ A C)) ∧
        (∀ p k : EuclideanSpace ℝ (Fin 6), ‖k‖ ≤ 1 →
          profilePsi p / C ≤ profilePsi (p + k) ∧ profilePsi (p + k) ≤ C * profilePsi p) ∧
        ∀ k, size k ≤ 1 →
          (∀ p, size p ≤ Ω₀ / 2 → size p ≤ Ω₀ ∧ size (p + k) ≤ Ω₀) ∧
          (∀ p, Ω < size p → Ω / 2 ≤ size p ∧ Ω / 2 ≤ size (p + k) ∧
            op p ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ)) ∧
            op (p + k) ≤ ENNReal.ofReal (C * j ^ (1 / 288 : ℝ))) ∧
          ∀ (n : ℕ) (s : Fin n → Bool) (a b : Bool), 350 ≤ n → n + 2 ≤ m →
            let freq := fun (θ : UnitAddTorus (Fin 6)) (t : Bool) => if t then θ + k else θ
            ENNReal.ofReal (j ^ (-2 / 28800 : ℝ)) *
              (∫⁻ θ in {θ | Ω < size θ}, hs (freq θ a) * hs (freq θ b) *
                ∏ jp, op (freq θ (s jp)) ∂nuMeasure L β) ≤
                ENNReal.ofReal (C * j ^ (1 / 100 : ℝ))

/-- The conclusion of the target at a window point. -/
abbrev TgtQ (m : ℕ) [NeZero m] (C : ℝ) (L : ℕ) (j : ℝ) (β : ℝ≥0) : Prop :=
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
        ∀ (i : Fin (2 * m)) (k : UnitAddTorus (Fin 6)), 0 < i.val →
          torusFreqNorm k * corrLength L β ≤ 1 →
            let graph := ContactGraph.cycle m
            let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
            let a := markVector [root, i]
            let component := fun (part : ℂ → ℝ) => exposureIe L β graph root a
              (fun _ _ _ v =>
                ENNReal.ofReal (part (∑ s : Fin (a root), ∑ t : Fin (a i),
                  mFourier (v i t - v root s) k)))
            let phased := ((component Complex.re - component (fun z => -z.re) : ℝ) : ℂ) +
              Complex.I * ((component Complex.im - component (fun z => -z.im) : ℝ) : ℂ)
            let model := fun p => profilePsi p ^ (2 * m - i.val + 1) *
              profilePsi (p + w k) ^ (i.val + 1)
            Integrable model omegaMeasure ∧
            ‖phased - ((profilePsi (w k) ^ 2 * ∫ p, model p ∂omegaMeasure : ℝ) : ℂ)‖ ≤
              C * j ^ (0.000002 : ℝ)

/-- The marks of the two-frequency pattern at the position `i`. -/
private abbrev evI {m : ℕ} [NeZero m] (i : Fin (2*m)) (jp : Fin m) : ℕ := markVector [0,i] (Auxiliary170.even jp)
/-- The odd marks of the two-frequency pattern at the position `i`. -/
private abbrev odI {m : ℕ} [NeZero m] (i : Fin (2*m)) (jp : Fin m) : ℕ := markVector [0,i] (Auxiliary170.odd jp)

/-- The conclusion at one window point, from the hypotheses and the history bridges at that point
(by the argument of `two_frequency_marked_cycle_profile_alt_of_inputs` with `J = ∅`, unit
tests, `ε = 0` and the parameter `j`). -/
private theorem point {m : ℕ} [NeZero m] (hr : 1424 ≤ 2 * m) {L : ℕ} {β : ℝ≥0} {j : ℝ} (hL : 1 ≤ L)
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hβ : (1 / 2 : ℝ) ≤ β) (hj : 0 < j)
    (hjs : j ≤ (1 / 2 : ℝ) ^ (1000000 : ℝ))
    {c₀ Cd Cw Cc Ct Dr Dv V Dt Cz Bt : ℝ} {Cq : Fin (2 * m) → ℝ} (hc₀ : 0 < c₀) (hCd : 0 < Cd)
    (hCw : 0 < Cw) (hCc : 0 < Cc) (hCt : 0 < Ct) (hDr : 0 < Dr) (hDv : 0 < Dv) (hV : 0 < V)
    (hBt : 0 ≤ Bt)
    (htailc : ∀ (i : Fin (2*m)), 0 < i.val → ∀ v : Auxiliary2984.TwoFrequencyMarkedCycleProfile.Vec,
      ‖v‖ ≤ 1 →
      ∫ z in {z : Auxiliary2984.TwoFrequencyMarkedCycleProfile.Vec | ‖z‖ ≤ j ^ (-0.000001 : ℝ) / 2}ᶜ,
        |profilePsi z ^ (2*m-i.val+1) * profilePsi (z+v) ^ (i.val+1) *
          ∏ jp ∈ (∅ : Finset (Fin m)), (fun (_ : Fin m) (_ : Auxiliary2984.TwoFrequencyMarkedCycleProfile.Vec) => (0 : ℝ)) jp z|
        ∂omegaMeasure ≤ Bt * j ^ (0.000002 : ℝ))
    (hch : j ^ (-0.000001 : ℝ) < Real.pi * corrLength L β)
    (hop : F22.operatorProfileError L β 0 ≤ 1)
    (hrate : ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ j ^ (-0.000001 : ℝ) →
      |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β)^2 / 12| +
        |F22.scalarAttachmentRatio L β θ - 1| ≤ Dr * j ^ (0.000002 : ℝ))
    (hG : c₀ * j ^ (0.287 : ℝ) ≤ flowG L β)
    (hmom : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A)^2) ≤
      ENNReal.ofReal V)
    (hvert : ∀ p k : UnitAddTorus (Fin 6),
      torusFreqNorm p * corrLength L β ≤ j ^ (-0.000001 : ℝ) →
      torusFreqNorm k * corrLength L β ≤ j ^ (-0.000001 : ℝ) →
      torusFreqNorm (p + k) * corrLength L β ≤ j ^ (-0.000001 : ℝ) →
      ‖Auxiliary2984.TwoFrequencyMarkedCycleProfile.fullVertex L β p k -
        (Auxiliary2984.TwoFrequencyMarkedCycleProfile.vertex L β p k : ℂ)‖ ≤ Dv * j ^ (0.000002 : ℝ))
    (hz : BaseQ m Dt (fun _ => 0) (fun _ => 0) 1 1 Cz L j β)
    (hq : ∀ i : Fin (2 * m), BaseQ m Dt (evI i) (odI i) 1 1 (Cq i) L j β)
    (hcd : CompQ Cc L j β) (hdd : CapQ m Cd L j β) (hwd : WideQ m Cw L j β)
    (htd : TailQ m Ct L j β) :
    TgtQ m (2 * Cd + (Auxiliary2984.TwoFrequencyMarkedCycleProfile.totalCost m
      (Auxiliary2984.TwoFrequencyMarkedCycleProfile.rowConstant Cw Cc Ct)
      (Auxiliary2984.TwoFrequencyMarkedCycleProfile.scaleConstant c₀)
      (Auxiliary2984.TwoFrequencyMarkedCycleProfile.innerConst m (4 + Dr + Dv + Cd + V)) Ct +
      Auxiliary2984.TwoFrequencyMarkedCycleProfile.totalCost m
      (Auxiliary2984.TwoFrequencyMarkedCycleProfile.rowConstant Cw Cc Ct)
      (Auxiliary2984.TwoFrequencyMarkedCycleProfile.scaleConstant c₀)
      (Auxiliary2984.TwoFrequencyMarkedCycleProfile.innerConst m (4 + Dr + Dv + Cd + V)) Ct + Bt)) L j β := by
  open Auxiliary2984.TwoFrequencyMarkedCycleProfile Auxiliary2707 in
  classical
  delta TgtQ
  intro w i k hi hk graph root mv component phased model
  let t1 : Fin m → ℕ → ℝ≥0 := fun _ _ => 1
  have ht1 : ∀ jp n, t1 jp n ≤ 1 := fun _ _ => le_rfl
  have hj1 : j < 1 := by
    have h := Real.rpow_lt_rpow_of_exponent_gt (x := (1/2 : ℝ)) (by norm_num) (by norm_num)
      (show (1 : ℝ) < 1000000 by norm_num)
    rw [Real.rpow_one] at h
    linarith
  obtain ⟨-, hlam, hξ, -⟩ := Auxiliary269.stopped_facts hL hb hβ
  let D := 4 + Dr + Dv + Cd + V
  have hD : 4 ≤ D := by simp only [D]; linarith
  let Bq := totalCost m (rowConstant Cw Cc Ct) (scaleConstant c₀) (innerConst m D) Ct
  have hBq : 0 ≤ Bq := total_nonneg m (by unfold rowConstant; positivity) hD hCt.le
  have hint := integrable_profile i hi (w k) ∅ (fun _ _ => 0) (by simp)
  refine ⟨by simpa [model] using hint, ?_⟩
  -- the trace identity and the weights
  let fa := fullAt L β (evI i)
  let fb := fullAt L β (odI i)
  have hq' := hq i t1 ht1
  have hri : root ≠ i := fun he => (show i.val ≠ 0 by omega) (congrArg Fin.val he.symm)
  obtain ⟨hvm, hbase_eq, -⟩ :=
    Auxiliary170.fixed_trace hL hb hβ (evI i) (odI i) t1 ht1 (hq'.1 0) (hq'.2.1 0)
  have htot := total_full_weight L β (evI i) (odI i) t1
  have hfin : (∑' A, massWeight L β 0 t1 fa fb A) < ⊤ := by rw [htot]; exact hvm
  have hU : 0 < cycleUnitU L β (2*m) := by
    have hG' := Auxiliary243.flowG_pos hL hb
    have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
    unfold cycleUnitU
    positivity
  have hmass : (∑' A : Tuple m, testedAtom L β 0 t1 A * ((A 0).card * (A i).card : ℝ≥0∞)) ≠ ⊤ := by
    intro he
    have hrw (A : Tuple m) : massWeight L β root t1 fa fb A =
        testedAtom L β 0 t1 A * ((A 0).card * (A i).card : ℝ≥0∞) /
          ENNReal.ofReal (cycleUnitU L β (2*m)) :=
      full_weight L β root i hb t1 A
    change (∑' A, massWeight L β root t1 fa fb A) < ⊤ at hfin
    rw [show (∑' A, massWeight L β root t1 fa fb A) = _ from tsum_congr hrw] at hfin
    simp only [div_eq_mul_inv, ENNReal.tsum_mul_right, he] at hfin
    rw [ENNReal.top_mul (by simp)] at hfin
    exact hfin.false
  have hI (e : Fin m → ℕ) jp (A : Finset Site) (z : Site) :
      fullAt L β e jp (z +ᵥ A) = fullAt L β e jp A := by
    simp [fullAt, normalizedVolume, Set.encard_coe_eq_coe_finsetCard]
  have htw : testWeight t1 = fun _ _ => 1 :=
    funext fun η => funext fun ℓ => by simp [testWeight, t1]
  have hph : phased = phasedSum L β root i k t1 := by
    simp only [phased, component, graph, mv, phasedSum, htw, mul_one]
  rw [hph, phase_as_mass L β root i hri hb hU t1 k hmass]
  let cap := j ^ (-1 / 28800 : ℝ)
  let good (A : Finset Site) := boundaryOverlapWeight L β A ≤ ENNReal.ofReal (j ^ (1 / 100 : ℝ))
  let clip (e : Fin m → ℕ) jp (A : Finset Site) :=
    if e jp = 0 ∨ normalizedVolume L β A ≤ cap then fullAt L β e jp A else 0
  let ga := fun jp A => if good A then clip (evI i) jp A else 0
  let gb := clip (odI i)
  have hbound (jp : Fin m) : evI i jp ≤ 2 ∧ odI i jp ≤ 2 := by
    constructor <;> simp [evI, odI, markVector, List.count_cons] <;> split_ifs <;> omega
  have hdeg : ∑ jp, (evI i jp + odI i jp) = 2 := by
    have h := Auxiliary170.prod_pairs (fun jp => Multiplicative.ofAdd (markVector [(0 : Fin (2*m)), i] jp))
    exact (congrArg Multiplicative.toAdd h).symm.trans (sum_markVector _)
  have hcut := hdd (evI i) (odI i) ∅ t1 hbound (by rw [hdeg]; decide) (by rw [hdeg]; omega)
    (by simp) (by simp) ht1 (fun _ _ _ => rfl)
  obtain ⟨hpbad, _, hdropcap, hdropbad⟩ := hcut
  have hjd : 0 ≤ j ^ (0.000002 : ℝ) := Real.rpow_nonneg hj.le _
  have hdata : CoeffDataD L β j D := by
    refine ⟨hL, hb, NNReal.coe_pos.mp (by linarith), hlam, hj, hj1.le, hD, ?_, hop, ?_, ?_, ?_, ?_⟩
    · intro θ t ht A E
      exact (hz (fun _ => t) (fun _ => ht)).1 θ 0 A E
    · exact hmom.trans (ENNReal.ofReal_le_ofReal (by simp only [D]; linarith))
    · exact hpbad.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right
        (by simp only [D]; linarith) (Real.rpow_nonneg hj.le _)))
    · intro θ hθ
      exact (hrate θ hθ).trans (mul_le_mul_of_nonneg_right (by simp only [D]; linarith) hjd)
    · intro p q hp hq0 hpq
      exact (hvert p q hp hq0 hpq).trans (mul_le_mul_of_nonneg_right (by simp only [D]; linarith) hjd)
  have htail' := htd.2.2 k hk
  have hwide' := makeWideD hdata hξ hCw hCc hCt hc₀ hG hwd.1 hcd.2
    (fun θ hθ => (htail'.2.1 θ hθ).2.2.1)
  simp only [apply_ite Complex.re, ← Complex.ofReal_pow, Complex.ofReal_re, Complex.zero_re,
    apply_ite ENNReal.ofReal, ENNReal.ofReal_zero] at hdropcap hdropbad
  let wfull := massWeight L β 0 t1 fa fb
  let wcap := massWeight L β 0 t1 (clip (evI i)) gb
  let wgood := massWeight L β 0 t1 ga gb
  have hle e jp A : clip e jp A ≤ fullAt L β e jp A := by dsimp [clip]; split_ifs <;> simp
  have hcap_le := massWeight_mono L β t1 (clip (evI i)) gb fa fb (hle _) (hle _)
  have hgood_le := massWeight_mono L β t1 ga gb (clip (evI i)) gb
    (fun jp A => by dsimp only [ga]; split_ifs <;> simp) (fun _ _ => le_rfl)
  rw [← htot] at hbase_eq
  change ENNReal.ofReal (alternatingCycleMeasure L β m (Auxiliary170.degrees (evI i) (odI i))
    (fun jp n => t1 (Auxiliary170.half jp) n)) - _ ≤ _ at hdropcap
  rw [hbase_eq, ENNReal.ofReal_toReal hfin.ne] at hdropcap
  have hdropcap' : (∑' A, wfull A) - (∑' A, wcap A) ≤ ENNReal.ofReal (Cd * j) := by
    rw [show (∑' A, wcap A) = _ from total_weight L β t1 (clip (evI i)) gb]
    exact hdropcap
  have hdropbad' : (∑' A, wcap A) - (∑' A, wgood A) ≤ ENNReal.ofReal (Cd * j ^ (1/100 : ℝ)) := by
    rw [show (∑' A, wcap A) = _ from total_weight L β t1 (clip (evI i)) gb,
      show (∑' A, wgood A) = _ from total_weight L β t1 ga gb]
    exact hdropbad
  have hfin_cap : (∑' A, wcap A) ≠ ⊤ := ne_top_of_le_ne_top hfin.ne (tsum_le_tsum hcap_le)
  have happrox₁ := wtPhase_sub_le root i k wfull wcap hcap_le hfin.ne
  have happrox₂ := wtPhase_sub_le root i k wcap wgood hgood_le hfin_cap
  have hperturb₁ := happrox₁.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hdropcap').trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hCd.le hj.le)))
  have hperturb₂ := happrox₂.trans ((ENNReal.toReal_mono ENNReal.ofReal_ne_top hdropbad').trans_eq
    (ENNReal.toReal_ofReal (mul_nonneg hCd.le (Real.rpow_nonneg hj.le _))))
  have hle_ga : ∀ jp A, ga jp A ≤ fa jp A := fun jp A =>
    (by dsimp only [ga]; split_ifs <;> simp : ga jp A ≤ clip (evI i) jp A).trans (hle _ jp A)
  have hclip_vadd e jp (A : Finset Site) (z : Site) : clip e jp (z +ᵥ A) = clip e jp A := by
    simp [clip, hI, normalizedVolume, Set.encard_coe_eq_coe_finsetCard]
  have hga_vadd jp (A : Finset Site) (z : Site) : ga jp (z +ᵥ A) = ga jp A := by
    simp [ga, good, hclip_vadd, Finset.coe_vadd_finset, boundaryOverlapWeight, translationClass_vadd]
  have hfin_good : (∑' A, wgood A) ≠ ⊤ := ne_top_of_le_ne_top hfin_cap (tsum_le_tsum hgood_le)
  obtain ⟨hgood_cont, hgood_eq⟩ := phaseWord_integral hL hb hβ i k (evI i) (odI i)
    t1 ht1 (hq'.1 0) (hq'.2.1 0) ga gb hle_ga (hle _) hga_vadd (hclip_vadd _) hfin_good
  let answer := ((profilePsi (w k) ^ 2 * ∫ p, model p ∂omegaMeasure : ℝ) : ℂ)
  suffices hmodel : ‖(∫ p, phaseWord L β i k t1 ga gb p ∂nuMeasure L β) /
      (continuumC4 : ℂ) - answer‖ ≤ (Bq + Bq + Bt) * j ^ (0.000002 : ℝ) by
    rw [← hgood_eq] at hmodel
    have hsmall (q : ℝ) (hq : (0.000002 : ℝ) ≤ q) : Cd * j ^ q ≤ Cd * j ^ (0.000002 : ℝ) :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hj hj1.le hq) hCd.le
    calc
      _ ≤ ‖wtPhase root i k wfull - wtPhase root i k wcap‖ +
          (‖wtPhase root i k wcap - wtPhase root i k wgood‖ +
            ‖wtPhase root i k wgood - answer‖) :=
        (norm_sub_le_norm_sub_add_norm_sub ..).trans
          (add_le_add_right (norm_sub_le_norm_sub_add_norm_sub ..) _)
      _ ≤ Cd * j ^ (0.000002 : ℝ) + (Cd * j ^ (0.000002 : ℝ) +
          (Bq + Bq + Bt) * j ^ (0.000002 : ℝ)) := by
        exact add_le_add (hperturb₁.trans (by simpa only [Real.rpow_one] using hsmall 1 (by norm_num)))
          (add_le_add (hperturb₂.trans (hsmall (1/100) (by norm_num))) hmodel)
      _ = _ := by ring
  have hpat : Pattern i t1 ∅ := ⟨hr, hi, by simp, ht1, by simp, by simp⟩
  have hpieces := aux18_piecesD hdata hwide' hpat hdeg (fun _ _ _ => rfl) (hq'.1 0) (hq'.2.1 0)
    hjs hch hk htail'.1 hCt.le
    (fun θ hθ => ⟨ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htail'.2.1 θ hθ).2.2.1,
      ne_top_of_le_ne_top ENNReal.ofReal_ne_top (htail'.2.1 θ hθ).2.2.2⟩)
    htail'.2.2 le_rfl (fun _ _ => 0) (by simp) (by simp)
  have hc := aux18_compare_modelD hξ hj hch hi hk ∅ (fun _ _ => 0) (by simp) _ hgood_cont hBq hBt
    le_rfl (fun v hv => htailc i hi v hv) hpieces
  simp only [Finset.prod_empty, mul_one, zero_add] at hc
  exact hc

/-- The assembly: the five premise families give the target family. -/
theorem assemble (m : ℕ) [NeZero m] (hr : 1424 ≤ 2 * m) (K₀ c₀ C₀ : ℝ) (hc₀ : 0 < c₀)
    (hC₀ : 0 < C₀) (Cmom : ℕ → ℝ) (Cpair Csmall : ℝ → ℝ) (Cpiv : ℕ → ℝ)
    (h1 : ∃ D > (0 : ℝ), ∀ (ea ob : Fin m → ℕ) (ν P : ℝ), 0 < ν → 0 < P →
      Auxiliary2721.Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (BaseQ m D ea ob ν P))
    (h2 : Auxiliary2721.Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv CompQ)
    (h3 : Auxiliary2721.Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (CapQ m))
    (h4 : Auxiliary2721.Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (WideQ m))
    (h5 : Auxiliary2721.Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (TailQ m)) :
    Auxiliary2721.Fam K₀ c₀ C₀ Cmom Cpair Csmall Cpiv (TgtQ m) := by
  open Auxiliary2984.TwoFrequencyMarkedCycleProfile in
  classical
  obtain ⟨Dt, -, hbase⟩ := h1
  delta Auxiliary2721.Fam
  intro M
  -- the premises at the bound `M`
  have hfam (i : Fin (2*m)) := hbase (evI i) (odI i) 1 1 one_pos one_pos M
  choose Jq _ Kq hKq Cq _ jq hjq Hq using hfam
  obtain ⟨Jz, -, Kz, hKz, Cz, -, jz, hjz, Hz⟩ :=
    hbase (fun _ => 0) (fun _ => 0) 1 1 one_pos one_pos M
  obtain ⟨Jc, -, Kc, hKc, Cc, hCc, jc, hjc, Hc⟩ := h2 M
  obtain ⟨Jd, -, Kd, hKd, Cd, hCd, jd, hjd, Hd⟩ := h3 M
  obtain ⟨Jw, -, Kw, hKw, Cw, hCw, jw, hjw, Hw⟩ := h4 M
  obtain ⟨Jt, -, Kt, hKt, Ct, hCt, jt, hjt, Ht⟩ := h5 M
  
  obtain ⟨j₁c, hj₁c, hchart⟩ := Auxiliary2803.chart_hist hc₀ hC₀
  obtain ⟨V, hV, hmom⟩ :=
    Auxiliary2805.moment_hist (Cmom := Cmom) (Cpair := Cpair) (Cpiv := Cpiv) hc₀ hC₀
  obtain ⟨Dr, hDr, j₁r, hj₁r, hrates⟩ :=
    Auxiliary2806.rates_hist (Cmom := Cmom) (Cpair := Cpair) (Cpiv := Cpiv) hc₀ hC₀
  -- common window constants
  let Jm : ℕ := 3 + Jz + Jc + Jd + Jw + Jt + ∑ i, Jq i
  have hJm : 3 ≤ Jm ∧ Jz ≤ Jm ∧ Jc ≤ Jm ∧ Jd ≤ Jm ∧ Jw ≤ Jm ∧ Jt ≤ Jm := by
    simp only [Jm]; omega
  have hJq : ∀ i, Jq i ≤ Jm := fun i =>
    (Finset.single_le_sum (f := Jq) (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (Nat.le_add_left _ _)
  obtain ⟨Dv, hDv, j₁v, hj₁v, hvert⟩ :=
    Auxiliary2804.vertex_hist (Cmom := Cmom) (Cpair := Cpair) (Cpiv := Cpiv) hc₀ hC₀ M Jm
  let K₁ : ℝ := 1 + Kz + Kc + Kd + Kw + Kt + ∑ i, Kq i
  have hKs : 0 ≤ ∑ i, Kq i := Finset.sum_nonneg fun i _ => (hKq i).le
  have hKq' : ∀ i, Kq i ≤ K₁ := fun i => by
    have := Finset.single_le_sum (f := Kq) (fun k _ => (hKq k).le) (Finset.mem_univ i)
    simp only [K₁]; linarith
  have hK : 0 < K₁ ∧ Kz ≤ K₁ ∧ Kc ≤ K₁ ∧ Kd ≤ K₁ ∧ Kw ≤ K₁ ∧ Kt ≤ K₁ := by
    simp only [K₁]; refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith
  have hne : (Finset.univ : Finset (Fin (2*m))).Nonempty :=
    ⟨⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩, Finset.mem_univ _⟩
  let jQ := Finset.univ.inf' hne jq
  have hjQ : 0 < jQ := (Finset.lt_inf'_iff hne).mpr fun i _ => (hjq i).1
  have hjQi : ∀ i, jQ ≤ jq i := fun i => Finset.inf'_le _ (Finset.mem_univ i)
  let js : ℝ := (1/2 : ℝ) ^ (1000000 : ℝ)
  have hjs : 0 < js := by positivity
  have hjs2 : js < 1/2 := by
    have h := Real.rpow_lt_rpow_of_exponent_gt (x := (1/2 : ℝ)) (by norm_num) (by norm_num)
      (show (1 : ℝ) < 1000000 by norm_num)
    rwa [Real.rpow_one] at h
  let j₀ : ℝ :=
    min jz (min jc (min jd (min jw (min jt (min jQ (min j₁c (min j₁r (min j₁v js))))))))
  have hj₀ : j₀ ≤ jz ∧ j₀ ≤ jc ∧ j₀ ≤ jd ∧ j₀ ≤ jw ∧ j₀ ≤ jt ∧ j₀ ≤ jQ ∧ j₀ ≤ j₁c ∧ j₀ ≤ j₁r ∧
      j₀ ≤ j₁v ∧ j₀ ≤ js := by
    simp only [j₀, min_le_iff, le_refl, true_or, or_true, and_self]
  have hj₀pos : 0 < j₀ :=
    lt_min hjz.1 (lt_min hjc.1 (lt_min hjd.1 (lt_min hjw.1 (lt_min hjt.1 (lt_min hjQ
      (lt_min hj₁c.1 (lt_min hj₁r.1 (lt_min hj₁v.1 hjs))))))))
  -- the final constant
  obtain ⟨Bt, hBt, htailc⟩ := model_tail_const m
  have hBq : 0 ≤ totalCost m (rowConstant Cw Cc Ct) (scaleConstant c₀)
      (innerConst m (4 + Dr + Dv + Cd + V)) Ct :=
    total_nonneg m (by unfold rowConstant; positivity) (by linarith) hCt.le
  refine ⟨Jm, by omega, K₁, hK.1, 2 * Cd + (totalCost m (rowConstant Cw Cc Ct) (scaleConstant c₀)
      (innerConst m (4 + Dr + Dv + Cd + V)) Ct + totalCost m (rowConstant Cw Cc Ct)
      (scaleConstant c₀) (innerConst m (4 + Dr + Dv + Cd + V)) Ct + Bt), by positivity, j₀,
    ⟨hj₀pos, by linarith [hj₀.2.2.2.2.2.2.2.2.2]⟩, ?_⟩
  intro L hL a b j hab hj hjj h1b blk small βa hSa hfa β hS hwin
  -- the window point
  have hjs' : j ≤ (1/2 : ℝ) ^ (1000000 : ℝ) := (hjj.trans_le hj₀.2.2.2.2.2.2.2.2.2).le
  have hj1 : j < 1 := by linarith
  have hlog : 0 ≤ Real.log (1 / j) := Real.log_nonneg (by rw [le_div_iff₀ hj]; linarith)
  have hwin' : ∀ K' : ℝ, K' ≤ K₁ → a + K' * Real.log (1 / j) ≤ flowTime L β := fun K' hK' =>
    le_trans (by linarith [mul_le_mul_of_nonneg_right hK' hlog]) hwin
  have hmono : ∀ J' : ℕ, J' ≤ Jm → ∀ β' : ℝ≥0, Auxiliary2721.Sset L a b β' →
      Auxiliary2721.BlkAt c₀ C₀ Cmom Cpair Cpiv M J' L j β' :=
    fun J' hJ' β' hβ' => Auxiliary2721.blkAt_mono hJ' (blk β' hβ')
  have hblk : Auxiliary2721.BlkAt c₀ C₀ Cmom Cpair Cpiv M Jm L j β := blk β hS
  have hb : (β : ℝ≥0∞) < criticalIntensity L := hS.1
  have hblk' := hblk
  obtain ⟨hlo, hhi, -, -, -, -, -, -, -, -, -, hβ, -⟩ := hblk'
  -- the premises at the window point
  have hq (i : Fin (2*m)) := Hq i L hL a b j hab hj
    (hjj.trans_le (hj₀.2.2.2.2.2.1.trans (hjQi i))) h1b (hmono (Jq i) (hJq i)) small βa hSa hfa
    β hS (hwin' (Kq i) (hKq' i))
  have hz := Hz L hL a b j hab hj (hjj.trans_le hj₀.1) h1b (hmono Jz hJm.2.1) small βa hSa hfa
    β hS (hwin' Kz hK.2.1)
  have hcd := Hc L hL a b j hab hj (hjj.trans_le hj₀.2.1) h1b (hmono Jc hJm.2.2.1) small βa hSa
    hfa β hS (hwin' Kc hK.2.2.1)
  have hdd := Hd L hL a b j hab hj (hjj.trans_le hj₀.2.2.1) h1b (hmono Jd hJm.2.2.2.1) small βa
    hSa hfa β hS (hwin' Kd hK.2.2.2.1)
  have hwd := Hw L hL a b j hab hj (hjj.trans_le hj₀.2.2.2.1) h1b (hmono Jw hJm.2.2.2.2.1) small
    βa hSa hfa β hS (hwin' Kw hK.2.2.2.2.1)
  have htd := Ht L hL a b j hab hj (hjj.trans_le hj₀.2.2.2.2.1) h1b (hmono Jt hJm.2.2.2.2.2)
    small βa hSa hfa β hS (hwin' Kt hK.2.2.2.2.2)
  obtain ⟨hop, hrate, hG⟩ :=
    hrates M Jm L β j hL hb hj (hjj.trans_le hj₀.2.2.2.2.2.2.2.1) hblk
  exact point hr hL hb hβ hj hjs' hc₀ hCd hCw hCc hCt hDr hDv hV hBt
    (fun i hi v hv => htailc i hi v hv ∅ _ (by simp) j hj)
    (hchart L β j hL hb hβ hj (hjj.trans_le hj₀.2.2.2.2.2.2.1) hlo hhi) hop hrate hG
    (hmom M Jm hJm.1 L β j hL hb hj hblk)
    (hvert L β j hL hb hj (hjj.trans_le hj₀.2.2.2.2.2.2.2.2.1) hblk) hz hq hcd hdd hwd htd

end
end Auxiliary2807
end Z6
