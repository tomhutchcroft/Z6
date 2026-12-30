module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Combinatorics.PivotalOrder
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.AlternatingMarkedTraceProfilesAux2
import Z6.Proofs.TripleContactPairMoments
import all Z6.Proofs.FourierVarianceThresholds
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Evolution.PhiBounds
import Z6.Evolution.AlternatingClusterKernel
import all Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Evolution.StoppedGrowthLowerBound
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation

/-! # Comparison at a fixed stopped intensity -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2975.AlternatingMarkedTraceProfiles

open Auxiliary2974.WideBallTraceWordExpansion in
private noncomputable abbrev cappedTrace {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (a b : Fin m → ℕ) (e o : Fin m → Finset Site → ℝ≥0∞) (t : Fin m → ℕ → ℝ≥0)
    (θ : UnitAddTorus (Fin 6)) :=
  let d := flowLambda L β
  let clip (k : Fin m → ℕ) (f : Fin m → Finset Site → ℝ≥0∞) j (A : Finset Site) :=
    if k j = 0 ∨ normalizedVolume L β A ≤ d ^ (-1/28800:ℝ) then f j A else 0
  ∑' A, terms L β (fun j => mask L β (ENNReal.ofReal (d ^ (1/100:ℝ)))
    (fun B => ((clip a e j B.val).toReal : ℂ)) (weightedBlock L β θ (clip b o j) (t j))) A

set_option linter.unusedVariables false in
private theorem compare_at {m L : ℕ} [NeZero m] {β : ℝ≥0} (hL1 : 1 ≤ L)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hβhalf : 1 / 2 ≤ (β : ℝ))
    (hLam1 : flowLambda L β ≤ 1)
    {Cb Cx Cx' Cw Cm Cp : ℝ}
    (hCb : 0 < Cb) (hCx' : 0 < Cx') (hCw : 0 < Cw) (hCm : 0 < Cm)
    (hsmall : Cp * flowLambda L β ^ (0.00002 : ℝ) ≤ 1)
    (summableWords : ∀ (a b : Fin m → ℕ), (∀ j, a j ≤ 2 ∧ b j ≤ 2) →
        ∀ t : Fin m → ℕ → ℝ≥0, (∀ j n, t j n ≤ 1) →
        (∀ j A C, Summable (Auxiliary170.term L β 0 (b j) (t j) A C)) ∧
        Summable (Auxiliary170.word L β a b t 0))
    (bad :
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
        let lam := flowLambda L β
        let cap := lam ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          let full := fun (k : Fin m → ℕ) j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (Z A ^ k j)
          let cut := fun (k : Fin m → ℕ) j (A : Finset (Fin 6 → ℤ)) => ENNReal.ofReal (mark (k j) A).re
          let allowed := fun j A => if good A then cut a j A else 0
          (∑' A : Sh, if good A.val then 0 else prob A) ≤ ENNReal.ofReal (Cb * lam ^ (59 / 100 : ℝ)) ∧
          mass (full a) (full b) test < ⊤ ∧
          ENNReal.ofReal (ordinaryMass a b test) - mass (cut a) (cut b) test ≤ ENNReal.ofReal (Cb * lam) ∧
          mass (cut a) (cut b) test - mass allowed (cut b) test ≤
            ENNReal.ofReal (Cb * lam ^ (1 / 100 : ℝ)))
    (exterior :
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
        let lam := flowLambda L β
        let Ω := lam ^ (-1 / 128 : ℝ)
        let cap := lam ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          let p := (Finset.univ.filter fun j => b j = 0 ∧ j ∉ J).card
          let H := fun θ j (A C : Sh) => if good A ∧ good C then mark (a j) A *
            block θ (mark (b j)) (test j) A C else 0
          let bound := Cx * cap ^ n * flowG L β ^ (-(4 : ℤ)) * lam ^ (((p : ℝ) - 2) / 288)
          352 ≤ p ∧ (∀ θ, Summable (wordTerm (H θ))) ∧
          (∫⁻ θ in {θ | Ω < torusFreqNorm θ * corrLength L β},
            ‖tr (H θ)‖ₑ ∂nuMeasure L β) ≤ ENNReal.ofReal bound ∧
          bound ≤ Cx' * lam ^ (1 / 100 : ℝ))
    (wide :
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
        let lam := flowLambda L β
        let Ω := lam ^ (-1 / 128 : ℝ)
        let cap := lam ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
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
            ≤ ENNReal.ofReal ((Cw * lam ^ (1 / 288 : ℝ)) ^ 2) * sq v) ∧
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          let scalar := fun θ (k : ℕ) => ∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * mark k A * u θ A
          let actual := fun θ j (A C : Sh) => block θ (mark (b j)) (test j) A C
          let lead := fun θ j (A C : Sh) =>
            if j ∈ J then actual θ j A C else
              (if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
               else markRayleigh L β θ ^ 2 * scalar θ (b j)) * u θ A * conj (u θ C)
          let choices := (Finset.univ \ J).powerset
          let H := fun θ j (A C : Sh) =>
            if good A ∧ good C then mark (a j) A * actual θ j A C else 0
          let word := fun θ (S : Finset (Fin m)) j (A C : Sh) =>
            if good A ∧ good C then mark (a j) A *
              (if j ∈ S then actual θ j A C - lead θ j A C else lead θ j A C) else 0
          (∀ θ ∈ ball, Summable (wordTerm (H θ)) ∧
            (∀ S ∈ choices, Summable (wordTerm (word θ S))) ∧
            tr (H θ) = ∑ S ∈ choices, tr (word θ S)) ∧
          (∑ S ∈ choices.erase ∅, ∫⁻ θ in ball, ‖tr (word θ S)‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (Cw * lam ^ (1 / 576 - (n : ℝ) / 28800)))
    (leading :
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
        let lam := flowLambda L β
        let Ω := lam ^ (-1 / 128 : ℝ)
        let cap := lam ^ (-1 / 28800 : ℝ)
        let good := fun A : Finset (Fin 6 → ℤ) =>
          boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
        let mark := fun (k : ℕ) (A : Finset (Fin 6 → ℤ)) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        let w := fun θ : UnitAddTorus (Fin 6) =>
          WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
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
        let pF := ∑' A : Sh, if good A.val then 0 else prob A
        let ball := {θ | torusFreqNorm θ * corrLength L β ≤ Ω}
        let innerBall := {θ | torusFreqNorm θ * corrLength L β ≤ Ω₀}
        (∀ θ ∈ ball, (∑' A : Sh, if good A.val then 0 else prob A * ‖u θ A‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
          ENNReal.ofReal (Cm * Ω) * pF ^ (1 / 2 : ℝ)) ∧
        ∀ (a b : Fin m → ℕ) (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0),
          let n := ∑ j, (a j + b j)
          (∀ j, a j ≤ 2 ∧ b j ≤ 2) → n ≤ 4 → 4 * n + 1408 ≤ 2 * m → J.card ≤ 3 →
          (∀ j ∈ J, a j = 0 ∧ a (j + 1) = 0 ∧ b j = 0 ∧ j + 1 ∉ J) →
          (∀ j k, test j k ≤ 1) → (∀ j ∉ J, ∀ k, test j k = 1) →
          ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
            0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
            (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
              ‖me θ (test j) -
                ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
          let scalar := fun θ (k : ℕ) => ∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * mark k A * u θ A
          let actual := fun θ j (A C : Sh) => block θ (mark (b j)) (test j) A C
          let lead := fun θ j (A C : Sh) =>
            if j ∈ J then actual θ j A C else
              (if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
               else markRayleigh L β θ ^ 2 * scalar θ (b j)) * u θ A * conj (u θ C)
          let H := fun θ j (A C : Sh) => mark (a j) A * lead θ j A C
          let HQ := fun θ j (A C : Sh) => if good A ∧ good C then H θ j A C else 0
          let main := fun θ => ∏ j, scalar θ (a j) *
            (if j ∈ J then me θ (test j) else
              if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
              else markRayleigh L β θ ^ 2 * scalar θ (b j))
          let model := fun z => profilePsi z ^ (2 * m) *
            (∏ j, volPoly (a j) (profilePsi z) * volPoly (b j) (profilePsi z)) *
            ∏ j ∈ J, profile j z
          let h := 2 * m - n - 2 * J.card
          (∀ θ ∈ ball, Summable (wordTerm (H θ)) ∧ Summable (wordTerm (HQ θ)) ∧
            (∀ j ∈ J, Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧ tr (H θ) = main θ) ∧
          (∫⁻ θ in ball, ‖tr (HQ θ) - main θ‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (Cm * lam ^ (59 / 200 - 7 / 128 - (n : ℝ) / 28800)) ∧
          (∫⁻ θ in innerBall, ‖main θ - (model (w θ) : ℂ)‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (Cm * (ε + lam ^ (0.00002 : ℝ))) ∧
          (∀ θ ∈ ball \ innerBall, ‖main θ‖ ≤ Cm * profilePsi (w θ) ^ h) ∧
          (∫⁻ θ in ball \ innerBall, ‖main θ‖ₑ ∂nuMeasure L β) +
              (∫⁻ z in {z | Ω₀ < ‖z‖}, ‖model z‖ₑ ∂omegaMeasure) ≤
            ENNReal.ofReal (Cm * Ω₀ ^ (6 - 2 * (h : ℝ))) ∧
          (∀ θ ∈ innerBall, ∀ k : ℕ, k ≤ 2 →
            ‖scalar θ k - (∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * (Z A : ℂ) ^ k * u θ A)‖ ≤
              Cm * lam ^ (1:ℝ)))
    (prof :
    open Classical in
    let Mark := Set (Fin 6 → ℤ) → ℂ
    let size (b : ℝ≥0) (f : Mark) := (volumeBiased L b (fun A => ‖f A‖ₑ ^ 2)) ^ (1 / 2 : ℝ)
    let op (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (F : Mark → Mark) : ℝ≥0∞ :=
      ⨆ f : clusterHilbert L b k, ⨆ (_ : size b f.1 ≤ 1), size b (F f.1)
    let B (b : ℝ≥0) := markedBlock L b (fun _ _ _ _ => 1)
    let ψ (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) := profilePsi
      (WithLp.toLp 2 (Pi.single (0 : Fin 6) (torusFreqNorm k * corrLength L b)))
    let err (b : ℝ≥0) k := op b k (fun f => B b f - (ψ b k ^ 2) • markProjection L b k f)
    let d := flowLambda L β
    let Ω := d ^ (-(1 / 1000000 : ℝ))
    (∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ 2 * Ω →
    let ω (b : ℝ) := (∑' z, (sigmaLaw L b z : ℂ) • mFourier z θ).re
    let a (b : ℝ) := ω b / phi L b.toNNReal θ ^ 2
    let Φ (b : ℝ) := volumeBiased L b.toNNReal fun A =>
      ENNReal.ofReal (normalizedVolume L b.toNNReal A ^ 2 * ‖fourierMark θ A‖ ^ 2)
    let u := normalizedMark L β θ
    let p (n : ℕ) := clusterInner L β u (fun A => (normalizedVolume L β A ^ n : ℂ) * u A)
    (∀ n ∈ [1, 2], Integrable (fun q => conj (u q.1) * (normalizedVolume L β q.1 ^ n : ℂ) * u q.1)
      (rootedLaw L β)) ∧
    Summable (fun z => (sigmaLaw L β z : ℂ) • mFourier z θ) ∧
    err β θ < ⊤ ∧ Φ β < ⊤ ∧ |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β) ^ 2 / 12| + |a β - 1| +
       |(markedKernelHat L β θ).re / phi L β θ ^ 2 - 1| +
       |(Φ β).toReal / phi L β θ ^ 2 - 1 - 2 * ψ β θ| + (err β θ).toReal ≤ Cp * d ^ (2 / 100000 : ℝ) ∧
    ‖p 1 - (ψ β θ : ℂ)‖ + ‖p 2 - (ψ β θ * (1 + 2 * ψ β θ) : ℝ)‖ ≤ Cp * d ^ (2 / 100000 : ℝ) ∧
    markVariance L β θ ≤ ENNReal.ofReal (Cp * d ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
    (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
    (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
    let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
      (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
    Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
      (rootedLaw L β) ∧
    ‖Q β - (∏ i, ψ β (k i) : ℝ)‖ ≤ Cp * d ^ (2 / 100000 : ℝ)) ∧
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let Δ (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b
    square β < ⊤ ∧ |Δ β / flowLambda L β - 1| ≤ Cp * d ^ (1 / 4000000 : ℝ)) :
    let C₀ := (1 + continuumC4⁻¹) * (1 + 2 * Cb + Cx' + Cw + 3 * Cm)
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
            (∀ (e o : Fin m → Finset Site → ℝ≥0∞),
              (∀ j A, e j A ≤ moment (a j) A) → (∀ j A, o j A ≤ moment (b j) A) →
              (∀ j A (z : Site), e j (z +ᵥ A) = e j A) → (∀ j A (z : Site), o j (z +ᵥ A) = o j A) →
              mass e o test < ⊤ ∧
              ‖((mass e o test).toReal : ℂ) - (∫ θ, cappedTrace L β a b e o test θ ∂nuMeasure L β) /
                  (continuumC4 : ℂ)‖ ≤ Cb * flowLambda L β + Cb * flowLambda L β ^ (1/100:ℝ)) ∧
            ∀ (l : Fin m) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞), 0 < a l → (∀ A, f A ≤ moment (a l) A) →
              (∀ A (t : Fin 6 → ℤ), f (t +ᵥ A) = f A) →
              let pf := fun z => ∑' A, prob A * f A * ‖u (θw z) A‖ₑ ^ 2
              let dom := fun z => profilePsi z ^ (2 * m) * (pf z).toReal *
                (∏ j ∈ Finset.univ.erase l, volPoly (a j) (profilePsi z)) *
                (∏ j, volPoly (b j) (profilePsi z)) * ∏ j ∈ J, profile j z
              let If := mass (fun j => if j = l then f else moment (a j)) (fun j => moment (b j)) test
              IntegrableOn dom {z | ‖z‖ ≤ Ω₀} omegaMeasure ∧ If < ⊤ ∧
              ∀ z, ‖z‖ ≤ Ω₀ → pf z ≤ (2 * ∑' A, prob A * f A) / ENNReal.ofReal (profilePsi z)) := by
    classical
    intro C Sh prob Z graph root half degrees ordinaryMass mass
      w θw u tested me integrand volPoly Ω₀ moment err
    have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
    obtain ⟨hχ,hLam,hξ,hLamid⟩ := Auxiliary269.stopped_facts hL1 hβ hβhalf
    have prof0 := prof.1
    have hφ (θ : UnitAddTorus (Fin 6)) (hθ : torusFreqNorm θ * corrLength L β ≤ 2 * Ω₀) :
        |(phi L β θ)⁻¹ - 1 - (torusFreqNorm θ * corrLength L β)^2 / 12| ≤ 1 := by
      have hr := (prof0 θ (by convert hθ using 1; norm_num [Ω₀])).2.2.2.2.1
      rw [show (2 / 100000 : ℝ) = 0.00002 by norm_num] at hr
      refine (le_trans ?_ hr).trans hsmall
      repeat' first | exact le_rfl | refine le_trans ?_ (le_add_of_nonneg_right (by positivity))
    have mass_raw (e o : Fin m → Finset Site → ℝ≥0∞) (t : Fin m → ℕ → ℝ≥0) :
        mass e o t = Auxiliary170.raw L β (fun _ => 0)
          (fun i => if graph.odd i then o (Auxiliary170.half i) else e (Auxiliary170.half i)) t /
          ENNReal.ofReal (exposureUnit L β graph (fun _ => 0)) := by
      dsimp only [mass]
      erw [raw_rows L β e o t]
    have hmono (e₁ e₂ o₁ o₂ : Fin m → Finset (Fin 6 → ℤ) → ℝ≥0∞) (t : Fin m → ℕ → ℝ≥0)
        (he' : ∀ j A, e₁ j A ≤ e₂ j A) (ho' : ∀ j A, o₁ j A ≤ o₂ j A) :
        mass e₁ o₁ t ≤ mass e₂ o₂ t := by
      apply ENNReal.div_le_div_right
      apply exposure_mono
      intro η A ℓ v
      apply Finset.prod_le_prod
      intro i _
      split_ifs
      · exact mul_le_mul_left (ho' _ _) _
      · exact he' _ _
    · intro a b J test n hab hn hr hJ hsep htest hout ε profile hε hpJ happ model I
      have hbad := bad a b J test hab hn hr hJ hsep htest hout
      have hext := exterior a b J test hab hn hr hJ hsep htest hout
      have hwide := wide.2 a b J test hab hn hr hJ hsep htest hout
      have hmain := leading.2 a b J test hab hn hr hJ hsep htest hout ε profile hε hpJ happ
      clear bad exterior wide leading
      have hI : I < ⊤ := hbad.2.1
      let lam := flowLambda L β
      let cap := lam ^ (-1 / 28800 : ℝ)
      let good := fun A : Finset Site =>
        boundaryOverlapWeight L β A ≤ ENNReal.ofReal (lam ^ (1 / 100 : ℝ))
      let mark := fun (k : ℕ) (A : Finset Site) => if k = 0 ∨ Z A ≤ cap then (Z A : ℂ) ^ k else 0
      let cut := fun (k : Fin m → ℕ) j (A : Finset Site) => ENNReal.ofReal (mark (k j) A).re
      let allowed := fun j A => if good A then cut a j A else 0
      have hcut_eq (k : Fin m → ℕ) (j) (A) :
          cut k j A = if k j = 0 ∨ Z A ≤ cap then moment (k j) A else 0 := by
        dsimp only [cut, mark, moment]
        split_ifs <;> simp [← Complex.ofReal_pow]
      have hcut k j A : cut k j A ≤ moment (k j) A := by rw [hcut_eq]; split_ifs <;> simp
      have hba : mass (cut a) (cut b) test ≤ I :=
        hmono (cut a) (fun j => moment (a j)) (cut b) (fun j => moment (b j)) test (hcut a) (hcut b)
      have hcb : mass allowed (cut b) test ≤ mass (cut a) (cut b) test :=
        hmono allowed (cut a) (cut b) (cut b) test (fun j A => by dsimp [allowed]; split_ifs <;> simp)
          (fun _ _ => le_rfl)
      have horm : I.toReal = ordinaryMass a b test := by
        have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
        have hz := zero_lt_one.trans_le (one_le_zetaReal hβ')
        have hU : 0 ≤ cycleUnitU L β (2*m) := by
          have hG := flowG_nonneg hβ'
          unfold cycleUnitU
          positivity
        dsimp only [I, mass]
        erw [raw_rows L β (fun j => moment (a j)) (fun j => moment (b j)) test]
        have eqMarks : (fun i => if (ContactGraph.cycle m).odd i then moment (b (Auxiliary170.half i))
            else moment (a (Auxiliary170.half i))) = fun i => Auxiliary170.volumeMark L β (Auxiliary170.degrees a b i) := by
          funext i A
          simp only [Auxiliary170.degrees]
          split_ifs <;> rfl
        erw [eqMarks]
        exact (ordinary_eq_raw L β a b test hz hU).symm
      have ha : I - mass (cut a) (cut b) test ≤ ENNReal.ofReal (Cb * lam) := by
        have hh := hbad.2.2.1
        change ENNReal.ofReal (ordinaryMass a b test) - mass (cut a) (cut b) test ≤ _ at hh
        rwa [← horm, ENNReal.ofReal_toReal hI.ne] at hh
      have hb' : mass (cut a) (cut b) test - mass allowed (cut b) test ≤
          ENNReal.ofReal (Cb * lam ^ (1/100:ℝ)) := hbad.2.2.2
      refine ⟨fun j _ θ => tested_integrable hL1 hβ θ (test j) (htest j),
        integrable_model (by omega) a b J profile hpJ, hI, ?_, ?_, ?_⟩
      · let term := fun (θ : UnitAddTorus (Fin 6)) (f : Finset (Fin 6 → ℤ) → ℂ) (test : ℕ → ℝ≥0)
            (A C : Sh) (z : Fin 6 → ℤ) =>
          mFourier z θ * markedContactKernel L β
            (fun η E x y => finLift f E * (test (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
              ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
        let block := fun θ f test A C => ∑' z, term θ f test A C z
        let Ω := lam ^ (-1 / 128 : ℝ)
        let wordTerm := fun (H : Fin m → Sh → Sh → ℂ) (A : Fin m → Sh) =>
          ∏ j, ((prob (A j)).toReal : ℂ) * H j (A j) (A (j + 1))
        let tr := fun H => ∑' A, wordTerm H A
        let ball := {θ | torusFreqNorm θ * corrLength L β ≤ Ω}
        let innerBall := {θ | torusFreqNorm θ * corrLength L β ≤ Ω₀}
        let scalar := fun θ (k : ℕ) => ∑' A, ((prob A).toReal : ℂ) * conj (u θ A) * mark k A * u θ A
        let actual := fun θ j (A C : Sh) => block θ (mark (b j)) (test j) A C
        let lead := fun θ j (A C : Sh) =>
          if j ∈ J then actual θ j A C else
            (if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
             else markRayleigh L β θ ^ 2 * scalar θ (b j)) * u θ A * conj (u θ C)
        let choices := (Finset.univ \ J).powerset
        let Hθ := fun θ j (A C : Sh) =>
          if good A ∧ good C then mark (a j) A * actual θ j A C else 0
        let word := fun θ (S : Finset (Fin m)) j (A C : Sh) =>
          if good A ∧ good C then mark (a j) A *
            (if j ∈ S then actual θ j A C - lead θ j A C else lead θ j A C) else 0
        let main := fun θ => ∏ j, scalar θ (a j) *
          (if j ∈ J then me θ (test j) else
              if b j = 0 then ((profilePsi (w θ) ^ 2 : ℝ) : ℂ)
              else markRayleigh L β θ ^ 2 * scalar θ (b j))
        let h := 2 * m - n - 2 * J.card
        have mt : Measurable (fun θ => torusFreqNorm θ * corrLength L β) := by
          unfold torusFreqNorm
          fun_prop
        have mb : MeasurableSet ball := measurableSet_le mt measurable_const
        have mi : MeasurableSet innerBall := measurableSet_le mt measurable_const
        have hsub : innerBall ⊆ ball := fun θ hθ => hθ.trans
          (Real.rpow_le_rpow_of_exponent_ge hLam hLam1 (by norm_num))
        have mw : Measurable w := by
          apply (WithLp.measurable_toLp 2 _).comp
          apply measurable_pi_iff.mpr
          intro i
          exact measurable_const.mul (measurable_subtype_coe.comp
            ((AddCircle.measurableEquivIoc 1 (-(1 / 2))).measurable.comp (measurable_pi_apply i)))
        have mP : Measurable (fun θ => profilePsi (w θ)) := by unfold profilePsi; fun_prop
        have hmeas := measurable_cycle_words (fun A : Sh => ((prob A).toReal : ℂ))
          (fun k A => mark k A) (fun A => good A.val) a b J u (markRayleigh L β)
          (fun θ => profilePsi (w θ)) (fun θ j => me θ (test j)) actual
          (fun A => measurable_u hβ A.1) (measurable_rayleigh hL1 hβ) mP
          (fun j => measurable_me hβ _) (fun _ _ _ => Measurable.tsum fun z =>
            ((mFourier z).continuous.measurable.mul_const _).div_const _)
        have mex : (∫⁻ θ in ballᶜ, ‖tr (Hθ θ)‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (Cx' * lam ^ (1/100:ℝ)) := by
          have hball : ballᶜ = {θ | Ω < torusFreqNorm θ * corrLength L β} := by ext; simp [ball]
          rw [hball]
          exact hext.2.2.1.trans (ENNReal.ofReal_le_ofReal hext.2.2.2)
        let Q := fun θ => tr (word θ ∅)
        have hsum (θ) (hθ : θ ∈ ball) :
            tr (Hθ θ) = (∑ S ∈ choices.erase ∅, tr (word θ S)) + Q θ := by
          calc
            _ = ∑ S ∈ choices, tr (word θ S) := (hwide.1 θ hθ).2.2
            _ = _ := (Finset.sum_erase_add _ _ (by simp [choices])).symm
        have mainErr : (∫⁻ θ in ball, ‖Q θ - main θ‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (Cm * lam ^ (59/200 - 7/128 - (n:ℝ)/28800)) := by
          dsimp only [Q, word]
          simp only [Finset.notMem_empty, ite_false]
          exact hmain.2.1
        have annErr : (∫⁻ θ in ball \ innerBall, ‖main θ‖ₑ ∂nuMeasure L β) ≤
            ENNReal.ofReal (Cm * Ω₀ ^ (6-2*(h:ℝ))) :=
          le_trans (le_self_add) hmain.2.2.2.2.1
        have modelErr : (∫⁻ z in {z | Ω₀ < ‖z‖}, ‖model z‖ₑ ∂omegaMeasure) ≤
            ENNReal.ofReal (Cm * Ω₀ ^ (6-2*(h:ℝ))) :=
          le_trans (le_add_self) hmain.2.2.2.2.1
        have imod : IntegrableOn (fun θ => (model (w θ) : ℂ)) innerBall (nuMeasure L β) :=
          (integrable_model_comp (nuMeasure L β) w mw a b J profile hpJ).integrableOn
        have hfour := trace_integral_error mb mi hsub (choices.erase ∅)
          (fun θ => tr (Hθ θ)) Q main (fun θ => (model (w θ) : ℂ)) (fun S θ => tr (word θ S))
          hmeas.1 (hmeas.2.1 ∅) hmeas.2.2 (fun S _ => hmeas.2.1 S) imod hsum
          _ _ _ _ _ mex hwide.2 mainErr hmain.2.2.1 annErr
          (by dsimp only [lam, Ω₀]; exact ⟨by positivity, by positivity, by positivity, by positivity, by positivity⟩)
        let Bz := {z : EuclideanSpace ℝ (Fin 6) | ‖z‖ ≤ Ω₀}
        have mBz : MeasurableSet Bz := measurableSet_le measurable_norm measurable_const
        have hchange := integral_inner_ball hξ Ω₀
          (inner_ball_in_chart hβ hξ hLam hLam1 hLamid) model
        have hnormalized := normalized_trace_error (nuMeasure L β) omegaMeasure innerBall Bz
          mBz (fun θ => tr (Hθ θ)) model w continuumC4 _ (Cm * Ω₀ ^ (6-2*(h:ℝ))) hC4
          (by dsimp [Ω₀]; positivity) (integrable_model (by omega) a b J profile hpJ)
          hchange hfour (by
            change (∫⁻ z in Bzᶜ, ‖model z‖ₑ ∂omegaMeasure) ≤ _
            rwa [show Bzᶜ = {z | Ω₀ < ‖z‖} by ext; simp [Bz]])
        have hrate := cycle_trace_rate hLam hLam1 hε hn hJ hr Cb Cx' Cw Cm continuumC4
          hC4 hCb.le hCx'.le hCw.le hCm.le
        suffices hphys : ‖(ordinaryMass a b test : ℂ) - (∫ θ, tr (Hθ θ) ∂nuMeasure L β) /
              (continuumC4 : ℂ)‖ ≤ Cb * lam + Cb * lam ^ (1/100:ℝ) by
          have hd := (norm_sub_le_norm_sub_add_norm_sub (ordinaryMass a b test : ℂ)
            ((∫ θ, tr (Hθ θ) ∂nuMeasure L β) / (continuumC4 : ℂ))
            ((∫ z, model z ∂omegaMeasure : ℝ) : ℂ)).trans (add_le_add hphys hnormalized)
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs] at hd
          exact hd.trans (by simpa only [add_assoc, C, err, h, lam, Ω₀] using hrate)
        have h₁ := ENNReal.toReal_mono ENNReal.ofReal_ne_top ha
        have h₂ := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb'
        rw [ENNReal.toReal_sub_of_le hba hI.ne, ENNReal.toReal_ofReal (mul_nonneg hCb.le hLam.le)] at h₁
        rw [ENNReal.toReal_sub_of_le hcb (hba.trans_lt hI).ne,
          ENNReal.toReal_ofReal (mul_nonneg hCb.le (Real.rpow_nonneg hLam.le _))] at h₂
        suffices hid : ((mass allowed (cut b) test).toReal : ℂ) =
              (∫ θ, tr (Hθ θ) ∂nuMeasure L β) / (continuumC4 : ℂ) by
          rw [← hid, ← horm, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hI.ne (hcb.trans hba)))]
          linarith only [h₁,h₂]
        have hZ (A : Finset Site) : 0 ≤ Z A :=
          div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
        have hZshift (A : Finset Site) (z : Site) : Z (z +ᵥ A) = Z A := by
          simp only [Z, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, Finset.card_vadd_finset]
        have hgood (A : Finset Site) (z : Site) : good (z +ᵥ A) ↔ good A := by
          simp only [good, Finset.coe_vadd_finset, boundaryOverlapWeight, translationClass_vadd]
        have hcutshift k j (A : Finset Site) (z : Site) : cut k j (z +ᵥ A) = cut k j A := by
          simp only [cut, mark, hZshift]
        have hallowedshift j (A : Finset Site) (z : Site) : allowed j (z +ᵥ A) = allowed j A := by
          simp only [allowed, hgood, hcutshift]
        have hallowed j (A : Finset Site) : allowed j A ≤ moment (a j) A := by
          dsimp only [allowed]
          split_ifs
          · exact hcut a j A
          · exact zero_le
        have hmark k j A : ((cut k j A).toReal : ℂ) = mark (k j) A := by
          simp only [cut, mark]
          split_ifs
          · rw [← Complex.ofReal_pow, Complex.ofReal_re, ENNReal.toReal_ofReal (pow_nonneg (hZ A) _)]
          · simp
        obtain ⟨hs, hword⟩ := summableWords a b hab test htest
        have ht := weighted_trace_eq hL1 hβ hβhalf allowed (cut b) test a b hallowed (hcut b)
          hallowedshift (hcutshift b) htest hs hword
        dsimp only [mass]
        erw [raw_rows L β allowed (cut b) test]
        refine ht.trans (congrArg (fun v : ℂ => v / (continuumC4 : ℂ)) (integral_congr_ae ?_))
        refine ae_of_all _ fun θ => tsum_congr fun A => ?_
        dsimp only [wordTerm]
        by_cases hA : ∀ j, good (A j : Sh).val
        · simp only [Hθ, actual, block, term, allowed, hA, and_self, ite_true,
            hmark, Auxiliary170.prob, prob, mul_assoc]
        · obtain ⟨j, hj⟩ := not_forall.mp hA
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [allowed, hj]),
            Finset.prod_eq_zero (Finset.mem_univ j) (by simp [Hθ, hj])]
      · intro fe fo hfe hfo hse hso
        have hIf := (hmono fe (fun j => moment (a j)) fo (fun j => moment (b j)) test hfe hfo).trans_lt hI
        refine ⟨hIf, ?_⟩
        let If := mass fe fo test
        let pe j (A : Finset Site) := decide (good A ∧ (a j = 0 ∨ Z A ≤ cap))
        let po j (A : Finset Site) := decide (b j = 0 ∨ Z A ≤ cap)
        let clippedE := fun j A => if pe j A then fe j A else 0
        let clippedO := fun j A => if po j A then fo j A else 0
        have hE : (fun j A => if pe j A then moment (a j) A else 0) = allowed := by
          funext j A
          simp only [allowed, hcut_eq, pe, decide_eq_true_eq, ite_and]
        have hO : (fun j A => if po j A then moment (b j) A else 0) = cut b := by
          funext j A
          simpa only [po, decide_eq_true_eq] using (hcut_eq b j A).symm
        have htransfer : If - mass clippedE clippedO test ≤ I - mass allowed (cut b) test := by
          change mass fe fo test - mass clippedE clippedO test ≤ I - mass allowed (cut b) test
          dsimp only [I]
          rw [← hE, ← hO]
          simp_rw [mass_raw]
          exact alternating_row_loss L β test (ENNReal.ofReal (exposureUnit L β graph (fun _ => 0))) pe po
            fe fo (fun j => moment (a j)) (fun j => moment (b j)) hfe hfo
            (fun heq => hI.ne ((mass_raw (fun j => moment (a j)) (fun j => moment (b j)) test).trans heq))
        have hloss := htransfer.trans (calc
          _ = (I - mass (cut a) (cut b) test) +
              (mass (cut a) (cut b) test - mass allowed (cut b) test) := (tsub_add_tsub_cancel hba hcb).symm
          _ ≤ _ := add_le_add ha hb')

        have he' j A : clippedE j A ≤ fe j A := by unfold clippedE; split_ifs <;> simp
        have ho' j A : clippedO j A ≤ fo j A := by unfold clippedO; split_ifs <;> simp
        have hle := hmono clippedE fe clippedO fo test he' ho'
        have hz (A : Finset Site) (z : Site) : Z (z +ᵥ A) = Z A := by
          simp only [Z, normalizedVolume, Set.encard_coe_eq_coe_finsetCard, Finset.card_vadd_finset]
        have hg (A : Finset Site) (z : Site) : good (z +ᵥ A) ↔ good A := by
          simp only [good, Finset.coe_vadd_finset, boundaryOverlapWeight, translationClass_vadd]
        have hse' j A (z : Site) : clippedE j (z +ᵥ A) = clippedE j A := by
          simp only [clippedE, pe, hg, hz, hse]
        have hso' j A (z : Site) : clippedO j (z +ᵥ A) = clippedO j A := by
          simp only [clippedO, po, hz, hso]
        obtain ⟨hs, hw⟩ := summableWords a b hab test htest
        have ht := weighted_trace_eq hL1 hβ hβhalf clippedE clippedO test a b
          (fun j A => (he' j A).trans (hfe j A)) (fun j A => (ho' j A).trans (hfo j A))
          hse' hso' htest hs hw
        suffices hid : ((mass clippedE clippedO test).toReal : ℂ) =
            (∫ θ, cappedTrace L β a b fe fo test θ ∂nuMeasure L β) / (continuumC4 : ℂ) by
          rw [← hid, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (sub_nonneg.mpr (ENNReal.toReal_mono hIf.ne hle)),
            ← ENNReal.toReal_sub_of_le hle hIf.ne]
          apply ENNReal.toReal_le_of_le_ofReal (by positivity)
          rw [ENNReal.ofReal_add (by positivity) (by positivity)]
          exact hloss
        rw [mass_raw]
        refine ht.trans (congrArg (fun v : ℂ => v / (continuumC4 : ℂ)) (integral_congr_ae ?_))
        refine ae_of_all _ fun θ => tsum_congr fun A => ?_
        dsimp only [cappedTrace, Auxiliary2974.WideBallTraceWordExpansion.terms]
        by_cases hA : ∀ j, good (A j : Sh).val
        · have hc j (A C : Finset Site) := weighted_contact_eq hL1 hβ (clippedO j) (b j)
            (fun E => (ho' j E).trans (hfo j E)) (test j) (htest j) A C
          simp only [hc, tsum_div_const]
          unfold Auxiliary2974.WideBallTraceWordExpansion.mask Auxiliary2974.WideBallTraceWordExpansion.sandwich
          unfold good at hA
          simp only [clippedE, pe, good, lam, decide_eq_true_eq, hA, and_self, true_and, ite_true]
          simp only [clippedO, po, decide_eq_true_eq]
          rfl
        · obtain ⟨j, hj⟩ := not_forall.mp hA
          rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [clippedE, pe, hj]),
            Finset.prod_eq_zero (Finset.mem_univ j) (by
              unfold Auxiliary2974.WideBallTraceWordExpansion.mask Auxiliary2974.WideBallTraceWordExpansion.sandwich
              rw [ite_eq_right (fun h => hj h.1), mul_zero])]
      · intro l f hl hf htrans pf dom If
        have hIf : If ≤ I := by
          refine hmono (fun j => if j = l then f else moment (a j)) (fun j => moment (a j))
            (fun j => moment (b j)) (fun j => moment (b j)) test ?_ (fun _ _ => le_rfl)
          intro j A
          split_ifs with hj
          · exact hj ▸ hf _
          · exact le_rfl
        have bound : ∀ z, ‖z‖ ≤ Ω₀ →
            pf z ≤ (2 * ∑' A : Sh, prob A * f A) / ENNReal.ofReal (profilePsi z) :=
          fun z hz => pf_bound (θw z) z prob (fun A => f A.val)
            (inverse_profile_bound hξ z Ω₀ hz hφ)
        refine ⟨integrable_dominated_model a b l J profile hpJ Ω₀ pf
          (measurable_pf hβ prob (fun A => f A.val) _) _ (scalar_fweight_finite hβ (a l) f hf).ne
          bound, hIf.trans_lt hI, bound⟩

end Auxiliary2975.AlternatingMarkedTraceProfiles
end Z6
end
