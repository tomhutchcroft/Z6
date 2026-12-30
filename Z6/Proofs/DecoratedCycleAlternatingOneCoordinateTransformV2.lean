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
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.External.Russo
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.DecoratedCycleAlternatingOneCoordinateTransformAux

/-! # One-coordinate transform of a decorated cycle clock -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate

namespace Z6

open Auxiliary726

private theorem rotate_even {k : ℕ} (j : Fin k) :
    finRotate (2 * k) (Auxiliary170.even j) = Auxiliary170.odd j := by
  apply Fin.ext
  rw [finRotate_apply, Fin.val_add_one_of_lt' (i := Auxiliary170.even j) (by dsimp [Auxiliary170.even]; omega)]
  rfl

private theorem rotate_odd {k : ℕ} [NeZero k] (j : Fin k) :
    finRotate (2 * k) (Auxiliary170.odd j) = Auxiliary170.even (j + 1) := by
  apply Fin.ext
  rw [finRotate_apply]
  change (2 * j.val + 1 + 1 % (2 * k)) % (2 * k) = 2 * ((j.val + 1 % k) % k)
  rw [Nat.add_mod_mod, Nat.add_mod_mod, show 2 * j.val + 1 + 1 = 2 * (j.val + 1) by omega,
    Nat.mul_mod_mul_left]

private theorem odd_half {k : ℕ} {j : Fin (2 * k)}
    (hj : (ContactGraph.cycle k).odd j = true) : Auxiliary170.odd (Auxiliary170.half j) = j := by
  have h : j.val % 2 = 1 := by simpa [ContactGraph.cycle] using hj
  exact Fin.ext (by dsimp [Auxiliary170.odd, Auxiliary170.half]; omega)

private theorem mark_weight {a : ℕ} (ha : a ≤ 2) (r : ℝ) :
    (if a = 0 then 1 else if a = 1 then r else r + 2 * r ^ 2) =
      clockMarkWeight ⟨a, Nat.lt_succ_of_le ha⟩ r := by
  interval_cases a <;> rfl

private theorem clock_test_cast (n z : ℝ) (j : ℕ) :
    ((clockTest n z j : ℝ) : ℂ) = clockTest n (z : ℂ) j := by
  change (((1 - z / n) ^ j : ℝ) : ℂ) = (1 - (z : ℂ) / (n : ℂ)) ^ j
  push_cast
  rfl

set_option linter.unusedVariables false in
theorem decorated_cycle_alternating_one_coordinate_transform_of_inputs_v2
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
    (h_clock_stopped_scale_consequences : ∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
    ∃ C cₑ : ℝ, 0 < C ∧ 0 < cₑ ∧
      ∀ A : ℝ, ∃ C_A > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryHistory L δ (max 2 M_B) c₀ K K' T →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let dlam := timeDeriv L (flowLambda L) β
          DifferentiableAt ℝ (fun b => Real.log (flowG L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowV L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (fun b => Real.log (flowS L b)) (β : ℝ) ∧
          DifferentiableAt ℝ (flowLambda L) (β : ℝ) ∧
          0 < lam ∧ 0 < clockScale L β ∧
          0 < (rangeCount L : ℝ) * flowG L β * chiReal L β ∧
          |gRate L β| + |vRate L β| + |uRate L β| ≤ C * lam ∧
          10 * lam ^ 2 ≤ -dlam ∧ -dlam ≤ C * lam ^ 2 ∧
          cₑ * lam ^ (2 / 7 + δ / 8 : ℝ) ≤ flowG L β ∧
          (clockScale L β)⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤
            C_A * lam ^ A)
    (h_decorated_cycle_clock_mass_and_decreasing_comparison : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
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
            let _n := clockScale L β
            let N := fun (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (i : Fin d) =>
              pivotalDist (η (pos i)) (ℓ ((finRotate (2 * k)).symm (pos i))).2 (ℓ (pos i)).1
            let readTest := fun (b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞) (h : (Fin d → ℕ) → ℝ≥0∞) =>
              (fun η _ ℓ v => b ℓ v * h (N η ℓ) : LabelledTest g a)
            let genuine := exposureG L β g root a
            let alternating := exposureIe L β g root a
            let density (w : EuclideanSpace ℝ (Fin 6)) :=
              profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
            let π :=
              ((omegaMeasure.withDensity fun w => ENNReal.ofReal (density w)).prod
                (Measure.pi fun _ : Fin d => ProbabilityTheory.expMeasure 1)).map
                  (fun p : EuclideanSpace ℝ (Fin 6) × (Fin d → ℝ) =>
                    fun i => (profilePsi p.1 * p.2 i).toNNReal)
            let one : LabelledTest g a := fun _ _ _ _ => 1
            let massG := exposureSum L β g root
              (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
              (fun ω _ _ => ω none) a one
            let massA := exposureSum L β g root
              (fun ω A => (∀ i, g.odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
                ∀ i, g.odd i = true →
                  (A i : Set Site) ∈ clustersOff (g.evenNeighbourUnion A i) (ω (some i)))
              (fun ω A i => if g.odd i then closeAt (g.evenNeighbourUnion A i) (ω (some i))
                else ω (some i)) a one
            massG < ⊤ ∧ massA < ⊤ ∧
            (∫⁻ s, ENNReal.ofReal (1 + ∑ i, (s i : ℝ) ^ 3) ∂π) ≤ ENNReal.ofReal C ∧
            |genuine (fun _ _ _ _ => 1) - alternating (fun _ _ _ _ => 1)| ≤
              C * flowLambda L β ^ c ∧
            ∀ h : (Fin d → ℕ) → ℝ≥0∞, Antitone h → (∀ v, h v ≤ 1) →
            ∀ b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
              (∀ ℓ v, b ℓ v ≤ 1) →
              genuine (readTest b h) ≤ alternating (readTest b h) + C * flowLambda L β ^ c)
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
            let π :=
              ((omegaMeasure.withDensity fun w => ENNReal.ofReal (density w)).prod
                (Measure.pi fun _ : Fin d => ProbabilityTheory.expMeasure 1)).map
                  (fun p : EuclideanSpace ℝ (Fin 6) × (Fin d → ℝ) =>
                    fun i => (profilePsi p.1 * p.2 i).toNNReal)
            ∀ i : Fin d, ∀ a' ∈ Set.Ioc (0 : ℝ) (1 / 4),
            ∀ u : ℝ, u = 0 ∨ u = a' ∨ u = 2 * a' →
              let z := n * (1 - Real.exp (-u / n))
              let expTest (v : Fin d → ℕ) := Real.exp (-u * scaledClock n (v i))
              z ∈ Set.Icc (u / 2) u ∧ |z - u| ≤ u ^ 2 / n ∧
              (∀ v, expTest v = clockTest n z (v i)) ∧
              Integrable (fun v => Real.exp (-u * v i)) π ∧
              |alternating (readTest (fun _ _ => 1) (fun v => ENNReal.ofReal (expTest v))) -
                (∫ v, Real.exp (-u * v i) ∂π)| ≤
                C * flowLambda L β ^ c / a' ^ 2 + C / n := by
  classical
  obtain ⟨e, he, block⟩ := h_clock_tested_two_contact_block_profile Cb CopAbs δ c₀ K K'
    hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τblock, hτblock, block⟩ := block M_B
  obtain ⟨_, _, τmass, hτmass, mass⟩ :=
    h_decorated_cycle_clock_mass_and_decreasing_comparison Cb CopAbs δ M_B c₀ K K'
      hδ hc₀ hc₀₁ q hq rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨_, _, _, _, scales⟩ := h_clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨A, hA, Lscale, scales⟩ := scales 1
  obtain ⟨Lsmall, small⟩ := Auxiliary269.exists_entryJ_small hc₀
    (lt_min zero_lt_one (inv_pos.mpr hA) : 0 < min 1 A⁻¹)
  let ranks := (Finset.range (3 * q + 7)).filter fun j => 0 < j
  let traceAt (j : ranks) := h_alternating_marked_trace_profiles j.val
    ⟨(Finset.mem_filter.mp j.property).2.ne'⟩ Cb CopAbs δ (max 2 M_B) c₀ K K' hδ hc₀ hc₀₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  choose τt hτt trace using traceAt
  let τ' : ℝ := (1 + ∑ j : ranks, (τt j)⁻¹)⁻¹
  have hτ' : 0 < τ' := by
    refine inv_pos.mpr (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right ?_))
    exact Finset.sum_nonneg fun j _ => (inv_pos.mpr (hτt j)).le
  have hτ'le (j : ranks) : τ' ≤ τt j := by
    have hsum := Finset.single_le_sum (s := Finset.univ) (f := fun j : ranks => (τt j)⁻¹)
      (fun j _ => (inv_pos.mpr (hτt j)).le) (Finset.mem_univ j)
    have h1 : (τt j)⁻¹ ≤ 1 + ∑ j : ranks, (τt j)⁻¹ :=
      hsum.trans (le_add_of_nonneg_left zero_le_one)
    have := inv_anti₀ (inv_pos.mpr (hτt j)) h1
    simpa [τ'] using this
  let c : ℝ := min e 0.000002
  refine ⟨c, lt_min he (by norm_num), min (min τblock τmass) τ',
    lt_min (lt_min hτblock hτmass) hτ', ?_⟩
  intro τe hτe hτle Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
    rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hprofile
  obtain ⟨B, hB, Lblock, block⟩ := block τe hτe
    ((hτle.trans (min_le_left _ _)).trans (min_le_left _ _))
    Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI
    Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hprofile
  obtain ⟨M, hM, Lmass, mass⟩ := mass τe hτe
    ((hτle.trans (min_le_left _ _)).trans (min_le_right _ _))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
    rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hprofile
  have traceAt' (j : ranks) := trace j τe hτe ((hτle.trans (min_le_right _ _)).trans (hτ'le j))
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
    rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hprofile
  choose Ct hCt Lt trace using traceAt'
  let D := 1 + ∑ j : ranks, Ct j
  have hD : 0 < D := zero_lt_one.trans_le
    (le_add_of_nonneg_right (Finset.sum_nonneg fun j _ => (hCt j).le))
  have hDt (j : ranks) : Ct j ≤ D := by
    have hsum := Finset.single_le_sum (s := Finset.univ)
      (f := Ct) (fun j _ => (hCt j).le) (Finset.mem_univ j)
    exact hsum.trans (le_add_of_nonneg_left zero_le_one)
  let C := D * (4 * B + 1) + M
  let L₀ := max (max 1 Lsmall) (max (max Lscale Lblock) (max Lmass (Finset.univ.sup Lt)))
  refine ⟨C, by dsimp [C]; positivity, L₀, ?_⟩
  intro L hL T hStanding hStop _ _ β hβ hs hT k hk hklo hkhi g root a ha hamin hamax
    d pos hd hodd hneigh hsep n N readTest _ alternating density π i a' ha' u hu z expTest
  change (Fin (2 * k) → ℕ) at a
  change (Fin d ↪ Fin (2 * k)) at pos
  have hHistory := hStanding.1
  dsimp only [L₀] at hL
  let rank : ranks := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), NeZero.pos k⟩⟩
  have hLt : Lt rank ≤ L := (Finset.le_sup (f := Lt) (Finset.mem_univ rank)).trans (by omega)
  have hTrace := (trace rank L hLt T hStanding β hβ hs hT).1
  have hMass := (mass L (by omega) T hStanding hStop β hβ hs hT k hklo hkhi
    a ha hamin hamax d pos hd hodd hneigh hsep).2.2.1
  obtain ⟨_, _, _, _, hlam, hn, _, _, _, _, _, hinv⟩ :=
    scales L (by omega) T hHistory hStop β hβ hs hT
  have hsmall := (Auxiliary269.lambda_le_of_stopped (by omega) hHistory hβ hs hT).2.trans
    (small L (by omega) (by omega))
  have hlam₁ := hsmall.trans (min_le_left _ _)
  have hn₁ : 1 ≤ n := by
    have h₀ := (le_add_of_nonneg_right (by positivity :
        0 ≤ ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹)).trans hinv
    rw [Real.rpow_one] at h₀
    have h₁ := mul_le_mul_of_nonneg_left (hsmall.trans (min_le_right _ _)) hA.le
    rw [mul_inv_cancel₀ hA.ne'] at h₁
    exact (inv_le_one₀ hn).mp (h₀.trans h₁)
  have hu₀ : 0 ≤ u := by rcases hu with rfl | rfl | rfl <;> linarith [ha'.1]
  have hu₁ : u ≤ 1 / 2 := by rcases hu with rfl | rfl | rfl <;> linarith [ha'.2]
  obtain ⟨hz, hzu, htest⟩ := clock_parameter hn₁ hu₀ hu₁
  have hz₀ : 0 ≤ z := (by positivity : 0 ≤ u / 2).trans hz.1
  have hExp : ∀ v, expTest v = clockTest n z (v i) := fun v => htest (v i)
  let ν := omegaMeasure.withDensity fun w => ENNReal.ofReal (density w)
  obtain ⟨hInt, hModel, hν⟩ := model_transform ν i hu₀ hMass
  let _ : IsFiniteMeasure ν := ⟨hν.trans_lt ENNReal.ofReal_lt_top⟩
  refine ⟨hz, hzu, hExp, hInt, ?_⟩
  let lam : ℝ := flowLambda L β
  let ε := B * lam ^ e / z ^ 2
  let χ := fun w : Frequency => clockRadialKernel z (profilePsi w)
  let j₀ := Auxiliary170.half (pos i)
  have hj₀ : Auxiliary170.odd j₀ = pos i := odd_half (hodd i).1
  let J : Finset (Fin k) := if u = 0 then ∅ else {j₀}
  let ab : Fin k → ℕ := a ∘ Auxiliary170.even
  let bb : Fin k → ℕ := a ∘ Auxiliary170.odd
  let test : Fin k → ℕ → ℝ≥0 := fun j v => if j = j₀ then (clockTest n z v).toNNReal else 1
  have hzero (h : u = 0) : z = 0 := by simp [z, h]
  have htest₀ (v : ℕ) : 0 ≤ clockTest n z v := by rw [← htest]; positivity
  have htest₁ (v : ℕ) : clockTest n z v ≤ 1 := by
    rw [← htest, Real.exp_le_one_iff]
    exact mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hu₀) (div_nonneg (Nat.cast_nonneg _) hn.le)
  have hsum : ∑ j, (ab j + bb j) = ∑ v, a v := by
    have hp := Auxiliary170.prod_pairs (fun v => Multiplicative.ofAdd (a v))
    simpa only [toAdd_prod, toAdd_mul, toAdd_ofAdd, ab, bb, Function.comp_apply]
      using congrArg Multiplicative.toAdd hp.symm
  have hmarked (j : Fin k) (hj : j ∈ J) : j = j₀ ∧ u ≠ 0 := by
    by_cases h : u = 0
    · simp [J, h] at hj
    · exact ⟨by simpa [J, h] using hj, h⟩
  have hadj (j : Fin k) (hj : j ∈ J) :
      ab j = 0 ∧ ab (j + 1) = 0 ∧ bb j = 0 ∧ j + 1 ∉ J := by
    obtain ⟨rfl, hu'⟩ := hmarked j hj
    refine ⟨?_, ?_, ?_, ?_⟩
    · apply hneigh i (Auxiliary170.even j₀) (Auxiliary170.even j₀)
      exact Or.inr (congrArg (fun v => (Auxiliary170.even j₀, v)) ((rotate_even j₀).trans hj₀))
    · apply hneigh i (Auxiliary170.odd j₀) (Auxiliary170.even (j₀ + 1))
      apply Or.inl
      exact Prod.ext hj₀ (rotate_odd j₀)
    · exact (congrArg a hj₀).trans (hodd i).2
    · have : NeZero (2 * k) := ⟨by omega⟩
      have hne : j₀ + 1 ≠ j₀ := by
        intro h
        have hz : (1 : Fin k) = 0 := add_left_cancel (h.trans (add_zero j₀).symm)
        have hv := congrArg Fin.val hz
        rw [Fin.val_one', Nat.mod_eq_of_lt (by omega : 1 < k)] at hv
        exact Nat.one_ne_zero hv
      simpa [J, hu'] using hne
  have ht_le (j : Fin k) (v : ℕ) : test j v ≤ 1 := by
    by_cases hj : j = j₀
    · simpa [test, hj] using Real.toNNReal_mono (htest₁ v)
    · simp [test, hj]
  have ht_one (j : Fin k) (hj : j ∉ J) (v : ℕ) : test j v = 1 := by
    by_cases h : u = 0
    · simp [test, hzero h, clockTest]
    · have hj' : j ≠ j₀ := by simpa [J, h] using hj
      simp [test, hj']
  have hclose (j : Fin k) (hj : j ∈ J) (θ : UnitAddTorus (Fin 6))
      (hθ : torusFreqNorm θ * corrLength L β ≤ lam ^ (-0.000001 : ℝ)) :
      ‖clusterInner L β (normalizedMark L β θ)
        (markedBlock L β (fun η _ x y => ((test j (pivotalDist η x y) : ℝ) : ℂ))
          (normalizedMark L β θ)) -
        ((profilePsi (WithLp.toLp 2 (fun l => 2 * Real.pi * corrLength L β *
          ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ l)).val))) ^ 2 *
          χ (WithLp.toLp 2 (fun l => 2 * Real.pi * corrLength L β *
            ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ l)).val))) : ℝ) : ℂ)‖ ≤ ε := by
    obtain ⟨rfl, hu'⟩ := hmarked j hj
    have hu_pos : 0 < u := lt_of_le_of_ne hu₀ hu'.symm
    have hz' : z ∈ Set.Ioc (0 : ℝ) (1 / 2) :=
      ⟨(div_pos hu_pos (by norm_num)).trans_le hz.1, hz.2.trans hu₁⟩
    have hb := (block L (by omega) T hStanding hStop β hβ hs hT θ
      (by convert hθ using 2; norm_num) z (Or.inl hz')).2.1 hz'
    simpa only [test, ite_true, Real.coe_toNNReal _ (htest₀ _), clock_test_cast,
      χ, profile_at_frequency] using hb
  have hχm : Measurable χ := by
    change Measurable (fun w => (1 + z * profilePsi w)⁻¹)
    exact (measurable_const.add (measurable_const.mul psi_measurable)).inv
  have hcount := hsum.trans_le hamax
  have hlen : 4 * (∑ j, (ab j + bb j)) + 1408 ≤ 2 * k := by omega
  have hε₀ : 0 ≤ ε := div_nonneg (mul_nonneg hB.le (Real.rpow_nonneg hlam.le _)) (sq_nonneg _)
  have herr := (hTrace ab bb J test (fun j => ⟨ha _, ha _⟩) hcount
    hlen (by by_cases h : u = 0 <;> simp [J, h]) hadj ht_le ht_one ε (fun _ => χ)
    hε₀
    (fun _ _ => ⟨hχm, fun w => kernel_bounds hz₀ (psi_nonneg w)⟩) hclose).2.2.2.1
  have hdegree (v : Fin (2 * k)) :
      (if (ContactGraph.cycle k).odd v then bb (Auxiliary170.half v) else ab (Auxiliary170.half v)) = a v := by
    split
    · rename_i hv
      exact congrArg a (odd_half hv)
    · rename_i hv
      have hv' : v.val % 2 ≠ 1 := by simpa [ContactGraph.cycle] using hv
      apply congrArg a
      exact Fin.ext (by dsimp [Auxiliary170.even, Auxiliary170.half]; omega)
  have hAlt : alternating (readTest (fun _ _ => 1) (fun v => ENNReal.ofReal (expTest v))) =
      alternatingCycleMeasure L β k a (fun v w => ↑(test (Auxiliary170.half v) w)) := by
    change exposureIe L β g root a _ = _
    unfold alternatingCycleMeasure
    congr 1
    funext η _ ℓ _
    simp only [readTest, one_mul]
    let F := fun v : Fin (2 * k) => if v.val % 2 = 1 then
      (test (Auxiliary170.half v) (pivotalDist (η v) (ℓ ((finRotate (2 * k)).symm v)).2 (ℓ v).1) : ℝ≥0∞)
      else 1
    change ENNReal.ofReal (expTest (N η ℓ)) = ∏ v, F v
    rw [Finset.prod_eq_single (pos i : Fin (2 * k)) (f := F)]
    · have hpar : (pos i).val % 2 = 1 := by
        exact beq_iff_eq.mp (hodd i).1
      simp only [F, hpar, ite_true, test, j₀]
      rw [hExp]
      rfl
    · intro v _ hv
      by_cases hv' : v.val % 2 = 1
      · have hoddv : (ContactGraph.cycle k).odd v = true := by simp [ContactGraph.cycle, hv']
        have hne : Auxiliary170.half v ≠ j₀ := by
          intro eq
          exact hv ((odd_half hoddv).symm.trans ((congrArg Auxiliary170.odd eq).trans hj₀))
        simp [F, hv', test, hne]
      · simp [F, hv']
    · exact fun h => (h (Finset.mem_univ _)).elim
  have hMarks (w : Frequency) :
      (∏ j, (if ab j = 0 then 1 else if ab j = 1 then profilePsi w else profilePsi w + 2 * profilePsi w ^ 2) *
        (if bb j = 0 then 1 else if bb j = 1 then profilePsi w else profilePsi w + 2 * profilePsi w ^ 2)) =
      ∏ v, clockMarkWeight ⟨a v, Nat.lt_succ_of_le (ha v)⟩ (profilePsi w) := by
    let W := fun v : Fin (2 * k) => clockMarkWeight ⟨a v, Nat.lt_succ_of_le (ha v)⟩ (profilePsi w)
    change _ = ∏ v, W v
    refine Eq.trans ?_ (Auxiliary170.prod_pairs W).symm
    exact Finset.prod_congr rfl fun j _ => congrArg₂ (· * ·) (mark_weight (ha _) _) (mark_weight (ha _) _)
  have hProd (w : Frequency) : (∏ _ ∈ J, χ w) = χ w := by
    by_cases h : u = 0
    · simp [J, h, χ, hzero h, clockRadialKernel]
    · simp [J, h]
  have hd₀ (w : Frequency) : 0 ≤ density w := by
    apply mul_nonneg (pow_nonneg (psi_nonneg w) _)
    apply Finset.prod_nonneg
    intro v _
    rw [← mark_weight (ha v)]
    have hp := psi_nonneg w
    split_ifs <;> positivity
  have hdM : Measurable density := by
    apply (psi_measurable.pow_const (2 * k)).mul
    apply Finset.measurable_prod
    intro v _
    rw [show (fun w => clockMarkWeight ⟨a v, Nat.lt_succ_of_le (ha v)⟩ (profilePsi w)) =
      fun w => if a v = 0 then 1 else if a v = 1 then profilePsi w else profilePsi w + 2 * profilePsi w ^ 2
      from funext (fun w => (mark_weight (ha v) _).symm)]
    split_ifs
    · exact measurable_const
    · exact psi_measurable
    · exact psi_measurable.add (measurable_const.mul (psi_measurable.pow_const _))
  have hν_eq : (∫ w, χ w ∂ν) = ∫ w, density w * χ w ∂omegaMeasure := by
    rw [show ν = omegaMeasure.withDensity (fun w => ↑(density w).toNNReal) from rfl,
      integral_withDensity_eq_integral_smul hdM.real_toNNReal]
    exact integral_congr_ae (Eventually.of_forall fun w => by
      change (↑(density w).toNNReal : ℝ) * χ w = density w * χ w
      rw [Real.coe_toNNReal _ (hd₀ w)])
  have hTraceBound : |alternating (readTest (fun _ _ => 1) (fun v => ENNReal.ofReal (expTest v))) -
      (∫ w, χ w ∂ν)| ≤ Ct rank * (ε + lam ^ (0.000002 : ℝ)) := by
    rw [hAlt, hν_eq]
    have hdeg : (fun v : Fin (2 * k) => if (ContactGraph.cycle k).odd v then
      bb ⟨v.val / 2, by omega⟩ else ab ⟨v.val / 2, by omega⟩) = a := funext hdegree
    simp only [rank, hdeg, hMarks, hProd] at herr
    exact herr
  have ha₂ := (pow_pos ha'.1 2).le
  have hTrace' := hTraceBound.trans (mul_le_mul (hDt rank)
    (trace_error ha' hu hz hB.le hlam hlam₁ (min_le_left _ _) (min_le_right _ _))
    (add_nonneg hε₀ (Real.rpow_nonneg hlam.le _)) hD.le)
  have hν' : (ν Set.univ).toReal ≤ M := by
    simpa [ENNReal.toReal_ofReal hM.le] using ENNReal.toReal_mono ENNReal.ofReal_ne_top hν
  have hModel' : |(∫ w, χ w ∂ν) - (∫ v, Real.exp (-u * v i) ∂π)| ≤ M / n := by
    rw [hModel]
    refine (kernel_integral_error ν hz₀ hz.2).trans ?_
    have hu₂ : u ^ 2 ≤ 1 := by nlinarith [mul_nonneg hu₀ (sub_nonneg.mpr hu₁)]
    calc
      _ ≤ (1 / n) * M := mul_le_mul
        (hzu.trans (div_le_div_of_nonneg_right hu₂ hn.le)) hν' ENNReal.toReal_nonneg (by positivity)
      _ = _ := by ring
  refine (abs_sub_le _ (∫ w, χ w ∂ν) _).trans ?_
  refine (add_le_add hTrace' hModel').trans ?_
  have hC₁ : D * (4 * B + 1) ≤ C := le_add_of_nonneg_right hM.le
  have hC₂ : M ≤ C := le_add_of_nonneg_left (mul_nonneg hD.le (by positivity))
  rw [show D * ((4 * B + 1) * (lam ^ c / a' ^ 2)) =
    D * (4 * B + 1) * lam ^ c / a' ^ 2 by ring]
  exact add_le_add (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hC₁ (Real.rpow_nonneg hlam.le _)) ha₂)
    (div_le_div_of_nonneg_right hC₂ hn.le)

end Z6
