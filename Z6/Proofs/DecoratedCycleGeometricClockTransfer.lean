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
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.External.Russo
public import Z6.Combinatorics.PivotalOrder
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux

/-!
# Geometric clock transfer on a decorated cycle

Conditional application of the monotone transfer theorem to the mass and decreasing comparison,
genuine second moment and alternating one-coordinate transform.
-/

public section

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem decorated_cycle_geometric_clock_transfer_of_inputs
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
    (h_decorated_cycle_genuine_clock_second_moment : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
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
    (h_decorated_cycle_alternating_one_coordinate_transform : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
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
                C * flowLambda L β ^ c / a' ^ 2 + C / n)
    (h_clock_monotone_measure_transfer : ∀ (k : ℕ) (C₀ : ℝ) (hC₀ : 0 ≤ C₀),
    ∃ C > (0 : ℝ), ∀ (Ω : Type*) [MeasurableSpace Ω],
      ∀ (μ ν : Measure (Ω × (Fin k → ℝ≥0))) [IsFiniteMeasure μ] [IsFiniteMeasure ν],
      ∀ (π : Measure (Fin k → ℝ≥0)) (ε : ℝ), 0 < ε → ε ≤ 1 →
      (∫⁻ s, ENNReal.ofReal (1 + ∑ i, ((s i : ℝ) ^ 3)) ∂π) ≤ ENNReal.ofReal C₀ →
      |μ.real Set.univ - ν.real Set.univ| ≤ C₀ * ε →
      (∀ (b : Ω → ℝ) (h : (Fin k → ℝ≥0) → ℝ),
        Measurable b → Measurable h → Antitone h →
        (∀ x, b x ∈ Set.Icc 0 1) → (∀ s, h s ∈ Set.Icc 0 1) →
        (∫ p, b p.1 * h p.2 ∂μ) - (∫ p, b p.1 * h p.2 ∂ν) ≤ C₀ * ε) →
      (∀ i : Fin k,
        (∫⁻ p, ENNReal.ofReal ((p.2 i : ℝ) ^ 2) ∂μ) ≤
          (∫⁻ s, ENNReal.ofReal ((s i : ℝ) ^ 2) ∂π) + ENNReal.ofReal (C₀ * ε)) →
      (∀ i : Fin k, ∀ a' ∈ Set.Ioc (0 : ℝ) (1 / 4),
        ∀ a : ℝ, a = 0 ∨ a = a' ∨ a = 2 * a' →
        |(∫ p, Real.exp (-a * p.2 i) ∂ν) - (∫ s, Real.exp (-a * s i) ∂π)| ≤
          C₀ * ε / a' ^ 4) →
      ∀ (b : Ω → ℝ) (h : (Fin k → ℝ≥0) → ℝ),
        Measurable b → Measurable h →
        (∀ x, b x ∈ Set.Icc 0 1) → (∀ s, |h s| ≤ 1) →
        (∀ s t, |h s - h t| ≤ ∑ i, |(s i : ℝ) - t i|) →
        |(∫ p, b p.1 * h p.2 ∂μ) - (∫ p, b p.1 * h p.2 ∂ν)| ≤ C * ε ^ (1 / 16 : ℝ))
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
            let clockProduct (z : Fin d → ℝ) (v : Fin d → ℕ) :=
              ∏ i, clockTest n (z i) (v i)
            ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc 0 (1 / 2)) →
            ∀ b : (Fin g.m → Site × Site) →
                ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
              (∀ ℓ v, b ℓ v ≤ 1) →
              let F := readTest b (fun v => ENNReal.ofReal (clockProduct z v))
              |genuine F - alternating F| ≤ C * flowLambda L β ^ c := by
  obtain ⟨x, hx, tx, htx, mass⟩ :=
    h_decorated_cycle_clock_mass_and_decreasing_comparison Cb CopAbs δ M_B c₀ K K'
      hδ hc₀ hc₀₁ q hq rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨y, hy, ty, hty, square⟩ :=
    h_decorated_cycle_genuine_clock_second_moment Cb CopAbs δ M_B c₀ K K'
      hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨w, hw, tw, htw, laplace⟩ :=
    h_decorated_cycle_alternating_one_coordinate_transform Cb CopAbs δ M_B c₀ K K'
      hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  let p := min x (min y (min w 1))
  have hp : 0 < p := lt_min hx (lt_min hy (lt_min hw one_pos))
  refine ⟨p * (1 / 16), by positivity, min tx (min ty tw), lt_min htx (lt_min hty htw), ?_⟩
  intro τ hτ ht Klook rc rm rt Re ae radius threshold cut CI Cweak Cop Cprofile Cmark Cform
    cc cp ct cv cs cr csp cen profile hprofile
  obtain ⟨hτx, hτy, hτw⟩ := show τ ≤ tx ∧ τ ≤ ty ∧ τ ≤ tw by simpa only [le_min_iff] using ht
  obtain ⟨U, hU, Nu, hu⟩ := mass τ hτ hτx Klook profile rc rm rt Re ae radius threshold cut
    CI Cweak Cop Cprofile Cmark Cform cc cp ct cv cs cr csp cen hprofile
  obtain ⟨V, hV, Nv, hv⟩ := square τ hτ hτy Klook rc rm rt Re ae radius threshold cut
    CI Cweak Cop Cprofile Cmark Cform cc cp ct cv cs cr csp cen profile hprofile
  obtain ⟨W, hW, Nw, hw'⟩ := laplace τ hτ hτw Klook rc rm rt Re ae radius threshold cut
    CI Cweak Cop Cprofile Cmark Cform cc cp ct cv cs cr csp cen profile hprofile
  obtain ⟨D, hD, Nd, hd'⟩ := Auxiliary663.scales δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  let B := U + V + (W + W * D)
  have huB : U ≤ B := le_add_of_le_of_nonneg (le_add_of_nonneg_right hV.le) (by positivity)
  choose C hC htransfer using fun d => h_clock_monotone_measure_transfer d B (hU.le.trans huB)
  obtain ⟨j, -, hj⟩ := Finset.exists_max_image (Finset.range 4) C (by decide)
  refine ⟨C j, hC j, max (max Nu Nv) (max Nw Nd), ?_⟩
  intro L hL T history stopped variance losses β hb hs htβ
  obtain ⟨hl, hl1, hn, hinv⟩ := hd' L (by omega) T history.1 β hb hs htβ
  have he : 0 < flowLambda L β ^ p := Real.rpow_pos_of_pos hl _
  have he1 : flowLambda L β ^ p ≤ 1 := Real.rpow_le_one hl.le hl1 hp.le
  obtain ⟨eu, ev, ew⟩ := Auxiliary663.errors (x := x) (y := y) (z := w) hl hl1 hinv hD hU hV hW
  intro k hk hk1 hk2 g root a ha ha1 ha2 d pos hd hpos hneigh hsep n N readTest genuine
    alternating clockProduct z hz b hb1 F
  obtain ⟨mG, mA, hπ, hmass, hdec⟩ :=
    hu L (by omega) T history stopped β hb hs htβ k hk1 hk2 a ha ha1 ha2
      d pos hd hpos hneigh hsep
  have hsq := hv L (by omega) T history stopped variance losses β hb hs htβ k hk1 hk2
    a ha ha1 ha2 d pos hd hpos hneigh hsep
  have hexp := hw' L (by omega) T history stopped variance losses β hb hs htβ k hk1 hk2
    a ha ha1 ha2 d pos hd hpos hneigh hsep
  have hN (ℓ) : Measurable fun ξ => N ξ ℓ :=
    Auxiliary663.read_measurable (g := g) pos
      (fun i => (ℓ ((finRotate (2 * k)).symm (pos i))).2) (fun i => (ℓ (pos i)).1)
  rw [Real.rpow_mul hl.le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (hj d (Finset.mem_range.mpr (by omega)))
    (Real.rpow_nonneg he.le _))
  refine Auxiliary663.transfer hb root a hn N hN _ he he1 (htransfer d) mG mA
    (hπ.trans (ENNReal.ofReal_le_ofReal huB)) (hmass.trans eu) ?_ ?_ ?_ z hz b hb1
  · intro h hanti hle b' hb'
    exact (hdec h hanti hle b' hb').trans (add_le_add_right eu _)
  · intro i
    obtain ⟨hi, -, -, hfin, -, -, hbound⟩ := hsq i
    exact ⟨hi, hfin, hbound.trans (add_le_add_right ev _)⟩
  · intro i t ht' u hu'
    exact (hexp i t ht' u hu').2.2.2.2.trans (ew t ht')

end Z6
