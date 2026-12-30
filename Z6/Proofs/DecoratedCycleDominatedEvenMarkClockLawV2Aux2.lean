module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec7
public import Z6.External.Russo

import all Z6.Proofs.ClockGenuineTwoContactPathIdentity
import all Z6.Proofs.ClockOrderedContactSwitching
import Z6.Proofs.ClockTestedTwoContactBlockProfile
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Assembly.PhiBounds
import Z6.Assembly.TwoPointDerivPivotal
import Z6.Evolution.SwitchingLemma
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import all Z6.Proofs.DecoratedCycleDominatedEvenMarkClockLawOfInputsAux3
import all Z6.Proofs.DecoratedCycleDominatedEvenMarkClockLawOfInputsAux4
import all Z6.Proofs.DecoratedCycleDominatedEvenMarkClockLawOfInputsAux7
import Z6.Proofs.FiniteDecoratedCycleCatalogueBoundsAux
/-! clk:cycle-law -/
public section

open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology Pointwise ComplexConjugate BigOperators

namespace Z6
open Auxiliary2131.DecoratedCycleDominatedEvenMarkClockLawPartB
theorem decorated_cycle_dominated_even_mark_clock_law_partB_p2364_of_inputs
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
    (_h_decorated_cycle_alternating_one_coordinate_transform : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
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
            let _genuine := exposureG L β g root a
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
    (h_decorated_cycle_genuine_geometric_clock_profile : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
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
            let clockProduct (z : Fin d → ℝ) (v : Fin d → ℕ) :=
              ∏ i, clockTest n (z i) (v i)
            ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc 0 (1 / 2)) →
              let model (w : EuclideanSpace ℝ (Fin 6)) :=
                density w * ∏ i, clockRadialKernel (z i) (profilePsi w)
              Integrable model omegaMeasure ∧
              |genuine (readTest (fun _ _ => 1) (fun v => ENNReal.ofReal (clockProduct z v))) -
                (∫ w, model w ∂omegaMeasure)| ≤ C * flowLambda L β ^ c)
    (h_clock_even_spectator_dominated_cycle_comparison : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (_hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ γ₀ > (0 : ℝ),
    ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ c > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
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
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
        ∀ l : Fin g.n, g.odd l = false → 0 < a l →
        ∀ cap : Finset Site → (Fin (a l) → Site) → ℝ≥0,
          (∀ A v, cap A v ≤ 1) →
          (∀ A v t, cap (t +ᵥ A) (fun j => t + v j) = cap A v) →
          (∀ A B v, A ⊆ B → (∀ i, v i ∈ A) → cap A v ≤ cap B v) →
        let G := exposureG L β g root a
        let I := exposureIe L β g root a
        let Iall := exposureIall L β g root a
        let capTest (F : LabelledTest g a) : LabelledTest g a :=
          fun η A ℓ v => (cap (A l) (v l) : ℝ≥0∞) * F η A ℓ v
        let cut := withCutoff L β g a γ
        let one : LabelledTest g a := fun _ _ _ _ => 1
        let small : LabelledTest g a := fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
        let Ebd := boundaryError L β g root a γ
        let Eid := identificationError L β g root a γ
        let Edel := deletionError L β g root a γ
        (∀ e ∈ [Ebd, Eid, Edel, G small, I small], 0 ≤ e ∧ e ≤ C * flowLambda L β ^ c) ∧
        0 ≤ I (cut (capTest one)) - Iall (cut (capTest one)) ∧
        I (cut (capTest one)) - Iall (cut (capTest one)) ≤ Edel ∧
        (0 ≤ G (capTest small) ∧ G (capTest small) ≤ G small) ∧
        (0 ≤ I (capTest small) ∧ I (capTest small) ≤ I small) ∧
        I (capTest one) - (I small + Edel + Eid) ≤ G (capTest one) ∧
        ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
          (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
          (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * k) (finRotate (2 * k) (testPos i))) →
          ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ N, F N ≤ 1) →
          ∀ b : (Fin g.m → Site × Site) → ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
            (∀ ℓ v, b ℓ v ≤ 1) →
          let test : LabelledTest g a := fun η _ ℓ v =>
            b ℓ v * F (fun j => pivotalDist (η (testPos j))
              (ℓ ((finRotate (2 * k)).symm (testPos j))).2 (ℓ (testPos j)).1)
          G (capTest test) ≤ I (capTest test) + Ebd + G small)
    (h_stopped_cycle_attachment_profiles : ∀ (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
    EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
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
       |(Φ β).toReal / phi L β θ ^ 2 - 1 - 2 * ψ β θ| + (err β θ).toReal ≤ C * d ^ (2 / 100000 : ℝ) ∧
    ‖p 1 - (ψ β θ : ℂ)‖ + ‖p 2 - (ψ β θ * (1 + 2 * ψ β θ) : ℝ)‖ ≤ C * d ^ (2 / 100000 : ℝ) ∧
    markVariance L β θ ≤ ENNReal.ofReal (C * d ^ (3 / 5 - 4 / 1000000 : ℝ))) ∧
    (∀ k : Fin 3 → UnitAddTorus (Fin 6), ∑ i, k i = 0 →
    (∀ i, torusFreqNorm (k i) * corrLength L β ≤ 2 * Ω) →
    let Q (b : ℝ≥0) := volumeBiasedComplex L b (fun _ A =>
      (normalizedVolume L b A : ℂ) * ∏ i, fourierMark (k i) A)
    Integrable (fun q => (normalizedVolume L β q.1 : ℂ) * ∏ i, fourierMark (k i) q.1)
      (rootedLaw L β) ∧
    ‖Q β - (∏ i, ψ β (k i) : ℝ)‖ ≤ C * d ^ (2 / 100000 : ℝ)) ∧
    let square (b : ℝ≥0) := ∑' (x : Fin 6 → ℤ) (y : Fin 6 → ℤ) (z : Fin 6 → ℤ),
      twoPoint L b x * twoPoint L b (y - x) * twoPoint L b (z - y) * twoPoint L b (-z)
    let Δ (b : ℝ≥0) := flowV L b ^ 2 * (square b).toReal / chiReal L b
    square β < ⊤ ∧ |Δ β / flowLambda L β - 1| ≤ C * d ^ (1 / 4000000 : ℝ))
    (h_alternating_marked_trace_profiles : ∀ (m : ℕ) (_inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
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
            let claim (insert : LabelledTest g a → LabelledTest g a)
                (m : Measure (EuclideanSpace ℝ (Fin 6)))
                (density' : EuclideanSpace ℝ (Fin 6) → ℝ) :=
              ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc 0 (1 / 2)) →
                let h (v : Fin d → ℕ) := ENNReal.ofReal (clockProduct z v)
                let model (w : EuclideanSpace ℝ (Fin 6)) :=
                  density' w * ∏ i, clockRadialKernel (z i) (profilePsi w)
                |genuine (insert (readTest (fun _ _ => 1) h)) - (∫ w, model w ∂m)| ≤
                  C * flowLambda L β ^ c ∧
                ∀ b : (Fin g.m → Site × Site) →
                    ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
                  (∀ ℓ v, b ℓ v ≤ 1) →
                  let F := insert (readTest b h)
                  |genuine F - alternating F| ≤ C * flowLambda L β ^ c
            ∀ (l : Fin g.n), g.odd l = false → 0 < a l →
              ∀ cap : Finset Site → (Fin (a l) → Site) → ℝ≥0,
                (∀ A v, cap A v ≤ 1) →
                (∀ A v t, cap (t +ᵥ A) (fun j => t + v j) = cap A v) →
                (∀ A B v, A ⊆ B → (∀ j, v j ∈ A) → cap A v ≤ cap B v) →
              let insertCap (F : LabelledTest g a) : LabelledTest g a := fun η A ℓ v =>
                (cap (A l) (v l) : ℝ≥0∞) * F η A ℓ v
              let diagonal (w : EuclideanSpace ℝ (Fin 6)) :=
                let θ : UnitAddTorus (Fin 6) :=
                  fun i => ((w i / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
                let u := normalizedMark L β θ
                let f := finLift fun A : Finset Site =>
                  (∑ v : Fin (a l) → A, (cap A (fun j => (v j).val) : ℝ)) /
                    zetaReal L β ^ (a l)
                (clusterInner L β u (fun A => (f A : ℂ) * u A)).re
              let domDensity (w : EuclideanSpace ℝ (Fin 6)) :=
                profilePsi w ^ (2 * k) * diagonal w *
                  ∏ i ∈ Finset.univ.erase l, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
              let Ω := flowLambda L β ^ (-(1 / 1000000 : ℝ))
              claim insertCap (omegaMeasure.restrict {w | ‖w‖ ≤ Ω}) domDensity := by
  obtain ⟨γ,hγ,H⟩ := h_clock_even_spectator_dominated_cycle_comparison
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨c,hc,t,ht,H⟩ := H γ hγ le_rfl
  obtain ⟨_,_,Ns,Hs⟩ := Auxiliary663.scales δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  obtain ⟨_,_,t',ht',H'⟩ := h_decorated_cycle_clock_mass_and_decreasing_comparison
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨u,hu₀,tu,htu,HU'⟩ := h_decorated_cycle_geometric_clock_transfer
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨p,hp₀,tp,htp,HP⟩ := h_decorated_cycle_genuine_geometric_clock_profile
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  let f (i : Fin (3*q+6)) (v : Fin (2*(i.val+1)) → Fin 3) :=
    ∫ w, profilePsi w ^ (2*(i.val+1)) * ∏ j, clockMarkWeight (v j) (profilePsi w) ∂omegaMeasure
  choose V hV using fun i => (Set.finite_range (f i)).bddAbove
  obtain ⟨V₀,hV₀⟩ := (Set.finite_range V).bddAbove
  have U := fun i : Fin (3*q+6) =>
    h_alternating_marked_trace_profiles (i.val+1) inferInstance Cb CopAbs δ (max 2 M_B) c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth
  choose tTrace htTrace HTrace using U
  let tAll := Finset.univ.inf' Finset.univ_nonempty tTrace
  have htAll : 0 < tAll := (Finset.lt_inf'_iff _).mpr (fun i _ => htTrace i)
  refine Exists.elim (clock_tested_two_contact_block_profile_of_inputs ?identity ?deriv ?thin
    stopped_middle h_stopped_cycle_attachment_profiles Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁
      rowLoss rowDecay rowWindow rowPower rowWidth) ?useBlock
  case' thin =>
    intro Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
    refine ⟨2/100000, by norm_num, fun M_B => ?_⟩
    obtain ⟨C, hC, Lm, Hm⟩ := thinning_mass δ M_B c₀ K K' hc₀ hc₀₁
    obtain ⟨τ₀, hτ₀, stopped⟩ := h_stopped_cycle_attachment_profiles Cb CopAbs δ (max 2 M_B)
      c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
    refine ⟨τ₀, hτ₀, ?_⟩
    intro τ hτ hτ' Kl rc rm rt Re ae rad thr cut CI Cweak Cop Cp Cm Cf
      cc pc tc pvc sc trc spc ec n hn
    obtain ⟨Cs, hCs, Ls, Hs⟩ := stopped τ hτ hτ' Kl n rc rm rt Re ae rad thr cut
      CI Cweak Cop Cp Cm Cf cc pc tc pvc sc trc spc ec hn
    obtain ⟨D,hD,N,H⟩ := thin (Cb := Cb) (Ca := CopAbs) (Kl := Kl) (Cop := Cop) hδ hc₀ hc₀₁ hC Hm hCs
    refine ⟨D,hD,max N Ls,?_⟩
    intro L hL T he hs
    apply H L (by omega) T he.1 hs he.2.2.2.2.1
    intro γ hγ h₁ h₂ θ hθ
    have hl := ((Hs L (by omega) T he γ hγ h₁ h₂).1 θ hθ).2.2.2.2.1
    exact le_trans (by
      apply le_add_of_le_of_nonneg _ ENNReal.toReal_nonneg
      apply le_add_of_le_of_nonneg _ (abs_nonneg _)
      apply le_add_of_le_of_nonneg _ (abs_nonneg _)
      exact le_add_of_nonneg_right (abs_nonneg _)) hl
  case identity =>
    intro L hL β hβ₀ hβ θ z hz hzn; have hswi := @switching_lemma_of_inputs (@twoPoint_deriv_pivotal) L hL
    have hc : Auxiliary678.Cuts L := fun v r _ ω hv hp p hpath hmono =>
      (Auxiliary652.Ordered.chain (show Auxiliary652.Ordered r 0 v ω from ⟨hv,hp,p,hpath,hmono⟩)).exists
    have hs : Auxiliary678.Switch L β := fun R hr f hf => ((@hswi β hβ₀ hβ).1 R hr f hf).2
    have hd : Auxiliary678.Pointwise L := fun b hb hsub x => ((@hswi b hb hsub).2.1 x).2
    exact ⟨Auxiliary678.path_finite hβ hc hs,Auxiliary678.formula hL hβ₀ hβ hc hs hd θ z hz hzn⟩
  case deriv =>
    intro cb co δ' c' K₁ K₂ hδ' hc' hc'' l d w p a; refine ⟨2/100000,by norm_num,fun M' => ?_⟩
    obtain ⟨t,ht,H⟩ := h_stopped_cycle_attachment_profiles cb co δ' (max 2 M') c' K₁ K₂ hδ' hc' hc'' l d w p a
    refine ⟨t,ht,?_⟩
    intro τ hτ hτ' k m h r N R A ρ T u i j s q v f b d e g t w x y hm
    obtain ⟨C,hC,N,H⟩ := H τ hτ hτ' k m h r N R A ρ T u i j s q v f b d e g t w x y hm
    refine ⟨2*C,by positivity,max N 1,?_⟩; intro L hl T he _ β hb ht hu θ hθ
    have hL : 1 ≤ L := by omega
    have hp := Auxiliary501.pos_of_entry hL (by linarith [show 0 ≤ entryS0 L from sq_nonneg _]) β.coe_nonneg
    have hlam := flowLambda_pos hL hp (by simpa using hb)
    have Hθ := (H L (by omega) T he β hb ht hu).1 θ
      (hθ.trans (le_mul_of_one_le_left (Real.rpow_nonneg hlam.le _) (by norm_num)))
    have herror := Hθ.2.2.2.2.1
    simp only [Real.toNNReal_coe] at herror
    have h := derivative_profile_at hL hb hp Hθ.2.1
      (le_trans (le_add_of_nonneg_right (abs_nonneg _)) <|
        le_trans (le_add_of_nonneg_right (abs_nonneg _)) <|
        le_trans (le_add_of_nonneg_right ENNReal.toReal_nonneg) herror)
    simpa only [mul_assoc] using h
  case' useBlock => rintro b ⟨hb₀,HB⟩; obtain ⟨tb,htb,HB⟩ := HB M_B
  let e := min c (min u (min (b/3) 0.000002))
  have he₀ : 0 < e := by unfold e; positivity
  refine ⟨e,he₀,min (min t (min t' (min tp (min tu tb)))) tAll,by positivity,?_⟩
  intro τ hτ hτt Klook h r N R a₀ radius threshold cut CI Cweak Cop Cprofile Cmark Cform
    Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv m hm
  obtain ⟨hτt,hτTrace⟩ := le_min_iff.mp hτt
  obtain ⟨C,hC,N₀,HC⟩ := H τ hτ (le_min_iff.mp hτt).1 Klook m h r N R a₀ radius threshold
    cut CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv hm
  obtain ⟨_,_,N',HC'⟩ := H' τ hτ (le_min_iff.mp (le_min_iff.mp hτt).2).1 Klook m h r N R a₀ radius
    threshold cut CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv hm
  obtain ⟨hτp,hτu⟩ := le_min_iff.mp (le_min_iff.mp (le_min_iff.mp hτt).2).2; obtain ⟨hτu,hτb⟩ := le_min_iff.mp hτu
  obtain ⟨S,hS,Nb,hblk⟩ := HB τ hτ hτb Klook h r N R a₀ radius threshold cut CI Cweak Cop
    Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv m hm
  obtain ⟨Q,hQ,NQ,hcomp⟩ := HU' τ hτ hτu Klook h r N R a₀ radius threshold cut CI Cweak Cop
    Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv m hm
  obtain ⟨P,hP,NP,hprof⟩ := HP τ hτ hτp Klook h r N R a₀
    radius threshold cut CI Cweak Cop Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv m hm
  choose Bt hBt Ut HUt using fun i => HTrace i τ hτ
    (hτTrace.trans (Finset.inf'_le _ (Finset.mem_univ i))) Klook m h r N R a₀ radius threshold cut CI Cweak Cop
    Cprofile Cmark Cform Ccut Cpair Ctail Cpiv Csrc Crow Csplit Cenv hm
  obtain ⟨D,hD⟩ := (Set.finite_range Bt).bddAbove
  obtain ⟨M,hM⟩ := (Set.finite_range Ut).bddAbove
  have hBD (i) : Bt i ≤ D := hD (Set.mem_range_self i)
  have hD₀ := (hBt 0).trans_le (hBD 0)
  let Bx := |V₀| + P + 3*C + D*(4*S+1) + 2
  have hBx : 0 < Bx := by unfold Bx; positivity
  refine ⟨7*C+Q+D*(4*S+1)+Bx*(3/2),by positivity,Nb + NQ + NP + M + N' + N₀ + Ns,?_⟩
  intro L hL T he hs hv hloss β hb htime hu k inst hk hkq
  obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne k)
  let i : Fin (3*q+6) := ⟨j,by omega⟩; let k := j+1
  intro g root a ha h₂ h₄ d pos hd hp hne hsep n Nread readTest genuine alternating clockProduct claim l hl hmark cap hcap
    htr hmono insertCap diagonal domDensity Ω
  have hblock : Auxiliary727.Block L β (S * flowLambda L β ^ b) := fun θ hθ z hz =>
    (hblk L (by omega) T he hs β hb htime hu θ hθ z (.inl hz)).2.1 hz
  specialize hcomp L (by omega) T he hs hv hloss β hb htime hu k hk hkq a ha h₂ h₄ d pos hd hp hne hsep
  have hzero := (hprof L (by omega) T he hs hv hloss β hb htime hu k hk hkq
    a ha h₂ h₄ d pos hd hp hne hsep 0 (fun _ => ⟨le_rfl,by simp⟩)).2
  have hcat : (∫ w, profilePsi w ^ (2*k) *
      ∏ i, clockMarkWeight ⟨a i,Nat.lt_succ_of_le (ha i)⟩ (profilePsi w) ∂omegaMeasure) ≤ V₀ := by
    exact (hV i (Set.mem_range_self (fun t => ⟨a t,Nat.lt_succ_of_le (ha t)⟩))).trans (hV₀ (Set.mem_range_self i))
  have H₀ := (HUt i L ((hM (Set.mem_range_self i)).trans (by omega)) T he β hb htime hu).1
  have hTrace : Trace L β k (Bt i) := fun a b J t h₁ h₂ h₃ h₄ h₅ h₆ h₇ ε p hp h₈ h₉ =>
    (H₀ a b J t h₁ h₂ h₃ h₄ h₅ h₆ h₇ ε p hp h₈ h₉).2.2.2.2
  obtain ⟨finG,finI,_⟩ := HC' L (by omega) T he hs β hb htime hu k hk hkq a ha h₂ h₄ d pos hd hp hne hsep
  obtain ⟨hlam,hlam',hn,_⟩ := Hs L (by omega) T he.1 β hb htime hu
  obtain ⟨herr,_,_,_,_,hmass,hdec⟩ := HC L (by omega) T (relax he le_rfl)
    hs β hb htime hu k hk hkq a ha h₂ h₄ l hl hmark cap hcap htr hmono
  have hbd := (herr (boundaryError L β g root a γ) (.head _)).2
  have hsm := (herr (genuine (Auxiliary457.small L β g a γ)) (by simp [genuine,g,root,k])).2
  intro z hz w model; obtain ⟨hanti,hle⟩ := decreasing hn hz
  have hup (b : Auxiliary663.Contacts g → Auxiliary663.Marks (g := g) a → ℝ≥0∞) (hb : ∀ ℓ v, b ℓ v ≤ (1 : ℝ≥0∞)) :
      genuine (insertCap (readTest b w)) - alternating (insertCap (readTest b w)) ≤ 2 * C * flowLambda L β ^ c := by
    exact (sub_le_iff_le_add'.mpr ((hdec d pos hd hp hne hsep w hanti hle b hb).trans (by
      rw [add_assoc, mul_assoc (2 : ℝ) C, two_mul (C * _)]
      exact add_le_add le_rfl (add_le_add hbd hsm))))
  let V := insertCap (readTest (fun _ _ => 1) w)
  have tight (E : ℝ) (hlo : alternating V - genuine V ≤ E) (he' : 0 ≤ E)
      (b : Auxiliary663.Contacts g → Auxiliary663.Marks (g := g) a → ℝ≥0∞) (hB : ∀ ℓ v, b ℓ v ≤ (1 : ℝ≥0∞)) :
      |genuine (insertCap (readTest b w)) - alternating (insertCap (readTest b w))| ≤
        E + 2 * C * flowLambda L β ^ c := by
    have hV : ∀ η Y ℓ v, V η Y ℓ v ≤ 1 := fun _ _ _ _ =>
      mul_le_one' (by exact_mod_cast hcap _ _) (mul_le_one' le_rfl (hle _))
    have hm : ∀ Y ℓ v, Measurable (fun ξ => V ξ Y ℓ v) := fun _ ℓ _ =>
      measurable_const.mul (clock_meas pos w ℓ)
    have heq (b : Auxiliary663.Contacts g → Auxiliary663.Marks a → ℝ≥0∞) :
        (fun η Y ℓ v => b ℓ v * V η Y ℓ v) = insertCap (readTest b w) := by
      funext η Y ℓ v
      simp only [V, insertCap, readTest, one_mul]
      ac_rfl
    simpa only [heq] using labels_abs_bound V hV hm finG finI he' hlo
      (fun b hb => by simpa only [heq] using hup b hb) b hB
  let x := flowLambda L β ^ e; have hx : 0 < x := Real.rpow_pos_of_pos hlam _
  have hxc : flowLambda L β ^ c ≤ x := Real.rpow_le_rpow_of_exponent_ge hlam hlam' (min_le_left _ _)
  have hem : e ≤ min (b/3) 0.000002 := (min_le_right _ _).trans (min_le_right _ _)
  have hxd := Real.rpow_le_rpow_of_exponent_ge hlam hlam' (hem.trans (min_le_right _ _))
  have hx1 : x ≤ 1 := Real.rpow_le_one hlam.le hlam' he₀.le
  let W (y : Fin d → ℝ) := insertCap (readTest (fun _ _ => 1) (fun v => ENNReal.ofReal (clockProduct y v)))
  let G (y) := genuine (W y)
  let A (y) := alternating (W y)
  let μ := omegaMeasure.restrict {w | ‖w‖ ≤ Ω}
  let J (y : Fin d → ℝ) := ∫ w, radial domDensity y w ∂μ; let E := D*(4*S+1)*x
  let t₀ := x/2
  have hcut : S * flowLambda L β ^ b ≤ (4*S*x) * t₀^2 := by
    have hcub : flowLambda L β ^ b ≤ x^3 := by
      unfold x; rw [← Real.rpow_mul_natCast hlam.le]
      refine Real.rpow_le_rpow_of_exponent_ge hlam hlam' ?_; push_cast; linarith only [hem.trans (min_le_left _ _)]
    exact (mul_le_mul_of_nonneg_left hcub hS.le).trans_eq (by unfold t₀; ring)
  have mono (u v : Fin d → ℝ) (hu : ∀ i, Auxiliary727.Small (u i)) (hv : ∀ i, Auxiliary727.Small (v i)) (h : u ≤ v) : A v ≤ A u := by
    have hle₁ : ∀ η Y ℓ b, W u η Y ℓ b ≤ 1 := fun _ _ _ _ =>
      mul_le_one' (by exact_mod_cast hcap _ _) (mul_le_one' le_rfl ((decreasing hn hu).2 _))
    have hle₂ : ∀ η Y ℓ b, W v η Y ℓ b ≤ W u η Y ℓ b := fun _ _ _ _ =>
      mul_le_mul_right (mul_le_mul_right (product_mono hn hv h _) _) _
    exact (exposure_order hb hle₁ hle₂ finG finI).2
  have hcx := mul_le_mul_of_nonneg_left hxc hC.le
  let F : LabelledTest g a := fun _ Y _ b => (cap (Y l) (b l) : ℝ≥0∞)
  have hF : ∀ η Y ℓ b, F η Y ℓ b ≤ 1 := fun _ _ _ _ => by unfold F; exact_mod_cast hcap _ _
  have hw₀ : W 0 = F := by funext η Y ℓ b; simp [W,F,insertCap,readTest,clockProduct,clockTest]
  have hzeroGap : alternating F - genuine F ≤ 3*C*x := by
    have hid := (herr (identificationError L β g root a γ) (by simp [g,root,k])).2
    have hdel := (herr (deletionError L β g root a γ) (by simp [g,root,k])).2
    have hi := (herr (alternating (fun _ Y _ _ => if cutoffWeight L β g γ Y = 0 then 1 else 0))
      (by simp [alternating,g,root,k])).2
    simp only [mul_one] at hmass
    exact (sub_le_comm.mp hmass).trans ((add_le_add (add_le_add hi hdel) hid).trans (by linarith only [hcx]))
  let U := readTest (fun _ _ => 1) w
  have hw (b) (hb : ∀ ℓ v, b ℓ v ≤ (1 : ℝ≥0∞)) :
      alternating (readTest b w) - genuine (readTest b w) ≤ Q*x := by
    have he' : e ≤ u := (min_le_right _ _).trans (min_le_left _ _)
    rw [← neg_sub]
    exact (neg_le_abs _).trans ((hcomp z hz b hb).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hlam hlam' he') hQ.le))
  have hgap : A z - G z ≤ (5*C+Q)*x := by
    have hw : alternating U - genuine U ≤ Q*x := hw _ (fun _ _ => le_rfl)
    have hU : ∀ η Y ℓ b, U η Y ℓ b ≤ 1 := fun _ _ _ _ => mul_le_one' le_rfl (hle _)
    have hid : A z - G z ≤ _ := lower hb γ hF hU (fun _ _ _ => measurable_const)
      (fun _ ℓ _ => clock_meas pos w ℓ) finG finI
    have hmix : genuine (withCutoff L β g a γ (unionTest F U)) ≤
        alternating (unionTest F U) + boundaryError L β g root a γ := by
      have hv : ∀ η Y ℓ v, unionTest F U η Y ℓ v ≤ 1 := fun η Y ℓ v =>
        (add_le_add le_rfl (mul_le_of_le_one_right' (hU η Y ℓ v))).trans_eq (add_tsub_cancel_of_le (hF η Y ℓ v))
      have hc : alternating (withCutoff L β g a γ (unionTest F U)) ≤ alternating (unionTest F U) :=
        (exposure_order hb hv (fun _ _ _ _ => mul_le_of_le_one_left' (Auxiliary164.cutoffWeight_le_one ..)) finG finI).2
      refine le_trans ?_ (add_le_add hc le_rfl)
      simpa [U, readTest, Nread, one_mul] using joint_cutoff_upper hb γ root l rfl cap hcap htr hmono pos w hanti hle finI
    exact hid.trans (by linarith only [hzeroGap,hw,hmix,hbd,hsm,hcx])
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have data (y : Fin d → ℝ) (hy : ∀ i, Auxiliary727.Small (y i)) (hty : ∀ i, y i ≠ 0 → t₀ ≤ y i) :
      Integrable (radial domDensity y) μ ∧ |A y - J y| ≤ E := by
    have hε : 0 ≤ 4*S*x := by positivity
    have htst := trace hTrace hb hζ hn hk ha h₄
      (pos := pos) hd ⟨hp,hne,hsep⟩ l hl hmark cap hcap htr y hy hε
      (fun i hi => Auxiliary727.diagonal hn hblock hε hcut (half_pos hx) (hy i) (hty i hi))
    exact ⟨htst.1,(htst.2.trans (mul_le_mul (hBD i) (add_le_add le_rfl hxd)
      (by positivity) hD₀.le)).trans_eq (by unfold E; ring)⟩
  have hρ : ∀ w, 0 ≤ domDensity w := dpos hb hζ ha l cap
  have hG : genuine F ≤ |V₀| + P := by
    have hm₁ : genuine F ≤ genuine (fun _ _ _ _ => 1) := (exposure_order hb (fun _ _ _ _ => le_rfl) hF finG finI).1
    simp only [Pi.zero_apply,clockTest,RCLike.ofReal_real_eq_id,id_eq,zero_div,sub_zero,one_pow,
      Finset.prod_const_one,ENNReal.ofReal_one,clockRadialKernel,zero_mul,add_zero, inv_one,mul_one] at hzero
    have hP' := mul_le_of_le_one_right hP.le (Real.rpow_le_one hlam.le hlam' hp₀.le)
    exact hm₁.trans (by linarith only [(abs_le.mp hzero).2,hP',hcat,le_abs_self V₀])
  have hE' := mul_le_of_le_one_right (by positivity : 0 ≤ D*(4*S+1)) hx1
  have hbA : A 0 + E ≤ Bx := by
    unfold A E Bx; rw [hw₀]; linarith only [hG,hE',hzeroGap,mul_le_of_le_one_right hC.le hx1]
  have hi : |A z - J z| ≤ E + Bx * (3*t₀) := sandwich (t := t₀) mono hρ hbA hd (half_pos hx) (by unfold t₀; linarith only [hx1]) data z hz
  unfold t₀ at hi; have hh := tight _ hgap (by positivity); constructor
  · refine (abs_sub_le (G z) (A z) (J z)).trans ?_
    exact (add_le_add (hh (fun _ _ => 1) (fun _ _ => le_rfl)) hi).trans (by unfold E; linarith only [hcx])
  · intro b hB; exact (hh b hB).trans (by linarith only [hcx,mul_pos hD₀ hx,mul_pos (mul_pos hD₀ hS) hx,mul_pos hBx hx])
end Z6
