module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec10
public import Z6.Defs.Sec7
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.ClockCycleErrorsHolomorphicOnFilterDiskAux
import Z6.Proofs.TripleContactPairMoments

/-!
# Cycle errors on the filter disk

The real cycle law at zero gives both comparisons and integrability for the base and capped
models. The universal polynomial estimate uses only the given coefficient bounds.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
open Auxiliary2986.ClockCycleErrorsHolomorphicOnFilterDisk

-- The real law at zero already supplies the finite masses and comparisons, and the polynomial and
-- holomorphy arguments use direct domination.
set_option linter.unusedVariables false in
theorem clock_cycle_errors_holomorphic_on_filter_disk_alt_of_inputs
    (h_decorated_cycle_clock_law : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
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
            let clockProduct (z : Fin d → ℝ) (v : Fin d → ℕ) :=
              ∏ i, clockTest n (z i) (v i)
            let claim (insert : LabelledTest g a → LabelledTest g a)
                (m : Measure (EuclideanSpace ℝ (Fin 6)))
                (density' : EuclideanSpace ℝ (Fin 6) → ℝ) :=
              ∀ z : Fin d → ℝ, (∀ i, z i ∈ Set.Icc 0 (1 / 2)) →
                let h (v : Fin d → ℕ) := ENNReal.ofReal (clockProduct z v)
                let model (w : EuclideanSpace ℝ (Fin 6)) :=
                  density' w * ∏ i, clockRadialKernel (z i) (profilePsi w)
                Integrable model m ∧
                |genuine (insert (readTest (fun _ _ => 1) h)) - (∫ w, model w ∂m)| ≤
                  C * flowLambda L β ^ c ∧
                ∀ b : (Fin g.m → Site × Site) →
                    ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0∞,
                  (∀ ℓ v, b ℓ v ≤ 1) →
                  let F := insert (readTest b h)
                  |genuine F - alternating F| ≤ C * flowLambda L β ^ c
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
            claim id omegaMeasure density ∧
            (∀ (l : Fin g.n), g.odd l = false → 0 < a l →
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
              claim insertCap (omegaMeasure.restrict {w | ‖w‖ ≤ Ω}) domDensity))
    (h_finite_decorated_cycle_catalogue_bounds : ∀ (ranks : Finset ℕ) (hranks : ∀ k ∈ ranks, 2700 ≤ 2 * k) (Cb CopAbs : ℝ) (δ c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
    let γstar : ℝ := min 2e-6 (min (cPath / 2) (1 / 1000))
    ∃ γ₀ > (0 : ℝ), γ₀ ≤ γstar ∧ ∀ γ : ℝ, 0 < γ → γ ≤ γ₀ →
    ∃ c > (0 : ℝ), ∀ M : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ),
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        ∀ (k : ℕ) (hk : k ∈ ranks),
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by exact Nat.mul_pos two_pos (by have := hranks k hk; omega)⟩
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
        let one : LabelledTest g a := fun _ _ _ _ => 1
        let small : LabelledTest g a :=
          fun _ A _ _ => if cutoffWeight L β g γ A = 0 then 1 else 0
        exposureG L β g root a small ≤ C * lam ^ c ∧
        exposureIe L β g root a small ≤ C * lam ^ c ∧
        identificationError L β g root a γ ≤ C * lam ^ c ∧
        boundaryError L β g root a γ ≤ C * lam ^ c ∧
        deletionError L β g root a γ ≤ C * lam ^ c ∧
        exposureIe L β g root a one - C * lam ^ c ≤ exposureG L β g root a one ∧
        ∀ (d : ℕ) (testPos : Fin d ↪ Fin g.n), d ≤ 3 →
          (∀ j, g.odd (testPos j) = true ∧ a (testPos j) = 0) →
          (∀ j e i, g.ends e = (testPos j, i) ∨ g.ends e = (i, testPos j) → a i = 0) →
          (∀ i j, i ≠ j → testPos j ≠ finRotate (2 * k) (finRotate (2 * k) (testPos i))) →
        ∀ F : (Fin d → ℕ) → ℝ≥0∞, Antitone F → (∀ n, F n ≤ 1) →
        ∀ b : (Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) →
            ((i : Fin g.n) → Fin (a i) → Fin 6 → ℤ) → ℝ≥0∞,
          (∀ ℓ v, b ℓ v ≤ 1) →
        let test : LabelledTest g a := fun η _ ℓ v =>
          b ℓ v * F (fun j => pivotalDist (η (testPos j))
            (ℓ ((finRotate (2 * k)).symm (testPos j))).2 (ℓ (testPos j)).1)
        exposureG L β g root a test ≤ exposureIe L β g root a test + C * lam ^ c)
    (h_alternating_marked_trace_profiles : ∀ (m : ℕ) (inst : NeZero m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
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
    (h_clock_switching_and_geometric_cuts :
    (∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (allowed : Set Bond) (hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
    (j : ℕ) (r : Fin j ↪ Bond) (hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
    (x y : Site),
    open Classical in
    let R := Finset.univ.map r
    let openCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let closeCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then false else ω e
    let chain (ω : Bond → Bool) (A : Fin (j + 1) → Set Site) :=
      Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
      x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
      ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
    let orderedCut (ω : Bond → Bool) :=
      y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph ω).Walk x y, p.IsPath ∧
        StrictMono (fun i => p.edges.idxOf (r i).val)
    let mask (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ allowed then ω e else false
    (∀ (ω : Bond → Bool) (A : Fin (j + 1) → Set Site), (∀ e ∈ R, ω e = false) →
      chain ω A →
      orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω) ∧
    (∀ ω : Bond → Bool, orderedCut ω →
      (∃! A : Fin (j + 1) → Set Site, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω) ∧
    (∀ f : (Bond → Bool) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (entryJ L ^ j) *
        (∫⁻ ω, (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
          then f (openCut (mask ω)) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ j) *
        (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β))) ∧
    (∀ (n z : ℝ), 0 < n → z ∈ Set.Icc 0 n → ∀ (N q h : ℕ), 1 ≤ q → h ≤ q →
      let R (q h : ℕ) :=
        (n ^ q)⁻¹ * ∑ E ∈ (Finset.range N).powersetCard q,
          clockTest n z (((Finset.range N).filter fun i =>
            i ∉ E ∧ (E.filter fun j => j < i).card = h).card)
      clockTest n z N =
        (∑ i ∈ Finset.range q, (-z) ^ i * (n ^ i)⁻¹ * (N.choose i : ℝ)) +
          (-z) ^ q * R q h ∧
      (∀ g ≤ q, R q h = R q g) ∧
      ∀ h' ≤ q + 1, R q h = (n ^ q)⁻¹ * (N.choose q : ℝ) - z * R (q + 1) h'))
    (h_subcritical_uniform_integrability : ∀ (L : ℕ) (hL : 1 ≤ L) (β₂ : ℝ≥0)
    (hβ₂ : (β₂ : ℝ≥0∞) < criticalIntensity L),
    (∃ c : ℝ, 0 < c ∧ ∃ C : ℝ, ∀ β : ℝ≥0, β ≤ β₂ →
      susceptibility L β ≤ ENNReal.ofReal C ∧
      (∀ n : ℕ, percolationMeasure L β {ω | (n : ℕ∞) ≤ (cluster ω 0).encard} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n)))) ∧
      (∀ n : ℕ, percolationMeasure L β {ω | ∃ y ∈ cluster ω 0, (n : ℝ) ≤ ‖y‖} ≤
        ENNReal.ofReal (C * Real.exp (-(c * n))))) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤ ((cluster ω 0).encard : ℝ≥0∞) ^ k},
          ((cluster ω 0).encard : ℝ≥0∞) ^ k ∂percolationMeasure L β) atTop (𝓝 0)) ∧
    (∀ k : ℕ, Tendsto (fun M : ℕ => ⨆ (β : ℝ≥0) (_ : β ≤ β₂),
        ∫⁻ ω in {ω | (M : ℝ≥0∞) ≤
            ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)},
          ∑' x : cluster ω 0, ENNReal.ofReal (‖latticeEuclid x‖ ^ k)
          ∂percolationMeasure L β) atTop (𝓝 0)))
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
    ∀ profileOrder : ℕ, 1 ≤ profileOrder → ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        1 ≤ clockScale L β →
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
          let asComplex := fun (law : LabelledTest g a → ℝ) (insert : LabelledTest g a → LabelledTest g a)
            (F : (Fin g.n → Bond → Bool) → (Fin g.m → Site × Site) →
              ((i : Fin g.n) → Fin (a i) → Site) → ℂ) =>
              let part (p : ℂ → ℝ) := law (insert (fun η _ ℓ v => ENNReal.ofReal (p (F η ℓ v))))
              ((part Complex.re - part (fun u => -u.re) : ℝ) : ℂ) +
                Complex.I * ((part Complex.im - part (fun u => -u.im) : ℝ) : ℂ)
          let genuine := exposureG L β g root a
          let alternating := exposureIe L β g root a
          let density (w : EuclideanSpace ℝ (Fin 6)) :=
            profilePsi w ^ (2 * k) * ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w)
          let bounded (E : ℂ → ℂ) :=
            AnalyticOnNhd ℂ E D ∧ ∀ z ∈ D, ‖E z‖ ≤ C
          let claim (insert : LabelledTest g a → LabelledTest g a)
              (m : Measure (EuclideanSpace ℝ (Fin 6)))
              (density' : EuclideanSpace ℝ (Fin 6) → ℝ) :=
            ∀ (vary : Fin d → Bool) (fixed : Fin d → ℝ),
              (∀ i, fixed i ∈ Set.Icc 0 (1 / 2)) →
              let atZ (z : ℂ) (i : Fin d) : ℂ := if vary i then z else (fixed i : ℂ)
              let F (z : ℂ) (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) :=
                ∏ i, clockTest n (atZ z i) (N η ℓ i)
              let model (z : ℂ) (w : EuclideanSpace ℝ (Fin 6)) :=
                (density' w : ℂ) * ∏ i, clockRadialKernel (atZ z i) (profilePsi w)
              (∀ z ∈ D, Integrable (model z) m) ∧
              bounded (fun z => asComplex genuine insert (fun η ℓ _ => F z η ℓ) -
                (∫ w, model z w ∂m)) ∧
              ∀ b : (Fin g.m → Site × Site) →
                  ((i : Fin g.n) → Fin (a i) → Site) → ℝ≥0,
                (∀ ℓ v, b ℓ v ≤ 1) →
                let Fb (z : ℂ) := fun η ℓ v => (b ℓ v : ℂ) * F z η ℓ
                bounded (fun z => asComplex genuine insert (Fb z) -
                  asComplex alternating insert (Fb z))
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
          claim id omegaMeasure density ∧
          (∀ (l : Fin g.n), g.odd l = false → 0 < a l →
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
            claim insertCap (omegaMeasure.restrict {w | ‖w‖ ≤ Ω}) domDensity)) ∧
      (∀ (j : ℕ) (E : Fin j → ℂ → ℂ) (P : Fin j → Polynomial ℂ) (B : ℝ),
        (∀ i, AnalyticOnNhd ℂ (E i) D ∧ ∀ z ∈ D, ‖E i z‖ ≤ C) →
        (∀ i z, z ∈ D → ‖(P i).eval z‖ ≤ B) →
        let F (z : ℂ) := ∑ i, (P i).eval z * E i z
        AnalyticOnNhd ℂ F D ∧ ∀ z ∈ D, ‖F z‖ ≤ (j : ℝ) * B * C) := by
  clear h_finite_decorated_cycle_catalogue_bounds h_alternating_marked_trace_profiles
    h_clock_switching_and_geometric_cuts h_subcritical_uniform_integrability
  obtain ⟨c, hc, τ₀, hτ₀, hLaw⟩ := h_decorated_cycle_clock_law
    Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τ₀, hτ₀, ?_⟩
  intro τ hτ hτle Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
    D profileOrder horder
  obtain ⟨C, hC, L₀, law⟩ := hLaw τ hτ hτle Klook rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst profileOrder horder
  obtain ⟨B, hB, hbound⟩ := density_bound (3 * q + 6)
  refine ⟨2 * B + 3 * C, by positivity, max L₀ (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T hEntry hStopped hVar hLoss
  refine ⟨?_, polynomials⟩
  intro β hb hs ht hn k inst hk hk' g root a ha hmin hmax d pos hd hpos hadj hsep
    n N asComplex genuine alternating density bounded claim one massG massA
  obtain ⟨hl, hl'⟩ := Auxiliary242.lambda_le_one (by omega) (by omega) hEntry.1 hb hs ht
  have herr : C * flowLambda L β ^ c ≤ C :=
    mul_le_of_le_one_right hC.le (Real.rpow_le_one hl.le hl' hc.le)
  obtain ⟨hG, hA, hbase, hcap⟩ := law L (by omega) T hEntry hStopped hVar hLoss
    β hb hs ht k hk hk' a ha hmin hmax d pos hd hpos hadj hsep
  have hN : ∀ ℓ, Measurable fun ξ => N ξ ℓ := read_measurable k d pos
  obtain ⟨hi, hm, he⟩ := zero_clock genuine alternating id omegaMeasure density N n
    (C * flowLambda L β ^ c) hbase
  have hden : (∫ w, density w ∂omegaMeasure) ≤ B :=
    hbound (2 * k) (by omega) hk' (fun i => ⟨a i, Nat.lt_succ_of_le (ha i)⟩)
  have hG1 : genuine one ≤ B + C :=
    (sub_le_iff_le_add'.mp (abs_le.mp (hm.trans herr)).2).trans (add_le_add_left hden _)
  have hGA : genuine one + alternating one ≤ 2 * B + 3 * C := by
    have h : -C ≤ genuine one - alternating one := (abs_le.mp (he.trans herr)).1
    linarith only [hG1, h]
  refine ⟨hG, hA, ?_, ?_⟩
  · refine disk_claim (g := g) hb root a N hN hn id (fun _ _ => 1) (fun _ _ => le_rfl)
      (fun _ _ _ _ _ => (one_mul _).symm) omegaMeasure density ?_ hi hG hA hGA ?_
    · exact fun w => mul_nonneg (pow_nonneg (psi w).1 _)
        (Finset.prod_nonneg fun _ _ => (mark w _).1)
    · intro _
      linarith only [hG1, hden, hC]
  · intro l hl hmarked cap hle htrans hmono insertCap diagonal domDensity Ω
    let μ := omegaMeasure.restrict {w : Space | ‖w‖ ≤ Ω}
    obtain ⟨hi', hm', -⟩ := zero_clock genuine alternating insertCap μ domDensity N n
      (C * flowLambda L β ^ c) (hcap l hl hmarked cap hle htrans hmono)
    refine disk_claim (g := g) hb root a N hN hn insertCap
      (fun A v => (cap (A l) (v l) : ℝ≥0∞))
      (fun A v => by exact_mod_cast hle (A l) (v l)) (fun _ _ _ _ _ => rfl)
      μ domDensity ?_ hi' hG hA hGA ?_
    · intro w
      have hdiag : 0 ≤ diagonal w := cap_diagonal L β _ cap
      exact mul_nonneg (mul_nonneg (pow_nonneg (psi w).1 _) hdiag)
        (Finset.prod_nonneg fun _ _ => (mark w _).1)
    · intro h
      have h' : -C ≤ genuine (insertCap one) - (∫ w, domDensity w ∂μ) :=
        (abs_le.mp (hm'.trans herr)).1
      change genuine (insertCap one) ≤ genuine one at h
      change genuine one + (∫ w, domDensity w ∂μ) ≤ _
      linarith only [h', h, hG1]

end Z6
