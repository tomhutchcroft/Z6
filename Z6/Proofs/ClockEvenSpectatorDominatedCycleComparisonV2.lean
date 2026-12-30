module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec10
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.ClockEvenSpectatorDominatedCycleComparisonAux
import all Z6.Proofs.TwoEndDeficitAndPathChordBounds

/-! # Clock-even spectator-dominated cycle comparison, conditional form -/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

set_option linter.unusedVariables false in
/-- The hypothesis `1 ≤ profileOrder` is used for the catalogue's small-cluster and deletion
estimates at the same order. The positive comparison itself uses no evaluation of a phased or capped
profile. -/
theorem clock_even_spectator_dominated_cycle_comparison_of_inputs_v2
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
    (h_cutoff_cycle_positive_sandwich : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (hγ : 0 < γ)
        (g : ContactGraph) (hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
        (root : Fin g.n) (a : Fin g.n → ℕ),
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
    (h_two_frequency_marked_cycle_profile : ∀ (m : ℕ) (_inst : NeZero m) (hr : 1424 ≤ 2 * m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
        (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∃ C₀ > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
          ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
            flowTime L β ≤ T →
            let w := fun θ : UnitAddTorus (Fin 6) =>
              WithLp.toLp 2 (fun i => 2 * Real.pi * corrLength L β *
                ((AddCircle.equivIoc (1 : ℝ) (-(1 / 2)) (θ i)).val))
            let tested := fun (test : ℕ → ℝ≥0) => markedBlock L β
              (fun η _ x y => (test (pivotalDist η x y) : ℂ))
            let me := fun θ test => clusterInner L β (normalizedMark L β θ)
              (tested test (normalizedMark L β θ))
            let integrand := fun θ test (ω : Bond → Bool) =>
              let A := cluster ω 0
              ((A.encard : ℝ≥0∞).toReal : ℂ) * conj (normalizedMark L β θ A) *
                tested test (normalizedMark L β θ) A
            let Ω₀ := flowLambda L β ^ (-0.000001 : ℝ)
            ∀ (i : Fin (2 * m)) (k : UnitAddTorus (Fin 6)), 0 < i.val →
              torusFreqNorm k * corrLength L β ≤ 1 →
              ∀ (J : Finset (Fin m)) (test : Fin m → ℕ → ℝ≥0), J.card ≤ 1 →
              (∀ j ∈ J, i.val < 2 * j.val + 1 ∧ 2 * j.val ≠ i.val ∧
                2 * (j + 1).val ≠ i.val ∧ j ≠ 0 ∧ j + 1 ≠ 0) →
              (∀ j n, test j n ≤ 1) → (∀ j ∉ J, ∀ n, test j n = 1) →
              ∀ (ε : ℝ) (profile : Fin m → EuclideanSpace ℝ (Fin 6) → ℝ),
                0 ≤ ε → (∀ j ∈ J, Measurable (profile j) ∧ ∀ w, 0 ≤ profile j w ∧ profile j w ≤ 1) →
                (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ →
                  ‖me θ (test j) -
                    ((profilePsi (w θ) ^ 2 * profile j (w θ) : ℝ) : ℂ)‖ ≤ ε) →
                let graph := ContactGraph.cycle m
                let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
                let a := markVector [root, i]
                let component := fun (part : ℂ → ℝ) => exposureIe L β graph root a
                  (fun η _ ℓ v =>
                    ENNReal.ofReal (part (∑ s : Fin (a root), ∑ t : Fin (a i),
                      mFourier (v i t - v root s) k)) *
                      ∏ j : Fin (2 * m), if graph.odd j then
                        (test ⟨j.val / 2, by omega⟩
                          (pivotalDist (η j) (ℓ ((finRotate (2 * m)).symm j)).2 (ℓ j).1) : ℝ≥0∞) else 1)
                let phased := ((component Complex.re - component (fun z => -z.re) : ℝ) : ℂ) +
                  Complex.I * ((component Complex.im - component (fun z => -z.im) : ℝ) : ℂ)
                let model := fun p => profilePsi p ^ (2 * m - i.val + 1) *
                  profilePsi (p + w k) ^ (i.val + 1) * ∏ j ∈ J, profile j p
                Integrable model omegaMeasure ∧
                (∀ j ∈ J, ∀ θ, torusFreqNorm θ * corrLength L β ≤ Ω₀ → Integrable (integrand θ (test j)) (percolationMeasure L β)) ∧
                ‖phased - ((profilePsi (w k) ^ 2 * ∫ p, model p ∂omegaMeasure : ℝ) : ℂ)‖ ≤
                  C₀ * (ε + flowLambda L β ^ (0.000002 : ℝ)))
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
          G (capTest test) ≤ I (capTest test) + Ebd + G small := by
  let ranks := (Finset.range (3 * q + 7)).filter (fun k => 2700 ≤ 2 * k)
  have hranks (k) (hk : k ∈ ranks) : 2700 ≤ 2 * k := (Finset.mem_filter.mp hk).2
  obtain ⟨γ₀, hγ₀, _, hcat⟩ := h_finite_decorated_cycle_catalogue_bounds ranks hranks
    Cb CopAbs δ c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨γ₀, hγ₀, ?_⟩
  intro γ hγ hγle
  obtain ⟨c, hc, hcat'⟩ := hcat γ hγ hγle
  obtain ⟨τcat, hτcat, hcat''⟩ := hcat' (max 2 M_B)
  refine ⟨c, hc, τcat, hτcat, ?_⟩
  intro τe hτ hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst hpo
  obtain ⟨R, hR, a₀, ha₀, Lray, htail⟩ :=
    early_rayleigh_thresholds Cb CopAbs Klook Cop Cweak hτ
  obtain ⟨C, hC, Lcat, hbound⟩ := hcat'' τe hτ hτle
    Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder R a₀ R a₀ rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hpo
  refine ⟨C, hC, max 1 (max Lray Lcat), ?_⟩
  intro L hL T H _ β hβ hs ht k inst hk hr g root a ha ha₂ ha₄
  have hkRank : k ∈ ranks := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hk⟩
  have H' := standing_of_rayleigh H hτ hR ha₀
    (htail L (by omega) H.2.1 H.2.2.2.1 H.2.2.2.2.1)
  obtain ⟨hG, hI, hid, hbd, hdel, _, _⟩ :=
    hbound L (by omega) T H' β hβ hs ht k hkRank a ha ha₂ ha₄
  intro l hl _ cap hcap hinv hmono
  have hinv' : ∀ (A : Finset Site) (v : Fin (a l) → Site) (z : Site),
      cap (A.image (· + z)) (fun i => v i + z) = cap A v := by
    intro A v z
    have e : z +ᵥ A = A.image (· + z) := by
      ext x
      simp only [Finset.mem_vadd_finset, Finset.mem_image, vadd_eq_add]
      constructor <;> rintro ⟨y, hy, rfl⟩ <;> exact ⟨y, hy, add_comm _ _⟩
    have e2 : (fun i => v i + z) = fun j => z + v j := funext fun _ => add_comm _ _
    rw [e2, ← e]
    exact hinv A v z
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ :=
    CES.cycle_estimates h_cutoff_cycle_positive_sandwich L (by omega) β hβ γ hγ
      (C * flowLambda L β ^ c) k a hG hI hid hbd hdel l hl cap hcap hmono
  exact ⟨h1, h2, h3, h4, h5, h6 hinv', h7⟩

end Z6
