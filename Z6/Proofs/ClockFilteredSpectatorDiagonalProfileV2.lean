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
import Z6.Proofs.ClockFilteredSpectatorDiagonalProfilePartAAux
import Z6.Proofs.ClockFilteredExteriorVolumeAndDisplacement
import all Z6.Proofs.ClockFilteredSpectatorDiagonalProfilePartBAux2
import Z6.Proofs.ClockGeometricFiniteCut
import Z6.Proofs.ClockFilterRadialProductIdentities
import Z6.Proofs.ClockStoppedScaleConsequencesAlt

public section

open MeasureTheory UnitAddTorus Filter Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Pointwise Topology ComplexConjugate
namespace Z6

open Auxiliary2986.ClockFilteredSpectatorDiagonalProfilePartA
open Auxiliary2986.ClockFilteredSpectatorDiagonalProfilePartB

set_option linter.unusedVariables false in
/-- The filtered diagonal uses clock_even_spectator_dominated_cycle_comparison and the tested cycle
law. -/
theorem clock_filtered_spectator_diagonal_profile_of_inputs_v2
    (h_clock_even_spectator_dominated_cycle_comparison : ∀ (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
        (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
    (h_clock_analytic_error_transfer :
        let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
        (∀ (E : ℂ → ℂ) (M ε : ℝ), AnalyticOnNhd ℂ E D →
          (∀ z ∈ D, ‖E z‖ ≤ M) →
          (∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖E (x : ℂ)‖ ≤ ε) →
          ∀ (m : ℕ), 1 ≤ m →
          ‖clockFilter m E‖ ≤ 8 ^ m * Real.sqrt (M * ε) ∧
          ‖clockFilter m (deriv E)‖ ≤ 32 * ((m : ℝ) + 1) * 8 ^ m * Real.sqrt (M * ε)) ∧
        (∀ (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ), δ ≤ 1e-8 → 0 < c₀ → c₀ ≤ 1 →
        ∀ (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
        ∀ q : ℕ, IsClockCutOrder q → ∀ Ce : ℝ,
        ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
        ∀ (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
          (Re ae rowRadius rowThreshold rowCut CI Cweak Cop : ℝ)
          (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
            rowSplitConst rowEnvelopeConst : ℝ),
        ∀ (Klook Cprofile Cmark : ℝ) (Cform : ℕ → ℝ) (ℓ₀ : ℝ), 0 ≤ ℓ₀ →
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
          (∀ βs βt : ℝ≥0, βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
            let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
            let h (z : ℂ) (b : ℝ) := (weight b : ℂ) * (clockHTransform L b.toNNReal z - clockHProfile z)
            let m (z : ℂ) (b : ℝ) := (weight b : ℂ) * (clockMCirc L b.toNNReal z - clockMCircProfile z)
            let JH (z : ℂ) := ∫ b in (βs : ℝ)..(βt : ℝ), h z b
            let JM (z : ℂ) := ∫ b in (βs : ℝ)..(βt : ℝ), m z b
            let K₁ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, ((1 - r : ℝ) : ℂ) * clockRadialKernel z r
            let K₂ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (r : ℂ) * clockRadialKernel z r
            let EH (z : ℂ) := JH z - K₁ z * JH 0
            let EM (z : ℂ) := JM z - K₂ z * JM 0
            IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) →
            (∫ b in (βs : ℝ)..(βt : ℝ), weight b) ≤ ℓ₀ →
            (∀ z ∈ insert (0 : ℂ) D, IntervalIntegrable (h z) volume (βs : ℝ) (βt : ℝ) ∧
              IntervalIntegrable (m z) volume (βs : ℝ) (βt : ℝ)) ∧
            AnalyticOnNhd ℂ EH D ∧ AnalyticOnNhd ℂ EM D ∧
            ∀ z ∈ D, ‖EH z‖ ≤ C * ℓ₀ ∧ ‖EM z‖ ≤ C * ℓ₀)))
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
    ∃ cₑ > (0 : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (B : ℝ) (profileOrder : ℕ), 1 ≤ profileOrder → 0 ≤ B →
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
        ∀ (Λ : ℝ), 1 ≤ Λ →
        ∀ (cap : Finset Site → Site → Site → ℝ≥0) (F : Finset Site → ℝ≥0),
          (∀ A u v, cap A u v ≤ 1) →
          (∀ A u v y, cap (y +ᵥ A) (y + u) (y + v) = cap A u v) →
          (∀ A B u v, A ⊆ B → u ∈ A → v ∈ A → cap A u v ≤ cap B u v) →
          let mark (A : Finset Site) :=
            (∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ)) / zetaReal L β ^ 2
          (∀ A, Λ * mark A ≤ (F A : ℝ)) →
          volumeBiased L β (finLift fun A => (F A : ℝ≥0∞)) ≤ ENNReal.ofReal B →
          ∀ m ≥ 3 * q + 10,
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest (clockScale L β) z N)
          let capClosure := F18.seedClockSum L β fun U _ b c N =>
            let weight := ∑' x : {x : Site // x ∉ U}, ∑' y : {y : Site // y ∉ U},
              ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
                (∫⁻ ω in {ω | y.val ∈ clusterOff U ω x},
                  finLift (fun A : Finset Site => ∑ u ∈ A, ∑ v ∈ A, (cap A u v : ℝ≥0∞))
                    (clusterOff U ω x) ∂percolationMeasure L β)
            (weight * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) • Measure.dirac N
          let model (w : EuclideanSpace ℝ (Fin 6)) :=
            let r := profilePsi w
            let θ : UnitAddTorus (Fin 6) :=
              fun j => ((w j / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
            let u := normalizedMark L β θ
            let p := (clusterInner L β u (fun A => ((finLift mark A : ℝ) : ℂ) * u A)).re
            r ^ 2 * p * clockFilterKernel m r
          let μ := omegaMeasure.restrict {w | ‖w‖ ≤ flowLambda L β ^ (-(1 / 1000000 : ℝ))}
          Integrable W capClosure ∧ Integrable model μ ∧
          |(∫ N, W N ∂capClosure) - (∫ w, model w ∂μ)| ≤
            C * 8 ^ m * flowLambda L β ^ (cₑ / 2) := by
  have _ := h_clock_even_spectator_dominated_cycle_comparison
  have _ := h_alternating_marked_trace_profiles
  obtain ⟨c, hc, τcycle, hτcycle, cycle⟩ := h_decorated_cycle_clock_law Cb CopAbs δ M_B c₀ K K'
    hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τdisk, hτdisk, diskEstimate⟩ := h_clock_analytic_error_transfer.2 δ M_B c₀ K K' hδ hc₀ hc₀₁
    Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth q hq Ce
  obtain ⟨_, _, _, _, scale⟩ := clock_stopped_scale_consequences δ M_B c₀ K K' hc₀ hc₀₁
  obtain ⟨A, hA, L₃, hs⟩ := scale 1
  refine ⟨c, hc, min τcycle τdisk, lt_min hτcycle hτdisk, ?_⟩
  intro τe hτe hτ Klook rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst B profileOrder hprofile _
  obtain ⟨C, hC, L₁, hr⟩ := cycle τe hτe (hτ.trans (min_le_left _ _)) Klook rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark
    Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst profileOrder hprofile
  obtain ⟨D, hD, L₂, hd⟩ := diskEstimate τe hτe (hτ.trans (min_le_right _ _)) rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst Klook Cprofile Cmark Cform 0 le_rfl profileOrder hprofile
  refine ⟨C + D, add_pos hC hD, max (max L₁ L₂) (max L₃ (max 1 ⌈c₀⁻¹ * (A + 1)⌉₊)), ?_⟩
  intro L hL T he hstop hv hloss β hβ hstart ht Λ _ cap F hcap htrans hmono mark _ _
    m hm W ν model μ
  have hL1 : 1 ≤ L := by omega
  obtain ⟨_, _, _, _, hlam, hn, hrow, _, _, _, _, hinv⟩ :=
    hs L (by omega) T he.1 hstop β hβ hstart ht
  have hn1 := (Auxiliary698.scales hL1 hA (by omega) he.1 hβ hstart ht hlam hn hrow hinv).2
  refine ⟨?_, ?_, ?_⟩
  · let _ : IsFiniteMeasure ν := cap_closure_finite hL1 hβ cap hcap
    exact Integrable.of_bound (measurable_of_countable W).aestronglyMeasurable 1
      (ae_of_all _ fun N => filter_norm_le_one (by linarith) m N)
  · have horder := hq.2.1
    let g := ContactGraph.cycle 1350
    let root : Fin g.n := ⟨0, by decide⟩
    let a : Fin g.n → ℕ := fun i => if i = root then 2 else 0
    have ha (i : Fin g.n) : a i ≤ 2 := by
      simp only [a]
      split <;> omega
    have hsum : (∑ i, a i) = 2 := by simp [a]
    let pos : Fin 0 ↪ Fin g.n := ⟨Fin.elim0, fun i => i.elim0⟩
    have hlaw := hr L (by omega) T he hstop hv hloss β hβ hstart ht
      1350 (by decide) (by omega) a ha (by rw [hsum]) (by rw [hsum]; decide)
      0 pos (by decide) (fun i => i.elim0) (fun i => i.elim0) (fun i => i.elim0)
    let i₀ : Fin (a root) := (0 : Fin 2)
    let i₁ : Fin (a root) := (1 : Fin 2)
    let cap2 (A : Finset Site) (v : Fin (a root) → Site) := cap A (v i₀) (v i₁)
    have hC := hlaw.2.2.2 root (by decide) (by simp [a]) cap2
      (fun A v => hcap A (v i₀) (v i₁)) (fun A v t => htrans A (v i₀) (v i₁) t)
      (fun A B v hAB hv => hmono A B (v i₀) (v i₁) hAB (hv i₀) (hv i₁))
    have hi := (hC (fun i => i.elim0) (fun i => i.elim0)).1
    have hweights (z : EuclideanSpace ℝ (Fin 6)) :
        (∏ i ∈ Finset.univ.erase root,
          clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi z)) = 1 := by
      refine Finset.prod_eq_one fun i hi => ?_
      have hne : i ≠ root := (Finset.mem_erase.mp hi).1
      simp [clockMarkWeight, a, hne]
    have hsumCap (A : Finset Site) :
        (∑ v : Fin (a root) → A, (cap2 A (fun j => (v j).val) : ℝ)) =
          ∑ x ∈ A, ∑ y ∈ A, (cap A x y : ℝ) := by
      exact sum_cap_pairs A cap
    let f (A : Finset Site) :=
      (∑ v : Fin (a root) → A, (cap2 A (fun j => (v j).val) : ℝ)) / zetaReal L β ^ (a root)
    have hf : f = mark := by
      funext A
      unfold f
      rw [hsumCap]
      rfl
    let diagonal (f : Finset Site → ℝ) (z : EuclideanSpace ℝ (Fin 6)) :=
      let θ : UnitAddTorus (Fin 6) :=
        fun j => ((z j / (2 * Real.pi * corrLength L β) : ℝ) : UnitAddCircle)
      let u := normalizedMark L β θ
      (clusterInner L β u (fun A => ((finLift f A : ℝ) : ℂ) * u A)).re
    change Integrable (fun z =>
      (profilePsi z ^ 2700 * diagonal f z *
        (∏ i ∈ Finset.univ.erase root,
          clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi z))) *
        (∏ i : Fin 0, clockRadialKernel ((fun j : Fin 0 => j.elim0) i) (profilePsi z))) μ at hi
    simp only [Fin.prod_univ_zero, hweights, mul_one, hf] at hi
    exact model_from_cycle m 2700 _ (diagonal mark) hi
  · have hb : 0 < β := NNReal.coe_pos.mp (lt_of_lt_of_le (by norm_num : (0 : ℝ) < 1 / 2)
      (Auxiliary269.lambda_le_of_stopped hL1 he.1 hβ hstart ht).1)
    have hu : 0 ≤ cycleUnitU L β 2 := by
      have hχ := chiReal_pos (show ENNReal.ofReal (β : ℝ) < criticalIntensity L by simpa using hβ)
      rw [cycleUnitU_two]
      positivity
    have hq' := hq.2.1
    let k := q / 2 + 1
    have hsize : 2 * k = q + 2 := by obtain ⟨r, hr⟩ := hq.1; unfold k; omega
    have hbig : 3 < 2 * k := by omega
    let _ : NeZero k := ⟨by omega⟩
    let g := ContactGraph.cycle k
    let root : Fin (2 * k) := ⟨0, by omega⟩
    let pos := middleGap hbig
    have ha (i) : a (2 * k) i ≤ 2 := by unfold a; split <;> omega
    have hsum := sum_a hbig
    obtain ⟨htest, hnear, hsep⟩ := middleGap_unmarked (k := k) (by omega)
    have realLaw := hr L (by omega) T he hstop hv hloss β hβ hstart ht k (by omega) (by omega)
      (a (2 * k)) ha hsum.ge (hsum.trans_le (by decide : 2 ≤ 4)) 1 pos (by decide) htest hnear hsep
    have diskLaw := (hd L (by omega) T he hstop hv hloss).1 β hβ hstart ht hn1
      k (by omega) (by omega) (a (2 * k)) ha hsum.ge (hsum.trans_le (by decide : 2 ≤ 4)) 1 pos
      (by decide) htest hnear hsep
    obtain ⟨hi, cut⟩ := closure_cut hL1 hb hβ hn hu (d := q) (by omega) (2 * k) hbig hsize
      cap hcap htrans realLaw.1
    have heven : g.odd root = false := by change ((0 : ℕ) % 2 == 1) = false; decide
    have hmark : 0 < a (2 * k) root := Nat.zero_lt_succ _
    have hbnd (A v) : capPair cap A v ≤ 1 := hcap _ _ _
    have hshift (A v t) : capPair cap (t +ᵥ A) (fun i => t + v i) = capPair cap A v := htrans _ _ _ _
    have hmon (A B v) (h : A ⊆ B) (hv : ∀ i, v i ∈ A) : capPair cap A v ≤ capPair cap B v :=
      hmono _ _ _ _ h (hv 0) (hv 1)
    have realCap := realLaw.2.2.2 root heven hmark (capPair cap) hbnd hshift hmon
    have diskCap := (diskLaw.2.2.2 root heven hmark (capPair cap) hbnd hshift hmon
      (fun _ => true) (fun _ => 0) (fun _ => ⟨le_rfl, by norm_num⟩)).2.1
    let G (w : ℕ → ℝ≥0∞) := exposureG L β g root (a (2 * k)) (test hbig cap w)
    refine filtered_error hn1 hlam hC hD (by omega) (G := G)
      (by simp [G, exposureG, exposureSum, labelledWeight, test])
      (traceDensity_eq hsize root rfl ha cap) hi cut ?_ ?_ ?_ ?_ ?_
    · intro x hx N
      have h := (clock_geometric_finite_cut _ x hn hx N q 2 (by omega) (by omega)).1
      simpa only [Auxiliary752.coeff, ite_eq_left (show 3 ≤ q by omega), Auxiliary650.gapSet, mul_assoc] using h
    · exact fun r hr => (clock_filter_radial_product_identities m (by omega) q (by omega)
        1 le_rfl r hr).2.2.1
    · intro x hx
      obtain ⟨hint, herr, _⟩ := realCap (fun _ => x) (fun _ => hx)
      simpa only [Fin.prod_univ_one, one_mul] using! And.intro hint herr
    · simpa only [Fin.prod_univ_one, ite_true] using! diskCap
    · intro H M ε ha hM hε
      exact (h_clock_analytic_error_transfer.1 H M ε ha hM hε m (by omega)).1

end Z6
