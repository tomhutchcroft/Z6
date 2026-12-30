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
import Z6.Proofs.ClockFilteredHMassViaClosureDSAux2
import Z6.Assembly.ClockFilteredRadialInversePowerBound
import Z6.Proofs.ClockSeedHLePositiveClosure
import Z6.Proofs.ClockGeometricFilterBinomialMassAlt
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.FlowVariables

/-!
# Filtered scalar H mass via the closure (conditional on the cycle law, the analytic transfer
and the closure-cycle identification)

The seed of the closure is cut `q` times; the filter kills the polynomial part. The remainder is
identified with the decorated cycle of rank `q + 2` with two marks at position zero and the tested
odd piece at position three (`clock_closure_cut_cycle_identification`, used with no labelled seed
vertex). The cycle law bounds the real error, the analytic transfer gives the disk bound and
transfers it through the filter, and the radial identities compute the filtered model. The H bound
follows from the radial localization and the positive closure.

Premises: `h_decorated_cycle_clock_law` (real segment error, integrability of the density, finite
untested mass), `h_clock_analytic_error_transfer` (first conjunct: the filtered transfer; second
conjunct: analyticity and the disk bound of the cut error), and
`h_clock_closure_cut_cycle_identification` (the closure remainder law as a genuine cycle
exposure).
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal BigOperators Topology RealInnerProductSpace
open scoped Pointwise ComplexConjugate

namespace Z6

/-- Conditional form: the three listed inputs are explicit premises. -/
theorem clock_filtered_H_mass_via_closure_of_inputs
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
    (h_clock_closure_cut_cycle_identification : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
        (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ) (hk : 1 ≤ k) (i : ℕ)
        (Φ : (Fin (2 * k) → ℕ) → (Fin i → Fin (2 * k)) → ℝ≥0∞),
        let n := clockScale L β
        let weight (F : Finset Site) (b c : Site) : ℝ≥0∞ :=
          ∑' x : {x : Site // x ∉ F}, ∑' y : {y : Site // y ∉ F},
            ENNReal.ofReal (interaction L (x.val - b) * interaction L (y.val - c)) *
              ∫⁻ ω in {ω | y.val ∈ clusterOff F ω x}, ((clusterOff F ω x).encard : ℝ≥0∞) ^ 2
                ∂percolationMeasure L β
        let chainPos (E : Finset Bond) (b c u : Site) : ℕ :=
          (pivotalBonds (fun e => decide (e ∈ E)) b c ∩
            pivotalBonds (fun e => decide (e ∈ E)) b u).ncard
        let seedGaps (N : ℕ) (S : Finset ℕ) (p : Fin (2 * k)) : ℕ :=
          if p.val = 0 then 0 else
            ((Finset.range N).filter fun e =>
              e ∉ S ∧ (S.filter fun e' => e' < e).card + 1 = p.val).card
        let seedPos (S : Finset ℕ) (t : ℕ) : Fin (2 * k) :=
          ⟨((S.filter fun e => e < t).card + 1) % (2 * k), Nat.mod_lt _ (by omega)⟩
        let closure : ℝ≥0∞ :=
          ∑' F : Finset Site, ∑ E ∈ (TreeWitnesses.toBonds F.sym2).powerset, ∑ b ∈ F, ∑ c ∈ F,
            ∑' N : ℕ, F18.seedClockMass L β F E b c N *
              (weight F b c * ENNReal.ofReal ((cycleUnitU L β 2)⁻¹)) *
              (ENNReal.ofReal ((n ^ (2 * k - 2))⁻¹) *
                ∑ S ∈ (Finset.range N).powersetCard (2 * k - 2), ∑ v : Fin i → F,
                  Φ (seedGaps N S) (fun s => seedPos S (chainPos E b c (v s : Site))))
        let g := ContactGraph.cycle k
        let law : (Option (Fin g.n) → Bond → Bool) → (Fin g.n → Finset Site) → Prop :=
          fun ω A => (∀ l, (A l : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A
        let marks (π : Fin i → Fin (2 * k)) : Fin g.n → ℕ := fun l =>
          (if l.val = 0 then 2 else 0) + (Finset.univ.filter fun s => (π s).val = l.val).card
        let cycleGaps (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) (p : Fin (2 * k)) :
            ℕ :=
          if p.val = 0 then 0 else
            pivotalDist (η p) (ℓ ((finRotate (2 * k)).symm p)).2 (ℓ p).1
        closure = ENNReal.ofReal ((cycleUnitU L β (2 * k))⁻¹) *
          ∑ π : Fin i → Fin (2 * k),
            if ∀ s, (π s).val ≠ 0 then
              exposureSum L β g ⟨0, show 0 < 2 * k by omega⟩ law (fun ω _ _ => ω none) (marks π)
                (fun η _ ℓ _ => Φ (cycleGaps η ℓ) π)
            else 0)
    (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
    (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ c > (0 : ℝ),
    ∃ powers : List (ℝ≥0 × Set.Ici (1 : ℝ) × Set.Ioi (0 : ℝ)),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ profileOrder : ℕ, 1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ E : List ClockErrorTerm,
      E.map (fun e => (e.power, e.base, e.exponent)) = powers ∧
      (∀ e ∈ E, 0 ≤ e.coefficient) ∧
      (∀ a ∈ E, (a.exponent : ℝ) = c) ∧
      ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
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
        ∀ m ≥ 3 * q + 10,
          let lam := flowLambda L β
          let n := clockScale L β
          let W (N : ℕ) := clockFilter m (fun z : ℝ => clockTest n z N)
          let H := ∫ N, W N ∂clockH L β
          let model (r : ℝ) := r⁻¹ * (1 + 2 * r) * clockFilterKernel m r
          Integrable W (clockH L β) ∧
          Integrable (fun p : Finset Site × ℕ => W p.2) (clockClosureMeasure L β) ∧
          Integrable model clockRadialMeasure ∧
          |clockClosure L β (fun _ N => W N) - (∫ r, model r ∂clockRadialMeasure)| ≤
            C * 8 ^ m * lam ^ c ∧
          H ≤ C * clockFilterKernel m 1 / (m : ℝ) ^ 3 + clockAdmissibleError E m lam := by
  classical
  obtain ⟨htr1, htr2⟩ := h_clock_analytic_error_transfer
  obtain ⟨cL, hcL, τL, hτL, hlaw⟩ := h_decorated_cycle_clock_law Cb CopAbs δ M_B c₀ K K' hδ hc₀
    hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τT, hτT, htr⟩ := htr2 δ M_B c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs rowLoss rowDecay rowWindow
    rowPower rowWidth q hq Ce
  have hc : 0 < cL / 2 := by positivity
  let exponent : Ioi (0 : ℝ) := ⟨cL / 2, hc⟩
  let base : Ici (1 : ℝ) := ⟨8, by norm_num⟩
  refine ⟨cL / 2, hc, [(0, base, exponent)], min τL τT, lt_min hτL hτT, ?_⟩
  intro τe hτe hτe_le Klook rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst profileOrder hpo
  obtain ⟨CL, hCL, L₁, hlawL⟩ := hlaw τe hτe (hτe_le.trans (min_le_left _ _)) Klook
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hpo
  obtain ⟨CT, hCT, L₂, htrL⟩ := htr τe hτe (hτe_le.trans (min_le_right _ _)) rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst Klook Cprofile Cmark Cform 0 le_rfl profileOrder hpo
  obtain ⟨D, hD, Ns, hNs⟩ := Auxiliary663.scales δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  obtain ⟨B, hB, hbound⟩ := clock_filtered_radial_inverse_power_bound 1
  set Cc := Real.sqrt (CT * CL) with hCc
  let C := 3 * B + Cc + 1
  have hCc0 : 0 ≤ Cc := Real.sqrt_nonneg _
  have hC : 0 < C := by dsimp only [C]; linarith
  let e : ClockErrorTerm := ⟨C, 0, base, exponent⟩
  refine ⟨C, hC, [e], rfl, ?_, ?_, max 1 (max L₁ (max L₂ Ns)), ?_⟩
  · simpa using hC.le
  · simp [e, exponent]
  intro L hL T hE hstop hvar hloss β hβ ht₀ ht₁ m hm
  have hL₁ : 1 ≤ L := le_of_max_le_left hL
  have hLL : L₁ ≤ L := le_of_max_le_left (le_of_max_le_right hL)
  have hLT : L₂ ≤ L := le_of_max_le_left (le_of_max_le_right (le_of_max_le_right hL))
  have hLs : Ns ≤ L := le_of_max_le_right (le_of_max_le_right (le_of_max_le_right hL))
  have ⟨hβhalf, _⟩ := Auxiliary269.lambda_le_of_stopped hL₁ hE.1 hβ ht₀ ht₁
  have hβ₀ : 0 < β := NNReal.coe_pos.mp (by linarith)
  have hn : 1 ≤ clockScale L β := (hNs L hLs T hE.1 β hβ ht₀ ht₁).2.2.1
  have hlam : 0 < flowLambda L β := (hNs L hLs T hE.1 β hβ ht₀ ht₁).1
  intro lam n W H model
  have hm₁ : 1 ≤ m := by omega
  have hW (N) : 0 ≤ W N := (clock_geometric_filter_binomial_mass n hn m N hm₁).2.2.2.2.1
  have hr := hbound m (by omega)
  simp only [pow_one] at hr
  obtain ⟨hiModel, hModel⟩ := Auxiliary2575.radial m hr.1 hr.2
  -- the bridge
  have hbridge : Integrable (fun p : Finset Site × ℕ => W p.2) (clockClosureMeasure L β) ∧
      |clockClosure L β (fun _ N => W N) - (∫ r, model r ∂clockRadialMeasure)| ≤
        Cc * 8 ^ m * lam ^ (cL / 2) := by
    obtain ⟨r, hr2⟩ := hq.1
    have hq27 : 2700 < q := hq.2.1
    obtain ⟨k, hk⟩ : ∃ k : ℕ, k = q / 2 + 1 := ⟨_, rfl⟩
    have hk2 : 2 * k = q + 2 := by omega
    have hk1 : 1 ≤ k := by omega
    have : NeZero k := ⟨by omega⟩
    have h3 : 3 < 2 * k := by omega
    have hn3 : 3 < (ContactGraph.cycle k).n := by show 3 < 2 * k; omega
    have hrot : ∀ i : Fin (2 * k), ((finRotate (2 * k)) i).val = (i.val + 1) % (2 * k) := by
      intro i
      rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
    let p3 : Fin (ContactGraph.cycle k).n := ⟨3, hn3⟩
    let pos : Fin 1 ↪ Fin (ContactGraph.cycle k).n :=
      ⟨fun _ => p3, fun _ _ _ => Subsingleton.elim _ _⟩
    let a : Fin (ContactGraph.cycle k).n → ℕ := fun l => if l.val = 0 then 2 else 0
    have ha : ∀ i, a i ≤ 2 := fun i => by simp only [a]; split_ifs <;> omega
    have hsum : ∑ i, a i = 2 := by
      rw [Finset.sum_eq_single (⟨0, by show 0 < 2 * k; omega⟩ : Fin (ContactGraph.cycle k).n)]
      · simp [a]
      · intro b _ hb
        simp only [a]
        split_ifs with h
        · exact absurd (Fin.ext h) hb
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    have hpos1 : ∀ i, (ContactGraph.cycle k).odd (pos i) = true ∧ a (pos i) = 0 := by
      intro i
      have hp : pos i = p3 := rfl
      rw [hp]
      constructor
      · simp [ContactGraph.cycle, p3]
      · simp only [a, p3]
        simp
    have hpos2 : ∀ i e j, (ContactGraph.cycle k).ends e = (pos i, j) ∨
        (ContactGraph.cycle k).ends e = (j, pos i) → a j = 0 := by
      intro i e j h
      simp only [a]
      split_ifs with hj
      · exfalso
        have he := hrot e
        rcases h with h | h
        · have h1 : e = p3 := congrArg Prod.fst h
          have h2 : finRotate (2 * k) e = j := congrArg Prod.snd h
          rw [h2, h1, hj] at he
          simp only [p3] at he
          rw [Nat.mod_eq_of_lt (by omega)] at he
          omega
        · have h1 : e = j := congrArg Prod.fst h
          have h2 : finRotate (2 * k) e = p3 := congrArg Prod.snd h
          rw [h2, h1, hj, Nat.mod_eq_of_lt (by omega)] at he
          simp only [p3] at he
          omega
      · rfl
    have hpos3 : ∀ i j : Fin 1, i ≠ j → pos j ≠
        finRotate (2 * k) (finRotate (2 * k) (pos i)) :=
      fun i j h => absurd (Subsingleton.elim i j) h
    have hs2 : 2 ≤ ∑ i, a i := le_of_eq hsum.symm
    have hs4 : ∑ i, a i ≤ 4 := hsum.le.trans (by norm_num)
    have hlawLβ := hlawL L hLL T hE hstop hvar hloss β hβ ht₀ ht₁ k (by omega) (by omega) a ha
      hs2 hs4 1 pos (by norm_num) hpos1 hpos2 hpos3
    obtain ⟨hmassG, -, hclaim, -⟩ := hlawLβ
    have htrLβ := (htrL L hLT T hE hstop hvar hloss).1 β hβ ht₀ ht₁ hn k (by omega) (by omega) a
      ha hs2 hs4 1 pos (by norm_num) hpos1 hpos2 hpos3
    obtain ⟨-, -, hclaimT, -⟩ := htrLβ
    obtain ⟨hmodint, ⟨hEan, hEbd⟩, -⟩ := hclaimT (fun _ => true) (fun _ => 0)
      (fun _ => ⟨le_rfl, by norm_num⟩)
    let ν := Auxiliary2575.nuMeasure L β q
    have hGENsum : ∀ φ : ℕ → ℝ≥0∞, ∫⁻ G, φ G ∂ν = ENNReal.ofReal ((cycleUnitU L β (2 * k))⁻¹) *
        exposureSum L β (ContactGraph.cycle k) ⟨0, by show 0 < 2 * k; omega⟩
          (fun ω A => (∀ l, (A l : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
          (fun ω _ _ => ω none) a
          (fun η _ ℓ _ => φ (pivotalDist (η p3) (ℓ ((finRotate (2 * k)).symm p3)).2 (ℓ p3).1)) := by
      intro φ
      have hid := h_clock_closure_cut_cycle_identification L hL₁ β hβ₀ hβ k hk1 0
        (fun gaps _ => φ (gaps p3))
      dsimp only at hid
      rw [show 2 * k - 2 = q by omega] at hid
      have hgapS : ∀ (N : ℕ) (S : Finset ℕ), (if (p3 : ℕ) = 0 then 0 else
          ((Finset.range N).filter fun e => e ∉ S ∧
            (S.filter fun e' => e' < e).card + 1 = (p3 : ℕ)).card) = Auxiliary2575.gapCard N S 2 := by
        intro N S
        have h3' : (p3 : ℕ) = 3 := rfl
        simp only [h3', OfNat.ofNat_ne_zero, ite_false, Auxiliary2575.gapCard]
        congr 1
      rw [Auxiliary2575.lintegral_nuMeasure]
      refine Eq.trans ?_ (hid.trans ?_)
      · simp only [Auxiliary2575.closureWeight, Finset.sum_const, Finset.card_univ, Fintype.card_unique,
          one_smul, hgapS]
      · rw [Fintype.sum_unique]
        simp only [IsEmpty.forall_iff, ite_true]
        rfl
    -- the clock law is finite
    have hνfin : ν Set.univ < ⊤ := by
      rw [← lintegral_one, hGENsum (fun _ => 1)]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmassG
    have : IsFiniteMeasure ν := ⟨hνfin⟩
    have hU : 0 < cycleUnitU L β (2 * k) := by
      have h1 := chiReal_pos (L := L) (β := β) (by simpa using hβ)
      have h2 := Auxiliary243.flowG_pos hL₁ hβ
      unfold cycleUnitU
      positivity
    have hunit : exposureUnit L β (ContactGraph.cycle k) a = cycleUnitU L β (2 * k) := by
      unfold exposureUnit
      rw [hsum]
      simp [ContactGraph.cycle]
    have hGEN : ∀ (φ : ℕ → ℝ≥0∞) (T : LabelledTest (ContactGraph.cycle k) a),
        (∀ η A ℓ v, T η A ℓ v =
          φ (pivotalDist (η p3) (ℓ ((finRotate (2 * k)).symm p3)).2 (ℓ p3).1)) →
        exposureG L β (ContactGraph.cycle k) ⟨0, by show 0 < 2 * k; omega⟩ a T =
          (∫⁻ G, φ G ∂ν).toReal := by
      intro φ T hT
      have hT' : T = fun η _ ℓ _ =>
          φ (pivotalDist (η p3) (ℓ ((finRotate (2 * k)).symm p3)).2 (ℓ p3).1) := by
        funext η A ℓ v; exact hT η A ℓ v
      subst hT'
      unfold exposureG
      rw [hunit, hGENsum φ, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr hU.le)]
      field_simp
    -- the remainder clock law and the filtered closure
    obtain ⟨hA_an, hVint, hA_fil⟩ := Auxiliary2575.filter_clock_law ν n hn q m
    obtain ⟨hW_int, hW_eq⟩ := Auxiliary2575.closure_W_eq L β q m hn (by omega) (by omega)
      (fun G => clockFilter m (fun z : ℝ => (-z) ^ q * clockTest n z G)) W (fun _ => rfl)
      (fun _ => rfl) hVint
    -- the model density (two marks at position zero)
    let dens : EuclideanSpace ℝ (Fin 6) → ℝ := fun w =>
      profilePsi w ^ (q + 2) * (profilePsi w + 2 * profilePsi w ^ 2)
    have hwgt : ∀ i r, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ r =
        if i.val = 0 then r + 2 * r ^ 2 else 1 := by
      intro i r
      simp only [a]
      split_ifs <;> rfl
    have hdens : ∀ w, profilePsi w ^ (2 * k) *
        ∏ i, clockMarkWeight ⟨a i, Nat.lt_succ_of_le (ha i)⟩ (profilePsi w) = dens w := by
      intro w
      simp only [hwgt]
      rw [Finset.prod_eq_single (⟨0, by show 0 < 2 * k; omega⟩ : Fin (ContactGraph.cycle k).n)]
      · simp [dens, hk2]
      · intro b _ hb
        split_ifs with h
        · exact absurd (Fin.ext h) hb
        · rfl
      · intro h; exact absurd (Finset.mem_univ _) h
    have hdens_int : Integrable dens omegaMeasure := by
      have h0 := (hclaim (fun _ => 0) (fun _ => ⟨le_rfl, by norm_num⟩)).1
      refine h0.congr (ae_of_all _ fun w => ?_)
      simp only [Finset.univ_unique, Finset.prod_singleton, clockRadialKernel]
      simp [← hdens w]
    obtain ⟨hM_an, hM_fil⟩ := Auxiliary2575.model_filter q m hm₁ (by omega) dens (fun _ => rfl)
      hdens_int hiModel
    let Afun : ℂ → ℂ := fun z => ∫ G, clockTest n z G ∂ν
    let Mfun : ℂ → ℂ := fun z =>
      ∫ w, (dens w : ℂ) * clockRadialKernel z (profilePsi w) ∂omegaMeasure
    have eA : (fun z : ℂ => (-z) ^ q * Afun z) = fun z => ∫ G, (-z) ^ q * clockTest n z G ∂ν :=
      funext fun z => (integral_const_mul _ _).symm
    have eM : (fun z : ℂ => (-z) ^ q * Mfun z) = fun z => ∫ w, (-z) ^ q *
        ((dens w : ℂ) * clockRadialKernel z (profilePsi w)) ∂omegaMeasure :=
      funext fun z => (integral_const_mul _ _).symm
    have hint_z : ∀ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8),
        Integrable (fun G => clockTest n z G) ν := by
      intro z hz
      refine Integrable.mono' (integrable_const (1 : ℝ))
        (measurable_of_countable _).aestronglyMeasurable (ae_of_all _ fun G => ?_)
      simp only [clockTest, norm_pow]
      exact pow_le_one₀ (norm_nonneg _) (Auxiliary2575.norm_one_sub_div_le hn hz)
    have hfb : ‖clockFilter m (fun z => (-z) ^ q * Afun z) -
        clockFilter m (fun z => (-z) ^ q * Mfun z)‖ ≤
        8 ^ m * Real.sqrt (CT * (CL * lam ^ cL)) := by
      have hp : ∀ i, pos i = p3 := fun i => rfl
      refine Auxiliary2575.final_bound (fun E M ε h1 h2 h3 m hm => (htr1 E M ε h1 h2 h3 m hm).1) q m hm₁
        _ Afun Mfun CT (CL * lam ^ cL) ?_ hEan hEbd ?_ (by rw [eA]; exact hA_an)
        (by rw [eM]; exact hM_an)
      · intro z hz
        dsimp only
        congr 1
        · show _ = ∫ G, clockTest n z G ∂ν
          rw [← Auxiliary2575.parts_eq (hint_z z hz)]
          refine congrArg₂ (· + ·) (congrArg _ (congrArg₂ (· - ·) ?_ ?_))
            (congrArg _ (congrArg _ (congrArg₂ (· - ·) ?_ ?_))) <;>
          exact hGEN _ _ fun η A ℓ v => by
            simp only [id, Finset.univ_unique, Finset.prod_singleton, hp, ite_true, n]
        · refine integral_congr_ae (ae_of_all _ fun w => ?_)
          simp only [hdens, Finset.univ_unique, Finset.prod_singleton, ite_true]
      · intro x hx
        obtain ⟨-, hcl, -⟩ := hclaim (fun _ => x) (fun _ => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
        have hxn : x ≤ n := by linarith [hx.2]
        have hct0 : ∀ G, 0 ≤ clockTest n x G := fun G => by
          unfold clockTest
          simp only [RCLike.ofReal_real_eq_id, id]
          have : x / n ≤ 1 := (div_le_one (by linarith)).mpr hxn
          exact pow_nonneg (by linarith) G
        have hAx : Afun (x : ℂ) = ((∫ G, clockTest n x G ∂ν : ℝ) : ℂ) := by
          simp only [Afun]
          rw [← integral_complex_ofReal]
          congr 1
          funext G
          simp only [clockTest]
          push_cast
          rfl
        have hMx : Mfun (x : ℂ) = ((∫ w, dens w * clockRadialKernel x (profilePsi w)
            ∂omegaMeasure : ℝ) : ℂ) := by
          simp only [Mfun]
          rw [← integral_complex_ofReal]
          congr 1
          funext w
          simp only [clockRadialKernel, RCLike.ofReal_real_eq_id, id]
          push_cast
          rfl
        rw [hAx, hMx, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
        refine le_trans (le_of_eq ?_) hcl
        congr 2
        · rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ hct0)
            (measurable_of_countable _).aestronglyMeasurable]
          symm
          exact hGEN _ _ fun η A ℓ v => by
            simp only [id, one_mul, Finset.univ_unique, Finset.prod_singleton, hp, n]
        · refine integral_congr_ae (ae_of_all _ fun w => ?_)
          simp only [← hdens, Finset.univ_unique, Finset.prod_singleton]
    refine ⟨hW_int, ?_⟩
    rw [eA, hA_fil, eM, hM_fil] at hfb
    have hsq : Real.sqrt (CT * (CL * lam ^ cL)) = Cc * lam ^ (cL / 2) := by
      rw [← mul_assoc, Real.sqrt_mul (by positivity), Real.sqrt_eq_rpow (lam ^ cL),
        ← Real.rpow_mul hlam.le]
      congr 2
      ring
    calc |clockClosure L β (fun _ N => W N) - (∫ r, model r ∂clockRadialMeasure)|
        = ‖(((∫ G, clockFilter m (fun z : ℝ => (-z) ^ q * clockTest n z G) ∂ν : ℝ)) : ℂ) -
            ((∫ r, model r ∂clockRadialMeasure : ℝ) : ℂ)‖ := by
          rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, ← hW_eq]
          rfl
      _ ≤ 8 ^ m * Real.sqrt (CT * (CL * lam ^ cL)) := hfb
      _ = Cc * 8 ^ m * lam ^ (cL / 2) := by rw [hsq]; ring
  obtain ⟨hiClosure, hComparison⟩ := hbridge
  obtain ⟨hiH, hH⟩ := Auxiliary2575.H_bound W hW hiClosure
    (clock_seed_H_le_positive_closure hL₁ hβ₀ hβ fun _ N => ENNReal.ofReal (W N))
  have hPower : 0 ≤ 8 ^ m * lam ^ (cL / 2) := by positivity
  have hErr : Cc * 8 ^ m * lam ^ (cL / 2) ≤ C * 8 ^ m * lam ^ (cL / 2) := by
    have : Cc ≤ C := by dsimp only [C]; linarith
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right this hPower
  refine ⟨hiH, hiClosure, hiModel, hComparison.trans hErr, ?_⟩
  have he : clockAdmissibleError [e] m lam = C * 8 ^ m * lam ^ (cL / 2) := by
    simp [clockAdmissibleError, e, base, exponent]
  rw [he]
  have hModel' : (∫ r, model r ∂clockRadialMeasure) ≤
      C * clockFilterKernel m 1 / (m : ℝ) ^ 3 := by
    refine hModel.trans ?_
    have hK : 0 ≤ clockFilterKernel m 1 := by rw [clockFilterKernel_one]; positivity
    have : 3 * B ≤ C := by dsimp only [C]; linarith
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right this hK) (by positivity)
  have hUpper := (le_abs_self _).trans (hComparison.trans hErr)
  dsimp only [H] at *
  linarith

end Z6
