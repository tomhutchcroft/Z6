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
public import Z6.Proofs.ClockAnalyticErrorTransferV2Aux
import Z6.Proofs.ClockTransportIntegralsContDiffNearZeroAux
import Z6.Proofs.SpatialClockDiscrepancyImproperIntegralConvergesAux2
import Z6.Proofs.SpatialScalarAmplitudeCouplingAsymptoticsAux
import Z6.Proofs.ClockStoppedScaleConsequencesAux
import Z6.Proofs.ClockJointVolumeAndClockDerivativeAux

open MeasureTheory UnitAddTorus Classical
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal BigOperators Topology Pointwise ComplexConjugate

/-!
# Analytic clock error transfer

Conditional on the filtered error bound, the cycle-error disk bound and the integrated-error disk
bound.
-/

public section

namespace Z6

open Z6.ClockAnalyticErrorTransferV2

set_option linter.unusedVariables false in
/-- The abstract filter estimate is unrestricted. The cycle estimate takes the supplied positive
profile order. -/
theorem clock_analytic_error_transfer_of_inputs_v2
    (h_clock_analytic_filtered_error_bounds : ∀
      (E : ℂ → ℂ) (M ε : ℝ)
      (m : ℕ) (hm : 1 ≤ m)
      (hE : AnalyticOnNhd ℂ E (Metric.closedBall (1 / 4 : ℂ) (1 / 8)))
      (hM : ∀ z ∈ Metric.closedBall (1 / 4 : ℂ) (1 / 8), ‖E z‖ ≤ M)
      (hε : ∀ x ∈ Set.Icc (1 / 8 : ℝ) (3 / 8), ‖E (x : ℂ)‖ ≤ ε),
      ‖clockFilter m E‖ ≤ 8 ^ m * Real.sqrt (M * ε) ∧
      ‖clockFilter m (deriv E)‖ ≤ 32 * ((m : ℝ) + 1) * 8 ^ m * Real.sqrt (M * ε))
    (h_clock_cycle_errors_holomorphic_on_filter_disk : ∀
      (Cb CopAbs : ℝ) (δ M_B c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
      (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (q : ℕ)
      (hq : IsClockCutOrder q) (Ce : ℝ) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
          AnalyticOnNhd ℂ F D ∧ ∀ z ∈ D, ‖F z‖ ≤ (j : ℝ) * B * C))
    (h_clock_integrated_errors_on_filter_disk : ∀
      (δ M_B c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
      (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
      (Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T : ℝ,
        EntryStanding L δ (max 2 M_B) c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ClockStoppedBounds L δ M_B (entryS0 L) T →
        EntryStrictVariance Ce L →
        ∀ (ℓ₀ : ℝ) (βs βt : ℝ≥0), βs ≤ βt → (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βs → flowTime L βt ≤ T - 1 →
          let s := flowTime L βs
          let t := flowTime L βt
          F18.weightedTimeIntegral L s t (fun _ => 1) ≤ ℓ₀ →
          let h (z : ℂ) (b : ℝ≥0) := clockHTransform L b z - clockHProfile z
          let m (z : ℂ) (b : ℝ≥0) := clockMCirc L b z - clockMCircProfile z
          let integrate (f : ℝ≥0 → ℂ) :=
            Complex.mk (F18.weightedTimeIntegral L s t (fun b => (f b).re))
              (F18.weightedTimeIntegral L s t (fun b => (f b).im))
          let JH (z : ℂ) := integrate (h z)
          let JM (z : ℂ) := integrate (m z)
          let K₁ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (1 - (r : ℂ)) * clockRadialKernel z r
          let K₂ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (r : ℂ) * clockRadialKernel z r
          let EH (z : ℂ) := JH z - K₁ z * JH 0
          let EM (z : ℂ) := JM z - K₂ z * JM 0
          let D := Metric.closedBall (1 / 4 : ℂ) (1 / 8)
          let weight (b : ℝ) := flowLambda L b * (flowG L b * chiReal L b)
          IntervalIntegrable weight volume (βs : ℝ) (βt : ℝ) ∧
          (∀ z ∈ insert 0 D,
            (∀ b ∈ Set.Icc βs βt,
              Integrable (clockTest (clockScale L b) z) (clockH L b) ∧
              Integrable (clockTest (clockScale L b) z) (clockM L b)) ∧
            IntervalIntegrable (fun b => (weight b : ℂ) * h z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
            IntervalIntegrable (fun b => (weight b : ℂ) * m z b.toNNReal) volume (βs : ℝ) (βt : ℝ) ∧
            IntervalIntegrable (fun r => (1 - (r : ℂ)) * clockRadialKernel z r) volume 0 1 ∧
            IntervalIntegrable (fun r => (r : ℂ) * clockRadialKernel z r) volume 0 1) ∧
          AnalyticOnNhd ℂ EH D ∧ AnalyticOnNhd ℂ EM D ∧
          (∀ z ∈ D, ‖EH z‖ ≤ C * ℓ₀ ∧ ‖EM z‖ ≤ C * ℓ₀)) :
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
        ∀ z ∈ D, ‖EH z‖ ≤ C * ℓ₀ ∧ ‖EM z‖ ≤ C * ℓ₀)) := by
  intro D
  constructor
  · intro E M ε hE hM hε m hm
    exact h_clock_analytic_filtered_error_bounds E M ε m hm hE hM hε
  · intro δ M_B c₀ K K' hδ hc₀ hc₀₁ Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth q hq Ce
    obtain ⟨τc, hτc, hcut⟩ :=
      h_clock_cycle_errors_holomorphic_on_filter_disk Cb CopAbs δ M_B c₀ K K' hδ hc₀ hc₀₁
        q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
    obtain ⟨τi, hτi, hint⟩ :=
      h_clock_integrated_errors_on_filter_disk δ M_B c₀ Ce K K' hδ hc₀ hc₀₁
        Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth
    refine ⟨min τc τi, lt_min hτc hτi, ?_⟩
    intro τe hτe hτe₀ rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
      rowCut CI Cweak Cop rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
      rowTraceConst rowSplitConst rowEnvelopeConst Klook Cprofile Cmark Cform ℓ₀ hℓ₀ profileOrder
      horder
    obtain ⟨Ccycle, hCcycle, Lcycle, hcycle⟩ :=
      hcut τe hτe (hτe₀.trans (min_le_left _ _)) Klook rowContactOrder rowMomentOrder rowTailOrder
        Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
        rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst profileOrder horder
    obtain ⟨Cint, hCint, Lint, hintegrated⟩ :=
      hint τe hτe (hτe₀.trans (min_le_right _ _)) Klook profileOrder rowContactOrder
        rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
        Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
        rowTraceConst rowSplitConst rowEnvelopeConst
    let C := max Ccycle Cint
    refine ⟨C, hCcycle.trans_le (le_max_left _ _), max 1 (max Lcycle Lint), ?_⟩
    intro L hL T hentry hstopped hvariance hloss
    have hL₁ : 1 ≤ L := (le_max_left _ _).trans hL
    have hLcycle : Lcycle ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
    have hLint : Lint ≤ L := (le_max_right _ _).trans ((le_max_right _ _).trans hL)
    constructor
    · have hc := (hcycle L hLcycle T hentry hstopped hvariance hloss).1
      intro β hβ hs ht hn k hk hkmin hkmax g root a ha hamin hamax d pos hd hodd hends hpos
      obtain ⟨hmassG, hmassA, hplain, hdominated⟩ :=
        @hc β hβ hs ht hn k hk hkmin hkmax a ha hamin hamax d pos hd hodd hends hpos
      have hC : Ccycle ≤ C := le_max_left _ _
      refine ⟨hmassG, hmassA, ?_, ?_⟩
      · intro vary fixed hfixed
        obtain ⟨hint, ⟨han, hbd⟩, hdiff⟩ := hplain vary fixed hfixed
        refine ⟨hint, ⟨han, fun z hz => (hbd z hz).trans hC⟩, ?_⟩
        intro b hb
        exact ⟨(hdiff b hb).1, fun z hz => ((hdiff b hb).2 z hz).trans hC⟩
      · intro l hl hal cap hcap htrans hmono insertCap diagonal domDensity Ω vary fixed hfixed
        obtain ⟨hint, ⟨han, hbd⟩, hdiff⟩ :=
          hdominated l hl hal cap hcap htrans hmono vary fixed hfixed
        refine ⟨hint, ⟨han, fun z hz => (hbd z hz).trans hC⟩, ?_⟩
        intro b hb
        exact ⟨(hdiff b hb).1, fun z hz => ((hdiff b hb).2 z hz).trans hC⟩
    · intro βs βt hst ht hs hT weight h m JH JM K₁ K₂ EH EM hw hmass
      have hab : (βs : ℝ) ≤ (βt : ℝ) := NNReal.coe_le_coe.mpr hst
      have ht' : ENNReal.ofReal (βt : ℝ) < criticalIntensity L := by simpa using ht
      have hmass' : F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt) (fun _ => 1) ≤ ℓ₀ := by
        rw [Auxiliary774.wti_one_eq_integral hL₁ βs.coe_nonneg hab ht']
        exact hmass
      obtain ⟨_, hi, hEH, hEM, hbound⟩ :=
        hintegrated L hLint T hentry hstopped hvariance ℓ₀ βs βt hst ht hs hT hmass'
      let U := Metric.ball (1 / 4 : ℂ) (3 / 16)
      have hDU : D ⊆ U := Metric.closedBall_subset_ball (by norm_num)
      let timeIntegral (f : ℝ≥0 → ℂ) :=
        Complex.mk (F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt) (fun b => (f b).re))
          (F18.weightedTimeIntegral L (flowTime L βs) (flowTime L βt) (fun b => (f b).im))
      let timeH (z : ℂ) := timeIntegral (fun b => clockHTransform L b z - clockHProfile z)
      let timeM (z : ℂ) := timeIntegral (fun b => clockMCirc L b z - clockMCircProfile z)
      let timeK₁ (z : ℂ) := 2 * ∫ r in (0 : ℝ)..1, (1 - (r : ℂ)) * clockRadialKernel z r
      let timeEH (z : ℂ) := timeH z - timeK₁ z * timeH 0
      let timeEM (z : ℂ) := timeM z - K₂ z * timeM 0
      change AnalyticOnNhd ℂ timeEH D at hEH
      change AnalyticOnNhd ℂ timeEM D at hEM
      change ∀ z ∈ D, ‖timeEH z‖ ≤ Cint * ℓ₀ ∧ ‖timeEM z‖ ≤ Cint * ℓ₀ at hbound
      -- The disk input supplies integrability at zero. The open disk gives the
      -- eventual equality needed at every point of the closed disk.
      have hInt (z : ℂ) (hz : z ∈ insert 0 U) :
          IntervalIntegrable (h z) volume (βs : ℝ) (βt : ℝ) ∧
          IntervalIntegrable (m z) volume (βs : ℝ) (βt : ℝ) := by
        rcases Set.mem_insert_iff.mp hz with rfl | hz
        · have hzero := hi 0 (Set.mem_insert _ _)
          exact ⟨hzero.2.1, hzero.2.2.1⟩
        · exact transport_intervalIntegrable hL₁ hst ht hs hz
      have eqH : Set.EqOn timeH JH (insert 0 U) := fun z hz =>
        weighted_time_integral_complex hL₁ hst ht _ (hInt z hz).1
      have eqM : Set.EqOn timeM JM (insert 0 U) := fun z hz =>
        weighted_time_integral_complex hL₁ hst ht _ (hInt z hz).2
      have eqK : timeK₁ = K₁ := by
        funext z
        simp only [timeK₁, K₁, Complex.ofReal_sub, Complex.ofReal_one]
      have eqEH : Set.EqOn timeEH EH U := by
        intro z hz
        dsimp only [timeEH, EH]
        rw [eqH (Set.mem_insert_of_mem _ hz), eqH (Set.mem_insert _ _), eqK]
      have eqEM : Set.EqOn timeEM EM U := by
        intro z hz
        dsimp only [timeEM, EM]
        rw [eqM (Set.mem_insert_of_mem _ hz), eqM (Set.mem_insert _ _)]
      refine ⟨fun z hz => ⟨(hi z hz).2.1, (hi z hz).2.2.1⟩, ?_, ?_, ?_⟩
      · intro z hz
        apply (hEH z hz).congr
        filter_upwards [Metric.isOpen_ball.mem_nhds (hDU hz)] with w hw
        exact eqEH hw
      · intro z hz
        apply (hEM z hz).congr
        filter_upwards [Metric.isOpen_ball.mem_nhds (hDU hz)] with w hw
        exact eqEM hw
      · intro z hz
        rw [← eqEH (hDU hz), ← eqEM (hDU hz)]
        have hC : Cint * ℓ₀ ≤ C * ℓ₀ := mul_le_mul_of_nonneg_right (le_max_right _ _) hℓ₀
        exact ⟨(hbound z hz).1.trans hC, (hbound z hz).2.trans hC⟩

end Z6
