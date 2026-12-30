module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Defs.Sec7
public import Z6.Defs.Sec9
public import Z6.Defs.Sec10
public import Z6.Foundations.EntryParameters
import all Z6.Proofs.StoppedTestedSpatialCycleTwoFrequencyApproximationAux
import all Z6.Proofs.DecoratedCycleGenuineGeometricClockProfileAux
import all Z6.Proofs.DecoratedCycleGenuineClockSecondMoment
import Z6.Proofs.DecoratedCycleGeometricClockTransferAux
import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.VolumeBiasedClusterLawsAndMeansTight

/-!
# Stopped tested spatial cycles at two frequencies

Apply the geometric clock law and the marked trace with one reflected test.
-/

public section

open Classical Filter MeasureTheory UnitAddTorus Set
open Z6.TreeWitnesses (Site)
open scoped DiscreteConvolution NNReal ENNReal Topology RealInnerProductSpace
open scoped ComplexConjugate Pointwise BigOperators

namespace Z6

open TestedB

theorem stopped_tested_spatial_cycle_two_frequency_approximation_partB_of_inputs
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
    (h_two_frequency_marked_cycle_profile : ∀ (m : ℕ) (_ : NeZero m) (hr : 1424 ≤ 2 * m) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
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
    (Cb CopAbs : ℝ) (δ c₀ Ce : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (Cboundary : ℝ) (q : ℕ) (hq : IsClockCutOrder q) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∀ M_B : ℝ,
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (earlyCut : ℝ) (earlyErr : ℝ) (Cfixed : ℝ),
    ∃ c > (0 : ℝ),
    ∀ (Klook : ℝ) (rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∀ (profileOrder : ℕ), 1 ≤ profileOrder → ∃ C > (0 : ℝ),
      ∃ L₀ : ℕ, 1 ≤ L₀ ∧ ∀ L ≥ L₀, ∀ T : ℝ,
      EntryStanding L δ (max 2 M_B) c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ClockStoppedBounds L δ M_B (entryS0 L) T →
      EntryStrictVariance Ce L →
      EntryPositiveLosses L →
      EntryFixedRank Cboundary (clockMaxRank q) (1 / 2) earlyCut earlyErr 1 Cfixed L →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let R := q + 4
        let g := ContactGraph.cycle (R / 2)
        let i₀ : Fin g.n := ⟨0, by
          change 0 < 2 * (R / 2)
          have hq₀ := hq.2.2
          omega⟩
        let i₁ : Fin g.n := ⟨g.n - 1, by have hi := i₀.isLt; omega⟩
        let pos : Fin g.n := ⟨3, by
          change 3 < 2 * (R / 2)
          have hq₀ := hq.2.2
          omega⟩
        let marks := markVector [i₀, i₁]
        let N (η : Fin g.n → Bond → Bool) (ℓ : Fin g.m → Site × Site) :=
          pivotalDist (η pos) (ℓ ((finRotate (2 * (R / 2))).symm pos)).2 (ℓ pos).1
        let F (k : EuclideanSpace ℝ (Fin 6)) (z : ℝ) (part : ℂ → ℝ) : LabelledTest g marks :=
          fun η _ ℓ v => ENNReal.ofReal (part
            ((clockTest (clockScale L β) z (N η ℓ) : ℝ) *
              (∑ s : Fin (marks i₀), ∑ t : Fin (marks i₁),
                F16.latticePhase k (v i₁ t - v i₀ s))))
        let value (k : EuclideanSpace ℝ (Fin 6)) (z : ℝ) (part : ℂ → ℝ) :=
          exposureG L β g i₀ marks (F k z part)
        let genuine (z : ℝ) (k : EuclideanSpace ℝ (Fin 6)) :=
          ((value k z Complex.re - value k z (fun u => -u.re) : ℝ) : ℂ) +
            Complex.I * ((value k z Complex.im - value k z (fun u => -u.im) : ℝ) : ℂ)
        let _mass := exposureSum L β g i₀
          (fun cfg A => (∀ i, (A i : Set Site) ∈ clusters (cfg none)) ∧ Function.Injective A)
          (fun cfg _ _ => cfg none) marks (fun _ _ _ _ => 1)
        let ξ := corrLength L β
        ∀ z ∈ Set.Icc (0 : ℝ) (1 / 2), ∃ hz : F22.IsRadialClockParameter z,
        ∀ k : EuclideanSpace ℝ (Fin 6), ‖k‖ * ξ ≤ 1 →
          let w := ξ • k
          let hR : 2 ≤ R := by omega
          ‖genuine z k - (testedTwoFrequencyCycleProfile (𝕜 := ℝ) R hR w z hz : ℂ)‖ ≤
            C * flowLambda L β ^ (2 * c) := by
  intro M_B
  let m := (q+4)/2
  have hq' := hq.2.1
  have hR : 2*m = q+4 := by obtain ⟨a,ha⟩ := hq.1; unfold m; omega
  have hm : 2700 ≤ 2*m := by omega
  have : NeZero m := ⟨by omega⟩
  obtain ⟨u, hu, τ₁, hτ₁, H₁⟩ := h_decorated_cycle_clock_law Cb CopAbs δ M_B c₀ K K'
    hδ hc₀ hc₀₁ q hq Ce rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨e, he, H₂⟩ := h_clock_tested_two_contact_block_profile Cb CopAbs δ c₀ K K'
    hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τ₂, hτ₂, H₂⟩ := H₂ M_B
  obtain ⟨τ₃, hτ₃, H₃⟩ := h_two_frequency_marked_cycle_profile m inferInstance
    (by omega) Cb CopAbs δ (max 2 M_B) c₀ K K' hδ hc₀ hc₀₁ rowLoss rowDecay rowWindow
    rowPower rowWidth
  refine ⟨min (min τ₁ τ₂) τ₃, lt_min (lt_min hτ₁ hτ₂) hτ₃, ?_⟩
  intro τe hτ hτ' earlyCut earlyErr Cfixed
  have hτ₁' : τe ≤ τ₁ := hτ'.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hτ₂' : τe ≤ τ₂ := hτ'.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hτ₃' : τe ≤ τ₃ := hτ'.trans (min_le_right _ _)
  refine ⟨Auxiliary727.power u e / 2, by unfold Auxiliary727.power; positivity, ?_⟩
  intro Klook rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold
    rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hprof
  obtain ⟨U, hU, N₁, hcycle⟩ := H₁ τe hτ hτ₁' Klook rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
    Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hprof
  obtain ⟨D, hD, N₂, hblock⟩ := H₂ τe hτ hτ₂' Klook rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
    Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst profileOrder hprof
  obtain ⟨C, hC, N₃, hfreq⟩ := H₃ τe hτ hτ₃' Klook profileOrder rowContactOrder
    rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile
    Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  let i : Fin (2*m) := ⟨1, by omega⟩
  let j : Fin m := ⟨m-2, by omega⟩
  have hi : i.val = 1 := rfl
  have hj : j.val = m-2 := rfl
  obtain ⟨_,_,N₄,hscale⟩ := Auxiliary663.scales δ (max 2 M_B) c₀ K K' hc₀ hc₀₁
  let B := |∫ w, Auxiliary662.model (pair i) w ∂omegaMeasure|
  refine ⟨total (2*m) U D B C, by unfold total cost B; positivity,
    max 1 (max (max N₁ N₂) (max N₃ N₄)), le_max_left _ _, ?_⟩
  intro L hL T H hstop hvar hloss _ β hb hs ht
  have h1 : 1 ≤ L := by omega
  obtain ⟨hl,hl1,hn,_⟩ := hscale L (by omega) T H.1 β hb hs ht
  have hξ := Auxiliary789.corrLength_ge_half hb (by
    rw [← exp_flowTime (show ENNReal.ofReal (β : ℝ) < criticalIntensity L by simpa using hb)]
    linarith only [Auxiliary269.one_le_entryS0 h1, hs, Real.add_one_le_exp (flowTime L β)])
  have hsum : ∑ a, pair i a = 2 := sum_markVector [0,i]
  have ha (a) : pair i a ≤ 2 := by
    rw [← hsum]
    exact Finset.single_le_sum (f := pair i) (fun _ _ => Nat.zero_le _) (Finset.mem_univ a)
  have hsite := sites hi hj hm
  have hc := hcycle L (by omega) T H hstop hvar hloss β hb hs ht m hm (by omega)
    (pair i) ha hsum.ge (hsum.le.trans (by decide)) 1 (site (Auxiliary170.odd j)) (by decide)
    hsite.1 hsite.2.1 hsite.2.2
  obtain ⟨hS,hT⟩ := make_law (L := L) (β := β) (p := Auxiliary170.odd j)
    (D := U * flowLambda L β ^ u) ha
    (fun z hz => hc.2.2.1 (fun _ => z) (fun _ => hz))
  have hB : Auxiliary727.Block L β (D * flowLambda L β ^ e) := by
    intro θ hθ z hz
    exact (hblock L (by omega) T H hstop β hb hs ht θ hθ z (.inl hz)).2.1 hz
  have hF : Trace L β i j C := by
    apply make_trace hi hj hm hn hξ
    intro θ hi' hθ v hpos hv hv' ε f hε hf hd
    exact (hfreq L (by omega) T H β hb hs ht i θ hi' hθ {j} v (by simp) hpos hv hv'
      ε f hε hf hd).2.2
  intro R g i₀ i₁ pos marks N F value genuine mass ξ z hz
  refine ⟨F22.isRadialClockParameter_of_re_nonneg hz.1, ?_⟩
  intro k hk w hr
  have hflip : -(i₁ : Fin (2*m)) = i := by
    apply Fin.ext
    change (2*m - (2*m - 1)) % (2*m) = 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hpos : -(pos : Fin (2*m)) = Auxiliary170.odd j := by
    apply Fin.ext
    change (2*m - 3) % (2*m) = 2*j.val + 1
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  change ‖gen L β (m := m) i₁ pos z k - (target (q+4) (corrLength L β • k) z : ℂ)‖ ≤ _
  erw [TestedB.reverse, hflip, hpos, ← hR, mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0)]
  exact finish hi hm hb hn hl hl1 hu he hU hD hC (le_abs_self _) hc.1 hS hT hB hF hz k hk

end Z6
