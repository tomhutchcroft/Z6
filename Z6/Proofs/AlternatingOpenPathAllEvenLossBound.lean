module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
import Z6.Evolution.StoppedGrowthLowerBound
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.CovarianceSign
import Z6.Proofs.AlternatingOpenPathAllEvenLossBoundAux
import Z6.Proofs.AlternatingOpenPathAllEvenLossBoundAux2
import Z6.Foundations.FlowVariables
import Z6.Foundations.Rerooting
import Z6.Evolution.FutureVolumeExteriorFormulaAux

/-! # All-even deletion on an alternating open path -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

open Auxiliary2982.AlternatingOpenPathAllEvenLossBound

theorem alternating_open_path_all_even_loss_bound_alt_of_inputs
    (h_labelled_parity_exchange :
      ∀ (L : ℕ) (β : ℝ≥0) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (g : ContactGraph) (_hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
    (root : Fin g.n) (a : Fin g.n → ℕ) (F : LabelledTest g a)
    (_hF : ∀ η η' A ℓ v, (∀ i e, (∀ x ∈ e.1, x ∈ A i) → η i e = η' i e) →
      F η A ℓ v = F η' A ℓ v),
    let tilted : LabelledTest g a := fun η A ℓ v => F η A ℓ v *
      ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))
    exposureI L β g root a F = exposureJo L β g root a tilted ∧
      (exposureSum L β g root
        (fun ω A => (∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i))) ∧
          (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.evenUnion A) (ω none)) ∧
          Set.InjOn A (g.parityClass true : Set (Fin g.n)))
        (fun ω A i => if g.odd i then closeAt (g.evenUnion A) (ω none) else ω (some i)) a F =
      exposureSum L β g root
        (fun ω A => (∀ i ∈ g.parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
          Set.InjOn A (g.parityClass true : Set (Fin g.n)) ∧
          ∀ i ∈ g.parityClass false, (A i : Set (Fin 6 → ℤ)) ∈ clustersOff (g.oddUnion A) (ω (some i)))
        (fun ω A i => if g.odd i then ω none else closeAt (g.oddUnion A) (ω (some i))) a tilted))
    (h_odd_first_distinct_graph_comparison :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (_hγ : 0 < γ)
    (g : ContactGraph) (_hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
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
      exposureG L β g root a (cut F) ≤ exposureJo L β g root a (cut F) ∧
      ((g.odd root = true ∨ Inv F) →
        exposureJo L β g root a (cut F) ≤
          exposureG L β g root a (cut F) +
          ∑ π ∈ (Finset.univ.filter fun π :
              Finpartition (g.parityClass false) ×
              Finpartition (g.parityClass true) =>
                partitionIdentifies π.1 ∧ ¬ partitionIdentifies π.2),
            identifiedG L β g root a γ π.1 π.2) ∧
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        exposureG L β g root a (cut joint) ≤ exposureJo L β g root a (cut joint))
    (h_conditional_alternating_exposure_chain :
      ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
    (_hβ : (β : ℝ≥0∞) < criticalIntensity L) (γ : ℝ) (_hγ : 0 < γ)
    (g : ContactGraph) (_hg : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n c, g = ContactGraph.path n c))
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
      let I := exposureI L β g root a (cut F)
      let Iall := exposureIall L β g root a (cut F)
      I ≤ Iall ∧
      ((g.odd root = false ∨ Inv F) → Iall ≤ exposureIe L β g root a (cut F)) ∧
      (Inv F → Iall ≤ I +
        ∑ π ∈ (Finset.univ.filter fun π :
            Finpartition (g.parityClass false) ×
            Finpartition (g.parityClass true) => partitionIdentifies π.2),
          identifiedG L β g root a γ π.1 π.2) ∧
      ∀ h : Labels → ({j : Fin g.n // g.odd j = true} → Shape) → ℝ≥0∞,
        (∀ l, Monotone (h l)) → (∀ l S, h l S ≤ 1) →
        let joint : LabelledTest g a := fun η A ℓ v => b (ℓ, v) *
          (∏ i ∈ g.parityClass false, f i (ℓ, v) (state η A i)) *
            h (ℓ, v) (fun j => state η A j.val)
        (g.odd root = false ∨ Inv joint) →
        exposureI L β g root a (cut joint) ≤ exposureIe L β g root a (cut joint))
    (h_alternating_open_path_mass_upper :
      ∀ (n : ℕ) (_hn : 2 ≤ n) (_heven : Even n) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
    (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        ∀ oddStart : Bool,
        let g := ContactGraph.path n oddStart
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        let one := fun _ : Set (Fin 6 → ℤ) => (1 : ℂ)
        let D₁ := finLift (fun A => ((attachRate L β 1 A : ℝ) : ℂ))
        let D₂ := finLift (fun A => ((attachRate L β 2 A : ℝ) : ℂ))
        let B := markedBlock L β (fun _ _ _ _ => 1)
        let BZ := markedBlock L β (fun _ A _ _ => (normalizedVolume L β A : ℂ))
        let innerB := fun f h => (clusterInner L β f h).re
        let plain := exposureIe L β g root baseMarks (fun _ _ _ _ => 1)
        plain = (if oddStart then innerB D₁ ((B^[n / 2 - 1]) D₁)
          else innerB one ((B^[n / 2]) one)) ∧
        plain ≤ 1 + C * lam ^ (2e-5 / 4 : ℝ) ∧
        ∀ j : Fin g.n, g.odd j = true →
          let marked := exposureIe L β g root (marks (some j)) (fun _ _ _ _ => 1)
          marked = (if oddStart then
            if j = root ∨ j = Fin.last n then innerB D₂ ((B^[n / 2 - 1]) D₁)
            else innerB D₁ ((B^[j.val / 2 - 1]) (BZ ((B^[(n - j.val) / 2 - 1]) D₁)))
          else innerB one ((B^[j.val / 2]) (BZ ((B^[(n - j.val) / 2]) one)))) ∧
          marked ≤ 1 + C * lam ^ (2e-5 / 4 : ℝ))
    (h_individual_genuine_marked_path_bounds :
      ∀ (n : ℕ) (_hn : 2 ≤ n) (_heven : Even n) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8)
    (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let g := ContactGraph.path n false
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        let Γ : ℝ := 1 / (1000 * ((n : ℝ) + 1))
        let c := min (Γ / 32) (2e-5 / 4)
        let mass := fun j => exposureG L β g root (marks j) (fun _ _ _ _ => 1)
        let cutoffMass := fun j =>
          exposureG L β g root (marks j) (withCutoff L β g (marks j) Γ (fun _ _ _ _ => 1))
        ∀ j : Fin g.n,
          mass (some j) ≤ 1 + C * lam ^ c ∧ 1 - C * lam ^ c ≤ mass (some j) ∧
          |cutoffMass (some j) - 1| ≤ C * lam ^ c)
    (h_odd_first_path_shared_boundary_bound :
      ∀ (n : ℕ) (_hn : 2 ≤ n) (Γ : ℝ) (_hΓ : 0 < Γ) (_hΓmax : Γ ≤ 1 / (1000 * ((n : ℝ) + 1))) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        ∀ oddStart : Bool,
        let g := ContactGraph.path n oddStart
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        ∀ j : Option (Fin g.n),
          boundaryError L β g root (marks j) Γ ≤
            C * lam ^ (1 - (30 * (n : ℝ) + 35) * Γ) / Real.sqrt G)
    (h_genuine_open_path_coefficient_bounds :
      ∀ (n : ℕ) (_hn : 2 ≤ n) (_heven : Even n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let g := ContactGraph.path n false
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        let mass := fun j => exposureG L β g root (marks j) (fun _ _ _ _ => 1)
        |mass none - 1| ≤ C * lam ^ (1 / (2 * ((n : ℝ) + 1))) ∧
        |(∑ j : Fin g.n, mass (some j)) - ((n : ℝ) + 1)| ≤
          C * lam ^ (1 / (6 * ((n : ℝ) + 1))))
    (h_endpoint_marked_path_pivotal_cuts :
      ∀ (n : ℕ) (_hn : 1 ≤ n) (γ : ℝ) (_hγ : 0 < γ) (_hγ₁ : γ ≤ 1) (P : ℝ) (_hP : 0 < P) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let path := fun (n : ℕ) (a : Fin (n + 1) → ℕ)
                (test : (Fin (n + 1) → Set (Fin 6 → ℤ)) → ℝ≥0∞) =>
              ENNReal.ofReal (exposureG L β (ContactGraph.path n false) (0 : Fin (n + 1)) a
                (fun _ A _ _ => test (fun j => A j)))
        let rawPath := fun (a : Fin (n + 1) → ℕ) =>
          exposureSum L β (ContactGraph.path n false) (0 : Fin (n + 1))
            (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
            (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        let nχ := flowG L β * chiReal L β /
              (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
        let lam := flowLambda L β
        let m := ⌊nχ * lam ^ (γ / 8)⌋₊
        let short := fun N : ℕ =>
          (((Finset.Icc 1 N).powersetCard n).filter fun b =>
            let a := insert 0 (insert (N + 1) b)
            ∃ i ∈ a, ∃ j ∈ a, i < j ∧ j - i ≤ m + 8 ∧ ∀ k ∈ a, k ≤ i ∨ j ≤ k).card
        let bullet := fun (f : (Bond → Bool) → (Fin 6 → ℤ) → ℝ≥0∞) =>
          (∫⁻ ω, ∑' z : cluster ω 0, f ω z ∂percolationMeasure L β) /
            (susceptibility L β * ENNReal.ofReal (nχ ^ n))
        let cuts := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) =>
          {b : Finset Bond | b.card = n ∧ (b : Set Bond) ⊆ pivotalBonds ω 0 z}
        let piece := fun (ω : Bond → Bool) (b : Finset Bond) (x : Fin 6 → ℤ) =>
          cluster (fun e => if e ∈ b then false else ω e) x
        let shortPiece := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) (b : Finset Bond) =>
          ∃ x ∈ cluster ω 0, ({e ∈ pivotalBonds ω 0 z |
            ∀ u ∈ e.1, u ∈ piece ω b x} : Set Bond).ncard < m + 8
        let stretch := fun (ω : Bond → Bool) (z : Fin 6 → ℤ) =>
          ∃ p : (TreeWitnesses.openGraph ω).Walk 0 z, p.IsPath ∧
            ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω 0 z ∧ e₂ ∈ pivotalBonds ω 0 z ∧
              p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
              m ≤ ({e ∈ pivotalBonds ω 0 z | p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
              ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) 0 ∧
                ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                  ℝ≥0∞) ≤ ENNReal.ofReal (lam ^ γ * zetaReal L β)
        let a := fun j : Fin (n + 1) => if j = 0 ∨ j = Fin.last n then 1 else 0
        rawPath a < ⊤ ∧ (∀ i, rawPath (fun j => a j + (if j = i then 1 else 0)) < ⊤) ∧
        path n a (fun _ => 1) = bullet (fun ω z => (pivotalDist ω 0 z).choose n) ∧
        (∀ N : ℕ, short N ≤ (n + 1) * (m + 8) * (N + 1) ^ (n - 1)) ∧
        (∀ ω z, z ∈ cluster ω 0 → (cluster ω 0).Finite →
          {b ∈ cuts ω z | shortPiece ω z b}.ncard = short (pivotalDist ω 0 z) ∧
          ∀ b ∈ cuts ω z, ¬ shortPiece ω z b →
            (∃ x ∈ cluster ω 0, normalizedVolume L β (piece ω b x) < lam ^ γ) →
            stretch ω z) ∧
        bullet (fun ω z => short (pivotalDist ω 0 z)) ≤ ENNReal.ofReal (C * lam ^ (γ / 8)) ∧
        bullet (fun ω z => if lam ^ (-γ / 32) < normalizedVolume L β (cluster ω 0) then
          (pivotalDist ω 0 z).choose n * ENNReal.ofReal (normalizedVolume L β (cluster ω 0))
          else 0) ≤ ENNReal.ofReal (C * lam ^ P) ∧
        (let small := fun q : Fin (n + 1) → Set (Fin 6 → ℤ) =>
           if ∃ j, normalizedVolume L β (q j) < lam ^ γ then (1 : ℝ≥0∞) else 0
         path n a small ≤ ENNReal.ofReal (C * lam ^ (γ / 16)) ∧
         ∀ i, path n (fun j => a j + (if j = i then 1 else 0)) small ≤
           ENNReal.ofReal (C * lam ^ (γ / 32))))
    (n : ℕ) (hn : 2 ≤ n) (heven : Even n) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        ∀ oddStart : Bool,
        let g := ContactGraph.path n oddStart
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        let Γ : ℝ := 1 / (1000 * ((n : ℝ) + 1))
        let c := min (Γ / 32) (2e-5 / 4)
        let loss := fun j => exposureIe L β g root (marks j) (fun _ _ _ _ => 1) -
            exposureIall L β g root (marks j) (fun _ _ _ _ => 1)
        ∀ j : Option (Fin g.n), (∀ i, j = some i → g.odd i = true) →
          0 ≤ loss j ∧ loss j ≤ C * lam ^ c := by
  let Γ : ℝ := 1 / (1000 * ((n : ℝ) + 1))
  let c : ℝ := min (Γ / 32) (2e-5 / 4)
  have hΓ : 0 < Γ := by positivity
  have hΓ1 : Γ ≤ 1 := by
    dsimp only [Γ]
    rw [div_le_one (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) n]
  obtain ⟨τu, hτu, hu0⟩ := h_alternating_open_path_mass_upper n hn heven Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τm, hτm, hm0⟩ := h_individual_genuine_marked_path_bounds n hn heven Cb CopAbs δ M c₀ K K'
    hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τb, hτb, hb0⟩ := h_odd_first_path_shared_boundary_bound n hn Γ hΓ le_rfl Cb CopAbs δ M c₀
    K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨k, hk, Lg, hg⟩ := stopped_growth_lower_bound δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Ls, hs⟩ := Auxiliary269.exists_entryJ_small hc₀ (show (0 : ℝ) < 1 / 2 by norm_num)
  obtain ⟨C1, hC1, L1, h1⟩ := h_genuine_open_path_coefficient_bounds n hn heven δ M c₀ K K' hc₀ hc₀1
  obtain ⟨C2, hC2, L2, h2⟩ := h_endpoint_marked_path_pivotal_cuts n (by omega) Γ hΓ hΓ1 1 one_pos
    δ M c₀ K K' hδ hc₀ hc₀1
  -- The two endpoint marks require the unweighted coefficient and small-piece estimates.
  have hplain :
      ∃ Cp > (0 : ℝ), ∃ Lp : ℕ, ∀ L : ℕ, Lp ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T → 2 < n →
          let g := ContactGraph.path n false
          let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
          let a : Fin g.n → ℕ := markVector [root, Fin.last n]
          1 - Cp * flowLambda L β ^ c ≤ exposureG L β g root a
            (withCutoff L β g a Γ (fun _ _ _ _ => 1)) := by
    refine ⟨C1 + C2, by positivity, max 1 (max Ls (max L1 L2)), ?_⟩
    intro L hL T H β hβ hstart hT hn'
    simp only [max_le_iff] at hL
    obtain ⟨hL₁, hLs, hL1, hL2⟩ := hL
    obtain ⟨hβhalf, hsmall⟩ := Auxiliary269.lambda_le_of_stopped hL₁ H hβ hstart hT
    have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
    have hd := flowLambda_pos hL₁ (by linarith) hβ'
    have hd₁ : flowLambda L β ≤ 1 := (hsmall.trans (hs L hLs hL₁)).trans (by norm_num)
    have hpc : c ≤ 1 / (2 * ((n : ℝ) + 1)) := by
      refine (min_le_left _ _).trans ?_
      dsimp [Γ]
      rw [div_div, one_div_le_one_div (by positivity) (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    have hps : c ≤ Γ / 16 := (min_le_left _ _).trans (by linarith)
    have a1 := (h1 L hL1 T H β hβ hstart hT).1
    obtain ⟨hraw, -, -, -, -, -, -, hsm⟩ := h2 L hL2 T H β hβ hstart hT
    have hmv := markVector_endpoints n (by omega)
    have hu : 1 - C1 * flowLambda L β ^ (1 / (2 * ((n : ℝ) + 1))) ≤
        exposureG L β (ContactGraph.path n false) ⟨0, Nat.zero_lt_succ n⟩
          (markVector [⟨0, Nat.zero_lt_succ n⟩, Fin.last n]) (fun _ _ _ _ => 1) := by
      have h : -(C1 * flowLambda L β ^ (1 / (2 * ((n : ℝ) + 1)))) ≤
          exposureG L β (ContactGraph.path n false) ⟨0, Nat.zero_lt_succ n⟩
            (markVector [⟨0, Nat.zero_lt_succ n⟩, Fin.last n]) (fun _ _ _ _ => 1) - 1 :=
        (abs_le.mp a1).1
      linarith only [h]
    have hsmall : exposureG L β (ContactGraph.path n false) ⟨0, Nat.zero_lt_succ n⟩
        (markVector [⟨0, Nat.zero_lt_succ n⟩, Fin.last n])
        (fun _ A _ _ => if ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ Γ then 1 else 0)
        ≤ C2 * flowLambda L β ^ (Γ / 16) :=
      (congrArg (fun a : Fin (n + 1) → ℕ => exposureG L β (ContactGraph.path n false)
        ⟨0, Nat.zero_lt_succ n⟩ a
        (fun _ A _ _ => if ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ Γ then 1 else 0))
        hmv).trans_le
        ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg hC2.le (Real.rpow_nonneg hd.le _))).mp hsm.1)
    have hraw' : exposureSum L β (ContactGraph.path n false) ⟨0, Nat.zero_lt_succ n⟩
        (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
        (fun ω _ _ => ω none) (markVector [⟨0, Nat.zero_lt_succ n⟩, Fin.last n])
        (fun _ _ _ _ => 1) < ⊤ :=
      (congrArg (fun a : Fin (n + 1) → ℕ => exposureSum L β (ContactGraph.path n false)
        ⟨0, Nat.zero_lt_succ n⟩
        (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
        (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)) hmv).trans_lt hraw
    have hdcut := genuine_cutoff_decomposition L β _ _ Γ hraw'
    have hu' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd₁ hpc) hC1.le
    have hs' := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hd hd₁ hps) hC2.le
    dsimp only
    rw [add_mul]
    linarith only [hu, hsmall, hdcut, hu', hs']
  obtain ⟨Cp, hCp, Lp, hp⟩ := hplain
  refine ⟨min τu (min τm τb), lt_min hτu (lt_min hτm hτb), ?_⟩
  intro τe hτe hτe₀ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cu, hCu, Lu, hu⟩ := hu0 τe hτe (hτe₀.trans (min_le_left _ _)) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cm, hCm, Lm, hm⟩ := hm0 τe hτe
    (hτe₀.trans ((min_le_right _ _).trans (min_le_left _ _))) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Cb', hCb, Lb, hb⟩ := hb0 τe hτe
    (hτe₀.trans ((min_le_right _ _).trans (min_le_right _ _))) Klook profileOrder
    rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop
    Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst
    rowTraceConst rowSplitConst rowEnvelopeConst
  let Cg := max Cm Cp
  have hCg : 0 < Cg := hCm.trans_le (le_max_left _ _)
  refine ⟨Cu + Cg + Cb' / Real.sqrt k, by positivity,
    max 1 (max Lu (max Lm (max Lp (max Lb (max Lg Ls))))), ?_⟩
  intro L hL T hStanding β hβ hstart hT
  have history : EntryHistory L δ M c₀ K K' T := hStanding.1
  simp only [max_le_iff] at hL
  obtain ⟨hL₁, hLu, hLm, hLp, hLb, hLg, hLs⟩ := hL
  obtain ⟨hβhalf, hsmall⟩ := Auxiliary269.lambda_le_of_stopped hL₁ history hβ hstart hT
  have hβreal : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  let lam := flowLambda L β
  have hlam : 0 < lam := flowLambda_pos hL₁ (by linarith) hβreal
  have hlam₁ : lam < 1 := (hsmall.trans (hs L hLs hL₁)).trans_lt (by norm_num)
  obtain ⟨b₀, hb₀pos, hb₀β, hb₀t⟩ := Auxiliary269.exists_entry_time hL₁ hβ hstart
  let β₀ : ℝ≥0 := ⟨b₀, by linarith⟩
  have hb₀ : (β₀ : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.2 (NNReal.coe_le_coe.1 (show (β₀ : ℝ) ≤ (β : ℝ) from hb₀β))).trans_lt hβ
  have hG := (hg L hLg T history β₀ hb₀ hb₀t β hβ hstart hT).2.2
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβreal)
  dsimp only
  intro oddStart
  let g := ContactGraph.path n oddStart
  let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
  let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
  let marks : Option (Fin g.n) → Fin g.n → ℕ :=
    fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
  intro j hj
  let a := marks j
  let one : LabelledTest g a := fun _ _ _ _ => 1
  let cut (γ : ℝ) := withCutoff L β g a γ one
  change 0 ≤ exposureIe L β g root a one - exposureIall L β g root a one ∧
    exposureIe L β g root a one - exposureIall L β g root a one ≤
      (Cu + Cg + Cb' / Real.sqrt k) * lam ^ c
  have hgraph : (∃ m, g = ContactGraph.cycle m) ∨ (∃ n b, g = ContactGraph.path n b) :=
    Or.inr ⟨n, oddStart, rfl⟩
  have hchain (γ : ℝ) (hγ : 0 < γ) :=
    h_conditional_alternating_exposure_chain L hL₁ β hβ γ hγ g hgraph root a
      (fun _ => 1) (fun _ => le_rfl) (fun _ _ _ => 1)
      (fun _ _ => monotone_const) (fun _ _ _ => le_rfl)
  have hcompare : exposureG L β g root a (cut Γ) ≤ exposureJo L β g root a (cut Γ) := by
    simpa [cut, one] using (h_odd_first_distinct_graph_comparison L hL₁ β hβ Γ hΓ g hgraph root a
      (fun _ => 1) (fun _ => le_rfl) (fun _ _ _ => 1)
      (fun _ _ => monotone_const) (fun _ _ _ => le_rfl)).1
  have htilt := (h_labelled_parity_exchange L β hβ g hgraph root a (cut Γ) (by
    intro η η' A ℓ v _
    rfl)).1
  have hboundary : boundaryError L β g root a Γ ≤ Cb' / Real.sqrt k * lam ^ c :=
    (hb L hLb T hStanding β hβ hstart hT oddStart j).trans
      (boundary_rpow_le hlam hlam₁.le hk hCb.le hG)
  have hunit : 0 ≤ exposureUnit L β g a := by
    have hGpos : 0 < flowG L β := (mul_pos hk (Real.rpow_pos_of_pos hlam _)).trans_le hG
    have hχ := chiReal_pos hβreal
    change 0 ≤ cycleUnitT L β n * zetaReal L β ^ (((∑ i, a i : ℕ) : ℤ) - 2)
    unfold cycleUnitT
    positivity
  have hcut_lower : exposureG L β g root a (cut Γ) ≤
      exposureIall L β g root a (cut Γ) + Cb' / Real.sqrt k * lam ^ c := by
    have hr := boundary_split (a := a) L β root Γ hunit
    change exposureJo L β g root a (cut Γ) ≤ exposureJo L β g root a
      (fun η A ℓ v => cut Γ η A ℓ v * ENNReal.ofReal (Real.exp (-(β : ℝ) * sharedBoundary L g A))) +
      boundaryError L β g root a Γ at hr
    rw [← htilt] at hr
    have hc : exposureI L β g root a (cut Γ) ≤ exposureIall L β g root a (cut Γ) := by
      simpa [cut, one] using (hchain Γ hΓ).1
    exact hcompare.trans (hr.trans (add_le_add hc hboundary))
  have hupper : exposureIe L β g root a one ≤ 1 + Cu * lam ^ c := by
    have hu' := hu L hLu T hStanding β hβ hstart hT oddStart
    have hp := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hlam hlam₁.le (min_le_right (Γ / 32) (2e-5 / 4 : ℝ))) hCu.le
    refine le_trans ?_ (add_le_add (le_refl (1 : ℝ)) hp)
    cases j with
    | none => exact hu'.2.1
    | some i => exact (hu'.2.2 i (hj i rfl)).2
  have hnonneg : 0 ≤ exposureIe L β g root a one - exposureIall L β g root a one := by
    have htend := tendsto_rpow_atTop_of_base_lt_one lam (by linarith) hlam₁
    have hevent : ∀ᶠ γ : ℝ in atTop, lam ^ γ < (zetaReal L β)⁻¹ :=
      htend.eventually (gt_mem_nhds (inv_pos.mpr hζ))
    obtain ⟨γ, hγpos, hγ⟩ := ((eventually_gt_atTop (0 : ℝ)).and hevent).exists
    have hle : exposureIall L β g root a (cut γ) ≤ exposureIe L β g root a (cut γ) := by
      simpa [cut, one] using (hchain γ hγpos).2.1 (Or.inr (by
        intro z η A ℓ v
        simp))
    rw [show cut γ = withCutoff L β g a γ (fun _ _ _ _ => 1) from rfl,
      uncut_Iall hζ hγ.le, uncut_Ie hζ hγ.le] at hle
    exact sub_nonneg.mpr hle
  refine ⟨hnonneg, ?_⟩
  have hlower_marked (i : Fin g.n) :
      1 - Cm * lam ^ c ≤ exposureG L β g root (marks (some i))
        (withCutoff L β g (marks (some i)) Γ fun _ _ _ _ => 1) := by
    rw [path_genuine_cut_colour L β n oddStart root (marks (some i)) Γ]
    have hm' : |exposureG L β (ContactGraph.path n false) root (marks (some i))
        (withCutoff L β (ContactGraph.path n false) (marks (some i)) Γ fun _ _ _ _ => 1) - 1|
        ≤ Cm * lam ^ c := (hm L hLm T hStanding β hβ hstart hT i).2.2
    linarith only [(abs_le.mp hm').1]
  have hcut_le : exposureIall L β g root a (cut Γ) ≤ exposureIall L β g root a one :=
    cutoff_Iall_le hβ oddStart a Γ hunit
  have hG_upper : exposureG L β g root a (cut Γ) ≤
      exposureIall L β g root a one + Cb' / Real.sqrt k * lam ^ c :=
    hcut_lower.trans (add_le_add hcut_le le_rfl)
  have hbound_of_genuine (hlower : 1 - Cg * lam ^ c ≤ exposureG L β g root a (cut Γ)) :
      exposureIe L β g root a one - exposureIall L β g root a one ≤
        (Cu + Cg + Cb' / Real.sqrt k) * lam ^ c := by
    rw [add_mul, add_mul]
    linarith only [hupper, hlower, hG_upper]
  cases j with
  | some i =>
    apply hbound_of_genuine
    exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_left Cm Cp)
      (Real.rpow_nonneg hlam.le _)) 1).trans (hlower_marked i)
  | none =>
    by_cases htwo : n = 2
    · subst n
      rw [show exposureIe L β g root a one = exposureIall L β g root a one from
        path_two_all_even L β oddStart a one, sub_self]
      positivity
    · apply hbound_of_genuine
      have he : exposureG L β g root a (cut Γ) =
          exposureG L β (ContactGraph.path n false) root a
            (withCutoff L β (ContactGraph.path n false) a Γ fun _ _ _ _ => 1) :=
        path_genuine_cut_colour L β n oddStart root a Γ
      rw [he]
      exact (sub_le_sub_left (mul_le_mul_of_nonneg_right (le_max_right Cm Cp)
        (Real.rpow_nonneg hlam.le _)) 1).trans (hp L hLp T history β hβ hstart hT (by omega))

end Z6

end
