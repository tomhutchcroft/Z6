module

public import Mathlib
public import Z6.Assembly.LabelledParityExchange
public import Z6.Assembly.OddFirstDistinctGraphComparison
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Proofs.AlternatingOpenPathAllEvenLossBound

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus Filter Classical
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

public section

namespace Z6

set_option linter.unusedVariables false in

theorem alternating_open_path_all_even_loss_bound_of_inputs
    (h_conditional_alternating_exposure_chain :
    ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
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
    ∀ (n : ℕ) (hn : 2 ≤ n) (heven : Even n) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
    ∀ (n : ℕ) (hn : 2 ≤ n) (heven : Even n) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8)
    (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
    ∀ (n : ℕ) (hn : 2 ≤ n) (Γ : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / (1000 * ((n : ℝ) + 1))) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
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
    ∀ (n : ℕ) (hn : 2 ≤ n) (heven : Even n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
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
    ∀ (n : ℕ) (hn : 1 ≤ n) (γ : ℝ) (hγ : 0 < γ) (hγ₁ : γ ≤ 1) (P : ℝ) (hP : 0 < P) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1),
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
  exact Z6.alternating_open_path_all_even_loss_bound_alt_of_inputs Z6.labelled_parity_exchange Z6.odd_first_distinct_graph_comparison h_conditional_alternating_exposure_chain h_alternating_open_path_mass_upper h_individual_genuine_marked_path_bounds h_odd_first_path_shared_boundary_bound h_genuine_open_path_coefficient_bounds h_endpoint_marked_path_pivotal_cuts n hn heven Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
