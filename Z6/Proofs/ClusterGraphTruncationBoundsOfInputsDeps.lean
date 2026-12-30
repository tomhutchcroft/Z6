module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.ClusterGraphTruncationBounds

/-!
# Cluster graph truncation bounds, conditional on five inputs

The five hypotheses are genuine truncation, odd-first truncation, core reduction, loop cores and
triple contact.
-/

public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

theorem cluster_graph_truncation_bounds_of_inputs
    (h_genuine_graph_leaf_sums_and_truncation : ∀ (v s : ℕ) (_hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v)
    (_loopless : ∀ j, u j ≠ w j)
    (_connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (_hd : 2 ≤ ∑ i, a i) (_hd' : (∑ i, a i) ≤ 4)
    (γ P : ℝ) (_hγ : 0 < γ) (_hP : 0 < P) (k : ℕ) (_hk : 1 ≤ k)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, lam ^ (-γ) < Z (A i)) ∨
          (∃ i, lam ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ j, ENNReal.ofReal (Gχ * lam ^ (-γ)) < mergeRate L (A (u j)) (A (w j))
        let event := fun odd => withCutoff L β (graph odd) a γ
          (fun _ A _ _ => if bad A then 1 else 0)
        exposureG L β (graph (fun _ => false)) root a (event (fun _ => false)) ≤ C * lam ^ P ∧
        ∀ A : Finset (Fin 6 → ℤ), A.Nonempty →
          (∑' y, ENNReal.ofReal (attachWeight L A y) *
            percolationMeasure L β {ω | y ∉ A ∧ ENNReal.ofReal (lam ^ γ * zetaReal L β) ≤
              ((clusterOff A ω y).encard : ℝ≥0∞)}) ≤
                ENNReal.ofReal (Gχ * lam ^ (-γ) * Z A * attachRate L β 1 A) ∧
          attachMoment L β A k ≤ ENNReal.ofReal (C * Gχ * zetaReal L β ^ k * Z A / flowG L β))
    (h_odd_first_graph_exceptional_shape_bound : ∀ (v s : ℕ) (_hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v)
    (_loopless : ∀ j, u j ≠ w j)
    (_connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (_hd : 2 ≤ ∑ i, a i) (_hd' : (∑ i, a i) ≤ 4)
    (γ P : ℝ) (_hγ : 0 < γ) (_hP : 0 < P)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, lam ^ (-γ) < Z (A i)) ∨
          (∃ i, lam ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ j, ENNReal.ofReal (Gχ * lam ^ (-γ)) < mergeRate L (A (u j)) (A (w j))
        let event := fun odd => withCutoff L β (graph odd) a γ
          (fun _ A _ _ => if bad A then 1 else 0)
        let degree := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
        ∀ odd, (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) →
          exposureJo L β (graph odd) root a (event odd) ≤ C * lam ^ P ∧
          ((∃ i, degree i = 1) →
            ∀ (i : Fin v) (g : Finset (Fin 6 → ℤ) → ℝ≥0∞),
              (∀ (z : Fin 6 → ℤ) A, g (A.image (· + z)) = g A) →
              let moment := fun (j : Fin v) (f : Finset (Fin 6 → ℤ) → ℝ≥0∞) =>
                volumeBiased L β (finLift fun A => ENNReal.ofReal
                  (Z A ^ ((degree j + a j : ℕ) - (2 : ℤ))) * f A)
              exposureSum L β (graph odd) root
                (fun ω A => (∀ j ∈ (graph odd).parityClass true, (A j : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
                  Set.InjOn A ((graph odd).parityClass true : Set (Fin v)) ∧
                  ∀ j ∈ (graph odd).parityClass false,
                    (A j : Set (Fin 6 → ℤ)) ∈ clustersOff ((graph odd).oddUnion A) (ω (some j)))
                (fun ω A j => if odd j then ω none else closeAt ((graph odd).oddUnion A) (ω (some j))) a
                (withCutoff L β (graph odd) a γ fun _ A _ _ => g (A i)) ≤
                  ENNReal.ofReal (exposureUnit L β (graph odd) a) *
                ENNReal.ofReal (flowG L β ^ (-(s : ℤ))) * moment i g *
                  ∏ j ∈ Finset.univ.erase i, moment j (fun A => if lam ^ γ ≤ Z A then 1 else 0)) ∧
          ((∀ i, degree i = 2) → ∀ (k : Fin s) (A : Fin v → Finset (Fin 6 → ℤ)),
            mergeRate L (A (u k)) (A (w k)) ≤ ENNReal.ofReal (Gχ * lam ^ (-γ)) →
            (∏ j, mergeRate L (A (u j)) (A (w j))) ≤ ENNReal.ofReal (Gχ * lam ^ (-γ)) *
              ∏ j ∈ Finset.univ.erase k, mergeRate L (A (u j)) (A (w j))))
    (h_graph_core_mark_and_contact_costs : ∀ (s d : ℕ) (_hs : 1 ≤ s) (_hd : 2 ≤ d) (_hd' : d ≤ 4) (γ ν : ℝ) (_hγ : 0 < γ) (_hν : 0 < ν)
    (_hν' : ν ≤ s * γ) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀)
    (_hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let lam := flowLambda L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let good := fun A => lam ^ γ ≤ Z A ∧ Z A ≤ lam ^ (-γ) ∧
          max (attachRate L β 1 A) (attachRate L β 2 A) ≤ lam ^ (-3 * γ)
        let Gχ := flowG L β * chiReal L β
        (∀ A B : Fin d → Finset (Fin 6 → ℤ), (∀ i, good (A i) ∧ good (B i)) →
          (∏ i, ((A i).card : ℝ)) ≤ lam ^ (-8 * γ) * ∏ i, ((B i).card : ℝ)) ∧
        (∀ A, good A →
          (∑' y, ENNReal.ofReal (attachWeight L A y) *
            percolationMeasure L β {ω | y ∉ A ∧ ENNReal.ofReal (lam ^ γ * zetaReal L β) ≤
              ((clusterOff A ω y).encard : ℝ≥0∞)}) ≤ ENNReal.ofReal (Gχ * lam ^ (-5 * γ))) ∧
        (∀ A B : Finset (Fin 6 → ℤ), mergeRate L A B ≤ ENNReal.ofReal (Gχ * lam ^ (-γ)) →
          mergeRate L A B ≤ ENNReal.ofReal (Gχ * lam ^ (-5 * γ))) ∧
        ∀ m ≤ s, lam ^ (-8 * γ) * (lam ^ (-5 * γ)) ^ m ≤ lam ^ (-(5 * s + 8 : ℝ) * γ) ∧
          lam ^ (-(5 * s + 8 : ℝ) * γ) * lam ^ (-ν) ≤ lam ^ (-30 * s * γ))
    (h_minimal_cycle_graph_masses : ∀ (v s : ℕ) (u w : Fin s → Fin v) (root : Fin v) (_loopless : ∀ j, u j ≠ w j)
    (_connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (i j : Fin v) (_hij : i ≠ j) (ν : ℝ) (_hν : 0 < ν) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph : ContactGraph := ⟨v, s, fun k => (u k, w k), fun _ => false, false⟩
        let total := exposureG L β graph root (markVector [i, j]) (fun _ _ _ _ => 1)
        let bound := fun (ex : ℝ) => C * flowLambda L β ^ ex
        let deg := fun i => (Finset.univ.filter fun k => u k = i ∨ w k = i).card
        let onCycle := fun j => Relation.ReflTransGen
          (fun a b => ∃ k, k ≠ j ∧ ((u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a))) (u j) (w j)
        let away := fun c a b => Relation.ReflTransGen (fun x y => x ≠ c ∧ y ≠ c ∧
          ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) a b
        ((∀ k, deg k = 2) → total ≤ bound (1 - ν)) ∧
        ((∀ k, onCycle k) → deg i = 3 → deg j = 3 → (∀ k, k ≠ i → k ≠ j → deg k = 2) →
          total ≤ bound (1 + 1 / 250 - ν)) ∧
        (∀ c, c ≠ i → c ≠ j → deg c = 4 → (∀ k, k ≠ c → deg k = 2) →
          (∀ k, onCycle k) → ¬ away c i j → total ≤ bound (1 + 1 / 2000 - ν)))
    (h_triple_contact_pair_moments : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 2 ≤ j → ∃ Cj : ℝ, 0 < Cj ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        pair (fun A B => Y A B ^ 2) ≤ ENNReal.ofReal (C * d ^ (1 + 1/250 : ℝ)) ∧
        pair (fun A B => Y A B ^ j) ≤ ENNReal.ofReal (Cj * d ^ (1 + 1/500 : ℝ)))
    (v s : ℕ) (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v) (loopless : ∀ j, u j ≠ w j)
    (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (hd' : (∑ i, a i) ≤ 4) (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
        Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
        rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
        rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
        rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let graph := fun odd : Fin v → Bool => (⟨v, s, fun j => (u j, w j), odd, false⟩ : ContactGraph)
        let lam := flowLambda L β
        let Gχ := flowG L β * chiReal L β
        let Z := fun A : Finset (Fin 6 → ℤ) => normalizedVolume L β A
        let bad := fun A : Fin v → Finset (Fin 6 → ℤ) =>
          (∃ i, lam ^ (-γ) < Z (A i)) ∨
          (∃ i, lam ^ (-3 * γ) < max (attachRate L β 1 (A i)) (attachRate L β 2 (A i))) ∨
          ∃ j, ENNReal.ofReal (Gχ * lam ^ (-γ)) < mergeRate L (A (u j)) (A (w j))
        let event := fun odd => withCutoff L β (graph odd) a γ
          (fun _ A _ _ => if bad A then 1 else 0)
        let degree := fun i => (Finset.univ.filter fun j => u j = i ∨ w j = i).card
        let onCycle := fun j => Relation.ReflTransGen
          (fun a b => ∃ k, k ≠ j ∧ ((u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a))) (u j) (w j)
        let full := exposureG L β (graph (fun _ => false)) root a
          (withCutoff L β (graph (fun _ => false)) a γ fun _ _ _ _ => 1)
        let rawG := exposureSum L β (graph (fun _ => false)) root
          (fun ω A => (∀ i, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧ Function.Injective A)
          (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
        let rawJo := fun odd => exposureSum L β (graph odd) root
          (fun ω A => (∀ i ∈ (graph odd).parityClass true, (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω none)) ∧
            Set.InjOn A ((graph odd).parityClass true : Set (Fin v)) ∧
            ∀ i ∈ (graph odd).parityClass false,
              (A i : Set (Fin 6 → ℤ)) ∈ clustersOff ((graph odd).oddUnion A) (ω (some i)))
          (fun ω A i => if odd i then ω none else closeAt ((graph odd).oddUnion A) (ω (some i))) a
          (fun _ _ _ _ => 1)
        rawG < ⊤ ∧
        exposureG L β (graph (fun _ => false)) root a (event (fun _ => false)) ≤ C * lam ^ P ∧
        (∀ odd, (∀ j, odd (u j) ≠ odd (w j)) → (∀ i, degree i ≤ 2) →
          rawJo odd < ⊤ ∧ exposureJo L β (graph odd) root a (event odd) ≤ C * lam ^ P) ∧
        ((∃ j, onCycle j) → full ≤ C * lam ^ (1 - 30 * s * γ)) ∧
        ((∀ j, onCycle j) → v + 1 ≤ s → full ≤ C * lam ^ (1 + 1 / 2000 - 30 * s * γ)) := by
  have _ := h_minimal_cycle_graph_masses
  exact cluster_graph_truncation_bounds_alt_of_inputs h_genuine_graph_leaf_sums_and_truncation
    h_odd_first_graph_exceptional_shape_bound h_graph_core_mark_and_contact_costs
    h_triple_contact_pair_moments v s hs u w root loopless connected a hd hd' γ P hγ hP
    Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁ rowLoss rowDecay rowWindow rowPower rowWidth

end Z6
