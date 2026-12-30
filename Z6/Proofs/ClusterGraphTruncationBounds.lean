module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Proofs.ClusterGraphTruncationBoundsAux
public import Z6.Proofs.ClusterGraphTruncationBoundsAux2
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.TripleContactPairMoments
import Z6.Assembly.StoppedPositiveLossBounds

/-!
# Cluster graph truncation bounds

The second pair moment comes from the triple-contact input instead of an extra hypothesis.
-/

public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
open Z6.Auxiliary2975.ClusterGraphTruncationBounds (spanning rewire parallel_core exponent_step core_transfer
  core contact pairMass exception connectedAt reroot raw_finite cycle_card)

namespace Z6

theorem cluster_graph_truncation_bounds_alt_of_inputs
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
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  obtain ⟨Cabs, hCabs, hTr⟩ := h_triple_contact_pair_moments δ M c₀ K K' hδ hc₀ hc₁
  obtain ⟨_, _, LT2, hT2⟩ := hTr 2 le_rfl
  let R : ℝ := max 6 Cabs
  have hR6 : 6 ≤ R := le_max_left _ _
  have hRC : Cabs ≤ R := le_max_right _ _
  have hR : 1 ≤ R := by linarith
  have hR' := zero_lt_one.trans_le hR
  obtain ⟨τe₀, hτe₀, hKall⟩ := h_graph_core_mark_and_contact_costs s (∑ i, a i) hs hd hd'
    γ γ hγ hγ (le_mul_of_one_le_left hγ.le hs1) Cb CopAbs δ M c₀ K K' hδ hc₀ hc₁
    rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨τe₀, hτe₀, ?_⟩
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨LK, hK⟩ := hKall τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  choose f hf hfix hcard using spanning u w loopless connected
  let F := fun e : Option (Fin s) => e.elim id f
  let G := fun e => contact (u ∘ F e) (w ∘ F e)
  have HC (e) : connectedAt (G e) := by cases e with
    | none => exact connected
    | some j => exact hf j
  choose CG hCG hG using fun p : Option (Fin s) × Fin v => h_genuine_graph_leaf_sums_and_truncation
    v s hs (u ∘ F p.1) (w ∘ F p.1) p.2 (fun j => loopless _) (HC p.1) a hd hd' γ (P + 2) hγ (by positivity)
      1 le_rfl δ M c₀ K K' hc₀ hc₁
  choose LG hG' using hG
  obtain ⟨CJ,hCJ,LJ,hJ⟩ := h_odd_first_graph_exceptional_shape_bound
    v s hs u w root loopless connected a hd hd' γ P hγ hP δ M c₀ K K' hc₀ hc₁
  obtain ⟨D,hD⟩ := (Set.finite_range CG).bddAbove
  have hg (p) := show CG p ≤ D from hD (Set.mem_range_self p)
  let C := max D CJ
  have hC : 0 < C := hCJ.trans_le (le_max_right _ _)
  let N := Finset.univ.sup LG
  obtain ⟨LP,hP₂⟩ := stopped_positive_loss_bounds δ M c₀ K K' hc₀ hc₁
  refine ⟨s * (C + R), by positivity, max LP (max (max N LJ) (max LK (max (max 1 ⌈c₀⁻¹⌉₊) LT2))), ?_⟩
  intro L hL T H β hβ hs₀ ht graph lam Gχ Z bad event degree onCycle full rawG rawJo
  have h1 : 1 ≤ L := by omega
  obtain ⟨hl,hl'⟩ := Auxiliary242.lambda_le_one h1 (by omega) H.1 hβ hs₀ ht
  have hflow := Auxiliary282.flowG_pos_stopped h1 H.1 hβ hs₀ ht
  have hg' (p) : LG p ≤ L := (Finset.le_sup (f := LG) (Finset.mem_univ p)).trans
    (show N ≤ L by omega)
  have hsc : C + R ≤ s * (C + R) := le_mul_of_one_le_left (by positivity) hs1
  have htG (e : Option (Fin s)) (p : Fin v) : exposureG L β (G e) p a (withCutoff L β (G e) a γ
      (fun _ A _ _ => if exception (G e) L β γ A then 1 else 0)) ≤ C * lam ^ (P + 2) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (((hg (e,p)).trans (le_max_left _ _)))
      (Real.rpow_nonneg hl.le _))
    refine le_trans (le_of_eq ?_) (hG' (e,p) L (hg' _) T H.1 β hβ hs₀ ht).1
    congr 2
    funext η A ℓ t
    split_ifs with h h' h' <;> first | rfl | exact (h' h).elim | exact (h h').elim
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact raw_finite hβ (graph (fun _ => false)) root a connected _ _ Finset.univ
      (fun _ _ h => ⟨fun i _ => h.1 i, fun i hi => (hi (Finset.mem_univ i)).elim⟩)
  · refine ((hG' (none,root) L (hg' _) T H.1 β hβ hs₀ ht).1).trans ?_
    refine mul_le_mul (((hg _).trans (le_max_left D CJ)).trans
      ((le_add_of_nonneg_right hR'.le).trans hsc)) ?_ (Real.rpow_nonneg hl.le _) (by positivity)
    exact Real.rpow_le_rpow_of_exponent_ge hl hl' (by linarith)
  · intro odd ho hdg
    refine ⟨?_, ((hJ L (by omega) T H.1 β hβ hs₀ ht odd ho hdg).1).trans ?_⟩
    · apply raw_finite hβ (graph odd) root a connected _ _ ((graph odd).parityClass true)
      intro ω A hA
      refine ⟨hA.1, fun i hi => hA.2.2 i ?_⟩
      simpa [ContactGraph.parityClass] using hi
    · exact mul_le_mul_of_nonneg_right ((le_max_right D CJ).trans
        ((le_add_of_nonneg_right hR'.le).trans hsc)) (Real.rpow_nonneg hl.le _)
  · have hpair : pairMass L β 1 ≤ ENNReal.ofReal (R * lam) := by
      obtain ⟨_, hf, he, hp, _⟩ := hP₂ L (by omega) T H.1 β hβ (by
        have hspos : 0 ≤ entryS0 L := by unfold entryS0; positivity
        linarith) ht
      have hf' : pairMass L β 1 < ⊤ := by simpa only [pairMass, pow_one] using hf
      rw [← ENNReal.ofReal_toReal hf'.ne]
      refine ENNReal.ofReal_le_ofReal (le_trans ?_
        (mul_le_mul_of_nonneg_right hR6 hl.le))
      simpa only [pairMass, pow_one] using he.symm.le.trans hp
    have hpair2 : pairMass L β 2 ≤ ENNReal.ofReal (R * lam ^ (1 + 1/2000 : ℝ)) := by
      obtain ⟨h2, _⟩ := hT2 L (by omega) T H.1 β hβ hs₀ ht
      refine le_trans h2 (ENNReal.ofReal_le_ofReal ?_)
      exact mul_le_mul hRC (Real.rpow_le_rpow_of_exponent_ge hl hl' (by norm_num))
        (Real.rpow_nonneg hl.le _) hR'.le
    have h (k : ℕ) (q : ℝ) (hq : q ≤ 2) (hk : v + (k + 1) ≤ s + 2)
        (hp : pairMass L β k ≤ ENNReal.ofReal (R * lam ^ (q - (25 * s - 8) * γ))) :
        full ≤ s * (C + R) * lam ^ (q - 30 * s * γ) := by
      obtain ⟨_,hleaf,hedge,hcost⟩ := hK L (by omega) T H β hβ hs₀ ht
      refine (rewire u w hs a root f hfix hf hβ hflow γ).trans ?_
      rw [mul_assoc, show (s : ℝ) * ((C + R) * lam ^ (q - 30 * s * γ)) =
        ∑ _ : Fin s, (C + R) * lam ^ (q - 30 * s * γ) by simp]
      apply Finset.sum_le_sum
      intro e _
      have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
      have hc : core (G (some e)) L β γ (R * lam ^ (q - (25 * s - 8) * γ)) := by
        let J : Finset (Fin s) := Finset.univ.filter fun j => f e j = e
        have hk' : k + 1 ≤ J.card := Nat.le_of_add_le_add_left (hk.trans (hcard e))
        refine parallel_core (G (some e)) (u e) (w e) (loopless e) hl hl'
          (zero_lt_one.trans_le (one_le_zetaReal (by simpa using hβ))) hγ J ?_ hk' hp hflow hχ hedge
        intro j hj
        change Fin s at j
        have hj' : f e j = e := (Finset.mem_filter.mp (show j ∈ J from hj)).2
        exact congrArg (fun i => (u i, w i)) hj'
      apply exponent_step hl hl' hγ hP hC hq hR (hcost s le_rfl).1
      exact core_transfer (G (some e)) rfl (hf e) root a hd' hβ hγ hl hl' hflow
        hleaf hedge (htG (some e)) (mul_nonneg hR'.le (Real.rpow_nonneg hl.le _)) hc
    have hbudget : 0 ≤ (25 * (s : ℝ) - 8) * γ := mul_nonneg (by linarith) hγ.le
    have widen {k : ℕ} {q q' : ℝ} (hb : q' - (25 * (s : ℝ) - 8) * γ ≤ q)
        (hp : pairMass L β k ≤ ENNReal.ofReal (R * lam ^ q)) :
        pairMass L β k ≤ ENNReal.ofReal (R * lam ^ (q' - (25 * (s : ℝ) - 8) * γ)) :=
      hp.trans (ENNReal.ofReal_le_ofReal
        (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hl hl' hb) hR'.le))
    refine ⟨fun hcy => h 1 1 (by norm_num) (by have := cycle_card u w loopless connected hcy; omega)
      (widen (sub_le_self _ hbudget) (by simpa only [Real.rpow_one] using hpair)), ?_⟩
    intro _ hv
    exact h 2 _ (by norm_num) (by omega) (widen (sub_le_self _ hbudget) hpair2)

end Z6
