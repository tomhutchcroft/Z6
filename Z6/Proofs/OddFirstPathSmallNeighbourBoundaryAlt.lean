module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TwoPoint.Translation
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Proofs.OddFirstPathSmallNeighbourBoundary
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Proofs.GenuineParityIdentificationMass
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.FlowVariables

/-! # Small neighbour rate on the retained path -/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace OddFirstPathSmallNeighbourBoundaryAlt2
open Auxiliary1024 Auxiliary164
noncomputable section

theorem exists_pos_le_all {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ m > (0 : ℝ), ∀ i, m ≤ f i := by
  by_cases h : Nonempty ι
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩
  · exact ⟨1, one_pos, fun i => (h ⟨i⟩).elim⟩

def CycleBoundAlt (t : ℕ) (γ δ M c₀ : ℝ) (K K' : ℕ → ℝ) (Cb CopAbs : ℝ)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) : Prop :=
  ∀ (v : ℕ) (u w : Fin (t+1) → Fin v) (r : Fin v)
    (_ : ∀ k, u k ≠ w k)
    (_ : ∀ i j, Relation.ReflTransGen
      (fun x y => ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) i j)
    (a : Fin v → ℕ) (_ : (∑ i, a i) = 2)
    (_ : ∃ j, Relation.ReflTransGen (fun x y => ∃ k, k ≠ j ∧
      ((u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x))) (u j) (w j)),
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
      let g : ContactGraph := ⟨v, t+1, fun j => (u j, w j), fun _ => false, false⟩
      full L β g r a γ < ⊤ ∧
      (full L β g r a γ).toReal / cycleUnitT L β (t+1) ≤
        C * flowLambda L β ^ (1 - 30 * ((t : ℝ) + 1) * γ)

variable {γ δ M c₀ : ℝ} {K K' : ℕ → ℝ} {Cb CopAbs : ℝ}
  {rowLoss rowDecay rowWindow rowPower rowWidth : ℝ}

theorem job_bound {t : ℕ}
    (h : CycleBoundAlt t γ δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth)
    (j : Job t) :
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
        flowTime L β ≤ T → good j.1 →
        cost L β γ j < ⊤ ∧ (cost L β γ j).toReal / cycleUnitT L β (t+1) ≤
          C * flowLambda L β ^ (1 - 30 * ((t : ℝ) + 1) * γ) := by
  obtain ⟨d, b⟩ := j
  by_cases hd : good d
  · obtain ⟨τ, hτ, H⟩ := h b.1.val (leftEnd d b) (rightEnd d b) (b.2.val d.2.1)
      (fun k he => bipartite d hd k (b.2.property.2 _ _ he))
      (connected d b) (marks _ b (labels d)) (degree_two d b) (has_cycle d b)
    refine ⟨τ, hτ, fun τe h1 h2 Klook po rco rmo rto Re ae rr rth rc CI Cweak Cop Cprofile Cmark
      Cform rcc rpc rtc rpv rsc rtr rsp rev => ?_⟩
    obtain ⟨C, hC, L₀, H'⟩ := H τe h1 h2 Klook po rco rmo rto Re ae rr rth rc CI Cweak Cop Cprofile
      Cmark Cform rcc rpc rtc rpv rsc rtr rsp rev
    exact ⟨C, hC, L₀, fun L hL T hT β hβ hs ht _ => H' L hL T hT β hβ hs ht⟩
  · refine ⟨1, one_pos, fun τe _ _ Klook po rco rmo rto Re ae rr rth rc CI Cweak Cop Cprofile
      Cmark Cform rcc rpc rtc rpv rsc rtr rsp rev => ?_⟩
    exact ⟨1, one_pos, 0, fun _ _ _ _ _ _ _ _ h' => (hd h').elim⟩

theorem uniform {t : ℕ}
    (h : CycleBoundAlt t γ δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth) :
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
        flowTime L β ≤ T → 0 < flowG L β ∧
        ∀ d : Data t, good d →
        (∀ b, cost L β γ (t := t) ⟨d, b⟩ < ⊤) ∧
        (∑ b, (cost L β γ (t := t) ⟨d, b⟩).toReal) / cycleUnitT L β (t+1) ≤
          C * flowLambda L β ^ (1 - 30 * ((t : ℝ) + 1) * γ) := by
  choose τ hτ H using job_bound h
  obtain ⟨τ₀, hτ₀, hle⟩ := exists_pos_le_all τ hτ
  refine ⟨τ₀, hτ₀, fun τe h1 h2 Klook po rco rmo rto Re ae rr rth rc CI Cweak Cop Cprofile
    Cmark Cform rcc rpc rtc rpv rsc rtr rsp rev => ?_⟩
  choose C hC L₀ H' using fun j => H j τe h1 (h2.trans (hle j)) Klook po rco rmo rto Re ae rr rth
    rc CI Cweak Cop Cprofile Cmark Cform rcc rpc rtc rpv rsc rtr rsp rev
  have hsum : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => (hC j).le
  refine ⟨1 + ∑ j, C j, by positivity, (∑ j, L₀ j) + 1, ?_⟩
  intro L hL T hT β hβ hs ht
  refine ⟨Auxiliary282.flowG_pos_stopped (by omega) hT.1 hβ hs ht, ?_⟩
  intro d hd
  let φ (b : Index (aug d)) : Job t := ⟨d, b⟩
  have hφ : Function.Injective φ := fun x y hxy => eq_of_heq (Sigma.mk.inj hxy).2
  have hL' (b) : L₀ (φ b) ≤ L := by
    have := Finset.single_le_sum (f := L₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (φ b))
    omega
  have hb (b) := H' (φ b) L (hL' b) T hT β hβ hs ht hd
  refine ⟨fun b => (hb b).1, ?_⟩
  have hlam : 0 ≤ flowLambda L β := by
    have hβ' := (Auxiliary269.lambda_le_of_stopped (by omega) hT.1 hβ hs ht).1
    exact (flowLambda_pos (by omega) (by linarith : 0 < (β : ℝ)) (by simpa using hβ)).le
  rw [Finset.sum_div]
  refine (Finset.sum_le_sum (fun b _ => (hb b).2)).trans ?_
  rw [← Finset.sum_mul]
  refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlam _)
  rw [← Finset.sum_image (f := C) (fun x _ y _ he => hφ he)]
  exact (Finset.sum_le_univ_sum_of_nonneg fun j => (hC j).le).trans
    (le_add_of_nonneg_left zero_le_one)

end
end OddFirstPathSmallNeighbourBoundaryAlt2
open OddFirstPathSmallNeighbourBoundaryAlt2 Auxiliary1024

theorem odd_first_path_small_neighbour_boundary_of_inputs

    (h_cluster_graph_truncation_bounds : ∀ (v s : ℕ) (_hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v) (_loopless : ∀ j, u j ≠ w j)
    (_connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (_hd : 2 ≤ ∑ i, a i) (_hd' : (∑ i, a i) ≤ 4) (γ P : ℝ) (_hγ : 0 < γ) (_hP : 0 < P)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
        ((∀ j, onCycle j) → v + 1 ≤ s → full ≤ C * lam ^ (1 + 1 / 2000 - 30 * s * γ)))
    (h_stopped_scale_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
    EntryHistory L δ M c₀ K K' T →
    (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
      flowTime L β₀ = entryS0 L →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        (let Δ := flowTime L βt - entryS0 L
        let lambda₀ := flowLambda L β₀
        let lambdaT := flowLambda L βt
        lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
        (let θ₀ := (3 + δ) / (21 / 2 - δ)
        θ₀ < 0.287 ∧
        flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
        c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
    (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
      |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
      |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
      (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
        flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
        flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
      (∀ βs : ℝ≥0, βs ≤ βt →
        flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
        let d := flowLambda L βt
        let ε := Cw * d * Real.log (1 / d)
        let h := flowTime L βt - flowTime L βs
        flowLambda L βs ≤ 2 * d ∧
        |flowG L βs / flowG L βt - 1| ≤ ε ∧
        |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
        |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
      (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
        flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
      1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
      c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
      (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
      (let Site := Fin 6 → ℤ
      let G := flowG L β
      let χ := chiReal L β
      let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
      let E := rootBracket L β (fun ω A =>
        ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
          (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
            (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
      lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
      p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
      (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let nχ := flowG L β * chiReal L β / aβ
      nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (_h_odd_first_distinct_graph_comparison : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0)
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
    (s : ℕ) (hs : 2 ≤ s) (Γ : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / (1000 * ((s : ℝ) + 1))) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        let χ := chiReal L β
        ∀ oddStart : Bool,
        let g := ContactGraph.path s oddStart
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ s⟩
        ∀ (O E E' : Fin g.n), g.odd O = true → g.odd E = false → g.odd E' = false → E ≠ E' →
        ∀ H : Fin g.n, (E = root ∨ E = Fin.last s) →
          (∃ e, g.ends e = (E, H) ∨ g.ends e = (H, E)) →
        let a := markVector [O, E']
        let f := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) =>
          ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L (A O) (A E ∩ A E')).toReal)))
        let rate := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) => (mergeRate L (A H) (A E)).toReal
        let cap := G ^ (3 / 2 : ℝ) * χ
        exposureJo L β g root a (withCutoff L β g a Γ fun _ A _ _ =>
          if rate A ≤ cap then f A else 0) ≤
            C * lam ^ (1 - (30 * (s : ℝ) + 1) * Γ) / Real.sqrt G ∧
        (∀ (A : Fin g.n → Finset (Fin 6 → ℤ)),
          f A ≤ ENNReal.ofReal ((β : ℝ) * ∑ z ∈ A E' ∩ A E, attachWeight L (A O) z)) ∧
        (∀ (A : Fin g.n → Finset (Fin 6 → ℤ)) (z : Fin 6 → ℤ),
          ENNReal.ofReal cap *
            percolationMeasure L β
              {ω | ENNReal.ofReal (lam ^ Γ * zetaReal L β) ≤
                ((clusterOff (g.oddUnion A) ω z).encard : ℝ≥0∞)} ≤
              ENNReal.ofReal (Real.sqrt G * G * χ ^ 2 * lam ^ (-Γ) / zetaReal L β)) ∧
        (β : ℝ) * Real.sqrt G * G * χ ^ 2 / zetaReal L β ≤ C / Real.sqrt G := by
  obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
  have ht : 1 ≤ t := by omega
  have hc : CycleBoundAlt t Γ δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower
      rowWidth := by
    intro v u w r hl hconn a ha hon
    obtain ⟨τe₀, hτ, H⟩ := h_cluster_graph_truncation_bounds v (t+1) (Nat.succ_pos _)
      u w r hl hconn a ha.ge (by omega) Γ 1 hΓ one_pos Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth
    refine ⟨τe₀, hτ, fun τe h1 h2 Klook po rco rmo rto Re ae rr rth rc CI Cweak Cop Cprofile
      Cmark Cform rcc rpc rtc rpv rsc rtr rsp rev => ?_⟩
    obtain ⟨C, hC, L₀, H'⟩ := H τe h1 h2 Klook po rco rmo rto Re ae rr rth rc CI Cweak Cop
      Cprofile Cmark Cform rcc rpc rtc rpv rsc rtr rsp rev
    refine ⟨C, hC, L₀, ?_⟩
    intro L hL T hT β hβ ht' ht''
    have hb := H' L hL T hT β hβ ht' ht''
    let g : ContactGraph := ⟨v, t+1, fun j => (u j, w j), fun _ => false, false⟩
    have hu : exposureUnit L β g a = cycleUnitT L β (t+1) := by
      simp [exposureUnit, g, ha]
    constructor
    · exact lt_of_le_of_lt (Auxiliary164.exposure_mono L β g r _ _ a _
        (fun _ _ _ _ => 1) (Auxiliary164.withCutoff_le_one L β g a Γ (fun _ _ _ _ => 1)
          fun _ _ _ _ => le_rfl)) hb.1
    · have he := hb.2.2.2.1 hon
      change (full L β g r a Γ).toReal / exposureUnit L β g a ≤ _ at he
      rw [hu, Nat.cast_add, Nat.cast_one] at he
      exact he
  obtain ⟨τe₀, hτe₀, Hu⟩ := uniform hc
  obtain ⟨c, hc0, Ct, hCt, Cw, hCw, Ca, hCa, L₁, W⟩ :=
    h_stopped_scale_window 0 1 le_rfl one_pos δ M c₀ K K' hc₀ hc₀1
  refine ⟨τe₀, hτe₀, fun τe h1 h2 Klook po rco rmo rto Re ae rr rth rc CI Cweak Cop Cprofile
    Cmark Cform rcc rpc rtc rpv rsc rtr rsp rev => ?_⟩
  obtain ⟨C, hC, L₀, Hu⟩ := Hu τe h1 h2 Klook po rco rmo rto Re ae rr rth rc CI Cweak Cop
    Cprofile Cmark Cform rcc rpc rtc rpv rsc rtr rsp rev
  refine ⟨2 * C + 2, by positivity, max L₀ L₁ + 1, ?_⟩
  intro L hL T hES β hβ hs0 hs1 lam G χ oddStart g root O E E' hO hE hE' hne H hEr hadj a f rate cap
  have hL1 : 1 ≤ L := by omega
  have hT := hES.1
  obtain ⟨hG, hb⟩ := Hu L (by omega) T hES β hβ hs0 hs1
  obtain ⟨-, -, hWβ⟩ := W L (by omega) T hT
  have hs0' : entryS0 L / 2 ≤ flowTime L β := by
    have := Auxiliary269.one_le_entryS0 hL1
    linarith
  obtain ⟨hb12, hb2, -, -, hV, -⟩ := hWβ β hβ hs0' hs1
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hlam : 0 < flowLambda L β := flowLambda_pos hL1 (by linarith : 0 < (β : ℝ)) hβ'
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hsq : 0 < Real.sqrt (flowG L β) := Real.sqrt_pos.mpr hG
  have hd := conc_d hβ hG hb12 hV
  have hCle : (2 : ℝ) ≤ 2 * C + 2 := by linarith
  refine ⟨?_, fun A => conc_b L β (A O) (A E) (A E'),
    fun A z => conc_c hβ Γ hlam hG (g.oddUnion A) z,
    hd.trans (div_le_div_of_nonneg_right hCle hsq.le)⟩
  have hEr' : E = (0 : Fin (t+2)) ∨ E = Fin.last (t+1) :=
    hEr.imp (fun h => h.trans (Fin.ext (by simp [root]))) id
  have hM := fun (U : Finset Site) (z : Site) => conc_c hβ Γ hlam hG U z
  obtain ⟨d, hgood, hle⟩ := chain_exists hβ ht oddStart E O E' H hEr' hO hE hE' hne hadj Γ
    (flowG L β ^ (3 / 2 : ℝ) * chiReal L β)
    (ENNReal.ofReal (Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 *
      flowLambda L β ^ (-Γ) / zetaReal L β)) hζ hM root
  obtain ⟨hfin, hsum⟩ := hb d hgood
  have hY : 0 ≤ Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 *
      flowLambda L β ^ (-Γ) / zetaReal L β := by positivity
  have hfin' : ENNReal.ofReal (β : ℝ) * ENNReal.ofReal (Real.sqrt (flowG L β) * flowG L β *
      chiReal L β ^ 2 * flowLambda L β ^ (-Γ) / zetaReal L β) *
      ∑ b, cost L β Γ (t := t) ⟨d, b⟩ ≠ ⊤ :=
    ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)
      (ENNReal.sum_ne_top.mpr fun b _ => (hfin b).ne)
  have hu : exposureUnit L β g a = cycleUnitT L β (t+1) :=
    path_unit L β (t+1) oddStart a (sum_markVector [O, E'])
  refine le_trans (b := (ENNReal.ofReal (β : ℝ) * ENNReal.ofReal (Real.sqrt (flowG L β) *
      flowG L β * chiReal L β ^ 2 * flowLambda L β ^ (-Γ) / zetaReal L β) *
      ∑ b, cost L β Γ (t := t) ⟨d, b⟩).toReal / exposureUnit L β g a) ?_ ?_
  · exact div_le_div_of_nonneg_right (ENNReal.toReal_mono hfin' hle) (Auxiliary164.exposureUnit_nonneg hβ g a)
  rw [hu, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal β.coe_nonneg,
    ENNReal.toReal_ofReal hY, ENNReal.toReal_sum (fun b _ => (hfin b).ne)]
  have hbY : 0 ≤ (β : ℝ) * (Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 *
      flowLambda L β ^ (-Γ) / zetaReal L β) := mul_nonneg β.coe_nonneg hY
  have hexp : flowLambda L β ^ (-Γ) * flowLambda L β ^ (1 - 30 * ((t : ℝ) + 1) * Γ) =
      flowLambda L β ^ (1 - (30 * ((t + 1 : ℕ) : ℝ) + 1) * Γ) := by
    rw [← Real.rpow_add hlam]
    congr 1
    push_cast
    ring
  have hlp : 0 ≤ flowLambda L β ^ (1 - (30 * ((t + 1 : ℕ) : ℝ) + 1) * Γ) :=
    Real.rpow_nonneg hlam.le _
  calc (β : ℝ) * (Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 *
        flowLambda L β ^ (-Γ) / zetaReal L β) * (∑ b, (cost L β Γ (t := t) ⟨d, b⟩).toReal) /
        cycleUnitT L β (t+1)
      = ((β : ℝ) * (Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 *
        flowLambda L β ^ (-Γ) / zetaReal L β)) * ((∑ b, (cost L β Γ (t := t) ⟨d, b⟩).toReal) /
        cycleUnitT L β (t+1)) := by ring
    _ ≤ ((β : ℝ) * (Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 *
        flowLambda L β ^ (-Γ) / zetaReal L β)) *
        (C * flowLambda L β ^ (1 - 30 * ((t : ℝ) + 1) * Γ)) :=
        mul_le_mul_of_nonneg_left hsum hbY
    _ = ((β : ℝ) * Real.sqrt (flowG L β) * flowG L β * chiReal L β ^ 2 / zetaReal L β) * C *
        (flowLambda L β ^ (-Γ) * flowLambda L β ^ (1 - 30 * ((t : ℝ) + 1) * Γ)) := by ring
    _ ≤ (2 / Real.sqrt (flowG L β)) * C *
        (flowLambda L β ^ (-Γ) * flowLambda L β ^ (1 - 30 * ((t : ℝ) + 1) * Γ)) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hd hC.le) ?_
        exact mul_nonneg (Real.rpow_nonneg hlam.le _) (Real.rpow_nonneg hlam.le _)
    _ = 2 * C * flowLambda L β ^ (1 - (30 * ((t + 1 : ℕ) : ℝ) + 1) * Γ) / Real.sqrt (flowG L β) := by
        rw [hexp]; ring
    _ ≤ (2 * C + 2) * flowLambda L β ^ (1 - (30 * ((t + 1 : ℕ) : ℝ) + 1) * Γ) /
        Real.sqrt (flowG L β) := by
        refine div_le_div_of_nonneg_right ?_ hsq.le
        exact mul_le_mul_of_nonneg_right (by linarith) hlp

end Z6
