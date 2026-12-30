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
public import Z6.Proofs.OddFirstPathLargeNeighbourBoundary
import Z6.Proofs.CutoffCyclePositiveSandwichAux
import Z6.Proofs.CutoffCyclePositiveSandwichAux2
import Z6.Proofs.CutoffCyclePositiveSandwichAux4
import Z6.Proofs.CutoffCyclePositiveSandwichAux5
import Z6.Proofs.TruncatePairContactLossVolumeMarks
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Foundations.FlowVariables

/-!
# The large neighbour rate on the retained path (standing entry bundle)

The tolerance is the minimum over the finitely many jobs of the tolerances of the graph truncation
input.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2975
namespace OddFirstPathLargeNeighbourBoundary
open Auxiliary1023
noncomputable section

/-- The parameters of the standing bundle that follow the contraction tolerance. -/
structure Par where
  Klook : ℝ
  profileOrder : ℕ
  rowContactOrder : ℕ
  rowMomentOrder : ℕ
  rowTailOrder : ℕ
  Re : ℝ
  ae : ℝ
  rowRadius : ℝ
  rowThreshold : ℝ
  rowCut : ℝ
  CI : ℝ
  Cweak : ℝ
  Cop : ℝ
  Cprofile : ℝ
  Cmark : ℝ
  Cform : ℕ → ℝ
  rowCutConst : ℝ
  rowPairConst : ℝ
  rowTailConst : ℝ
  rowPivotalConst : ℝ
  rowSourceConst : ℝ
  rowTraceConst : ℝ
  rowSplitConst : ℝ
  rowEnvelopeConst : ℝ

/-- The standing bundle with the parameters packed. -/
def Par.std (p : Par) (L : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (T Cb CopAbs τe : ℝ)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) : Prop :=
  EntryStanding L δ M c₀ K K' T
    Cb CopAbs p.Klook p.profileOrder p.Cop p.Cprofile p.Cmark p.Cform p.CI p.Cweak τe p.Re p.ae
    rowLoss rowDecay rowWindow rowPower rowWidth p.rowContactOrder p.rowMomentOrder p.rowTailOrder
    p.rowRadius p.rowThreshold p.rowCut p.rowCutConst p.rowPairConst p.rowTailConst p.rowPivotalConst
    p.rowSourceConst p.rowTraceConst p.rowSplitConst p.rowEnvelopeConst

theorem exists_common_tau {ι : Type} [Fintype ι] (τ : ι → ℝ) (h : ∀ i, 0 < τ i) :
    ∃ t > (0 : ℝ), ∀ i, t ≤ τ i := by
  by_cases hn : Nonempty ι
  · refine ⟨Finset.univ.inf' (Finset.univ_nonempty_iff.mpr hn) τ, ?_,
      fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    exact (Finset.lt_inf'_iff _).2 fun i _ => h i
  · exact ⟨1, one_pos, fun i => (hn ⟨i⟩).elim⟩

variable {s : ℕ}

def CycleBound (s : ℕ) (γ δ M c₀ : ℝ) (K K' : ℕ → ℝ) (Cb CopAbs : ℝ)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) : Prop :=
  ∀ (v : ℕ) (u w : Fin (s+1) → Fin v) (r : Fin v)
    (_ : ∀ k, u k ≠ w k)
    (_ : ∀ i j, Relation.ReflTransGen
      (fun x y => ∃ k, (u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x)) i j)
    (a : Fin v → ℕ) (_ : (∑ i, a i) = 2)
    (_ : ∃ j, Relation.ReflTransGen (fun x y => ∃ k, k ≠ j ∧
      ((u k = x ∧ w k = y) ∨ (u k = y ∧ w k = x))) (u j) (w j)),
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ → ∀ p : Par,
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T,
      p.std L δ M c₀ K K' T Cb CopAbs τe rowLoss rowDecay rowWindow rowPower rowWidth →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
      flowTime L β ≤ T →
      let g : ContactGraph := ⟨v, s+1, fun j => (u j, w j), fun _ => false, false⟩
      full L β g r a γ < ⊤ ∧
      (full L β g r a γ).toReal / cycleUnitT L β (s+1) ≤
        C * flowLambda L β ^ (1 - 30 * ((s : ℝ) + 1) * γ)

theorem job_bound {γ δ M c₀ : ℝ} {K K' : ℕ → ℝ} {Cb CopAbs : ℝ}
    {rowLoss rowDecay rowWindow rowPower rowWidth : ℝ}
    (h : CycleBound s γ δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth)
    (j : Job s) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ → ∀ p : Par,
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T,
      p.std L δ M c₀ K K' T Cb CopAbs τe rowLoss rowDecay rowWindow rowPower rowWidth →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → adjacent j.1 →
        cost L β γ j < ⊤ ∧ (cost L β γ j).toReal / cycleUnitT L β (s+1) ≤
          C * flowLambda L β ^ (1 - 30 * ((s : ℝ) + 1) * γ) := by
  obtain ⟨d, b⟩ := j
  by_cases hd : adjacent d
  · obtain ⟨τ, hτ, H⟩ := h b.1.val (leftEnd d b) (rightEnd d b) (b.2.val (root d))
      (fun k he => bipartite d hd k (b.2.property.2 _ _ he))
      (connected d b) (marks _ b (labels d)) (degree_two d b) (has_cycle d b hd)
    refine ⟨τ, hτ, fun τe h1 h2 p => ?_⟩
    obtain ⟨C, hC, L₀, H'⟩ := H τe h1 h2 p
    exact ⟨C, hC, L₀, fun L hL T hT β hβ hs ht _ => H' L hL T hT β hβ hs ht⟩
  · exact ⟨1, one_pos, fun _ _ _ _ => ⟨1, one_pos, 0,
      fun _ _ _ _ _ _ _ _ h' => (hd h').elim⟩⟩

end
end OddFirstPathLargeNeighbourBoundary
end Auxiliary2975
open Auxiliary2975.OddFirstPathLargeNeighbourBoundary
open Auxiliary1023

/-- S indexes the retained path Q. Its two marks are at O and E', and E is the unmarked endpoint whose
neighbour is H.
The contraction tolerance is fixed small before the entry constants: ∃ τe₀ precedes them, as in
the continuation. -/
theorem odd_first_path_large_neighbour_boundary_of_inputs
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
    (s : ℕ) (hs : 2 ≤ s) (Γ : ℝ) (hΓ : 0 < Γ) (_hΓmax : Γ ≤ 1 / (1000 * ((s : ℝ) + 1))) (Cb CopAbs : ℝ)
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
        let high := exposureJo L β g root a (withCutoff L β g a Γ fun _ A _ _ =>
          if cap < rate A then f A else 0)
        let parallel := exposureJo L β g root a (withCutoff L β g a Γ fun _ A _ _ =>
          ENNReal.ofReal (rate A / cap) * f A)
        high ≤ parallel ∧
          parallel ≤ C * lam ^ (1 - 30 * ((s : ℝ) + 1) * Γ) / Real.sqrt G := by
  have hc : CycleBound s Γ δ M c₀ K K' Cb CopAbs rowLoss rowDecay rowWindow rowPower rowWidth := by
    intro v u w r hl hconn a ha hon
    obtain ⟨τe₀, hτ, H⟩ := h_cluster_graph_truncation_bounds v (s+1) (Nat.succ_pos _)
      u w r hl hconn a ha.ge (by omega) Γ 1 hΓ one_pos Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth
    refine ⟨τe₀, hτ, fun τe h1 h2 p => ?_⟩
    obtain ⟨C, hC, L₀, H'⟩ := H τe h1 h2 p.Klook p.profileOrder p.rowContactOrder p.rowMomentOrder
      p.rowTailOrder p.Re p.ae p.rowRadius p.rowThreshold p.rowCut p.CI p.Cweak p.Cop p.Cprofile
      p.Cmark p.Cform p.rowCutConst p.rowPairConst p.rowTailConst p.rowPivotalConst
      p.rowSourceConst p.rowTraceConst p.rowSplitConst p.rowEnvelopeConst
    refine ⟨C, hC, L₀, ?_⟩
    intro L hL T hT β hβ ht ht'
    have hb := H' L hL T hT β hβ ht ht'
    let g : ContactGraph := ⟨v, s+1, fun j => (u j, w j), fun _ => false, false⟩
    have hu : exposureUnit L β g a = cycleUnitT L β (s+1) := by
      simp [exposureUnit, g, ha]
    constructor
    · exact lt_of_le_of_lt (Auxiliary164.exposure_mono L β g r _ _ a _
        (fun _ _ _ _ => 1) (Auxiliary164.withCutoff_le_one L β g a Γ (fun _ _ _ _ => 1)
          fun _ _ _ _ => le_rfl)) hb.1
    · have he := hb.2.2.2.1 hon
      change (full L β g r a Γ).toReal / exposureUnit L β g a ≤ _ at he
      rw [hu, Nat.cast_add, Nat.cast_one] at he
      exact he
  choose τj hτj Hj using job_bound hc
  obtain ⟨τ, hτ, hle⟩ := exists_common_tau τj hτj
  refine ⟨τ, hτ, ?_⟩
  intro τe h1 h2 Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  let p : Par := ⟨Klook, profileOrder, rowContactOrder, rowMomentOrder, rowTailOrder, Re, ae,
    rowRadius, rowThreshold, rowCut, CI, Cweak, Cop, Cprofile, Cmark, Cform, rowCutConst,
    rowPairConst, rowTailConst, rowPivotalConst, rowSourceConst, rowTraceConst, rowSplitConst,
    rowEnvelopeConst⟩
  choose C hC L₀ H using fun j => Hj j τe h1 (h2.trans (hle j)) p
  have hsum : 0 ≤ ∑ j, C j := Finset.sum_nonneg fun j _ => (hC j).le
  refine ⟨1 + ∑ j, C j, by positivity, (∑ j, L₀ j) + 1, ?_⟩
  intro L hL T hT β hβ ht ht' lam G χ c g r O E E' hO _ _ _ N _ hadj a f
  have hG : 0 < flowG L β := Auxiliary282.flowG_pos_stopped (by omega) hT.1 hβ ht ht'
  have hlam : 0 ≤ flowLambda L β := by
    have hβ' := (Auxiliary269.lambda_le_of_stopped (by omega) hT.1 hβ ht ht').1
    exact (flowLambda_pos (by omega) (by linarith : 0 < (β : ℝ)) (by simpa using hβ)).le
  have hd : adjacent ((c, N, E, O, E') : Data s) := hadj
  let d : Data s := (c, N, E, O, E')
  let φ (b : Index (aug d)) : Job s := ⟨d, b⟩
  have hφ : Function.Injective φ := fun x y hxy => eq_of_heq (Sigma.mk.inj hxy).2
  have hL' (b) : L₀ (φ b) ≤ L := by
    have := Finset.single_le_sum (f := L₀) (fun _ _ => Nat.zero_le _) (Finset.mem_univ (φ b))
    omega
  have hb (b) := H (φ b) L (hL' b) T hT β hβ ht ht' hd
  have hbd : (∀ b, cost L β Γ (s := s) ⟨d, b⟩ < ⊤) ∧
      (∑ b, (cost L β Γ (s := s) ⟨d, b⟩).toReal) / cycleUnitT L β (s+1) ≤
        (1 + ∑ j, C j) * flowLambda L β ^ (1 - 30 * ((s : ℝ) + 1) * Γ) := by
    refine ⟨fun b => (hb b).1, ?_⟩
    rw [Finset.sum_div]
    refine (Finset.sum_le_sum (fun b _ => (hb b).2)).trans ?_
    rw [← Finset.sum_mul]
    refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg hlam _)
    rw [← Finset.sum_image (f := C) (fun x _ y _ he => hφ he)]
    exact (Finset.sum_le_univ_sum_of_nonneg fun j => (hC j).le).trans
      (le_add_of_nonneg_left zero_le_one)
  exact Auxiliary1023.finish hs hβ hG c N E O E' r hO Γ
    ((1 + ∑ j, C j) * flowLambda L β ^ (1 - 30 * ((s : ℝ) + 1) * Γ))
    hbd f (fun _ =>
      ENNReal.ofReal_le_one.mpr (sub_le_self _ (Real.exp_pos _).le))

end Z6
