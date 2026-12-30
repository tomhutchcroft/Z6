module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Proofs.AlternatingCycleAllEvenDeletionBoundAux
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# All-even deletion for alternating cycles (wider delta class)

The small-volume estimate with exponent 8γ/9 absorbs the factor four in the cutoff; the two
charges control the remaining losses. The tolerance and the constants are chosen uniformly over
the finitely many mark vectors.
-/

public section
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace Auxiliary2984
namespace AlternatingCycleAllEvenDeletionBound
open Auxiliary1290

theorem small_scales (γ : ℝ) (hγ : 0 < γ) (δ M c₀ : ℝ)
    (K K' : ℕ → ℝ) (hc : 0 < c₀) :
    ∃ N : ℕ, ∀ L ≥ N, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T → 0 < flowLambda L β ∧ flowLambda L β ≤ 1 ∧
          4 * flowLambda L β ^ γ ≤ flowLambda L β ^ (8 * γ / 9) := by
  let ε := (1/4 : ℝ) ^ (γ / 9)⁻¹
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨N,hN⟩ := Auxiliary269.exists_entryJ_small hc (lt_min one_pos hε)
  refine ⟨max N 1, ?_⟩
  intro L hL T H β hb hs ht
  have h1 := (max_le_iff.mp hL).2
  obtain ⟨hb0,hlam⟩ := Auxiliary269.lambda_le_of_stopped h1 H hb hs ht
  have hx : 0 < flowLambda L β := flowLambda_pos h1 (by linarith) (by simpa using hb)
  obtain ⟨hx1,hxe⟩ := le_min_iff.mp (hlam.trans (hN L (max_le_iff.mp hL).1 h1))
  refine ⟨hx,hx1,?_⟩
  have hp : 0 < γ / 9 := by positivity
  have hq := Real.rpow_le_rpow hx.le hxe hp.le
  unfold ε at hq
  rw [Real.rpow_inv_rpow (by norm_num) hp.ne'] at hq
  calc
    _ = (4 * flowLambda L β ^ (γ / 9)) * flowLambda L β ^ (8 * γ / 9) := by
      rw [mul_assoc, ← Real.rpow_add hx, show γ / 9 + 8 * γ / 9 = γ by ring]
    _ ≤ _ := mul_le_of_le_one_left (by positivity) (by linarith)

theorem uniform_const {k : ℕ} (P : (I k → ℕ) → ℝ → ℕ → Prop)
    (h : ∀ a, (∀ i, a i ≤ 2) → ∑ i, a i ≤ 4 → ∃ C > 0, ∃ N, P a C N)
    (mono : ∀ a C N D R, P a C N → C ≤ D → N ≤ R → P a D R) :
    ∃ C > 0, ∃ N, ∀ a, (∀ i, a i ≤ 2) → ∑ i, a i ≤ 4 → P a C N := by
  let S := {a : I k → ℕ | (∀ i, a i ≤ 2) ∧ ∑ i, a i ≤ 4}
  have hs : S.Finite := (Set.finite_Iic (fun _ : I k => (2 : ℕ))).subset fun _ ha => ha.1
  let _ := hs.fintype
  choose C hC N hN using (fun a : S => h a.val a.property.1 a.property.2)
  have hc : 0 ≤ ∑ a, C a := Finset.sum_nonneg fun i _ => (hC i).le
  refine ⟨(∑ a, C a) + 1, by linarith, ∑ a, N a, ?_⟩
  intro a ha hn
  let b : S := ⟨a,ha,hn⟩
  exact mono a (C b) (N b) _ _ (hN b)
    ((Finset.single_le_sum (f := C) (fun i _ => (hC i).le) (Finset.mem_univ b)).trans
      (le_add_of_nonneg_right zero_le_one))
    (Finset.single_le_sum (f := N) (fun _ _ => Nat.zero_le _) (Finset.mem_univ b))

theorem exists_lower_tolerance {ι : Type} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ τ > (0 : ℝ), ∀ i, τ ≤ f i := by
  by_cases hne : Nonempty ι
  · obtain ⟨i₀, hi₀⟩ := Finite.exists_min f
    exact ⟨f i₀, hf i₀, hi₀⟩
  · exact ⟨1, one_pos, fun i => (hne ⟨i⟩).elim⟩

theorem far_bound {k : ℕ} {γ x D : ℝ} (hx : 0 < x) (hx1 : x ≤ 1) (hD : 0 < D)
    (hγ : γ ≤ 2e-6) {y : ℝ} {s : Finset (I k)} {f : I k → ℝ}
    (h : y ≤ ∑ l ∈ s, f l ∧ ∀ l ∈ s, f l ≤ D * x ^ (2 / 5 - 22 * γ)) :
    y ≤ ((2 * k : ℕ) : ℝ) * D * x ^ (γ / 9) := by
  have hp := Real.rpow_le_rpow_of_exponent_ge hx hx1
    (show γ / 9 ≤ 2 / 5 - 22 * γ by linarith)
  have hc : s.card ≤ 2 * k := (Finset.card_le_univ s).trans_eq (Fintype.card_fin _)
  refine h.1.trans ((Finset.sum_le_card_nsmul s f (D * x ^ (γ / 9)) fun l hl =>
    (h.2 l hl).trans (mul_le_mul_of_nonneg_left hp hD.le)).trans ?_)
  rw [nsmul_eq_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)

end AlternatingCycleAllEvenDeletionBound
end Auxiliary2984

open Auxiliary2984.AlternatingCycleAllEvenDeletionBound Auxiliary1290

theorem alternating_cycle_all_even_deletion_bound_of_inputs
    (h_alternating_cycle_small_volume_mass : ∀ (m : ℕ) (_ : NeZero m) (a : Fin (2 * m) → ℕ) (_ha : ∀ i, a i ≤ 2) (_hn : (∑ i, a i) ≤ 4)
    (_hr : 4 * (∑ i, a i) + 1408 ≤ 2 * m) (γ : ℝ) (_hγ : 0 < γ) (_hγ' : γ ≤ 2e-6) (Cb CopAbs : ℝ)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1)
    (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
          flowTime L β ≤ T →
          let graph := ContactGraph.cycle m
          let root : Fin (2 * m) := ⟨0, Nat.mul_pos two_pos (NeZero.pos m)⟩
          exposureSum L β graph root
            (fun ω A => ∀ i, if graph.odd i then (A i : Set (Fin 6 → ℤ)) ∈
              clustersOff (graph.evenNeighbourUnion A i) (ω (some i))
              else (A i : Set (Fin 6 → ℤ)) ∈ clusters (ω (some i)))
            (fun ω A i => if graph.odd i then closeAt (graph.evenNeighbourUnion A i) (ω (some i))
              else ω (some i)) a (fun _ _ _ _ => 1) < ⊤ ∧
          exposureIe L β graph root a
              (fun _ A _ _ => if ∃ i, normalizedVolume L β (A i) < flowLambda L β ^ γ then 1 else 0) ≤
            C * flowLambda L β ^ (γ / 8))
    (h_alternating_cycle_near_deletion_charge : ∀ (k : ℕ) (hk : 2700 ≤ 2 * k) (γ : ℝ) (_hγ : 0 < γ) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
      ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
      ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
        (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
        (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
          rowSplitConst rowEnvelopeConst : ℝ),
      1 ≤ profileOrder →
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryStanding L δ M c₀ K K' T
            Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
            rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
            rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
            rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
          let lam := flowLambda L β
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
          let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
          let cTrace : ℝ := 2e-6
          let γstar : ℝ := min cTrace (min (cPath / 2) (1 / 1000))
          γ ≤ γstar →
          ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          let arc := fun (i j : Fin g.n) => ((j.val + 2 * k) - i.val) % (2 * k)
          let near := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) (j : Fin g.n) =>
            (Finset.univ.filter fun i => g.odd i = false ∧ min (arc i j) (arc j i) ≤ 897).biUnion A
          let m := lam ^ γ * zetaReal L β
          let left := fun (j : Fin g.n) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) =>
            (ℓ ((finRotate (2 * k)).symm j)).2
          let p := ContactGraph.path 1794 false
          let pRoot : Fin p.n := ⟨0, by decide⟩
          let center : Fin p.n := ⟨897, by decide⟩
          let pNear := fun (η : Fin p.n → Bond → Bool) (A : Fin p.n → Finset (Fin 6 → ℤ))
              (ℓ : Fin p.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) =>
            clusterOff (p.evenUnion A) (η center) (ℓ ⟨896, by decide⟩).2
          let local₁ := exposureIe L β p pRoot (markVector [pRoot, Fin.last 1794]) (fun η A ℓ _ =>
            if (ℓ ⟨897, by decide⟩).1 ∉ pNear η A ℓ then 1 else 0)
          let local₂ := exposureIe L β p pRoot (markVector [pRoot, Fin.last 1794]) (fun η A ℓ _ =>
            if 4 * m ≤ ((A center).card : ℝ) then
              ((A center : Set (Fin 6 → ℤ)) \ pNear η A ℓ).encard / (A center).card else 0)
          local₁ ≤ C * lam ^ cPath ∧ local₂ ≤ C * lam ^ (cPath / 2) ∧
          ∀ j : Fin g.n, g.odd j = true →
            let retain := fun (η : Fin g.n → Bond → Bool) (A : Fin g.n → Finset (Fin 6 → ℤ)) ℓ =>
              clusterOff (near A j) (η j) (left j ℓ)
            let f₁ : LabelledTest g a := fun η A ℓ _ =>
              if 4 * m ≤ ((A j).card : ℝ) ∧ (ℓ j).1 ∉ retain η A ℓ then 1 else 0
            let f₂ : LabelledTest g a := fun η A ℓ _ =>
              if 4 * m ≤ ((A j).card : ℝ) then
                ((A j : Set (Fin 6 → ℤ)) \ retain η A ℓ).encard / (A j).card else 0
            let loss := exposureIe L β g root a (fun η A ℓ v =>
              if 4 * m ≤ ((A j).card : ℝ) ∧
                ((ℓ j).1 ∉ retain η A ℓ ∨
                  ((retain η A ℓ).encard : ℝ≥0∞) < ENNReal.ofReal (2 * m) ∨
                  ∃ u, v j u ∉ retain η A ℓ) then 1 else 0)
            loss ≤ exposureIe L β g root a (fun η A ℓ v => f₁ η A ℓ v + 4 * f₂ η A ℓ v) ∧
            exposureIe L β g root a (fun η A ℓ v => f₁ η A ℓ v + 4 * f₂ η A ℓ v) ≤
              C * lam ^ (γ / 4))
    (h_alternating_cycle_far_deletion_charge : ∀ (k : ℕ) (hk : 2700 ≤ 2 * k) (γ : ℝ) (hγ : 0 < γ) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ),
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
          let g := ContactGraph.cycle k
          let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
          let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
          let cTrace : ℝ := 2e-6
          let γstar : ℝ := min cTrace (min (cPath / 2) (1 / 1000))
          γ ≤ γstar →
          ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
          let arc := fun (i j : Fin g.n) => ((j.val + 2 * k) - i.val) % (2 * k)
          let near := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) (j : Fin g.n) =>
            (Finset.univ.filter fun i => g.odd i = false ∧ min (arc i j) (arc j i) ≤ 897).biUnion A
          let m := lam ^ γ * zetaReal L β
          let left := fun (j : Fin g.n) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ)) =>
            (ℓ ((finRotate (2 * k)).symm j)).2
          let onPath := fun (η : Bond → Bool) (x y z : Fin 6 → ℤ) =>
            ∃ p : (TreeWitnesses.openGraph η).Walk x y, p.IsPath ∧ z ∈ p.support
          let hit := fun (η : Bond → Bool) (V B : Finset (Fin 6 → ℤ)) =>
            ∃ x ∈ V, ∃ y ∈ V, ∃ z ∈ B, onPath η x y z
          let labels := fun (i : Fin g.n) (ℓ : Fin g.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
              (v : (p : Fin g.n) → Fin (a p) → Fin 6 → ℤ) =>
            insert (ℓ ((finRotate (2 * k)).symm i)).2
              (insert (ℓ i).1 (Finset.univ.image (v i)))
          ∀ j : Fin g.n, g.odd j = true →
          let far := Finset.univ.filter (fun l : Fin g.n => g.odd l = false ∧ 897 < min (arc j l) (arc l j))
          let charge := fun (l : Fin g.n) =>
            exposureIe L β g root a (fun η A ℓ v =>
              (if hit (η j) (labels j ℓ v) (A l) then (1 : ℝ≥0∞) else 0) +
              ENNReal.ofReal (lam ^ (-γ) / zetaReal L β) *
                ∑ w ∈ A j, if hit (η j) (insert w (labels j ℓ v)) (A l) then 1 else 0)
          let loss := exposureIe L β g root a (fun η A ℓ v =>
            let B := clusterOff (near A j) (η j) (left j ℓ)
            let H := clusterOff (g.evenUnion A) (η j) (left j ℓ)
            if (↑(labels j ℓ v) : Set (Fin 6 → ℤ)) ⊆ B ∧
              ENNReal.ofReal (2 * m) ≤ (B.encard : ℝ≥0∞) ∧
              (¬ (↑(labels j ℓ v) : Set (Fin 6 → ℤ)) ⊆ H ∨
                (H.encard : ℝ≥0∞) < ENNReal.ofReal m)
            then 1 else 0)
          loss ≤ ∑ l ∈ far, charge l ∧
          ∀ l ∈ far, charge l ≤ C * lam ^ (2 / 5 - 22 * γ))
    (k : ℕ) (hk : 2700 ≤ 2 * k) (γ : ℝ) (hγ : 0 < γ) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
    ∃ τe₀ > (0 : ℝ), ∀ τe : ℝ, 0 < τe → τe ≤ τe₀ →
    ∀ (Klook : ℝ) (profileOrder rowContactOrder rowMomentOrder rowTailOrder : ℕ)
      (Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark : ℝ) (Cform : ℕ → ℝ)
      (rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
        rowSplitConst rowEnvelopeConst : ℝ),
    1 ≤ profileOrder →
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
        let cPath : ℝ := min ((1 / (1000 * (1794 + 1))) / 32) (2e-5 / 4)
        let cTrace : ℝ := 2e-6
        let γstar : ℝ := min cTrace (min (cPath / 2) (1 / 1000))
        γ ≤ γstar →
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ (∑ i, a i) → (∑ i, a i) ≤ 4 →
        0 ≤ deletionError L β g root a γ ∧
        deletionError L β g root a γ ≤ C * lam ^ (γ / 9) := by
  by_cases hg : γ ≤ 2e-6
  case neg =>
    refine ⟨1, one_pos, ?_⟩
    intro τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
      rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
      rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst _
    refine ⟨1, one_pos, 0, ?_⟩
    intro L _ T _ β _ _ _ _ _ _ _ _ _ h
    exact (hg (h.trans (min_le_left _ _))).elim
  have hk0 : NeZero k := ⟨by omega⟩
  let r : I k := ⟨0, by omega⟩
  let α := 8 * γ / 9
  have hα : 0 < α := by unfold α; positivity
  have hα' : α ≤ 2e-6 := by unfold α; linarith only [hg]
  have hsm (a : I k → ℕ) (ha : ∀ i, a i ≤ 2) (hn : ∑ i, a i ≤ 4) :=
    h_alternating_cycle_small_volume_mass k hk0 a ha hn
      ((Nat.add_le_add_right (Nat.mul_le_mul_left 4 hn) 1408).trans (by omega))
      α hα hα' Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  let S := {a : I k → ℕ | (∀ i, a i ≤ 2) ∧ ∑ i, a i ≤ 4}
  have hSfin : S.Finite := (Set.finite_Iic (fun _ : I k => (2 : ℕ))).subset fun _ ha => ha.1
  have : Finite S := hSfin.to_subtype
  choose τa hτa hsmall using (fun a : S => hsm a.val a.property.1 a.property.2)
  obtain ⟨τS, hτS, hτSle⟩ := exists_lower_tolerance τa hτa
  obtain ⟨τN, hτN, hNear⟩ := h_alternating_cycle_near_deletion_charge k hk γ hγ Cb CopAbs
    δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  obtain ⟨τF, hτF, hFar⟩ := h_alternating_cycle_far_deletion_charge k hk γ hγ Cb CopAbs
    δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  refine ⟨min τS (min τN τF), lt_min hτS (lt_min hτN hτF), ?_⟩
  intro τe hτe hle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hprofile
  have hleS : τe ≤ τS := hle.trans (min_le_left _ _)
  have hleN : τe ≤ τN := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hleF : τe ≤ τF := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  let P (a : I k → ℕ) (C : ℝ) (N : ℕ) := ∀ L ≥ N, ∀ T,
    EntryStanding L δ M c₀ K K' T
      Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
      rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
      rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
      rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
    entryS0 L ≤ flowTime L β → flowTime L β ≤ T → 0 < flowLambda L β →
    raw L β (dom k false) r (fun _ _ _ _ => 1 : Test a) < ⊤ ∧
    exposureIe L β (ContactGraph.cycle k) r a (smallTest L β a α) ≤
      C * flowLambda L β ^ (γ / 9)
  have hp (a : I k → ℕ) (ha : ∀ i, a i ≤ 2) (hn : ∑ i, a i ≤ 4) :
      ∃ C > 0, ∃ N, P a C N := by
    obtain ⟨C,hC,N,hN⟩ := hsmall ⟨a, ha, hn⟩ τe hτe (hleS.trans (hτSle ⟨a, ha, hn⟩))
      Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
      rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
      rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst hprofile
    refine ⟨C,hC,N,?_⟩
    intro L hL T H β hb hs ht _
    obtain ⟨hf,h⟩ := hN L hL T H β hb hs ht
    refine ⟨finite_of_input r a hf, ?_⟩
    rw [show γ / 9 = α / 8 by unfold α; ring]
    exact h
  obtain ⟨S',hS,NS,hNS⟩ := uniform_const P hp (by
    intro a C N D R h hC hN L hL T H β hb hs ht hl
    obtain ⟨hf,hbnd⟩ := h L (hN.trans hL) T H β hb hs ht hl
    exact ⟨hf,hbnd.trans (mul_le_mul_of_nonneg_right hC (by positivity))⟩)
  obtain ⟨B,hB,NB,hNB⟩ := hNear τe hτe hleN Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst hprofile
  obtain ⟨D,hD,ND,hND⟩ := hFar τe hτe hleF Klook profileOrder rowContactOrder rowMomentOrder
    rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst
    rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst
    rowEnvelopeConst
  obtain ⟨N,hN⟩ := small_scales γ hγ δ M c₀ K K' hc₀
  let C := S' + B + ((2 * k : ℕ) : ℝ) * D
  have hC : 0 < C := by unfold C; positivity
  refine ⟨Fintype.card (Option (I k × Bool)) * C, by positivity,
    max (max NS NB) (max ND N), ?_⟩
  intro L hL T H β hb hs ht lam g root cPath cTrace γstar hstar a ha h2 h4
  obtain ⟨⟨hLS,hLB⟩,hLD,hLN⟩ := (and_congr max_le_iff max_le_iff).mp (max_le_iff.mp hL)
  obtain ⟨hl,hl1,hsmall'⟩ := hN L hLN T H.1 β hb hs ht
  obtain ⟨hfin,hsmallmass⟩ := hNS a ha h4 L hLS T H β hb hs ht hl
  have hnear := (hNB L hLB T H β hb hs ht hstar a ha h2 h4).2.2
  have hfar := hND L hLD T H β hb hs ht hstar a ha h2 h4
  have hF : 0 ≤ ((2 * k : ℕ) : ℝ) * D := by positivity
  have he : 0 ≤ flowLambda L β ^ (γ / 9) := by positivity
  rw [mul_assoc]
  refine estimate (r := r) (α := α) (a := a) hb rfl hl hsmall' hfin
    (mul_nonneg hC.le he) ?_ ?_ ?_
  · exact hsmallmass.trans (mul_le_mul_of_nonneg_right (by unfold C; linarith only [hF,hB]) he)
  · intro j hj
    have hh := hnear j hj
    refine hh.1.trans (hh.2.trans ?_)
    exact mul_le_mul (by unfold C; linarith only [hF,hS])
      (Real.rpow_le_rpow_of_exponent_ge hl hl1 (by linarith only [hγ]))
      (by positivity) hC.le
  · intro j hj
    exact (far_bound (k := k) hl hl1 hD hg (hfar j hj)).trans
      (mul_le_mul_of_nonneg_right (by unfold C; linarith only [hS,hB]) he)

end Z6
