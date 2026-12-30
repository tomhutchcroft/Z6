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
public import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.OddFirstPathSharedBoundaryBoundAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.TripleContactPairMoments

/-!
# Boundary of an odd-first path

Conditional on the even overlap formula, graph truncation, subpath pruning and the two neighbour
rate estimates, with the standing entry bundle and the leading contraction tolerance.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
namespace V2
namespace OddFirstPathSharedBoundaryBound
open Auxiliary1027
noncomputable section

variable {n s u : ℕ} {b : Bool} {Γ : ℝ}

private abbrev path := ContactGraph.path
private abbrev first (n : ℕ) : Fin (n + 1) := ⟨0, Nat.succ_pos _⟩
private abbrev inc (hu : u + s ≤ n) (i : Fin (s + 1)) : Fin (n + 1) :=
  ⟨u + i, by omega⟩

private theorem inc_inj (hu : u + s ≤ n) : Function.Injective (inc hu) := by
  intro i j h
  exact Fin.ext (Nat.add_left_cancel (congrArg Fin.val h))

private theorem inc_parity (hu : u + s ≤ n) (b : Bool) (i : Fin (s + 1)) :
    (path s ((u % 2 == 1) != b)).odd i = (path n b).odd (inc hu i) := by
  change ((i.val % 2 == 1) != ((u % 2 == 1) != b)) = (((u + i.val) % 2 == 1) != b)
  have h : (u + i.val) % 2 = (u % 2 + i.val % 2) % 2 := Nat.add_mod _ _ _
  rw [h]
  have hu2 : u % 2 = 0 ∨ u % 2 = 1 := by omega
  have hi2 : i.val % 2 = 0 ∨ i.val % 2 = 1 := by omega
  rcases hu2 with e | e <;> rcases hi2 with f | f <;> cases b <;> rw [e, f] <;> decide

private theorem incidence (s : ℕ) (hs : 2 ≤ s) (b : Bool) (e : Fin (s + 1))
    (he : e = first s ∨ e = Fin.last s) :
    ∃ H, ∃ j, (path s b).ends j = (e, H) ∨ (path s b).ends j = (H, e) := by
  rcases he with rfl | rfl
  · let j : Fin s := ⟨0, by omega⟩
    exact ⟨j.succ, j, Or.inl rfl⟩
  · let j : Fin s := ⟨s - 1, by omega⟩
    have h : j.succ = Fin.last s := Fin.ext (by change s - 1 + 1 = s; omega)
    exact ⟨j.castSucc, j, Or.inr (Prod.ext rfl h)⟩

private theorem span (o e d : Fin (n + 1)) (hed : e ≠ d)
    (ho : (path n b).odd o = true) (he : (path n b).odd e = false)
    (hd : (path n b).odd d = false)
    (ht : (e ≤ o ∧ e ≤ d) ∨ (o ≤ e ∧ d ≤ e)) :
    ∃ (s u : ℕ) (hu : u + s ≤ n) (O E D : Fin (s + 1)),
      2 ≤ s ∧ o = inc hu O ∧ e = inc hu E ∧ d = inc hu D ∧
        (E = first s ∨ E = Fin.last s) := by
  have hoe : o ≠ e := by intro h; rw [h, he] at ho; contradiction
  have hod : o ≠ d := by intro h; rw [h, hd] at ho; contradiction
  rcases ht with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · refine ⟨n - e.val, e.val, by omega, ⟨o.val - e.val, by omega⟩, first _,
      ⟨d.val - e.val, by omega⟩, by omega, ?_, ?_, ?_, Or.inl rfl⟩ <;>
      apply Fin.ext <;> unfold inc <;> simp only <;> omega
  · refine ⟨e.val, 0, by omega, ⟨o.val, by omega⟩, Fin.last _,
      ⟨d.val, by omega⟩, by omega, ?_, ?_, ?_, Or.inr rfl⟩ <;>
      apply Fin.ext <;> unfold inc <;> simp

private theorem supported (hu : u + s ≤ n) (O D : Fin (s + 1)) (i : Fin (n + 1))
    (h : i ∉ Set.range (inc hu)) : markVector [inc hu O, inc hu D] i = 0 := by
  apply List.count_eq_zero.mpr
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro (rfl | rfl)
  · exact h ⟨O, rfl⟩
  · exact h ⟨D, rfl⟩

private theorem transported (hu : u + s ≤ n) (O D j : Fin (s + 1)) :
    markVector [inc hu O, inc hu D] (inc hu j) = markVector [O, D] j := by
  simp [markVector, List.count_cons, (inc_inj hu).eq_iff]

private theorem different (n : ℕ) (b : Bool) (j : Fin n) :
    (path n b).odd j.castSucc ≠ (path n b).odd j.succ := by
  change ((j.val % 2 == 1) != b) ≠ (((j.val + 1) % 2 == 1) != b)
  have h : j.val % 2 = 0 ∧ (j.val + 1) % 2 = 1 ∨
      j.val % 2 = 1 ∧ (j.val + 1) % 2 = 0 := by omega
  rcases h with ⟨h, h'⟩ | ⟨h, h'⟩ <;> cases b <;> rw [h, h'] <;> decide

private theorem degree (i : Fin (n + 1)) :
    (Finset.univ.filter fun j : Fin n => j.castSucc = i ∨ j.succ = i).card ≤ 2 := by
  let s : Finset ℕ := {i.val, i.val - 1}
  have h : (Finset.univ.filter fun j : Fin n => j.castSucc = i ∨ j.succ = i).image
      Fin.val ⊆ s := by
    intro x hx
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hx
    rcases (Finset.mem_filter.mp hj).2 with rfl | rfl <;> simp [s]
  rw [← Finset.card_image_of_injective _ Fin.val_injective]
  exact (Finset.card_le_card h).trans (Finset.card_insert_le _ _ |>.trans (by simp))

private theorem smaller (hΓmax : Γ ≤ 1 / (1000 * ((n : ℝ) + 1))) (hs : s ≤ n) :
    Γ ≤ 1 / (1000 * ((s : ℝ) + 1)) := by
  refine hΓmax.trans (one_div_le_one_div_of_le (by positivity) ?_)
  gcongr

private abbrev Valid := ℕ → ℝ≥0 → Prop
private abbrev Qty := ℕ → ℝ≥0 → ℝ
private def Good (V : Valid) : Prop :=
  ∀ L β, V L β → (β : ℝ≥0∞) < criticalIntensity L ∧ 0 < flowLambda L β ∧
    flowLambda L β ≤ 1 ∧ 0 < flowG L β ∧ flowG L β ≤ 1

private def Bound (V : Valid) (e : ℝ) (X : Qty) : Prop :=
  ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ β, V L β →
    X L β ≤ C * flowLambda L β ^ e / Real.sqrt (flowG L β)

private theorem uniform {ι : Type} [Finite ι] {V : Valid} (hV : Good V)
    {e : ℝ} {f : ι → Qty} (h : ∀ i, Bound V e (f i)) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ β, V L β →
      ∀ i, f i L β ≤ C * flowLambda L β ^ e / Real.sqrt (flowG L β) := by
  have H : ∀ᶠ C : ℝ in atTop, ∀ᶠ L : ℕ in atTop, ∀ i β, V L β →
      f i L β ≤ C * flowLambda L β ^ e / Real.sqrt (flowG L β) := by
    simp only [eventually_all]
    intro i
    obtain ⟨C, _, L₀, H⟩ := h i
    filter_upwards [eventually_ge_atTop C] with D hD
    filter_upwards [eventually_ge_atTop L₀] with L hL
    intro β hv
    obtain ⟨_, hl, _⟩ := hV L β hv
    exact (H L hL β hv).trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right hD (by positivity)) (Real.sqrt_nonneg _))
  obtain ⟨C, hC, hc⟩ := ((eventually_gt_atTop 0).and H).exists
  obtain ⟨L₀, hL⟩ := eventually_atTop.1 hc
  exact ⟨C, hC, L₀, fun L h β hv i => hL L h i β hv⟩

private theorem absorb {l G C e : ℝ} (hl : 0 < l) (hl1 : l ≤ 1) (hG : 0 < G) (hG1 : G ≤ 1)
    (hC : 0 < C) (he : e ≤ 1) : C * l ^ (1 : ℝ) ≤ C * l ^ e / Real.sqrt G :=
  (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_ge hl hl1 he) hC.le).trans
    (le_div_self (by positivity) (Real.sqrt_pos.2 hG) (Real.sqrt_le_one.mpr hG1))

private abbrev cost (n : ℕ) (Γ : ℝ) : ℝ := 1 - 30 * ((n : ℝ) + 1) * Γ
private abbrev goalPower (n : ℕ) (Γ : ℝ) : ℝ := 1 - (30 * (n : ℝ) + 35) * Γ

private theorem combine {l G P H B X Y Z W : ℝ}
    (hl : 0 < l) (hl1 : l ≤ 1) (hG : 0 < G) (hG1 : G ≤ 1)
    (hΓ : 0 < Γ) (hs : s ≤ n) (hp : 0 < P) (hh : 0 < H) (hb : 0 < B)
    (hpr : X ≤ l ^ (-5 * Γ * ((n : ℝ) - s)) * Y + P * l ^ (1 : ℝ))
    (hy : Y = Z + W)
    (hhg : Z ≤ H * l ^ (cost s Γ) / Real.sqrt G)
    (hlw : W ≤ B * l ^ (1 - (30 * (s : ℝ) + 1) * Γ) / Real.sqrt G) :
    X ≤ (H + B + P) * l ^ (cost n Γ) / Real.sqrt G := by
  have hlow : W ≤ B * l ^ (cost s Γ) / Real.sqrt G := by
    refine hlw.trans (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_ge hl hl1 ?_) hb.le) (Real.sqrt_nonneg _))
    unfold cost
    linarith
  have hY : Y ≤ (H + B) * l ^ (cost s Γ) / Real.sqrt G := by
    rw [hy, add_mul, add_div]
    exact add_le_add hhg hlow
  have hc : cost n Γ ≤ 1 := sub_le_self _ (by positivity)
  refine hpr.trans ?_
  rw [add_mul (H + B) P, add_div]
  refine add_le_add ((mul_le_mul_of_nonneg_left hY (by positivity)).trans ?_)
    (absorb hl hl1 hG hG1 hp hc)
  rw [← mul_div_assoc, mul_left_comm, ← Real.rpow_add hl]
  refine div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_ge hl hl1 ?_) (by positivity)) (Real.sqrt_nonneg _)
  have hs' : (s : ℝ) ≤ n := by exact_mod_cast hs
  unfold cost
  linarith only [mul_nonneg (sub_nonneg.mpr hs') hΓ.le]

private theorem finish {ι : Type} [Fintype ι] {l G B C X Y : ℝ} (f : ι → ℝ)
    (hl : 0 < l) (hl1 : l ≤ 1) (hG : 0 < G) (hG1 : G ≤ 1)
    (hΓ : 0 < Γ) (hB : 0 < B)
    (hm : X ≤ Y + l ^ (-5 * Γ) * ∑ i, f i)
    (hy : Y ≤ B * l ^ (1 : ℝ))
    (hf : ∀ i, f i ≤ C * l ^ (cost n Γ) / Real.sqrt G) :
    X ≤ (B + Fintype.card ι * C) * l ^ (goalPower n Γ) / Real.sqrt G := by
  have he : goalPower n Γ ≤ 1 := sub_le_self _ (by positivity)
  rw [add_mul B, add_div]
  refine hm.trans (add_le_add (hy.trans (absorb hl hl1 hG hG1 hB he)) ?_)
  refine (mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) (fun i _ => hf i))
    (by positivity : 0 ≤ l ^ (-5 * Γ))).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    show goalPower n Γ = -5 * Γ + cost n Γ by unfold goalPower cost; ring, Real.rpow_add hl]
  exact le_of_eq (by ring)

private abbrev initial (n : ℕ) (j : Option (Fin (n+1))) :=
  j.elim [first n, Fin.last n] (fun i => [first n, Fin.last n, i])

private theorem mark_degree (n : ℕ) (j : Option (Fin (n+1))) :
    2 ≤ ∑ i, markVector (initial n j) i ∧
      (∑ i, markVector (initial n j) i) ≤ 4 ∧ (initial n j).length ≤ 3 := by
  rw [sum_markVector]
  cases j <;> simp [initial]

private theorem finset_tau {ι : Type} (I : Finset ι) (τ : ι → ℝ) (hτ : ∀ i ∈ I, 0 < τ i) :
    ∃ m > (0 : ℝ), ∀ i ∈ I, m ≤ τ i := by
  induction I using Finset.induction_on with
  | empty => exact ⟨1, one_pos, by simp⟩
  | insert a I _ ih =>
    obtain ⟨m, hm, h⟩ := ih (fun i hi => hτ i (Finset.mem_insert_of_mem hi))
    refine ⟨min m (τ a), lt_min hm (hτ a (Finset.mem_insert_self _ _)), ?_⟩
    intro i hi
    rcases Finset.mem_insert.1 hi with rfl | hi
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (h i hi)

end
end OddFirstPathSharedBoundaryBound
end V2

open V2.OddFirstPathSharedBoundaryBound Auxiliary1027

set_option linter.unusedVariables false in
theorem odd_first_path_shared_boundary_bound_of_inputs_v2
    (h_even_overlap_boundary_formula : ∀ (L : ℕ) (g : ContactGraph)
    (A : Fin g.n → Finset (Fin 6 → ℤ)),
    let even := g.parityClass false
    let count := fun x => (even.filter fun i => x ∈ A i).card
    let excess := fun x => attachWeight L (g.oddUnion A) x * ((count x - 1 : ℕ) : ℝ)
    Summable excess ∧ sharedBoundary L g A = ∑' x, excess x ∧ 0 ≤ sharedBoundary L g A ∧
      sharedBoundary L g A ≤ ∑ j ∈ g.parityClass true, ∑ i ∈ even,
        ∑ i' ∈ even.filter (fun i' => i < i'), (mergeRate L (A j) (A i ∩ A i')).toReal)
    (h_cluster_graph_truncation_bounds : ∀ (v s : ℕ) (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v) (loopless : ∀ j, u j ≠ w j)
    (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (a : Fin v → ℕ) (hd : 2 ≤ ∑ i, a i) (hd' : (∑ i, a i) ≤ 4) (γ P : ℝ) (hγ : 0 < γ) (hP : 0 < P)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1)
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
    (h_odd_first_path_subpath_bound : ∀ (n s u : ℕ) (hs : 1 ≤ s) (hu : u + s ≤ n) (Γ P : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / 10)
    (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1)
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
        ∀ oddStart : Bool,
        let g := ContactGraph.path n oddStart
        let q := ContactGraph.path s ((u % 2 == 1) != oddStart)
        let embed : Fin q.n → Fin g.n := fun i => ⟨u + i, by
          have hi := i.isLt
          change i.val < s + 1 at hi
          change u + i.val < n + 1
          omega⟩
        let edge : Fin q.m → Fin g.m := fun e => ⟨u + e, by
          have he := e.isLt
          change e.val < s at he
          change u + e.val < n
          omega⟩
        ∀ (root : Fin q.n) (a : Fin g.n → ℕ) (aQ : Fin q.n → ℕ),
          2 ≤ ∑ i, a i → (∑ i, a i) ≤ 4 →
          (∀ i, i ∉ Set.range embed → a i = 0) →
        ∀ ha : (∀ j, a (embed j) = aQ j),
        ∀ Φ : LabelledTest q aQ,
          (∀ η A ℓ v, Φ η A ℓ v ≤ 1) →
          (∀ A ℓ v, Measurable fun η => Φ η A ℓ v) →
          (∀ η A A' ℓ v,
            (∀ j, q.odd j = true → A j = A' j) →
            (∀ j, q.odd j = false → A j ⊆ A' j) →
            Φ η A ℓ v ≤ Φ η A' ℓ v) →
        let test : LabelledTest q aQ := fun η A ℓ v =>
          Φ (fun j e => if q.odd j = true ∧ (∀ x ∈ e.val, x ∈ A j) then η j e else false) A ℓ v
        let lifted : LabelledTest g a := fun η A ℓ v =>
          test (η ∘ embed) (A ∘ embed) (ℓ ∘ edge)
            (fun j t => v (embed j) (Fin.cast (ha j).symm t))
        let Inv := fun (H : LabelledTest q aQ) => ∀ (z : Fin 6 → ℤ) (η : Fin q.n → Bond → Bool)
            (A : Fin q.n → Finset (Fin 6 → ℤ)) (ℓ : Fin q.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
            (v : (i : Fin q.n) → Fin (aQ i) → Fin 6 → ℤ),
          H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
            (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
        (q.odd root = true ∨ Inv test) →
        exposureJo L β g (embed root) a (withCutoff L β g a Γ lifted) ≤
          lam ^ (-5 * Γ * ((n : ℝ) - s)) *
            exposureJo L β q root aQ (withCutoff L β q aQ Γ test) + C * lam ^ P)
    (h_odd_first_path_large_neighbour_boundary : ∀ (s : ℕ) (hs : 2 ≤ s) (Γ : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / (1000 * ((s : ℝ) + 1))) (Cb CopAbs : ℝ)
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
          parallel ≤ C * lam ^ (1 - 30 * ((s : ℝ) + 1) * Γ) / Real.sqrt G)
    (h_odd_first_path_small_neighbour_boundary : ∀ (s : ℕ) (hs : 2 ≤ s) (Γ : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / (1000 * ((s : ℝ) + 1))) (Cb CopAbs : ℝ)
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
        (β : ℝ) * Real.sqrt G * G * χ ^ 2 / zetaReal L β ≤ C / Real.sqrt G)
    (n : ℕ) (hn : 2 ≤ n) (Γ : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / (1000 * ((n : ℝ) + 1))) (Cb CopAbs : ℝ)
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
        ∀ oddStart : Bool,
        let g := ContactGraph.path n oddStart
        let root : Fin g.n := ⟨0, Nat.zero_lt_succ n⟩
        let baseMarks : Fin g.n → ℕ := markVector [root, Fin.last n]
        let marks : Option (Fin g.n) → Fin g.n → ℕ :=
          fun j => j.elim baseMarks (fun i => markVector [root, Fin.last n, i])
        ∀ j : Option (Fin g.n),
          boundaryError L β g root (marks j) Γ ≤
            C * lam ^ (1 - (30 * (n : ℝ) + 35) * Γ) / Real.sqrt G := by
  have hΓ10 : Γ ≤ 1 / 10 := by
    refine hΓmax.trans (one_div_le_one_div_of_le (by norm_num) ?_)
    linarith [Nat.cast_nonneg (α := ℝ) n]
  have loop : ∀ j : Fin n, j.castSucc ≠ j.succ := by
    intro k h
    have he : k.val = k.val + 1 := congrArg Fin.val h
    omega
  have hsub := fun (s u : ℕ) (hs : 1 ≤ s) (hu : u + s ≤ n) =>
    h_odd_first_path_subpath_bound n s u hs hu Γ 1 hΓ hΓ10 Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth
  have hlarge := fun (s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n) =>
    h_odd_first_path_large_neighbour_boundary s hs Γ hΓ (smaller hΓmax hsn) Cb CopAbs δ M c₀
      K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  have hsmall := fun (s : ℕ) (hs : 2 ≤ s) (hsn : s ≤ n) =>
    h_odd_first_path_small_neighbour_boundary s hs Γ hΓ (smaller hΓmax hsn) Cb CopAbs δ M c₀
      K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  have hclu := fun (j : Option (Fin (n + 1))) =>
    h_cluster_graph_truncation_bounds (n + 1) n (by omega) Fin.castSucc Fin.succ (first n) loop
      (Auxiliary164.conn_of_hg (ContactGraph.path n false) (.inr ⟨n, false, rfl⟩))
      (markVector (initial n j)) (mark_degree n j).1 (mark_degree n j).2.1 Γ 1 hΓ one_pos Cb
      CopAbs δ M c₀ K K' hδ hc₀ hc₀1 rowLoss rowDecay rowWindow rowPower rowWidth
  choose! τsub hτsub using hsub
  choose! τlarge hτlarge using hlarge
  choose! τsmall hτsmall using hsmall
  choose! τclu hτclu using hclu
  obtain ⟨m₁, hm₁, hm₁'⟩ := finset_tau
    (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
      (fun p : ℕ × ℕ => 1 ≤ p.1 ∧ p.2 + p.1 ≤ n)) (fun p => τsub p.1 p.2) (by
    intro p hp
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hp
    exact (hτsub p.1 p.2 h1 h2).1)
  obtain ⟨m₂, hm₂, hm₂'⟩ := finset_tau
    ((Finset.range (n + 1)).filter (fun s : ℕ => 2 ≤ s ∧ s ≤ n)) τlarge (by
    intro s hs
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hs
    exact (hτlarge s h1 h2).1)
  obtain ⟨m₃, hm₃, hm₃'⟩ := finset_tau
    ((Finset.range (n + 1)).filter (fun s : ℕ => 2 ≤ s ∧ s ≤ n)) τsmall (by
    intro s hs
    obtain ⟨_, h1, h2⟩ := Finset.mem_filter.1 hs
    exact (hτsmall s h1 h2).1)
  obtain ⟨m₄, hm₄, hm₄'⟩ := finset_tau (Finset.univ : Finset (Option (Fin (n + 1)))) τclu
    (fun j _ => (hτclu j).1)
  refine ⟨min (min m₁ m₂) (min m₃ m₄), lt_min (lt_min hm₁ hm₂) (lt_min hm₃ hm₄), ?_⟩
  intro τe hτe hle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius
    rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst
    rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  have le₁ : τe ≤ m₁ := hle.trans ((min_le_left _ _).trans (min_le_left _ _))
  have le₂ : τe ≤ m₂ := hle.trans ((min_le_left _ _).trans (min_le_right _ _))
  have le₃ : τe ≤ m₃ := hle.trans ((min_le_right _ _).trans (min_le_left _ _))
  have le₄ : τe ≤ m₄ := hle.trans ((min_le_right _ _).trans (min_le_right _ _))
  let V : Valid := fun L β => 1 ≤ L ∧ ⌈c₀⁻¹⌉₊ ≤ L ∧ (β : ℝ≥0∞) < criticalIntensity L ∧
    entryS0 L ≤ flowTime L β ∧ ∃ T, EntryStanding L δ M c₀ K K' T
      Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
      rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
      rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
      rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst ∧ flowTime L β ≤ T
  have hV : Good V := by
    rintro L β ⟨hL, hc, hb, hs, T, H, ht⟩
    obtain ⟨hl, hl1⟩ := Auxiliary242.lambda_le_one hL hc H.1 hb hs ht
    exact ⟨hb, hl, hl1, scales hL hb⟩
  -- Move the root into the subpath, then apply pruning and the two rate estimates.
  have hpiece (b : Bool) (o e d : Fin (n + 1)) (ho : (path n b).odd o = true)
      (he : (path n b).odd e = false) (hd : (path n b).odd d = false) (hed : e ≠ d)
      (ht : (e ≤ o ∧ e ≤ d) ∨ (o ≤ e ∧ d ≤ e)) :
      Bound V (cost n Γ) (fun L β =>
        J L β Γ (path n b) (first n) (markVector [o,d]) (F L β (path n b) o e d)) := by
    obtain ⟨s, u, hu, O, E, D, hs, rfl, rfl, rfl, hE⟩ := span o e d hed ho he hd ht
    have hsn : s ≤ n := by omega
    have hsm := smaller hΓmax hsn
    let c := (u % 2 == 1) != b
    let q := path s c
    have ho' : q.odd O = true := (inc_parity hu b O).trans ho
    have he' : q.odd E = false := (inc_parity hu b E).trans he
    have hd' : q.odd D = false := (inc_parity hu b D).trans hd
    have hne : E ≠ D := fun h => hed (congrArg (inc hu) h)
    obtain ⟨H, hH⟩ := incidence s hs c E hE
    have hsmem : (s, u) ∈ (((Finset.range (n + 1)) ×ˢ (Finset.range (n + 1))).filter
        (fun p : ℕ × ℕ => 1 ≤ p.1 ∧ p.2 + p.1 ≤ n)) :=
      Finset.mem_filter.2 ⟨Finset.mem_product.2 ⟨Finset.mem_range.2 (by omega),
        Finset.mem_range.2 (by omega)⟩, by omega, hu⟩
    have hlmem : s ∈ (Finset.range (n + 1)).filter (fun s : ℕ => 2 ≤ s ∧ s ≤ n) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 (by omega), hs, hsn⟩
    obtain ⟨P, hp, Lp, prune⟩ := (hτsub s u (by omega) hu).2 τe hτe
      (le₁.trans (hm₁' (s, u) hsmem)) Klook profileOrder rowContactOrder rowMomentOrder
      rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
    obtain ⟨B, hb, Lb, low⟩ := (hτsmall s hs hsn).2 τe hτe (le₃.trans (hm₃' s hlmem))
      Klook profileOrder rowContactOrder rowMomentOrder
      rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
    obtain ⟨A, ha, La, high⟩ := (hτlarge s hs hsn).2 τe hτe (le₂.trans (hm₂' s hlmem))
      Klook profileOrder rowContactOrder rowMomentOrder
      rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
    refine ⟨A + B + P, by positivity, Lp + La + Lb, ?_⟩
    intro L hL β hv
    obtain ⟨hβ, hl, hl1, hG, hG1⟩ := hV L β hv
    obtain ⟨_, _, _, htime, T, hist, hT⟩ := hv
    have hhi := high L (by omega) T hist β hβ htime hT c O E D ho' he' hd' hne H hE hH
    have hlo := low L (by omega) T hist β hβ htime hT c O E D ho' he' hd' hne H hE hH
    have hpr := prune L (by omega) T hist β hβ htime hT b (first s)
      (markVector [inc hu O, inc hu D]) (markVector [O,D])
      (by rw [sum_markVector]; exact Nat.le_refl 2) (by rw [sum_markVector]; exact (by norm_num : 2 ≤ 4))
      (supported hu O D) (transported hu O D) (fun _ S _ _ => F L β q O E D S)
      (fun _ _ _ _ => damp_le β _) (fun _ _ _ => measurable_const)
      (fun _ S S' _ _ => F_mono L β q O E D ho' he' hd' S S')
      (Or.inr (by
        intro z η S ℓ v
        change F L β q O E D S = F L β q O E D (fun i => (S i).image (· + z))
        unfold F
        simp only [Finset.coe_image, ← Set.image_inter (add_left_injective z), Auxiliary45.mergeRate_shift]))
    have hsplit := split_rate hβ Γ (g := q) ⟨s, c, rfl⟩ (first s) (markVector [O,D])
      (F L β q O E D) (fun _ => damp_le β _)
      (fun S => (mergeRate L (S H) (S E)).toReal)
      (flowG L β ^ (3 / 2 : ℝ) * chiReal L β)
    refine (le_of_eq (reroot hβ hl Γ (g := path n b) rfl (first n) (inc hu (first s)) _ _ _)).trans ?_
    exact combine hl hl1 hG hG1 hΓ hsn hp ha hb hpr hsplit (hhi.1.trans hhi.2) hlo.1
  have htriple (b : Bool) (t : Triple (path n b)) :
      Bound V (cost n Γ) (fun L β =>
        J L β Γ (path n b) (first n) (placed t) (single L β t)) := by
    obtain ⟨ho, he, hd, hne, ht⟩ := triple_spec t
    exact hpiece b _ _ _ ho he hd hne ht
  -- For each initial mark list discard the bad event before moving marks.
  let target (p : Bool × Option (Fin (n + 1))) : Qty := fun L β =>
    boundaryError L β (path n p.1) (first n) (markVector (initial n p.2)) Γ
  have heach (p) : Bound V (goalPower n Γ) (target p) := by
    obtain ⟨b, j⟩ := p
    let g := path n b
    obtain ⟨_, _, _⟩ := mark_degree n j
    obtain ⟨C, hC, L₁, H⟩ := uniform hV (htriple b)
    obtain ⟨B, hB, L₂, Hbad⟩ := (hτclu j).2 τe hτe (le₄.trans (hm₄' j (Finset.mem_univ _)))
      Klook profileOrder rowContactOrder rowMomentOrder
      rowTailOrder Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
      rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
      rowSplitConst rowEnvelopeConst
    refine ⟨B + Fintype.card (Triple g) * C, by positivity, L₁ + L₂, ?_⟩
    intro L hL β hv
    have hgood := H L (by omega) β hv
    obtain ⟨hβ, hl, hl1, hG, hG1⟩ := hV L β hv
    obtain ⟨_, _, _, hs, T, hist, hT⟩ := hv
    have htail := ((Hbad L (by omega) T hist β hβ hs hT).2.2.1 g.odd (different n b) degree).2
    let bad : Shapes g → Prop := fun S =>
      (∃ i, flowLambda L β ^ (-Γ) < normalizedVolume L β (S i)) ∨
      (∃ i, flowLambda L β ^ (-3 * Γ) < max (attachRate L β 1 (S i)) (attachRate L β 2 (S i))) ∨
      ∃ k : Fin n, ENNReal.ofReal (flowG L β * chiReal L β * flowLambda L β ^ (-Γ)) <
        mergeRate L (S k.castSucc) (S k.succ)
    have hm := Auxiliary1027.move hβ hG hl hl1 hΓ (g := g) ⟨n, b, rfl⟩ (first n) (initial n j)
      (mark_degree n j).2.2 bad (fun S h i => le_of_not_gt fun hi => h (.inl ⟨i, hi⟩))
      (fun S => (h_even_overlap_boundary_formula L g S).2.2.2)
    have htail' : J L β Γ g (first n) (markVector (initial n j))
        (fun A => @ite ℝ≥0∞ (bad A) (Classical.propDecidable (bad A)) 1 0) ≤ B * flowLambda L β ^ (1 : ℝ) := by
      convert htail using 1
      unfold J
      congr 2
      funext x A y z
      beta_reduce
      congr 1
    exact finish (fun t : Triple g => J L β Γ g (first n) (placed t) (single L β t))
      hl hl1 hG hG1 hΓ hB hm htail' hgood
  obtain ⟨C, hC, L₀, H⟩ := uniform hV heach
  refine ⟨C, hC, L₀ + 1 + ⌈c₀⁻¹⌉₊, ?_⟩
  intro L hL T hist β hβ hs hT lam G b g root baseMarks marks j
  have h := H L (by omega) β ⟨by omega, by omega, hβ, hs, T, hist, hT⟩ (b, j)
  cases j <;> exact h

end Z6
