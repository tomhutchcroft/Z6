module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryItems
public import Z6.Foundations.TwoPoint.Translation
import Z6.Proofs.OddFirstCycleSmallRateBoundaryAux
import Z6.Proofs.TripleContactPairMoments
import Z6.Foundations.FlowVariables

/-!
# Small contacts in the boundary of a long cycle

Cut the small contact, prune the resulting unmarked leaf, and apply the shared-boundary estimate
to the remaining path.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6
open Auxiliary1033

namespace V2
namespace OddFirstCycleSmallRateBoundary

private theorem rate_factor (s : ℕ) {R γ lam G χ Cp ell : ℝ}
    (hR : (s : ℝ) + 2 = R) (hl : 0 < lam) (hG : 0 < G) (hχ : 0 < χ) :
    (ell * G * χ * lam ^ (-6 * γ) / (G * χ * lam)) *
        (lam ^ (-5 * γ) * (Cp * lam ^ (1 - (30 * (s : ℝ) + 35) * γ) / Real.sqrt G)) =
      Cp * (ell / Real.sqrt G * lam ^ (-(30 * R - 14) * γ)) := by
  have he : lam ^ (-6 * γ) * lam ^ (-5 * γ) * lam ^ (1 - (30 * (s : ℝ) + 35) * γ) =
      lam * lam ^ (-(30 * R - 14) * γ) := by
    calc
      _ = lam ^ ((-6 * γ) + (-5 * γ) + (1 - (30 * (s : ℝ) + 35) * γ)) := by
        rw [Real.rpow_add hl, Real.rpow_add hl]
      _ = lam ^ (1 + (-(30 * R - 14) * γ)) := by congr 1; rw [← hR]; ring
      _ = _ := by rw [Real.rpow_add hl, Real.rpow_one]
  calc
    _ = (Cp * (ell / Real.sqrt G) / lam) *
          (lam ^ (-6 * γ) * lam ^ (-5 * γ) * lam ^ (1 - (30 * (s : ℝ) + 35) * γ)) := by
      field_simp [hG.ne', hχ.ne', hl.ne', (Real.sqrt_pos.2 hG).ne']
    _ = _ := by rw [he, ← mul_assoc, div_mul_cancel₀ _ hl.ne', mul_assoc]

end OddFirstCycleSmallRateBoundary
end V2

set_option linter.unusedVariables false in
theorem odd_first_cycle_small_rate_boundary_of_inputs_v2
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
    (h_cluster_graph_truncation_bounds :
      ∀ (v s : ℕ) (hs : 0 < s) (u w : Fin s → Fin v) (root : Fin v) (loopless : ∀ j, u j ≠ w j)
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
    (h_odd_first_path_single_leaf_bound :
      ∀ (n s u : ℕ) (hs : 1 ≤ s) (hu : u + s ≤ n) (hn : n = s + 1) (Γ : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / 10)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
     ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let lam := flowLambda L β
        let G := flowG L β
        let χ := chiReal L β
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
        let neighbour : Fin g.n := if u = 0 then embed (Fin.last s) else embed ⟨0, Nat.zero_lt_succ s⟩
        let cap := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) =>
          normalizedVolume L β (A neighbour) ≤ lam ^ (-Γ) ∧
            attachRate L β 1 (A neighbour) ≤ lam ^ (-3 * Γ)
        let Inv := fun (H : LabelledTest q aQ) => ∀ (z : Fin 6 → ℤ) (η : Fin q.n → Bond → Bool)
            (A : Fin q.n → Finset (Fin 6 → ℤ)) (ℓ : Fin q.m → (Fin 6 → ℤ) × (Fin 6 → ℤ))
            (v : (i : Fin q.n) → Fin (aQ i) → Fin 6 → ℤ),
          H η A ℓ v = H (fun j => shiftConfig z (η j)) (fun j => (A j).image (· + z))
            (fun e => ((ℓ e).1 + z, (ℓ e).2 + z)) (fun j k => v j k + z)
        ((q.odd root = true ∨ g.odd neighbour = true ∨ embed root = neighbour ∨ Inv test) →
          exposureJo L β g (embed root) a
            (withCutoff L β g a Γ fun η A ℓ v => if cap A then lifted η A ℓ v else 0) ≤
            lam ^ (-5 * Γ) * exposureJo L β q root aQ (withCutoff L β q aQ Γ test)) ∧
        (∀ (B S : Finset (Fin 6 → ℤ)), B ⊆ S →
          normalizedVolume L β B ≤ lam ^ (-Γ) → attachRate L β 1 B ≤ lam ^ (-3 * Γ) →
          (∑ x ∈ B, ∑' y : Fin 6 → ℤ,
            if y ∉ S then ENNReal.ofReal (interaction L (x - y)) *
              percolationMeasure L β
                {ω | ENNReal.ofReal (lam ^ Γ * zetaReal L β) ≤
                  ((clusterOff S ω y).encard : ℝ≥0∞)}
            else 0) ≤ ENNReal.ofReal
              (G * χ * lam ^ (-Γ) * normalizedVolume L β B * attachRate L β 1 B) ∧
          G * χ * lam ^ (-Γ) * normalizedVolume L β B * attachRate L β 1 B ≤
            G * χ * lam ^ (-5 * Γ)) ∧
        (∀ (U B D : Finset (Fin 6 → ℤ)), Disjoint U B → Disjoint U D → Disjoint B D →
          let π := fun (S H : Finset (Fin 6 → ℤ)) =>
            percolationMeasure L β {ω | (H : Set (Fin 6 → ℤ)) ∈ clustersOff S ω}
          π U D * π (U ∪ D) B = π U B * π (U ∪ B) D))
    (k : ℕ) (hk : 90 ≤ 2 * k) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀)
    (hc₀1 : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
        let g := ContactGraph.cycle k
        let root : Fin g.n := ⟨0, by change 0 < 2 * k; omega⟩
        let Γ : ℝ := 1 / (2400 * (2 * (k : ℝ)))
        let ell := Real.sqrt G * lam ^ (1 / 40 : ℝ)
        ∀ (a : Fin g.n → ℕ), (∀ i, a i ≤ 2) → 2 ≤ ∑ i, a i → (∑ i, a i) ≤ 3 →
        ∀ (O E E' : Fin g.n), g.odd O = true → g.odd E = false → g.odd E' = false → E ≠ E' →
        ∀ B H : Fin g.n, g.odd B = false → B ≠ E → B ≠ E' →
          (∃ e, g.ends e = (B, H) ∨ g.ends e = (H, B)) →
        let f := fun (A : Fin g.n → Finset (Fin 6 → ℤ)) =>
          ENNReal.ofReal (1 - Real.exp (-((β : ℝ) * (mergeRate L (A O) (A E ∩ A E')).toReal)))
        let mass := exposureJo L β g root a (withCutoff L β g a Γ fun _ A _ _ =>
          if (mergeRate L (A B) (A H)).toReal ≤ ell * G * χ then f A else 0)
        mass ≤ C * (lam + ell / Real.sqrt G * lam ^ (-(30 * (2 * (k : ℝ)) - 14) * Γ)) ∧
          mass ≤ C * lam ^ (1 / 80 : ℝ) := by
  let s := 2 * k - 2
  let n := s + 1
  let g := ContactGraph.cycle k
  let Γ : ℝ := 1 / (2400 * (2 * (k : ℝ)))
  have hn : n + 1 = 2 * k := by dsimp [n, s]; omega
  have hs : 2 ≤ s := by dsimp [s]; omega
  have hR : (s : ℝ) + 2 = 2 * (k : ℝ) := by
    exact_mod_cast (show s + 2 = 2 * k from hn)
  have hkpos : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have hΓ : 0 < Γ := by dsimp [Γ]; positivity
  have hΓpath : Γ ≤ 1 / (1000 * ((s : ℝ) + 1)) := by
    apply one_div_le_one_div_of_le (by positivity)
    nlinarith
  have hΓleaf : Γ ≤ 1 / 10 := hΓpath.trans (by
    apply one_div_le_one_div_of_le (by norm_num)
    nlinarith [show (0 : ℝ) ≤ (s : ℝ) by positivity])
  obtain ⟨τp, hτp, pathτ⟩ :=
    h_odd_first_path_shared_boundary_bound s hs Γ hΓ hΓpath Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
      rowLoss rowDecay rowWindow rowPower rowWidth
  let I := Fin g.n × {b : Fin g.n → Fin 3 //
    2 ≤ ∑ i, (b i).val ∧ (∑ i, (b i).val) ≤ 3}
  let val (i : I) : Fin g.n → ℕ := fun j => (i.2.val j).val
  let : Fintype I := Fintype.ofFinite I
  have hloopless (j : Fin (2 * k)) : j ≠ finRotate _ j :=
    fun h => cycle_bipartite k j (congrArg g.odd h)
  have trunc (i : I) := h_cluster_graph_truncation_bounds (2 * k) (2 * k) (by omega) id
    (finRotate _) i.1 hloopless (Auxiliary164.conn_of_hg g (.inl ⟨k, rfl⟩)) (val i) i.2.property.1
    (i.2.property.2.trans (by decide)) Γ 2 hΓ (by norm_num) Cb CopAbs δ M c₀ K K' hδ hc₀ hc₀1
    rowLoss rowDecay rowWindow rowPower rowWidth
  choose τi hτi htr using trunc
  let m : ℝ := (1 + ∑ i : I, (τi i)⁻¹)⁻¹
  have hsum : 0 ≤ ∑ i : I, (τi i)⁻¹ := Finset.sum_nonneg fun i _ => (inv_pos.2 (hτi i)).le
  have hm : 0 < m := inv_pos.2 (by linarith)
  have hmi (i : I) : m ≤ τi i := by
    have h1 : (τi i)⁻¹ ≤ ∑ j : I, (τi j)⁻¹ :=
      Finset.single_le_sum (f := fun j : I => (τi j)⁻¹) (fun j _ => (inv_pos.2 (hτi j)).le)
        (Finset.mem_univ i)
    have h2 : (τi i)⁻¹ ≤ 1 + ∑ j : I, (τi j)⁻¹ := by linarith
    calc m = (1 + ∑ j : I, (τi j)⁻¹)⁻¹ := rfl
      _ ≤ ((τi i)⁻¹)⁻¹ := inv_anti₀ (inv_pos.2 (hτi i)) h2
      _ = τi i := inv_inv _
  refine ⟨min τp m, lt_min hτp hm, ?_⟩
  intro τe hτe hτle Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform
    rowCutConst rowPairConst rowTailConst rowPivotalConst rowSourceConst rowTraceConst
    rowSplitConst rowEnvelopeConst
  obtain ⟨Cp, hCp, Lp, pathBound⟩ := pathτ τe hτe (hτle.trans (min_le_left _ _)) Klook
    profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
    CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
    rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
  obtain ⟨Ll, prune⟩ :=
    h_odd_first_path_single_leaf_bound n s 0 (by omega) (by dsimp [n]; omega) rfl
      Γ hΓ hΓleaf δ M c₀ K K' hc₀ hc₀1
  have each (i : I) : ∃ C > (0 : ℝ), ∃ N : ℕ, ∀ L ≥ N, ∀ T : ℝ,
      EntryStanding L δ M c₀ K K' T
          Cb CopAbs Klook profileOrder Cop Cprofile Cmark Cform CI Cweak τe Re ae
          rowLoss rowDecay rowWindow rowPower rowWidth rowContactOrder rowMomentOrder rowTailOrder
          rowRadius rowThreshold rowCut rowCutConst rowPairConst rowTailConst rowPivotalConst
          rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
      J L β Γ (flat g) i.1 (val i) (badTest L β (flat g) Γ) ≤ C * flowLambda L β ^ (2 : ℝ) := by
    obtain ⟨C, hC, N, bound⟩ := htr i τe hτe (hτle.trans ((min_le_right _ _).trans (hmi i))) Klook
      profileOrder rowContactOrder rowMomentOrder rowTailOrder Re ae rowRadius rowThreshold rowCut
      CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst rowTailConst rowPivotalConst
      rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst
    refine ⟨C, hC, N, ?_⟩
    intro L hL T hstand β hβ hstart hstop
    have h := (bound L hL T hstand β hβ hstart hstop).2.2.1 g.odd
      (cycle_bipartite k) (cycle_degree k)
    exact h.2
  choose C hC N hN using each
  let Ct := 1 + ∑ i : I, C i
  let Lt := Finset.univ.sup N
  have hCt : 0 < Ct := by
    exact add_pos_of_pos_of_nonneg zero_lt_one (Finset.sum_nonneg fun i _ => (hC i).le)
  refine ⟨Ct + Cp, by positivity, max (max Lt (max Lp Ll)) (max 1 ⌈c₀⁻¹⌉₊), ?_⟩
  intro L hL T hstand β hβ hstart hstop lam G χ g₀ root γ₀ ell a ha ha₂ ha₃
    O E E' hO hE hE' hnE B H hB hnBE hnBE' hadj f mass
  have hist := hstand.1
  obtain ⟨hLt, hLpath⟩ := max_le_iff.mp (max_le_iff.mp hL).1
  obtain ⟨hLp, hLl⟩ := max_le_iff.mp hLpath
  obtain ⟨hLone, hLc⟩ := max_le_iff.mp (max_le_iff.mp hL).2
  obtain ⟨hl, hl1⟩ := Auxiliary242.lambda_le_one hLone hLc hist hβ hstart hstop
  have hG : 0 < G := (scales hLone hβ).1
  have hχ : 0 < χ := chiReal_pos (by rwa [ENNReal.ofReal_coe_nnreal])
  let i : I := (H, ⟨fun j => ⟨a j, by have := ha j; omega⟩, ha₂, ha₃⟩)
  have hNi : N i ≤ L := (Finset.le_sup (f := N) (Finset.mem_univ i)).trans hLt
  have hCi : C i ≤ Ct := (Finset.single_le_sum (f := C) (fun j _ => (hC j).le)
    (Finset.mem_univ i)).trans (le_add_of_nonneg_left zero_le_one)
  have htail : J L β Γ g H a (badTest L β g Γ) ≤ Ct * lam := by
    rw [cycle_tail g rfl H a]
    apply div_le_of_le_mul₀ hl.le (by positivity)
    calc
      _ ≤ C i * lam ^ (2 : ℝ) := hN i L hNi T hstand β hβ hstart hstop
      _ ≤ Ct * lam ^ (2 : ℝ) := mul_le_mul_of_nonneg_right hCi (by positivity)
      _ = _ := by rw [Real.rpow_two]; ring
  have hAdj : finRotate (2 * k) B = H ∨ finRotate (2 * k) H = B := by
    rcases hadj with ⟨j, hj | hj⟩
    · have hfst : j = B := congrArg Prod.fst hj
      have hsnd : finRotate (2 * k) j = H := congrArg Prod.snd hj
      exact Or.inl (hfst ▸ hsnd)
    · have hfst : j = H := congrArg Prod.fst hj
      have hsnd : finRotate (2 * k) j = B := congrArg Prod.snd hj
      exact Or.inr (hfst ▸ hsnd)
  obtain ⟨σ, τ, hσ₀, hσlast, hσ, hτ⟩ := layout k n hn B H hB hAdj
  let p := ContactGraph.path n true
  let q := ContactGraph.path s true
  let keep (j : Fin (s + 1)) : Fin (n + 1) := ⟨0 + j.val, by dsimp [n]; omega⟩
  have hkeep : Function.Injective keep := by
    intro u v h
    apply Fin.ext
    exact Nat.add_left_cancel (congrArg (fun i : Fin (n + 1) => i.val) h)
  have hnotlast (j : Fin g.n) (hh : j ≠ B) : σ.symm j ≠ Fin.last n := by
    intro h
    have hj : σ (σ.symm j) = B := (congrArg (fun u => σ u) h).trans hσlast
    exact hh ((σ.apply_symm_apply j).symm.trans hj)
  have hsurv (j : Fin g.n) (hh : j ≠ B) : ∃ u : Fin (s + 1), keep u = σ.symm j :=
    ⟨⟨(σ.symm j).val, Fin.val_lt_last (hnotlast j hh)⟩, Fin.ext (Nat.zero_add _)⟩
  have hnOB : O ≠ B := fun h => by rw [h, hB] at hO; contradiction
  obtain ⟨o, ho⟩ := hsurv O hnOB
  obtain ⟨e, he⟩ := hsurv E hnBE.symm
  obtain ⟨d, hd⟩ := hsurv E' hnBE'.symm
  have hpar (u : Fin (s + 1)) : q.odd u = g.odd (σ (keep u)) := by
    calc
      _ = p.odd (keep u) := by
        change ((u.val % 2 == 1) != true) = (((0 + u.val) % 2 == 1) != true)
        rw [Nat.zero_add]
      _ = _ := (hσ (keep u)).symm
  have hback {j : Fin g.n} {u : Fin (s + 1)} (hu : keep u = σ.symm j) : q.odd u = g.odd j :=
    (hpar u).trans (congrArg g.odd ((congrArg (fun v => σ v) hu).trans (σ.apply_symm_apply j)))
  have ho' : q.odd o = true := (hback ho).trans hO
  have he' : q.odd e = false := (hback he).trans hE
  have hd' : q.odd d = false := (hback hd).trans hE'
  have hne' : e ≠ d := by
    intro h
    apply hnE
    exact σ.symm.injective (he.symm.trans ((congrArg keep h).trans hd))
  let mq := markVector [first s, Fin.last s]
  let mp := markVector [keep (first s), keep (Fin.last s)]
  have hmp : (∑ j, mp j) = 2 := sum_markVector _
  have hsupport (j : Fin p.n) (hj : j ∉ Set.range keep) : mp j = 0 := by
    have hmem (h : j ∈ [keep (first s), keep (Fin.last s)]) : False := by
      rcases List.mem_cons.mp h with h | h
      · exact hj ⟨first s, h.symm⟩
      · exact hj ⟨Fin.last s, (List.mem_singleton.mp h).symm⟩
    exact List.count_eq_zero.mpr hmem
  have hmarks (j : Fin q.n) : mp (keep j) = mq j :=
    List.count_map_of_injective [first s, Fin.last s] keep hkeep j
  let t := ell * G * χ
  have ht : 0 ≤ t := by dsimp [t]; positivity
  have hcut := J_cut (g := g) (p := p) hβ hG hl hl1 hΓ ⟨k, rfl⟩ ⟨n, rfl⟩ hn.symm σ hσ
    (first n) a mp ha₃ hmp B H O E E' t ht (keep (Fin.last s)) (cycle_prod B H σ τ hσ₀ hσlast hτ)
  have hpr := prune L hLl T hist β hβ hstart hstop true (first s) mp mq
    hmp.ge (hmp.le.trans (by decide)) hsupport hmarks (fun _ A _ _ => F L β q o e d A)
    (fun _ _ _ _ => damp_le _ _) (fun _ _ _ => measurable_const)
    (fun _ A A' _ _ => F_mono L β q o e d ho' he' hd' A A')
  have hleaf : J L β Γ p (first n) mp
      (capped L β Γ (keep (Fin.last s)) (σ.symm O) (σ.symm E) (σ.symm E')) ≤
        lam ^ (-5 * Γ) * J L β Γ q (first s) mq (F L β q o e d) := by
    rw [← ho, ← he, ← hd]
    exact hpr.1 (Or.inl rfl)
  have hpath : J L β Γ q (first s) mq (F L β q o e d) ≤
      Cp * lam ^ (1 - (30 * (s : ℝ) + 35) * Γ) / Real.sqrt G :=
    (path_error (g := q) hβ ⟨s, true, rfl⟩ (first s) o e d mq Γ ho' he' hd' hne').trans
      (pathBound L hLp T hstand β hβ hstart hstop true none)
  have htail' : J L β Γ g (σ (first n)) a (badTest L β g Γ) ≤ Ct * lam :=
    (le_of_eq (congrArg (fun r => J L β Γ g r a (badTest L β g Γ)) hσ₀)).trans htail
  have hmass : mass ≤ Ct * lam + Cp * (ell / Real.sqrt G * lam ^ (-(30 * (2 * (k : ℝ)) - 14) * Γ)) := by
    calc
      mass = J L β Γ g (σ (first n)) a (small L β g B H O E E' t) :=
        (reroot_small hβ hl Γ root B H O E E' a t).trans
          (congrArg (fun r => J L β Γ g r a (small L β g B H O E E' t)) hσ₀.symm)
      _ ≤ _ := hcut
      _ ≤ Ct * lam + (t * lam ^ (-6 * Γ) / (G * χ * lam)) *
          (lam ^ (-5 * Γ) * (Cp * lam ^ (1 - (30 * (s : ℝ) + 35) * Γ) / Real.sqrt G)) :=
        add_le_add htail' (mul_le_mul_of_nonneg_left
          (hleaf.trans (mul_le_mul_of_nonneg_left hpath (by positivity))) (by positivity))
      _ = _ := congrArg (Ct * lam + ·) (V2.OddFirstCycleSmallRateBoundary.rate_factor s hR hl hG hχ)
  have hterm : ell / Real.sqrt G * lam ^ (-(30 * (2 * (k : ℝ)) - 14) * Γ) ≤
      lam ^ (1 / 80 : ℝ) := by
    change Real.sqrt G * lam ^ (1 / 40 : ℝ) / Real.sqrt G * _ ≤ _
    rw [mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hG).ne', ← Real.rpow_add hl]
    apply Real.rpow_le_rpow_of_exponent_ge hl hl1
    have heq : (30 * (2 * (k : ℝ))) * Γ = 1 / 80 := by
      dsimp [Γ]
      field_simp [hkpos.ne']
      ring
    linarith
  have hlam : lam ≤ lam ^ (1 / 80 : ℝ) := by
    simpa only [Real.rpow_one] using
      (Real.rpow_le_rpow_of_exponent_ge hl hl1 (by norm_num : (1 / 80 : ℝ) ≤ 1))
  constructor
  · refine hmass.trans ?_
    calc
      _ ≤ (Ct + Cp) * lam + (Ct + Cp) *
          (ell / Real.sqrt G * lam ^ (-(30 * (2 * (k : ℝ)) - 14) * Γ)) :=
        add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hCp.le) hl.le)
          (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hCt.le) (by positivity))
      _ = _ := (mul_add _ _ _).symm
  · refine hmass.trans ?_
    calc
      _ ≤ Ct * lam ^ (1 / 80 : ℝ) + Cp * lam ^ (1 / 80 : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left hlam hCt.le)
          (mul_le_mul_of_nonneg_left hterm hCp.le)
      _ = _ := (add_mul _ _ _).symm

end Z6
