module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec5
public import Z6.Foundations.SquareDiagram
public import Z6.Defs.EntryStanding
public import Z6.Proofs.MinimalCycleGraphMassesAux2

/-! The standing tolerance hδ makes the EntryHistory estimates of the helper modules sufficient:
EntryStanding projects to EntryHistory, and the entry constants are ignored. -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6

theorem minimal_cycle_graph_masses_alt_of_inputs
    (h_two_seeded_cycle_switching : ∀ (L : ℕ) (_hL : 1 ≤ L) (β : ℝ≥0) (_hβ₀ : 0 < β) (_hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r) (i : Fin r) (_hi : i ≠ 0) (g : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) →
      (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞)
    (_hg : ∀ A H v w x y, Measurable (fun ω => g ω A H v w x y)), ∀ k a : Fin r, a ≤ k → k < i → let Site := Fin 6 → ℤ
    let last := Fin.rev (0 : Fin r)
    let cycle := (∫⁻ ω, ∑' q : {q : Fin r → Set Site // (∀ j, q j ∈ clusters ω) ∧ Function.Injective q},
        let A := ⋃ j : {j : Fin r // j ≤ k}, q.val j.val
        let H := ⋃ j : {j : Fin r // k < j}, q.val j.val
        if 0 ∈ A then
          (∑' (v : q.val a) (w : q.val i) (u : (j : Fin r) → q.val j) (z : (j : Fin r) → q.val (finRotate r j)),
            let opened (e : Bond) := if ∃ j, j ≠ k ∧ j ≠ last ∧ e.val = s((u j).val, (z j).val) then true else ω e
            let x (j : Fin 2) : Site := if j = 0 then u k else z last
            let y (j : Fin 2) : Site := if j = 0 then z k else u last
            (∏ j, ENNReal.ofReal (interaction L ((z j).val - (u j).val))) * g opened A H v w x y) / (A.encard : ℝ≥0∞)
        else 0 ∂percolationMeasure L β) / ENNReal.ofReal (cycleUnitU L β r)
    let contacts := fun (f : (Bond → Bool) → Set Site → Set Site → Site → Site → (Fin 2 → Site) → (Fin 2 → Site) → ℝ≥0∞) =>
      rootBracket L β (fun ω A =>
        ∑' H : {H : Set Site // H ∈ clusters ω ∧ H ≠ A}, ∑' (v : A) (w : H.val) (x : Fin 2 → A) (y : Fin 2 → H.val),
            (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * f ω A H v w (fun j => x j) (fun j => y j)) /
        ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
    let nχ := flowG L β * chiReal L β / (entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1))
    let count (ω : Bond → Bool) (p q m : Site) := ((pivotalBonds ω p q) ∩ pivotalBonds ω p m).ncard
    cycle = (ENNReal.ofReal (flowLambda L β))⁻¹ * contacts (fun ω A H v w x y =>
      ENNReal.ofReal (nχ ^ (r - 2))⁻¹ * ((count ω (x 1) (x 0) v).choose a.val : ℝ≥0∞) *
        ((count ω (x 0) (x 1) v).choose (k.val - a.val) : ℝ≥0∞) * ((count ω (y 0) (y 1) w).choose (i.val - k.val - 1) : ℝ≥0∞) *
        ((count ω (y 1) (y 0) w).choose (r - i.val - 1) : ℝ≥0∞) * g ω A H v w x y))
    (h_resolved_two_contact_mass_and_marginal : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1),
    ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T → ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        let contacts := fun (f : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → (Fin 2 → Fin 6 → ℤ) → ℝ≥0∞) =>
              rootBracket L β (fun ω A =>
                ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A}, ∑' (v : A) (w : C.val) (x : Fin 2 → A) (y : Fin 2 → C.val),
                    (∏ j, ENNReal.ofReal (interaction L ((y j).val - (x j).val))) * f ω A C v w (fun j => x j) (fun j => y j)) /
                ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)
        let pair := fun (f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) =>
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A}, (A.encard : ℝ≥0∞) * (C.val.encard : ℝ≥0∞) * mergeRate L A C * f A C) /
            ENNReal.ofReal (flowG L β * chiReal L β ^ 2)
        let mass := contacts (fun _ _ _ _ _ _ _ => 1)
        mass = lossP L β / ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3) ∧
          mass ≤ ENNReal.ofReal (6 * flowLambda L β) ∧ ∀ f : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞, contacts (fun _ A C _ _ _ _ => f A C) = pair (fun A C =>
              mergeRate L A C / ENNReal.ofReal (flowG L β * chiReal L β) * f A C))
    (h_triple_contact_pair_moments : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hδ : δ ≤ 1e-8) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1),
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ, 2 ≤ j → ∃ Cj : ℝ, 0 < Cj ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T → let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ := rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A}, (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        pair (fun A B => Y A B ^ 2) ≤ ENNReal.ofReal (C * d ^ (1 + 1/250 : ℝ)) ∧ pair (fun A B => Y A B ^ j) ≤ ENNReal.ofReal (Cj * d ^ (1 + 1/500 : ℝ)))
    (h_fixed_rank_crude_cycle_bound : ∀ (r : ℕ) (_inst : NeZero r) (_hr : 2 ≤ r) (ν : ℝ) (_hν : 0 < ν)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₁ : c₀ ≤ 1), ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
        ∀ (i : Fin r) (a : Fin r → ℕ), i ≠ 0 → (∑ j, a j) = 3 → (∃ j k, j ≠ k ∧ 0 < a j ∧ 0 < a k) → cycleSum L β r (markVector [0, i]) < ⊤ ∧ cycleSum L β r a < ⊤ ∧
          normalizedCycleSum L β r (markVector [0, i]) + normalizedCycleSum L β r a ≤ C * flowLambda L β ^ (-ν))
    (h_conditional_contact_row_second_moment : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀₁ : c₀ ≤ 1) (_hδ : δ ≤ 1e-8), ∃ C > (0 : ℝ), ∃ L₀ : ℕ,
      ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ, EntryHistory L δ M c₀ K K' T →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β → flowTime L β ≤ T → let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let lam := flowLambda L β
          let Y (A C : Set Site) := mergeRate L A C / ENNReal.ofReal (G * χ)
          let R (A : Finset Site) (f : Set Site → ℝ≥0∞) : ℝ≥0∞ := (∫⁻ ω, ∑' C : clustersOff A ω, ((C : Set Site).encard : ℝ≥0∞) *
                mergeRate L A C * f C ∂percolationMeasure L β) /
              ENNReal.ofReal (G * χ * A.card)
          let κ : ℝ := (1 / 250 : ℝ) / 8
          volumeBiased L β (finLift (fun A => R A (Y A) ^ 2)) ≤ ENNReal.ofReal (C * lam ^ (1 + κ)))
    (v s : ℕ) (u w : Fin s → Fin v) (root : Fin v) (loopless : ∀ j, u j ≠ w j)
    (connected : ∀ i j, Relation.ReflTransGen
      (fun a b => ∃ k, (u k = a ∧ w k = b) ∨ (u k = b ∧ w k = a)) i j)
    (i j : Fin v) (hij : i ≠ j) (ν : ℝ) (hν : 0 < ν) (Cb CopAbs : ℝ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ)
    (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₁ : c₀ ≤ 1) (rowLoss rowDecay rowWindow rowPower rowWidth : ℝ) :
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
          (∀ k, onCycle k) → ¬ away c i j → total ≤ bound (1 + 1 / 2000 - ν)) := by
  have key : ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L ≥ L₀, ∀ T, EntryHistory L δ M c₀ K K' T →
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
            (∀ k, onCycle k) → ¬ away c i j → total ≤ bound (1 + 1 / 2000 - ν))  := by
    by_contra hfail
    have h := Auxiliary2974.MinimalCycleGraphMasses.remaining_cases h_two_seeded_cycle_switching h_resolved_two_contact_mass_and_marginal
      h_triple_contact_pair_moments h_fixed_rank_crude_cycle_bound
      h_conditional_contact_row_second_moment v s u w root loopless connected i j hij ν hν δ M c₀ K K'
      hc₀ hc₁ hfail
    dsimp only at h
    exact absurd h.2.1 (not_lt.mpr hδ)
  obtain ⟨C, hC, L₀, hK⟩ := key
  refine ⟨1, one_pos, fun τe _ _ Klook profileOrder rowContactOrder rowMomentOrder rowTailOrder
    Re ae rowRadius rowThreshold rowCut CI Cweak Cop Cprofile Cmark Cform rowCutConst rowPairConst
    rowTailConst rowPivotalConst rowSourceConst rowTraceConst rowSplitConst rowEnvelopeConst =>
    ⟨C, hC, L₀, fun L hL T hS β hβ hs ht => hK L hL T hS.1 β hβ hs ht⟩⟩

end Z6
