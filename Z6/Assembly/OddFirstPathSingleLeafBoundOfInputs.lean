module

public import Z6.Proofs.OddFirstPathSingleLeafBoundV2

/-! # Wrapper: odd-first path single leaf bound, conditional form -/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

set_option linter.unusedVariables false in
/-- Retaining a length-one-shorter subpath fixes the omitted endpoint. The cap is inserted only at its
neighbour. The exchange is the exact law of two specified disjoint finite clusters. Odd positions
can supply their internal bonds. Even positions supply their sets and labels.
The per-site measure is rooted with weight 1/|A_root|; restoring the leaf in the other even domains
keeps the root share only if the root is odd, the neighbour is odd, or the root is the neighbour;
otherwise the root is first moved by mass transport, which needs simultaneous translation invariance
of the masked test. Only the first conjunct carries this condition; the cap estimate and the
exchange identity do not need it. -/
theorem odd_first_path_single_leaf_bound_of_inputs
    (h_odd_tuple_single_cluster_exposure_exchange : ∀ (L : ℕ) (β : ℝ≥0)
    (D : Set (Fin 6 → ℤ)) (m : ℕ) (O : Fin m → Finset (Fin 6 → ℤ))
    (r : Fin m → Fin 6 → ℤ) (E : Finset (Fin 6 → ℤ)) (v : Fin 6 → ℤ)
    (hr : ∀ i, r i ∈ O i) (hv : v ∈ E) (hO : ∀ i, (O i : Set (Fin 6 → ℤ)) ⊆ D)
    (hE : (E : Set (Fin 6 → ℤ)) ⊆ D) (hd : Pairwise (fun i j => Disjoint (O i) (O j)))
    (hOE : ∀ i, Disjoint (O i) E),
    let U := Finset.univ.biUnion O
    let config := fun (S : Set (Fin 6 → ℤ)) (ω : Bond → Bool) (e : Bond) =>
      if ∀ x ∈ e.1, x ∈ S then ω e else false
    let odd := fun S => {ω | ∀ i, cluster (config S ω) (r i) = (O i : Set (Fin 6 → ℤ))}
    let even := fun S => {ω | cluster (config S ω) v = (E : Set (Fin 6 → ℤ))}
    let μ := percolationMeasure L β
    μ (odd D) * μ (even (D \ U)) = μ (odd D ∩ even D) ∧
      μ (odd D ∩ even D) = μ (even D) * μ (odd (D \ E))) (n s u : ℕ) (hs : 1 ≤ s) (hu : u + s ≤ n) (hn : n = s + 1) (Γ : ℝ) (hΓ : 0 < Γ) (hΓmax : Γ ≤ 1 / 10)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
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
          π U D * π (U ∪ D) B = π U B * π (U ∪ B) D) := by
  exact Z6.odd_first_path_single_leaf_bound_of_inputs_v2 h_odd_tuple_single_cluster_exposure_exchange n s u hs hu hn Γ hΓ hΓmax δ M c₀ K K' hc₀ hc₀1

end Z6
