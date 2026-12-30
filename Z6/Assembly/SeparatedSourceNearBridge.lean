module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.SeparatedSourceNearBridge
public import Z6.Assembly.SwitchingLemma
public import Z6.Proofs.SeparatedTripleContactInitialValue
public import Z6.Assembly.SeparatedTripleTransportParameters
public import Z6.Assembly.TwoContactEndsPivotalBounds
public import Z6.Combinatorics.PivotalOrder

/-! # Assembly of the separated source near bridge -/

public section

open Classical MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- Middle-cut ranks start at one and are counted by inclusion of the u-side after shutting the cut.
excess is the unnormalized nonseparated triple mass. -/
theorem separated_source_near_bridge (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let d := flowLambda L β
        let κ : ℝ := 11/5000
        let ι₀ : ℝ := 1/100000
        let κM := 4 * κ + 3 * ι₀
        let x := chiReal L β
        let y := x * d ^ (2 * κ)
        let M₀ := zetaReal L β * d ^ κM
        let n (b : ℝ≥0) := flowG L b * chiReal L b /
          (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1))
        let mS (b : ℝ≥0) := ⌈n b * d ^ (23/1000 : ℝ)⌉₊
        let RS (b : ℝ≥0) := zetaReal L b * d ^ (2 * (23/1000 : ℝ) + 2 * ι₀)
        let switch (b : ℝ≥0) := entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
            ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
              if Function.Injective (fun i => cluster ω (u i)) ∧
                  Function.Injective (fun i => cluster ω (v i)) then
                ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
          let bracket (b : ℝ≥0)
              (F : (Bond → Bool) → (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            ∫⁻ p, let A := cluster (late p) 0
                  (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                    F p.1 (late p) A B) / (A.encard : ℝ≥0∞) ∂joint b
          let cap (A : Set (Fin 6 → ℤ)) := ENNReal.ofReal
            (M₀ * (1 - Real.exp (-(A.encard : ℝ≥0∞).toReal / M₀)))
          let HH (b : ℝ≥0) := bracket b (fun ω _ A B => cap A * cap B * triples ω A B)
          let excess (b : ℝ≥0) := bracket b (fun ω _ A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B ^ 3 - triples ω A B))
          let sourceTerm (b : ℝ≥0) (test : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop) :=
            open Classical in
            6 * bracket b (fun ω σ A B =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B},
                cap (A ∪ C.1) * cap B *
                  ∑' u : Fin 3 → (A ∪ C.1 : Set (Fin 6 → ℤ)),
                  ∑' v : Fin 3 → B, ∑' s : C.1,
                    if (u 0).1 ∈ A ∧ (u 1).1 ∈ A ∧ (u 2).1 ∈ C.1 ∧
                        Function.Injective (fun i => cluster ω (u i)) ∧
                        Function.Injective (fun i => cluster ω (v i)) ∧ test σ (u 2) s then
                      (∑' t : A, ENNReal.ofReal (interaction L (s.1 - t.1))) *
                        ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1))
                    else 0)
          let ν₂ (b : ℝ≥0) (F : (Bond → Bool) → (Fin 3 → Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) :=
            rootBracket L b (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
              (C.card : ℝ≥0∞) * ∫⁻ ω, ∑' A : clustersOff C ω,
                ∑' u : Fin 3 → (A : Set (Fin 6 → ℤ)), (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                  ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) (fun i => (u i).1) w
                ∂percolationMeasure L b) C) / ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
          let E (ω : Bond → Bool) (u v : Fin 6 → ℤ) (m : ℕ) (R : ℝ) : Prop :=
            ∃ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath ∧
              ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
                p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
                m ≤ ({e ∈ pivotalBonds ω u v |
                  p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                    p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
                ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) u ∧
                  ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
                    ℝ≥0∞) ≤ ENNReal.ofReal R
          ∀ b ∈ Set.Icc βy β,
            let smallCut (σ : Bond → Bool) (u s : Fin 6 → ℤ) :=
              ∃ e ∈ pivotalBonds σ u s,
                let side (g : Bond) := cluster (Function.update σ g false) u
                let rank := ({g ∈ pivotalBonds σ u s | side g ⊆ side e} : Set Bond).ncard
                mS b ≤ 3 * rank ∧ 3 * rank ≤ 2 * mS b ∧
                ((side e).encard : ℝ≥0∞) ⊓
                  ((cluster (Function.update σ e false) s).encard : ℝ≥0∞) ≤ ENNReal.ofReal (RS b)
            let m'' := ⌈(mS b : ℝ)/8⌉₊
            sourceTerm b (fun σ u s => pivotalDist σ u s < mS b) ≤
              ENNReal.ofReal (6 * switch b * mS b) * (HH b + excess b) ∧
            sourceTerm b (fun σ u s => mS b ≤ pivotalDist σ u s ∧ smallCut σ u s) ≤
              ENNReal.ofReal (6 * switch b * flowG L b ^ 3 * chiReal L b ^ 4) *
                ∑ i ∈ ({0,2} : Finset (Fin 3)), ∑ j ∈ ({0,2} : Finset (Fin 3)),
                  ν₂ b (fun σ u w => if E σ (u j) w m'' (RS b) then
                    (pivotalDist σ (u i) w : ℝ≥0∞) else 0) := by
  exact separated_source_near_bridge_of_inputs
    (fun L hL β hβ0 hβ => Z6.switching_lemma hL hβ0 hβ)
    Z6.separated_triple_contact_initial_value
    Z6.separated_triple_transport_parameters
    Z6.two_contact_ends_pivotal_bounds
    (fun ω u v huv => Z6.pivotal_path_order huv)
    δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
