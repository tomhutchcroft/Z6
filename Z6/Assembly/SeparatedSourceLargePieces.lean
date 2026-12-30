module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.SeparatedSourceLargePieces
import Z6.Assembly.SwitchingLemma
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Assembly.SeparatedTripleTransportParameters

/-!
# Large-piece source from separated triple contacts

Assembles the conditional theorem from the switching lemma, the separated triple-contact initial
value, and its transport parameters.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The large-piece event is the complement of a small middle cut when the singleton path has at least
mS pivotals. -/
theorem separated_source_large_pieces (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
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
        let I_J (b : ℝ≥0) := ∫⁻ θ : UnitAddTorus (Fin 6),
          (‖∑' z, (interaction L z : ℂ) * mFourier z θ‖₊ : ℝ≥0∞) ^ 2 *
            ENNReal.ofReal ((markedKernelHat L b θ).re ^ 2) ∂nuMeasure L b
        let pairYZ (b : ℝ≥0) :=
          rootBracket L b (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                (mergeRate L A B / ENNReal.ofReal (flowG L b * chiReal L b) *
                  (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L b)))) /
            ENNReal.ofReal (flowG L b * chiReal L b ^ 2)
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let bracket (b : ℝ≥0)
              (F : (Bond → Bool) → (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            ∫⁻ p, let A := cluster (late p) 0
                  (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                    F p.1 (late p) A B) / (A.encard : ℝ≥0∞) ∂joint b
          let cap (A : Set (Fin 6 → ℤ)) := ENNReal.ofReal
            (M₀ * (1 - Real.exp (-(A.encard : ℝ≥0∞).toReal / M₀)))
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
          ∀ b ∈ Set.Icc βy β,
            let smallCut (σ : Bond → Bool) (u s : Fin 6 → ℤ) :=
              ∃ e ∈ pivotalBonds σ u s,
                let side (g : Bond) := cluster (Function.update σ g false) u
                let rank := ({g ∈ pivotalBonds σ u s | side g ⊆ side e} : Set Bond).ncard
                mS b ≤ 3 * rank ∧ 3 * rank ≤ 2 * mS b ∧
                ((side e).encard : ℝ≥0∞) ⊓
                  ((cluster (Function.update σ e false) s).encard : ℝ≥0∞) ≤ ENNReal.ofReal (RS b)
            sourceTerm b (fun σ u s => mS b ≤ pivotalDist σ u s ∧ ¬ smallCut σ u s) ≤
              ENNReal.ofReal (24 * M₀ /
                (switch b * mS b * RS b ^ 2 * corrLength L b ^ 6) *
                (flowG L b ^ 2 * chiReal L b ^ 3 * zetaReal L b)) *
                (volumeMoment L b 2) ^ 2 * I_J b * pairYZ b := by
  exact separated_source_large_pieces_of_inputs
    (fun L hL β hβ0 hβ => @switching_lemma L hL β hβ0 hβ)
    (fun δ M c₀ K K' hδ hc₀ hc₀₁ =>
      separated_triple_contact_initial_value δ M c₀ K K' hδ hc₀ hc₀₁)
    (fun L β b => separated_triple_transport_parameters L β b)
    δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
