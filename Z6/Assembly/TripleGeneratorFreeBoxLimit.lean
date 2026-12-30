module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec5
public import Z6.Proofs.TripleGeneratorFreeBoxLimit
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Assembly.BoxTruncation
public import Z6.Foundations.UniformIntegrability

/-! # Assembly of the triple generator free-box limit -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The three positive generator terms and the derivative pass to their corresponding lattice values. -/
theorem triple_generator_free_box_limit (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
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
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
            ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
              if Function.Injective (fun i => cluster ω (u i)) ∧
                  Function.Injective (fun i => cluster ω (v i)) then
                ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
          let box (n : ℕ) := Finset.Icc (fun _ : Fin 6 => -(n : ℤ)) (fun _ => (n : ℤ))
          let restrictCfg (N : Option ℕ) (ω : Bond → Bool) (e : Bond) :=
            match N with
            | none => ω e
            | some n => if ∀ a ∈ e.1, a ∈ box n then ω e else false
          let present (N : Option ℕ) (A : Set (Fin 6 → ℤ)) :=
            ∀ n, N = some n → A ⊆ (box n : Set (Fin 6 → ℤ))
          let bracket (N : Option ℕ) (b : ℝ≥0)
              (F : (Bond → Bool) → (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            let atRoot (x : Fin 6 → ℤ) :=
              ∫⁻ p, let ω := restrictCfg N p.1
                    let σ := restrictCfg N (late p)
                    let A := cluster σ x
                    (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters σ ∧ B ≠ A ∧ present N B},
                      F ω σ A B) / (A.encard : ℝ≥0∞) ∂joint b
            match N with
            | none => atRoot 0
            | some n => (∑ x ∈ box n, atRoot x) / ((box n).card : ℝ≥0∞)
          let cap (A : Set (Fin 6 → ℤ)) := ENNReal.ofReal
            (M₀ * (1 - Real.exp (-(A.encard : ℝ≥0∞).toReal / M₀)))
          let HH (N : Option ℕ) (b : ℝ≥0) := bracket N b (fun ω _ A B => cap A * cap B * triples ω A B)
          let volTerm (N : Option ℕ) (b : ℝ≥0) := bracket N b (fun ω σ A B =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B ∧ present N C},
              mergeRate L A C * (cap (A ∪ C.1) - cap A) * cap B * triples ω A B)
          let sourceTerm (N : Option ℕ) (b : ℝ≥0) (test : (Bond → Bool) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → Prop) :=
            open Classical in
            6 * bracket N b (fun ω σ A B =>
              ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters σ ∧ C ≠ A ∧ C ≠ B ∧ present N C},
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
            let J := Set.Ici (βy : ℝ)
            let H (N : Option ℕ) (t : ℝ) := (HH N t.toNNReal).toReal
            let S (N : Option ℕ) := sourceTerm N b (fun _ _ _ => True)
            HH none b < ⊤ ∧ volTerm none b < ⊤ ∧ S none < ⊤ ∧
            Tendsto (fun n => HH (some n) b) atTop (𝓝 (HH none b)) ∧
            Tendsto (fun n => volTerm (some n) b) atTop (𝓝 (volTerm none b)) ∧
            Tendsto (fun n => S (some n)) atTop (𝓝 (S none)) ∧
            DifferentiableWithinAt ℝ (H none) J b ∧
            Tendsto (fun n => derivWithin (H (some n)) J b) atTop
              (𝓝 (derivWithin (H none) J b)) ∧
            ((∀ n : ℕ, derivWithin (H (some n)) J b ≤
                2 * (volTerm (some n) b).toReal + (S (some n)).toReal) →
              derivWithin (H none) J b ≤ 2 * (volTerm none b).toReal + (S none).toReal) := by
  exact triple_generator_free_box_limit_of_inputs
    (fun n δ M c₀ K K' hc₀ hc₀1 => stopped_normalized_volume_moments n δ M c₀ K K' hc₀ hc₀1)
    (fun L => box_truncation L)
    (fun L hL β₂ hβ₂ => subcritical_uniform_integrability hL hβ₂) δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
