module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec5
import all Z6.Proofs.TripleGeneratorFreeBoxLimit
import all Z6.Proofs.SeparatedTripleFreeBoxAux

/-! # The separated-triple generator bound in each free box -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
theorem separated_triple_generator_volume_c1 (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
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
        let mV (b : ℝ≥0) := ⌈n b / 100⌉₊
        let RV (b : ℝ≥0) := zetaReal L b * d ^ (2 * ι₀)
        let switch (b : ℝ≥0) := entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)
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
            let J := Set.Ici (βy : ℝ)
            let H (N : Option ℕ) (t : ℝ) := (HH N t.toNNReal).toReal
            let S (N : Option ℕ) := sourceTerm N b (fun _ _ _ => True)
            (∀ n : ℕ, DifferentiableWithinAt ℝ (H (some n)) J b ∧
              HH (some n) b < ⊤ ∧ volTerm (some n) b < ⊤ ∧ S (some n) < ⊤ ∧
              derivWithin (H (some n)) J b ≤ 2 * (volTerm (some n) b).toReal + (S (some n)).toReal) := by
  refine ⟨1, ?_⟩
  intro L _ T _ β _ _ _ d κ ι₀ κM x y M₀ n mV RV switch βy _ _
    law join triples box restrictCfg present bracket cap HH volTerm sourceTerm ν₂ E b hwin J H S k
  have hM : 0 ≤ M₀ := by
    dsimp only [M₀, d, flowLambda, continuumC4, flowS, xiSqReal, zetaReal, chiReal]
    positivity
  have hk : (Auxiliary839.cube k).Nonempty :=
    ⟨0, Finset.mem_Icc.mpr ⟨fun _ => by simp, fun _ => by simp⟩⟩
  have ep : present (some k) = fun B => B ⊆ (Auxiliary839.cube k : Set Auxiliary839.Site) := by
    funext B
    simp [present, box, Auxiliary839.cube]
  have hH (t : ℝ≥0) : HH (some k) t = Auxiliary839.boxAverage L βy t (Auxiliary839.pairR L M₀) (some k) := by
    dsimp only [HH, bracket]
    rw [ep]
    rfl
  have hV : volTerm (some k) b = Auxiliary839.boxAverage L βy b (Auxiliary839.volR L M₀) (some k) := by
    dsimp only [volTerm, bracket]
    rw [ep]
    rfl
  have hS : S (some k) = 6 * Auxiliary839.boxAverage L βy b (Auxiliary839.srcR L M₀) (some k) := by
    dsimp only [S, sourceTerm, bracket]
    rw [ep]
    rfl
  simpa only [H, J, hH, hV, hS, Auxiliary839.boxAverage] using
    Auxiliary887.free_box (Auxiliary839.cube k) hk L M₀ hM βy b hwin.1

end Z6
