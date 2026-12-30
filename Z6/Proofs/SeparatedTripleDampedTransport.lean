module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Foundations.FlowVariables
import Z6.Assembly.SeparatedTripleGeneratorVolume
import Z6.Assembly.SeparatedSourceLargePieces
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Spatial.PivotalPathSwitchingAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleDampedTransportAux
import Z6.Proofs.SeparatedTripleDampedTransportAux2
import Z6.Proofs.SeparatedTripleDampedTransportAux3
import Z6.Proofs.SeparatedTripleDampedTransportAux4
import Z6.Proofs.SeparatedTripleDampedTransportAux5

/-!
# Transport inequality for separated triples

The free-box derivative bound is combined with the generator inequality, damped, and integrated in
the time `s = log χ` against the inverse clock.
-/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

set_option linter.unusedVariables false in
/-- The inverse clock is specified on the integration interval. E is the nonnegative error in the
displayed estimate. -/
theorem separated_triple_damped_transport_of_inputs
    (h_separated_source_near_bridge : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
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
                      (pivotalDist σ (u i) w : ℝ≥0∞) else 0))
    (h_separated_triple_short_stretch_errors : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
      ∃ c : ℝ, 0 < c ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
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
          let mS (b : ℝ≥0) := ⌈n b * d ^ (23/1000 : ℝ)⌉₊
          let RV (b : ℝ≥0) := zetaReal L b * d ^ (2 * ι₀)
          let RS (b : ℝ≥0) := zetaReal L b * d ^ (2 * (23/1000 : ℝ) + 2 * ι₀)
          let switch (b : ℝ≥0) := entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1)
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
          ∀ b : ℝ≥0, b ≤ β → y ≤ chiReal L b →
            let m'' := ⌈(mS b : ℝ)/8⌉₊
            let vol := ν₂ b (fun σ u w => (pivotalDist σ (u 0) w : ℝ≥0∞) *
              ((if E σ (u 0) w (mV b) (RV b) then 1 else 0) + ENNReal.ofReal (Real.exp (-RV b / M₀))))
            let src := ∑ i ∈ ({0,2} : Finset (Fin 3)), ∑ j ∈ ({0,2} : Finset (Fin 3)),
              ν₂ b (fun σ u w => if E σ (u j) w m'' (RS b) then (pivotalDist σ (u i) w : ℝ≥0∞) else 0)
            (2 * vol + 6 * src) / ENNReal.ofReal (n b) ≤ ENNReal.ofReal (d ^ 2) ∧
            c * d ^ (-ι₀) ≤ (b : ℝ) * switch b * mV b / Real.sqrt (RV b) ∧
            c * d ^ (-ι₀) ≤ (b : ℝ) * switch b * mS b / Real.sqrt (RS b) ∧
            d ^ (-ι₀) ≤ RV b / M₀ ∧ (n b)⁻¹ ≤ d ^ 20)
    (h_triple_generator_free_box_limit : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1),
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
                derivWithin (H none) J b ≤ 2 * (volTerm none b).toReal + (S none).toReal))
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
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
        let U (b : ℝ≥0) := ENNReal.ofReal (24 * n b * M₀ /
          (continuumC4 * mS b * zetaReal L b) * (zetaReal L b / RS b) ^ 2 *
          flowLambda L b / flowG L b ^ 3) * pairYZ b * I_J b
        ∀ βy : ℝ≥0, βy ≤ β → chiReal L βy = y →
          let joint (b : ℝ≥0) := (percolationMeasure L βy).prod (percolationMeasure L (b - βy))
          let late (p : (Bond → Bool) × (Bond → Bool)) := fun e => p.1 e || p.2 e
          let triples (ω : Bond → Bool) (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
            ∑' u : Fin 3 → A, ∑' v : Fin 3 → B,
              if Function.Injective (fun i => cluster ω (u i)) ∧
                  Function.Injective (fun i => cluster ω (v i)) then
                ∏ i, ENNReal.ofReal (interaction L ((v i).1 - (u i).1)) else 0
          let count (b : ℝ≥0) (F : (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) :=
            (∫⁻ p, let A := cluster (late p) 0
                   (∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters (late p) ∧ B ≠ A},
                     F p.1 A B) / (A.encard : ℝ≥0∞) ∂joint b) /
              ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
          let cap (a : ℝ) := ENNReal.ofReal (M₀ * (1 - Real.exp (-a / M₀)))
          let h (b : ℝ≥0) := count b (fun ω A B =>
            cap (A.encard : ℝ≥0∞).toReal * cap (B.encard : ℝ≥0∞).toReal * triples ω A B)
          let separated (b : ℝ≥0) := count b (fun ω A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * triples ω A B)
          let total (b : ℝ≥0) := count b (fun _ A B =>
            (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * (mergeRate L A B) ^ 3)
          let ns (b : ℝ≥0) := total b - separated b
          ∀ bAt : ℝ → ℝ≥0,
            (∀ s ∈ Set.Icc (Real.log y) (Real.log x),
              bAt s ∈ Set.Icc βy β ∧ flowTime L (bAt s) = s) →
            ∃ E : ℝ → ℝ≥0∞,
              (∀ s ∈ Set.Icc (Real.log y) (Real.log x), E s ≤ ENNReal.ofReal (d ^ 2)) ∧
              let integrand (s : ℝ) :=
                let b := bAt s
                ENNReal.ofReal (Real.exp (-3 * (Real.log x - s))) *
                  (ENNReal.ofReal (6 * mS b / n b) * ns b + U b + E s)
              (∫⁻ s in Set.Icc (Real.log y) (Real.log x), integrand s) < ⊤ ∧
              h β ≤ ∫⁻ s in Set.Icc (Real.log y) (Real.log x), integrand s := by
  obtain ⟨L1, hNB⟩ := h_separated_source_near_bridge δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨cst, -, L2, hSS⟩ := h_separated_triple_short_stretch_errors δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨L3, hFB⟩ := h_triple_generator_free_box_limit δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨L4, hGV⟩ := separated_triple_generator_volume δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨L5, hLP⟩ := separated_source_large_pieces δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨L6, hIV⟩ := separated_triple_contact_initial_value δ M c₀ K K' hδ hc₀ hc₀₁
  obtain ⟨L7, hW⟩ := Auxiliary427.window (δ := δ) (M := M) (K := K) (K' := K') hc₀ hc₀₁
  refine ⟨max (max (max L1 L2) (max L3 L4)) (max (max L5 L6) L7), ?_⟩
  intro L hL T hT β hβ hs ht d κ ι₀ κM x y M₀ n mS RS I_J pairYZ U βy hβy hy
    joint late triples count cap h separated total ns bAt hbAt
  obtain ⟨hL1, hWL⟩ := hW L (by omega)
  obtain ⟨hy0, -, hlam, hmono, hd0, hd44⟩ := hWL T hT β βy hβ hs ht hy
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hcrit (t : ℝ) (htβ : t ≤ β) : ENNReal.ofReal t < criticalIntensity L :=
    (ENNReal.ofReal_le_ofReal htβ).trans_lt hβ'
  have hbcrit (b : ℝ≥0) (hb : b ≤ β) : (b : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.2 hb).trans_lt hβ
  have hχmono (b : ℝ≥0) (hb : b ≤ β) {c : ℝ≥0} (hcb : c ≤ b) : chiReal L c ≤ chiReal L b := by
    simp only [chiReal_coe]
    exact ENNReal.toReal_mono (susceptibility_lt_top (hbcrit b hb)).ne (susceptibility_mono L hcb)
  have hyb (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) : y ≤ chiReal L b := hy ▸ hχmono b hb.2 hb.1
  have hlogy : flowTime L βy = Real.log y := by rw [flowTime, hy]
  have hlogx : flowTime L β = Real.log x := rfl
  have hφmono : StrictMonoOn (flowTime L) (Set.Icc (βy : ℝ) β) :=
    Auxiliary427.strictMonoOn_flowTime hmono fun t ht => chiReal_pos (hcrit t ht.2)
  have hbAt' : ∀ s ∈ Set.Icc (flowTime L βy) (flowTime L β),
      ((bAt s : ℝ) ∈ Set.Icc (βy : ℝ) β ∧ flowTime L (bAt s) = s) := by
    intro s hs'
    rw [hlogy, hlogx] at hs'
    obtain ⟨h1, h2⟩ := hbAt s hs'
    exact ⟨⟨NNReal.coe_le_coe.2 h1.1, NNReal.coe_le_coe.2 h1.2⟩, h2⟩
  -- The error term.
  let ν₂ (b : ℝ≥0) (F : (Bond → Bool) → (Fin 3 → Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) :=
    rootBracket L b (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
      (C.card : ℝ≥0∞) * ∫⁻ ω, ∑' A : clustersOff C ω,
        ∑' u : Fin 3 → (A : Set (Fin 6 → ℤ)), (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
          ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) (fun i => (u i).1) w
        ∂percolationMeasure L b) C) / ENNReal.ofReal (flowG L b ^ 3 * chiReal L b ^ 4)
  let Ev (ω : Bond → Bool) (u v : Fin 6 → ℤ) (m : ℕ) (R : ℝ) : Prop :=
    ∃ p : (TreeWitnesses.openGraph ω).Walk u v, p.IsPath ∧
      ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds ω u v ∧ e₂ ∈ pivotalBonds ω u v ∧
        p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
        m ≤ ({e ∈ pivotalBonds ω u v |
          p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
            p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
        ∃ w ∈ e₁.1, w ∉ cluster (Function.update ω e₁ false) u ∧
          ((cluster (Function.update (Function.update ω e₁ false) e₂ false) w).encard :
            ℝ≥0∞) ≤ ENNReal.ofReal R
  let mV (b : ℝ≥0) := ⌈n b / 100⌉₊
  let RV (b : ℝ≥0) := zetaReal L b * d ^ (2 * ι₀)
  let vol (b : ℝ≥0) := ν₂ b (fun σ u w => (pivotalDist σ (u 0) w : ℝ≥0∞) *
    ((if Ev σ (u 0) w (mV b) (RV b) then 1 else 0) + ENNReal.ofReal (Real.exp (-RV b / M₀))))
  let src (b : ℝ≥0) := ∑ i ∈ ({0,2} : Finset (Fin 3)), ∑ j ∈ ({0,2} : Finset (Fin 3)),
    ν₂ b (fun σ u w => if Ev σ (u j) w ⌈(mS b : ℝ)/8⌉₊ (RS b) then
      (pivotalDist σ (u i) w : ℝ≥0∞) else 0)
  let Eb (b : ℝ≥0) : ℝ≥0∞ := (2 * vol b + 6 * src b) / ENNReal.ofReal (n b)
  have hSSb (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) :=
    hSS L (by omega) T hT β hβ hs ht b hb.2 (hyb b hb)
  have hEb (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) : Eb b ≤ ENNReal.ofReal (d ^ 2) := (hSSb b hb).1
  have hninv (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) : (n b)⁻¹ ≤ d ^ 20 :=
    (hSSb b hb).2.2.2.2
  refine ⟨fun s => Eb (bAt s), fun s hs' => hEb (bAt s) (hbAt s hs').1, ?_⟩
  intro integrand
  -- Finiteness.
  have hfin : (∫⁻ s in Set.Icc (Real.log y) (Real.log x), integrand s) < ⊤ := by
    have hab0 : (βy : ℝ) ≤ β := hβy
    have hcw := Auxiliary427.continuousOn_window hL1 hy0 hβ'
    obtain ⟨Gm, hGm0, hGm⟩ := Auxiliary427.exists_pos_le_on_Icc hab0 hcw.2.1
      (fun t ht => Auxiliary427.flowG_pos_real hL1 (hy0.trans_le ht.1).le (hcrit t ht.2))
    obtain ⟨Xm, hXm⟩ := Auxiliary427.exists_le_on_Icc hcw.2.2.2
    have hypos : 0 < y := hy ▸ chiReal_pos (hcrit βy hβy)
    have hd1 : d ≤ 1 := hd44.trans (by norm_num)
    have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
    have hM₀ : 0 < M₀ := mul_pos (zero_lt_one.trans_le (one_le_zetaReal (hcrit β le_rfl)))
      (Real.rpow_pos_of_pos hd0 _)
    let e : ℝ := 2 * (23/1000 : ℝ) + 2 * ι₀
    let KU : ℝ := 24 * M₀ / continuumC4 * (d ^ (23/1000 : ℝ))⁻¹ * 1 * ((d ^ e)⁻¹) ^ 2 *
      (2 * d) * (Gm ^ 3)⁻¹
    let NS : ℝ≥0∞ := volumeMoment L β 3 * susceptibility L β / ENNReal.ofReal (Gm ^ 3 * y ^ 4)
    let PB : ℝ≥0∞ := volumeMoment L β 2 * volumeMoment L β 2 *
      (ENNReal.ofReal ((Gm * y)⁻¹) * ENNReal.ofReal 1) * ENNReal.ofReal ((Gm * y ^ 2)⁻¹)
    let C : ℝ≥0∞ := ENNReal.ofReal 12 * NS + ENNReal.ofReal KU * PB * ENNReal.ofReal (Xm ^ 3) +
      ENNReal.ofReal (d ^ 2)
    have hbf (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) : 0 < (b : ℝ) ∧
        ENNReal.ofReal (b : ℝ) < criticalIntensity L ∧ (b : ℝ) ∈ Set.Icc (βy : ℝ) β :=
      ⟨hy0.trans_le hb.1, hcrit b hb.2, NNReal.coe_le_coe.2 hb.1, NNReal.coe_le_coe.2 hb.2⟩
    have hnpos (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) : 0 < n b := by
      obtain ⟨hb0, hbc, -⟩ := hbf b hb
      have hG : 0 < flowG L b := Auxiliary427.flowG_pos_real hL1 hb0.le hbc
      have hχ : 0 < chiReal L b := chiReal_pos hbc
      have hJ : 0 < entryJ L := entryJ_pos hL1
      have : 1 < Real.exp ((b : ℝ) * entryJ L) := Real.one_lt_exp_iff.2 (mul_pos hb0 hJ)
      exact div_pos (mul_pos hG hχ) (div_pos hJ (by linarith))
    have hNS (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) : ns b ≤ NS := by
      obtain ⟨hb0, hbc, hbm⟩ := hbf b hb
      have hG := hGm b hbm
      have hχ := hyb b hb
      have hG0 : 0 < flowG L b := hGm0.trans_le hG
      refine tsub_le_self.trans (ENNReal.div_le_div (Auxiliary427.total_num_le hL1 hb.1 hb.2 hβ)
        (ENNReal.ofReal_le_ofReal ?_))
      gcongr
    have hm6 (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) :
        ENNReal.ofReal (6 * mS b / n b) ≤ ENNReal.ofReal 12 := by
      refine ENNReal.ofReal_le_ofReal ?_
      have hn := hnpos b hb
      have hn1 : 1 ≤ n b := (inv_le_one₀ hn).1 ((hninv b hb).trans (pow_le_one₀ hd0.le hd1))
      have hmS : (mS b : ℝ) ≤ n b * d ^ (23/1000 : ℝ) + 1 :=
        (Nat.ceil_lt_add_one (mul_nonneg hn.le (Real.rpow_nonneg hd0.le _))).le
      have hdr : d ^ (23/1000 : ℝ) ≤ 1 := Real.rpow_le_one hd0.le hd1 (by norm_num)
      rw [div_le_iff₀ hn]
      nlinarith [mul_le_mul_of_nonneg_left hdr hn.le]
    have hU (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) :
        U b ≤ ENNReal.ofReal KU * PB * ENNReal.ofReal (Xm ^ 3) := by
      obtain ⟨hb0, hbc, hbm⟩ := hbf b hb
      have hbc' := hbcrit b hb.2
      have hn := hnpos b hb
      have hG : 0 < flowG L b := Auxiliary427.flowG_pos_real hL1 hb0.le hbc
      have hGb := hGm b hbm
      have hχ : 0 < chiReal L b := chiReal_pos hbc
      have hχb := hyb b hb
      have hζ1 : 1 ≤ zetaReal L b := one_le_zetaReal hbc
      have hζ : 0 < zetaReal L b := zero_lt_one.trans_le hζ1
      have hξ := Auxiliary427.xiSqReal_pos hL1 hb0 hbc
      have hde : 0 < d ^ e := Real.rpow_pos_of_pos hd0 _
      have hd23 : 0 < d ^ (23/1000 : ℝ) := Real.rpow_pos_of_pos hd0 _
      have hmS : n b * d ^ (23/1000 : ℝ) ≤ mS b := Nat.le_ceil _
      have hmS0 : 0 < (mS b : ℝ) := (mul_pos hn hd23).trans_le hmS
      have hlb := hlam b hb.1 hb.2
      have hl0 := flowLambda_pos hL1 hb0 hbc
      have hRS : RS b = zetaReal L b * d ^ e := rfl
      have hcoef : 24 * n b * M₀ / (continuumC4 * mS b * zetaReal L b) *
          (zetaReal L b / RS b) ^ 2 * flowLambda L b / flowG L b ^ 3 ≤ KU := by
        have heq : 24 * n b * M₀ / (continuumC4 * mS b * zetaReal L b) *
            (zetaReal L b / RS b) ^ 2 * flowLambda L b / flowG L b ^ 3 =
            24 * M₀ / continuumC4 * (n b / mS b) * (zetaReal L b)⁻¹ * ((d ^ e)⁻¹) ^ 2 *
              flowLambda L b * (flowG L b ^ 3)⁻¹ := by
          rw [hRS]
          field_simp
        have hnm : n b / mS b ≤ (d ^ (23/1000 : ℝ))⁻¹ := by
          rw [div_le_iff₀ hmS0, inv_mul_eq_div, le_div_iff₀ hd23]
          linarith
        rw [heq]
        have hζi : (zetaReal L b)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hζ1
        have hGi : (flowG L b ^ 3)⁻¹ ≤ (Gm ^ 3)⁻¹ := by gcongr
        show _ ≤ 24 * M₀ / continuumC4 * (d ^ (23/1000 : ℝ))⁻¹ * 1 * ((d ^ e)⁻¹) ^ 2 *
          (2 * d) * (Gm ^ 3)⁻¹
        gcongr
      have hpair := Auxiliary427.pair_le hL1 hbc' (ENNReal.ofReal (flowG L b * chiReal L b))
        (ENNReal.ofReal (zetaReal L b))
      have hP : pairYZ b ≤ PB := by
        refine (ENNReal.div_le_div_right hpair _).trans ?_
        rw [div_eq_mul_inv, ← ENNReal.ofReal_inv_of_pos (by positivity),
          ← ENNReal.ofReal_inv_of_pos hζ, ← ENNReal.ofReal_inv_of_pos (by positivity)]
        have h2 := Auxiliary427.volumeMoment_mono L hb.2 2
        show _ ≤ volumeMoment L β 2 * volumeMoment L β 2 *
          (ENNReal.ofReal ((Gm * y)⁻¹) * ENNReal.ofReal 1) * ENNReal.ofReal ((Gm * y ^ 2)⁻¹)
        gcongr
        · exact (inv_le_one_of_one_le₀ hζ1)
      have hI : I_J b ≤ ENNReal.ofReal (Xm ^ 3) := by
        refine (Auxiliary427.freq_le hL1 hbc').trans (ENNReal.ofReal_le_ofReal ?_)
        rw [corrLength, show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt hξ.le]
        exact pow_le_pow_left₀ hξ.le (hXm b hbm) 3
      show ENNReal.ofReal (24 * n b * M₀ / (continuumC4 * mS b * zetaReal L b) *
          (zetaReal L b / RS b) ^ 2 * flowLambda L b / flowG L b ^ 3) * pairYZ b * I_J b ≤ _
      gcongr
    have hC : C < ⊤ := by
      have hNSfin : NS < ⊤ := ENNReal.div_lt_top
        (ENNReal.mul_lt_top (volumeMoment_lt_top hβ 3) (susceptibility_lt_top hβ)).ne
        (ENNReal.ofReal_pos.2 (by positivity)).ne'
      have hPBfin : PB < ⊤ := ENNReal.mul_lt_top (ENNReal.mul_lt_top (ENNReal.mul_lt_top
        (volumeMoment_lt_top hβ 2) (volumeMoment_lt_top hβ 2))
        (ENNReal.mul_lt_top ENNReal.ofReal_lt_top ENNReal.ofReal_lt_top)) ENNReal.ofReal_lt_top
      exact ENNReal.add_lt_top.2 ⟨ENNReal.add_lt_top.2
        ⟨ENNReal.mul_lt_top ENNReal.ofReal_lt_top hNSfin,
          ENNReal.mul_lt_top (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hPBfin)
            ENNReal.ofReal_lt_top⟩, ENNReal.ofReal_lt_top⟩
    have hbound : ∀ s ∈ Set.Icc (Real.log y) (Real.log x), integrand s ≤ C := by
      intro s hs'
      have hb := (hbAt s hs').1
      show ENNReal.ofReal (Real.exp (-3 * (Real.log x - s))) *
          (ENNReal.ofReal (6 * mS (bAt s) / n (bAt s)) * ns (bAt s) + U (bAt s) +
            Eb (bAt s)) ≤ C
      have hexp : ENNReal.ofReal (Real.exp (-3 * (Real.log x - s))) ≤ 1 :=
        ENNReal.ofReal_le_one.2 (Real.exp_le_one_iff.2 (by linarith [hs'.2]))
      calc _ ≤ 1 * (ENNReal.ofReal (6 * mS (bAt s) / n (bAt s)) * ns (bAt s) + U (bAt s) +
            Eb (bAt s)) := by gcongr
        _ ≤ C := by
          rw [one_mul]
          exact add_le_add (add_le_add (mul_le_mul' (hm6 _ hb) (hNS _ hb)) (hU _ hb)) (hEb _ hb)
    calc _ ≤ ∫⁻ _ in Set.Icc (Real.log y) (Real.log x), C :=
          setLIntegral_mono' measurableSet_Icc hbound
      _ = C * volume (Set.Icc (Real.log y) (Real.log x)) := setLIntegral_const _ _
      _ < ⊤ := ENNReal.mul_lt_top hC (by rw [Real.volume_Icc]; exact ENNReal.ofReal_lt_top)
  refine ⟨hfin, ?_⟩
  -- The transported count.
  let S0 : ℕ → Set (Fin 6 → ℤ) := fun k =>
    ((Finset.Icc (fun _ : Fin 6 => -(k : ℤ)) (fun _ => (k : ℤ)) : Finset (Fin 6 → ℤ)) :
      Set (Fin 6 → ℤ))
  let Fh : (Bond → Bool) → (Bond → Bool) → Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞ :=
    fun ω _ A B => Auxiliary427.capM M₀ A * Auxiliary427.capM M₀ B * Auxiliary427.trip L ω A B
  let HH0 (b : ℝ≥0) : ℝ≥0∞ := Auxiliary427.brk L βy b Fh
  let Nb (b : ℝ≥0) : ℝ := flowG L b ^ 3 * chiReal L b ^ 4
  have hhHH (b : ℝ≥0) : h b = HH0 b / ENNReal.ofReal (Nb b) := rfl
  let Hn (t : ℝ) : ℝ := (HH0 t.toNNReal).toReal
  have hIVb := hIV L (by omega) T hT β hβ hs ht βy hβy hy
  have hHH0y : HH0 βy = 0 := by
    have h0 : h βy = 0 := hIVb.2.1
    have hG : 0 < flowG L βy := Auxiliary243.flowG_pos hL1 (hbcrit βy hβy)
    have hχ : 0 < chiReal L βy := chiReal_pos (hcrit βy hβy)
    rw [hhHH] at h0
    rcases ENNReal.div_eq_zero_iff.1 h0 with h0 | h0
    · exact h0
    · exact absurd h0 ENNReal.ofReal_ne_top
  -- The free-box facts at one intensity, in the bracket forms of the auxiliary files.
  have hFBb (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) :=
    hFB L (by omega) T hT β hβ hs ht βy hβy hy b hb
  have hGVb (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) :=
    hGV L (by omega) T hT β hβ hs ht βy hβy hy b hb
  have hHHfin (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) : HH0 b < ⊤ := by
    have h1 : Auxiliary427.brkP L βy b S0 Fh < ⊤ := (hFBb b hb).1
    rwa [Auxiliary427.brkP_eq] at h1
  have hdiff (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) :
      DifferentiableWithinAt ℝ Hn (Set.Ici (βy : ℝ)) b := by
    have h1 : DifferentiableWithinAt ℝ (fun t : ℝ => (Auxiliary427.brkP L βy t.toNNReal S0 Fh).toReal)
        (Set.Ici (βy : ℝ)) b := (hFBb b hb).2.2.2.2.2.2.1
    simpa only [Auxiliary427.brkP_eq] using h1
  have hNBb (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) :=
    hNB L (by omega) T hT β hβ hs ht βy hβy hy b hb
  have hLPb (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) :=
    hLP L (by omega) T hT β hβ hs ht βy hβy hy b hb
  have hPB := hT.1
  have hyhalf : entryS0 L / 2 ≤ flowTime L βy :=
    ((hW L (by omega)).2 T hT β βy hβ hs ht hy).2.1
  -- The pointwise damped step at one intensity of the window.
  have key (b : ℝ≥0) (hb : b ∈ Set.Icc βy β) :
      ENNReal.ofReal ((derivWithin Hn (Set.Ici (βy : ℝ)) b -
          (HH0 b).toReal * (flowG L b * chiReal L b) * (3 * gRate L b + 1)) *
          chiReal L b ^ 3 / Nb b) ≤
        ENNReal.ofReal (flowG L b * chiReal L b) * (ENNReal.ofReal (chiReal L b ^ 3) *
          (ENNReal.ofReal (6 * mS b / n b) * ns b + U b + Eb b)) := by
    have hb0 : 0 < (b : ℝ) := hy0.trans_le hb.1
    have hbc : ENNReal.ofReal (b : ℝ) < criticalIntensity L := hcrit b hb.2
    have hG : 0 < flowG L b := Auxiliary427.flowG_pos_real hL1 hb0.le hbc
    have hχ : 0 < chiReal L b := chiReal_pos hbc
    have hJ : 0 < entryJ L := entryJ_pos hL1
    have hsw : 0 < entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1) := by
      have : 1 < Real.exp ((b : ℝ) * entryJ L) := Real.one_lt_exp_iff.2 (mul_pos hb0 hJ)
      exact div_pos hJ (by linarith)
    have hn : 0 < n b := div_pos (mul_pos hG hχ) hsw
    have hN : 0 < Nb b := by positivity
    have hζ : 0 < zetaReal L b := zero_lt_one.trans_le (one_le_zetaReal hbc)
    have hξ := Auxiliary427.xiSqReal_pos hL1 hb0 hbc
    have hC4 : 0 < continuumC4 := by unfold continuumC4; positivity
    have hmS : 0 < (mS b : ℝ) := Nat.cast_pos.2 (Nat.ceil_pos.2
      (mul_pos hn (Real.rpow_pos_of_pos hd0 _)))
    have hRS : 0 < RS b := mul_pos hζ (Real.rpow_pos_of_pos hd0 _)
    have hM₀ : 0 < M₀ := mul_pos (zero_lt_one.trans_le (one_le_zetaReal (hcrit β le_rfl)))
      (Real.rpow_pos_of_pos hd0 _)
    -- The source split.
    let sc (σ : Bond → Bool) (u s : Fin 6 → ℤ) : Prop :=
      ∃ e ∈ pivotalBonds σ u s,
        let side (g : Bond) := cluster (Function.update σ g false) u
        let rank := ({g ∈ pivotalBonds σ u s | side g ⊆ side e} : Set Bond).ncard
        mS b ≤ 3 * rank ∧ 3 * rank ≤ 2 * mS b ∧
        ((side e).encard : ℝ≥0∞) ⊓
          ((cluster (Function.update σ e false) s).encard : ℝ≥0∞) ≤ ENNReal.ofReal (RS b)
    have hsplit : 6 * Auxiliary427.brkP L βy b S0 (Auxiliary427.srcFP L M₀ S0 (fun _ _ _ => True)) ≤
        6 * Auxiliary427.brk L βy b (Auxiliary427.srcF L M₀ (fun σ u s => pivotalDist σ u s < mS b)) +
        6 * Auxiliary427.brk L βy b (Auxiliary427.srcF L M₀ (fun σ u s => mS b ≤ pivotalDist σ u s ∧ sc σ u s)) +
        6 * Auxiliary427.brk L βy b (Auxiliary427.srcF L M₀
          (fun σ u s => mS b ≤ pivotalDist σ u s ∧ ¬ sc σ u s)) := by
      rw [Auxiliary427.brkP_eq, Auxiliary427.srcFP_eq, ← mul_add, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ bot_le
      have hcov : ∀ (σ : Bond → Bool) (x s : Fin 6 → ℤ), pivotalDist σ x s < mS b ∨
          (mS b ≤ pivotalDist σ x s ∧ sc σ x s) ∨
          (mS b ≤ pivotalDist σ x s ∧ ¬ sc σ x s) := by
        intro σ x s
        by_cases h1 : pivotalDist σ x s < mS b
        · exact Or.inl h1
        · by_cases h2 : sc σ x s
          · exact Or.inr (Or.inl ⟨not_lt.1 h1, h2⟩)
          · exact Or.inr (Or.inr ⟨not_lt.1 h1, h2⟩)
      have hm1 : ∀ x s : Fin 6 → ℤ,
          MeasurableSet {σ : Bond → Bool | pivotalDist σ x s < mS b} := fun x s =>
        (Auxiliary107.pivotalDist_measurable x s) (MeasurableSet.of_discrete (s := Set.Iio (mS b)))
      have hm2 : ∀ x s : Fin 6 → ℤ,
          MeasurableSet {σ : Bond → Bool | mS b ≤ pivotalDist σ x s ∧ sc σ x s} := fun x s =>
        ((Auxiliary107.pivotalDist_measurable x s) (MeasurableSet.of_discrete (s := Set.Ici (mS b)))).inter
          (Auxiliary427.measurableSet_smallCut (mS b) (RS b) x s)
      exact Auxiliary427.lintegral_le_three (Auxiliary427.brkInt_src_le L M₀ hcov)
        (Auxiliary427.aemeasurable_brkInt_src hb.1 (hbcrit b hb.2) M₀ _ hm1)
        (Auxiliary427.aemeasurable_brkInt_src hb.1 (hbcrit b hb.2) M₀ _ hm2)
    -- The free-box derivative bound, the volume term and the near-bridge parts.
    have hd1 := (hFBb b hb).2.2.2.2.2.2.2.2 (fun k => ((hGVb b hb).1 k).2.2.2.2)
    have hvol := (hGVb b hb).2
    have hnb := hNBb b hb
    have hlp : _ ≤ ENNReal.ofReal (24 * M₀ / (entryJ L / (Real.exp ((b : ℝ) * entryJ L) - 1) *
        mS b * RS b ^ 2 * corrLength L b ^ 6) *
        (flowG L b ^ 2 * chiReal L b ^ 3 * zetaReal L b)) *
        (volumeMoment L b 2) ^ 2 * I_J b * pairYZ b := hLPb b hb
    have hS₃ := hlp.trans (le_of_eq (Auxiliary427.large_eq (Auxiliary427.volumeMoment_two_eq_ofReal (hbcrit b hb.2))
      (by positivity) (by positivity) (by positivity)
      (Auxiliary427.large_piece_coeff hG hχ hζ hξ hsw hmS hRS hC4)))
    -- The excess.
    have hNt : ENNReal.ofReal (Nb b) ≠ ⊤ := ENNReal.ofReal_ne_top
    have hN0 : ENNReal.ofReal (Nb b) ≠ 0 := (ENNReal.ofReal_pos.2 hN).ne'
    have htot : total b < ⊤ := (hIVb.2.2 b hb).2.2
    have hexc := Auxiliary427.excess_le (L := L) (βy := βy) (b := b) hN0 hNt
      (Auxiliary427.lt_top_of_div_lt_top hNt htot hN0)
    -- The damping.
    have hg := (hPB.2.2.2 b hb0.le hbc
      (hyhalf.trans (Auxiliary269.time_mono hb.1 (susceptibility_lt_top (hbcrit b hb.2)).ne))
      ((Auxiliary269.time_mono hb.2 (susceptibility_lt_top hβ).ne).trans ht)).1
    have hdamp := Auxiliary427.damping hn hd0 hd44 (hninv b hb) hPB.2.1 (hlam b hb.1 hb.2)
      (flowLambda_pos hL1 hb0 hbc) hg
    exact Auxiliary427.pointwise_step' (H'₀ := _) hn (mul_pos hG hχ) hN hχ (Nat.cast_nonneg _)
      (Nat.cast_nonneg _) (div_div_cancel₀ (mul_pos hG hχ).ne').symm (hHHfin b hb) (hFBb b hb).2.1 (hFBb b hb).2.2.1
      (by
        show derivWithin (fun t : ℝ => (Auxiliary427.brkP L βy t.toNNReal S0 Fh).toReal)
          (Set.Ici (βy : ℝ)) b = _
        simp only [Auxiliary427.brkP_eq]
        rfl)
      hd1 hvol (Auxiliary427.brkP_eq L βy b S0 Fh) rfl (by ring) hsplit hnb.1 rfl hnb.2 (by ring) hS₃
      hexc hdamp
  -- The damped integration in the time `s = log χ`.
  have hab : (βy : ℝ) ≤ β := hβy
  have hexp3 (t : ℝ) (hc : ENNReal.ofReal t < criticalIntensity L) :
      Real.exp (3 * flowTime L t) = chiReal L t ^ 3 := by
    rw [show (3 : ℝ) * flowTime L t = ((3 : ℕ) : ℝ) * flowTime L t by norm_num,
      Real.exp_nat_mul, exp_flowTime hc]
  let k : ℝ → ℝ := fun t => Hn t / (flowG L t ^ 3 * chiReal L t)
  let k' : ℝ → ℝ := fun t => (derivWithin Hn (Set.Ici (βy : ℝ)) t -
    (HH0 t.toNNReal).toReal * (flowG L t * chiReal L t) * (3 * gRate L t + 1)) *
      chiReal L t ^ 3 / (flowG L t ^ 3 * chiReal L t ^ 4)
  let R : ℝ → ℝ≥0∞ := fun s =>
    ENNReal.ofReal (6 * mS (bAt s) / n (bAt s)) * ns (bAt s) + U (bAt s) + Eb (bAt s)
  have hmem (t : ℝ) (ht : t ∈ Set.Icc (βy : ℝ) β) : t.toNNReal ∈ Set.Icc βy β := by
    have ht0 : 0 ≤ t := (NNReal.coe_nonneg βy).trans ht.1
    refine ⟨?_, ?_⟩
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0]
      exact ht.1
    · rw [← NNReal.coe_le_coe, Real.coe_toNNReal t ht0]
      exact ht.2
  have key' (t : ℝ) (ht : t ∈ Set.Icc (βy : ℝ) β) :
      ENNReal.ofReal (k' t) ≤ ENNReal.ofReal (flowG L t * chiReal L t) *
        (ENNReal.ofReal (chiReal L t ^ 3) * (ENNReal.ofReal (6 * mS t.toNNReal / n t.toNNReal) *
          ns t.toNNReal + U t.toNNReal + Eb t.toNNReal)) := by
    obtain ⟨b, rfl⟩ : ∃ b : ℝ≥0, (b : ℝ) = t :=
      ⟨t.toNNReal, Real.coe_toNNReal t ((NNReal.coe_nonneg βy).trans ht.1)⟩
    show ENNReal.ofReal ((derivWithin Hn (Set.Ici (βy : ℝ)) b -
      (HH0 (b : ℝ).toNNReal).toReal * (flowG L b * chiReal L b) * (3 * gRate L b + 1)) *
        chiReal L b ^ 3 / (flowG L b ^ 3 * chiReal L b ^ 4)) ≤ _
    rw [Real.toNNReal_coe]
    exact key b ⟨NNReal.coe_le_coe.1 ht.1, NNReal.coe_le_coe.1 ht.2⟩
  have hk : ContinuousOn k (Set.Icc (βy : ℝ) β) := by
    intro t ht
    have ht0 : 0 < t := hy0.trans_le ht.1
    have hd := hdiff t.toNNReal (hmem t ht)
    rw [Real.coe_toNNReal t ht0.le] at hd
    have hG := (Auxiliary427.hasDerivAt_flowG hL1 ht0 (hcrit t ht.2)).differentiableAt
    have hχ := (Auxiliary427.hasDerivAt_chiReal hL1 ht0 (hcrit t ht.2)).differentiableAt
    have hden : flowG L t ^ 3 * chiReal L t ≠ 0 := by
      have := Auxiliary427.flowG_pos_real hL1 ht0.le (hcrit t ht.2)
      have := chiReal_pos (hcrit t ht.2)
      positivity
    exact ((hd.div ((hG.pow 3).mul hχ).differentiableWithinAt hden).continuousWithinAt).mono
      Set.Icc_subset_Ici_self
  have hk' : ∀ t ∈ Set.Ico (βy : ℝ) β, HasDerivWithinAt k (k' t) (Set.Ici t) t := by
    intro t ht
    have ht0 : 0 < t := hy0.trans_le ht.1
    have hd := hdiff t.toNNReal (hmem t (Set.Ico_subset_Icc_self ht))
    rw [Real.coe_toNNReal t ht0.le] at hd
    exact Auxiliary427.hasDerivWithinAt_normalized hL1 ht0 (hcrit t ht.2.le)
      (hd.hasDerivWithinAt.mono (Set.Ici_subset_Ici.2 ht.1))
  have hka : k βy ≤ 0 := by
    show (HH0 (βy : ℝ).toNNReal).toReal / (flowG L βy ^ 3 * chiReal L βy) ≤ 0
    rw [Real.toNNReal_coe, hHH0y, ENNReal.toReal_zero, zero_div]
  have hφ : ∀ t ∈ Set.Icc (βy : ℝ) β,
      HasDerivWithinAt (flowTime L) (flowG L t * chiReal L t) (Set.Icc (βy : ℝ) β) t :=
    fun t ht => (Auxiliary427.hasDerivAt_flowTime hL1 (hy0.trans_le ht.1) (hcrit t ht.2)).hasDerivWithinAt
  have hφ' : ∀ t ∈ Set.Icc (βy : ℝ) β, 0 ≤ flowG L t * chiReal L t := fun t ht =>
    (mul_pos (Auxiliary427.flowG_pos_real hL1 (hy0.trans_le ht.1).le (hcrit t ht.2))
      (chiReal_pos (hcrit t ht.2))).le
  have himg : flowTime L '' Set.Icc (βy : ℝ) β = Set.Icc (flowTime L βy) (flowTime L β) :=
    ContinuousOn.image_Icc_of_monotoneOn hab (fun t ht => (Auxiliary427.hasDerivAt_flowTime hL1
      (hy0.trans_le ht.1) (hcrit t ht.2)).continuousAt.continuousWithinAt) hφmono.monotoneOn
  have hle : ∀ t ∈ Set.Ico (βy : ℝ) β, ENNReal.ofReal (k' t) ≤
      ENNReal.ofReal (flowG L t * chiReal L t) *
        (ENNReal.ofReal (Real.exp (3 * flowTime L t)) * R (flowTime L t)) := by
    intro t ht
    have ht0 : 0 < t := hy0.trans_le ht.1
    have hbt : bAt (flowTime L t) = t.toNNReal := by
      apply NNReal.coe_injective
      rw [Auxiliary427.bAt_flowTime hφmono hbAt' (Set.Ico_subset_Icc_self ht),
        Real.coe_toNNReal t ht0.le]
    show _ ≤ _ * (_ * (ENNReal.ofReal (6 * mS (bAt (flowTime L t)) / n (bAt (flowTime L t))) *
      ns (bAt (flowTime L t)) + U (bAt (flowTime L t)) + Eb (bAt (flowTime L t))))
    rw [hbt, hexp3 t (hcrit t ht.2.le)]
    exact key' t (Set.Ico_subset_Icc_self ht)
  have hkb : ENNReal.ofReal (Real.exp (3 * flowTime L β)) * h β ≤ ENNReal.ofReal (k β) := by
    have hβm : β ∈ Set.Icc βy β := ⟨hβy, le_rfl⟩
    have hG := Auxiliary427.flowG_pos_real hL1 β.coe_nonneg hβ'
    have hχ := chiReal_pos hβ'
    obtain ⟨r, hr0, hr⟩ : ∃ r : ℝ, 0 ≤ r ∧ HH0 β = ENNReal.ofReal r :=
      ⟨_, ENNReal.toReal_nonneg, (ENNReal.ofReal_toReal (hHHfin β hβm).ne).symm⟩
    show _ ≤ ENNReal.ofReal ((HH0 (β : ℝ).toNNReal).toReal / (flowG L β ^ 3 * chiReal L β))
    rw [Real.toNNReal_coe, hhHH, hexp3 β hβ', hr, ENNReal.toReal_ofReal hr0,
      ← ENNReal.ofReal_div_of_pos (by positivity : 0 < Nb β),
      ← ENNReal.ofReal_mul (by positivity)]
    refine le_of_eq (congrArg ENNReal.ofReal ?_)
    show chiReal L β ^ 3 * (r / (flowG L β ^ 3 * chiReal L β ^ 4)) = _
    field_simp
  have hfin' : (∫⁻ s in Set.Icc (flowTime L βy) (flowTime L β),
      ENNReal.ofReal (Real.exp (-3 * (flowTime L β - s))) * R s) < ⊤ := by
    rw [hlogy, hlogx]
    exact hfin
  have hmain := Auxiliary427.le_damped_lintegral hab hk hk' hka hφ hφ' hφmono.injOn himg hle hkb hfin'
  rw [hlogy, hlogx] at hmain
  exact hmain

end Z6
