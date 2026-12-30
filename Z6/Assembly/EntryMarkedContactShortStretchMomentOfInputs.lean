module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.EntryMarkedContactShortStretchMomentS0Half

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

public section

namespace Z6

theorem entry_marked_contact_short_stretch_moment_of_inputs
    (h_pivotal_short_stretch_bound : ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
      ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
      let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
      let E : (Bond → Bool) → (Fin 6 → ℤ) → Prop := fun ω v =>
        let σ := closeAt U ω
        ∃ p : (TreeWitnesses.openGraph σ).Walk u v, p.IsPath ∧
          ∃ e₁ e₂ : Bond, e₁ ∈ pivotalBonds σ u v ∧ e₂ ∈ pivotalBonds σ u v ∧
            p.edges.idxOf e₁.1 < p.edges.idxOf e₂.1 ∧
            m ≤ ({e ∈ pivotalBonds σ u v |
              p.edges.idxOf e₁.1 ≤ p.edges.idxOf e.1 ∧
                p.edges.idxOf e.1 ≤ p.edges.idxOf e₂.1} : Set Bond).ncard ∧
            ∃ w ∈ e₁.1, w ∉ cluster (Function.update σ e₁ false) u ∧
              ((cluster (Function.update (Function.update σ e₁ false) e₂ false) w).encard :
                ℝ≥0∞) ≤ ENNReal.ofReal R
      (∫⁻ ω, ∑' v : clusterOff U ω u,
          (if E ω v then 1 else 0 : ℝ≥0∞) ∂percolationMeasure L β) / susceptibility L β ≤
        ENNReal.ofReal (128 * Real.exp 1 * Real.exp (-((β : ℝ) * a * m / (8 * Real.sqrt R)))) *
          (susceptibility L β / ENNReal.ofReal (a * m)) ^ 2)
    (h_pivotal_volume_moment_bound : ∀ (j : ℕ) (_hj : 1 ≤ j),
      ∃ C : ℝ,
        ∀ (L : ℕ), 1 ≤ L → ∀ (β : ℝ≥0), 0 < β →
        ∀ (U : Finset (Fin 6 → ℤ)) (u : Fin 6 → ℤ), (β : ℝ≥0∞) < criticalIntensity L →
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let z := volumeBiased L β (fun A =>
          ((A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)) ^ (j + 1))
        (∫⁻ ω, ∑' v : clusterOff U ω u,
            ENNReal.ofReal (((β : ℝ) * a * pivotalDist (closeAt U ω) u v) ^ j)
              ∂percolationMeasure L β) ≤
          ENNReal.ofReal (C * zetaReal L β ^ ((j : ℝ) / 2)) * susceptibility L β *
            (1 + z) ^ (1 / 2 : ℝ))
    (h_stopped_scale_window : ∀ (W a : ℝ) (_hW : 0 ≤ W) (_ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_hc₀ : 0 < c₀) (_hc₀1 : c₀ ≤ 1),
      ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
          flowTime L β₀ = entryS0 L →
          ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
            entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
            (let Δ := flowTime L βt - entryS0 L
            let lambda₀ := flowLambda L β₀
            let lambdaT := flowLambda L βt
            lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
            (let θ₀ := (3 + δ) / (21 / 2 - δ)
            θ₀ < 0.287 ∧
            flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
            c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
        (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
          |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
          (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
            flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
            flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
          (∀ βs : ℝ≥0, βs ≤ βt →
            flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
            let d := flowLambda L βt
            let ε := Cw * d * Real.log (1 / d)
            let h := flowTime L βt - flowTime L βs
            flowLambda L βs ≤ 2 * d ∧
            |flowG L βs / flowG L βt - 1| ≤ ε ∧
            |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
            |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
          (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
            flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
          1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
          c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
          (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
          (let Site := Fin 6 → ℤ
          let G := flowG L β
          let χ := chiReal L β
          let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
          let E := rootBracket L β (fun ω A =>
            ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
                (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
          lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
          p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
          (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
          let nχ := flowG L β * chiReal L β / aβ
          nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (r : ℕ) (hr : 1 ≤ r)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let z (k : ℕ) := volumeBiased L β (fun A => Z A ^ (k - 1))
        let ν (j : ℕ)
            (F : (Bond → Bool) → Set (Fin 6 → ℤ) → (Fin (j + 1) → Fin 6 → ℤ) →
              (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun _ C => finLift (fun C : Finset (Fin 6 → ℤ) =>
            (C.card : ℝ≥0∞) * ∫⁻ ω,
              ∑' A : clustersOff C ω,
                ∑' u : Fin (j + 1) → (A : Set (Fin 6 → ℤ)),
                  (∏ i, ENNReal.ofReal (attachWeight L C (u i))) *
                    ∑' w : (A : Set (Fin 6 → ℤ)), F (closeAt C ω) A (fun i => (u i).1) w
              ∂percolationMeasure L β) C) /
            ENNReal.ofReal (G ^ (j + 1) * χ ^ (j + 2))
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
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
        ∀ (j : ℕ), 1 ≤ j → ∀ (i : Fin (j + 1)) (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
          ν j (fun ω _ u w =>
              if E ω (u i) w m R then
                ENNReal.ofReal ((1 + (pivotalDist ω (u i) w : ℝ) / nχ) ^ r) else 0) ≤
            ENNReal.ofReal (C₁ * G⁻¹ * (1 + flowB L β) ^ r *
              (nχ / (m : ℝ)) ^ (1 / 2 : ℝ) *
              Real.exp (-((β : ℝ) * a * (m : ℝ) / (32 * Real.sqrt R)))) *
              (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
              (1 + z (4 * r + 2)) ^ (1 / 8 : ℝ) := by
  exact Z6.entry_marked_contact_short_stretch_moment_of_inputs_s0half h_pivotal_short_stretch_bound h_pivotal_volume_moment_bound h_stopped_scale_window r hr δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
