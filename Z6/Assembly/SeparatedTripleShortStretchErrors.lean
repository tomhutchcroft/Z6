module

public import Mathlib
public import Z6.Defs.Sec5
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.SeparatedTripleShortStretchErrors
public import Z6.Assembly.EntryMarkedContactPivotalMoment
public import Z6.Assembly.EntryMarkedContactShortStretchMoment
public import Z6.Assembly.PairContactInterpolationBounds
public import Z6.Assembly.StoppedNormalizedVolumeMoments
public import Z6.Proofs.PairNormalizedContactMomentOnHistory

/-! # Separated-triple short-stretch errors -/

open MeasureTheory UnitAddTorus Filter
open Classical
open scoped NNReal ENNReal Topology ComplexConjugate

public section

namespace Z6

/-- The error is the sum of the two volume errors and six singleton errors in the normalized
generator. -/
theorem separated_triple_short_stretch_errors (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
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
          d ^ (-ι₀) ≤ RV b / M₀ ∧ (n b)⁻¹ ≤ d ^ 20 := by
  exact separated_triple_short_stretch_errors_of_inputs
    (fun r hr => @entry_marked_contact_pivotal_moment r hr)
    (fun r hr => @entry_marked_contact_short_stretch_moment r hr)
    (fun δ M c₀ K K' hδ hc₀ hc₀₁ => @pair_contact_interpolation_bounds δ M c₀ K K' hδ hc₀ hc₀₁)
    (fun n δ M c₀ K K' hc₀ hc₀1 => @stopped_normalized_volume_moments n δ M c₀ K K' hc₀ hc₀1)
    (fun j hj K₀ hK₀ => @pair_normalized_contact_moment_on_history j hj K₀ hK₀)
    δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
