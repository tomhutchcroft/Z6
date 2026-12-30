module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
public import Z6.Assembly.EntryMarkedContactShortStretchMomentOfInputs
public import Z6.Proofs.PivotalShortStretchBoundAlt
public import Z6.Assembly.PivotalVolumeMomentBound
public import Z6.Assembly.StoppedScaleWindow

open Classical
open MeasureTheory Filter Set
open MeasureTheory UnitAddTorus
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal ComplexConjugate
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

public section

namespace Z6

/-- The bound of `marked_contact_short_stretch_moment` on the larger range `entryS0 L / 2 ≤ flowTime
L β`, where `EntryHistory` still gives the provisional bounds, `G ≥ 1/2` and the bounds on the
`z_k`. The bound is the same expression: it contains no `λ`. -/
theorem entry_marked_contact_short_stretch_moment (r : ℕ) (hr : 1 ≤ r)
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
    exact entry_marked_contact_short_stretch_moment_of_inputs pivotal_short_stretch_bound
      pivotal_volume_moment_bound stopped_scale_window r hr δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
