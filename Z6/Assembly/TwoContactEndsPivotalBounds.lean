module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.TwoContactEndsPivotalBounds
public import Z6.Proofs.MarkedContactPivotalMomentAlt
public import Z6.Proofs.MarkedContactShortStretchMomentAlt
public import Z6.Combinatorics.PivotalOrder

/-! # Assembly of the two-contact-end pivotal bounds -/

public section

open Classical
open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal ComplexConjugate

namespace Z6

/-- The short-stretch bound has the same form with the explicit reduced threshold `⌈m/2⌉ - 1`. The
geometric implication is written separately inside the conjunction. The marked measure is evaluated
by exposing `C` first, summing out its volume vertex and its endpoints of the ordered contact bonds
via `attachWeight`, and keeping the exterior configuration, the contact ends in `A`, and its volume
vertex `w`. -/
theorem two_contact_ends_pivotal_bounds (r : ℕ) (hr : 1 ≤ r)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ C₁ C₂ : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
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
        let m' (m : ℕ) := (m + 1) / 2 - 1
        (∀ (ω : Bond → Bool) (u₁ u₂ w : Fin 6 → ℤ),
          u₂ ∈ cluster ω u₁ → w ∈ cluster ω u₁ →
          pivotalDist ω u₁ u₂ ≤ pivotalDist ω u₁ w + pivotalDist ω u₂ w ∧
            ∀ (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R → E ω u₁ u₂ m R →
              E ω u₁ w (m' m) R ∨ E ω u₂ w (m' m) R) ∧
          ∀ (j : ℕ), 1 ≤ j → ∀ i₁ i₂ : Fin (j + 1),
            (ν j (fun ω _ u _ =>
                ENNReal.ofReal (((pivotalDist ω (u i₁) (u i₂) : ℝ) / nχ) ^ r)) ≤
              ENNReal.ofReal (C₁ * G ^ (-(1 / 2) : ℝ) * flowB L β ^ r) *
                (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
                (1 + z (2 * r + 2)) ^ (1 / 4 : ℝ)) ∧
            ∀ (m : ℕ) (R : ℝ), 8 ≤ m → 2 ≤ R →
              ν j (fun ω _ u _ =>
                  if E ω (u i₁) (u i₂) m R then
                    ENNReal.ofReal ((1 + (pivotalDist ω (u i₁) (u i₂) : ℝ) / nχ) ^ r) else 0) ≤
                ENNReal.ofReal (C₂ * G⁻¹ * (1 + flowB L β) ^ r *
                  (nχ / (m' m : ℝ)) ^ (1 / 2 : ℝ) *
                  Real.exp (-((β : ℝ) * a * (m' m : ℝ) / (32 * Real.sqrt R)))) *
                  (pair (fun A C => Y A C ^ (2 * j))) ^ (1 / 2 : ℝ) *
                  (1 + z (4 * r + 2)) ^ (1 / 8 : ℝ) := by
  exact two_contact_ends_pivotal_bounds_of_inputs
    marked_contact_pivotal_moment marked_contact_short_stretch_moment
    (fun _ _ _ huv => pivotal_path_order huv) r hr δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
