module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec6
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Sec5
public import Z6.Proofs.JoiningPairMomentsAndPowerTails
public import Z6.Assembly.JoiningPairVolumeMoment
public import Z6.Assembly.JoiningPairRateMoment
public import Z6.Assembly.SelectingContactPivotalVolumeTail
public import Z6.Assembly.PivotalPairAllPowerTail

/-! # Assembly of the joining-pair moments and power tails -/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- The joint law keeps the three pair variables and any fixed number of normalized pivotal distances
with the displayed marginals. Zero insertion powers recover the unweighted tail. -/
theorem joining_pair_moments_and_power_tails (q : ℝ) (hq : 0 ≤ q) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hδ : δ ≤ 1e-8) (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) :
    ∃ Cq : ℝ, 0 < Cq ∧ ∀ P ν r s : ℝ, 0 < P → 0 < ν → 0 ≤ r → 0 ≤ s → ∀ k : ℕ,
    ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L β →
        flowTime L β ≤ T →
        let G := flowG L β
        let χ := chiReal L β
        let d := flowLambda L β
        let pair (F : Set (Fin 6 → ℤ) → Set (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
          rootBracket L β (fun ω A =>
            ∑' C : {C : Set (Fin 6 → ℤ) // C ∈ clusters ω ∧ C ≠ A},
              (A.encard : ℝ≥0∞) * ((C : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
                mergeRate L A C * F A C) / ENNReal.ofReal (G * χ ^ 2)
        let Y (A C : Set (Fin 6 → ℤ)) := mergeRate L A C / ENNReal.ofReal (G * χ)
        let Z (A : Set (Fin 6 → ℤ)) := (A.encard : ℝ≥0∞) / ENNReal.ofReal (zetaReal L β)
        let a := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := G * χ / a
        let single (F : ℝ≥0∞ → ℝ≥0∞) :=
          rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) *
                ∑' u : A, ∑' x : (B : Set (Fin 6 → ℤ)),
                  ENNReal.ofReal (interaction L (x.1 - u.1)) *
                    ∑' v : (B : Set (Fin 6 → ℤ)), F (ENNReal.ofReal ((pivotalDist ω x v : ℝ) / nχ))) /
              ENNReal.ofReal (G * χ ^ 2)
        pair (fun A B => Z A ^ q + Z B ^ q) ≤ ENNReal.ofReal Cq ∧
        pair (fun A B => Y A B ^ q) ≤ ENNReal.ofReal Cq ∧
        single (fun n => n ^ q) ≤ ENNReal.ofReal (Cq / G) ∧
        (0 < q → ∀ μ : Measure (ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)),
          (∀ F : ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞ → ℝ≥0∞,
            Measurable (fun p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ => F p.1 p.2.1 p.2.2) →
            (∫⁻ p, F p.1 p.2.1 p.2.2.1 ∂μ) = pair (fun A B => F (Z A) (Z B) (Y A B))) →
          (∀ (i : Fin k) (F : ℝ≥0∞ → ℝ≥0∞), Measurable F →
            (∫⁻ p, F (p.2.2.2 i) ∂μ) = single F) →
          let Ξ (p : ℝ≥0∞ × ℝ≥0∞ × ℝ≥0∞ × (Fin k → ℝ≥0∞)) :=
            1 + p.1 + p.2.1 + p.2.2.1 + ∑ i, p.2.2.2 i
          (∫⁻ p in {p | ENNReal.ofReal (d ^ (-ν)) < Ξ p},
            Ξ p ^ q * p.2.2.1 ^ r * ENNReal.ofReal (G ^ (-s)) ∂μ) ≤ ENNReal.ofReal (C * d ^ P)) := by
  exact joining_pair_moments_and_power_tails_of_inputs
    (fun q hq δ M c₀ K K' hδ hc₀ hc₀₁ =>
      joining_pair_volume_moment q hq δ M c₀ K K' hδ hc₀ hc₀₁)
    (fun q hq δ M c₀ K K' hδ hc₀ hc₀₁ =>
      joining_pair_rate_moment q hq δ M c₀ K K' hδ hc₀ hc₀₁)
    (fun q hq δ M c₀ K K' hc₀ hc₀₁ hδ =>
      selecting_contact_pivotal_volume_tail q hq δ M c₀ K K' hc₀ hc₀₁ hδ)
    (fun n q P ν aY aG hq hP hν haY haG hInsert δ M c₀ K K' hc₀ hc₀₁ hδ =>
      pivotal_pair_all_power_tail n q P ν aY aG hq hP hν haY haG hInsert δ M c₀ K K' hc₀ hc₀₁ hδ)
    q hq δ M c₀ K K' hδ hc₀ hc₀₁

end Z6
