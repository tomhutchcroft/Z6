module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec5
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo
public import Z6.Defs.EntryStanding
public import Z6.Defs.Sec6
public import Z6.Defs.Sec8
public import Z6.Proofs.EarlierExplorationRateAndRefinementAux
public import Z6.Proofs.EarlierExplorationRateAndRefinementAux2

/-!
# First conjunct of the earlier exploration rate assembly

The truncation at the height `h = λ^(-B) N ξ^(-6)`: the part above `h` is the high-part premise,
the part below is split into three cases (crude bound with relative discard, absolute discard,
general test bound), and the pieces are recombined.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary1930

theorem class_mono {L : ℕ} {β : ℝ≥0} {g g' : (Fin 6 → ℤ) → ℝ≥0∞}
    (hle : ∀ x, g' x ≤ g x) {Z : ℝ≥0∞}
    (hg : eLpNorm g 1 Measure.count + eLpNorm g 2 Measure.count +
      (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g v) ≤ Z) :
    eLpNorm g' 1 Measure.count + eLpNorm g' 2 Measure.count +
      (∑' v : (Fin 6 → ℤ), ENNReal.ofReal (normalizedTwoPoint L β v) * g' v) ≤ Z := by
  refine le_trans ?_ hg
  gcongr with v
  · exact eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable
      fun x => by simpa using hle x
  · exact eLpNorm_mono_eNorm (measurable_of_countable _).aestronglyMeasurable
      fun x => by simpa using hle x
  · exact hle v

theorem split_le
    (h_add : ∀ (L : ℕ) (βy β : ℝ≥0) (g₁ g₂ : (Fin 6 → ℤ) → ℝ≥0∞)
        (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ),
        explorationRateNorm L βy β (fun x => g₁ x + g₂ x) C w =
          explorationRateNorm L βy β g₁ C w + explorationRateNorm L βy β g₂ C w)
    (L : ℕ) (β βy : ℝ≥0) (m : ℝ) (hm : 1 ≤ m) (g glo ghi : (Fin 6 → ℤ) → ℝ≥0∞)
    (hsum : ∀ x, glo x + ghi x = g x) :
    eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => explorationRateNorm L βy β g p.1 p.2)
        (ENNReal.ofReal m) (rootedLaw L β) ≤
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => explorationRateNorm L βy β glo p.1 p.2)
        (ENNReal.ofReal m) (rootedLaw L β) +
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => explorationRateNorm L βy β ghi p.1 p.2)
        (ENNReal.ofReal m) (rootedLaw L β) := by
  have hg : g = fun x => glo x + ghi x := funext fun x => (hsum x).symm
  subst hg
  have : (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
      explorationRateNorm L βy β (fun x => glo x + ghi x) p.1 p.2) =
      fun p => explorationRateNorm L βy β glo p.1 p.2 + explorationRateNorm L βy β ghi p.1 p.2 :=
    funext fun p => h_add L βy β glo ghi p.1 p.2
  rw [this]
  exact eLpNorm_add_le (ENNReal.one_le_ofReal.2 hm)

theorem pow_le_Y (a c θ W E η Y : ℝ) (ha : 0 < a) (ha1 : a ≤ 1) (hc : 0 < c) (hη : 0 ≤ η)
    (hE : θ + W ≤ E) (hY : c * a ^ (θ + W) ≤ Y) :
    a ^ E ≤ (1 / c) * a ^ (-η) * Y := by
  have h1 : a ^ E ≤ a ^ (θ + W) := Real.rpow_le_rpow_of_exponent_ge ha ha1 hE
  have h2 : a ^ (θ + W) ≤ (1 / c) * Y := by
    rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hc]; linarith
  have hη1 : 1 ≤ a ^ (-η) := by
    rw [Real.rpow_neg ha.le]
    exact (one_le_inv₀ (Real.rpow_pos_of_pos ha _)).2 (Real.rpow_le_one ha.le ha1 hη)
  have hY0 : 0 ≤ (1 / c) * Y := h2.trans' (by positivity)
  calc a ^ E ≤ (1 / c) * Y := h1.trans h2
    _ ≤ a ^ (-η) * ((1 / c) * Y) := le_mul_of_one_le_left hY0 hη1
    _ = (1 / c) * a ^ (-η) * Y := by ring

theorem ofReal_mul_add_mul (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) (N : ℝ≥0∞) :
    ENNReal.ofReal x * N + ENNReal.ofReal y * N = ENNReal.ofReal (x + y) * N := by
  rw [← add_mul, ← ENNReal.ofReal_add hx hy]

end Auxiliary1930
end Z6
