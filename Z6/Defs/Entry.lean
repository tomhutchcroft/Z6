/-
Copyright (c) 2026 Tom Hutchcroft. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tom Hutchcroft
-/
module

public import Mathlib
public import Z6.Defs.Sec3
public import Z6.Defs.Frontier
public import Z6.Foundations.EntryParameters
public import Z6.Combinatorics.PivotalMonotone
public import Z6.External.Russo

/-!
# Entry history

The standing hypotheses supplied at entry, used by every stopped-interval statement from Sec. 2
on.
-/

@[expose] public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

/-- **Provisional bounds with their entry history** on `[s₀, T]`, `s₀ = entryS0 L = R²` (H0):
`PB_M(δ)` holds on `[s₀/2, T]` (the stopped history `[s₀, T]` together with the provisional bounds
on `[s₀/2, s₀]`, H4), and at every entry time `t ∈ [s₀/2, s₀]` below `β_c` the following parts of
(H1) hold: `G ≥ 1/2` (from `G = 1 + o(1)`), `c₀ j ≤ λ ≤ c₀⁻¹ j` (from `λ ≍ j`), `1/2 ≤ β ≤ 3/2`,
`max_(J(z)>0) |z| ≤ ξ`, `M_(2q) ≤ K_q ξ^(2q)` for every `q` (every fixed normalized spatial moment
is bounded) and `z_k = m_k/(χ ζ^(k-1)) ≤ K'_k` for every `k ≥ 1`.
The items (H2), (H3) and (H5) are not included. The lower bound `G ≥ 1/2` is a consequence of `G = 1 + o(1)` in (H1), and the two-sided
bound on `λ` is `λ ≍ j` with explicit constants.
`δ ≤ 10⁻⁵`, `M ≥ 2` are inside `ProvisionalBounds`. -/
def EntryHistory (L : ℕ) (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (T : ℝ) : Prop :=
  ProvisionalBounds L δ M (entryS0 L / 2) T ∧
  ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → entryS0 L / 2 ≤ flowTime L β →
    flowTime L β ≤ entryS0 L →
    1 / 2 ≤ flowG L β ∧ c₀ * entryJ L ≤ flowLambda L β ∧
    flowLambda L β ≤ c₀⁻¹ * entryJ L ∧ 1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 3 / 2 ∧
    (∀ z, 0 < interaction L z → ‖latticeEuclid z‖ ≤ corrLength L β) ∧
    (∀ q : ℕ, twoPointMoment L β (2 * q) ≤ K q * corrLength L β ^ (2 * q)) ∧
    ∀ k : ℕ, 1 ≤ k →
      (volumeMoment L β k).toReal / (chiReal L β * zetaReal L β ^ (k - 1)) ≤ K' k

end Z6

end
