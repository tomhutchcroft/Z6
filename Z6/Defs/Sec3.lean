module

public import Z6.Defs.Sec2

/-!
# Definitions of Section 3 (spatial moments and pivotal bounds)

## Conventions

* Times `s < t` enter only through their intensities `β_s ≤ β_t`: `e^s = χ(β_s)`, `e^t = χ(β_t)`,
`ξ(t) = ξ(β_t)` (the time `t ↦ β(t)` is the inverse of `β ↦ log χ(β)`; the definitions take the
intensities so that no inverse is chosen).
* `|z|` is the Euclidean length `‖latticeEuclid z‖`; moment orders `p` are natural numbers (the
source uses `p = 0, 2, 2n, 24, 48`).
-/

@[expose] public section

open MeasureTheory UnitAddTorus
open scoped NNReal ENNReal

namespace Z6

/-! ### `sec:spatial#sigma-moments` -/

/-- The joining-pair displacement law `σ(z) = ∂_β τ(z)/(G χ²) = ∂_χ τ(z)`.

sec:spatial -/
noncomputable def sigmaLaw (L : ℕ) (β : ℝ) (z : Fin 6 → ℤ) : ℝ :=
  derivWithin (fun b : ℝ => (twoPoint L b.toNNReal z).toReal) (Set.Ici 0) β /
    (flowG L β * chiReal L β ^ 2)

/-- `M_p = ∑_z |z|^p μ(z)`, `μ = τ/χ`.

sec:spatial -/
noncomputable def twoPointMoment (L : ℕ) (β : ℝ≥0) (p : ℕ) : ℝ :=
  ∑' z, ‖latticeEuclid z‖ ^ p * normalizedTwoPoint L β z

/-- `M_p^σ = ∑_z |z|^p σ(z)`.

sec:spatial -/
noncomputable def sigmaMoment (L : ℕ) (β : ℝ) (p : ℕ) : ℝ :=
  ∑' z, ‖latticeEuclid z‖ ^ p * sigmaLaw L β z

/-! ### `sec:spatial#sigma-A-measure` -/

/-- The configuration seen by the later cluster of a seed `A`: bonds inside `A` are open (the
seed is wired), bonds with one end in `A` follow `ω'`, the other bonds follow `ω`.

Auxiliary for: sec:spatial#sigma-A-measure -/
noncomputable def seedConfig (A : Finset (Fin 6 → ℤ)) (ω ω' : Bond → Bool) : Bond → Bool :=
  open Classical in
  fun e => if ∃ a ∈ A, a ∈ e.1 then (if ∀ x ∈ e.1, x ∈ A then true else ω' e) else ω e

/-- `p_A(v)`, the chance that `v` joins the wired seed `A` by the later time: under the clock
coupling, given the earlier cluster `A_s = A`, the bonds not touching `A` are percolation at
`β_t`, and each bond from `A` to its complement, closed at `β_s`, is open at `β_t` independently
with probability `1 - e^(-(β_t - β_s) J)` (memoryless clocks), that is, percolation at `β_t -
β_s`.
`p_A(v)` is the probability of `v` joining `A` under this explicit conditional law.

Auxiliary for: sec:spatial#sigma-A-measure, eq:spatial-reroot -/
noncomputable def futureJoinProb (L : ℕ) (βs βt : ℝ≥0) (A : Finset (Fin 6 → ℤ))
    (v : Fin 6 → ℤ) : ℝ≥0∞ :=
  ((percolationMeasure L βt).prod (percolationMeasure L (βt - βs)))
    {p | ∃ a ∈ A, v ∈ cluster (seedConfig A p.1 p.2) a}

/-- `H_p(A) = e^s/(e^t a²) ∑_(u ∈ A, v) |v - u|^p p_A(v)`.

Auxiliary for: sec:spatial#sigma-A-measure, eq:spatial-reroot -/
noncomputable def seedSpatialMoment (L : ℕ) (βs βt : ℝ≥0) (p : ℕ) (A : Finset (Fin 6 → ℤ)) :
    ℝ≥0∞ :=
  susceptibility L βs / (susceptibility L βt * (A.card : ℝ≥0∞) ^ 2) *
    ∑ u ∈ A, ∑' v, ENNReal.ofReal (‖latticeEuclid (v - u)‖ ^ p) * futureJoinProb L βs βt A v

/-- The seed displacement measure `σ_A` on `ℝ⁶`: mass `e^s p_A(v)/(e^t a²)` at `(v - u)/ξ(t)` for each
`u ∈ A`, `v ∈ ℤ⁶`. -/
noncomputable def seedMeasure (L : ℕ) (βs βt : ℝ≥0) (A : Finset (Fin 6 → ℤ)) :
    Measure (EuclideanSpace ℝ (Fin 6)) :=
  Measure.sum fun uv : A × (Fin 6 → ℤ) =>
    (susceptibility L βs * futureJoinProb L βs βt A uv.2 /
        (susceptibility L βt * (A.card : ℝ≥0∞) ^ 2)) •
      Measure.dirac ((corrLength L βt)⁻¹ • latticeEuclid (uv.2 - (uv.1 : Fin 6 → ℤ)))

/-- `h_p(A) = H_p(A)/ξ(t)^p`, the `p`th radial moment of `σ_A`.

sec:spatial -/
noncomputable def seedRadialMoment (L : ℕ) (βs βt : ℝ≥0) (p : ℕ) (A : Finset (Fin 6 → ℤ)) :
    ℝ≥0∞ :=
  seedSpatialMoment L βs βt p A / ENNReal.ofReal (corrLength L βt ^ p)

/-! ### `base:spatial-moments#F-definition` -/

/-- The frequency `k = w e₁/ξ`, as the torus point `θ = k/(2π)`.

Auxiliary for: base:spatial-moments#F-definition -/
noncomputable def axisFrequency (L : ℕ) (β : ℝ≥0) (w : ℝ) : UnitAddTorus (Fin 6) :=
  fun i => ((Pi.single (0 : Fin 6) (w / (2 * Real.pi * corrLength L β)) : Fin 6 → ℝ) i :
    UnitAddCircle)

/-- `F(w) = φ_k A_k` with `k = w e₁/ξ`. `A_k` is finite below `β_c` and enters through its real value. -/
noncomputable def markProfileF (L : ℕ) (β : ℝ≥0) (w : ℝ) : ℝ :=
  phi L β (axisFrequency L β w) * (markVariance L β (axisFrequency L β w)).toReal

/-! ### `ana:section#deleted-sigma-h` -/

/-- The deleted-set displacement law `σ^U(x,y) = ∂_χ τ^U(x,y) = ∂_β τ^U(x,y)/(G χ²)` for a
deterministic finite deleted set `U`. -/
noncomputable def sigmaOff (L : ℕ) (β : ℝ) (U : Finset (Fin 6 → ℤ)) (x y : Fin 6 → ℤ) : ℝ :=
  derivWithin (fun b : ℝ => (twoPointOff L b.toNNReal U x y).toReal) (Set.Ici 0) β /
    (flowG L β * chiReal L β ^ 2)

/-! ### `ana:boundary-form#measure-M` -/

/-- The middle-cluster boundary measure `𝓜` on triples `(C, A, A')`: a middle cluster `C` chosen per
site (mass `P(K_0 = C)/|C|`, the per-vertex average), and clusters `A`, `A'` of two independent
configurations off `C` (masses `P(A is a cluster off C)`, `P(A' is a cluster off C)`), with weight
`|A| W(C,A) |A'| W(C,A')/(G² χ³)`. -/
noncomputable def boundaryMeasure (L : ℕ) (β : ℝ≥0) :
    Measure (Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ)) :=
  Measure.sum fun q : Finset (Fin 6 → ℤ) × Set (Fin 6 → ℤ) × Set (Fin 6 → ℤ) =>
    (percolationMeasure L β {ω | cluster ω 0 = (q.1 : Set (Fin 6 → ℤ))} / (q.1.card : ℝ≥0∞) *
        (percolationMeasure L β {ω | q.2.1 ∈ clustersOff q.1 ω} *
          ((q.2.1.encard : ℝ≥0∞) * mergeRate L q.1 q.2.1)) *
        (percolationMeasure L β {ω | q.2.2 ∈ clustersOff q.1 ω} *
          ((q.2.2.encard : ℝ≥0∞) * mergeRate L q.1 q.2.2)) /
        ENNReal.ofReal (flowG L β ^ 2 * chiReal L β ^ 3)) •
      Measure.dirac q

/-- The total boundary mass `ε = 𝓜[1 - e^(-β W(C, A ∩ A'))]`; `W(C, ·) ≤ |C|` is finite for finite
`C`. -/
noncomputable def boundaryMass (L : ℕ) (β : ℝ≥0) : ℝ≥0∞ :=
  ∫⁻ q, ENNReal.ofReal (1 - Real.exp (-((β : ℝ) *
      (mergeRate L (q.1 : Set (Fin 6 → ℤ)) (q.2.1 ∩ q.2.2)).toReal))) ∂boundaryMeasure L β

end Z6

end
