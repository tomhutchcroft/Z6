module

public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
import Z6.Foundations.TreeGraphBounds

/-!
# Positive deficit paths and closing cycles

Paths have positive rank `n`. Their positions in `Fin n` are numbered from zero, so `0` and `Fin.rev
0` are the paper's positions one and `n`. The per-site bracket is rooted at the first position. All
paths use finite clusters of a single configuration, as holds almost surely at subcritical
intensity. Real and complex sums and brackets are taken on the paper's summability and integrability
domain. Frequencies are physical wave vectors in Euclidean space, as for `phasedCycleSum`.
-/

@[expose] public section

open MeasureTheory
open scoped NNReal ENNReal

namespace Z6

/-- Auxiliary for: loss:generator#path-weighted-deficits, loss:deficit-revealing#deletion-increments
The character at physical frequency `k` has the positive exponential sign and Euclidean argument
`k · y`. -/
noncomputable def F16.latticePhase (k : EuclideanSpace ℝ (Fin 6)) (y : Fin 6 → ℤ) : ℂ :=
  Complex.exp (Complex.I * (inner ℝ k (latticeEuclid y) : ℝ))

/-- The two attachment factors use the original endpoints `A, B` while the deficit uses the enlarged
deleted set `U'`. The orders are positive integers. -/
noncomputable def pathEndDeficit (L : ℕ) (β : ℝ≥0) (A B U' : Finset (Fin 6 → ℤ))
    (p q : ℕ+) : ℝ :=
  ∑' u, ∑' v, attachWeight L A u * attachWeight L B v * offDeficit L β U' p q u v

/-- The endpoint attachment factors stay fixed, and the phase records the ordered displacement from
the first exterior volume label `z` to the second label `y`. -/
noncomputable def phasedPathEndDeficit (L : ℕ) (β : ℝ≥0) (A B U' : Finset (Fin 6 → ℤ))
    (k : EuclideanSpace ℝ (Fin 6)) : ℂ :=
  ∑' u, ∑' v, ((attachWeight L A u * attachWeight L B v : ℝ) : ℂ) *
    ∑' z, ∑' y, F16.latticePhase k (y - z) * (vertexDeficit L β U' u z v y : ℂ)

/-- The deleted set contains every cluster of the ordered path. -/
def pathUnion {n : ℕ} (A : Fin n → Finset (Fin 6 → ℤ)) : Finset (Fin 6 → ℤ) :=
  Finset.univ.biUnion A

/-- The product stops before the last position, giving the empty product at rank one. -/
noncomputable def pathWeight (L : ℕ) {n : ℕ} [NeZero n] (A : Fin n → Finset (Fin 6 → ℤ)) :
    ℝ≥0∞ :=
  ∏ j ∈ Finset.univ.erase (Fin.rev (0 : Fin n)), mergeRate L (A j) (A (finRotate n j))

/-- A single-cluster path has no contact factor. -/
theorem pathWeight_one (L : ℕ) (A : Fin 1 → Finset (Fin 6 → ℤ)) : pathWeight L A = 1 := by
  simp [pathWeight, Finset.univ_unique]

/-- Auxiliary for: loss:section#path-deficit-families
The sum at a fixed root cluster uses the distinct ordered cluster tuples of `cycleTuples`, with
the open path product and no volume bias. -/
noncomputable def F16.pathSum {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (L n : ℕ) [NeZero n] (f : (Fin n → Finset (Fin 6 → ℤ)) → E)
    (ω : Bond → Bool) : Set (Fin 6 → ℤ) → E :=
  finLift fun K =>
    ∑' A : {A : Fin n → Finset (Fin 6 → ℤ) //
        (fun j => (A j : Set (Fin 6 → ℤ))) ∈ cycleTuples n ω K},
      (pathWeight L A.val).toReal • f A.val

/-- `H_n(k)` uses one per-site bracket and one endpoint contraction in the complement of the whole
path. -/
noncomputable def phasedPathDeficit (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n]
    (k : EuclideanSpace ℝ (Fin 6)) : ℂ :=
  rootBracketComplex L β (F16.pathSum L n fun A =>
    phasedPathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) k)

/-- `H_n` is the real mass at frequency zero. -/
noncomputable def pathDeficit (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] : ℝ :=
  (phasedPathDeficit L β n 0).re

/-- `A_(n,i)` gives one volume mark to the path cluster at `i` and contracts the exterior deficit of
orders one and one. -/
noncomputable def markedPathDeficit (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] (i : Fin n) : ℝ :=
  rootBracketReal L β (F16.pathSum L n fun A =>
    ((A i).card : ℝ) * pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 1 1)

/-- `K_n` places its second exterior moment at the final endpoint. -/
noncomputable def secondMomentPathDeficit (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] : ℝ :=
  rootBracketReal L β (F16.pathSum L n fun A =>
    pathEndDeficit L β (A 0) (A (Fin.rev 0)) (pathUnion A) 1 2)

/-- The unit for `h_n` is the cycle unit of rank `n + 1`. -/
noncomputable def normalizedPathDeficit (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] : ℝ :=
  pathDeficit L β n / cycleUnitU L β (n + 1)

/-- The extra path mark in `hᴬ` costs one factor of `ζ`. -/
noncomputable def normalizedMarkedPathDeficit (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n]
    (i : Fin n) : ℝ :=
  markedPathDeficit L β n i / (cycleUnitU L β (n + 1) * zetaReal L β)

/-- The second exterior moment in `hᴷ` costs one factor of `ζ`. -/
noncomputable def normalizedSecondMomentPathDeficit (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] : ℝ :=
  secondMomentPathDeficit L β n / (cycleUnitU L β (n + 1) * zetaReal L β)

/-- `h^ξ` uses the negative physical-frequency Laplacian at zero, divided by `U_(n+1) ξ²` as in the
spatial cycle coefficient. -/
noncomputable def spatialPathDeficitCoeff (L : ℕ) (β : ℝ≥0) (n : ℕ) [NeZero n] : ℝ :=
  -(Laplacian.laplacian (phasedPathDeficit L β n) 0).re / (cycleUnitU L β (n + 1) * xiSqReal L β)

/-- Both shape vertices are sampled uniformly with replacement, and squared Euclidean displacements
are measured in units of `ξ²`. -/
noncomputable def shapeSpread (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) : ℝ :=
  (∑ x ∈ A, ∑ y ∈ A, ‖latticeEuclid (x - y)‖ ^ 2) / ((A.card : ℝ) ^ 2 * xiSqReal L β)

/-- clk:section
The switching factor uses the bond rate per allowed displacement. -/
noncomputable def switchingFactor (L : ℕ) (β : ℝ≥0) : ℝ :=
  entryJ L / (Real.exp (β * entryJ L) - 1)

/-- clk:section -/
noncomputable def clockScale (L : ℕ) (β : ℝ≥0) : ℝ :=
  flowG L β * chiReal L β / switchingFactor L β

/-- In the effective configuration of the marked cluster `F`, the second contact label belongs to the
cluster of the first. The distance is divided by `n_χ √Z_F`. -/
noncomputable def scaledPivotalRatio (L : ℕ) (β : ℝ≥0) (η : Bond → Bool) (c₁ : Fin 6 → ℤ)
    (c₂ : cluster η c₁) : ℝ :=
  (pivotalDist η c₁ c₂ : ℝ) /
    (clockScale L β * Real.sqrt (normalizedVolume L β (cluster η c₁)))

/-- The increment subtracts the positive-order moment after deleting `C` from the moment before that
deletion. -/
noncomputable def momentDeletionIncrement (L : ℕ) (β : ℝ≥0) (U C : Finset (Fin 6 → ℤ))
    (m : ℕ+) (v : Fin 6 → ℤ) : ℝ :=
  (offMoment L β U m v).toReal - (offMoment L β (U ∪ C) m v).toReal

/-- The positive phase is evaluated at the absolute site `y` in both domains. -/
noncomputable def phasedDeletionIncrement (L : ℕ) (β : ℝ≥0) (U C : Finset (Fin 6 → ℤ))
    (v : Fin 6 → ℤ) (k : EuclideanSpace ℝ (Fin 6)) : ℂ :=
  ∑' y, F16.latticePhase k y *
    (((twoPointOff L β U v y).toReal - (twoPointOff L β (U ∪ C) v y).toReal : ℝ) : ℂ)

/-- The Fourier volume counts every vertex of `C` with unit mass. -/
noncomputable def fourierVolume (k : EuclideanSpace ℝ (Fin 6)) (C : Finset (Fin 6 → ℤ)) : ℂ :=
  ∑ y ∈ C, F16.latticePhase k y

/-- At frequency zero each vertex contributes one. -/
theorem fourierVolume_zero (C : Finset (Fin 6 → ℤ)) : fourierVolume 0 C = C.card := by
  simp [fourierVolume, F16.latticePhase]

/-- `S_R[Φ]` places the entire nonnegative weight `ζ² Φ` on position zero inside the per-site bracket,
before division by any cycle unit. -/
noncomputable def closingCycleFunctional (L : ℕ) (β : ℝ≥0) (R : ℕ) [NeZero R]
    (Φ : Finset (Fin 6 → ℤ) → ℝ≥0∞) : ℝ≥0∞ :=
  rootBracket L β fun ω K =>
    ∑' A : cycleTuples R ω K, cycleWeight L A.val * ENNReal.ofReal (zetaReal L β ^ 2) *
      finLift Φ (A.val 0)

end Z6

end
