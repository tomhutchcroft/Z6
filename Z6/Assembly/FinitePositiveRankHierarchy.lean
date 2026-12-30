module

public import Mathlib
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.FinitePositiveRankHierarchy
public import Z6.External.Dynkin

/-!
# Assembly of the finite positive rank hierarchy

The conditional theorem for cyc:resolvent takes Dynkin's formula as its sole input.
-/

public section

open MeasureTheory UnitAddTorus Filter Set Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise BigOperators

namespace Z6

/-- Finitely many indices at each rank are enumerated by Fin. The chain is represented by its
independent exponential holding times and its embedded sequence of indices with the product
transition weights. A sum of integrals over the visited ranks writes the stopped source integral.
The time-uniform bound uses separate rank bounds for the source and takes absolute values of the
boundary and initial data. -/
theorem finite_positive_rank_hierarchy
    (n₀ N : ℕ) (d : ℕ → ℕ) (a b : ℝ)
    (p : (l : ℕ) → Fin (d l) → Fin (d (l + 1)) → ℝ)
    (f S : (l : ℕ) → Fin (d l) → ℝ → ℝ)
    (s t : ℝ) (hst : s ≤ t)
    (hpos : ∀ l ∈ Finset.Icc n₀ N, 0 < (l : ℝ) + a ∧ 0 < (l : ℝ) + b)
    (hp : ∀ l ∈ Finset.Ico n₀ N, ∀ i : Fin (d l),
      (∀ j, 0 ≤ p l i j) ∧ ∑ j, p l i j = 1)
    (hf : ∀ l ∈ Finset.Ico n₀ N, ∀ i : Fin (d l), ContinuousOn (f l i) (Icc s t))
    (htop : ∀ i : Fin (d N), IntegrableOn (f N i) (Icc s t))
    (hS : ∀ l ∈ Finset.Ico n₀ N, ∀ i : Fin (d l), IntervalIntegrable (S l i) volume s t)
    (hode : ∀ l ∈ Finset.Ico n₀ N, ∀ (i : Fin (d l)) (u : ℝ), u ∈ Ioo s t →
      HasDerivAt (f l i)
        (((l : ℝ) + b) * (∑ j, p l i j * f (l + 1) j u) +
          S l i u - ((l : ℝ) + a) * f l i u) u)
    (n : ℕ) (hn : n ∈ Finset.Icc n₀ N) (i : Fin (d n)) :
    let Q := fun l r : ℕ =>
      ∏ v ∈ Finset.Ico l r, ((v : ℝ) + b) / ((v : ℝ) + a)
    let w := fun l : ℕ => (Q n₀ l)⁻¹
    let x := fun (l : ℕ) (j : Fin (d l)) (u : ℝ) => f l j u / w l
    let μ := Measure.pi (fun l : ↥(Finset.Ico n N) => ProbabilityTheory.expMeasure ((l : ℝ) + a))
    let τ := fun (z : ↥(Finset.Ico n N) → ℝ) (r : ℕ) =>
      ∑ l : ↥(Finset.Ico n N), if l.val < r then z l else 0
    let h := t - s
    let weight := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r)) =>
      if j ⟨n, Finset.mem_Icc.mpr ⟨le_rfl, (Finset.mem_Icc.mp hn).2⟩⟩ = i then
        ∏ l : ↥(Finset.Ico n N),
          p l (j ⟨l, Finset.mem_Icc.mpr
            ⟨(Finset.mem_Ico.mp l.property).1, (Finset.mem_Ico.mp l.property).2.le⟩⟩)
            (j ⟨l + 1, Finset.mem_Icc.mpr
              ⟨(Finset.mem_Ico.mp l.property).1.trans (Nat.le_succ l), (Finset.mem_Ico.mp l.property).2⟩⟩)
      else 0
    let boundary := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r))
        (z : ↥(Finset.Ico n N) → ℝ) =>
      if τ z N ≤ h then
        x N (j ⟨N, Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hn).2, le_rfl⟩⟩) (t - τ z N)
      else 0
    let initial := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r))
        (z : ↥(Finset.Ico n N) → ℝ) =>
      ∑ l : ↥(Finset.Icc n N),
        if l.val < N ∧ τ z l ≤ h ∧ h < τ z (l + 1) then x l (j l) s else 0
    let source := fun (j : (r : ↥(Finset.Icc n N)) → Fin (d r))
        (z : ↥(Finset.Ico n N) → ℝ) =>
      ∑ l : ↥(Finset.Icc n N),
        if l.val < N ∧ τ z l ≤ h then
          ∫ u in τ z l..min (τ z (l + 1)) h, S l (j l) (t - u) / w l
        else 0
    w n₀ = 1 ∧
    (∀ l ∈ Finset.Icc n₀ N, 0 < w l) ∧
    (∀ l ∈ Finset.Ico n₀ N, w (l + 1) = w l * ((l : ℝ) + a) / ((l : ℝ) + b)) ∧
    (∀ r ∈ Finset.Icc n N, w n / w r = Q n r) ∧
    (∀ j, Integrable (boundary j) μ ∧ Integrable (initial j) μ ∧ Integrable (source j) μ) ∧
    x n i t =
      (∑ j, weight j * ∫ z, boundary j z ∂μ) +
      (∑ j, weight j * ∫ z, initial j z ∂μ) +
      (∑ j, weight j * ∫ z, source j z ∂μ) ∧
    (∀ (B I : ℝ) (D : ℕ → ℝ), 0 ≤ B → 0 ≤ I →
      (∀ l ∈ Finset.Ico n N, 0 ≤ D l) →
      (∀ j u, u ∈ Icc s t → |f N j u| ≤ B) →
      (∀ l ∈ Finset.Ico n N, ∀ j, |f l j s| ≤ I * w l) →
      (∀ l ∈ Finset.Ico n N, ∀ j, ∀ᵐ u ∂(volume.restrict (Icc s t)), |S l j u| ≤ D l) →
      |f n i t| ≤ Q n N * B + w n * I +
        ∑ l ∈ Finset.Ico n N, Q n l * D l / ((l : ℝ) + a)) ∧
    ∀ q : ℝ, 0 < q → q < (n : ℝ) + a →
      Integrable (fun z => Real.exp (q * τ z N)) μ ∧
      (∫ z, Real.exp (q * τ z N) ∂μ) =
        ∏ l ∈ Finset.Ico n N, ((l : ℝ) + a) / ((l : ℝ) + a - q) := by
  exact finite_positive_rank_hierarchy_of_inputs.{0, 0} @dynkin_formula
    n₀ N d a b p f S s t hst hpos hp hf htop hS hode n hn i

end Z6
