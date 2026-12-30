module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux3

/-! # Squaring one factor of the transported difference -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary2341

set_option linter.unusedVariables false in
/-- Squaring one factor of the transported difference against `G D_1(C)`. -/
theorem hsSq_diff_le_mean {L : ℕ} (hL : 1 ≤ L) {βs β : ℝ≥0} (hst : βs < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
      mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
    let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
      ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
    ∀ anchor : Shape → Site, (∀ A z, anchor (shift A z) = anchor A + z) →
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    let law (s t : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (t - s))
    let present (q : (Bond → Bool) × (Bond → Bool)) (e : Bond) := q.1 e || q.2 e
    let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
    let coeff (s t : ℝ≥0) (A D : Shape) :=
      D.1.card / (A.1.card : ℝ) *
      ((law s t) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
      ((percolationMeasure L t) {ω | occurs A ω}).toReal
    let back (s t : ℝ≥0) (f : Shape → ℂ) (A : Shape) := ∑' D, (coeff s t A D : ℂ) * f D
    let hsSq (s t : ℝ≥0) (J : Shape → Shape → ℂ) := ∑' A, ∑' B,
      ENNReal.ofReal (w s A * w t B) * ‖J A B‖ₑ ^ 2
    let diff k A C := back βs β (fun E => mixed β k E C) A - mixed β k A C
    ∀ k, hsSq β β (diff k) ≤ ∑' A, ∑' C,
      ENNReal.ofReal (w β A * w β C * ((diff 0 A C).re * (flowG L β * attachRate L β 1 C.1))) := by
  intro Site Shape shift term mixed anchor hanchor w law present occurs coeff back hsSq diff k
  have hpt := pointwise_diff_bound hL hst hβ anchor hanchor k
  have hw0 : ∀ A, 0 ≤ w β A := fun A => ENNReal.toReal_nonneg
  refine tsum_le_tsum fun A => tsum_le_tsum fun C => ?_
  rcases (hw0 A).eq_or_lt with hA | hA
  · simp [← hA]
  rcases (hw0 C).eq_or_lt with hC | hC
  · simp [← hC]
  obtain ⟨h1, h2⟩ := hpt A C hA hC
  have hsq : ‖diff k A C‖ ^ 2 ≤ (diff 0 A C).re * (flowG L β * attachRate L β 1 C.1) := by
    rw [sq]
    exact mul_le_mul h1 (h1.trans h2) (norm_nonneg _) ((norm_nonneg _).trans h1)
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_mul (mul_nonneg hA.le hC.le)]
  exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hsq (mul_nonneg hA.le hC.le))

end Z6.Auxiliary2341
