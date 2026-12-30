module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux2

/-! # The pointwise conjunct of the transported mixed kernel comparison -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary2341

set_option linter.unusedVariables false in
/-- The pointwise conjunct of `backward_transport_mixed_kernel_comparison`: the transported mixed
kernel difference is dominated at every frequency by its zero-frequency value, which is at most `G
D_1(C)`. -/
theorem pointwise_diff_bound {L : ℕ} (hL : 1 ≤ L) {βs β : ℝ≥0} (hst : βs < β)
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
    let diff k A C := back βs β (fun E => mixed β k E C) A - mixed β k A C
    ∀ k, ∀ A C, 0 < w β A → 0 < w β C →
      ‖diff k A C‖ ≤ (diff 0 A C).re ∧ (diff 0 A C).re ≤ flowG L β * attachRate L β 1 C.1 := by
  intro Site Shape shift term mixed anchor hanchor w law present occurs coeff back diff k A C hwA _
  have hP := occurs_pos_of_weight_pos (L := L) (β := β) anchor A hwA
  exact ⟨norm_diff_le_of_pos hL hst hβ A C (fun z => diff_term_pos hst A C hP z) k,
    diff_zero_re_le hL hst hβ anchor hanchor A C⟩

end Z6.Auxiliary2341
