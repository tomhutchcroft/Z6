module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Defs.Sec5
import Z6.Proofs.MixedContactMassIncrementAux
import Z6.Assembly.AlternatingClusterKernel
import Z6.Assembly.AttachmentNormalization
import Z6.Assembly.FlowGFlowVBounds
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux3
import Z6.Proofs.BackwardTransportMixedKernelComparisonOfInputsHdAux5

/-!
# The weighted mean of the transported difference: rate fluctuation

* `shape_sum_le`: a shape sum against the weights `w` is at most the volume-biased expectation of
a translation-invariant cluster function.
* `mean_le_GT_eta`: the weighted mean `∑ w w diff₀ G D_1(C)` is at most `2 (G T + G² η₁)`, with `T
= ∑ w w diff₀`.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary2341

/-- A shape sum against the weights is at most the volume-biased expectation. -/
theorem shape_sum_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    ∀ anchor : Shape → Site,
    let w (b : ℝ≥0) (A : Shape) := (volumeBiased L b (finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0)).toReal
    ∀ F : Set Site → ℝ≥0∞, (∀ (z : Site) (S : Set Site), F ((· + z) '' S) = F S) →
      ∑' A, ENNReal.ofReal (w β A) * F A.1 ≤ volumeBiased L β F := by
  classical
  intro Site Shape shift anchor w F hF
  set p : Finset Site → ℝ≥0∞ := fun K => percolationMeasure L β {ω | cluster ω 0 = (K : Set Site)}
  set e : Finset Site → ℝ≥0∞ := fun K => ((K : Set Site).encard : ℝ≥0∞)
  set ind : Shape → Set Site → ℝ≥0∞ := fun A => finLift fun C =>
      if h : C.Nonempty then if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = A then 1 else 0 else 0
  set χi := (susceptibility L β)⁻¹
  have hw : ∀ A, ENNReal.ofReal (w β A) ≤ (∑' K, p K * (e K * ind A K)) * χi := by
    intro A
    rw [← div_eq_mul_inv, ← volumeBiased_eq_tsum hβ]
    exact ENNReal.ofReal_toReal_le
  have hK : ∀ K : Finset Site, ∑' A, ind A K * F A.1 ≤ F K := by
    intro K
    by_cases hK : K.Nonempty
    · refine le_of_eq ?_
      have hA0 : (finLift (fun C => if h : C.Nonempty then
          if shift ⟨C, h⟩ (-anchor ⟨C, h⟩) = shift ⟨K, hK⟩ (-anchor ⟨K, hK⟩) then (1 : ℝ≥0∞)
          else 0 else 0) (K : Set Site)) = 1 := by
        rw [finLift_coe]; simp [hK]
      have hset : ((shift ⟨K, hK⟩ (-anchor ⟨K, hK⟩)).1 : Set Site) =
          (· + -anchor ⟨K, hK⟩) '' (K : Set Site) := by
        rw [Finset.coe_map]; rfl
      rw [tsum_eq_single (shift ⟨K, hK⟩ (-anchor ⟨K, hK⟩))]
      · show finLift _ (K : Set Site) * F _ = F K
        rw [hA0, one_mul, hset, hF]
      · intro A hA
        show finLift _ (K : Set Site) * F _ = 0
        rw [finLift_coe]
        simp [hK, Ne.symm hA]
    · have hK0 : K = ∅ := Finset.not_nonempty_iff_eq_empty.mp hK
      subst hK0
      calc ∑' A, ind A ((∅ : Finset Site) : Set Site) * F A.1 = ∑' A : Shape, (0 : ℝ≥0∞) :=
            tsum_congr fun A => by
              show finLift _ ((∅ : Finset Site) : Set Site) * F A.1 = 0
              rw [finLift_coe]; simp
        _ ≤ _ := by simp
  calc ∑' A, ENNReal.ofReal (w β A) * F A.1
      ≤ ∑' A, (∑' K, p K * (e K * ind A K)) * χi * F A.1 :=
        tsum_le_tsum fun A => mul_le_mul_left (hw A) _
    _ = ∑' A, ∑' K, p K * (e K * (ind A K * F A.1)) * χi := by
        refine tsum_congr fun A => ?_
        rw [mul_right_comm, ← ENNReal.tsum_mul_right, ← ENNReal.tsum_mul_right]
        refine tsum_congr fun K => ?_
        ring
    _ = ∑' K, ∑' A, p K * (e K * (ind A K * F A.1)) * χi := tsum_comm
    _ ≤ ∑' K, p K * (e K * F K) * χi := by
        refine tsum_le_tsum fun K => ?_
        rw [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left]
        gcongr
        exact hK K
    _ = volumeBiased L β F := by
        rw [ENNReal.tsum_mul_right, volumeBiased_eq_tsum hβ, div_eq_mul_inv]

set_option linter.unusedVariables false in
/-- The weighted mean is at most `2 (G T + G² η₁)`. -/
theorem mean_le_GT_eta {L : ℕ} (hL : 1 ≤ L) {βs β : ℝ≥0} (hst : βs < β)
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
    eta1 L β ≠ ⊤ →
    ∑' A, ∑' C, ENNReal.ofReal (w β A * w β C *
        ((diff 0 A C).re * (flowG L β * attachRate L β 1 C.1))) ≤
      2 * (ENNReal.ofReal (flowG L β) *
          ∑' A, ∑' C, ENNReal.ofReal (w β A * w β C * (diff 0 A C).re) +
        ENNReal.ofReal (flowG L β ^ 2) * eta1 L β) := by
  intro Site Shape shift term mixed anchor hanchor w law present occurs coeff back diff hη
  have hpt := pointwise_diff_bound hL hst hβ anchor hanchor (0 : UnitAddTorus (Fin 6))
  have hG := (flowG_flowV_bounds hL hβ).1
  have hKer := alternating_cluster_kernel hL hβ (0 : UnitAddTorus (Fin 6))
  obtain ⟨hws, hw1, -⟩ := hKer.2.1 anchor hanchor
  have hnorm := (attachment_normalization hL hβ).2.2.2.1
  have hR : ∀ C : Shape, 0 ≤ flowG L β * attachRate L β 1 C.1 := by
    intro C
    rw [flowG_mul_attachRate hL hβ]
    exact div_nonneg ENNReal.toReal_nonneg (mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _))
  -- the rate fluctuation is `G² η₁`
  set F : Set Site → ℝ≥0∞ := finLift fun A =>
    ENNReal.ofReal ((flowG L β * attachRate L β 1 A - flowG L β) ^ 2) with hFdef
  have hFinv : ∀ (z : Site) (S : Set Site), F ((· + z) '' S) = F S := by
    intro z S
    simp only [hFdef]
    exact Auxiliary149.finLift_translate _ (fun A z => by rw [Auxiliary149.attach_one_shift]) z S
  have hV : ∑' C, ENNReal.ofReal (w β C * (flowG L β * attachRate L β 1 C.1 - flowG L β) ^ 2) ≤
      ENNReal.ofReal (flowG L β ^ 2) * eta1 L β := by
    calc ∑' C, ENNReal.ofReal (w β C * (flowG L β * attachRate L β 1 C.1 - flowG L β) ^ 2)
        = ∑' C, ENNReal.ofReal (w β C) * F C.1 := by
          refine tsum_congr fun C => ?_
          rw [hFdef, finLift_coe, ENNReal.ofReal_mul ENNReal.toReal_nonneg]
      _ ≤ volumeBiased L β F := shape_sum_le hβ anchor F hFinv
      _ = ENNReal.ofReal (flowG L β ^ 2) * eta1 L β := by
          rw [eta1, hnorm, ← volumeBiased_const_mul hβ]
          congr 1
          funext K
          simp only [hFdef, finLift]
          split_ifs
          · rw [← ENNReal.ofReal_mul (sq_nonneg _)]
            congr 1
            ring
          · simp
  have hVfin : ∑' C, ENNReal.ofReal (w β C * (flowG L β * attachRate L β 1 C.1 - flowG L β) ^ 2)
      ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hη) hV
  have hmain := mean_le_of_column (w β) (fun C => flowG L β * attachRate L β 1 C.1)
    (fun A C => (diff 0 A C).re) (flowG L β) (fun A => ENNReal.toReal_nonneg) hws hw1.le hG.le hR
    (fun A C hA hC => ⟨(norm_nonneg _).trans (hpt A C hA hC).1, (hpt A C hA hC).2⟩) hVfin
  exact hmain.trans (by gcongr)

end Z6.Auxiliary2341
