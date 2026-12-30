module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.SquareDiagram
import Z6.Foundations.Rerooting
import Z6.Assembly.BackwardAveragingFourierAdjoint
import Z6.Assembly.MixedContactTranslationKernelBound
import Z6.Assembly.FlowGFlowVBounds

/-! # Pointwise pieces of the transported mixed kernel comparison -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6.Auxiliary2341

/-- `G D_1(C)` is the rate `S_1(C)/(χ |C|)` of the mixed kernel bound. -/
theorem flowG_mul_attachRate {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (C : Finset (Fin 6 → ℤ)) :
    flowG L β * attachRate L β 1 C =
      (attachMoment L β C 1).toReal / (chiReal L β * C.card) := by
  have hG := (flowG_flowV_bounds hL hβ).1.ne'
  have hχ : chiReal L β = (volumeMoment L β 1).toReal := by
    simp [chiReal, volumeMoment_one]
  rw [attachRate, hχ, mul_assoc (flowG L β), ← div_div, mul_div_assoc', mul_div_assoc',
    mul_div_cancel_left₀ _ hG, mul_comm (volumeMoment L β 1).toReal]

set_option linter.unusedVariables false in
/-- The zero-frequency transported difference is at most `G D_1(C)`. -/
theorem diff_zero_re_le {L : ℕ} (hL : 1 ≤ L) {βs β : ℝ≥0} (hst : βs < β)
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
    let law (s t : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (t - s))
    let present (q : (Bond → Bool) × (Bond → Bool)) (e : Bond) := q.1 e || q.2 e
    let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
    let coeff (s t : ℝ≥0) (A D : Shape) :=
      D.1.card / (A.1.card : ℝ) *
      ((law s t) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
      ((percolationMeasure L t) {ω | occurs A ω}).toReal
    let back (s t : ℝ≥0) (f : Shape → ℂ) (A : Shape) := ∑' D, (coeff s t A D : ℂ) * f D
    let diff k A C := back βs β (fun E => mixed β k E C) A - mixed β k A C
    ∀ A C, (diff 0 A C).re ≤ flowG L β * attachRate L β 1 C.1 := by
  intro Site Shape shift term mixed anchor hanchor law present occurs coeff back diff A C
  have hK := mixed_contact_translation_kernel_bound hL hst hβ (0 : UnitAddTorus (Fin 6))
  have hmix : ∀ D E : Shape, ‖mixed β 0 D E‖ ≤ (mixed β 0 D E).re ∧
      (mixed β 0 D E).re ≤ (attachMoment L β E.1 1).toReal / (chiReal L β * E.1.card) := by
    intro D E
    obtain ⟨-, h1, h2⟩ := hK.1 D E
    exact ⟨h1, h2.trans (min_le_right _ _)⟩
  set R := (attachMoment L β C.1 1).toReal / (chiReal L β * C.1.card) with hR
  rw [flowG_mul_attachRate hL hβ]
  have hR0 : 0 ≤ R := by
    apply div_nonneg ENNReal.toReal_nonneg
    exact mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  have hA0 : 0 ≤ (mixed β 0 A C).re := (norm_nonneg _).trans (hmix A C).1
  have hback : (back βs β (fun E => mixed β 0 E C) A).re ≤ R := by
    by_cases hP : 0 < (percolationMeasure L β) {ω | occurs A ω}
    · obtain ⟨hsum, hone, hnn, -⟩ :=
        (backward_averaging_fourier_adjoint hL hst.le hβ anchor hanchor).1 A hP
      have hbd : ∀ D, ‖(coeff βs β A D : ℂ) * mixed β 0 D C‖ ≤ coeff βs β A D * R := by
        intro D
        rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hnn D)]
        exact mul_le_mul_of_nonneg_left ((hmix D C).1.trans (hmix D C).2) (hnn D)
      have hs : Summable fun D => (coeff βs β A D : ℂ) * mixed β 0 D C :=
        Summable.of_norm_bounded (hsum.mul_right R) hbd
      show (∑' D, (coeff βs β A D : ℂ) * mixed β 0 D C).re ≤ R
      rw [Complex.re_tsum hs]
      calc (∑' D, ((coeff βs β A D : ℂ) * mixed β 0 D C).re)
          ≤ ∑' D, coeff βs β A D * R := by
            refine Summable.tsum_le_tsum (fun D => ?_) (Complex.reCLM.summable hs)
              (hsum.mul_right R)
            exact (Complex.re_le_norm _).trans (hbd D)
        _ = R := by rw [tsum_mul_right, hone, one_mul]
    · have hP0 : (percolationMeasure L β) {ω | occurs A ω} = 0 := by
        simpa using hP
      have hc : ∀ D, coeff βs β A D = 0 := by
        intro D
        simp [coeff, hP0]
      show (∑' D, (coeff βs β A D : ℂ) * mixed β 0 D C).re ≤ R
      simp [hc, hR0]
  show (back βs β (fun E => mixed β 0 E C) A - mixed β 0 A C).re ≤ R
  rw [Complex.sub_re]
  linarith

/-- The Fourier character at the zero frequency is one. -/
theorem mFourier_apply_zero (z : Fin 6 → ℤ) : mFourier z (0 : UnitAddTorus (Fin 6)) = 1 := by
  show ∏ i : Fin 6, fourier (z i) ((0 : UnitAddTorus (Fin 6)) i) = 1
  simp

/-- The backward coefficients vanish off the finite set of subshapes of `A`. -/
theorem finite_subshapes (A : {A : Finset (Fin 6 → ℤ) // A.Nonempty}) :
    {D : {A : Finset (Fin 6 → ℤ) // A.Nonempty} | D.1 ⊆ A.1}.Finite := by
  have : {D : {A : Finset (Fin 6 → ℤ) // A.Nonempty} | D.1 ⊆ A.1} =
      Subtype.val ⁻¹' (A.1.powerset : Set (Finset (Fin 6 → ℤ))) := by
    ext D; simp
  rw [this]
  exact (A.1.powerset.finite_toSet).preimage Subtype.val_injective.injOn

set_option linter.unusedVariables false in
/-- Reduction of the frequency domination to the translation-wise positivity of the transported kernel
difference: if, at every translation `z`, the difference `Δ z` between the backward average of the
contact kernels of the earlier subclusters and the contact kernel of `A` is real and nonnegative,
then the transported difference at frequency `k` is the Fourier sum `∑ e^(ik·z) Δ z/(χ |C|)` of
nonnegative terms, and so is dominated by its zero-frequency value. -/
theorem norm_diff_le_of_pos {L : ℕ} (hL : 1 ≤ L) {βs β : ℝ≥0} (hst : βs < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    open Classical in
    let Site := Fin 6 → ℤ
    let Shape := {A : Finset Site // A.Nonempty}
    let shift (A : Shape) (z : Site) : Shape := ⟨A.1.map ((Equiv.addRight z).toEmbedding), A.2.map⟩
    let term (b : ℝ≥0) (k : UnitAddTorus (Fin 6)) (A B : Shape) (z : Site) :=
      mFourier z k * markedContactKernel L b (fun _ _ _ _ => 1) A.1 (shift B z).1
    let mixed (b : ℝ≥0) k (A B : Shape) := (∑' z, term b k A B z) /
      ((chiReal L b * A.1.card * B.1.card : ℝ) : ℂ)
    let law (s t : ℝ≥0) := (percolationMeasure L s).prod (percolationMeasure L (t - s))
    let present (q : (Bond → Bool) × (Bond → Bool)) (e : Bond) := q.1 e || q.2 e
    let occurs (A : Shape) (ω : Bond → Bool) := ∃ u ∈ A.1, cluster ω u = (A.1 : Set Site)
    let coeff (s t : ℝ≥0) (A D : Shape) :=
      D.1.card / (A.1.card : ℝ) *
      ((law s t) {q | occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1}).toReal /
      ((percolationMeasure L t) {ω | occurs A ω}).toReal
    let back (s t : ℝ≥0) (f : Shape → ℂ) (A : Shape) := ∑' D, (coeff s t A D : ℂ) * f D
    let diff k A C := back βs β (fun E => mixed β k E C) A - mixed β k A C
    ∀ A C : Shape,
      (∀ z : Site,
        let Δ := (∑' D, ((coeff βs β A D / D.1.card : ℝ) : ℂ) *
            markedContactKernel L β (fun _ _ _ _ => 1) D.1 (shift C z).1) -
          ((1 / A.1.card : ℝ) : ℂ) * markedContactKernel L β (fun _ _ _ _ => 1) A.1 (shift C z).1
        Δ.im = 0 ∧ 0 ≤ Δ.re) →
      ∀ k, ‖diff k A C‖ ≤ (diff 0 A C).re := by
  intro Site Shape shift term mixed law present occurs coeff back diff A C hpos
  set κ : Shape → Site → ℂ := fun D z =>
    markedContactKernel L β (fun _ _ _ _ => 1) D.1 (shift C z).1 with hκ
  have hK := fun k => (mixed_contact_translation_kernel_bound hL hst hβ k).1
  have hsk : ∀ k D, Summable fun z => mFourier z k * κ D z := fun k D => (hK k D C).1
  -- the finite support of the coefficients
  set s := (finite_subshapes A).toFinset with hs
  have hc0 : ∀ D, D ∉ s → coeff βs β A D = 0 := by
    intro D hD
    have hsub : ¬ D.1 ⊆ A.1 := by simpa [hs] using hD
    have hempty : {q : (Bond → Bool) × (Bond → Bool) |
        occurs A (present q) ∧ occurs D q.1 ∧ D.1 ⊆ A.1} = ∅ := by
      ext q; simp [hsub]
    simp only [coeff, hempty, measure_empty, ENNReal.toReal_zero, mul_zero, zero_div]
  set r : ℝ := chiReal L β * C.1.card with hr
  have hr0 : 0 ≤ r := mul_nonneg ENNReal.toReal_nonneg (Nat.cast_nonneg _)
  set h : Site → ℂ := fun z => (∑ D ∈ s, ((coeff βs β A D / D.1.card : ℝ) : ℂ) * κ D z) -
    ((1 / A.1.card : ℝ) : ℂ) * κ A z with hh
  have hΔ : ∀ z, (h z).im = 0 ∧ 0 ≤ (h z).re := by
    intro z
    have := hpos z
    simp only at this
    rwa [tsum_eq_sum (s := s) (fun D hD => by rw [hc0 D hD]; simp)] at this
  have hform : ∀ k, diff k A C = (∑' z, mFourier z k * h z) / ((r : ℝ) : ℂ) := by
    intro k
    have hsum : (∑' z, mFourier z k * h z) =
        (∑ D ∈ s, ((coeff βs β A D / D.1.card : ℝ) : ℂ) * ∑' z, mFourier z k * κ D z) -
          ((1 / A.1.card : ℝ) : ℂ) * ∑' z, mFourier z k * κ A z := by
      have h1 : (fun z => mFourier z k * h z) = fun z =>
          (∑ D ∈ s, ((coeff βs β A D / D.1.card : ℝ) : ℂ) * (mFourier z k * κ D z)) -
            ((1 / A.1.card : ℝ) : ℂ) * (mFourier z k * κ A z) := by
        funext z
        simp only [hh, mul_sub, Finset.mul_sum]
        congr 1
        · exact Finset.sum_congr rfl fun D _ => by ring
        · ring
      rw [h1, Summable.tsum_sub (summable_sum fun D _ => (hsk k D).mul_left _)
        ((hsk k A).mul_left _), Summable.tsum_finsetSum fun D _ => (hsk k D).mul_left _,
        tsum_mul_left]
      congr 1
      exact Finset.sum_congr rfl fun D _ => tsum_mul_left
    rw [hsum]
    show (∑' D, (coeff βs β A D : ℂ) * mixed β k D C) - mixed β k A C = _
    rw [tsum_eq_sum (s := s) (fun D hD => by rw [hc0 D hD]; simp), sub_div, Finset.sum_div]
    simp only [mixed, term, hr]
    congr 1
    · refine Finset.sum_congr rfl fun D _ => ?_
      push_cast
      ring
    · push_cast
      ring
  have hsh : Summable h := by
    have h0 : ∀ D, Summable (κ D) := fun D => by simpa [mFourier_apply_zero] using hsk 0 D
    exact (summable_sum fun D _ => (h0 D).mul_left _).sub ((h0 A).mul_left _)
  have hnorm : ∀ z, ‖h z‖ = (h z).re := by
    intro z
    have hz : h z = ((h z).re : ℂ) := Complex.ext (by simp) (by simp [(hΔ z).1])
    rw [hz, Complex.norm_real, Real.norm_of_nonneg (hΔ z).2, Complex.ofReal_re]
  intro k
  rw [hform k, hform 0]
  simp only [mFourier_apply_zero, one_mul]
  rw [Complex.div_ofReal_re, norm_div, Complex.norm_real, Real.norm_of_nonneg hr0,
    Complex.re_tsum hsh]
  refine div_le_div_of_nonneg_right ?_ hr0
  have hn : Summable fun z => ‖mFourier z k * h z‖ := by
    refine Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun z => ?_) hsh.norm
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) ((ContinuousMap.norm_coe_le_norm (mFourier z) k).trans mFourier_norm.le)
  calc ‖∑' z, mFourier z k * h z‖ ≤ ∑' z, ‖mFourier z k * h z‖ := norm_tsum_le_tsum_norm hn
    _ ≤ ∑' z, ‖h z‖ := by
        refine Summable.tsum_le_tsum (fun z => ?_) hn hsh.norm
        rw [norm_mul]
        exact mul_le_of_le_one_left (norm_nonneg _) ((ContinuousMap.norm_coe_le_norm (mFourier z) k).trans mFourier_norm.le)
    _ = ∑' z, (h z).re := by simp_rw [hnorm]

end Z6.Auxiliary2341
