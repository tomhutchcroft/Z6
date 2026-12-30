module

public import Mathlib
public import Z6.Proofs.TwoFrequencyMarkedCycleProfileAux3
import all Z6.Proofs.WideBallTraceWordExpansionAux
import all Z6.Proofs.WideBallTraceWordExpansion
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux4
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux5
import all Z6.Proofs.TwoFrequencyMarkedCycleProfileAux6
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.MixedContactTranslationKernelBound
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.PositiveTwoContactKernelAndBoundaryAux
import all Z6.Defs.Sec6
import Z6.Proofs.MarkedRowCrudeSquareBound

/-!
# Telescoping of cyclic trace words

The difference of two weighted cyclic traces is the sum, over the first position at which the
words differ, of mixed words.
-/

public section

open scoped NNReal ENNReal

namespace Z6.Auxiliary2984.TwoFrequencyMarkedCycleProfile

open MeasureTheory UnitAddTorus Classical
open scoped Pointwise ComplexConjugate
open Auxiliary2974.WideBallTraceWordExpansion (Cov Bdd Op mask cm capWeight sandwich)
open Auxiliary1208 (Freq Shape)
variable {m L : ℕ} [NeZero m] {β : ℝ≥0}
noncomputable section

private def arc (i : Fin (2*m)) (p k : Freq) (j : Fin m) :=
  if j ∈ Finset.Iio (Auxiliary170.half i) then p+k else p

private def incoming (i : Fin (2*m)) (p k : Freq) (j : Fin m) :=
  if j ≠ 0 ∧ j ≤ Auxiliary170.half i then p+k else p

private theorem incoming_next (i : Fin (2*m)) (p k : Freq) (j : Fin m) :
    incoming i p k (j+1) = arc i p k j := by
  have hh : (j+1 ≠ 0 ∧ j+1 ≤ Auxiliary170.half i) ↔ j < Auxiliary170.half i := by
    cases m with
    | zero => exact Fin.elim0 j
    | succ m =>
      rw [← Fin.val_ne_iff, Fin.val_zero, Fin.le_def, Fin.lt_def, Fin.val_add_one]
      split <;> simp_all only [Fin.ext_iff,Fin.val_last] <;> omega
  simp only [incoming, arc, Finset.mem_Iio, hh]

private def evenAmp (L : ℕ) (β : ℝ≥0) (R : ℝ) (a : Fin m → ℕ) (i : Fin (2*m))
    (k : Freq) (j : Fin m) (A : Shape) : ℂ :=
  cm L β R (a j) A.val * (if j = 0 then conj (fourierMark k A.val) else 1) *
    (if j = Auxiliary170.half i ∧ (ContactGraph.cycle m).odd i = false then fourierMark k A.val else 1)

private def oddAmp (L : ℕ) (β : ℝ≥0) (R : ℝ) (b : Fin m → ℕ) (i : Fin (2*m))
    (k : Freq) (j : Fin m) (E : Finset Site) : ℂ :=
  cm L β R (b j) E *
    (if j = Auxiliary170.half i ∧ (ContactGraph.cycle m).odd i = true then fourierMark k E else 1)

private def rows (L : ℕ) (β : ℝ≥0) (D : ℝ≥0∞) (R : ℝ) (a b : Fin m → ℕ)
    (i : Fin (2*m)) (k : Freq) (t : Fin m → ℕ → ℝ≥0) (p : Freq) (j : Fin m) :=
  mask L β D (evenAmp L β R a i k j)
    (shapeBlock L β (arc i p k j) (oddAmp L β R b i k j) (t j))

private theorem evenAmp_le {R : ℝ} (hR : 0 ≤ R) (a : Fin m → ℕ) (i : Fin (2*m))
    (k : Freq) (j : Fin m) (A : Shape) :
    ‖evenAmp L β R a i k j A‖ ≤ R ^ a j := by
  unfold evenAmp
  rw [norm_mul, norm_mul]
  refine (mul_le_of_le_one_right (by positivity) ?_).trans
    ((mul_le_of_le_one_right (norm_nonneg _) ?_).trans
      (Auxiliary2974.WideBallTraceWordExpansion.cm_le hR _ _))
  · split_ifs <;> first | exact Auxiliary265.norm_fourierMark_le .. | simp
  · split_ifs <;> simp [Auxiliary265.norm_fourierMark_le]

omit [NeZero m] in
private theorem oddAmp_le {R : ℝ} (hR : 0 ≤ R) (b : Fin m → ℕ) (i : Fin (2*m))
    (k : Freq) (j : Fin m) (E : Finset Site) :
    ‖oddAmp L β R b i k j E‖ ≤ R ^ b j := by
  unfold oddAmp cm
  rw [norm_mul, ← Auxiliary2974.WideBallTraceWordExpansion.capWeight_cast]
  refine (mul_le_of_le_one_right (norm_nonneg _) ?_).trans ?_
  · split_ifs <;> first | exact Auxiliary265.norm_fourierMark_le .. | simp
  rw [Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (Auxiliary2974.WideBallTraceWordExpansion.capWeight_le hR _ _)).trans_eq
      (ENNReal.toReal_ofReal (pow_nonneg hR _))

private theorem trace_rows (L : ℕ) (β : ℝ≥0) (D : ℝ≥0∞) (R : ℝ) (a b : Fin m → ℕ)
    (i : Fin (2*m)) (k : Freq) (t : Fin m → ℕ → ℝ≥0) (p : Freq) :
    let ga j (A : Finset Site) := if boundaryOverlapWeight L β A ≤ D then capWeight L β R (a j) A else 0
    let gb j (A : Finset Site) := capWeight L β R (b j) A
    (∑' A : Fin m → Shape, ∏ j, (shapeWeight L β (A j) : ℂ) *
      phaseKernel L β i k t ga gb p j (A j) (A (j+1))) =
    ∑' A : Fin m → Shape, ∏ j, (shapeWeight L β (A j) : ℂ) *
      rows L β D R a b i k t p j (A j) (A (j+1)) := by
  intro ga gb
  refine tsum_congr fun A => ?_
  by_cases h : ∀ j, boundaryOverlapWeight L β (A j).val ≤ D
  · refine Finset.prod_congr rfl fun j _ => ?_
    simp only [phaseKernel, ga, gb, h, ite_true, Auxiliary2974.WideBallTraceWordExpansion.capWeight_cast,
      rows, mask, sandwich, and_self, evenAmp, arc, cm, shapeBlock]
    rfl
  push Not at h
  obtain ⟨j,hj⟩ := h
  have hn := not_le.mpr hj
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [phaseKernel,ga,hn]),
    Finset.prod_eq_zero (Finset.mem_univ j) (by simp [rows,mask,sandwich,hn])]

omit [NeZero m] in
private def delta (i : Fin (2*m)) (k : Freq) (j : Fin m) :=
  if j = Auxiliary170.half i ∧ (ContactGraph.cycle m).odd i = true then k else 0

omit [NeZero m] in
private theorem oddAmp_cov (R : ℝ) (b : Fin m → ℕ) (i : Fin (2*m)) (k : Freq) (j : Fin m)
    (E : Finset Site) (z : Site) :
    oddAmp L β R b i k j (z +ᵥ E) = mFourier z (delta i k j) * oddAmp L β R b i k j E := by
  have hx : fourierMark k (z +ᵥ E : Finset Site) = mFourier z k * fourierMark k E := by
    rw [Finset.coe_vadd_finset]
    exact Auxiliary265.isCovariant_fourierMark k E E.finite_toSet z
  have hc : cm L β R (b j) (z +ᵥ E) = cm L β R (b j) E := by
    simp [cm,normalizedVolume]
  simp only [oddAmp, hc, hx, delta]
  split_ifs
  · ring
  · rw [fourier_at_zero,one_mul]

private theorem evenAmp_cov (R : ℝ) (a : Fin m → ℕ) (i : Fin (2*m)) (p k : Freq) (j : Fin m)
    (A : Shape) (z : Site) :
    evenAmp L β R a i k j (shiftShape A z) * mFourier z (delta i k j + arc i p k j) =
      mFourier z (incoming i p k j) * evenAmp L β R a i k j A := by
  have hx : fourierMark k (shiftShape A z).val = mFourier z k * fourierMark k A.val := by
    rw [shiftShape, Finset.coe_vadd_finset]
    exact Auxiliary265.isCovariant_fourierMark k _ A.val.finite_toSet z
  have hc : cm L β R (a j) (shiftShape A z).val = cm L β R (a j) A.val := by
    simp [cm,shiftShape,normalizedVolume]
  have hunit : conj (mFourier z k) * mFourier z k = 1 := by
    rw [← mFourier_neg, ← mFourier_add, neg_add_cancel, mFourier_zero]
    rfl
  simp only [evenAmp,hc,hx,map_mul,arc,Finset.mem_Iio,delta,incoming]
  rcases lt_trichotomy j (Auxiliary170.half i) with h|h|h
  · simp only [h, h.ne, h.le, false_and, ite_false, ite_true, zero_add, and_true, char_add]
    by_cases hj : j = 0
    · simp only [hj, ne_eq,not_true_eq_false,ite_true,ite_false,mul_one]
      linear_combination (cm L β R (a 0) A.val * conj (fourierMark k A.val) * mFourier z p) * hunit
    · simp only [hj,ne_eq,not_false_eq_true,ite_true,ite_false,char_add]; ring
  · simp only [h, lt_self_iff_false, ite_false, true_and,le_refl,and_true]
    cases (ContactGraph.cycle m).odd i <;> by_cases hj : Auxiliary170.half i = 0 <;>
      simp only [hj, ne_eq, not_true_eq_false,not_false_eq_true, Bool.false_eq_true,
        Bool.true_eq_false, ite_true,ite_false,zero_add,char_add,mul_one]
    · linear_combination (cm L β R (a 0) A.val * conj (fourierMark k A.val) * fourierMark k A.val * mFourier z p) * hunit
    · ring
    · linear_combination (cm L β R (a 0) A.val * conj (fourierMark k A.val) * mFourier z p) * hunit
    · ring
  · have hj : j ≠ 0 := (lt_of_le_of_lt (Fin.zero_le _) h).ne'
    simp only [not_le.mpr h,h.ne',not_lt.mpr h.le,hj,false_and,and_false,ite_false,zero_add]
    ring

private theorem rows_cov (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (D : ℝ≥0∞) {R : ℝ} (hR : 0 ≤ R) (a b : Fin m → ℕ) (i : Fin (2*m)) (p k : Freq)
    (t : Fin m → ℕ → ℝ≥0) (ht : ∀ j n, t j n ≤ 1) (j : Fin m) :
    Cov (incoming i p k j) (rows L β D R a b i k t p j) := by
  intro A z C
  have h := shapeBlock_shift hL hb (arc i p k j) (delta i k j) (oddAmp L β R b i k j) _ (ht j)
    (d := ENNReal.ofReal (R^b j)) ENNReal.ofReal_ne_top
    (fun E => by rw [← ofReal_norm]; exact ENNReal.ofReal_le_ofReal (oddAmp_le hR b i k j E))
    (oddAmp_cov R b i k j) A C z 0
  rw [Auxiliary77.shift_zero, neg_zero, mFourier_zero] at h
  have he : Auxiliary77.shift A z = shiftShape A z :=
    Subtype.ext (Auxiliary2975.PositiveTwoContactKernelAndBoundary.shifted A z).symm
  rw [he] at h
  change rows L β D R a b i k t p j (shiftShape A z) C = _
  have hg : boundaryOverlapWeight L β (shiftShape A z).val ≤ D ↔ boundaryOverlapWeight L β A.val ≤ D :=
    Auxiliary2974.WideBallTraceWordExpansion.good_shift .. 
  simp only [rows, mask, sandwich, hg, h, ContinuousMap.one_apply, mul_one]
  split_ifs
  · rw [← mul_assoc, evenAmp_cov,mul_assoc]
  · rw [mul_zero]

open Auxiliary2974.WideBallTraceWordExpansion (square_le)
private theorem complex_marked_square {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) {D : ℝ≥0∞}
    (good : Shape → Prop)
    (hop : ∀ v, ShapeCovariant 0 v → (∃ N ≥ (0 : ℝ), ∀ A, ‖v A‖ ≤ N) → squareSize (shapeWeight L β) v < ⊤ →
      squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β) (sandwich good (fun _ => 1) (Auxiliary77.kernel L β 0)) v) ≤
        D^2 * squareSize (shapeWeight L β) v) (f : Finset Site → ℂ) {M : ℝ} (hM : 0 ≤ M) (hf : ∀ E, ‖f E‖ ≤ M)
    (t : ℕ → ℝ≥0) (ht : ∀ k, t k ≤ 1) (v : Shape → ℂ) (hv : ShapeCovariant θ v) {N : ℝ} (hN : 0 ≤ N) (hvN : ∀ A, ‖v A‖ ≤ N)
    (hvfin : squareSize (shapeWeight L β) v < ⊤) :
    squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β)
      (sandwich good (fun _ => 1) (shapeBlock L β θ f t)) v) ≤
      (ENNReal.ofReal M * D) ^ 2 * squareSize (shapeWeight L β) v := by
  let w := shapeWeight L β
  let Abs (A : Shape) := (‖v A‖ : ℂ)
  have hAbs (A : Shape) : ‖Abs A‖ = ‖v A‖ := by simp [Abs]
  have hAbsE (A : Shape) : ‖Abs A‖ₑ = ‖v A‖ₑ := by simp only [← ofReal_norm, hAbs]
  have hAbsS : squareSize w Abs = squareSize w v := by simp only [squareSize, hAbsE]
  have hcov : ShapeCovariant 0 Abs := by
    intro A z
    simp only [Abs, hv A z, fourier_at_zero, one_mul, norm_mul, Auxiliary77.phase_norm]
  have hS := hop Abs hcov ⟨N, hN, fun A => (hAbs A).trans_le (hvN A)⟩ (hAbsS.symm ▸ hvfin)
  rw [hAbsS] at hS
  refine (square_le w _ _ hM ?_).trans ((mul_le_mul_right hS _).trans_eq (by rw [mul_pow, mul_assoc]))
  intro A
  let B := sandwich good (fun _ => 1) (Auxiliary77.kernel L β 0)
  let K := sandwich good (fun _ => 1) (shapeBlock L β θ f t)
  have hB (C : Shape) : ‖K A C‖ ≤ M * (B A C).re ∧ 0 ≤ (B A C).re ∧
      B A C = ((B A C).re : ℂ) := by
    by_cases h : good A ∧ good C
    · rw [show K A C = shapeBlock L β θ f t A C from (ite_eq_left h).trans (one_mul _),
        show B A C = Auxiliary77.kernel L β 0 A C from (ite_eq_left h).trans (one_mul _)]
      refine ⟨(shapeBlock_domination hL hb θ A C f t ht hM hf).1, ?_⟩
      simp only [Auxiliary77.kernel, fourier_at_zero, one_mul, ← Complex.ofReal_tsum,
        ← Complex.ofReal_inv, ← Complex.ofReal_mul, Complex.ofReal_re, and_true]
      have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hb)
      exact mul_nonneg (by positivity) (tsum_nonneg fun _ => Auxiliary77.contact_nonneg ..)
    · simp [B, K, sandwich, h]
  have hF (C : Shape) : 0 ≤ w C * (B A C).re * ‖v C‖ := mul_nonneg (mul_nonneg ENNReal.toReal_nonneg (hB C).2.1) (norm_nonneg _)
  have hbound (C : Shape) : w C * (B A C).re * ‖v C‖ ≤ w C * (flowG L β ^ 2)⁻¹ * N := by
    have h := (shapeBlock_domination hL hb 0 A C (fun _ => 1) (fun _ => 1)
      (fun _ => le_rfl) zero_le_one (fun _ => by simp)).2
    rw [shapeBlock_one hb] at h
    have hcut : ‖B A C‖ ≤ (flowG L β ^ 2)⁻¹ := by
      by_cases hg : good A ∧ good C
      · simpa [B, sandwich, hg, one_div] using h
      · simp [B, sandwich, hg]
        positivity
    have hh : ‖B A C‖ = (B A C).re := by
      rw [show ‖B A C‖ = ‖((B A C).re : ℂ)‖ from congrArg norm (hB C).2.2, Complex.norm_real, Real.norm_of_nonneg (hB C).2.1]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (hh ▸ hcut) ENNReal.toReal_nonneg)
      (hvN C) (norm_nonneg _) (by positivity)
  have hsum := ((shapeWeight_sum hb).summable.mul_right _ |>.mul_right N).of_nonneg_of_le hF hbound
  have hnorm (C : Shape) : ‖(w C : ℂ) * K A C * v C‖ ≤ M * (w C * (B A C).re * ‖v C‖) := by
    simp only [norm_mul, Complex.norm_real, Real.norm_of_nonneg (show 0 ≤ w C from ENNReal.toReal_nonneg)]
    calc
      _ ≤ w C * (M * (B A C).re) * ‖v C‖ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hB C).1 ENNReal.toReal_nonneg) (norm_nonneg _)
      _ = _ := by ring
  have hsum' := (hsum.mul_left M).of_nonneg_of_le (fun _ => norm_nonneg _) hnorm
  have heq : Auxiliary77.operate w B Abs A = ((∑' C, w C * (B A C).re * ‖v C‖ : ℝ) : ℂ) := by
    rw [Auxiliary77.operate, Complex.ofReal_tsum]
    refine tsum_congr fun C => ?_
    simp only [Complex.ofReal_mul, Abs]
    rw [← (hB C).2.2]
  rw [heq, Complex.norm_real, Real.norm_of_nonneg (tsum_nonneg hF), ← tsum_mul_left]
  exact (norm_tsum_le_tsum_norm hsum').trans (hsum'.tsum_le_tsum hnorm (hsum.mul_left M))

private theorem rows_bdd (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (D : ℝ≥0∞) {R : ℝ} (hR : 0 ≤ R) (a b : Fin m → ℕ) (i : Fin (2*m)) (p k : Freq)
    (t : Fin m → ℕ → ℝ≥0) (ht : ∀ j n, t j n ≤ 1) (j : Fin m) :
    Bdd (rows L β D R a b i k t p j) := by
  refine Auxiliary2974.WideBallTraceWordExpansion.Bdd.masked ?_ D (pow_nonneg hR (a j)) (evenAmp_le hR a i k j)
  exact ⟨R^b j / flowG L β^2, by positivity, fun A C =>
    (shapeBlock_domination hL hb _ A C _ _ (ht j) (pow_nonneg hR _) (oddAmp_le hR b i k j)).2⟩

private theorem rows_op (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (D : ℝ≥0∞) {R : ℝ} (hR : 0 ≤ R) (a b : Fin m → ℕ) (i : Fin (2*m)) (p k : Freq)
    (t : Fin m → ℕ → ℝ≥0) (ht : ∀ j n, t j n ≤ 1) (j : Fin m) {d : ℝ}
    (h0 : Op L β 0 (mask L β D (fun _ => 1) (Auxiliary77.kernel L β 0)) d) :
    Op L β (arc i p k j) (rows L β D R a b i k t p j) (R^(a j+b j)*d) := by
  let F := shapeBlock L β (arc i p k j) (oddAmp L β R b i k j) (t j)
  let K := mask L β D (fun _ => 1) F
  have he : rows L β D R a b i k t p j = mask L β D (evenAmp L β R a i k j) K := by
    funext A C; simp only [rows,K,F,mask,sandwich]; split_ifs <;> simp
  intro v hv hn hs
  rw [he,pow_add,mul_assoc,ENNReal.ofReal_mul (pow_nonneg hR _),ENNReal.ofReal_mul (pow_nonneg hR _)]
  refine Auxiliary2974.WideBallTraceWordExpansion.sandwich_square _
    (Auxiliary2974.WideBallTraceWordExpansion.good_shift L β D) _ K (pow_nonneg hR _) (evenAmp_le hR a i k j) ?_ v hv hn hs
  rintro u hu ⟨N,hN,hn⟩ hs
  exact complex_marked_square hL hb _ _ h0 _ (pow_nonneg hR _) (oddAmp_le hR b i k j) _ (ht j) u hu hN hn hs

private theorem ordinary_row (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (D : ℝ≥0∞) (R : ℝ) (a b : Fin m → ℕ) (i : Fin (2*m)) (p k : Freq)
    (t : Fin m → ℕ → ℝ≥0) (j : Fin m) (hj : j ≠ Auxiliary170.half i)
    (hbj : b j = 0) (ht : ∀ n, t j n = 1) :
    rows L β D R a b i k t p j =
      mask L β D (evenAmp L β R a i k j) (Auxiliary77.kernel L β (arc i p k j)) := by
  have hx : oddAmp L β R b i k j = fun _ => 1 := by funext E; simp [oddAmp,hj,cm,hbj]
  rw [rows, hx, show t j = fun _ => 1 from funext ht,
    show shapeBlock L β (arc i p k j) (fun _ => 1) (fun _ => 1) = Auxiliary77.kernel L β (arc i p k j)
      from funext fun A => funext fun C => shapeBlock_one hb _ A C]

private theorem product_trace (hb : (β : ℝ≥0∞) < criticalIntensity L) (hm : 2 ≤ m)
    (θ : Fin m → Freq) (K : Fin m → Shape → Shape → ℂ) (hk : ∀ j, Bdd (K j) ∧ Cov (θ j) (K j))
    (j : Fin m) (D : Fin m → ℝ) (hD : ∀ i, 0 ≤ D i) (r H : Fin m → ℝ≥0∞)
    (hr : ∀ i, r i ≠ ⊤)
    (hop : ∀ i v, ShapeCovariant (θ (i+1)) v → (∃ N ≥ (0 : ℝ), ∀ A, ‖v A‖ ≤ N) →
      squareSize (shapeWeight L β) v < ⊤ →
      squareSize (shapeWeight L β) (Auxiliary77.operate (shapeWeight L β) (K i) v) ≤
        (ENNReal.ofReal (D i) * r i)^2 * squareSize (shapeWeight L β) v)
    (hhs : ∀ i ∈ ({j,j+1} : Finset (Fin m)),
      kernelEnergy (shapeWeight L β) (K i) < ⊤ ∧
      kernelEnergy (shapeWeight L β) (K i) ^ (1/2 : ℝ) ≤ ENNReal.ofReal (D i) * H i) :
    ‖∑' A : Fin m → Shape, ∏ i, (shapeWeight L β (A i) : ℂ) * K i (A i) (A (i+1))‖ₑ ≤
      ENNReal.ofReal (∏ i, D i) * (H (j+1) * H j * ∏ i ∈ (Finset.univ.erase j).erase (j+1), r i) := by
  choose B hB h using fun i => (hk i).1
  have hK i x y : ‖K i x y‖ ≤ ∑ i, B i :=
    (h i x y).trans (Finset.single_le_sum (fun q _ => hB q) (Finset.mem_univ _))
  let w := shapeWeight L β
  have hc (γ : Freq) (J H : Shape → Shape → ℂ) (h : Cov γ J) : Cov γ (kernelCompose w J H) := by
    intro A z C
    rw [kernelCompose, ← tsum_mul_left]
    exact tsum_congr fun X => by rw [h]; ring
  have hd : j+1 ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨by
    intro hf
    have hz : (1 : Fin m) = 0 := add_left_cancel (a := j) (by simpa only [add_zero] using hf)
    have := congrArg Fin.val hz
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)] at this, Finset.mem_univ _⟩
  have hh := hhs j (by simp)
  have he := adjacent_trace hm w (fun _ => ENNReal.toReal_nonneg) (shapeWeight_sum hb)
    Cov ShapeCovariant hc (fun _ _ g C A z => g A z C) θ K (fun i => (hk i).2)
    _ (Finset.sum_nonneg fun i _ => hB i) hK j (fun i => ENNReal.ofReal (D i) * r i)
    (fun i => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hr i)) hop hh.1
  refine he.trans ((mul_le_mul_left (mul_le_mul' (hhs (j+1) (by simp)).2 hh.2) _).trans_eq ?_)
  rw [Finset.prod_mul_distrib, ← Finset.prod_erase_mul _ D (Finset.mem_univ j),
    ← Finset.prod_erase_mul _ D hd, ENNReal.ofReal_mul (mul_nonneg
      (Finset.prod_nonneg fun _ _ => hD _) (hD _)), ENNReal.ofReal_mul (Finset.prod_nonneg fun _ _ => hD _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => hD _)]
  ac_rfl

private theorem ker_finite (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) :
    kernelEnergy (shapeWeight L β) (Auxiliary77.kernel L β θ) ≤ ENNReal.ofReal (1 / flowG L β^2)^2 := by
  have hp : (∑' A, ENNReal.ofReal (shapeWeight L β A)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ => ENNReal.toReal_nonneg) (shapeWeight_sum hb).summable,
      (shapeWeight_sum hb).tsum_eq, ENNReal.ofReal_one]
  have h (A C : Shape) : ‖Auxiliary77.kernel L β θ A C‖ₑ ≤ ENNReal.ofReal (1 / flowG L β ^ 2) := by
    rw [← ofReal_norm, ← shapeBlock_one hb]
    exact ENNReal.ofReal_le_ofReal
      (shapeBlock_domination hL hb θ A C _ _ (fun _ => le_rfl) zero_le_one (fun _ => by simp)).2
  unfold kernelEnergy
  refine (tsum_le_tsum fun A => tsum_le_tsum fun C => mul_le_mul_right (pow_le_pow_left' (h A C) 2) _).trans_eq ?_
  simp only [mul_assoc, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right,hp,one_mul]

open Auxiliary2974.WideBallTraceWordExpansion (Kernel terms rate choose_cut wt energy)

private theorem mixed_cyclic (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Fin m → Freq) (hm : 2 ≤ m)
    (K : Fin m → Kernel) (hk : ∀ i, Bdd (K i) ∧ Cov (θ i) (K i)) :
    Summable (terms L β K) ∧ ∀ (P S : Finset (Fin m)), m+698 ≤ 2*P.card → S.Nonempty →
      ∀ (D : Fin m → ℝ) (e U y : ℝ), (∀ i, 0 ≤ D i) → 0 ≤ e → e ≤ 1 → 1 ≤ U → 0 ≤ y → y ≤ 1 →
      (∀ i, Op L β (θ (i+1)) (K i) (D i * rate e (i ∈ P) (i ∈ S)) ∧ (i ∈ P →
        energy L β (K i) ≤ ENNReal.ofReal (D i * if i ∈ S then U else y)^2)) →
      ‖∑' A, terms L β K A‖ₑ ≤ ENNReal.ofReal ((∏ i, D i) * (y^2*e + U^2*(e^2)^347)) := by
  choose B hB h using fun i => (hk i).1
  have hr (i x y) : ‖K i x y‖ ≤ ∑ i, B i := (h i x y).trans (Finset.single_le_sum (fun j _ => hB j) (Finset.mem_univ _))
  let w := wt L β
  have hn (A) : 0 ≤ w A := ENNReal.toReal_nonneg
  have hw : HasSum w 1 := shapeWeight_sum hb
  refine ⟨(bounded_cycle_summable w hn hw.summable K _ hr).of_norm, ?_⟩
  intro P S hp hs D e U y hD he he1 hu hy hy1 ho
  obtain ⟨j,hj,hj',hcut⟩ := choose_cut P S hp hs he he1 hu hy hy1
  let r i := rate e (i ∈ P) (i ∈ S)
  let b (i : Fin m) := if i ∈ S then U else y
  have hb' i : 0 ≤ b i := by dsimp [b]; split_ifs <;> linarith
  have hc (γ : Freq) (J H : Kernel) (h : Cov γ J) : Cov γ (kernelCompose w J H) := by
    intro A z C; rw [kernelCompose, ← tsum_mul_left]
    exact tsum_congr fun X => by rw [h]; ring
  have hh (i) (hi : i ∈ P) :
      Auxiliary170.halfPow (energy L β (K i)) ≤ ENNReal.ofReal (D i * b i) :=
    (ENNReal.rpow_le_rpow ((ho i).2 hi) (by norm_num : (0:ℝ) ≤ 1/2)).trans_eq
      (by rw [← ENNReal.rpow_natCast_mul]; norm_num [b])
  have hd : j+1 ∈ Finset.univ.erase j := Finset.mem_erase.mpr ⟨by
    intro hf
    have hz : (1 : Fin m) = 0 := add_left_cancel (a := j) (by simpa only [add_zero] using hf)
    have := congrArg Fin.val hz
    simp [Nat.mod_eq_of_lt (show 1 < m by omega)] at this, Finset.mem_univ _⟩
  have hh' := adjacent_trace hm w hn hw Cov ShapeCovariant hc (fun _ _ h C A z => h A z C)
    θ K (fun i => (hk i).2) _ (Finset.sum_nonneg fun i _ => hB i) hr j
    (fun i => ENNReal.ofReal (D i * r i)) (fun _ => ENNReal.ofReal_ne_top) (fun i => (ho i).1)
    (((ho j).2 hj).trans_lt (ENNReal.pow_lt_top ENNReal.ofReal_lt_top))
  refine hh'.trans ((mul_le_mul_left (mul_le_mul' (hh _ hj') (hh _ hj)) _).trans ?_)
  refine le_trans ?_ (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hcut (Finset.prod_nonneg fun i _ => hD i)))
  have hr' i : 0 ≤ r i := by dsimp [r,rate]; split_ifs <;> positivity
  rw [← ENNReal.ofReal_prod_of_nonneg (fun i _ => mul_nonneg (hD i) (hr' i)), ← ENNReal.ofReal_mul (mul_nonneg (hD _) (hb' _)),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (hD _) (hb' _)) (mul_nonneg (hD _) (hb' _))),
    Finset.prod_mul_distrib, ← Finset.prod_erase_mul _ D (Finset.mem_univ j), ← Finset.prod_erase_mul _ D hd]
  exact le_of_eq (congrArg ENNReal.ofReal (by dsimp [r,b]; ac_rfl))

end
end Z6.Auxiliary2984.TwoFrequencyMarkedCycleProfile
