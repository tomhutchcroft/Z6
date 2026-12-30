module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.SquareDiagram
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStops
import all Z6.Proofs.ContinuityAndNonattainmentOfCoarseStopsAux
import all Z6.Proofs.ProjectedAttachmentOperatorTransportAux
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Proofs.CoarseOperatorStopsStrictAux
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.CommonBoundaryWeightForm
import Z6.Proofs.AlternatingExposureBoundaryIdentityAux

/-!
# Endpoint rows of long alternating runs

We use weighted columns in the anchored Hilbert space to estimate the powers defined on the
unanchored, volume-biased shape law.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6
namespace Auxiliary2974
namespace LongAlternatingRunRowBounds

open Auxiliary1208 (Site Shape prob prob_total prob_ne_top)
open Auxiliary386
open scoped lp

noncomputable section

variable {L : ℕ} {β : ℝ≥0}

private def term (L : ℕ) (β : ℝ≥0) (θ : Freq) (A C : Shape) (z : Site) :=
  mFourier z θ * markedContactKernel L β (fun _ _ _ _ => 1) A.1 (z +ᵥ C.1) /
    ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ)

private theorem term_contact (L : ℕ) (β : ℝ≥0) (θ : Freq) (A C : Shape) (z : Site) :
    term L β θ A C z = mFourier z θ * (Auxiliary77.contact L β A (Auxiliary77.shift C z) : ℂ) /
      ((flowG L β ^ 2 * chiReal L β * A.1.card * C.1.card : ℝ) : ℂ) := by
  rw [term, ← Auxiliary120.contact_eq, Auxiliary257.finset_vadd_eq_image]
  simp [Auxiliary77.shift, Finset.map_eq_image]

private theorem term_sum (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) (A C : Shape) :
    Summable (term L β θ A C) := by
  rw [funext (term_contact L β θ A C)]
  exact (Auxiliary77.contact_fourier_summable hb θ A C).div_const _

private theorem term_eq (L : ℕ) (β : ℝ≥0) (θ : Freq) (A C : Shape) :
    (∑' z, term L β θ A C z) = Auxiliary77.kernel L β θ A C := by
  simp_rw [term_contact]
  rw [tsum_div_const, Auxiliary77.kernel, div_eq_inv_mul]
private def weightC (L : ℕ) (β : ℝ≥0) (A : Shape) : ℂ := (prob L β A).toReal

private theorem weight_sum (hb : (β : ℝ≥0∞) < criticalIntensity L) :
    HasSum (fun A => ‖weightC L β A‖) 1 := by
  simp only [weightC, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  have ht := prob_total hb
  have h := (ENNReal.summable_toReal (ht.trans_ne ENNReal.one_ne_top)).hasSum
  rwa [← ENNReal.tsum_toReal_eq (prob_ne_top hb), ht, ENNReal.toReal_one] at h

private def step (L : ℕ) (β : ℝ≥0) (θ : Freq) (k : Shape → Shape → ℂ) (A C : Shape) :=
  ∑' S, weightC L β S * k A S * Auxiliary77.kernel L β θ S C

private def run (L : ℕ) (β : ℝ≥0) (θ : Freq) (j : ℕ) :=
  (step L β θ)^[j] (Auxiliary77.kernel L β θ)
private theorem run_zero (L : ℕ) (β : ℝ≥0) (θ : Freq) :
    run L β θ 0 = Auxiliary77.kernel L β θ := rfl
private theorem run_succ (L : ℕ) (β : ℝ≥0) (θ : Freq) (j : ℕ) :
    run L β θ (j + 1) = step L β θ (run L β θ j) := by
  rw [run, Function.iterate_succ_apply']; rfl

private def pt (b : PosSub L) (θ : Freq) : Point L := (b, θ)

private theorem cap (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) (A C : Shape) :
    ‖Auxiliary77.kernel L b θ A C‖ ≤ kernelCap L b := kernel_cap hL (pt b θ) A C

private def major (b : PosSub L) (j : ℕ) (S : Shape) :=
  ‖weightC L b S‖ * kernelCap L b ^ (j + 1) * kernelCap L b

private theorem major_sum (b : PosSub L) (j : ℕ) :
    HasSum (major b j) (kernelCap L b ^ (j + 1 + 1)) := by
  simpa only [one_mul, pow_succ _ (j + 1)] using!
    (((weight_sum b.property.2).mul_right (kernelCap L b ^ (j + 1))).mul_right (kernelCap L b))

private theorem run_bound (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) (j : ℕ) (A C : Shape) :
    ‖run L b θ j A C‖ ≤ kernelCap L b ^ (j + 1) ∧
    ∀ S, ‖weightC L b S * run L b θ j A S * Auxiliary77.kernel L b θ S C‖ ≤ major b j S := by
  induction j generalizing C with
  | zero =>
    have h (S : Shape) : ‖run L b θ 0 A S‖ ≤ kernelCap L b ^ (0 + 1) := by
      rw [run_zero, zero_add, pow_one]; exact cap hL b θ A S
    refine ⟨h C, fun S => ?_⟩
    rw [norm_mul, norm_mul, major]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h S) (norm_nonneg _)) (cap hL b θ S C)
      (norm_nonneg _) (by unfold kernelCap; positivity)
  | succ j ih =>
    have h (S : Shape) : ‖run L b θ (j + 1) A S‖ ≤ kernelCap L b ^ (j + 1 + 1) := by
      rw [run_succ, step]
      have hs := (major_sum b j).summable.of_nonneg_of_le (fun _ => norm_nonneg _) (ih S).2
      exact (norm_tsum_le_tsum_norm hs).trans (hasSum_le (ih S).2 hs.hasSum (major_sum b j))
    refine ⟨h C, fun S => ?_⟩
    rw [norm_mul, norm_mul, major]
    exact mul_le_mul (mul_le_mul_of_nonneg_left (h S) (norm_nonneg _)) (cap hL b θ S C)
      (norm_nonneg _) (by unfold kernelCap; positivity)

private theorem run_sum (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) (j : ℕ) (A C : Shape) :
    Summable fun S => weightC L b S * run L b θ j A S * Auxiliary77.kernel L b θ S C :=
  .of_norm ((major_sum b j).summable.of_nonneg_of_le (fun _ => norm_nonneg _)
    (run_bound hL b θ j A C).2)

private theorem continuous_run (hL : 1 ≤ L) (b : PosSub L) (j : ℕ) (A C : Shape) :
    Continuous (fun θ => run L b θ j A C) := by
  have hk (D E : Shape) : Continuous (fun θ => Auxiliary77.kernel L b θ D E) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact (kernel_at hL (fun _ hb => (susceptibility_lt_top hb).ne) b.property θ D E).comp
      (f := fun k : Freq => (b.val,k)) (continuousAt_const.prodMk_nhds continuousAt_id)
  induction j generalizing C with
  | zero => exact hk A C
  | succ j ih =>
    simp only [run_succ, step]
    exact continuous_tsum (fun S => (continuous_const.mul (ih S)).mul (hk S C))
      (major_sum b j).summable (fun S θ => (run_bound hL b θ j A C).2 S)

private theorem fourier_at_zero (z : Site) : mFourier z (0 : Freq) = 1 := by
  simp [mFourier]

private theorem abs_sum {ι : Type} {f g : ι → ℂ} (hf : Summable f) (hg : Summable g)
    (h : ∀ i, ‖f i‖ ≤ ‖g i‖ ∧ (‖g i‖ : ℂ) = g i) :
    ‖∑' i, f i‖ ≤ ‖∑' i, g i‖ ∧ (‖∑' i, g i‖ : ℂ) = ∑' i, g i := by
  have he : ((∑' i, ‖g i‖ : ℝ) : ℂ) = ∑' i, g i := by
    rw [Complex.ofReal_tsum]; exact tsum_congr fun i => (h i).2
  have hn : ‖∑' i, g i‖ = ∑' i, ‖g i‖ := by
    rw [← he, Complex.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  rw [hn]
  exact ⟨(norm_tsum_le_tsum_norm hf.norm).trans (hf.norm.tsum_le_tsum (fun i => (h i).1) hg.norm), he⟩

private theorem kernel_dom (b : PosSub L) (θ : Freq) (A C : Shape) :
    ‖Auxiliary77.kernel L b θ A C‖ ≤ ‖Auxiliary77.kernel L b 0 A C‖ ∧
    (‖Auxiliary77.kernel L b 0 A C‖ : ℂ) = Auxiliary77.kernel L b 0 A C := by
  rw [← term_eq, ← term_eq L b 0]
  refine abs_sum (term_sum b.property.2 ..) (term_sum b.property.2 ..) fun z => ?_
  have hx : 0 ≤ chiReal L b := (chiReal_pos (by simpa using b.property.2)).le
  simp only [term_contact, norm_div, norm_mul, Auxiliary77.phase_norm, fourier_at_zero,
    one_mul, Complex.norm_of_nonneg (Auxiliary77.contact_nonneg ..), Complex.norm_of_nonneg
      (show 0 ≤ flowG L b ^ 2 * chiReal L b * A.1.card * C.1.card by positivity),
    Complex.ofReal_div, le_refl, and_self]

private theorem run_dom (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) (j : ℕ) (A C : Shape) :
    ‖run L b θ j A C‖ ≤ ‖run L b 0 j A C‖ ∧
    (‖run L b 0 j A C‖ : ℂ) = run L b 0 j A C := by
  induction j generalizing C with
  | zero => exact kernel_dom b θ A C
  | succ j ih =>
    rw [run_succ, run_succ, step, step]
    refine abs_sum (run_sum hL b θ j A C) (run_sum hL b 0 j A C) fun S => ?_
    obtain ⟨hi, hi'⟩ := ih S
    obtain ⟨hk, hk'⟩ := kernel_dom b θ S C
    simp only [norm_mul, Complex.ofReal_mul, hi', hk', weightC,
      Complex.norm_of_nonneg ENNReal.toReal_nonneg, and_true]
    gcongr

private theorem move (L : ℕ) (β : ℝ≥0) (θ : Freq) (j : ℕ) (A C : Shape) (z : Site) :
    run L β θ j A (Auxiliary77.shift C z) = mFourier (-z) θ * run L β θ j A C := by
  have h (S : Shape) := Auxiliary77.kernel_translate L β θ S C 0 z
  simp only [Auxiliary77.shift_zero, zero_sub] at h
  cases j with
  | zero => exact h A
  | succ j =>
    rw [run_succ, step, step, ← tsum_mul_left]
    exact tsum_congr fun S => by rw [h]; ring

private def extend {E : Type} [Zero E] (f : Shape → E) : Set Site → E :=
  finLift fun A => if h : A.Nonempty then f ⟨A,h⟩ else 0
private theorem extend_val {E : Type} [Zero E] (f : Shape → E) (A : Shape) :
    extend f A.1 = f A := by simp [extend, finLift_coe, A.2]

private theorem anchored (b : PosSub L) (f : Shape → ℂ)
    (hf : ∀ S z, f (Auxiliary77.shift S z) = f S) {M : ℝ} (hm : ∀ S, ‖f S‖ ≤ M) :
    (∑' S, weightC L b S * f S) = ∑' S, (w L b S : ℂ) * f S := by
  have hb := b.property.2
  have hv : (∑' S, prob L b S * ‖extend f S.1‖ₑ) < ⊤ := by
    calc
      _ ≤ ∑' S, prob L b S * ENNReal.ofReal M := by
        refine tsum_le_tsum fun S => mul_le_mul_right ?_ _
        rw [extend_val, ← ofReal_norm]
        exact ENNReal.ofReal_le_ofReal (hm S)
      _ < ⊤ := by rw [ENNReal.tsum_mul_right, prob_total hb, one_mul]; exact ENNReal.ofReal_lt_top
  have hs : Summable (fun S : Shape => w L b S * ‖extend f S.1‖) :=
    ((Auxiliary77.weight_hasSum hb Auxiliary120.anchor).summable.mul_right M).of_nonneg_of_le
      (fun S => mul_nonneg (w_nonneg ..) (norm_nonneg _))
      (fun S => mul_le_mul_of_nonneg_left (by rw [extend_val]; exact hm S) (w_nonneg ..))
  have h := (Auxiliary1208.complex_sum hb _ hv).symm.trans
    (Auxiliary120.shape_integral hb (a := Auxiliary120.anchor) (extend f)
      (fun A => by rw [extend_val, extend_val, Auxiliary77.rep, hf]) hs)
  simp only [extend_val] at h
  exact h

private theorem reweight (b : PosSub L) (f : Shape → ℝ≥0∞)
    (hf : ∀ S z, f (Auxiliary77.shift S z) = f S) :
    (∑' S, prob L b S * f S) = ∑' S, ENNReal.ofReal (w L b S) * f S := by
  have h := Auxiliary120.volumeBiased_shape b.property.2 (a := Auxiliary120.anchor) (extend f)
    (fun S => by rw [extend_val, extend_val, Auxiliary77.rep, hf])
  rw [Auxiliary1208.volume_sum b.property.2] at h
  simp only [extend_val] at h
  exact h.symm

private theorem step_anchor (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) (j : ℕ) (A C : Shape) :
    run L b θ (j+1) A C = ∑' S, (w L b S : ℂ) * (run L b θ j A S * Auxiliary77.kernel L b θ S C) := by
  rw [run_succ, step]
  simp_rw [mul_assoc]
  apply anchored b _ _ (M := kernelCap L b ^ (j + 1) * kernelCap L b)
  · intro S
    rw [norm_mul]
    exact mul_le_mul (run_bound hL b θ j A S).1 (cap hL b θ S C)
      (norm_nonneg _) (by unfold kernelCap; positivity)
  · intro S z
    have ht := Auxiliary77.kernel_translate L b θ S C z 0
    rw [Auxiliary77.shift_zero, sub_zero] at ht
    rw [move, ht, mul_mul_mul_comm, ← mFourier_add, neg_add_cancel, mFourier_zero]
    exact one_mul _

private def col (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) (A : Shape) : H Shape :=
  ⟨fun S => sqrtWeight L b S * conj (Auxiliary77.kernel L b θ A S), lp_two_mk _ (by
    refine ((Auxiliary77.weight_hasSum b.property.2 Auxiliary120.anchor).summable.mul_right
      (kernelCap L b ^ 2)).of_nonneg_of_le (fun _ => sq_nonneg _) fun S => ?_
    rw [norm_mul, mul_pow, sqrtWeight_sq, Complex.norm_conj]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (cap hL b θ A S) 2)
      (w_nonneg ..))⟩

private def vec (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) (j : ℕ) (A : Shape) : H Shape :=
  (blockOp hL (pt b θ) ^ j) (col hL b θ A)

private theorem vec_apply (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) (j : ℕ) (A S : Shape) :
    vec hL b θ j A S = sqrtWeight L b S * conj (run L b θ j A S) := by
  induction j generalizing S with
  | zero => rfl
  | succ j ih =>
    have hv : vec hL b θ (j+1) A = blockOp hL (pt b θ) (vec hL b θ j A) := by
      rw [vec, pow_succ']; rfl
    rw [hv, block_apply, step_anchor hL, Complex.conj_tsum, ← tsum_mul_left]
    refine tsum_congr fun D => ?_
    simp only [pt, ih, map_mul, Complex.conj_ofReal, Auxiliary77.kernel_hermitian L _ θ S D,
      ← sqrtWeight_mul_self]
    ring

private theorem pairing (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) (j : ℕ) (A C : Shape) :
    run L b θ (j+1) A C = inner ℂ (vec hL b θ j A) (col hL b θ C) := by
  rw [step_anchor hL, lp.inner_eq_tsum]
  refine tsum_congr fun S => ?_
  change _ = sqrtWeight L b S * conj (Auxiliary77.kernel L b θ C S) * conj (vec hL b θ j A S)
  rw [vec_apply, map_mul, Complex.conj_conj, Auxiliary77.kernel_hermitian, ← sqrtWeight_mul_self]
  simp only [sqrtWeight, Complex.conj_ofReal]
  ring

private def row (L : ℕ) (β : ℝ≥0) (θ : Freq) (j : ℕ) (A : Shape) :=
  (∑' S, prob L β S * ‖run L β θ j A S‖ₑ ^ 2) ^ (1 / 2 : ℝ)

private theorem vec_size (b : PosSub L) (f : Shape → ℂ) (x : H Shape)
    (hf : ∀ A z, ‖f (Auxiliary77.shift A z)‖ = ‖f A‖)
    (hx : ∀ A, ‖x A‖ = ‖sqrtWeight L b A‖ * ‖f A‖) :
    (∑' A, prob L b A * ‖f A‖ₑ ^ 2) = ‖x‖ₑ ^ 2 := by
  rw [reweight b _ (fun S z => by simp only [← ofReal_norm, hf]), ← ofReal_norm,
    ← ENNReal.ofReal_pow (norm_nonneg _), ← (lp_two_sum x).tsum_eq,
    ENNReal.ofReal_tsum_of_nonneg (fun _ => sq_nonneg _) (lp_two_sum x).summable]
  exact tsum_congr fun A => by
    rw [hx, mul_pow, sqrtWeight_sq, ENNReal.ofReal_mul (w_nonneg ..),
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private theorem row_eq (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) (j : ℕ) (A : Shape) :
    row L b θ j A = ‖vec hL b θ j A‖ₑ := by
  unfold row
  rw [vec_size b _ (vec hL b θ j A), ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  · norm_num
  · intro S z
    rw [move, norm_mul, Auxiliary77.phase_norm, one_mul]
  · intro S
    rw [vec_apply, norm_mul, Complex.norm_conj]

private theorem row_dom (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) (j : ℕ) (A : Shape) :
    row L b θ j A ≤ row L b 0 j A := by
  apply ENNReal.rpow_le_rpow _ (by norm_num : (0 : ℝ) ≤ 1 / 2)
  refine tsum_le_tsum fun S => mul_le_mul_right (pow_le_pow_left' ?_ 2) _
  rw [← ofReal_norm, ← ofReal_norm]
  exact ENNReal.ofReal_le_ofReal (run_dom hL b θ j A S).1

private theorem inner_move (hL : 1 ≤ L) (b : PosSub L) (θ : Freq)
    (j : ℕ) (x y : H Shape) :
    inner ℂ ((blockOp hL (pt b θ) ^ j) x) y =
      inner ℂ x ((blockOp hL (pt b θ) ^ j) y) := by
  induction j generalizing y with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, ← ContinuousLinearMap.adjoint_inner_right,
      Auxiliary1191.adjoint_block, ih]
    rw [← mul_apply_eq_comp, ← pow_succ, pow_succ']

private theorem split_run (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) (k q : ℕ) (A C : Shape) :
    run L b θ (q + k + k + 1) A C =
      inner ℂ ((blockOp hL (pt b θ) ^ q) (vec hL b θ k A)) (vec hL b θ k C) := by
  rw [pairing hL, vec, add_comm (q+k), pow_add, mul_apply_eq_comp, inner_move,
    pow_add, mul_apply_eq_comp]
  rfl

private theorem unit_ball (x : ℝ≥0∞) : x ^ (1 / 2 : ℝ) ≤ 1 ↔ x ≤ 1 := by
  constructor
  · intro hx
    simpa only [Auxiliary120.half_sq, one_pow] using pow_le_pow_left' hx 2
  · intro hx
    simpa only [ENNReal.one_rpow] using
      (ENNReal.rpow_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1 / 2))

private def op (L : ℕ) (β : ℝ≥0) (θ : Freq) :=
  ⨆ (v : clusterHilbert L β θ) (_ : Auxiliary1208.sq L β v.val ≤ 1),
    Auxiliary1208.sq L β (block L β v.val) ^ (1 / 2 : ℝ)

private theorem op_eq (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) :
    op L b θ = ‖blockOp hL (pt b θ)‖ₑ := by
  rw [← norm_block]
  simp only [F22.clusterOperatorNorm, pt, unit_ball, op, Auxiliary1208.sq]

private theorem norm_power (B : H Shape →L[ℂ] H Shape) (j : ℕ) (x : H Shape) :
    ‖(B ^ j) x‖ ≤ ‖B‖ ^ j * ‖x‖ := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ', mul_apply_eq_comp, pow_succ', mul_assoc]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_left ih (norm_nonneg _))

private theorem pointwise (hL : 1 ≤ L) (b : PosSub L) (θ : Freq) (k q : ℕ) (A C : Shape) :
    ‖run L b θ (q + k + k + 1) A C‖ₑ ≤
      op L b θ ^ q * row L b 0 k A * row L b 0 k C := by
  rw [split_run hL]
  refine (eNorm_inner_le_eNorm ..).trans (mul_le_mul'
    (le_trans ?_ (mul_le_mul_right (row_dom hL b θ k A) _)) ?_)
  · rw [op_eq hL, row_eq hL, ← ofReal_norm, ← ofReal_norm, ← ofReal_norm,
      ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (by positivity)]
    exact ENNReal.ofReal_le_ofReal (norm_power ..)
  · rw [← row_eq]
    exact row_dom hL b θ k C

private theorem integral_bound (hL : 1 ≤ L) (b : PosSub L) (n : ℕ) (hn : 448 ≤ n)
    {D : ℝ} (hint : (∫⁻ θ, op L b θ ^ (n - 96) ∂nuMeasure L b) ≤ ENNReal.ofReal D)
    (A C : Shape) (z : Site) :
    let invTerm := fun θ => run L b θ (n - 1) A C * conj (mFourier z θ)
    Integrable invTerm volume ∧ ENNReal.ofReal (corrLength L b ^ 6) *
        ‖∫ θ, invTerm θ‖ₑ ≤ ENNReal.ofReal D * row L b 0 47 A * row L b 0 47 C := by
  intro f
  have hc : Continuous f := (continuous_run hL b _ _ _).mul (continuous_star.comp (mFourier z).continuous)
  refine ⟨hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _), ?_⟩
  have hop : Continuous (op L b) := by
    rw [show op L b = fun θ => ‖blockOp hL (pt b θ)‖ₑ from funext (op_eq hL b)]
    exact ((block_continuous hL (fun _ hb => (susceptibility_lt_top hb).ne)).comp
      (continuous_const.prodMk continuous_id)).eNorm
  calc
    _ ≤ ∫⁻ θ, ‖f θ‖ₑ ∂nuMeasure L b := by
      rw [nuMeasure, lintegral_smul_measure, smul_eq_mul]
      exact mul_le_mul_right (eNorm_integral_le_lintegral_eNorm f) _
    _ ≤ ∫⁻ θ, op L b θ ^ (n - 96) * (row L b 0 47 A * row L b 0 47 C) ∂nuMeasure L b := by
      apply lintegral_mono
      intro θ
      simp only [f, eNorm_mul, ← ofReal_norm (conj _), Complex.norm_conj, Auxiliary77.phase_norm,
        ENNReal.ofReal_one, mul_one, ← mul_assoc]
      rw [show n - 1 = n - 96 + 47 + 47 + 1 by omega]
      exact pointwise hL b θ 47 (n - 96) A C
    _ ≤ _ := by
      rw [lintegral_mul_const _ (hop.measurable.pow_const (n - 96)), mul_assoc]
      exact mul_le_mul_left hint _

private theorem frame (hL : 1 ≤ L) (b : PosSub L) (x : H Shape) :
    (∑' A, prob L b A * ‖inner ℂ x (col hL b 0 A)‖ₑ ^ 2) =
      ‖blockOp hL (pt b 0) x‖ₑ ^ 2 := by
  apply vec_size
  · intro A z
    have h : col hL b 0 (Auxiliary77.shift A z) = col hL b 0 A := by
      ext S
      have hs := Auxiliary77.kernel_translate L b 0 A S z 0
      rw [Auxiliary77.shift_zero, fourier_at_zero, one_mul] at hs
      simp only [col, hs]
    rw [h]
  · intro A
    have he : blockOp hL (pt b 0) x A = sqrtWeight L b A * inner ℂ (col hL b 0 A) x := by
      rw [block_apply, lp.inner_eq_tsum, ← tsum_mul_left]
      refine tsum_congr fun S => ?_
      simp only [pt, col, sqrtWeight, RCLike.inner_apply, map_mul, Complex.conj_ofReal,
        Complex.conj_conj]
      ring
    rw [he, norm_mul, norm_inner_symm]

private def energy (L : ℕ) (β : ℝ≥0) (j : ℕ) := ∑' A, prob L β A * row L β 0 j A ^ 2

private theorem energy_zero (L : ℕ) (β : ℝ≥0) :
    energy L β 0 = ∑' (A : Shape) (C : Shape), prob L β A * prob L β C * ‖Auxiliary77.kernel L β 0 A C‖ₑ ^ 2 := by
  unfold energy row
  simp_rw [run_zero, Auxiliary120.half_sq, ← ENNReal.tsum_mul_left, mul_assoc]

private theorem energy_step (hL : 1 ≤ L) (b : PosSub L) (j : ℕ) (e : ℝ)
    (he : ‖blockOp hL (pt b 0) - projOp hL (pt b 0)‖ ≤ e) :
    energy L b (j+1) ≤ ENNReal.ofReal (2 * e ^ 2) * energy L b j +
      ENNReal.ofReal (2 * (1 + e) ^ (2 * (j+1))) := by
  let B := blockOp hL (pt b 0)
  let P := projOp hL (pt b 0)
  let u := uVec hL (pt b 0)
  have hu : ‖u‖ = 1 := uVec_norm ..
  have hn : ‖B‖ ≤ 1 + e := by
    refine (norm_le_norm_sub_add B P).trans ?_
    rw [show ‖P‖ = 1 by simp [P, projOp, uVec_norm], add_comm]
    exact add_le_add le_rfl he
  have he0 := (norm_nonneg _).trans he
  let x := (B ^ j) u
  have hx : ‖B x‖ ≤ (1 + e) ^ (j + 1) := by
    rw [show B x = (B ^ (j+1)) u by rw [pow_succ']; rfl]
    exact (norm_power ..).trans (by rw [hu, mul_one]; gcongr)
  have hframe : (∑' A, prob L b A * ‖inner ℂ x (col hL b 0 A)‖ₑ ^ 2) ≤
      ENNReal.ofReal ((1+e) ^ (2 * (j+1))) := by
    rw [frame, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _), mul_comm 2, pow_mul]
    exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) hx 2)
  nth_rw 2 [ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)]
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_right hframe _))
  unfold energy
  rw [← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← tsum_add]
  refine tsum_le_tsum fun A => ?_
  rw [mul_left_comm (ENNReal.ofReal _) (prob ..), mul_left_comm (ENNReal.ofReal 2) (prob ..),
    ← mul_add]
  apply mul_le_mul_right
  rw [row_eq hL, row_eq hL]
  let v := vec hL b 0 j A
  have hp : ‖P v‖ = ‖inner ℂ x (col hL b 0 A)‖ := by
    rw [show P v = inner ℂ u v • u from rfl, norm_smul, hu, mul_one]
    exact congrArg norm (inner_move hL b 0 j u (col hL b 0 A)).symm
  have hv : ‖B v‖ ≤ e * ‖v‖ + ‖inner ℂ x (col hL b 0 A)‖ := by
    rw [← hp]
    exact (norm_le_norm_sub_add (B v) (P v)).trans (add_le_add
      (((B-P).le_opNorm v).trans (mul_le_mul_of_nonneg_right he (norm_nonneg _))) le_rfl)
  have hh : ‖B v‖ ^ 2 ≤ 2 * e ^ 2 * ‖v‖ ^ 2 + 2 * ‖inner ℂ x (col hL b 0 A)‖ ^ 2 := by
    refine (pow_le_pow_left₀ (norm_nonneg _) hv 2).trans ?_
    nlinarith only [sq_nonneg (e * ‖v‖ - ‖inner ℂ x (col hL b 0 A)‖)]
  have hv' : vec hL b 0 (j+1) A = B v := by rw [vec, pow_succ']; rfl
  rw [hv']
  simpa only [ENNReal.ofReal_add (by positivity : 0 ≤ 2 * e ^ 2 * ‖v‖ ^ 2)
    (by positivity : 0 ≤ 2 * ‖inner ℂ x (col hL b 0 A)‖ ^ 2),
    ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * e ^ 2),
    ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
    ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm, v] using ENNReal.ofReal_le_ofReal hh

private theorem recurrence {a t m : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) (ht' : t ≤ 1)
    (hm : 0 ≤ m) (u : ℕ → ℝ≥0∞) (h₀ : u 0 ≤ ENNReal.ofReal m)
    (h : ∀ j, u (j+1) ≤ ENNReal.ofReal (2 * (a*t) ^ 2) * u j +
      ENNReal.ofReal (2 * (1 + a*t) ^ (2 * (j+1)))) (j : ℕ) :
    u j ≤ ENNReal.ofReal ((4 * (1+a) ^ 2) ^ j * (1 + (t ^ 2) ^ j * m)) := by
  induction j with
  | zero =>
    simp only [pow_zero, one_mul]
    exact h₀.trans (ENNReal.ofReal_le_ofReal (le_add_of_nonneg_left zero_le_one))
  | succ j ih =>
    refine (h j).trans ((add_le_add (mul_le_mul_right ih _) le_rfl).trans ?_)
    rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_add (by positivity) (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have hq : a * t ≤ a := mul_le_of_le_one_right ha ht'
    have hh : (1 + a*t) ^ (2 * (j+1)) ≤ (1+a)^2 * (4 * (1+a)^2)^j := by
      rw [pow_mul, pow_succ']
      have h₁ : (1+a*t)^2 ≤ (1+a)^2 := by gcongr
      exact mul_le_mul h₁ (pow_le_pow_left₀ (sq_nonneg _)
        (h₁.trans (le_mul_of_one_le_left (sq_nonneg _) (by norm_num : (1:ℝ) ≤ 4))) _)
        (by positivity) (sq_nonneg _)
    let r := (4 * (1+a)^2)^j
    let y := (t^2)^j * m
    have hr : 0 ≤ r := by unfold r; positivity
    have hy : 0 ≤ y := by unfold y; positivity
    have h₁ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (mul_nonneg ha ht) (hq.trans (le_add_of_nonneg_left zero_le_one)) 2) hr
    have h₂ := mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ ha (le_add_of_nonneg_left zero_le_one) 2)
      (show 0 ≤ t^2 * r * y by positivity)
    rw [pow_succ (4 * _), pow_succ (t ^ 2), mul_right_comm ((t ^ 2) ^ j)]
    change 2 * (a*t)^2 * (r * (1 + y)) + _ ≤ r * _ * (1 + y * t^2)
    change _ ≤ (1+a)^2 * r at hh
    nlinarith only [hh, h₁, h₂, show 0 ≤ (1+a)^2 * t^2 * r * y by positivity]

private theorem cancel_scale {d c G C : ℝ} (hd : 0 < d) (hd' : d ≤ 1) (hc : 0 < c)
    (hg : c * d ^ (0.287 : ℝ) ≤ G) (hC : 0 ≤ C) :
    ((d ^ (1 / 288 : ℝ)) ^ 2) ^ 47 * (C / G) ≤ C / c := by
  have hG := lt_of_lt_of_le (by positivity) hg
  have h : ((d ^ (1 / 288 : ℝ)) ^ 2) ^ 47 ≤ d ^ (0.287 : ℝ) := by
    rw [← pow_mul, ← Real.rpow_mul_natCast hd.le]
    apply Real.rpow_le_rpow_of_exponent_ge hd hd'
    norm_num
  rw [← mul_div_assoc, div_le_div_iff₀ hG hc, mul_right_comm, mul_comm _ c, mul_comm _ C]
  exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left h hc.le).trans hg) hC

private theorem from_error (hL : 1 ≤ L) (b : PosSub L) {e : ℝ} (he : 0 ≤ e)
    (hp : F22.operatorProfileError L b 0 ≤ ENNReal.ofReal e) :
    ‖blockOp hL (pt b 0) - projOp hL (pt b 0)‖ ≤ e := by
  have hψ : F22.psiAtFrequency L b 0 = 1 := by
    simp [F22.psiAtFrequency, torusFreqNorm, profilePsi]
  rw [F22.operatorProfileError, hψ, one_pow] at hp
  change F22.clusterOperatorNorm L (pt b 0).1 (pt b 0).2 (fun f =>
    block L (pt b 0).1 f - (1 : ℝ) • markProjection L (pt b 0).1 (pt b 0).2 f) ≤ _ at hp
  rw [norm_error hL (pt b 0), one_smul, ← ofReal_norm, ENNReal.ofReal_le_ofReal_iff he] at hp
  exact hp

-- The sharp threshold for this iteration is the 94th root of G.
private theorem mean_row_bound (hL : 1 ≤ L) (b : PosSub L) {a d c C : ℝ}
    (ha : 0 < a) (hd : 0 < d) (hd' : d ≤ 1) (hc : 0 < c) (hC : 0 < C)
    (hg : c * d ^ (0.287 : ℝ) ≤ flowG L b) (hg' : flowG L b ≤ 1)
    (hp : F22.operatorProfileError L b 0 ≤
      ENNReal.ofReal (a * max (d ^ (1/288 : ℝ)) (flowG L b ^ (1/94 : ℝ))))
    (hs : energy L b 0 ≤ ENNReal.ofReal (C / flowG L b)) :
    energy L b 47 ≤ ENNReal.ofReal ((4 * (1+a)^2)^47 * (1 + max (C/c) C)) := by
  have hG := lt_of_lt_of_le (by positivity) hg
  let t := max (d ^ (1/288 : ℝ)) (flowG L b ^ (1/94 : ℝ))
  have ht : t ≤ 1 := max_le (Real.rpow_le_one hd.le hd' (by norm_num))
    (Real.rpow_le_one hG.le hg' (by norm_num))
  have he := from_error hL b (by positivity) hp
  have h := recurrence ha.le (show 0 ≤ t by unfold t; positivity) ht
    (by positivity) (energy L b) hs (fun j => energy_step hL b j _ he) 47
  refine h.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl ?_) (by positivity)))
  unfold t
  rcases le_total (flowG L b ^ (1/94 : ℝ)) (d ^ (1/288 : ℝ)) with h | h
  · rw [max_eq_left h]
    exact (cancel_scale hd hd' hc hg hC.le).trans (le_max_left ..)
  · rw [max_eq_right h, ← pow_mul, ← Real.rpow_mul_natCast hG.le,
      show (1/94 : ℝ) * ((2 * 47 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one,
      mul_div_cancel₀ _ hG.ne']
    exact le_max_right ..

/- For the pointwise estimate it suffices to have a positive majorant
   of the row sum with a small mean square excess over one. -/
private theorem excess_step {p : Shape → ℝ≥0∞} {k : Shape → Shape → ℝ≥0∞}
    {e : Shape → ℝ≥0∞} {r D : ℝ≥0∞} (hk : ∀ S C, k S C ≤ r * (1 + e C))
    (hr : ∀ C, ∑' S, p S * k S C ≤ 1 + e C)
    (he : r * (∑' S, p S * e S ^ 2) ≤ D) (C : Shape) :
    (∑' S, p S * (1 + e S) * k S C) ≤ (2 + D) * (1 + e C) := by
  calc
    _ ≤ ∑' S, (2 * (p S * k S C) + (p S * e S ^ 2) * (r * (1 + e C))) := by
      apply tsum_le_tsum
      intro S
      have he' : e S ≤ 1 + e S ^ 2 := by
        rcases le_total (e S) 1 with h | h
        · exact le_add_right h
        · exact le_add_left (le_self_pow₀ h (by decide : (2 : ℕ) ≠ 0))
      calc
        _ ≤ p S * (1 + (1 + e S ^ 2)) * k S C := by exact mul_le_mul_left (mul_le_mul_right (add_le_add le_rfl he') _) _
        _ = 2 * (p S * k S C) + p S * e S ^ 2 * k S C := by ring
        _ ≤ _ := add_le_add le_rfl (mul_le_mul_right (hk S C) _)
    _ ≤ _ := by
      rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_right, ← mul_assoc,
        mul_comm _ r, add_mul]
      exact add_le_add (mul_le_mul_right (hr C) _) (mul_le_mul_left he _)

private theorem run_excess (b : PosSub L) {e : Shape → ℝ≥0∞} {D : ℝ≥0∞}
    (hst : ∀ C, (∑' S, prob L b S * (1 + e S) * ‖Auxiliary77.kernel L b 0 S C‖ₑ) ≤ D * (1 + e C))
    (A : Shape) {a : ℝ≥0∞} (ha : ∀ C, ‖Auxiliary77.kernel L b 0 A C‖ₑ ≤ a * (1 + e C)) (j : ℕ) (C : Shape) :
    ‖run L b 0 j A C‖ₑ ≤ (a * D ^ j) * (1 + e C) := by
  induction j generalizing C with
  | zero =>
    simpa only [run_zero, pow_zero, mul_one] using ha C
  | succ j ih =>
    rw [run_succ, step, pow_succ, ← mul_assoc, mul_assoc (a * D ^ j)]
    refine eNorm_tsum_le_tsum_eNorm.trans (le_trans ?_ (mul_le_mul_right (hst C) _))
    rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun S => ?_
    rw [eNorm_mul, eNorm_mul, weightC, Auxiliary93.enorm_real _ (prob_ne_top b.property.2 S)]
    exact (mul_le_mul_left (mul_le_mul_right (ih S) _) _).trans_eq (by ac_rfl)

private theorem weight_moment (b : PosSub L) {e : Shape → ℝ≥0∞} {D : ℝ≥0∞}
    (he : (∑' S, prob L b S * e S ^ 2) ≤ D) :
    (∑' S, prob L b S * (1 + e S) ^ 2) ≤ 2 * (1 + D) := by
    calc
      _ ≤ ∑' S, 2 * (prob L b S + prob L b S * e S ^ 2) := by
        refine tsum_le_tsum fun S => ?_
        have hh : 2 * e S ≤ 1 + e S ^ 2 := by
          by_cases htop : e S = ⊤
          · simp [htop]
          apply (ENNReal.toReal_le_toReal (by finiteness) (by finiteness)).mp
          rw [ENNReal.toReal_mul, ENNReal.toReal_ofNat, ENNReal.toReal_add (by simp)
            (by finiteness), ENNReal.toReal_one, ENNReal.toReal_pow]
          nlinarith [sq_nonneg ((e S).toReal - 1)]
        calc
          _ = prob L b S * (1 + 2 * e S + e S ^ 2) := by ring
          _ ≤ prob L b S * (1 + (1 + e S ^ 2) + e S ^ 2) := by gcongr
          _ = _ := by ring
      _ ≤ _ := by
        rw [ENNReal.tsum_mul_left, tsum_add, prob_total b.property.2]
        gcongr

private theorem column_run (b : PosSub L) {e : Shape → ℝ≥0∞} {D : ℝ≥0∞}
    (hst : ∀ C, (∑' S, prob L b S * (1 + e S) * ‖Auxiliary77.kernel L b 0 S C‖ₑ) ≤ D * (1 + e C))
    (hr : ∀ C, ∑' S, prob L b S * ‖Auxiliary77.kernel L b 0 S C‖ₑ ≤ 1 + e C) (j : ℕ) (C : Shape) :
    (∑' A, prob L b A * ‖run L b 0 j A C‖ₑ) ≤ D ^ j * (1 + e C) := by
  induction j generalizing C with
  | zero => simpa only [run_zero, pow_zero, one_mul] using hr C
  | succ j ih =>
    rw [pow_succ, mul_assoc]
    calc
      _ ≤ ∑' A, ∑' S, prob L b A * ‖run L b 0 j A S‖ₑ *
            (prob L b S * ‖Auxiliary77.kernel L b 0 S C‖ₑ) := by
        refine tsum_le_tsum fun A => ?_
        rw [run_succ, step]
        refine (mul_le_mul_right eNorm_tsum_le_tsum_eNorm _).trans ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun S => ?_
        rw [eNorm_mul, eNorm_mul, weightC, Auxiliary93.enorm_real _ (prob_ne_top b.property.2 S)]
        exact le_of_eq (by ac_rfl)
      _ ≤ _ := by
        rw [tsum_comm]
        refine le_trans ?_ (mul_le_mul_right (hst C) _)
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun S => ?_
        rw [ENNReal.tsum_mul_right]
        exact (mul_le_mul_left (ih S) _).trans_eq (by ac_rfl)

private theorem energy_excess (b : PosSub L) {e : Shape → ℝ≥0∞} {D : ℝ} (hD : 0 ≤ D)
    (hg : 0 < flowG L b)
    (hk : ∀ S C, ‖Auxiliary77.kernel L b 0 S C‖ₑ ≤ ENNReal.ofReal (flowG L b)⁻¹ * (1 + e C))
    (hr : ∀ C, ∑' S, prob L b S * ‖Auxiliary77.kernel L b 0 S C‖ₑ ≤ 1 + e C)
    (he : (∑' S, prob L b S * e S ^ 2) ≤ ENNReal.ofReal D)
    (he' : ENNReal.ofReal (flowG L b)⁻¹ * (∑' S, prob L b S * e S ^ 2) ≤ ENNReal.ofReal D)
    (j : ℕ) :
    energy L b j ≤ ENNReal.ofReal (((2 + D)^j)^2 * (2 * (1 + D)) / flowG L b) := by
  have hst := excess_step (k := fun S C => ‖Auxiliary77.kernel L b 0 S C‖ₑ) hk hr he'
  let r := ENNReal.ofReal (flowG L b)⁻¹
  let d := 2 + ENNReal.ofReal D
  simp only [energy, row, Auxiliary120.half_sq, ← ENNReal.tsum_mul_left]
  rw [tsum_comm]
  calc
    _ ≤ ∑' C, (r * (d ^ j)^2) * (prob L b C * (1 + e C)^2) := by
      refine tsum_le_tsum fun C => ?_
      calc
        _ ≤ ∑' A, (prob L b C * (r * d ^ j * (1 + e C))) *
            (prob L b A * ‖run L b 0 j A C‖ₑ) := by
          refine tsum_le_tsum fun A => ?_
          rw [sq]
          exact (mul_le_mul_right (mul_le_mul_right (mul_le_mul_left
            (run_excess b hst A (hk A) j C) _) _) _).trans_eq (by unfold d r; ac_rfl)
        _ ≤ _ := by
          rw [ENNReal.tsum_mul_left]
          refine (mul_le_mul_right (column_run b hst hr j C) _).trans_eq ?_
          simp only [sq, d, r]
          ac_rfl
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left]
      refine (mul_le_mul_right (weight_moment b he) _).trans_eq ?_
      rw [div_eq_mul_inv, mul_comm _ (flowG L b)⁻¹, ← mul_assoc (flowG L b)⁻¹,
        ENNReal.ofReal_mul (by positivity : 0 ≤ (flowG L b)⁻¹ * ((2 + D)^j)^2),
        ENNReal.ofReal_mul (by positivity : 0 ≤ (flowG L b)⁻¹),
        ENNReal.ofReal_pow (by positivity), ENNReal.ofReal_pow (by positivity)]
      simp [d, r, ENNReal.ofReal_mul, ENNReal.ofReal_add, hD]

private theorem row_excess (b : PosSub L) {e : Shape → ℝ≥0∞} {D : ℝ≥0∞}
    (hst : ∀ C, (∑' S, prob L b S * (1 + e S) * ‖Auxiliary77.kernel L b 0 S C‖ₑ) ≤ D * (1 + e C))
    (he : (∑' S, prob L b S * e S ^ 2) ≤ D) (A : Shape)
    {a : ℝ≥0∞} (ha : ∀ C, ‖Auxiliary77.kernel L b 0 A C‖ₑ ≤ a * (1 + e C)) (j : ℕ) :
    row L b 0 j A ^ 2 ≤ (a * D ^ j) ^ 2 * (2 * (1 + D)) := by
  rw [row, Auxiliary120.half_sq]
  have h1 := weight_moment b he
  refine le_trans ?_ (mul_le_mul_right h1 _)
  rw [← ENNReal.tsum_mul_left]
  refine tsum_le_tsum fun S => ?_
  refine (mul_le_mul_right (pow_le_pow_left' (run_excess b hst A ha j S) 2) _).trans_eq ?_
  rw [mul_pow]
  ac_rfl

private theorem pointwise_excess (b : PosSub L)
    {e : Shape → ℝ≥0∞} {D : ℝ} (hD : 0 ≤ D)
    (hk : ∀ S C, ‖Auxiliary77.kernel L b 0 S C‖ₑ ≤ ENNReal.ofReal (flowG L b)⁻¹ * (1 + e C))
    (hr : ∀ C, ∑' S, prob L b S * ‖Auxiliary77.kernel L b 0 S C‖ₑ ≤ 1 + e C)
    (he : (∑' S, prob L b S * e S ^ 2) ≤ ENNReal.ofReal D)
    (he' : ENNReal.ofReal (flowG L b)⁻¹ * (∑' S, prob L b S * e S ^ 2) ≤ ENNReal.ofReal D)
    (j : ℕ) (A : Shape) :
    row L b 0 j A ≤
      ENNReal.ofReal (((2 + D) ^ j * Real.sqrt (2 * (1 + (2 + D)))) / flowG L b) := by
  have hstep := excess_step (k := fun S C => ‖Auxiliary77.kernel L b 0 S C‖ₑ) hk hr he'
  have hh := row_excess b hstep (he.trans (le_add_left le_rfl)) A (hk A) j
  have hn : 0 ≤ (flowG L b)⁻¹ := inv_nonneg.mpr (flowG_nonneg
    (show ENNReal.ofReal ((b.val : ℝ≥0) : ℝ) < criticalIntensity L by simpa using b.property.2))
  rw [div_eq_mul_inv, mul_comm _ ((flowG L b)⁻¹), ← mul_assoc]
  rw [← ENNReal.rpow_le_rpow_iff (show (0 : ℝ) < 2 by norm_num), ENNReal.rpow_two,
    ENNReal.rpow_two]
  refine hh.trans_eq ?_
  change _ = ENNReal.ofReal
    ((flowG L b)⁻¹ * (2 + D) ^ j * Real.sqrt (2 * (1 + (2 + D)))) ^ 2
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (flowG L b)⁻¹ * (2 + D)^j),
    mul_pow _ (ENNReal.ofReal (Real.sqrt _)), ← ENNReal.ofReal_pow (Real.sqrt_nonneg _),
    Real.sq_sqrt (by positivity), ENNReal.ofReal_mul hn, ENNReal.ofReal_pow (by positivity)]
  simp [ENNReal.ofReal_mul, ENNReal.ofReal_add, hD, show 0 ≤ 2 + D by positivity]

private theorem cov_one : IsCovariant 0 (fun _ => 1) := by
  intro A _ z
  rw [fourier_at_zero, mul_one]

private theorem sq_one (b : PosSub L) : Auxiliary1208.sq L b (fun _ => 1) = 1 := by
  rw [Auxiliary1208.sq_sum b.property.2]
  simp [prob_total b.property.2]

private theorem block_one_series (hL : 1 ≤ L) (b : PosSub L) (C : Shape) :
    let f (S : Shape) := weightC L b S * Auxiliary77.kernel L b 0 C S
    Summable f ∧ block L b (fun _ => 1) C.1 = (∑' S, f S) ∧ ∀ S, (‖f S‖ : ℂ) = f S := by
  let f (S : Shape) := weightC L b S * Auxiliary77.kernel L b 0 C S
  have hs : Summable f := by
    refine .of_norm (((weight_sum b.property.2).summable.mul_right
      (kernelCap L b)).of_nonneg_of_le (fun _ => norm_nonneg _) fun S => ?_)
    dsimp only [f]; rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (cap hL b 0 C S) (norm_nonneg _)
  have hnonneg (S : Shape) : (‖f S‖ : ℂ) = f S := by
    dsimp only [f]; rw [norm_mul, Complex.ofReal_mul, (kernel_dom b 0 C S).2, weightC,
      Complex.norm_of_nonneg ENNReal.toReal_nonneg]
  have he : block L b (fun _ => 1) C.1 = ∑' S, f S := by
    rw [block, Auxiliary1208.block_sum hL b.property.2 (f := fun _ => 1) (b := 1)
      (by simp) cov_one ((sq_one b).trans_lt ENNReal.one_lt_top)]
    refine tsum_congr fun S => ?_
    dsimp only [f]; rw [mul_one, ← term_eq, Auxiliary1208.coef]
    simp only [term, tsum_div_const, weightC]
  exact ⟨hs, he, hnonneg⟩

private theorem block_nonneg (hL : 1 ≤ L) (b : PosSub L) (C : Shape) :
    0 ≤ (block L b (fun _ => 1) C.1).re := by
  obtain ⟨hs, he, hp⟩ := block_one_series hL b C
  rw [he, Complex.re_tsum hs]
  exact tsum_nonneg fun S => (norm_nonneg _).trans_eq (congrArg Complex.re (hp S))

private theorem column_mass (hL : 1 ≤ L) (b : PosSub L) (C : Shape) :
    ‖block L b (fun _ => 1) C.1‖ₑ = ∑' S, prob L b S * ‖Auxiliary77.kernel L b 0 S C‖ₑ := by
  let f (S : Shape) := weightC L b S * Auxiliary77.kernel L b 0 C S
  obtain ⟨hs, he, hnonneg⟩ := block_one_series hL b C
  have ht : ‖∑' S, f S‖ = ∑' S, ‖f S‖ := by
    have h : ((∑' S, ‖f S‖ : ℝ) : ℂ) = ∑' S, f S := by
      rw [Complex.ofReal_tsum]; exact tsum_congr hnonneg
    rw [← h, Complex.norm_of_nonneg (tsum_nonneg fun _ => norm_nonneg _)]
  rw [he, ← ofReal_norm, ht, ENNReal.ofReal_tsum_of_nonneg (fun _ => norm_nonneg _) hs.norm]
  refine tsum_congr fun S => ?_
  rw [ofReal_norm, eNorm_mul, weightC, Auxiliary93.enorm_real _ (prob_ne_top b.property.2 S),
    ← Auxiliary77.kernel_hermitian L b 0 C S, ← ofReal_norm, Complex.norm_conj, ofReal_norm]

end
end LongAlternatingRunRowBounds
end Auxiliary2974
end Z6
