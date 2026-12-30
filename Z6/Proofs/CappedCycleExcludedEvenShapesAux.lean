module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.Sec6
public import Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
public import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncation
import all Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import all Z6.Proofs.AlternatingVolumeBlockHilbertSchmidt
import all Z6.Proofs.CompressedTwoFrequencyMarkedKernelAux
import all Z6.Evolution.AlternatingClusterKernel
import Z6.Proofs.ExceptionalMixedKernelHilbertSchmidtAux
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Foundations.SquareDiagram
import Z6.Spatial.PivotalPathSwitchingAux

/-!
# Single-position estimates for the alternating trace
Open the cycle at an excluded position and use Cauchy–Schwarz on the two end kernels.
-/

public section

open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise

namespace Z6.Auxiliary1283
open Auxiliary1208 (prob prob_total prob_ne_top volume_sum Freq)
open Auxiliary170 (Shape Site halfPow halfSq)
open Auxiliary77 (kernel shift)

variable {L : ℕ} {β : ℝ≥0} {θ : UnitAddTorus (Fin 6)}

private theorem shift_val (C : Shape) (z : Site) : (shift C z).val = z +ᵥ C.val := by
  change C.val.map (Equiv.addRight z).toEmbedding = _
  rw [Finset.map_eq_image, ← Auxiliary170.image_eq_vadd]
  rfl

private theorem coef_eq (L : ℕ) (β : ℝ≥0) (θ : Freq) (A C : Shape) :
    Auxiliary1208.coef L β θ (fun _ => 1) A C = kernel L β θ A C := by
  unfold Auxiliary1208.coef kernel
  rw [div_eq_inv_mul]
  congr 1
  exact tsum_congr fun z => by rw [← shift_val, Auxiliary154.marked_eq_contact]

private theorem bare_term (hb : (β : ℝ≥0∞) < criticalIntensity L) (θ : Freq) (A C : Shape) :
    ∑' z, Auxiliary170.term L β θ 0 (fun _ => 1) A C z = kernel L β θ A C := by
  have hK (D E : Finset Site) : markedContactKernel L β
      (fun _ B _ _ => finLift (fun _ => (1 : ℂ)) B) D E = markedContactKernel L β (fun _ _ _ _ => 1) D E := by
    unfold markedContactKernel
    apply integral_congr_ae
    filter_upwards [Auxiliary45.ae_all_clusters_finite hb] with ω hω
    refine tsum_congr fun F => ?_
    have hf : (F : Set Site).Finite := by
      obtain ⟨F, x, _, rfl⟩ := F
      exact (hω x).subset fun _ hy => isUpperSet_connection _ _
        (show closeAt (D ∪ E) ω ≤ ω by intro e; cases he : ω e <;> simp [closeAt, he]) hy
    simp [finLift, hf]
  rw [← coef_eq]
  simp only [Auxiliary170.term, pow_zero, NNReal.coe_one, Complex.ofReal_one, mul_one, hK,
    tsum_div_const, Auxiliary1208.coef]

private noncomputable abbrev energy (L : ℕ) (β : ℝ≥0) (f : Shape → ℂ) : ℝ≥0∞ :=
  ∑' A, prob L β A * ‖f A‖ₑ ^ 2

private noncomputable abbrev applyK (L : ℕ) (β : ℝ≥0) (θ : Freq) (f : Shape → ℂ) (A : Shape) :=
  ∑' C, ((prob L β C).toReal : ℂ) * kernel L β θ A C * f C

noncomputable abbrev op (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) : ℝ≥0∞ :=
  ⨆ (v : clusterHilbert L β θ) (_ : volumeBiased L β (fun A => ‖v.val A‖ₑ ^ 2) ≤ 1),
    (volumeBiased L β (fun A => ‖markedBlock L β (fun _ _ _ _ => 1) v.val A‖ₑ ^ 2)) ^ (1/2 : ℝ)

private theorem unit_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Shape → ℂ) (hc : ∀ A z, f (shift A z) = mFourier z θ * f A)
    (hf : energy L β f ≤ 1) :
    energy L β (applyK L β θ f) ≤ op L β θ ^ 2 := by
  let g := finLift fun A => if h : A.Nonempty then f ⟨A,h⟩ else 0
  have hg (A : Shape) : g A.val = f A := by simp [g, finLift_coe, A.property]
  have cov : IsCovariant θ g := by
    intro S hs z
    rw [← hs.coe_toFinset, ← Finset.coe_vadd_finset]
    rcases hs.toFinset.eq_empty_or_nonempty with h | h
    · simp [h, g, finLift]
    · let A : Shape := ⟨_, h⟩
      change g ((z +ᵥ A.val : Finset Site) : Set Site) = mFourier z θ * g A.val
      rw [← shift_val, hg, hg, hc]
  have hsq : Auxiliary1208.sq L β g ≤ 1 := by
    simp only [Auxiliary1208.sq_sum hb, hg]
    exact hf
  let v : clusterHilbert L β θ := ⟨g, cov, hsq.trans_lt ENNReal.one_lt_top⟩
  have h : halfPow (Auxiliary1208.sq L β (markedBlock L β (fun _ _ _ _ => 1) g)) ≤ op L β θ :=
    le_iSup_of_le v (le_iSup_of_le hsq le_rfl)
  have he (A : Shape) : markedBlock L β (fun _ _ _ _ => 1) g A.val = applyK L β θ f A := by
    rw [Auxiliary1208.block_sum hL hb (f := fun _ => 1) (b := 1) (fun _ => by simp) cov
      (hsq.trans_lt ENNReal.one_lt_top)]
    simp only [applyK, coef_eq, hg]
  have h2 := pow_le_pow_left' h 2
  rw [halfSq, Auxiliary1208.sq_sum hb] at h2
  simpa only [he] using h2

private theorem cs (hb : (β : ℝ≥0∞) < criticalIntensity L) (f : Shape → ℂ) (A : Shape) :
    ‖applyK L β θ f A‖ₑ ≤ halfPow (energy L β (kernel L β θ A)) * halfPow (energy L β f) := by
  refine eNorm_tsum_le_tsum_eNorm.trans ?_
  have h := Auxiliary170.schwarz (fun C => halfPow (prob L β C) * ‖kernel L β θ A C‖ₑ)
    (fun C => halfPow (prob L β C) * ‖f C‖ₑ)
  simp only [mul_pow, halfSq] at h
  refine le_trans (le_of_eq (tsum_congr ?_)) h
  intro C
  simp only [eNorm_mul, Auxiliary93.enorm_real _ (prob_ne_top hb _)]
  rw [mul_mul_mul_comm (halfPow _) _ (halfPow _), ← sq, halfSq, mul_assoc]

private theorem scaled_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (f : Shape → ℂ) (hc : ∀ A z, f (shift A z) = mFourier z θ * f A)
    {r : ℝ≥0∞} (hr : r ≠ ⊤) (hf : energy L β f ≤ r^2) :
    energy L β (applyK L β θ f) ≤ (op L β θ * r)^2 := by
  by_cases h : r = 0
  · have h0 : energy L β f = 0 := nonpos_iff_eq_zero.mp (by simpa [h] using hf)
    have hz (A : Shape) : ‖applyK L β θ f A‖ₑ = 0 := nonpos_iff_eq_zero.mp
      ((cs hb f A).trans (by simp [h0, halfPow, ENNReal.zero_rpow_of_pos]))
    simp [energy, hz]
  let c := ((r⁻¹).toReal : ℂ)
  have hc' : ‖c‖ₑ = r⁻¹ := Auxiliary93.enorm_real _ (ENNReal.inv_ne_top.mpr h)
  have scale (v : Shape → ℂ) : energy L β (fun A => c * v A) = (r⁻¹)^2 * energy L β v := by
    simp only [energy, eNorm_mul, hc', mul_pow, ← ENNReal.tsum_mul_left]
    exact tsum_congr fun A => by ac_rfl
  have hu := unit_bound hL hb (fun A => c * f A) (θ := θ)
    (fun A z => by rw [hc, mul_left_comm]) (by
      rw [scale]
      exact (mul_le_mul_right hf _).trans_eq (by rw [← mul_pow, ENNReal.inv_mul_cancel h hr, one_pow]))
  have ha : applyK L β θ (fun A => c * f A) = fun A => c * applyK L β θ f A := by
    funext A
    rw [applyK, applyK, ← tsum_mul_left]
    exact tsum_congr fun C => by ring
  rw [ha, scale] at hu
  rw [mul_pow, mul_comm (op L β θ ^ 2)]
  refine le_trans (le_of_eq ?_) (mul_le_mul_right hu (r^2))
  rw [← mul_assoc, ← mul_pow, ENNReal.mul_inv_cancel h hr, one_pow, one_mul]

private noncomputable def walk (L : ℕ) (β : ℝ≥0) (θ : Freq) (A C : Shape)
    {n : ℕ} (v : Fin n → Shape) : ℂ :=
  (∏ i, ((prob L β (v i)).toReal : ℂ)) *
    ∏ i : Fin (n+1), kernel L β θ (Fin.cons (α := fun _ => Shape) A v i)
      (Fin.snoc (α := fun _ => Shape) v C i)

private theorem walk_cons (L : ℕ) (β : ℝ≥0) (θ : Freq) (A C D : Shape)
    {n : ℕ} (v : Fin n → Shape) :
    walk L β θ A C (Fin.cons (α := fun _ => Shape) D v) =
      ((prob L β D).toReal : ℂ) * kernel L β θ A D * walk L β θ D C v := by
  simp only [walk, ← Fin.cons_snoc_eq_snoc_cons, Fin.prod_univ_succ (n := n+1), Fin.cons_zero,
    Fin.cons_succ]
  rw [Fin.prod_univ_succ (f := fun i => ((prob L β (Fin.cons (α := fun _ => Shape) D v i)).toReal : ℂ))]
  simp only [Fin.cons_zero, Fin.cons_succ]
  ring

private noncomputable abbrev col (L : ℕ) (β : ℝ≥0) (θ : Freq) (C : Shape) (n : ℕ) (A : Shape) :=
  ∑' v : Fin n → Shape, walk L β θ A C v

private theorem walk_summable (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (A C : Shape) (n : ℕ) :
    Summable (fun v : Fin n → Shape => walk L β θ A C v) := by
  let R := |(flowG L β ^ 2 * chiReal L β)⁻¹| * chiReal L β
  have hp := ENNReal.summable_toReal (show ∑' v : Fin n → Shape, (∏ i, prob L β (v i)) ≠ ⊤ by
    rw [Auxiliary170.prod_tsum_weights (fun (_ : Fin n) A => prob L β A)]
    simp [prob_total hb])
  refine (hp.mul_right (R^(n+1))).of_norm_bounded fun v => ?_
  simp only [walk, norm_mul, norm_prod, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.toReal_prod]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i : Fin (n+1) =>
    ‖kernel L β θ (Fin.cons (α := fun _ => Shape) A v i) (Fin.snoc (α := fun _ => Shape) v C i)‖)
    (g := fun _ => R) (fun _ _ => norm_nonneg _) (fun _ _ => Auxiliary77.kernel_bound hL hb _ _ _)

private theorem col_succ (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) (C : Shape) (n : ℕ) :
    col L β θ C (n+1) = applyK L β θ (col L β θ C n) := by
  funext A
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Shape)
  have hs := e.summable_iff.mpr (walk_summable hL hb θ A C (n+1))
  erw [col, ← e.tsum_eq, hs.tsum_prod]
  simp only [Function.comp_def, e, Fin.consEquiv_apply, walk_cons, applyK, col, tsum_mul_left]

private theorem col_zero (L : ℕ) (β : ℝ≥0) (θ : Freq) (C A : Shape) :
    col L β θ C 0 A = kernel L β θ A C := by
  simp [col, walk, Fin.snoc]

private theorem col_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (ho : op L β θ ≠ ⊤) {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (hrow : ∀ A, energy L β (kernel L β θ A) ≤ r) (C : Shape) (n : ℕ) :
    (∀ A z, col L β θ C n (shift A z) = mFourier z θ * col L β θ C n A) ∧
    energy L β (col L β θ C n) ≤ (op L β θ ^ n * halfPow r)^2 := by
  have hshift (A D : Shape) (z : Site) : kernel L β θ (shift A z) D =
      mFourier z θ * kernel L β θ A D := by simpa using Auxiliary77.kernel_translate L β θ A D z 0
  induction n with
  | zero =>
    constructor
    · intro A z
      rw [col_zero, col_zero, hshift]
    · rw [pow_zero, one_mul, halfSq]
      refine le_trans (le_of_eq (tsum_congr ?_)) (hrow C)
      intro A
      rw [col_zero, ← Auxiliary77.kernel_hermitian, ← ofReal_norm, Complex.norm_conj, ofReal_norm]
  | succ n ih =>
    rw [col_succ hL hb]
    constructor
    · intro A z
      rw [applyK, applyK, ← tsum_mul_left]
      refine tsum_congr fun D => ?_
      rw [hshift]
      ring
    · rw [pow_succ' (op L β θ) n, mul_assoc]
      exact scaled_bound hL hb _ ih.1 (ENNReal.mul_ne_top (ENNReal.pow_ne_top ho)
        (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hr)) ih.2

private noncomputable abbrev cycleWord {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (θ : Freq)
    (v : Fin m → Shape) := ∏ j, ((prob L β (v j)).toReal : ℂ) * kernel L β θ (v j) (v (j+1))

private theorem cycle_cons {n : ℕ} (L : ℕ) (β : ℝ≥0) (θ : Freq) (A : Shape) (v : Fin n → Shape) :
    cycleWord L β θ (Fin.cons (α := fun _ => Shape) A v) =
      ((prob L β A).toReal : ℂ) * walk L β θ A A v := by
  unfold cycleWord walk
  rw [Finset.prod_mul_distrib, Fin.prod_univ_succ, mul_assoc]
  simp only [Fin.cons_zero, Fin.cons_succ]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  cases i using Fin.lastCases with
  | last => rw [Fin.last_add_one, Fin.cons_zero, Fin.snoc_last]
  | cast j => rw [Auxiliary170.cast_next, Fin.cons_succ, Fin.snoc_castSucc]

private theorem diagonal (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (ho : op L β θ ≠ ⊤) {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (hrow : ∀ A, energy L β (kernel L β θ A) ≤ r) (A : Shape) (n : ℕ) :
    ‖col L β θ A (n+1) A‖ₑ ≤ r * op L β θ ^ n := by
  rw [col_succ hL hb]
  have h := (col_bound hL hb ho hr hrow A n).2
  have hs : halfPow (energy L β (col L β θ A n)) ≤ op L β θ ^ n * halfPow r := by
    apply (ENNReal.rpow_le_rpow_iff (by norm_num : (0:ℝ) < 2)).mp
    rw [ENNReal.rpow_two, ENNReal.rpow_two, halfSq]
    exact h
  refine (cs hb _ _).trans ((mul_le_mul' (ENNReal.rpow_le_rpow (hrow A)
    (by norm_num : (0:ℝ) ≤ 1/2)) hs).trans_eq ?_)
  rw [mul_comm (op L β θ ^ n), ← mul_assoc, ← sq, halfSq]

private theorem trace_bound {m : ℕ} [NeZero m] (hm : 2 ≤ m)
    (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (ho : op L β θ ≠ ⊤) {r : ℝ≥0∞} (hr : r ≠ ⊤)
    (hrow : ∀ A, energy L β (kernel L β θ A) ≤ r)
    (good : Shape → Prop) (hs : Summable (cycleWord (m := m) L β θ)) :
    ‖∑' v : Fin m → Shape, if good (v 0) then 0 else cycleWord L β θ v‖ₑ ≤
      (∑' A, if good A then 0 else prob L β A) * (r * op L β θ ^ (m-2)) := by
  obtain ⟨n,rfl⟩ : ∃ n, m = n + 2 := ⟨m-2, by omega⟩
  let e := Fin.consEquiv (fun _ : Fin (n+2) => Shape)
  let f (v : Fin (n+2) → Shape) := if good (v 0) then (0:ℂ) else cycleWord L β θ v
  have hf : Summable f := by
    refine hs.norm.of_norm_bounded fun v => ?_
    simp only [f]; split_ifs
    · simpa only [norm_zero] using norm_nonneg (cycleWord L β θ v)
    · exact le_rfl
  have hh : Summable (fun p => f (e p)) := e.summable_iff.mpr hf
  change ‖∑' v, f v‖ₑ ≤ _
  rw [← e.tsum_eq, hh.tsum_prod, ← ENNReal.tsum_mul_right]
  refine eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun A => ?_)
  simp only [f, e, Fin.consEquiv_apply, Fin.cons_zero, cycle_cons]
  split_ifs
  · simp
  rw [tsum_mul_left, eNorm_mul, Auxiliary93.enorm_real _ (prob_ne_top hb A)]
  exact mul_le_mul_right (diagonal hL hb ho hr hrow A n) _

noncomputable abbrev bare (L : ℕ) (β : ℝ≥0) (A C : Shape) :=
  ∑' z : Site, mFourier z (0 : UnitAddTorus (Fin 6)) *
    markedContactKernel L β (fun _ _ _ _ => 1) A.val (z +ᵥ C.val) /
      ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)

private theorem row_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hη : eta1 L β ≤ 1)
    (hB : ∀ A C, (bare L β A C).im = 0 ∧ 0 ≤ (bare L β A C).re ∧
      (bare L β A C).re ≤ (flowG L β)⁻¹ * min (attachRate L β 1 A.val) (attachRate L β 1 C.val))
    (θ : Freq) (A : Shape) :
    energy L β (kernel L β θ A) ≤ ENNReal.ofReal (flowG L β)⁻¹ ^ 2 * 4 := by
  have hg := (Auxiliary243.flowG_pos hL hb).le
  have hk (C : Shape) : ‖kernel L β θ A C‖ ≤ (flowG L β)⁻¹ * attachRate L β 1 C.val := by
    have h := (Auxiliary1207.block_bound hL hb θ 0 (fun _ => 1) (fun _ => le_rfl) A C).2.1
    change ‖∑' z, Auxiliary170.term L β θ 0 (fun _ => 1) A C z‖ ≤
      ‖∑' z, Auxiliary170.term L β 0 0 (fun _ => 1) A C z‖ at h
    rw [bare_term hb, bare_term hb, ← coef_eq] at h
    have e : kernel L β 0 A C = bare L β A C := by
      rw [← coef_eq, bare, tsum_div_const]; rfl
    rw [coef_eq, e, ← Complex.re_add_im (bare L β A C), (hB A C).1, Complex.ofReal_zero,
      zero_mul, add_zero, Complex.norm_real, Real.norm_of_nonneg (hB A C).2.1] at h
    exact h.trans ((hB A C).2.2.trans
      (mul_le_mul_of_nonneg_left (min_le_right ..) (inv_nonneg.mpr hg)))
  let d (C : Shape) := ENNReal.ofReal ((attachRate L β 1 C.val - 1)^2)
  have hd : ∑' C, prob L β C * d C ≤ 1 := by
    rw [← Auxiliary154.rate_variance hL hb, volume_sum hb] at hη
    simpa only [finLift_coe] using hη
  refine le_trans (b := ENNReal.ofReal (flowG L β)⁻¹ ^ 2 *
    (∑' C, prob L β C * (2 * d C + 2))) ?_ ?_
  · rw [← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun C => ?_
    rw [mul_left_comm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
    apply mul_le_mul_right
    rw [← ENNReal.ofReal_pow (inv_nonneg.mpr hg)]
    have h := pow_le_pow_left₀ (norm_nonneg _) (hk C) 2
    rw [mul_pow] at h
    refine (ENNReal.ofReal_le_ofReal h).trans ?_
    rw [ENNReal.ofReal_mul (sq_nonneg _)]
    apply mul_le_mul_right
    have hi : attachRate L β 1 C.val ^ 2 ≤ 2 * (attachRate L β 1 C.val - 1)^2 + 2 := by
      nlinarith [sq_nonneg (attachRate L β 1 C.val - 2)]
    exact (ENNReal.ofReal_le_ofReal hi).trans_eq (by
      rw [ENNReal.ofReal_add (by positivity) (by norm_num), ENNReal.ofReal_mul (by norm_num)]
      norm_num [d])
  · apply mul_le_mul_right
    simp_rw [mul_add, mul_left_comm (prob L β _) 2, tsum_add, ENNReal.tsum_mul_left,
      ENNReal.tsum_mul_right, prob_total hb]
    exact (add_le_add_left (mul_le_mul_right hd 2) _).trans (by norm_num)

variable {m : ℕ} [NeZero m]
open Auxiliary170 (raw even odd Kpos rootWeight volumeMark)

noncomputable abbrev omitAt (good : Finset Site → Prop) (p : Fin m)
    (i : Fin (2*m)) (A : Finset Site) : ℝ≥0∞ :=
  if i = even p ∧ good A then 0 else 1

omit [NeZero m] in
private theorem prod_omit {α : Type*} [CommMonoidWithZero α] (p : Fin m)
    (P : Fin m → Prop) (v : Fin m → α) :
    (∏ j, if j = p ∧ P j then 0 else v j) = if P p then 0 else ∏ j, v j := by
  by_cases h : P p
  · rw [ite_eq_left h]
    exact Finset.prod_eq_zero (Finset.mem_univ p) (ite_eq_left ⟨rfl,h⟩)
  · rw [ite_eq_right h]
    refine Finset.prod_congr rfl fun j _ => ite_eq_right ?_
    rintro ⟨rfl,h'⟩
    exact h h'

private theorem raw_omit (L : ℕ) (β : ℝ≥0) (good : Finset Site → Prop)
    (hg : ∀ (D : Finset Site) (s : Site), good (s +ᵥ D) = good D) (p : Fin m) :
    raw L β (fun _ => 0) (omitAt good p) (fun _ _ => 1) =
      ∑' A : {v : Fin m → Shape // ¬good (v p).val}, ∑' d : Fin m → Site, if ∑ j, d j = 0 then
        ∏ j, rootWeight (A.val j) 0 * (Auxiliary93.shapeProb L β ∅ (A.val j).val * volumeMark L β 0 (A.val j).val *
          Kpos L β 0 (fun _ => 1) (A.val j).val (d j +ᵥ (A.val (j+1)).val)) else 0 := by
  let H := fun (j : Fin m) (A C : Finset Site) =>
    if j = p ∧ good A then 0 else Auxiliary93.shapeProb L β ∅ A * Kpos L β 0 (fun _ => 1) A C
  have hshift j A C (s : Site) : H j (s +ᵥ A) (s +ᵥ C) = H j A C := by
    have hp := Auxiliary93.shapeProb_shift L β ∅ A s
    simp only [Finset.image_empty] at hp
    simp only [H, hg]
    simp only [← Auxiliary170.image_eq_vadd, hp, Auxiliary170.Kpos_shift]
  have hraw : raw L β (fun _ => 0) (omitAt good p) (fun _ _ => 1) =
      ∑' B : Fin m → Shape, rootWeight (B 0) 0 * ∏ j, H j (B j).val (B (j+1)).val := by
    have e (j : Fin m) : even j = even p ↔ j = p := by
      simp [even, Fin.ext_iff]
    have o (j : Fin m) : odd j ≠ even p := by
      simp only [odd, even, ne_eq, Fin.ext_iff]; omega
    let F := fun B : Fin m → Finset Site => if 0 ∈ B 0 then
      (∏ j, H j (B j) (B (j+1))) / ((B 0).card : ℝ≥0∞) else 0
    rw [Auxiliary170.raw_formula]
    trans ∑' B, F B
    · refine tsum_congr fun B => ?_
      simp only [F, H, Kpos, omitAt, o, e, pow_zero, ENNReal.ofReal_one, one_mul, false_and,
        ite_false, mul_ite, ite_mul, mul_one, zero_mul, mul_zero]
    rw [Auxiliary170.tsum_shape F]
    · refine tsum_congr fun A => ?_
      simp only [F, rootWeight, div_eq_mul_inv]
      split_ifs <;> simp [mul_comm]
    · intro B j hj
      have hz : H j (B j) (B (j+1)) = 0 := by simp [H, hj]
      simp [F, Finset.prod_eq_zero (f := fun k => H k (B k) (B (k+1))) (Finset.mem_univ j) hz]
  rw [hraw, Auxiliary170.reroot_word H hshift]
  let F := fun (A : Fin m → Shape) => ∑' d : Fin m → Site, if ∑ j, d j = 0 then
    ∏ j, rootWeight (A j) 0 * (Auxiliary93.shapeProb L β ∅ (A j).val * volumeMark L β 0 (A j).val *
      Kpos L β 0 (fun _ => 1) (A j).val (d j +ᵥ (A (j+1)).val)) else 0
  erw [tsum_subtype {v : Fin m → Shape | ¬good (v p).val} F]
  refine tsum_congr fun A => ?_
  simp only [Set.indicator, Set.mem_ofPred_eq, H, mul_ite, mul_zero, prod_omit, F, volumeMark,
    pow_zero, ENNReal.ofReal_one, mul_one]
  by_cases h : good (A p).val <;> simp [h]

private theorem cycle_summable (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : Freq) : Summable (cycleWord (m := m) L β θ) := by
  let R := |(flowG L β ^ 2 * chiReal L β)⁻¹| * chiReal L β
  have hp := ENNReal.summable_toReal (show ∑' v : Fin m → Shape, (∏ i, prob L β (v i)) ≠ ⊤ by
    rw [Auxiliary170.prod_tsum_weights (fun (_ : Fin m) A => prob L β A)]
    simp [prob_total hb])
  refine (hp.mul_right (R^m)).of_norm_bounded fun v => ?_
  simp only [cycleWord, norm_prod, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
    ENNReal.toReal_prod, Finset.prod_mul_distrib]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  simpa using Finset.prod_le_prod₀ (s := Finset.univ) (f := fun i => ‖kernel L β θ (v i) (v (i+1))‖)
    (g := fun _ => R) (fun _ _ => norm_nonneg _) (fun _ _ => Auxiliary77.kernel_bound hL hb _ _ _)

private theorem rotate_trace (L : ℕ) (β : ℝ≥0) (θ : Freq) (good : Finset Site → Prop) (p : Fin m) :
    (∑' A : {v : Fin m → Shape // ¬good (v p).val}, cycleWord L β θ A.val) =
      ∑' A : Fin m → Shape, if good (A 0).val then 0 else cycleWord L β θ A := by
  erw [tsum_subtype {v : Fin m → Shape | ¬good (v p).val} (cycleWord L β θ)]
  let e := (Equiv.addLeft p).symm.arrowCongr (Equiv.refl Shape)
  rw [← e.tsum_eq (fun A => if good (A 0).val then 0 else cycleWord L β θ A)]
  refine tsum_congr fun A => ?_
  have hv (j : Fin m) : e A j = A (p+j) := rfl
  have he : cycleWord L β θ (e A) = cycleWord L β θ A := by
    simp only [cycleWord, hv, ← add_assoc]
    exact Equiv.prod_comp (Equiv.addLeft p) (fun j =>
      ((prob L β (A j)).toReal : ℂ) * kernel L β θ (A j) (A (j+1)))
  simp only [Set.indicator, Set.mem_ofPred_eq, he, hv, add_zero]
  by_cases h : good (A p).val <;> simp [h]

private noncomputable abbrev badTrace (m L : ℕ) [NeZero m] (β : ℝ≥0)
    (good : Finset Site → Prop) (θ : Freq) :=
  ∑' A : Fin m → Shape, if good (A 0).val then 0 else cycleWord L β θ A

private theorem restricted_fourier (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (good : Finset Site → Prop)
    (hg : ∀ (D : Finset Site) (s : Site), good (s +ᵥ D) = good D) (p : Fin m) :
    let R := raw L β (fun _ => 0) (omitAt good p) (fun _ _ => 1)
    R < ⊤ ∧ (R.toReal : ℂ) =
      (((flowG L β * chiReal L β)^(2*m) : ℝ) : ℂ) * ∫ θ, badTrace m L β good θ := by
  intro R
  let I := {v : Fin m → Shape // ¬good (v p).val}
  let c (A : I) (j : Fin m) (z : Site) :=
    (Auxiliary170.q L β 0 0 (fun _ => 1) (A.val j) (A.val (j+1)) z).toNNReal
  have hc θ A j z : (c A j z : ℂ) * mFourier z θ =
      ((prob L β (A.val j)).toReal : ℂ) * (normalizedVolume L β (A.val j).val : ℂ)^0 *
        Auxiliary170.term L β θ 0 (fun _ => 1) (A.val j) (A.val (j+1)) z :=
    Auxiliary170.coeff_term hL hb θ 0 0 (fun _ => 1) (fun _ => le_rfl) _ _ _
  have hs (A : I) (j : Fin m) : Summable (c A j) := by
    have h := (Auxiliary1207.block_bound hL hb 0 0 (fun _ => 1) (fun _ => le_rfl)
      (A.val j) (A.val (j+1))).1.mul_left
      (((prob L β (A.val j)).toReal : ℂ) * (normalizedVolume L β (A.val j).val : ℂ)^0)
    unfold Auxiliary1207.term at h
    simp_rw [Auxiliary170.term] at hc
    simp_rw [← hc 0 A j] at h
    exact NNReal.summable_coe.mp (Complex.summable_ofReal.mp (by simpa [mFourier] using h))
  have hw θ A : (∏ j, ∑' z, (c A j z : ℂ) * mFourier z θ) = cycleWord L β θ A.val := by
    simp only [hc, tsum_mul_left, cycleWord, pow_zero, mul_one, bare_term hb]
  have hz A : ((∏ j, ∑' z, c A j z : ℝ≥0) : ℂ) = cycleWord L β 0 A.val := by
    simpa only [mFourier, ContinuousMap.coe_mk, Pi.zero_apply, fourier_eval_zero,
      Finset.prod_const_one, mul_one, ← Complex.ofReal_tsum, NNReal.coe_tsum, Complex.ofReal_prod,
      NNReal.coe_prod] using hw 0 A
  have hsum : Summable (fun A : I => cycleWord L β 0 A.val) :=
    (cycle_summable hL hb 0).subtype _
  have hs0 := NNReal.summable_coe.mp (Complex.summable_ofReal.mp (hsum.congr fun A => (hz A).symm))
  let S := ∑' w : I × (Fin m → Site), if ∑ j, w.2 j = 0 then ∏ j, (c w.1 j (w.2 j) : ℝ≥0∞) else 0
  obtain ⟨hfin,hreal⟩ := Auxiliary170.closed_fourier c hs hs0
  have ht θ : (∑' A : I, ∏ j, ∑' z, (c A j z : ℂ) * mFourier z θ) = badTrace m L β good θ :=
    (tsum_congr (hw θ)).trans (rotate_trace L β θ good p)
  simp_rw [ht] at hreal
  have heq : R = S * ENNReal.ofReal ((flowG L β * chiReal L β)^(2*m)) := by
    have hco (A : I) j z : (c A j z : ℝ≥0∞) = _ := ENNReal.coe_toNNReal
      (Auxiliary170.q_finite hL hb 0 0 (fun _ => 1) (fun _ => le_rfl) (A.val j) (A.val (j+1)) z)
    dsimp only [R, S]
    rw [raw_omit L β good hg p, tsum_prod', ← ENNReal.tsum_mul_right]
    refine tsum_congr fun A => ?_
    rw [← ENNReal.tsum_mul_right]
    refine tsum_congr fun d => ?_
    simp only [hco, ite_mul, zero_mul]
    split_ifs
    · exact (Auxiliary170.q_word hL hb (fun _ => 0) (fun _ => 0) (fun _ _ => 1) A.val d).symm
    · rfl
  rw [heq, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (mul_nonneg
    (Auxiliary243.flowG_pos hL hb).le (chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)).le) _),
    Complex.ofReal_mul, hreal]
  exact ⟨ENNReal.mul_lt_top hfin ENNReal.ofReal_lt_top, mul_comm ..⟩

noncomputable abbrev singleMass (L : ℕ) (β : ℝ≥0) (good : Finset Site → Prop) (p : Fin m) :=
  raw L β (fun _ => 0) (omitAt good p) (fun _ _ => 1) /
    ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))

private theorem restricted_trace (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hβ : (1/2 : ℝ) ≤ β) (good : Finset Site → Prop)
    (hg : ∀ (D : Finset Site) (s : Site), good (s +ᵥ D) = good D) (p : Fin m) :
    singleMass L β good p < ⊤ ∧ ((singleMass L β good p).toReal : ℂ) =
      (∫ θ, badTrace m L β good θ ∂nuMeasure L β) / (continuumC4 : ℂ) := by
  obtain ⟨hχ, hlam, hξ, hid⟩ := Auxiliary269.stopped_facts hL hb hβ
  have hG := Auxiliary243.flowG_pos hL hb
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hU : 0 < cycleUnitU L β (2*m) := by unfold cycleUnitU; positivity
  have hden : 0 < exposureUnit L β (ContactGraph.cycle m) (fun _ => 0) := by
    change 0 < cycleUnitU L β (2*m) * zetaReal L β ^ _
    positivity
  obtain ⟨hr, hf⟩ := restricted_fourier hL hb good hg p
  refine ⟨ENNReal.div_lt_top hr.ne (ENNReal.ofReal_pos.mpr hden).ne', ?_⟩
  erw [singleMass, ENNReal.toReal_div, ENNReal.toReal_ofReal hden.le, Complex.ofReal_div, hf,
    nuMeasure, integral_smul_measure, ENNReal.toReal_ofReal (pow_nonneg hξ.le _), Complex.real_smul]
  simp only [exposureUnit, ContactGraph.cycle, ite_true, cycleUnitU, hid, Finset.sum_const_zero,
    Nat.cast_zero, zero_sub, zpow_neg, zpow_ofNat, Complex.ofReal_mul,
    Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_inv]
  have hC : 0 < continuumC4 := by unfold continuumC4; positivity
  field_simp (disch := norm_cast; positivity)

@[expose] def goodShape (L : ℕ) (β : ℝ≥0) (D : Finset Site) : Prop :=
  boundaryOverlapWeight L β D ≤ ENNReal.ofReal (flowLambda L β ^ (1/100 : ℝ))

private theorem good_shift (L : ℕ) (β : ℝ≥0) (D : Finset Site) (s : Site) :
    goodShape L β (s +ᵥ D) = goodShape L β D := by
  have ht : translationClass ((s +ᵥ D : Finset Site) : Set Site) = translationClass D := by
    rw [Finset.coe_vadd_finset]
    ext E
    constructor
    · rintro ⟨x,rfl⟩
      exact ⟨x+s, add_vadd _ _ _⟩
    · rintro ⟨x,rfl⟩
      exact ⟨x-s, by dsimp only; rw [← add_vadd, sub_add_cancel]⟩
  unfold goodShape boundaryOverlapWeight
  rw [ht]

theorem prob_bad (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hx : 0 < flowLambda L β) {P : ℝ} (hP : 0 < P)
    (h : volumeBiased L β (boundaryOverlapWeight L β) ≤
      ENNReal.ofReal (P * flowLambda L β ^ (3/5 : ℝ))) :
    (∑' A : Shape, if goodShape L β A.val then 0 else prob L β A) ≤
      ENNReal.ofReal (P * flowLambda L β ^ (59/100 : ℝ)) := by
  let t := flowLambda L β ^ (1/100 : ℝ)
  have ht : 0 < t := Real.rpow_pos_of_pos hx _
  apply (ENNReal.mul_le_mul_iff_left (ENNReal.ofReal_pos.mpr ht).ne' ENNReal.ofReal_ne_top).mp
  rw [← ENNReal.ofReal_mul (mul_pos hP (Real.rpow_pos_of_pos hx _)).le, mul_assoc,
    show flowLambda L β ^ (59/100 : ℝ) * t = flowLambda L β ^ (3/5 : ℝ) by
      rw [← Real.rpow_add hx]; norm_num, ← ENNReal.tsum_mul_right]
  rw [volume_sum hb] at h
  refine le_trans (tsum_le_tsum fun A => ?_) h
  split_ifs with ha
  · simp
  · exact mul_le_mul_right (le_of_not_ge ha) _

private theorem exponent_bound {x G c P U : ℝ} (hx : 0 < x) (hx1 : x ≤ 1)
    (hc : 0 < c) (hP : 0 < P) (hU : 0 < U) (hG : c * x ^ (0.287 : ℝ) ≤ G)
    {n : ℕ} (hn : n ≤ 4) :
    (x ^ (-1/28800 : ℝ))^n * (P * x^(59/100 : ℝ) * (G⁻¹ ^ 2 * 4) * U / continuumC4) ≤
      P * (c⁻¹ ^ 2 * 4) * U / continuumC4 * x^(1/100 : ℝ) := by
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hg := mul_pos hc (Real.rpow_pos_of_pos hx (0.287 : ℝ))
  calc
    _ ≤ (x ^ (-1/28800 : ℝ))^n * (P * x^(59/100 : ℝ) *
        ((c * x^(0.287 : ℝ))⁻¹ ^ 2 * 4) * U / continuumC4) := by
      have : 0 < G := hg.trans_le hG
      gcongr
    _ = P * (c⁻¹ ^ 2 * 4) * U / continuumC4 *
        x^((-1/28800 : ℝ) * n + 59/100 + (-0.287)*2) := by
      rw [Real.rpow_add hx, Real.rpow_add hx, Real.rpow_mul_natCast hx.le,
        show (-0.287 : ℝ) * 2 = -0.287 * ((2 : ℕ) : ℝ) by norm_num,
        Real.rpow_mul_natCast hx.le, Real.rpow_neg hx.le, mul_inv]
      ring
    _ ≤ _ := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      apply Real.rpow_le_rpow_of_exponent_ge hx hx1
      linarith [(show (n : ℝ) ≤ 4 by exact_mod_cast hn)]

theorem single_bound (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hβ : (1/2 : ℝ) ≤ β) (hη : eta1 L β ≤ 1)
    (hB : ∀ A C, (bare L β A C).im = 0 ∧ 0 ≤ (bare L β A C).re ∧
      (bare L β A C).re ≤ (flowG L β)⁻¹ * min (attachRate L β 1 A.val) (attachRate L β 1 C.val))
    (ho : ∀ θ, op L β θ ≠ ⊤)
    (hx : 0 < flowLambda L β) (hx1 : flowLambda L β ≤ 1)
    {c P U : ℝ} (hc : 0 < c) (hP : 0 < P) (hU : 0 < U)
    (hG : c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β)
    (hp : (∑' A : Shape, if goodShape L β A.val then 0 else prob L β A) ≤
      ENNReal.ofReal (P * flowLambda L β ^ (59/100 : ℝ)))
    (hm : 2 ≤ m) (hint : (∫⁻ θ, op L β θ ^ (m-2) ∂nuMeasure L β) ≤ ENNReal.ofReal U)
    {n : ℕ} (hn : n ≤ 4) (p : Fin m) :
    ENNReal.ofReal (flowLambda L β ^ (-1/28800 : ℝ)) ^ n * singleMass L β (goodShape L β) p ≤
      ENNReal.ofReal (P * (c⁻¹ ^ 2 * 4) * U / continuumC4 * flowLambda L β ^ (1/100 : ℝ)) := by
  have h4 : 0 < continuumC4 := by unfold continuumC4; positivity
  have hg := Auxiliary243.flowG_pos hL hb
  let b := ENNReal.ofReal (P * flowLambda L β ^ (59/100 : ℝ))
  let r := ENNReal.ofReal (flowG L β)⁻¹ ^ 2 * 4
  have hr : r ≠ ⊤ := by unfold r; finiteness
  have htr (θ) : ‖badTrace m L β (goodShape L β) θ‖ₑ ≤ b*r * op L β θ^(m-2) := by
    rw [mul_assoc]
    exact (trace_bound hm hL hb (ho θ) hr (row_bound hL hb hη hB θ)
      (fun A => goodShape L β A.val) (cycle_summable hL hb θ)).trans (mul_le_mul_left hp _)
  obtain ⟨hf,he⟩ := restricted_trace hL hb hβ _ (good_shift L β) p
  have hi : ‖∫ θ, badTrace m L β (goodShape L β) θ ∂nuMeasure L β‖ₑ ≤ b*r * ENNReal.ofReal U := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono htr).trans ?_)
    rw [lintegral_const_mul' _ _ (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hr)]
    exact mul_le_mul_right hint _
  have h4' : ‖(continuumC4 : ℂ)‖ₑ = ENNReal.ofReal continuumC4 := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg h4.le]
  rw [← Auxiliary93.enorm_real _ hf.ne, he, div_eq_mul_inv _ (continuumC4 : ℂ), eNorm_mul,
    eNorm_inv (by exact_mod_cast h4.ne'), h4']
  refine le_trans (mul_le_mul_right (mul_le_mul_left hi _) _) ?_
  have hr' : r = ENNReal.ofReal ((flowG L β)⁻¹ ^ 2 * 4) := by
    rw [ENNReal.ofReal_mul (sq_nonneg _), ENNReal.ofReal_pow (by positivity)]
    norm_num [r]
  unfold b
  rw [hr', ← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity), ← div_eq_mul_inv _ (ENNReal.ofReal continuumC4), ← ENNReal.ofReal_div_of_pos h4,
    ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal (exponent_bound hx hx1 hc hP hU hG hn)

open Auxiliary170 (half degrees atomWeight Tuple raw_atomic)

noncomputable abbrev pairMark (fe fo : Fin m → Finset Site → ℝ≥0∞) (i : Fin (2*m)) :=
  if (ContactGraph.cycle m).odd i then fo (half i) else fe (half i)

noncomputable abbrev pairMass (L : ℕ) (β : ℝ≥0) (fe fo : Fin m → Finset Site → ℝ≥0∞)
    (t : Fin m → ℕ → ℝ≥0) :=
  raw L β (fun _ => 0) (pairMark fe fo) t /
    ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))

omit [NeZero m] in
private theorem even_mark (fe fo : Fin m → Finset Site → ℝ≥0∞) (j : Fin m) :
    pairMark fe fo (even j) = fe j := by
  simp [pairMark, ContactGraph.cycle, even, half]

omit [NeZero m] in
private theorem odd_mark (fe fo : Fin m → Finset Site → ℝ≥0∞) (j : Fin m) :
    pairMark fe fo (odd j) = fo j := by
  have hh : half (odd j) = j := by apply Fin.ext; dsimp [odd, half]; omega
  rw [pairMark, hh, ite_eq_left (by simp [ContactGraph.cycle, odd])]

private theorem weight_mono (L : ℕ) (β : ℝ≥0) (t : Fin m → ℕ → ℝ≥0)
    (ht : ∀ j k, t j k ≤ 1) (A : Tuple m) :
    atomWeight L β t A ≤ atomWeight L β (fun _ _ => 1) A := by
  unfold atomWeight
  split_ifs
  · apply ENNReal.div_le_div_right
    refine Finset.prod_le_prod fun j _ => mul_le_mul_right (tsum_le_tsum fun l =>
      tsum_le_tsum fun r => ?_) _
    unfold Auxiliary170.J
    refine mul_le_mul_right (lintegral_mono fun ω => ?_) _
    unfold Auxiliary170.offTest
    split_ifs
    · exact ENNReal.coe_le_coe.mpr (ht _ _)
    · exact le_rfl
  · exact le_rfl

theorem exclude_all (L : ℕ) (β : ℝ≥0) (t : Fin m → ℕ → ℝ≥0)
    (ht : ∀ j k, t j k ≤ 1) (fe fo : Fin m → Finset Site → ℝ≥0∞)
    (a b : Fin m → ℕ) (c : ℝ≥0∞) (he : ∀ j A, fe j A ≤ c ^ a j)
    (ho : ∀ j A, fo j A ≤ c ^ b j) (good : Finset Site → Prop) :
    pairMass L β fe fo t - pairMass L β (fun j A => if good A then fe j A else 0) fo t ≤
      ∑ p : Fin m, c ^ (∑ j, (a j + b j)) * singleMass L β good p := by
  let F := pairMark fe fo
  let G := pairMark (fun j A => if good A then fe j A else 0) fo
  let n := ∑ j, (a j + b j)
  let den := ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))
  let W (u : Fin m → ℕ → ℝ≥0) (f : Fin (2*m) → Finset Site → ℝ≥0∞) (A : Tuple m) :=
    atomWeight L β u A * (∏ i, f i (A i)) / den
  have hW u f : raw L β (fun _ => 0) f u / den = ∑' A, W u f A := by
    simp only [W, raw_atomic, pow_zero, one_mul, div_eq_mul_inv, ENNReal.tsum_mul_right]
  have bound (A : Tuple m) : (∏ i, F i (A i)) ≤ c^n := by
    rw [Auxiliary170.prod_pairs, ← Finset.prod_pow_eq_pow_sum]
    refine Finset.prod_le_prod fun j _ => ?_
    rw [pow_add, show F (even j) = _ from even_mark fe fo j, show F (odd j) = _ from odd_mark fe fo j]
    exact mul_le_mul' (he j _) (ho j _)
  have point (A : Tuple m) : W t F A ≤ W t G A +
      ∑ p, c^n * W (fun _ _ => 1) (omitAt good p) A := by
    by_cases h : ∀ j, good (A (even j))
    · refine le_add_right (le_of_eq ?_)
      simp only [W, Auxiliary170.prod_pairs, F, G, even_mark, odd_mark, h, ite_true]
    push Not at h
    obtain ⟨j,hj⟩ := h
    refine le_add_left (le_trans ?_ (Finset.single_le_sum (fun _ _ => zero_le)
      (Finset.mem_univ j)))
    have h1 (i) : omitAt good j i (A i) = 1 := by
      refine ite_eq_right ?_
      rintro ⟨rfl,hi⟩
      exact hj hi
    simp only [W, h1, Finset.prod_const_one, mul_one, ← mul_div_assoc]
    rw [mul_comm (c^n)]
    exact ENNReal.div_le_div_right (mul_le_mul' (weight_mono L β t ht A) (bound A)) _
  apply tsub_le_iff_left.mpr
  change raw L β (fun _ => 0) F t / den ≤ raw L β (fun _ => 0) G t / den +
    ∑ p, c^n * (raw L β (fun _ => 0) (omitAt good p) (fun _ _ => 1) / den)
  simpa only [hW, tsum_add, ENNReal.tsum_mul_left,
    Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)] using tsum_le_tsum point

theorem ordinary_le (hL : 1 ≤ L) (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (hβ : (1/2 : ℝ) ≤ β) (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0) :
    ENNReal.ofReal (alternatingCycleMeasure L β m (degrees a b) (fun i n => t (half i) n)) ≤
      pairMass L β (fun j => volumeMark L β (a j)) (fun j => volumeMark L β (b j)) t := by
  have hχ := (Auxiliary269.stopped_facts hL hb hβ).1
  have hlam := (Auxiliary269.stopped_facts hL hb hβ).2.1
  have hG := Auxiliary243.flowG_pos hL hb
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  have hU : 0 < cycleUnitU L β (2*m) := by unfold cycleUnitU; positivity
  have hden : 0 < exposureUnit L β (ContactGraph.cycle m) (fun _ => 0) := by
    change 0 < cycleUnitU L β (2*m) * zetaReal L β ^ _
    positivity
  have e : pairMark (fun j => volumeMark L β (a j)) (fun j => volumeMark L β (b j)) =
      fun i => volumeMark L β (degrees a b i) := by
    funext i
    unfold pairMark degrees
    split_ifs <;> rfl
  rw [pairMass, e]
  refine le_trans (le_of_eq (congrArg ENNReal.ofReal ?_)) ENNReal.ofReal_toReal_le
  erw [Auxiliary170.ordinary_raw, ENNReal.toReal_div, ENNReal.toReal_ofReal hden.le,
    Auxiliary170.raw_normalized, ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hζ.le) _)]
  simp only [exposureUnit, ContactGraph.cycle, ite_true, Finset.sum_const_zero, Nat.cast_zero,
    zero_sub, zpow_sub₀ hζ.ne', zpow_natCast, zpow_neg, inv_pow]
  field_simp
  rfl

end Z6.Auxiliary1283
end
