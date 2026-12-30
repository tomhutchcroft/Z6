module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.EvenCycleTraceAndVolumeTruncationAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import TauCeti.Analysis.Fourier.Monomial

/-!
# High single-site moments of alternating cycles

Two powers of 352 ordinary blocks bound the frequency integral by the unmarked rank 1408 trace.
The other factors use the pointwise Hilbert–Schmidt bound.
-/

public section
open MeasureTheory UnitAddTorus Filter Classical
open scoped NNReal ENNReal Topology ComplexConjugate Pointwise Matrix.Norms.Frobenius

namespace Z6
namespace Auxiliary1034
open Auxiliary170

section Matrix
variable {X : Type} [Fintype X] [DecidableEq X]

private theorem chain (B H : Matrix X X ℂ) (n : ℕ) :
    (∑ u : Fin (n+1) → X, (∏ j : Fin n, B (u j.castSucc) (u j.succ)) *
      H (u (Fin.last n)) (u 0)) = (H * B^n).trace := by
  induction n generalizing H with
  | zero =>
    rw [← (Fin.consEquiv (fun _ : Fin 1 => X)).sum_comp, Fintype.sum_prod_type]
    simp [Matrix.trace, Fin.last]
  | succ n ih =>
    rw [← (Fin.consEquiv (fun _ : Fin (n+2) => X)).sum_comp, Fintype.sum_prod_type,
      Finset.sum_comm, pow_succ', ← mul_assoc, ← ih]
    refine Finset.sum_congr rfl fun u _ => ?_
    simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.castSucc_zero,
      ← Fin.succ_castSucc, Fin.cons_zero, Fin.cons_succ, ← Fin.succ_last,
      Matrix.mul_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring

private theorem cycle (B H : Matrix X X ℂ) {m : ℕ} [NeZero m] (l : Fin m) :
    (∑ u : Fin m → X, ∏ j, (if j = l then H else B) (u j) (u (j+1))) =
      (H * B^(m-1)).trace := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  let e := Equiv.addRight (l - Fin.last n)
  rw [← (e.arrowCongr (Equiv.refl X)).sum_comp, show n.succ - 1 = n from rfl, ← chain]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [← Equiv.prod_comp e, Fin.prod_univ_castSucc]
  have hel : e (Fin.last n) = l := by simp [e]
  have he (j : Fin (n+1)) : e j + 1 = e (j+1) := by
    simp only [e, Equiv.coe_addRight]; abel
  simp only [he, Equiv.arrowCongr_apply, Fin.last_add_one, cast_next]
  simp [← hel]

private theorem hsSq (B : Matrix X X ℂ) : ‖B‖ ^ 2 = ∑ i, ∑ j, ‖B i j‖ ^ 2 := by
  simp only [Matrix.frobenius_norm_def, Real.rpow_two, ← Real.sqrt_eq_rpow]
  exact Real.sq_sqrt (by positivity)

private theorem tr_bound (H B : Matrix X X ℂ) :
    ‖(H * B).trace‖ ≤ ‖H‖ * ‖B‖ := by
  have h := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ
    (fun p : X × X => ‖H p.1 p.2‖) (fun p => ‖B p.2 p.1‖)
  simp only [Fintype.sum_prod_type, ← hsSq, Real.sqrt_sq (norm_nonneg _)] at h
  rw [Finset.sum_comm (f := fun i j => ‖B j i‖ ^ 2), ← hsSq, Real.sqrt_sq (norm_nonneg _)] at h
  unfold Matrix.trace
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ => ?_).trans h)
  simp only [Matrix.diag_apply, Matrix.mul_apply, ← norm_mul]
  exact norm_sum_le _ _

private theorem tr_sq (B : Matrix X X ℂ) (hB : B.IsHermitian) (k : ℕ) :
    (B^(k+k)).trace = ((‖B^k‖^2 : ℝ) : ℂ) := by
  rw [pow_add, hsSq, Matrix.trace]
  have h i j : (B^k) j i = conj ((B^k) i j) := by
    exact ((hB.pow k).apply j i).symm
  simp only [Matrix.diag_apply, Matrix.mul_apply, Complex.ofReal_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [h i j, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private theorem trace_bound {D : ℝ} (B H : Matrix X X ℂ) (hB : B.IsHermitian)
    (h : ‖B‖ ≤ D) (h' : ‖H‖ ≤ D) {m k : ℕ} (hm : k+k+2 ≤ m) :
    (H * B^(m-1)).trace.re ≤ D^(m-(k+k)) * (B^(k+k)).trace.re := by
  let d := m-(k+k)-1
  rw [tr_sq B hB k, Complex.ofReal_re]
  refine (Complex.re_le_norm _).trans ((tr_bound _ _).trans ?_)
  rw [show m-1 = d + (k+k) by unfold d; omega, pow_add B d,
      show m-(k+k) = d+1 by unfold d; omega, pow_succ', mul_assoc D]
  have hd := (norm_pow_le' B (show 0 < d by unfold d; omega)).trans
    (pow_le_pow_left₀ (norm_nonneg _) h d)
  have hD := (norm_nonneg _).trans h
  exact mul_le_mul h' ((norm_mul_le ..).trans (mul_le_mul hd (by
    rw [pow_add, sq]; exact norm_mul_le ..) (norm_nonneg _) (by positivity)))
      (norm_nonneg _) ((norm_nonneg _).trans h)
end Matrix

noncomputable abbrev prob (L : ℕ) (β : ℝ≥0) (A : Shape) : ℝ≥0∞ :=
  ((A.val.card : ℝ≥0∞) *
    percolationMeasure L β {ω | cluster ω 0 = (A.val : Set Site)}) / susceptibility L β

theorem prob_eval {L : ℕ} {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set Site → ℝ≥0∞) : volumeBiased L β F = ∑' A : Shape, prob L β A * F A.val := by
  classical
  unfold prob
  erw [tsum_subtype {A : Finset Site | A.Nonempty} (fun A => ((A.card : ℝ≥0∞) *
    percolationMeasure L β {ω | cluster ω 0 = (A : Set Site)}) / susceptibility L β * F A)]
  rw [volumeBiased_eq_tsum hb, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun A => ?_
  by_cases ha : A.Nonempty
  · simp [ha, Set.encard_coe_eq_coe_finsetCard, div_eq_mul_inv]; ac_rfl
  · obtain rfl := Finset.not_nonempty_iff_eq_empty.mp ha
    simp

noncomputable abbrev term (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (b : ℕ)
    (t : ℕ → ℝ≥0) (A C : Shape) (z : Site) : ℂ :=
  mFourier z θ * markedContactKernel L β (fun η E x y =>
    finLift (fun B => (normalizedVolume L β B : ℂ)^b) E * (t (pivotalDist η x y) : ℂ)) A.val (z +ᵥ C.val) /
    ((flowG L β ^ 2 * chiReal L β * A.val.card * C.val.card : ℝ) : ℂ)
noncomputable abbrev kernel (L : ℕ) (β : ℝ≥0) (a b : ℕ) (t : ℕ → ℝ≥0)
    (θ : UnitAddTorus (Fin 6)) (A C : Shape) :=
  (normalizedVolume L β A.val : ℂ)^a * ∑' z, term L β θ b t A C z
noncomputable abbrev energy (L : ℕ) (β : ℝ≥0) (H : Shape → Shape → ℂ) :=
  ∑' A, ∑' C, prob L β A * prob L β C * ‖H A C‖ₑ^2
private noncomputable def q (L : ℕ) (β : ℝ≥0) (a b : ℕ) (t : ℕ → ℝ≥0) (A C : Shape) (z : Site) :=
  (if 0 ∈ A.val then Auxiliary93.shapeProb L β ∅ A.val * volumeMark L β a A.val *
    Kpos L β b t A.val (z +ᵥ C.val) else 0) / C.val.card / ENNReal.ofReal ((flowG L β * chiReal L β)^2)
private theorem q_word {m : ℕ} [NeZero m] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (a b : Fin m → ℕ) (t : Fin m → ℕ → ℝ≥0)
    (A : Fin m → Shape) (d : Fin m → Site) :
    (∏ j, q L β (a j) (b j) (t j) (A j) (A (j+1)) (d j)) * ENNReal.ofReal ((flowG L β * chiReal L β)^(2*m)) =
      ∏ j, rootWeight (A j) 0 * (Auxiliary93.shapeProb L β ∅ (A j).val * volumeMark L β (a j) (A j).val *
          Kpos L β (b j) (t j) (A j).val (d j +ᵥ (A (j+1)).val)) := by
  classical
  let V j := Auxiliary93.shapeProb L β ∅ (A j).val * volumeMark L β (a j) (A j).val *
    Kpos L β (b j) (t j) (A j).val (d j +ᵥ (A (j+1)).val)
  let k := ENNReal.ofReal ((flowG L β * chiReal L β)^2)
  have hk : k ≠ 0 := (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (mul_pos (Auxiliary243.flowG_pos hL hb)
    (chiReal_pos (by simpa using hb))))).ne'
  have hroot j : rootWeight (A j) 0 * V j = (if 0 ∈ (A j).val then V j else 0) / (A j).val.card := by
    split_ifs with h <;> simp [rootWeight, h, div_eq_mul_inv, mul_comm]
  change _ = ∏ j, rootWeight (A j) 0 * V j
  rw [pow_mul, ENNReal.ofReal_pow (sq_nonneg _)]
  simp only [hroot, q, div_eq_mul_inv, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_univ, Fintype.card_fin]
  rw [show (∏ j, ((A (j+1)).val.card : ℝ≥0∞)⁻¹) = ∏ j, ((A j).val.card : ℝ≥0∞)⁻¹ from
    Equiv.prod_comp (Equiv.addRight (1 : Fin m)) (fun j => ((A j).val.card : ℝ≥0∞)⁻¹)]
  change (_ * _) * k⁻¹ ^ m * k ^ m = _
  rw [mul_assoc, ← mul_pow, ENNReal.inv_mul_cancel hk ENNReal.ofReal_ne_top, one_pow, mul_one]

private theorem q_finite {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (a b : ℕ) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) (A C : Shape) (z : Site) : q L β a b t A C z ≠ ⊤ := by
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hG := Auxiliary243.flowG_pos hL hb
  apply ENNReal.div_ne_top _ (ENNReal.ofReal_pos.mpr (sq_pos_of_pos (mul_pos hG hχ))).ne'
  apply ENNReal.div_ne_top _ (by exact_mod_cast C.property.card_pos.ne')
  split_ifs
  · exact ENNReal.mul_ne_top (ENNReal.mul_ne_top (measure_ne_top _ _) ENNReal.ofReal_ne_top)
      (Kpos_finite hL hb b t ht _ _).ne
  · exact ENNReal.zero_ne_top

private theorem coeff_term {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (a b : ℕ) (t : ℕ → ℝ≥0) (ht : ∀ n, t n ≤ 1) (A C : Shape) (z : Site) :
    ((q L β a b t A C z).toReal : ℂ) * mFourier z θ = ((prob L β A).toReal : ℂ) *
      (normalizedVolume L β A : ℂ)^a * term L β θ b t A C z := by
  have hz : 0 ≤ normalizedVolume L β A.val :=
    div_nonneg ENNReal.toReal_nonneg (div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
  simp only [term, Kpos_kernel hL hb b t ht, q, prob, Auxiliary93.rootProb_eq, ENNReal.toReal_div,
    ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_ofReal (sq_nonneg _)]
  split_ifs <;> simp only [ENNReal.toReal_mul, volumeMark, ENNReal.toReal_ofReal (pow_nonneg hz _),
    ENNReal.toReal_zero, mul_zero, zero_div, Complex.ofReal_zero, zero_mul]
  rw [← chiReal_coe L β]
  push_cast
  have hcA : (A.val.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr A.property.card_ne_zero
  have hcC : (C.val.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr C.property.card_ne_zero
  have hG : (flowG L β : ℂ) ≠ 0 := by exact_mod_cast (Auxiliary243.flowG_pos hL hb).ne'
  have hχ : (chiReal L β : ℂ) ≠ 0 := by exact_mod_cast (chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)).ne'
  field_simp

private noncomputable def mat (L : ℕ) (β : ℝ≥0) (a b : ℕ) (s : Finset Shape)
    (θ : UnitAddTorus (Fin 6)) : Matrix s s ℂ := Matrix.of fun A C =>
  (Real.sqrt (prob L β A.val).toReal : ℂ) * (Real.sqrt (prob L β C.val).toReal : ℂ) *
    kernel L β a b (fun _ => 1) θ A.val C.val

@[expose] def Bounds (L : ℕ) (β : ℝ≥0) (a b : ℕ) (D : ℝ) : Prop :=
  (∀ A C, Summable (term L β 0 b (fun _ => 1) A C)) ∧
  ∀ θ, energy L β (kernel L β a b (fun _ => 1) θ) ≤ ENNReal.ofReal (D^2)

private theorem mat_bound {L : ℕ} {β : ℝ≥0} {a b : ℕ} {D : ℝ} (hD : 0 ≤ D)
    (h : Bounds L β a b D) (s : Finset Shape) (θ : UnitAddTorus (Fin 6)) :
    ‖mat L β a b s θ‖ ≤ D := by
  apply le_of_sq_le_sq _ hD
  rw [hsSq, ← ENNReal.toReal_ofReal (sq_nonneg D)]
  let F (A C : Shape) := prob L β A * prob L β C * ‖kernel L β a b (fun _ => 1) θ A C‖ₑ^2
  have hf : ∑ A ∈ s, ∑ C ∈ s, F A C ≤ ENNReal.ofReal (D^2) :=
    (Finset.sum_le_sum fun A _ => sum_le_tsum (f := F A) s).trans
      ((sum_le_tsum s).trans (h.2 θ))
  refine le_trans (le_of_eq ?_) (ENNReal.toReal_mono ENNReal.ofReal_ne_top hf)
  have hn := ENNReal.sum_ne_top.mp (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hf)
  rw [ENNReal.toReal_sum hn, Finset.sum_subtype s (F := inferInstanceAs (Fintype ↥s)) (p := fun a => a ∈ s) (fun _ => Iff.rfl)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ENNReal.toReal_sum (ENNReal.sum_ne_top.mp (hn i i.property)),
      Finset.sum_subtype s (F := inferInstanceAs (Fintype ↥s)) (p := fun a => a ∈ s) (fun _ => Iff.rfl)]
  simp only [mat, Matrix.of_apply, norm_mul, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _),
    mul_pow, Real.sq_sqrt ENNReal.toReal_nonneg, F, ENNReal.toReal_mul, ENNReal.toReal_pow, toReal_eNorm]

private theorem Ksymm (L : ℕ) (β : ℝ≥0) (A C : Finset Site) :
    Kpos L β 0 (fun _ => 1) A C = Kpos L β 0 (fun _ => 1) C A := by
  unfold Kpos
  refine tsum_congr fun E => congrArg (_ * ·) ?_
  unfold J
  rw [sum_labels L A E C (fun x y => ∫⁻ ω, offTest (A ∪ C) E (fun _ => 1) x y ω ∂percolationMeasure L β),
      sum_labels L C E A (fun x y => ∫⁻ ω, offTest (C ∪ A) E (fun _ => 1) x y ω ∂percolationMeasure L β),
      Finset.sum_comm, Finset.union_comm A C]
  exact Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun y _ => by
    rw [mul_comm (ENNReal.ofReal (attachWeight L A y))]
    rfl

private theorem mat_hermitian {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (s : Finset Shape) (θ : UnitAddTorus (Fin 6)) :
    (mat L β 0 0 s θ).IsHermitian := by
  have hk (A C : Shape) (z : Site) :
      Kpos L β 0 (fun _ => 1) A.val (-z +ᵥ C.val) = Kpos L β 0 (fun _ => 1) C.val (z +ᵥ A.val) := by
    rw [Ksymm, ← Kpos_shift _ _ _ _ _ _ z, image_eq_vadd, image_eq_vadd, vadd_neg_vadd]
  apply Matrix.ext
  intro A C
  simp only [mat, Matrix.conjTranspose_apply, Matrix.of_apply, ← starRingEnd_apply,
    map_mul, Complex.conj_ofReal, kernel, pow_zero, one_mul, Complex.conj_tsum]
  rw [mul_comm (Real.sqrt (prob L β C.val).toReal : ℂ)]
  congr 1
  rw [← (Equiv.neg Site).tsum_eq]
  refine tsum_congr fun z => ?_
  simp only [Equiv.neg_apply, term, Kpos_kernel hL hb _ _ (fun _ => le_rfl), hk,
    mFourier_neg, map_div₀, map_mul, Complex.conj_ofReal, starRingEnd_self_apply]
  rw [mul_right_comm _ (C.val.val.card : ℝ)]

private noncomputable def closedWeight {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (a b : Fin m → ℕ) (A : Fin m → Shape) :=
  ∑' d : Fin m → Site, if ∑ j, d j = 0 then
    ∏ j, q L β (a j) (b j) (fun _ => 1) (A j) (A (j+1)) (d j) else 0

private noncomputable def finiteWord {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (a b : Fin m → ℕ) (s : Finset Shape) (θ : UnitAddTorus (Fin 6)) :=
  ∑ u : Fin m → s, ∏ j, mat L β (a j) (b j) s θ (u j) (u (j+1))

private theorem finite_trace {m : ℕ} [NeZero m] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (a b : Fin m → ℕ) (s : Finset Shape)
    {D : ℝ} (h : ∀ j, Bounds L β (a j) (b j) D) :
    let R := ∑ u : Fin m → s, closedWeight L β a b (fun j => (u j).val)
    R < ⊤ ∧ Integrable (fun θ => (finiteWord L β a b s θ).re) ∧ R.toReal = ∫ θ, (finiteWord L β a b s θ).re := by
  intro R
  let c (u : Fin m → s) (j : Fin m) (z : Site) :=
    (q L β (a j) (b j) (fun _ => 1) (u j).val (u (j+1)).val z).toNNReal
  have hc θ u j z : (c u j z : ℂ) * mFourier z θ =
      ((prob L β (u j).val).toReal : ℂ) * (normalizedVolume L β (u j).val.val : ℂ)^a j *
        term L β θ (b j) (fun _ => 1) (u j).val (u (j+1)).val z :=
    coeff_term hL hb θ _ _ _ (fun _ => le_rfl) _ _ _
  have hs u j : Summable (c u j) := by
    have hv := ((h j).1 (u j).val (u (j+1)).val).mul_left
      (((prob L β (u j).val).toReal : ℂ) * (normalizedVolume L β (u j).val.val : ℂ)^a j)
    simp_rw [← hc 0 u j] at hv
    exact NNReal.summable_coe.mp (Complex.summable_ofReal.mp (by simpa [mFourier] using hv))
  have hword θ : (∑' u, ∏ j, ∑' z, (c u j z : ℂ) * mFourier z θ) = finiteWord L β a b s θ := by
    rw [tsum_fintype]
    refine Finset.sum_congr rfl fun u _ => ?_
    let p (j : Fin m) : ℂ := Real.sqrt (prob L β (u j).val).toReal
    have hshift : ∏ j, p (j+1) = ∏ j, p j := Equiv.prod_comp (Equiv.addRight 1) p
    have hp j : p j ^ 2 = ((prob L β (u j).val).toReal : ℂ) := by
      rw [show p j = _ from rfl, ← Complex.ofReal_pow, Real.sq_sqrt ENNReal.toReal_nonneg]
    simp only [hc, tsum_mul_left, mat, Matrix.of_apply, kernel, Finset.prod_mul_distrib]
    rw [show (∏ j, (Real.sqrt (prob L β (u (j+1)).val).toReal : ℂ)) = ∏ j, p j from hshift]
    simp only [← hp, Finset.prod_mul_distrib, sq, p, mul_assoc]
  obtain ⟨hfin,hreal⟩ := closed_fourier c hs ((hasSum_fintype _).summable)
  have hco (u : Fin m → s) j z : (c u j z : ℝ≥0∞) =
      q L β (a j) (b j) (fun _ => 1) (u j).val (u (j+1)).val z :=
    ENNReal.coe_toNNReal (q_finite hL hb _ _ _ (fun _ => le_rfl) _ _ _)
  simp only [tsum_prod', hco, tsum_fintype (β := Fin m → s) (α := ℝ≥0∞), hword] at hfin hreal
  have hc' : Continuous (finiteWord L β a b s) := by
    rw [← funext hword]
    simp only [tsum_fintype]
    exact continuous_finsetSum _ fun u _ => continuous_finsetProd _ fun j _ =>
      continuous_tsum (fun z => continuous_const.mul (mFourier z).continuous)
        (NNReal.summable_coe.mpr (hs u j)) (fun z θ => by simp)
  have hi : Integrable (finiteWord L β a b s) := hc'.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  exact ⟨hfin, hi.re, (congrArg Complex.re hreal).trans (integral_re hi).symm⟩

@[expose] def spike {m : ℕ} (l : Fin m) (a : ℕ) (j : Fin m) := if j = l then a else 0

private theorem finite_bound {m k : ℕ} [NeZero m] [NeZero (k+k)] (hm : k+k+2 ≤ m)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (l : Fin m) {a b : ℕ} {D : ℝ} (hD : 0 ≤ D) (h0 : Bounds L β 0 0 D)
    (h : Bounds L β a b D) (s : Finset Shape) :
    (∑ u : Fin m → s, closedWeight L β (spike l a) (spike l b) (fun j => (u j).val)) ≤
      ENNReal.ofReal (D^(m-(k+k))) *
        ∑ u : Fin (k+k) → s, closedWeight L β 0 0 (fun j => (u j).val) := by
  obtain ⟨hf, hi, he⟩ := finite_trace hL hb (spike l a) (spike l b) s (D := D)
    (fun j => by by_cases hj : j = l <;> simp [spike, hj, h0, h])
  obtain ⟨hf', hi', he'⟩ := finite_trace (m := k+k) hL hb 0 0 s (fun _ => h0)
  rw [← ENNReal.toReal_le_toReal hf.ne (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hf'.ne),
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hD _), he, he', ← integral_const_mul]
  apply integral_mono hi (hi'.const_mul _)
  intro θ
  let B := mat L β 0 0 s θ
  let H := mat L β a b s θ
  have hsp j : mat L β (spike l a j) (spike l b j) s θ = if j = l then H else B := by
    unfold spike; split <;> rfl
  have hbase : finiteWord (m := k+k) L β 0 0 s θ = (B^(k+k)).trace := by
    have hh := cycle B B (0 : Fin (k+k))
    simp only [ite_self, ← pow_succ', Nat.sub_add_cancel (NeZero.pos (k+k))] at hh
    exact hh
  dsimp only
  rw [hbase, finiteWord]
  simp_rw [hsp, cycle]
  exact trace_bound B H (mat_hermitian hL hb s θ) (mat_bound hD h0 s θ) (mat_bound hD h s θ) hm

private theorem extend_bound {X : Type} {m n : ℕ} (f : (Fin m → X) → ℝ≥0∞)
    (g : (Fin n → X) → ℝ≥0∞) (C : ℝ≥0∞)
    (h : ∀ s : Finset X, (∑ u : Fin m → s, f (fun i => (u i).val)) ≤
      C * ∑ v : Fin n → s, g (fun i => (v i).val)) :
    ∑' u, f u ≤ C * ∑' v, g v := by
  rw [tsum_eq_iSup_sum]
  refine iSup_le fun t => ?_
  let s := t.biUnion fun u => Finset.univ.image u
  let i (u : ↥t) (j : Fin m) : ↥s := ⟨u.val j,
    Finset.mem_biUnion.mpr ⟨u.val,u.property,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩⟩
  have hi : Function.Injective i := fun u v huv =>
    Subtype.ext (funext fun j => congrArg Subtype.val (congrFun huv j))
  have hj : Function.Injective (fun v : Fin n → s => fun j => (v j).val) :=
    fun _ _ he => funext fun j => Subtype.ext (congrFun he j)
  have hleft := tsum_comp_le_tsum_of_injective hi (fun u : Fin m → s => f (fun j => (u j).val))
  have hright := tsum_comp_le_tsum_of_injective hj g
  simp only [tsum_fintype] at hleft hright
  rw [← Finset.sum_attach]
  exact hleft.trans ((h s).trans (mul_le_mul_right hright C))

noncomputable abbrev units (L : ℕ) (β : ℝ≥0) (m : ℕ) :=
  ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) (fun _ => 0))

noncomputable abbrev mass {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (f : Fin (2*m) → Finset Site → ℝ≥0∞) :=
  raw L β (fun _ => 0) f (fun _ _ => 1) / units L β m

noncomputable abbrev vol {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (a b : Fin m → ℕ) :=
  mass L β (fun i => volumeMark L β (degrees a b i))

private theorem formula {m : ℕ} [NeZero m] {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (a b : Fin m → ℕ) :
    vol L β a b = (∑' A, closedWeight L β a b A) /
        ENNReal.ofReal (chiReal L β * flowLambda L β * zetaReal L β ^ (-(2:ℤ))) := by
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hG := Auxiliary243.flowG_pos hL hb
  let r := (flowG L β * chiReal L β)^(2*m)
  have hr : 0 < r := by unfold r; positivity
  have hrw : raw L β (fun _ => 0) (fun i => volumeMark L β (degrees a b i)) (fun _ _ => 1) =
      (∑' A, closedWeight L β a b A) * ENNReal.ofReal r := by
    rw [raw_volume_formula]
    simp only [closedWeight, ← ENNReal.tsum_mul_right, ite_mul, zero_mul, r, q_word hL hb]
  have hu : units L β m = ENNReal.ofReal r *
      ENNReal.ofReal (chiReal L β * flowLambda L β * zetaReal L β ^ (-(2:ℤ))) := by
    rw [← ENNReal.ofReal_mul hr.le]
    simp only [units, exposureUnit, ContactGraph.cycle, ite_true, cycleUnitU, r,
      Finset.sum_const_zero, Nat.cast_zero, zero_sub]
    congr 1
    ring
  rw [vol, mass, hrw, hu, mul_comm (ENNReal.ofReal r), ENNReal.mul_div_mul_right _ _ (ENNReal.ofReal_pos.mpr hr).ne'
    ENNReal.ofReal_ne_top]

theorem high_moment {m k : ℕ} [NeZero m] [NeZero (k+k)] (hm : k+k+2 ≤ m)
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hb : (β : ℝ≥0∞) < criticalIntensity L)
    (l : Fin m) {a b : ℕ} {D : ℝ} (hD : 0 ≤ D) (h0 : Bounds L β 0 0 D)
    (h : Bounds L β a b D) :
    vol L β (spike l a) (spike l b) ≤ ENNReal.ofReal (D^(m-(k+k))) *
      vol (m := k+k) L β 0 0 := by
  rw [formula hL hb, formula hL hb, ← mul_div_assoc]
  exact ENNReal.div_le_div_right (extend_bound _ _ _ (finite_bound hm hL hb l hD h0 h)) _

private theorem count_vertices {n : ℕ} (a : Fin n → ℕ) (A : Fin n → Finset Site) :
    (∑' v : (i : Fin n) → Fin (a i) → Site,
      ∏ i, ∏ s, if v i s ∈ A i then (1 : ℝ≥0∞) else 0) =
      ∏ i, ((A i).card : ℝ≥0∞) ^ a i := by
  rw [prod_tsum_weights (fun i (v : Fin (a i) → Site) => ∏ s, if v s ∈ A i then (1 : ℝ≥0∞) else 0)]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [prod_tsum_weights (fun (_ : Fin (a i)) (x : Site) => if x ∈ A i then (1 : ℝ≥0∞) else 0)]
  rw [tsum_eq_sum (s := A i) (fun x hx => ite_eq_right hx)]
  simp

private theorem label_integrand (L : ℕ) (g : ContactGraph) (a : Fin g.n → ℕ)
    (A : Fin g.n → Finset Site) (F : (Fin g.n → Finset Site) → (Fin g.m → EdgeLabels) → ℝ≥0∞)
    (η : Fin g.n → Config) :
    labelledWeight L g a (fun _ B ℓ _ => F B ℓ) η A =
      ∑' ℓ, (∏ e, edgeWeight L (A (g.ends e).1) (A (g.ends e).2) (ℓ e)) *
        (∏ i, ((A i).card : ℝ≥0∞)^a i) * F A ℓ := by
  unfold labelledWeight
  simp only [ENNReal.tsum_mul_right, ENNReal.tsum_mul_left, count_vertices, edgeWeight]

private theorem clustersOff_empty (ω : Config) : clustersOff ∅ ω = clusters ω := by
  have h : closeAt ∅ ω = ω := by funext e; simp [closeAt]
  ext C
  simp [clustersOff, clusters, h, eq_comm]

noncomputable abbrev total {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (a : Fin (2*m) → ℕ) (F : Tuple m → ℝ≥0∞) :=
  exposureSum L β (ContactGraph.cycle m) (even 0)
    (fun ω A => ∀ i, rowLaw A i (ω (some i)))
    (fun ω A i => effective A i (ω (some i))) a (fun _ A _ _ => F A)

theorem ie_eq {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (a : Fin (2*m) → ℕ) (F : Tuple m → ℝ≥0∞) :
    exposureIe L β (ContactGraph.cycle m) (even 0) a (fun _ A _ _ => F A) =
    (total L β a F).toReal / exposureUnit L β (ContactGraph.cycle m) a := by
  
  have hl (ω : Option (Fin (2*m)) → Config) (A : Tuple m) :
      ((∀ i, (ContactGraph.cycle m).odd i = false → (A i : Set Site) ∈ clusters (ω (some i))) ∧
        ∀ i, (ContactGraph.cycle m).odd i = true → (A i : Set Site) ∈ clustersOff ((ContactGraph.cycle m).evenNeighbourUnion A i) (ω (some i))) =
      (∀ i, rowLaw A i (ω (some i))) := by
    apply propext
    grind [rowLaw]
  unfold exposureIe total
  erw [funext (fun ω => funext (hl ω))]
  rfl

theorem total_prod {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (a : Fin (2*m) → ℕ)
    (f : Fin (2*m) → Finset Site → ℝ≥0∞) :
    total L β a (fun A => ∏ i, f i (A i)) = raw L β a f (fun _ _ => 1) := by
  simp only [raw, rowTest, ENNReal.coe_one, ite_self, mul_one]

private theorem measurable_law {m : ℕ} (A : Tuple m) :
    MeasurableSet {ω : Option (Fin (2*m)) → Config | ∀ i, rowLaw A i (ω (some i))} := by
  rw [Set.ofPred_forall]
  apply MeasurableSet.iInter
  intro i
  have hi : MeasurableSet {ω : Config | rowLaw A i ω} := by
    unfold rowLaw
    split_ifs
    · exact Auxiliary45.measurableSet_mem_clustersOff _ _
    · simpa only [clustersOff_empty] using Auxiliary45.measurableSet_mem_clustersOff ∅ (A i)
  exact hi.preimage (measurable_pi_apply (some i))

noncomputable abbrev marks {m : ℕ} (L : ℕ) (β : ℝ≥0) (a : Fin (2*m) → ℕ) (A : Tuple m) :=
  ∏ i, volumeMark L β (a i) (A i)

theorem denom_pos {m : ℕ} {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (hx : 0 < flowLambda L β) (a : Fin (2*m) → ℕ) :
    0 < exposureUnit L β (ContactGraph.cycle m) a := by
  have hχ := chiReal_pos (L := L) (β := (β : ℝ)) (by simpa using hb)
  have hG := Auxiliary243.flowG_pos hL hb
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  change 0 < cycleUnitU L β (2*m) * zetaReal L β ^ _
  unfold cycleUnitU
  positivity

private theorem norm_marks {m : ℕ} {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin (2*m) → ℕ) (A : Tuple m) :
    (∏ i, ((A i).card : ℝ≥0∞)^a i) / ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) a) =
      marks L β a A / units L β m := by
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal (by simpa using hb))
  let k := ENNReal.ofReal (zetaReal L β) ^ ∑ i, a i
  have hk : k ≠ 0 := pow_ne_zero _ (ENNReal.ofReal_pos.mpr hζ).ne'
  have hk' : k ≠ ⊤ := ENNReal.pow_ne_top ENNReal.ofReal_ne_top
  have hv : ∏ i, ((A i).card : ℝ≥0∞)^a i = marks L β a A * k := by
    simp only [marks, k, ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [volumeMark, ← ENNReal.ofReal_pow hζ.le, ← ENNReal.ofReal_mul' (pow_nonneg hζ.le _), ← mul_pow]
    simp [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, div_mul_cancel₀ _ hζ.ne',
      ENNReal.ofReal_pow]
  have hu : ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) a) = units L β m * k := by
    unfold units k
    rw [← ENNReal.ofReal_pow hζ.le, ← ENNReal.ofReal_mul' (pow_nonneg hζ.le _)]
    simp only [exposureUnit, Finset.sum_const_zero, Nat.cast_zero, zero_sub, zpow_sub₀ hζ.ne', zpow_natCast,
      zpow_neg, div_eq_mul_inv]
    rw [mul_right_comm, mul_assoc]
    rfl
  rw [hv, hu, ENNReal.mul_div_mul_right _ _ hk hk']

private noncomputable def tupleWeight {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (A : Tuple m) :=
  ∫⁻ ω : Option (Fin (2*m)) → Config,
    if (∀ i, rowLaw A i (ω (some i))) ∧ 0 ∈ A (even 0) then
      (∑' ℓ : Labels m, ∏ e, edgeWeight L (A e) (A (finRotate (2*m) e)) (ℓ e)) /
        (A (even 0)).card else 0 ∂Measure.pi fun _ => percolationMeasure L β

private theorem total_atomic {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (a : Fin (2*m) → ℕ) (F : Tuple m → ℝ≥0∞) :
    total L β a F = ∑' A : Tuple m, tupleWeight L β A * (∏ i, ((A i).card : ℝ≥0∞)^a i) * F A := by
  classical
  let V (A : Tuple m) (ω : Option (Fin (2*m)) → Config) :=
    if (∀ i, rowLaw A i (ω (some i))) ∧ 0 ∈ A (even 0) then
      (∑' ℓ : Labels m, ∏ e, edgeWeight L (A e) (A (finRotate (2*m) e)) (ℓ e)) /
        (A (even 0)).card else 0
  have hm A : Measurable (V A) := by
    apply Measurable.ite _ measurable_const measurable_const
    exact (measurable_law A).inter (MeasurableSet.const _)
  let cardProd (A : Tuple m) := ∏ i, ((A i).card : ℝ≥0∞)^a i
  unfold total exposureSum
  calc
    _ = ∫⁻ ω, ∑' A, V A ω * cardProd A * F A ∂Measure.pi fun _ => percolationMeasure L β := by
      refine lintegral_congr fun ω => tsum_congr fun A => ?_
      have hh := label_integrand L (ContactGraph.cycle m) a A
        (fun B _ => F B) (fun i => effective A i (ω (some i)))
      simp only [V, cardProd, ContactGraph.cycle, div_eq_mul_inv] at hh ⊢
      split_ifs
      · rw [hh, ENNReal.tsum_mul_right, ENNReal.tsum_mul_right]
        ac_rfl
      · simp
    _ = _ := by
      rw [lintegral_tsum (fun A => (((hm A).mul_const _).mul_const _).aemeasurable)]
      exact tsum_congr fun A => by
        rw [lintegral_mul_const _ ((hm A).mul_const _), lintegral_mul_const _ (hm A)]
        rfl

noncomputable abbrev normalizedMass {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (F : Tuple m → ℝ≥0∞) := total L β (fun _ => 0) F / units L β m

theorem normalized_prod {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (f : Fin (2*m) → Finset Site → ℝ≥0∞) :
    normalizedMass L β (fun A => ∏ i, f i (A i)) = mass L β f := by
  rw [normalizedMass, total_prod]

theorem normalized_marks {m : ℕ} [NeZero m] {L : ℕ} {β : ℝ≥0}
    (hb : (β : ℝ≥0∞) < criticalIntensity L) (a : Fin (2*m) → ℕ) (F : Tuple m → ℝ≥0∞) :
    total L β a F / ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) a) =
      normalizedMass L β (fun A => marks L β a A * F A) := by
  rw [normalizedMass, total_atomic, total_atomic]
  simp only [div_eq_mul_inv, ← ENNReal.tsum_mul_right, pow_zero, Finset.prod_const, one_pow, mul_one]
  refine tsum_congr fun A => ?_
  have h := norm_marks hb a A
  simp only [div_eq_mul_inv] at h
  calc
    _ = tupleWeight L β A * ((∏ i, ((A i).card : ℝ≥0∞)^a i) *
        (ENNReal.ofReal (exposureUnit L β (ContactGraph.cycle m) a))⁻¹) * F A := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

theorem normalized_le {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0)
    (F : Tuple m → ℝ≥0∞) (c d : ℝ≥0∞) (V W : Fin (2*m) → Tuple m → ℝ≥0∞)
    (h : ∀ A, F A ≤ c * (∑ i, V i A) + d * ∑ i, W i A) :
    normalizedMass L β F ≤
      c * (∑ i, normalizedMass L β (V i)) + d * ∑ i, normalizedMass L β (W i) := by
  let w (A : Tuple m) := tupleWeight L β A * (units L β m)⁻¹
  have he (G : Tuple m → ℝ≥0∞) : normalizedMass L β G = ∑' A, w A * G A := by
    simp only [normalizedMass, total_atomic, pow_zero, Finset.prod_const, one_pow, mul_one,
      div_eq_mul_inv, ← ENNReal.tsum_mul_right, w]
    exact tsum_congr fun A => mul_right_comm ..
  simp only [he]
  refine (tsum_le_tsum fun A => mul_le_mul_right (h A) (w A)).trans_eq ?_
  simp only [mul_add, ← mul_left_comm c, ← mul_left_comm d, Finset.mul_sum,
    ENNReal.tsum_mul_left, tsum_add, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]

theorem site_parity {m : ℕ} (i : Fin (2*m)) : i = even (half i) ∨ i = odd (half i) := by
  rcases Nat.mod_two_eq_zero_or_one i.val with h | h
  · left
    apply Fin.ext
    dsimp [even, half]
    omega
  · right
    apply Fin.ext
    dsimp [odd, half]
    omega

theorem split_test {m : ℕ} (j : Fin m) (i : Fin (2*m)) :
    ((if (ContactGraph.cycle m).odd i then False else half i = j) ↔ i = even j) ∧
      ((if (ContactGraph.cycle m).odd i then half i = j else False) ↔ i = odd j) := by
  have ho : (ContactGraph.cycle m).odd i = true ↔ i.val % 2 = 1 := by
    simp [ContactGraph.cycle]
  have hleft : i = even j ↔ i.val = 2 * j.val := Fin.ext_iff
  have hright : i = odd j ↔ i.val = 2 * j.val + 1 := Fin.ext_iff
  have hhalf : half i = j ↔ i.val / 2 = j.val := Fin.ext_iff
  rw [hleft, hright, hhalf]
  split_ifs with h <;> simp_all <;> omega

theorem marked_site {m : ℕ} [NeZero m] (L : ℕ) (β : ℝ≥0) (q : ℕ) (j : Fin m) :
    vol L β (spike j q) 0 =
      normalizedMass L β (fun A => volumeMark L β q (A (even j))) ∧
    vol L β 0 (spike j q) =
      normalizedMass L β (fun A => volumeMark L β q (A (odd j))) := by
  have he : degrees (spike j q) 0 = spike (even j) q := by
    funext i
    have h := (split_test j i).1
    unfold degrees
    split_ifs at h ⊢ with hi <;> simp_all [spike]
  have ho : degrees 0 (spike j q) = spike (odd j) q := by
    funext i
    have h := (split_test j i).2
    unfold degrees
    split_ifs at h ⊢ with hi <;> simp_all [spike]
  have hs (i : Fin (2*m)) :
      mass L β (fun k => volumeMark L β (spike i q k)) =
        normalizedMass L β (fun A => volumeMark L β q (A i)) := by
    rw [← normalized_prod]
    congr 1
    funext A
    have hh (k : Fin (2*m)) : volumeMark L β (spike i q k) (A k) =
        if k = i then volumeMark L β q (A k) else 1 := by
      by_cases h : k = i
      · simp [spike, h]
      · simp [spike, h, volumeMark]
    simp_rw [hh, Fintype.prod_ite_eq']
  exact ⟨by simpa only [vol, he] using hs (even j), by simpa only [vol, ho] using hs (odd j)⟩

theorem capped_product {ι : Type*} [Fintype ι] [Nonempty ι]
    (a : ι → ℕ) (hn : ∑ i, a i ≤ 4) (z : ι → ℝ) (hz : ∀ i, 0 ≤ z i)
    {x ν : ℝ} (hx : 0 < x) (hx₁ : x ≤ 1) (hν : 0 ≤ ν) (Q : ℕ)
    (F : ℝ≥0∞) (v : ι → ℝ≥0∞) (hF : F ≤ 1) (hv : F ≤ ∑ i, v i) :
    (∏ i, ENNReal.ofReal (z i ^ a i)) * F ≤
      ENNReal.ofReal (x ^ (-4 * ν)) * (∑ i, v i) +
      ENNReal.ofReal (x ^ (ν * Q)) * ∑ i, ENNReal.ofReal (z i ^ (Q+4)) := by
  classical
  have hcap : 1 ≤ x ^ (-ν) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hx hx₁ (neg_nonpos.mpr hν)
  have hp (b : ℝ) (hb : 1 ≤ b) (hle : ∀ i, z i ≤ b) :
      (∏ i, ENNReal.ofReal (z i ^ a i)) ≤ ENNReal.ofReal (b^4) := by
    calc
      _ ≤ ∏ i, ENNReal.ofReal b ^ a i :=
        Finset.prod_le_prod fun i _ => by
          rw [← ENNReal.ofReal_pow (zero_le_one.trans hb)]
          exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (hz i) (hle i) _)
      _ = ENNReal.ofReal (b ^ (∑ i, a i)) := by
        rw [Finset.prod_pow_eq_pow_sum, ENNReal.ofReal_pow (zero_le_one.trans hb)]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (pow_le_pow_right₀ hb hn)
  by_cases hc : ∀ i, z i ≤ x ^ (-ν)
  · apply le_self_add.trans' ?_
    refine mul_le_mul' ((hp _ hcap hc).trans_eq ?_) hv
    rw [← Real.rpow_mul_natCast hx.le]
    congr 2
    ring
  · push Not at hc
    obtain ⟨i, hi⟩ := hc
    obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ z Finset.univ_nonempty
    have hjcap := hi.trans_le (hj i (Finset.mem_univ _))
    have hfactor : 1 ≤ x ^ (ν * Q) * z j ^ Q := by
      rw [Real.rpow_mul_natCast hx.le, ← mul_pow]
      apply one_le_pow₀
      rw [← inv_le_iff_one_le_mul₀' (Real.rpow_pos_of_pos hx _), ← Real.rpow_neg hx.le]
      exact hjcap.le
    apply le_add_left
    calc
      _ ≤ ENNReal.ofReal (z j ^ 4) := by
        simpa only [mul_one] using mul_le_mul' (hp _ (hcap.trans hjcap.le) (fun i => hj i (Finset.mem_univ _))) hF
      _ ≤ ENNReal.ofReal (x ^ (ν * Q)) * ENNReal.ofReal (z j ^ (Q+4)) := by
        rw [← ENNReal.ofReal_mul (Real.rpow_nonneg hx.le _), pow_add, ← mul_assoc]
        exact ENNReal.ofReal_le_ofReal (le_mul_of_one_le_left (by positivity) hfactor)
      _ ≤ _ := mul_le_mul_right (Finset.single_le_sum (f := fun i => ENNReal.ofReal (z i ^ (Q+4)))
        (fun _ _ => zero_le) (Finset.mem_univ j)) _

end Auxiliary1034
end Z6
