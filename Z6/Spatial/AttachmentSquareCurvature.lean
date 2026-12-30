module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Spatial.AttachmentSquareCurvatureAux
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Proofs.SeparatedTripleContactInitialValue
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.FourierMarkNorm

/-! # Curvature of the attachment square -/

public section

open MeasureTheory UnitAddTorus Filter
open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

open Auxiliary105

private theorem axis_phase {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    (w : ℝ) (z : Site) :
    mFourier z (axisFrequency L β w) =
      Complex.exp ((w * ((z 0 : ℝ) / corrLength L β) : ℝ) * Complex.I) := by
  classical
  simp only [mFourier, ContinuousMap.coe_mk, axisFrequency]
  rw [Finset.prod_eq_single (0 : Fin 6)]
  · simp only [Pi.single_eq_same, fourier_coe_apply, Complex.ofReal_one, div_one,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
    congr 1
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hξ' : (corrLength L β : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
    field_simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem cosine_transform {ι : Type*} {L : ℕ} {β : ℝ≥0}
    (hξ : 0 < corrLength L β) (z : ι → Site) (q : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : Summable q) (w : ℝ) :
    (∑' i, (q i : ℂ) • mFourier (z i) (axisFrequency L β w)).re =
      ∑' i, q i * Real.cos (w * ((z i 0 : ℝ) / corrLength L β)) := by
  have hn : Summable fun i => ‖(q i : ℂ) • mFourier (z i) (axisFrequency L β w)‖ := by
    refine hs.of_nonneg_of_le (fun _ => norm_nonneg _) fun i => ?_
    rw [smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg (hq i)]
    exact mul_le_of_le_one_right (hq i) (Auxiliary23.norm_mFourier_apply_le _ _)
  rw [Complex.re_tsum hn.of_norm]
  refine tsum_congr fun i => ?_
  rw [axis_phase hξ, smul_eq_mul, Complex.mul_re, Complex.exp_re]
  simp

private theorem cosine_second_derivative {ι : Type*} (q a : ι → ℝ)
    (hq : ∀ i, 0 ≤ q i) (hs : Summable q)
    (hm : Summable fun i => q i * a i ^ 2) :
    let f := fun w : ℝ => ∑' i, q i * Real.cos (w * a i)
    HasDerivAt (deriv f) (-(∑' i, q i * a i ^ 2)) 0 := by
  let f (w : ℝ) := ∑' i, q i * Real.cos (w * a i)
  let g (w : ℝ) := ∑' i, -q i * a i * Real.sin (w * a i)
  have hb : Summable (fun i => q i * |a i|) := by
    apply (hs.add hm).of_nonneg_of_le (fun i => mul_nonneg (hq i) (abs_nonneg _))
    intro i
    have hi : |a i| ≤ 1 + a i ^ 2 := by
      nlinarith only [sq_nonneg (|a i| - 1), sq_abs (a i)]
    simpa only [mul_add, mul_one] using mul_le_mul_of_nonneg_left hi (hq i)
  have hd (w : ℝ) : HasDerivAt f (g w) w := by
    refine hasDerivAt_tsum (y₀ := (0 : ℝ)) hb
      (g := fun i w => q i * Real.cos (w * a i))
      (g' := fun i w => -q i * a i * Real.sin (w * a i)) ?_ ?_ ?_ w
    · intro i y
      convert ((Real.hasDerivAt_cos (y * a i)).comp y ((hasDerivAt_id y).mul_const (a i))).const_mul
        (q i) using 1
      all_goals simp [mul_assoc, mul_comm]
    · intro i y
      simp only [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (hq i)]
      exact mul_le_of_le_one_right (mul_nonneg (hq i) (abs_nonneg _)) (Real.abs_sin_le_one _)
    · simpa using hs
  have hdd : HasDerivAt g (∑' i, -(q i * a i ^ 2)) 0 := by
    have h := hasDerivAt_tsum (y₀ := (0 : ℝ)) hm
      (g := fun i w => -q i * a i * Real.sin (w * a i))
      (g' := fun i y => -(q i * a i ^ 2) * Real.cos (y * a i)) ?_ ?_ ?_ 0
    · simpa only [zero_mul, Real.cos_zero, mul_one, g] using h
    · intro i y
      convert ((Real.hasDerivAt_sin (y * a i)).comp y ((hasDerivAt_id y).mul_const (a i))).const_mul
        (-q i * a i) using 1
      all_goals simp [mul_assoc, mul_comm, mul_left_comm, pow_two]
    · intro i y
      rw [Real.norm_eq_abs, abs_mul, abs_neg, abs_of_nonneg (mul_nonneg (hq i) (sq_nonneg _))]
      exact mul_le_of_le_one_right (mul_nonneg (hq i) (sq_nonneg _)) (Real.abs_cos_le_one _)
    · simp
  have he : deriv f = g := funext fun w => (hd w).deriv
  change HasDerivAt (deriv f) _ 0
  rw [he, ← tsum_neg]
  exact hdd

private noncomputable def rowDisplacementMoment (L : ℕ) (β : ℝ≥0)
    (A : Finset Site) : ℝ≥0∞ :=
  ∑' p : Site × Site, Auxiliary103.radial 2 (p.1 - p.2) *
    (attachMeasure L β A p.1 * attachMeasure L β A p.2)

private theorem secondMoment_lt_top {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site)
    (hrow : rowDisplacementMoment L β A < ⊤) :
    attachSecondMoment L β A < ⊤ := by
  classical
  let s := attachMeasure L β A
  by_cases hpos : ∃ y, s y ≠ 0
  · obtain ⟨y, hy⟩ := hpos
    have hprod : (∑' z, Auxiliary103.radial 2 (z - y) * s z) * s y < ⊤ := by
      apply lt_of_le_of_lt _ hrow
      unfold rowDisplacementMoment
      rw [← ENNReal.tsum_mul_right, tsum_prod', tsum_comm]
      refine le_trans ?_ (le_tsum _ y)
      apply le_of_eq
      refine tsum_congr fun z => ?_
      dsimp only [s]
      ac_rfl
    have ht : (∑' z, Auxiliary103.radial 2 (z - y) * s z) < ⊤ := by
      rcases ENNReal.mul_lt_top_iff.mp hprod with h | h | h
      · exact h.1
      · rw [h]; exact ENNReal.zero_lt_top
      · exact (hy h).elim
    let b := ‖latticeEuclid y - clusterCentre A‖ ^ 2
    have hmass : (∑' z, s z) < ⊤ := by
      change (∑' z, attachMeasure L β A z) < ⊤
      rw [tsum_attachMeasure]
      exact (Auxiliary49.attachMoment_one_le hL β A).trans_lt
        (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) (susceptibility_lt_top hβ))
    have hdist (z : Site) : ENNReal.ofReal (‖latticeEuclid z - clusterCentre A‖ ^ 2) ≤
        2 * (Auxiliary103.radial 2 (z - y) + ENNReal.ofReal b) := by
      have hcast : ENNReal.ofReal (2 * (‖latticeEuclid (z - y)‖ ^ 2 + b)) =
          2 * (Auxiliary103.radial 2 (z - y) + ENNReal.ofReal b) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_add (sq_nonneg _)
          (show 0 ≤ b from sq_nonneg _)]
        norm_num [Auxiliary103.radial]
      rw [← hcast]
      apply ENNReal.ofReal_le_ofReal
      have he : latticeEuclid z - clusterCentre A =
          latticeEuclid (z - y) - (clusterCentre A - latticeEuclid y) := by
        rw [lattice_sub]
        abel
      have h := sub_norm_sq_le (latticeEuclid (z - y)) (clusterCentre A - latticeEuclid y)
      simpa only [← he, norm_sub_rev (clusterCentre A) (latticeEuclid y)] using h
    unfold attachSecondMoment
    refine (tsum_le_tsum fun z => mul_le_mul_left (hdist z) (s z)).trans_lt ?_
    simp_rw [mul_assoc, add_mul, ENNReal.tsum_mul_left, tsum_add, ENNReal.tsum_mul_left]
    exact ENNReal.mul_lt_top (by norm_num : (2 : ℝ≥0∞) < ⊤)
      (ENNReal.add_lt_top.2 ⟨ht, ENNReal.mul_lt_top ENNReal.ofReal_lt_top hmass⟩)
  · push Not at hpos
    change (∑' z, ENNReal.ofReal (‖latticeEuclid z - clusterCentre A‖ ^ 2) * s z) < ⊤
    simp [hpos]

private theorem row_variance {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (A : Finset Site)
    (hrow : rowDisplacementMoment L β A < ⊤) :
    (rowDisplacementMoment L β A).toReal = 2 *
      ((attachMoment L β A 1).toReal * (attachSecondMoment L β A).toReal -
        ‖attachFirstMoment L β A‖ ^ 2) := by
  let s := attachMeasure L β A
  let q (z : Site) := (s z).toReal
  let x (z : Site) := latticeEuclid z - clusterCentre A
  let r (z : Site) := q z • x z
  let t (z : Site) := q z * ‖x z‖ ^ 2
  have hs (z : Site) : s z ≠ ⊤ := attachMeasure_ne_top hL hβ A z
  have hq : Summable q := ENNReal.summable_toReal (by
    rw [tsum_attachMeasure]
    exact ne_top_of_le_ne_top (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
      (susceptibility_lt_top hβ).ne) (Auxiliary49.attachMoment_one_le hL β A))
  have hS : (∑' z, q z) = (attachMoment L β A 1).toReal := by
    rw [← ENNReal.tsum_toReal_eq hs, tsum_attachMeasure]
  have hT (z : Site) : (ENNReal.ofReal (‖x z‖ ^ 2) * s z).toReal = t z := by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), mul_comm]
  have ht : Summable t := by
    have hf := ENNReal.summable_toReal (secondMoment_lt_top hL hβ A hrow).ne
    change Summable (fun z => (ENNReal.ofReal (‖x z‖ ^ 2) * s z).toReal) at hf
    simpa only [hT] using hf
  have htSum : (∑' z, t z) = (attachSecondMoment L β A).toReal := by
    simp_rw [← hT]
    exact (ENNReal.tsum_toReal_eq fun z => ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hs z)).symm
  have hr : Summable (fun z => ‖r z‖) := by
    refine (hq.add ht).of_nonneg_of_le (fun _ => norm_nonneg _) fun z => ?_
    rw [show ‖r z‖ = q z * ‖x z‖ by
      simp only [r, norm_smul, Real.norm_of_nonneg (show 0 ≤ q z from ENNReal.toReal_nonneg)]]
    have hz : ‖x z‖ ≤ 1 + ‖x z‖ ^ 2 := by nlinarith [sq_nonneg (‖x z‖ - 1)]
    simpa only [t, Pi.add_apply, mul_add, mul_one] using
      mul_le_mul_of_nonneg_left hz (show 0 ≤ q z from ENNReal.toReal_nonneg)
  let S := ∑' z, q z
  let T := ∑' z, t z
  let R := ∑' z, r z
  have hinner (z : Site) : Summable (fun y => inner ℝ (r z) (r y)) :=
    (innerSL ℝ (r z)).summable hr.of_norm
  have hinnerSum (z : Site) : (∑' y, inner ℝ (r z) (r y)) = inner ℝ R (r z) :=
    ((innerSL ℝ (r z)).map_tsum hr.of_norm).symm.trans (real_inner_comm R (r z))
  have hexpand (z y : Site) :
      (Auxiliary103.radial 2 (z - y) * (s z * s y)).toReal =
        t z * q y + q z * t y - 2 * inner ℝ (r z) (r y) := by
    have hd : latticeEuclid (z - y) = x z - x y := by rw [lattice_sub]; dsimp [x]; abel
    rw [Auxiliary103.radial, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), hd,
      norm_sub_sq_real, ENNReal.toReal_mul]
    simp only [r, t, q, real_inner_smul_left, real_inner_smul_right]
    ring
  have hpoint (z : Site) : (∑' y, Auxiliary103.radial 2 (z - y) * (s z * s y)).toReal =
      t z * S + q z * T - 2 * inner ℝ R (r z) := by
    have hn (y : Site) : Auxiliary103.radial 2 (z - y) * (s z * s y) ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.mul_ne_top (hs z) (hs y))
    rw [ENNReal.tsum_toReal_eq hn]
    simp only [hexpand]
    rw [Summable.tsum_sub ((hq.mul_left _).add (ht.mul_left _)) ((hinner z).mul_left _),
      Summable.tsum_add (hq.mul_left _) (ht.mul_left _), tsum_mul_left, tsum_mul_left,
      tsum_mul_left, hinnerSum]
  have hrow' : (∑' z : Site, ∑' y : Site, Auxiliary103.radial 2 (z - y) * (s z * s y)) < ⊤ := by
    simpa only [rowDisplacementMoment, tsum_prod'] using hrow
  have hz (z : Site) : (∑' y : Site, Auxiliary103.radial 2 (z - y) * (s z * s y)) ≠ ⊤ :=
    ne_top_of_le_ne_top hrow'.ne (le_tsum (fun u : Site => ∑' y : Site,
      Auxiliary103.radial 2 (u - y) * (s u * s y)) z)
  unfold rowDisplacementMoment
  rw [tsum_prod', ENNReal.tsum_toReal_eq hz]
  simp only [hpoint]
  have hR : Summable (fun z => inner ℝ R (r z)) := (innerSL ℝ R).summable hr.of_norm
  have hRS : (∑' z, inner ℝ R (r z)) = inner ℝ R R :=
    ((innerSL ℝ R).map_tsum hr.of_norm).symm
  rw [Summable.tsum_sub ((ht.mul_right S).add (hq.mul_right T)) (hR.mul_left 2),
    Summable.tsum_add (ht.mul_right S) (hq.mul_right T), tsum_mul_right, tsum_mul_right,
    tsum_mul_left, hRS]
  change T * S + S * T - 2 * inner ℝ R R = _
  rw [real_inner_self_eq_norm_sq, show S = _ from hS, show T = _ from htSum]
  change _ = 2 * (_ - ‖R‖ ^ 2)
  ring

private theorem square_moment_average {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    (∑' p, ‖latticeEuclid (displacement p)‖ ^ 2 * (displacementWeight L β p).toReal) =
      2 * clusterAverageReal L β (finLift fun A =>
        (attachMoment L β A 1).toReal * (attachSecondMoment L β A).toReal -
          ‖attachFirstMoment L β A‖ ^ 2) := by
  let F (C : Set Site) := finLift (rowDisplacementMoment L β) C / (C.encard : ℝ≥0∞)
  let f (p : Sample) := ENNReal.ofReal (‖latticeEuclid (displacement p)‖ ^ 2) *
    displacementWeight L β p
  have hf : (∑' p, f p) < ⊤ := square_radial_lt_top hL hβ
  have heq : (∑' p, f p) = ∫⁻ ω, F (cluster ω 0) ∂percolationMeasure L β := by
    rw [lintegral_comp_cluster_eq_tsum hβ F, tsum_prod']
    refine tsum_congr fun A => ?_
    simp only [F, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      rowDisplacementMoment, div_eq_mul_inv, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    refine tsum_congr fun p => ?_
    dsimp only [f, displacementWeight, displacement, bracketAtom, Auxiliary103.radial]
    rw [div_eq_mul_inv]
    ac_rfl
  have hm := aemeasurable_comp_cluster' hβ F
  have ha : ∀ᵐ ω ∂percolationMeasure L β, F (cluster ω 0) < ⊤ :=
    ae_lt_top' hm (heq ▸ hf.ne)
  have hreal (p : Sample) : (f p).toReal =
      ‖latticeEuclid (displacement p)‖ ^ 2 * (displacementWeight L β p).toReal := by
    dsimp only [f]
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
  simp_rw [← hreal]
  rw [← ENNReal.tsum_toReal_eq (fun p => ((le_tsum f p).trans_lt hf).ne),
    heq, ← integral_toReal hm ha, clusterAverageReal, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_encard_cluster_ne_top hβ, ha] with ω hfin hval
  have hA : (cluster ω 0).Finite := by
    apply Set.encard_ne_top_iff.mp
    intro H
    exact hfin (by rw [H]; rfl)
  rw [← hA.coe_toFinset] at hval ⊢
  simp only [F, finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe] at hval ⊢
  have hrow : rowDisplacementMoment L β hA.toFinset < ⊤ := by
    by_contra! htop
    have he : rowDisplacementMoment L β hA.toFinset = ⊤ := top_unique htop
    simp [he, div_eq_mul_inv, ENNReal.top_mul] at hval
  rw [ENNReal.toReal_div, row_variance hL hβ _ hrow, mul_div_assoc]

private theorem square_axis_curvature {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ0 : 0 < β) (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    -6 * iteratedDeriv 2
        (fun w : ℝ => (volumeBiased L β fun K =>
          (‖contactOperator L β (fourierMark (axisFrequency L β w)) K‖₊ : ℝ≥0∞) ^ 2).toReal) 0 =
      (∑' p, ‖latticeEuclid (displacement p)‖ ^ 2 * (displacementWeight L β p).toReal) /
        (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β) := by
  have hG := Auxiliary243.flowG_pos hL hβ
  have hξ := Auxiliary92.corrLength_pos hL (show 0 < (β : ℝ) from hβ0) hβ
  let q (p : Sample) := (displacementWeight L β p).toReal
  let a (p : Sample) := (displacement p 0 : ℝ) / corrLength L β
  let D := flowG L β ^ 2 * chiReal L β ^ 3
  let f (w : ℝ) := ∑' p, q p * Real.cos (w * a p)
  have hq : Summable q := ENNReal.summable_toReal (square_mass_lt_top hL hβ).ne
  have hs := ENNReal.summable_toReal (square_radial_lt_top hL hβ).ne
  simp only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)] at hs
  have hscale (p : Sample) : q p * a p ^ 2 =
      ((displacement p 0 : ℝ) ^ 2 * q p) / corrLength L β ^ 2 := by
    dsimp only [a]
    rw [div_pow, ← mul_div_assoc, mul_comm (q p)]
  have ha : Summable fun p => q p * a p ^ 2 := by
    apply (hs.div_const (corrLength L β ^ 2)).of_nonneg_of_le (fun _ =>
      mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
    intro p
    rw [hscale]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (coord_sq_le (displacement p) 0) ENNReal.toReal_nonneg) (sq_nonneg _)
  have he : (fun w : ℝ => (volumeBiased L β fun K =>
        (‖contactOperator L β (fourierMark (axisFrequency L β w)) K‖₊ : ℝ≥0∞) ^ 2).toReal) =
      fun w => f w / D := by
    funext w
    rw [square_transform hL hβ hG]
    congr 1
    simp only [f, q, Complex.real_smul, ← smul_eq_mul]
    exact cosine_transform hξ displacement q (fun _ => ENNReal.toReal_nonneg) hq w
  have hd : iteratedDeriv 2 f 0 = -(∑' p, q p * a p ^ 2) := by
    simp only [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ (n := 1), iteratedDeriv_one]
    exact (cosine_second_derivative q a (fun _ => ENNReal.toReal_nonneg) hq ha).deriv
  rw [he, iteratedDeriv_div_const, hd]
  simp_rw [hscale, tsum_div_const]
  dsimp only [q, D]
  rw [square_axis_moment hL hβ, corrLength_sq]
  ring

-- operator applied to the Fourier mark already yields the attachment series.
set_option linter.unusedVariables false in
/-- **Second derivative of the attachment square.** With `K(w) = ‖T_k X_k‖₂²` at `k = w e₁/ξ`: `-6
K''(0) = 2⟨S₁ T_A - |p_A|²⟩/(G² χ³ ξ²)`. Stated for `L ≥ 1` and `0 < β < β_c`. -/
theorem attachment_square_curvature_of_inputs
    (h_contactOperator_self_adjoint : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
      (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6))
      (f g : Set (Fin 6 → ℤ) → ℂ)
      (hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + x) '' A) = mFourier x θ * f A)
      (hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), g ((· + x) '' A) = mFourier x θ * g A)
      (hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
      (hg2 : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤),
      volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
          volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) * g K) ∧
      volumeBiasedComplex L β (fun _ K => conj (f K) * contactOperator L β g K) =
        ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹ *
          rootBracketComplex L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (((A.encard : ℝ≥0∞).toReal : ℂ) *
                  ((((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ)) *
                  ((mergeRate L A B).toReal : ℂ)) *
                (conj (f A) * g B)))
    {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    -6 * iteratedDeriv 2
        (fun w : ℝ => (volumeBiased L β fun K =>
            (‖contactOperator L β (fourierMark (axisFrequency L β w)) K‖₊ : ℝ≥0∞) ^ 2).toReal) 0 =
      2 * clusterAverageReal L β (finLift fun A =>
          (attachMoment L β A 1).toReal * (attachSecondMoment L β A).toReal -
            ‖attachFirstMoment L β A‖ ^ 2) /
        (flowG L β ^ 2 * chiReal L β ^ 3 * xiSqReal L β) := by
  rw [square_axis_curvature hL hβ0 hβ, square_moment_average hL hβ]

end Z6
