module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Combinatorics.PivotalOrder
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec9
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.ClockGenuineTwoContactPathIdentityAux

/-!
# The tested two-contact Fourier identity

Sum the geometric test, differentiate the two-point Fourier series, and combine the four
nonnegative components.
-/

public section

open MeasureTheory Filter
open MeasureTheory UnitAddTorus Classical
open MeasureTheory UnitAddTorus Filter Set
open Z6.TreeWitnesses (Site)
open scoped NNReal ENNReal Topology
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary678
open Auxiliary107 TreeWitnesses

noncomputable section
variable {L : ℕ} {β : ℝ≥0}

private def atom (θ : UnitAddTorus (Fin 6)) (A : Site → ℝ≥0∞) (x : Site) : ℂ :=
  (A x).toReal * mFourier x θ

private def transform (θ : UnitAddTorus (Fin 6)) (A : Site → ℝ≥0∞) : ℂ :=
  ∑' x, atom θ A x

private theorem summable_atom (θ : UnitAddTorus (Fin 6)) {A : Site → ℝ≥0∞}
    (ha : (∑' x, A x) < ⊤) : Summable (atom θ A) := by
  apply (ENNReal.summable_toReal ha.ne).of_norm_bounded
  intro x
  rw [atom, norm_mul, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (Auxiliary23.norm_mFourier_apply_le _ _)

private theorem transform_twoPoint (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    transform θ (twoPoint L β) = ((chiReal L β * phi L β θ : ℝ) : ℂ) := by
  have hχ : chiReal L β ≠ 0 := (chiReal_pos (by simpa using hβ)).ne'
  rw [Complex.ofReal_mul, ← phiHat_eq_ofReal_phi, phiHat, ← tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [smul_eq_mul, normalizedTwoPoint, Complex.ofReal_div, ← mul_assoc, mul_div_cancel₀ _
    (Complex.ofReal_ne_zero.mpr hχ)]
  rfl

private abbrev moment (L : ℕ) (β : ℝ≥0) :=
  mass L β (fun n => (n : ℝ≥0∞))

private theorem moment_le {γ : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hle : β ≤ γ) (v : Site) : moment L β v ≤ major L γ 1 v :=
  mass_le hβ hle 1 (fun n => by simp) v

private theorem factor_pos (hL : 1 ≤ L) (hβ₀ : 0 < β) : 0 < switchingFactor L β :=
  div_pos (entryJ_pos hL) (sub_pos.mpr (Real.one_lt_exp_iff.mpr
    (mul_pos (NNReal.coe_pos.mpr hβ₀) (entryJ_pos hL))))

private def Pointwise (L : ℕ) : Prop :=
  ∀ (b : ℝ≥0), 0 < b → (b : ℝ≥0∞) < criticalIntensity L → ∀ x : Site,
    HasDerivWithinAt (fun s : ℝ => (twoPoint L s.toNNReal x).toReal)
      (switchingFactor L b * (moment L b x).toReal) (Ici 0) b

private theorem fourier_deriv (hL : 1 ≤ L) (hb : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hd : Pointwise L)
    (θ : UnitAddTorus (Fin 6)) :
    let τ := fun t : ℝ => chiReal L t * phi L t.toNNReal θ
    DifferentiableAt ℝ τ (β : ℝ) ∧
      ((deriv τ (β : ℝ) : ℝ) : ℂ) = switchingFactor L β * transform θ (moment L β) := by
  intro τ
  obtain ⟨γ, hβγ, hγ⟩ := ENNReal.lt_iff_exists_nnreal_btwn.mp hβ
  let a : ℝ := β / (2 : ℝ)
  have hb' : (0 : ℝ) < β := NNReal.coe_pos.mpr hb
  have ha : 0 < a := half_pos hb'
  have ha' : 0 < a.toNNReal := Real.toNNReal_pos.mpr ha
  have hI : (β : ℝ) ∈ Ioo a (γ : ℝ) :=
    ⟨half_lt_self hb', NNReal.coe_lt_coe.mpr (ENNReal.coe_lt_coe.mp hβγ)⟩
  have hle (t : ℝ) (ht : t ∈ Ioo a (γ : ℝ)) : t.toNNReal ≤ γ :=
    Real.toNNReal_le_iff_le_coe.mpr ht.2.le
  have hsub (t : ℝ) (ht : t ∈ Ioo a (γ : ℝ)) :
      (t.toNNReal : ℝ≥0∞) < criticalIntensity L :=
    (ENNReal.coe_le_coe.mpr (hle t ht)).trans_lt hγ
  let f (x : Site) (t : ℝ) := atom θ (twoPoint L t.toNNReal) x
  let g (x : Site) (t : ℝ) := (switchingFactor L t.toNNReal : ℂ) *
    atom θ (moment L t.toNNReal) x
  have hdiff (x : Site) (t : ℝ) (ht : t ∈ Ioo a (γ : ℝ)) : HasDerivAt (f x) (g x t) t := by
    have ht' := ha.trans ht.1
    have hx := hd t.toNNReal (Real.toNNReal_pos.mpr ht') (hsub t ht) x
    rw [Real.coe_toNNReal _ ht'.le] at hx
    simpa only [f, atom, g, Complex.ofReal_mul, mul_assoc] using
      (hx.hasDerivAt (Ici_mem_nhds ht')).ofReal_comp.mul_const (mFourier x θ)
  have hmaj := major_lt hγ 1
  have hu := (ENNReal.summable_toReal hmaj.ne).mul_left (switchingFactor L a.toNNReal)
  have hbnd (x : Site) (t : ℝ) (ht : t ∈ Ioo a (γ : ℝ)) :
      ‖g x t‖ ≤ switchingFactor L a.toNNReal * (major L γ 1 x).toReal := by
    have hpos := factor_pos hL (Real.toNNReal_pos.mpr (ha.trans ht.1))
    have hj := entryJ_pos hL
    have hs : switchingFactor L t.toNNReal ≤ switchingFactor L a.toNNReal := by
      unfold switchingFactor
      apply div_le_div_of_nonneg_left hj.le
        (sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (NNReal.coe_pos.mpr ha') hj)))
      exact sub_le_sub (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (NNReal.coe_le_coe.mpr (Real.toNNReal_mono ht.1.le)) hj.le)) le_rfl
    simp only [g, atom, norm_mul, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact mul_le_mul hs ((mul_le_of_le_one_right ENNReal.toReal_nonneg
      (Auxiliary23.norm_mFourier_apply_le _ _)).trans (ENNReal.toReal_mono
        (ne_top_of_le_ne_top hmaj.ne (le_tsum _ x)) (moment_le (hsub t ht) (hle t ht) x)))
        (by positivity) (factor_pos hL ha').le
  have hf : Summable (fun x => f x β) := by
    simpa only [f, Real.toNNReal_coe] using summable_atom θ
      (show (∑' x, twoPoint L β x) < ⊤ by rw [tsum_twoPoint]; exact susceptibility_lt_top hβ)
  have hs := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo
    (convex_Ioo a (γ : ℝ)).isPreconnected hdiff hbnd hI hf hI
  have he : (fun t : ℝ => (τ t : ℂ)) =ᶠ[𝓝 (β : ℝ)] fun t => ∑' x, f x t := by
    filter_upwards [isOpen_Ioo.mem_nhds hI] with t ht
    simpa only [τ, f, transform, chiReal, Real.toNNReal_coe] using
      (transform_twoPoint (hsub t ht) θ).symm
  have H := hs.congr_of_eventuallyEq he
  have hτ : DifferentiableAt ℝ τ (β : ℝ) := by
    simpa only [Function.comp_def, Complex.reCLM_apply, Complex.ofReal_re] using
      (Complex.reCLM.differentiableAt.comp (β : ℝ) H.differentiableAt)
  refine ⟨hτ, ?_⟩
  simpa only [g, Real.toNNReal_coe, tsum_mul_left, transform] using
    hτ.hasDerivAt.ofReal_comp.unique H

private theorem finite_mass (hβ : (β : ℝ≥0∞) < criticalIntensity L) (k : ℕ)
    {w : ℕ → ℝ≥0∞} (hw : ∀ n, w n ≤ (n : ℝ≥0∞) ^ k) :
    (∑' x, mass L β w x) < ⊤ :=
  (tsum_le_tsum (mass_le hβ le_rfl k hw)).trans_lt (major_lt hβ k)

private theorem finite_total (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {w : ℕ → ℝ≥0∞} (hw : ∀ n, w n ≤ 1) :
    (∑' x, mass L β (total w) x) < ⊤ :=
  finite_mass hβ 2 (total_le hw)

private theorem finite_test (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {w : ℕ → ℝ≥0∞} (hw : ∀ n, w n ≤ 1) :
    (∑' x, mass L β w x) < ⊤ :=
  finite_mass hβ 0 (fun n => by simpa using hw n)

private theorem single_lt {A : Site → ℝ≥0∞} (hA : (∑' x, A x) < ⊤) (x : Site) :
    A x ≠ ⊤ := ne_top_of_le_ne_top hA.ne (le_tsum _ x)

private def weight (σ : ℝ) (n : ℕ) := ENNReal.ofReal ((1 - σ) ^ n)

private theorem weight_le {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (n : ℕ) : weight σ n ≤ 1 := by
  rw [weight, ENNReal.ofReal_le_one]
  exact pow_le_one₀ (sub_nonneg.mpr hσ.2) (sub_le_self _ hσ.1)

private theorem geometric (σ : ℝ) (N : ℕ) :
    σ ^ 2 * (∑ j ∈ Finset.range N, ∑ i ∈ Finset.range j, (1-σ) ^ i) + 1 =
      σ * N + (1-σ)^N := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, Nat.cast_succ, pow_succ (1-σ)]
    have h := mul_neg_geom_sum (1-σ) N
    rw [sub_sub_cancel] at h
    linear_combination ih + σ * h

private theorem geometric_enn {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (N : ℕ) :
    ENNReal.ofReal (σ ^ 2) * total (weight σ) N + 1 =
      ENNReal.ofReal σ * N + weight σ N := by
  have h₀ : 0 ≤ 1-σ := sub_nonneg.mpr hσ.2
  have h := congrArg ENNReal.ofReal (geometric σ N)
  rw [ENNReal.ofReal_add (by positivity) (by positivity),
    ENNReal.ofReal_mul (sq_nonneg σ), ENNReal.ofReal_one,
    ENNReal.ofReal_add (mul_nonneg hσ.1 (by positivity)) (pow_nonneg h₀ _),
    ENNReal.ofReal_mul hσ.1, ENNReal.ofReal_natCast,
    ENNReal.ofReal_sum_of_nonneg (fun _ _ => Finset.sum_nonneg fun _ _ => pow_nonneg h₀ _)] at h
  simp_rw [ENNReal.ofReal_sum_of_nonneg (fun _ _ => pow_nonneg h₀ _)] at h
  exact h

private theorem meas (w : ℕ → ℝ≥0∞) (x : Site) :
    Measurable (fun ω => w (pivotalDist ω 0 x)) :=
  (measurable_of_countable w).comp (pivotalDist_measurable _ _)

private theorem integrated (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (x : Site) :
    σ ^ 2 * (mass L β (total (weight σ)) x).toReal + (twoPoint L β x).toReal =
      σ * (moment L β x).toReal + (mass L β (weight σ) x).toReal := by
  let μ := (percolationMeasure L β).restrict {ω | x ∈ cluster ω 0}
  have h : ENNReal.ofReal (σ ^ 2) * mass L β (total (weight σ)) x + twoPoint L β x =
      ENNReal.ofReal σ * moment L β x + mass L β (weight σ) x := by
    have hone : twoPoint L β x = ∫⁻ _ω, (1 : ℝ≥0∞) ∂μ := by
      simp [μ, twoPoint]
    rw [hone, moment, mass, mass, mass, ← lintegral_const_mul _ (meas (total (weight σ)) x),
      ← lintegral_const_mul _ (meas (fun n => (n : ℝ≥0∞)) x)]
    unfold μ
    rw [← lintegral_add_right _ measurable_const,
      ← lintegral_add_right _ (meas (weight σ) x)]
    exact lintegral_congr fun ω => geometric_enn hσ _
  have h₁ := single_lt (finite_total hβ (weight_le hσ)) x
  have h₂ : moment L β x ≠ ⊤ := single_lt
    (finite_mass hβ 1 (w := fun n => (n : ℝ≥0∞)) (by simp)) x
  have h₃ := single_lt (finite_test hβ (weight_le hσ)) x
  have he := congrArg ENNReal.toReal h
  rw [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₁) (twoPoint_ne_top L β x),
    ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top h₂) h₃,
    ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _),
    ENNReal.toReal_ofReal hσ.1] at he
  exact he

private theorem transformed (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {σ : ℝ} (hσ : σ ∈ Icc (0 : ℝ) 1) (θ : UnitAddTorus (Fin 6)) :
    (σ : ℂ) ^ 2 * transform θ (mass L β (total (weight σ))) + transform θ (twoPoint L β) =
      (σ : ℂ) * transform θ (moment L β) + transform θ (mass L β (weight σ)) := by
  have ht := summable_atom θ (finite_total hβ (weight_le hσ))
  have hw := summable_atom θ (finite_test hβ (weight_le hσ))
  have hm := summable_atom θ
    (finite_mass hβ 1 (w := fun n => (n : ℝ≥0∞)) (by simp))
  have hp := summable_atom θ (show (∑' x, twoPoint L β x) < ⊤ by
    rw [tsum_twoPoint]; exact susceptibility_lt_top hβ)
  unfold transform
  rw [← tsum_mul_left, ← tsum_mul_left, ← ((ht.mul_left _).tsum_add hp),
    ← ((hm.mul_left _).tsum_add hw)]
  refine tsum_congr fun x => ?_
  have h := congrArg (fun r : ℝ => (r : ℂ) * mFourier x θ) (integrated hβ hσ x)
  simpa only [atom, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow, add_mul, mul_assoc]
    using h

private def positive (A : Site → ℝ≥0∞) (r : Site → ℝ) :=
  (∑' x, ENNReal.ofReal (r x) * A x).toReal

private theorem signed_sum {A : Site → ℝ≥0∞} (hA : (∑' x, A x) < ⊤)
    (r : Site → ℝ) (hr : ∀ x, |r x| ≤ 1) :
    positive A r - positive A (fun x => -r x) = ∑' x, (A x).toReal * r x := by
  have hsum (s : Site → ℝ) (hs : ∀ x, s x ≤ 1) :
      Summable (fun x => (ENNReal.ofReal (s x) * A x).toReal) := by
    apply ENNReal.summable_toReal
    exact ((tsum_le_tsum fun x => mul_le_of_le_one_left'
      (ENNReal.ofReal_le_one.mpr (hs x))).trans_lt hA).ne
  have hp := hsum r (fun x => (le_abs_self _).trans (hr x))
  have hn := hsum (fun x => -r x) (fun x => (neg_le_abs _).trans (hr x))
  unfold positive
  rw [ENNReal.tsum_toReal_eq (fun x => ENNReal.mul_ne_top ENNReal.ofReal_ne_top
      (single_lt hA x)), ENNReal.tsum_toReal_eq (fun x =>
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (single_lt hA x)), ← hp.tsum_sub hn]
  refine tsum_congr fun x => ?_
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul]
  rcases le_total 0 (r x) with h | h
  · rw [ENNReal.toReal_ofReal h, ENNReal.ofReal_of_nonpos (neg_nonpos.mpr h)]
    simp [mul_comm]
  · rw [ENNReal.toReal_ofReal (neg_nonneg.mpr h), ENNReal.ofReal_of_nonpos h]
    simp [mul_comm]

private theorem complex_sum {A : Site → ℝ≥0∞} (hA : (∑' x, A x) < ⊤)
    (θ : UnitAddTorus (Fin 6)) :
    let R := fun x => (mFourier x θ).re
    let I := fun x => (mFourier x θ).im
    ((positive A R - positive A (fun x => -R x) : ℝ) : ℂ) +
      Complex.I * ((positive A I - positive A (fun x => -I x) : ℝ) : ℂ) =
        transform θ A := by
  intro R I
  have hr (x) : |R x| ≤ 1 :=
    (Complex.abs_re_le_norm _).trans (Auxiliary23.norm_mFourier_apply_le _ _)
  have hi (x) : |I x| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans (Auxiliary23.norm_mFourier_apply_le _ _)
  rw [signed_sum hA R hr, signed_sum hA I hi, transform]
  apply Complex.ext
  · rw [Complex.re_tsum (summable_atom θ hA)]
    simp [atom, R]
  · rw [Complex.im_tsum (summable_atom θ hA)]
    simp [atom, I]

private def comp (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞) (θ : UnitAddTorus (Fin 6))
    (part : ℂ → ℝ) :=
  exposureG L β graph (0 : Fin 3) marks (test w (fun x => ENNReal.ofReal (part (mFourier x θ))))

private def genuine (L : ℕ) (β : ℝ≥0) (w : ℕ → ℝ≥0∞) (θ : UnitAddTorus (Fin 6)) : ℂ :=
  let C := comp L β w θ
  ((C Complex.re - C (fun w => -w.re) : ℝ) : ℂ) +
    Complex.I * ((C Complex.im - C (fun w => -w.im) : ℝ) : ℂ)

private theorem genuine_eq (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hc : Cuts L) (hs : Switch L β) {w : ℕ → ℝ≥0∞} (hw : ∀ n, w n ≤ 1)
    (θ : UnitAddTorus (Fin 6)) :
    genuine L β w θ =
      ((switchingFactor L β ^ 2 / (chiReal L β * (flowG L β * chiReal L β)^2) : ℝ) : ℂ) *
        transform θ (mass L β (total w)) := by
  have hunit : exposureUnit L β graph marks =
      chiReal L β * (flowG L β * chiReal L β)^2 := by
    have hsum : (∑ i : Fin 3, marks i) = 2 := by decide
    unfold exposureUnit
    erw [hsum]
    norm_num [graph, ContactGraph.path, cycleUnitT]
  have hc' (part : ℂ → ℝ) :
      comp L β w θ part =
        switchingFactor L β ^ 2 / (chiReal L β * (flowG L β * chiReal L β)^2) *
          positive (mass L β (total w)) (fun x => part (mFourier x θ)) := by
    change (raw L β w (fun x => ENNReal.ofReal (part (mFourier x θ)))).toReal /
      exposureUnit L β graph marks = _
    rw [raw_eq hβ hc hs, hunit, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _)]
    unfold positive
    ring
  rw [← complex_sum (finite_total hβ hw) θ]
  simp only [genuine, hc', Complex.ofReal_sub, Complex.ofReal_mul]
  ring

private theorem path_finite (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hc : Cuts L) (hs : Switch L β) :
    exposureSum L β graph (0 : Fin 3)
      (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) marks (fun _ _ _ _ => 1) < ⊤ := by
  have ht : test (fun _ => 1) (fun _ => 1) = fun _ _ _ _ => 1 := by
    funext η A ℓ v
    exact one_mul _
  rw [← ht]
  change raw L β (fun _ => 1) (fun _ => 1) < ⊤
  rw [raw_eq hβ hc hs]
  simp only [one_mul]
  exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top (finite_total hβ fun _ => le_rfl)

private theorem norm_identity {z a G χ φ D : ℝ} {P M W : ℂ}
    (ha : 0 < a) (hχ : 0 < χ) (hG : G ≠ 0)
    (hd : (D : ℂ) = a * M)
    (he : ((z / (G * χ / a) : ℝ) : ℂ) ^ 2 * P + ((χ * φ : ℝ) : ℂ) =
      ((z / (G * χ / a) : ℝ) : ℂ) * M + W) :
    (z : ℂ)^2 * (((a ^ 2 / (χ * (G * χ)^2) : ℝ) : ℂ) * P) =
      ((z * D / (G * χ ^ 2) - φ : ℝ) : ℂ) + W / (χ : ℂ) := by
  calc
    _ = (((z / (G * χ / a) : ℝ) : ℂ) ^ 2 * P) / (χ : ℂ) := by
      push_cast
      field_simp [ha.ne', hG]
    _ = _ := by
      rw [eq_sub_of_add_eq he]
      push_cast
      rw [hd, sub_div, mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hχ.ne')]
      field_simp [ha.ne', hG]
      ring

private theorem test_integral (L : ℕ) (β : ℝ≥0) {n z : ℝ} (hσ : z/n ∈ Icc (0 : ℝ) 1)
    (x : Site) :
    let f := fun ω => clockTest n z (pivotalDist ω 0 x)
    IntegrableOn f {ω | x ∈ cluster ω 0} (percolationMeasure L β) ∧
    (∫ ω in {ω | x ∈ cluster ω 0}, f ω ∂percolationMeasure L β) =
      (mass L β (weight (z/n)) x).toReal := by
  intro f
  have hm : Measurable f := (measurable_of_countable (clockTest n z)).comp
    (pivotalDist_measurable 0 x)
  have h (ω) : 0 ≤ f ω ∧ f ω ≤ 1 := by
    change 0 ≤ (1-z/n)^pivotalDist ω 0 x ∧ (1-z/n)^pivotalDist ω 0 x ≤ 1
    exact ⟨pow_nonneg (sub_nonneg.mpr hσ.2) _,
      pow_le_one₀ (sub_nonneg.mpr hσ.2) (sub_le_self _ hσ.1)⟩
  constructor
  · exact (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      (Eventually.of_forall fun ω => by rw [Real.norm_of_nonneg (h ω).1]; exact (h ω).2)
  · exact integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun ω => (h ω).1)
      hm.aestronglyMeasurable

private theorem formula (hL : 1 ≤ L) (hb : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hc : Cuts L) (hs : Switch L β)
    (hd : Pointwise L) (θ : UnitAddTorus (Fin 6)) (z : ℝ) (hz : 0 < z)
    (hzn : z ≤ clockScale L β) :
    let n := clockScale L β
    let T := fun x : Site => ((∫ ω in {ω | x ∈ cluster ω 0},
      clockTest n z (pivotalDist ω 0 x) ∂percolationMeasure L β : ℝ) : ℂ) * mFourier x θ
    let τ := fun t : ℝ => chiReal L t * phi L t.toNNReal θ
    (∀ x, IntegrableOn (fun ω => clockTest n z (pivotalDist ω 0 x))
      {ω | x ∈ cluster ω 0} (percolationMeasure L β)) ∧
    Summable T ∧ DifferentiableAt ℝ τ (β : ℝ) ∧
    (z : ℂ) ^ 2 * genuine L β (weight (z/n)) θ =
      ((z * deriv τ (β : ℝ) / (flowG L β * chiReal L β ^ 2) - phi L β θ : ℝ) : ℂ) +
        (∑' x, T x) / (chiReal L β : ℂ) := by
  intro n T τ
  have hn : 0 < n := hz.trans_le hzn
  have hσ : z/n ∈ Icc (0 : ℝ) 1 := ⟨(div_pos hz hn).le, (div_le_one hn).mpr hzn⟩
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hG : flowG L β ≠ 0 := by
    intro h
    simp [n, clockScale, h] at hn
  have ht : T = atom θ (mass L β (weight (z/n))) := by
    funext x
    exact congrArg (fun a : ℝ => (a : ℂ) * mFourier x θ) (test_integral L β hσ x).2
  rw [ht]
  obtain ⟨hτ, he⟩ := fourier_deriv hL hb hβ hd θ
  refine ⟨fun x => (test_integral L β hσ x).1, summable_atom θ (finite_test hβ (weight_le hσ)),
    hτ, ?_⟩
  rw [genuine_eq hβ hc hs (weight_le hσ)]
  apply norm_identity (factor_pos hL hb) hχ hG he
  rw [← transform_twoPoint hβ θ]
  exact transformed hβ hσ θ

end
end Auxiliary678

open Auxiliary678 in
set_option linter.unusedVariables false in
/-- The genuine path uses the signed Fourier phase of the two endpoint volume marks, as in
cyc:tested-block. The derivative of the real Fourier transform equals the complex transform
derivative by symmetry. Positive β is required for the clock unit Gχ/aβ. -/
theorem clock_genuine_two_contact_path_identity_of_inputs
    (h_clock_ordered_contact_switching : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (allowed : Set Bond) (hvol : allowed.Finite ∨ (β : ℝ≥0∞) < criticalIntensity L)
    (j : ℕ) (r : Fin j ↪ Bond) (hr : ∀ i, r i ∈ allowed ∧ bondRate L (r i) = entryJ L)
    (x y : Site),
    open Classical in
    let R := Finset.univ.map r
    let openCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then true else ω e
    let closeCut (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ R then false else ω e
    let chain (ω : Bond → Bool) (A : Fin (j + 1) → Set Site) :=
      Function.Injective A ∧ (∀ i, A i ∈ clusters ω) ∧
      x ∈ A 0 ∧ y ∈ A (Fin.last j) ∧
      ∀ i : Fin j, ∃ u ∈ A i.castSucc, ∃ v ∈ A i.succ, (r i).val = s(u, v)
    let orderedCut (ω : Bond → Bool) :=
      y ∈ cluster ω x ∧ (∀ i, r i ∈ pivotalBonds ω x y) ∧
      ∃ p : (TreeWitnesses.openGraph ω).Walk x y, p.IsPath ∧
        StrictMono (fun i => p.edges.idxOf (r i).val)
    let mask (ω : Bond → Bool) : Bond → Bool := fun e => if e ∈ allowed then ω e else false
    (∀ (ω : Bond → Bool) (A : Fin (j + 1) → Set Site), (∀ e ∈ R, ω e = false) →
      chain ω A →
      orderedCut (openCut ω) ∧ cluster (openCut ω) x = ⋃ i, A i ∧ closeCut (openCut ω) = ω) ∧
    (∀ ω : Bond → Bool, orderedCut ω →
      (∃! A : Fin (j + 1) → Set Site, chain (closeCut ω) A) ∧ openCut (closeCut ω) = ω) ∧
    (∀ f : (Bond → Bool) → ℝ≥0∞, Measurable f →
      ENNReal.ofReal (entryJ L ^ j) *
        (∫⁻ ω, (if (∀ e ∈ R, mask ω e = false) ∧ (∃ A, chain (mask ω) A)
          then f (openCut (mask ω)) else 0) ∂percolationMeasure L β) =
      ENNReal.ofReal (switchingFactor L β ^ j) *
        (∫⁻ ω, (if orderedCut (mask ω) then f (mask ω) else 0) ∂percolationMeasure L β)))
    (h_switching_lemma : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    let j : ℝ := entryJ L
    let aβ : ℝ := j / (Real.exp (β * j) - 1)
    (∀ R : Finset Bond, (∀ e ∈ R, bondRate L e = j) →
      ∀ G : (Bond → Bool) → ℝ≥0∞, Measurable G →
        ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (((1 - Real.exp (-(β * j))) / Real.exp (-(β * j))) ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β ∧
          ENNReal.ofReal (j ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = false then G (fun e => if e ∈ R then true else ω e)
                else 0) ∂percolationMeasure L β =
            ENNReal.ofReal (aβ ^ R.card) *
              ∫⁻ ω, (if ∀ e ∈ R, ω e = true then G ω else 0) ∂percolationMeasure L β) ∧
    (∀ x : Fin 6 → ℤ,
      ∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (twoPoint L b.toNNReal x).toReal)
        (aβ * (∫⁻ ω in {ω | x ∈ cluster ω 0}, (pivotalDist ω 0 x : ℝ≥0∞)
          ∂percolationMeasure L β).toReal) (Set.Ici 0) β) ∧
    ∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β < ⊤ ∧
    (∫⁻ ω, ∑' x : cluster ω 0, (pivotalDist ω 0 x : ℝ≥0∞) ∂percolationMeasure L β).toReal /
        chiReal L β = flowG L β * chiReal L β / aβ)
    (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ₀ : 0 < β)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) (z : ℝ) (hz : 0 < z) (hzn : z ≤ clockScale L β) :
    let χ := chiReal L β
    let G := flowG L β
    let n := clockScale L β
    let graph := ContactGraph.path 2 false
    let a : Fin 3 → ℕ := ![1, 0, 1]
    let phase := fun (v : (i : Fin 3) → Fin (a i) → Site) =>
      mFourier (v (2 : Fin 3) ⟨0, by decide⟩ - v (0 : Fin 3) ⟨0, by decide⟩) θ
    let component (part : ℂ → ℝ) :=
      exposureG L β graph (0 : Fin 3) a (fun η _ ℓ v =>
        ENNReal.ofReal (clockTest n z (pivotalDist (η (1 : Fin 3))
          (ℓ (0 : Fin 2)).2 (ℓ (1 : Fin 2)).1)) * ENNReal.ofReal (part (phase v)))
    let genuine := ((component Complex.re - component (fun w => -w.re) : ℝ) : ℂ) +
      Complex.I * ((component Complex.im - component (fun w => -w.im) : ℝ) : ℂ)
    let test (x : Site) (ω : Bond → Bool) := clockTest n z (pivotalDist ω 0 x)
    let terms (x : Site) :=
      ((∫ ω in {ω | x ∈ cluster ω 0}, test x ω ∂percolationMeasure L β : ℝ) : ℂ) *
        mFourier x θ
    let τhat (b : ℝ) := chiReal L b * phi L b.toNNReal θ
    let pathMass := exposureSum L β graph (0 : Fin 3)
      (fun ω A => (∀ i, (A i : Set Site) ∈ clusters (ω none)) ∧ Function.Injective A)
      (fun ω _ _ => ω none) a (fun _ _ _ _ => 1)
    pathMass < ⊤ ∧
    (∀ x, IntegrableOn (test x) {ω | x ∈ cluster ω 0} (percolationMeasure L β)) ∧
    Summable terms ∧ DifferentiableAt ℝ τhat (β : ℝ) ∧
    (z : ℂ) ^ 2 * genuine =
      ((z * deriv τhat (β : ℝ) / (G * χ ^ 2) - phi L β θ : ℝ) : ℂ) +
        (∑' x, terms x) / (χ : ℂ) := by
  have hc : Cuts L := by
    intro v r hr ω hv hp p hpath hmono
    exact ((h_clock_ordered_contact_switching L hL β hβ₀ univ (.inr hβ) 2 r
      (fun i => ⟨mem_univ _, hr i⟩) 0 v).2.1 ω ⟨hv, hp, p, hpath, hmono⟩).1.exists
  have hs : Switch L β := fun R hr f hf =>
    ((h_switching_lemma L hL β hβ₀ hβ).1 R hr f hf).2
  have hd : Pointwise L := fun b hb hsub x =>
    ((h_switching_lemma L hL b hb hsub).2.1 x).2
  exact ⟨path_finite hβ hc hs, formula hL hβ₀ hβ hc hs hd θ z hz hzn⟩

end Z6
