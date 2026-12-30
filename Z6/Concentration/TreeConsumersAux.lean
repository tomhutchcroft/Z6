/-
Parts of this file are adapted, with changes, from:
* TauCeti/Analysis/Fourier/Kronecker.lean
  Copyright (c) 2026 The Tau Ceti contributors. Apache License 2.0.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw
public import Z6.Foundations.TreeGraphBounds
import Z6.Bridge.Law
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-! Fourier bound for the double lattice sum `∑ τ(p) τ(q) g(w + p - q)`, the three four-point shape
sums bounded through it, the rerooting of the squared pair energy, and the assembled bound used by
`Z6.four_point_tree_bound`. -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

universe u

namespace Z6
namespace Auxiliary18

abbrev XX := Fin 6 → ℤ
abbrev TT := UnitAddTorus (Fin 6)

/-- Orthogonality of the characters on the torus. -/
theorem integral_mFourier (n : Fin 6 → ℤ) :
    ∫ x : UnitAddTorus (Fin 6), mFourier n x = if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp orthonormal_mFourier) 0 n
  simp only [ContinuousMap.inner_toLp, mFourier_zero, ContinuousMap.one_apply, map_one,
    mul_one, eq_comm (a := (0 : Fin 6 → ℤ))] at h
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, ← h]
  rfl

theorem norm_mFourier_le (n : Fin 6 → ℤ) (θ : UnitAddTorus (Fin 6)) :
    ‖mFourier n θ‖ ≤ 1 := by
  have := (mFourier n).norm_coe_le_norm θ
  rwa [mFourier_norm] at this

/-- The transform of a summable weight. -/
noncomputable def ftr (μ : XX → ℝ) (θ : TT) : ℂ := ∑' p, (μ p : ℂ) * mFourier p θ

theorem conj_mul_ftr {μ : XX → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ : Summable μ) (θ : TT) :
    conj (ftr μ θ) * ftr μ θ = ∑' z : XX × XX,
      ((μ z.1 : ℂ) * mFourier (-z.1) θ) * ((μ z.2 : ℂ) * mFourier z.2 θ) := by
  have hn : ∀ n : XX → XX, Summable fun p => ‖(μ p : ℂ) * mFourier (n p) θ‖ := fun n =>
    Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun p => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ0 p)]
      exact mul_le_of_le_one_right (hμ0 p) (norm_mFourier_le _ _)) hμ
  have hc : conj (ftr μ θ) = ∑' p, (μ p : ℂ) * mFourier (-p) θ := by
    rw [ftr, Complex.conj_tsum]
    refine tsum_congr fun p => ?_
    rw [map_mul, Complex.conj_ofReal, mFourier_neg]
  rw [hc, ftr, tsum_mul_tsum_of_summable_norm (hn fun p => -p) (hn fun p => p)]

theorem int_QP {μ : XX → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ : Summable μ) (u : XX) :
    ∫ θ : TT, conj (ftr μ θ) * ftr μ θ * mFourier u θ =
      ((∑' z : XX × XX, μ z.1 * μ z.2 * (if u - z.1 + z.2 = 0 then 1 else 0) : ℝ) : ℂ) := by
  have hz : Summable fun z : XX × XX => μ z.1 * μ z.2 := hμ.mul_of_nonneg hμ hμ0 hμ0
  have hfun : ∀ θ : TT, conj (ftr μ θ) * ftr μ θ * mFourier u θ =
      ∑' z : XX × XX, ((μ z.1 * μ z.2 : ℝ) : ℂ) * mFourier (u - z.1 + z.2) θ := by
    intro θ
    rw [conj_mul_ftr hμ0 hμ, ← tsum_mul_right]
    refine tsum_congr fun z => ?_
    have : mFourier (u - z.1 + z.2) θ = mFourier (-z.1) θ * mFourier z.2 θ * mFourier u θ := by
      rw [show u - z.1 + z.2 = (-z.1 + z.2) + u by abel, mFourier_add, mFourier_add]
    rw [this]; push_cast; ring
  simp_rw [hfun]
  have hb : ∀ z : XX × XX, ∀ θ : TT, ‖((μ z.1 * μ z.2 : ℝ) : ℂ) * mFourier (u - z.1 + z.2) θ‖ ≤
      μ z.1 * μ z.2 := fun z θ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (hμ0 _) (hμ0 _))]
    exact mul_le_of_le_one_right (mul_nonneg (hμ0 _) (hμ0 _)) (norm_mFourier_le _ _)
  have hint : ∀ z : XX × XX, Integrable (fun θ : TT =>
      ((μ z.1 * μ z.2 : ℝ) : ℂ) * mFourier (u - z.1 + z.2) θ) := fun z =>
    Integrable.of_bound (C := μ z.1 * μ z.2)
      (((mFourier _).continuous.const_mul _).aestronglyMeasurable) (Filter.Eventually.of_forall (hb z))
  rw [← integral_tsum_of_summable_integral_norm hint]
  · rw [Complex.ofReal_tsum]
    refine tsum_congr fun z => ?_
    rw [integral_const_mul, integral_mFourier]
    split_ifs <;> simp
  · refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
      (fun z => ?_) hz
    calc ∫ θ : TT, ‖((μ z.1 * μ z.2 : ℝ) : ℂ) * mFourier (u - z.1 + z.2) θ‖
        ≤ ∫ θ : TT, μ z.1 * μ z.2 :=
          integral_mono (hint z).norm (integrable_const _) (hb z)
      _ = μ z.1 * μ z.2 := by
          simp [Measure.real]

theorem continuous_ftr {μ : XX → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ : Summable μ) :
    Continuous (ftr μ) :=
  continuous_tsum (fun p => continuous_const.mul (mFourier p).continuous) hμ fun p θ => by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (hμ0 p)]
    exact mul_le_of_le_one_right (hμ0 p) (norm_mFourier_le _ _)

theorem core_real {μ a : XX → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ : Summable μ) (ha0 : ∀ x, 0 ≤ a x)
    (S : Finset XX) (haS : ∀ x ∉ S, a x = 0) (w : XX) :
    ENNReal.ofReal (∑' p, ∑' q, μ p * μ q * a (w + p - q)) ≤
      ∫⁻ θ : TT, ‖∑' s, (a s : ℂ) * mFourier s θ‖ₑ * ENNReal.ofReal (‖ftr μ θ‖ ^ 2) := by
  have hz : Summable fun z : XX × XX => μ z.1 * μ z.2 := hμ.mul_of_nonneg hμ hμ0 hμ0
  have hAS : ∀ θ : TT, ∑' s, (a s : ℂ) * mFourier s θ = ∑ s ∈ S, (a s : ℂ) * mFourier s θ :=
    fun θ => tsum_eq_sum fun s hs => by simp [haS s hs]
  set J : ℂ := ∫ θ : TT, (∑' s, (a s : ℂ) * mFourier s θ) * (conj (ftr μ θ) * ftr μ θ) *
    mFourier (-w) θ with hJ
  have hcont : Continuous fun θ : TT => conj (ftr μ θ) * ftr μ θ :=
    (Complex.continuous_conj.comp (continuous_ftr hμ0 hμ)).mul (continuous_ftr hμ0 hμ)
  have hI : ∀ s : XX, Integrable fun θ : TT => conj (ftr μ θ) * ftr μ θ * mFourier (s - w) θ :=
    fun s => (hcont.mul (mFourier _).continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have hJ1 : J = ∑ s ∈ S, (a s : ℂ) * ∫ θ : TT, conj (ftr μ θ) * ftr μ θ * mFourier (s - w) θ := by
    rw [hJ]
    simp_rw [hAS, Finset.sum_mul]
    rw [integral_finsetSum _ fun s _ => ?_]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
      have : mFourier (s - w) θ = mFourier s θ * mFourier (-w) θ := by
        rw [sub_eq_add_neg, mFourier_add]
      simp only [this]; ring
    · exact ((hI s).const_mul (a s : ℂ)).congr (Filter.Eventually.of_forall fun θ => by
        have : mFourier (s - w) θ = mFourier s θ * mFourier (-w) θ := by
          rw [sub_eq_add_neg, mFourier_add]
        simp only [this]; ring)
  have hJ2 : J = ((∑' p, ∑' q, μ p * μ q * a (w + p - q) : ℝ) : ℂ) := by
    rw [hJ1]
    simp_rw [int_QP hμ0 hμ]
    have hsum : ∀ s ∈ S, Summable fun z : XX × XX =>
        μ z.1 * μ z.2 * (if s - w - z.1 + z.2 = 0 then 1 else 0) * a s := fun s _ =>
      Summable.of_nonneg_of_le (fun z => by
        have := hμ0 z.1; have := hμ0 z.2; have := ha0 s; split_ifs <;> positivity)
        (fun z => mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right (mul_nonneg (hμ0 _) (hμ0 _)) (by split_ifs <;> norm_num))
          (ha0 s)) (hz.mul_right (a s))
    have hcol : ∀ z : XX × XX, ∑ s ∈ S, μ z.1 * μ z.2 * (if s - w - z.1 + z.2 = 0 then 1 else 0)
        * a s = μ z.1 * μ z.2 * a (w + z.1 - z.2) := by
      intro z
      by_cases hm : w + z.1 - z.2 ∈ S
      · rw [Finset.sum_eq_single (w + z.1 - z.2)]
        · have : w + z.1 - z.2 - w - z.1 + z.2 = 0 := by abel
          simp [this]
        · intro b _ hb
          have : ¬ b - w - z.1 + z.2 = 0 := fun h => hb (by
            linear_combination h)
          simp [this]
        · exact fun h => absurd hm h
      · rw [haS _ hm, mul_zero]
        refine Finset.sum_eq_zero fun b hb => ?_
        have : ¬ b - w - z.1 + z.2 = 0 := fun h => hm (by
          have : b = w + z.1 - z.2 := by linear_combination h
          rw [← this]; exact hb)
        simp [this]
    have hg : Summable fun z : XX × XX => μ z.1 * μ z.2 * a (w + z.1 - z.2) := by
      simp_rw [← hcol]
      exact summable_sum hsum
    have hreal : ∑ s ∈ S, a s * ∑' z : XX × XX, μ z.1 * μ z.2 * (if s - w - z.1 + z.2 = 0 then 1 else 0)
        = ∑' p, ∑' q, μ p * μ q * a (w + p - q) := by
      calc _ = ∑ s ∈ S, ∑' z : XX × XX,
            μ z.1 * μ z.2 * (if s - w - z.1 + z.2 = 0 then 1 else 0) * a s := by
            refine Finset.sum_congr rfl fun s _ => ?_
            rw [mul_comm, ← tsum_mul_right]
        _ = ∑' z : XX × XX, ∑ s ∈ S, μ z.1 * μ z.2 *
              (if s - w - z.1 + z.2 = 0 then 1 else 0) * a s :=
            (Summable.tsum_finsetSum hsum).symm
        _ = ∑' z : XX × XX, μ z.1 * μ z.2 * a (w + z.1 - z.2) := tsum_congr hcol
        _ = _ := hg.tsum_prod' fun p => hg.prod_factor p
    rw [← hreal]
    push_cast
    rfl
  have hnorm : ‖J‖ₑ ≤ ∫⁻ θ : TT, ‖∑' s, (a s : ℂ) * mFourier s θ‖ₑ *
      ENNReal.ofReal (‖ftr μ θ‖ ^ 2) := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono fun θ => ?_)
    rw [eNorm_mul, eNorm_mul]
    have h1 : ‖conj (ftr μ θ) * ftr μ θ‖ₑ = ENNReal.ofReal (‖ftr μ θ‖ ^ 2) := by
      rw [← ofReal_norm, norm_mul, RCLike.norm_conj, ← sq]
    have h2 : ‖mFourier (-w) θ‖ₑ ≤ 1 := by
      rw [← ofReal_norm]
      exact ENNReal.ofReal_le_one.2 (norm_mFourier_le (-w) θ)
    rw [h1]
    calc _ = ‖∑' s, (a s : ℂ) * mFourier s θ‖ₑ * ENNReal.ofReal (‖ftr μ θ‖ ^ 2) *
          ‖mFourier (-w) θ‖ₑ := by ring
      _ ≤ _ := by simpa using mul_le_mul_right h2 _
  rw [hJ2] at hnorm
  have hR : 0 ≤ ∑' p, ∑' q, μ p * μ q * a (w + p - q) :=
    tsum_nonneg fun p => tsum_nonneg fun q => by
      have := hμ0 p; have := hμ0 q; have := ha0 (w + p - q); positivity
  rwa [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg hR] at hnorm

/-! ### Lattice sums -/

theorem swap_abc (h : XX → XX → XX → XX → XX → ℝ≥0∞) :
    ∑' y, ∑' x, ∑' z, ∑' a, ∑' b, h y x z a b = ∑' a, ∑' b, ∑' y, ∑' x, ∑' z, h y x z a b := by
  have K : ∀ g : XX → XX → XX → ℝ≥0∞, ∑' z, ∑' a, ∑' b, g z a b = ∑' a, ∑' b, ∑' z, g z a b := by
    intro g
    rw [tsum_comm]
    refine tsum_congr fun a => ?_
    rw [tsum_comm]
  have e1 : ∀ y x, ∑' z, ∑' a, ∑' b, h y x z a b = ∑' a, ∑' b, ∑' z, h y x z a b :=
    fun y x => K _
  have e2 : ∀ y, ∑' x, ∑' a, ∑' b, ∑' z, h y x z a b = ∑' a, ∑' b, ∑' x, ∑' z, h y x z a b :=
    fun y => K fun x a b => ∑' z, h y x z a b
  simp only [e1, e2]
  exact K fun y a b => ∑' x, ∑' z, h y x z a b

theorem fact3 (c : ℝ≥0∞) (u : XX → ℝ≥0∞) (v : XX → XX → ℝ≥0∞) :
    ∑' y, ∑' x, ∑' z, c * (u y * v x z) = c * ((∑' y, u y) * ∑' x, ∑' z, v x z) := by
  simp_rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]

section shapes

variable (τ G : XX → ℝ≥0∞) (χ B : ℝ≥0∞) (hG : ∀ x, G (-x) = G x)
  (hχ : ∑' x, τ x = χ) (hC : ∀ w, ∑' p, ∑' q, τ p * τ q * G (w + p - q) ≤ B)

include hG hC in
theorem bound_D (u v : XX) :
    ∑' x, ∑' y, τ (u - x) * G (x - y) * τ (v - y) ≤ B := by
  rw [← (Equiv.subLeft u).tsum_eq]
  simp only [Equiv.subLeft_apply]
  refine le_trans (le_of_eq ?_) (hC (-(u - v)))
  refine tsum_congr fun p => ?_
  rw [← (Equiv.subLeft v).tsum_eq]
  simp only [Equiv.subLeft_apply]
  refine tsum_congr fun q => ?_
  rw [sub_sub_cancel, sub_sub_cancel, ← hG (u - p - (v - q))]
  have : -(u - p - (v - q)) = -(u - v) + p - q := by abel
  rw [this]; ring

include hC in
theorem bound_C (w : XX) :
    ∑' a, ∑' y, τ a * G y * τ (a + w - y) ≤ B := by
  refine le_trans (le_of_eq ?_) (hC w)
  refine tsum_congr fun a => ?_
  rw [← (Equiv.subLeft (a + w)).tsum_eq]
  simp only [Equiv.subLeft_apply]
  refine tsum_congr fun q => ?_
  rw [sub_sub_cancel, add_comm w a]; ring

include hχ hC in
theorem S1_bound : ∑' a, ∑' b, τ a * τ (b - a) * ∑' y, G y * τ (b - y) ≤ χ * B := by
  calc ∑' a, ∑' b, τ a * τ (b - a) * ∑' y, G y * τ (b - y)
      = ∑' a, ∑' w, τ a * τ (w + a - a) * ∑' y, G y * τ (w + a - y) := by
        refine tsum_congr fun a => ?_
        rw [← (Equiv.addRight a).tsum_eq]
        rfl
    _ = ∑' w, ∑' a, τ a * τ (w + a - a) * ∑' y, G y * τ (w + a - y) := tsum_comm
    _ ≤ ∑' w, τ w * B := by
        refine tsum_le_tsum fun w => ?_
        have h1 : ∀ a, τ a * τ (w + a - a) * ∑' y, G y * τ (w + a - y) =
            τ w * ∑' y, τ a * G y * τ (a + w - y) := by
          intro a
          rw [add_sub_cancel_right, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
          refine tsum_congr fun y => ?_
          rw [add_comm w a]; ring
        simp_rw [h1, ENNReal.tsum_mul_left]
        exact mul_le_mul_right (bound_C τ G B hC w) _
    _ = χ * B := by rw [ENNReal.tsum_mul_right, hχ]

include hG hχ hC in
theorem shape1 : ∑' y, ∑' x, ∑' z, G y * G (x - z) * ∑' a, ∑' b,
    τ a * τ (a - z) * τ (b - a) * τ (b - y) * τ (b - x) ≤ χ * B * B := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [swap_abc]
  have h1 : ∀ a b, ∑' y, ∑' x, ∑' z, G y * G (x - z) *
      (τ a * τ (a - z) * τ (b - a) * τ (b - y) * τ (b - x)) ≤
      τ a * τ (b - a) * ((∑' y, G y * τ (b - y)) * B) := by
    intro a b
    have : ∀ y x z, G y * G (x - z) *
        (τ a * τ (a - z) * τ (b - a) * τ (b - y) * τ (b - x)) =
        (τ a * τ (b - a)) * ((G y * τ (b - y)) * (τ (b - x) * G (x - z) * τ (a - z))) := by
      intros; ring
    simp_rw [this]
    rw [fact3]
    exact mul_le_mul_right (mul_le_mul_right (bound_D τ G B hG hC b a) _) _
  calc _ ≤ ∑' a, ∑' b, τ a * τ (b - a) * ((∑' y, G y * τ (b - y)) * B) :=
        tsum_le_tsum fun a => tsum_le_tsum fun b => h1 a b
    _ = (∑' a, ∑' b, τ a * τ (b - a) * ∑' y, G y * τ (b - y)) * B := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun a => ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun b => ?_
        ring
    _ ≤ (χ * B) * B := mul_le_mul_left (S1_bound τ G χ B hχ hC) _
    _ = _ := rfl

include hG hχ hC in
theorem shape2 : ∑' y, ∑' x, ∑' z, G y * G (x - z) * ∑' a, ∑' b,
    τ a * τ (a - x) * τ (b - a) * τ (b - y) * τ (b - z) ≤ χ * B * B := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [swap_abc]
  have h1 : ∀ a b, ∑' y, ∑' x, ∑' z, G y * G (x - z) *
      (τ a * τ (a - x) * τ (b - a) * τ (b - y) * τ (b - z)) ≤
      τ a * τ (b - a) * ((∑' y, G y * τ (b - y)) * B) := by
    intro a b
    have : ∀ y x z, G y * G (x - z) *
        (τ a * τ (a - x) * τ (b - a) * τ (b - y) * τ (b - z)) =
        (τ a * τ (b - a)) * ((G y * τ (b - y)) * (τ (a - x) * G (x - z) * τ (b - z))) := by
      intros; ring
    simp_rw [this]
    rw [fact3]
    exact mul_le_mul_right (mul_le_mul_right (bound_D τ G B hG hC a b) _) _
  calc _ ≤ ∑' a, ∑' b, τ a * τ (b - a) * ((∑' y, G y * τ (b - y)) * B) :=
        tsum_le_tsum fun a => tsum_le_tsum fun b => h1 a b
    _ = (∑' a, ∑' b, τ a * τ (b - a) * ∑' y, G y * τ (b - y)) * B := by
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun a => ?_
        rw [← ENNReal.tsum_mul_right]
        refine tsum_congr fun b => ?_
        ring
    _ ≤ (χ * B) * B := mul_le_mul_left (S1_bound τ G χ B hχ hC) _
    _ = _ := rfl

include hG hχ hC in
theorem shape3 : ∑' y, ∑' x, ∑' z, G y * G (x - z) * ∑' a, ∑' b,
    τ a * τ (a - y) * τ (b - a) * τ (b - x) * τ (b - z) ≤ χ * B * B := by
  simp_rw [← ENNReal.tsum_mul_left]
  rw [swap_abc]
  have h1 : ∀ a b, ∑' y, ∑' x, ∑' z, G y * G (x - z) *
      (τ a * τ (a - y) * τ (b - a) * τ (b - x) * τ (b - z)) ≤
      τ a * τ (b - a) * ((∑' y, G y * τ (a - y)) * B) := by
    intro a b
    have : ∀ y x z, G y * G (x - z) *
        (τ a * τ (a - y) * τ (b - a) * τ (b - x) * τ (b - z)) =
        (τ a * τ (b - a)) * ((G y * τ (a - y)) * (τ (b - x) * G (x - z) * τ (b - z))) := by
      intros; ring
    simp_rw [this]
    rw [fact3]
    exact mul_le_mul_right (mul_le_mul_right (bound_D τ G B hG hC b b) _) _
  have hb : ∀ a, ∑' b, τ (b - a) = χ := fun a => by
    rw [← hχ]; exact (Equiv.subRight a).tsum_eq τ
  calc _ ≤ ∑' a, ∑' b, τ a * τ (b - a) * ((∑' y, G y * τ (a - y)) * B) :=
        tsum_le_tsum fun a => tsum_le_tsum fun b => h1 a b
    _ = ∑' a, (τ a * ∑' y, G y * τ (a - y)) * (χ * B) := by
        refine tsum_congr fun a => ?_
        have : ∀ b, τ a * τ (b - a) * ((∑' y, G y * τ (a - y)) * B) =
            (τ a * ∑' y, G y * τ (a - y)) * B * τ (b - a) := by intro b; ring
        simp_rw [this, ENNReal.tsum_mul_left, hb]
        ring
    _ = (∑' a, τ a * ∑' y, G y * τ (a - y)) * (χ * B) := by rw [ENNReal.tsum_mul_right]
    _ ≤ B * (χ * B) := by
        refine mul_le_mul_left ?_ _
        refine le_trans (le_of_eq ?_) (bound_C τ G B hC 0)
        refine tsum_congr fun a => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        rw [add_zero]; ring
    _ = _ := by ring

end shapes

theorem core_enn {μ a : XX → ℝ} (hμ0 : ∀ x, 0 ≤ μ x) (hμ : Summable μ) (ha0 : ∀ x, 0 ≤ a x)
    (S : Finset XX) (haS : ∀ x ∉ S, a x = 0) (w : XX) :
    ∑' p, ∑' q, ENNReal.ofReal (μ p * μ q * a (w + p - q)) ≤
      ∫⁻ θ : TT, ‖∑' s, (a s : ℂ) * mFourier s θ‖ₑ * ENNReal.ofReal (‖ftr μ θ‖ ^ 2) := by
  refine le_trans (le_of_eq ?_) (core_real hμ0 hμ ha0 S haS w)
  have hz : Summable fun z : XX × XX => μ z.1 * μ z.2 := hμ.mul_of_nonneg hμ hμ0 hμ0
  have hg : Summable fun z : XX × XX => μ z.1 * μ z.2 * a (w + z.1 - z.2) := by
    refine Summable.of_nonneg_of_le (fun z => by
      have := hμ0 z.1; have := hμ0 z.2; have := ha0 (w + z.1 - z.2); positivity)
      (fun z => mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hμ0 _) (hμ0 _)))
      (hz.mul_right (∑ s ∈ S, a s))
    by_cases hm : w + z.1 - z.2 ∈ S
    · exact Finset.single_le_sum (f := a) (fun s _ => ha0 s) hm
    · rw [haS _ hm]; exact Finset.sum_nonneg fun s _ => ha0 s
  have hnn : ∀ p q, 0 ≤ μ p * μ q * a (w + p - q) := fun p q => by
    have := hμ0 p; have := hμ0 q; have := ha0 (w + p - q); positivity
  rw [ENNReal.ofReal_tsum_of_nonneg (fun p => tsum_nonneg fun q => hnn p q)
    (hg.prod)]
  refine tsum_congr fun p => ?_
  rw [ENNReal.ofReal_tsum_of_nonneg (fun q => hnn p q) (hg.prod_factor p)]

theorem twoPoint_eq_ofReal {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (x : XX) :
    twoPoint L β x = ENNReal.ofReal (chiReal L β * normalizedTwoPoint L β x) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hc := (chiReal_pos hβ').ne'
  rw [normalizedTwoPoint, mul_div_cancel₀ _ hc, ENNReal.ofReal_toReal (twoPoint_ne_top L β x)]

theorem ftr_norm_sq (L : ℕ) (β : ℝ≥0) (θ : TT) :
    ‖ftr (normalizedTwoPoint L β) θ‖ ^ 2 = phi L β θ ^ 2 := by
  have : ftr (normalizedTwoPoint L β) θ = phiHat L β θ := by
    simp [ftr, phiHat]
  rw [this, phiHat_eq_ofReal_phi, Complex.norm_real, Real.norm_eq_abs, sq_abs]

theorem core_tau {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {gt : XX → ℝ}
    (hgt0 : ∀ x, 0 ≤ gt x) (S : Finset XX) (hS : ∀ x ∉ S, gt x = 0) (w : XX) :
    ∑' p, ∑' q, twoPoint L β p * twoPoint L β q * ENNReal.ofReal (gt (w + p - q)) ≤
      ENNReal.ofReal (chiReal L β ^ 2) *
        ∫⁻ θ : TT, ‖∑' x, (gt x : ℂ) * mFourier x θ‖ₑ * ENNReal.ofReal (phi L β θ ^ 2) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hc := (chiReal_pos hβ').le
  have h := core_enn (μ := normalizedTwoPoint L β) (normalizedTwoPoint_nonneg L β)
    (summable_normalizedTwoPoint hβ) hgt0 S hS w
  simp_rw [ftr_norm_sq] at h
  have key : ∀ p q, twoPoint L β p * twoPoint L β q * ENNReal.ofReal (gt (w + p - q)) =
      ENNReal.ofReal (chiReal L β ^ 2) *
        ENNReal.ofReal (normalizedTwoPoint L β p * normalizedTwoPoint L β q * gt (w + p - q)) := by
    intro p q
    have h1 := normalizedTwoPoint_nonneg L β p
    have h2 := normalizedTwoPoint_nonneg L β q
    have h3 := hgt0 (w + p - q)
    rw [twoPoint_eq_ofReal hβ p, twoPoint_eq_ofReal hβ q, ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    ring
  simp_rw [key, ENNReal.tsum_mul_left]
  exact mul_le_mul_right h _

theorem tsum_image_add (A : Set XX) (x : XX) (f : XX → ℝ≥0∞) :
    ∑' v : ((· + x) '' A : Set XX), f v = ∑' v : A, f (v + x) := by
  classical
  rw [tsum_subtype ((· + x) '' A) f, tsum_subtype A fun v => f (v + x),
    ← (Equiv.addRight x).tsum_eq]
  refine tsum_congr fun v => ?_
  have hm : (v + x ∈ (· + x) '' A) ↔ v ∈ A := by simp
  simp only [Set.indicator_apply, Equiv.coe_addRight, hm]

/-- The pair-energy sum over a set. -/
noncomputable def sE (G : XX → ℝ≥0∞) (A : Set XX) : ℝ≥0∞ := ∑' x : A, ∑' y : A, G (x - y)

/-- The rooted functional whose uniform-vertex average is the squared energy. -/
noncomputable def rootF (G : XX → ℝ≥0∞) (c2 : ℝ≥0∞) (p : Set XX × XX) : ℝ≥0∞ :=
  c2 * (p.1.encard : ℝ≥0∞)⁻¹ * (∑' y : p.1, G (p.2 - y)) * sE G p.1

theorem rootF_invariant (G : XX → ℝ≥0∞) (c2 : ℝ≥0∞) (A : Set XX) (w x : XX) :
    rootF G c2 ((· + x) '' A, w + x) = rootF G c2 (A, w) := by
  have hE : ((· + x) '' A : Set XX).encard = A.encard :=
    (add_left_injective x).encard_image A
  have h1 : ∑' y : ((· + x) '' A : Set XX), G (w + x - y) = ∑' y : A, G (w - y) := by
    rw [tsum_image_add A x (fun v => G (w + x - v))]
    simp only [add_sub_add_right_eq_sub]
  have h2 : sE G ((· + x) '' A) = sE G A := by
    unfold sE
    rw [tsum_image_add (f := fun u => ∑' y : ((· + x) '' A : Set XX), G (u - y))]
    refine tsum_congr fun u => ?_
    rw [tsum_image_add A x (fun v => G ((u : XX) + x - v))]
    simp only [add_sub_add_right_eq_sub]
  simp only [rootF, hE, h1, h2]

open scoped Classical in
theorem expand_sE (K : Set XX) (G : XX → ℝ≥0∞) :
    (∑' y : K, G (0 - y)) * sE G K = ∑' y, ∑' x, ∑' z, G (0 - y) * G (x - z) *
      (if y ∈ K ∧ x ∈ K ∧ z ∈ K then 1 else 0) := by
  have e1 : ∑' y : K, G (0 - y) = ∑' y, if y ∈ K then G (0 - y) else 0 := by
    rw [tsum_subtype K fun y => G (0 - y)]
    simp only [Set.indicator_apply]
  have e2 : sE G K = ∑' x, ∑' z, if x ∈ K ∧ z ∈ K then G (x - z) else 0 := by
    unfold sE
    rw [tsum_subtype K fun x => ∑' z : K, G (x - z)]
    refine tsum_congr fun x => ?_
    by_cases hx : x ∈ K
    · rw [Set.indicator_of_mem hx, tsum_subtype K fun z => G (x - z)]
      refine tsum_congr fun z => ?_
      simp only [Set.indicator_apply, hx, true_and]
    · rw [Set.indicator_of_notMem hx]
      simp [hx]
  rw [e1, e2, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun y => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun z => ?_
  by_cases hy : y ∈ K <;> by_cases hx : x ∈ K <;> by_cases hz : z ∈ K <;> simp [hy, hx, hz]

open scoped Classical in
theorem reroot {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) (G : XX → ℝ≥0∞)
    (c2 : ℝ≥0∞) :
    ∫⁻ p, rootF G c2 p ∂rootedLaw L β =
      (c2 * ∑' y, ∑' x, ∑' z, G (0 - y) * G (x - z) *
        percolationMeasure L β {ω | y ∈ cluster ω 0 ∧ x ∈ cluster ω 0 ∧ z ∈ cluster ω 0}) /
        susceptibility L β := by
  rw [lintegral_rootedLaw_of_invariant hβ (rootF G c2) (fun A w x => rootF_invariant G c2 A w x)]
  congr 1
  have hm : ∀ y x z : XX, MeasurableSet {ω : Bond → Bool |
      y ∈ cluster ω 0 ∧ x ∈ cluster ω 0 ∧ z ∈ cluster ω 0} := fun y x z =>
    (measurableSet_mem_cluster y).inter ((measurableSet_mem_cluster x).inter
      (measurableSet_mem_cluster z))
  have hf : ∀ y x z : XX, Measurable fun ω : Bond → Bool =>
      G (0 - y) * G (x - z) * (if y ∈ cluster ω 0 ∧ x ∈ cluster ω 0 ∧ z ∈ cluster ω 0
        then (1 : ℝ≥0∞) else 0) := fun y x z =>
    measurable_const.mul (Measurable.ite (hm y x z) measurable_const measurable_const)
  calc ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) * rootF G c2 (cluster ω 0, 0) ∂percolationMeasure L β
      = ∫⁻ ω, c2 * ∑' y, ∑' x, ∑' z, G (0 - y) * G (x - z) *
          (if y ∈ cluster ω 0 ∧ x ∈ cluster ω 0 ∧ z ∈ cluster ω 0 then 1 else 0)
          ∂percolationMeasure L β := by
        refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
        have h0 : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 :=
          (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
        dsimp only
        rw [← expand_sE, rootF]
        calc _ = c2 * (((cluster ω 0).encard : ℝ≥0∞) * ((cluster ω 0).encard : ℝ≥0∞)⁻¹) *
              ((∑' y : cluster ω 0, G (0 - y)) * sE G (cluster ω 0)) := by ring
          _ = _ := by rw [ENNReal.mul_inv_cancel h0 h, mul_one]
    _ = c2 * ∑' y, ∑' x, ∑' z, G (0 - y) * G (x - z) *
          percolationMeasure L β {ω | y ∈ cluster ω 0 ∧ x ∈ cluster ω 0 ∧ z ∈ cluster ω 0} := by
        rw [lintegral_const_mul _ (Measurable.tsum fun y => Measurable.tsum fun x =>
          Measurable.tsum fun z => hf y x z)]
        congr 1
        rw [lintegral_tsum fun y => (Measurable.tsum fun x =>
          Measurable.tsum fun z => hf y x z).aemeasurable]
        refine tsum_congr fun y => ?_
        rw [lintegral_tsum fun x => (Measurable.tsum fun z => hf y x z).aemeasurable]
        refine tsum_congr fun x => ?_
        rw [lintegral_tsum fun z => (hf y x z).aemeasurable]
        refine tsum_congr fun z => ?_
        rw [lintegral_const_mul _ (Measurable.ite (hm y x z) measurable_const measurable_const)]
        congr 1
        rw [← lintegral_indicator_one (hm y x z)]
        refine lintegral_congr fun ω => ?_
        simp [Set.indicator_apply]

theorem energy_pointwise {gt : XX → ℝ} (hgt0 : ∀ x, 0 ≤ gt x) (C : ℝ) (A : Set XX)
    (hfin : (A.encard : ℝ≥0∞) ≠ ⊤) (hne : (A.encard : ℝ≥0∞) ≠ 0) :
    ENNReal.ofReal ((C * (((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A,
        gt ((x : XX) - y))) ^ 2) =
      (A.encard : ℝ≥0∞)⁻¹ * ∑' w : A, rootF (fun x => ENNReal.ofReal (gt x))
        (ENNReal.ofReal (C ^ 2)) (A, w) := by
  have hA : A.Finite := Set.encard_ne_top_iff.1 (by simpa using hfin)
  have : Finite A := hA.to_subtype
  set N : ℝ := (A.encard : ℝ≥0∞).toReal with hN
  have hNpos : 0 < N := ENNReal.toReal_pos hne hfin
  have hNE : (A.encard : ℝ≥0∞) = ENNReal.ofReal N := (ENNReal.ofReal_toReal hfin).symm
  set s : ℝ := ∑' x : A, ∑' y : A, gt ((x : XX) - y) with hs
  have hs0 : 0 ≤ s := tsum_nonneg fun x => tsum_nonneg fun y => hgt0 _
  have hsE : sE (fun x => ENNReal.ofReal (gt x)) A = ENNReal.ofReal s := by
    unfold sE
    rw [hs, ENNReal.ofReal_tsum_of_nonneg (fun x => tsum_nonneg fun y => hgt0 _)
      (Summable.of_finite)]
    refine tsum_congr fun x => ?_
    rw [ENNReal.ofReal_tsum_of_nonneg (fun y => hgt0 _) (Summable.of_finite)]
  have hsum : ∑' w : A, ∑' y : A, ENNReal.ofReal (gt ((w : XX) - y)) = ENNReal.ofReal s := hsE
  have hR : ∑' w : A, rootF (fun x => ENNReal.ofReal (gt x)) (ENNReal.ofReal (C ^ 2)) (A, w) =
      ENNReal.ofReal (C ^ 2) * (A.encard : ℝ≥0∞)⁻¹ * ENNReal.ofReal s * ENNReal.ofReal s := by
    simp only [rootF, hsE]
    calc ∑' w : A, ENNReal.ofReal (C ^ 2) * (A.encard : ℝ≥0∞)⁻¹ *
          (∑' y : A, ENNReal.ofReal (gt ((w : XX) - y))) * ENNReal.ofReal s
        = ∑' w : A, (ENNReal.ofReal (C ^ 2) * (A.encard : ℝ≥0∞)⁻¹ * ENNReal.ofReal s) *
          (∑' y : A, ENNReal.ofReal (gt ((w : XX) - y))) := tsum_congr fun w => by ring
      _ = _ := by rw [ENNReal.tsum_mul_left, hsum]
  rw [hR, hNE, ← ENNReal.ofReal_inv_of_pos hNpos]
  have hNi : 0 ≤ N⁻¹ := inv_nonneg.2 hNpos.le
  rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_mul (by positivity)]
  rw [← ENNReal.ofReal_mul hNi]
  congr 1
  ring

theorem vb_eq_rooted {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {gt : XX → ℝ}
    (hgt0 : ∀ x, 0 ≤ gt x) (C : ℝ) :
    volumeBiased L β (fun A => ENNReal.ofReal ((C * (((A.encard : ℝ≥0∞).toReal)⁻¹ *
        ∑' x : A, ∑' y : A, gt ((x : XX) - y))) ^ 2)) =
      ∫⁻ p, rootF (fun x => ENNReal.ofReal (gt x)) (ENNReal.ofReal (C ^ 2)) p ∂rootedLaw L β := by
  rw [lintegral_rootedLaw_eq_volumeBiased hβ]
  unfold volumeBiased
  congr 1
  refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω h => ?_)
  have h0 : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  simp only
  rw [energy_pointwise hgt0 C _ h h0]

theorem finite_big {g : XX → ℝ} (hg2 : Summable fun x => g x ^ 2) {c : ℝ} (hc : 0 < c) :
    {x | c < |g x|}.Finite := by
  have h := hg2.tendsto_cofinite_zero
  have h2 : ∀ᶠ x in Filter.cofinite, g x ^ 2 < c ^ 2 :=
    h.eventually (gt_mem_nhds (by positivity))
  refine (Filter.eventually_cofinite.1 h2).subset fun x hx hx2 => ?_
  have : |g x| < c := abs_lt_of_sq_lt_sq hx2 hc.le
  exact absurd hx (not_lt.2 this.le)

theorem closeAt_empty (ω : Bond → Bool) : closeAt ∅ ω = ω := by
  funext e
  simp [closeAt]

theorem rooted_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {gt : XX → ℝ}
    (hgt0 : ∀ x, 0 ≤ gt x) (hev : ∀ x, gt (-x) = gt x) (S : Finset XX)
    (hS : ∀ x ∉ S, gt x = 0) (c2 : ℝ≥0∞) :
    ∫⁻ p, rootF (fun x => ENNReal.ofReal (gt x)) c2 p ∂rootedLaw L β ≤
      3 * c2 * (ENNReal.ofReal (chiReal L β ^ 2) *
          ∫⁻ θ : TT, ‖∑' x, (gt x : ℂ) * mFourier x θ‖ₑ * ENNReal.ofReal (phi L β θ ^ 2)) *
        (ENNReal.ofReal (chiReal L β ^ 2) *
          ∫⁻ θ : TT, ‖∑' x, (gt x : ℂ) * mFourier x θ‖ₑ * ENNReal.ofReal (phi L β θ ^ 2)) := by
  set G : XX → ℝ≥0∞ := fun x => ENNReal.ofReal (gt x) with hGdef
  set B : ℝ≥0∞ := ENNReal.ofReal (chiReal L β ^ 2) *
    ∫⁻ θ : TT, ‖∑' x, (gt x : ℂ) * mFourier x θ‖ₑ * ENNReal.ofReal (phi L β θ ^ 2) with hB
  have hG : ∀ x, G (-x) = G x := fun x => by simp only [hGdef, hev]
  have hχ : ∑' x, twoPoint L β x = susceptibility L β := tsum_twoPoint L β
  have hC : ∀ w, ∑' p, ∑' q, twoPoint L β p * twoPoint L β q * G (w + p - q) ≤ B :=
    fun w => core_tau hβ hgt0 S hS w
  have hfin : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hne : susceptibility L β ≠ 0 :=
    (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
  rw [reroot hβ]
  have hsig : ∑' y, ∑' x, ∑' z, G (0 - y) * G (x - z) *
      percolationMeasure L β {ω | y ∈ cluster ω 0 ∧ x ∈ cluster ω 0 ∧ z ∈ cluster ω 0} ≤
      3 * (susceptibility L β * B * B) := by
    have h1 : ∀ y x z : XX, percolationMeasure L β {ω | y ∈ cluster ω 0 ∧ x ∈ cluster ω 0 ∧
        z ∈ cluster ω 0} ≤ ∑' a, ∑' b,
        (twoPoint L β a * twoPoint L β (a - z) * twoPoint L β (b - a) * twoPoint L β (b - y) *
            twoPoint L β (b - x) +
          twoPoint L β a * twoPoint L β (a - x) * twoPoint L β (b - a) * twoPoint L β (b - y) *
            twoPoint L β (b - z) +
          twoPoint L β a * twoPoint L β (a - y) * twoPoint L β (b - a) * twoPoint L β (b - x) *
            twoPoint L β (b - z)) := by
      intro y x z
      have h := (tree_graph_bounds L β ∅).2.2 0 y x z
      simp only [Auxiliary18.closeAt_empty, sub_zero] at h
      exact h
    calc _ ≤ ∑' y, ∑' x, ∑' z, G y * G (x - z) * ∑' a, ∑' b,
          (twoPoint L β a * twoPoint L β (a - z) * twoPoint L β (b - a) * twoPoint L β (b - y) *
              twoPoint L β (b - x) +
            twoPoint L β a * twoPoint L β (a - x) * twoPoint L β (b - a) * twoPoint L β (b - y) *
              twoPoint L β (b - z) +
            twoPoint L β a * twoPoint L β (a - y) * twoPoint L β (b - a) * twoPoint L β (b - x) *
              twoPoint L β (b - z)) := by
          refine tsum_le_tsum fun y => tsum_le_tsum fun x => tsum_le_tsum fun z => ?_
          rw [zero_sub, hG]
          exact mul_le_mul_right (h1 y x z) _
      _ = (∑' y, ∑' x, ∑' z, G y * G (x - z) * ∑' a, ∑' b,
            twoPoint L β a * twoPoint L β (a - z) * twoPoint L β (b - a) * twoPoint L β (b - y) *
              twoPoint L β (b - x)) +
          (∑' y, ∑' x, ∑' z, G y * G (x - z) * ∑' a, ∑' b,
            twoPoint L β a * twoPoint L β (a - x) * twoPoint L β (b - a) * twoPoint L β (b - y) *
              twoPoint L β (b - z)) +
          (∑' y, ∑' x, ∑' z, G y * G (x - z) * ∑' a, ∑' b,
            twoPoint L β a * twoPoint L β (a - y) * twoPoint L β (b - a) * twoPoint L β (b - x) *
              twoPoint L β (b - z)) := by
          simp only [tsum_add, mul_add]
      _ ≤ susceptibility L β * B * B + susceptibility L β * B * B +
          susceptibility L β * B * B :=
          add_le_add (add_le_add (shape1 _ G _ B hG hχ hC) (shape2 _ G _ B hG hχ hC))
            (shape3 _ G _ B hG hχ hC)
      _ = _ := by ring
  calc _ ≤ (c2 * (3 * (susceptibility L β * B * B))) / susceptibility L β := by
        gcongr
    _ = 3 * c2 * B * B := by
        have : susceptibility L β * (susceptibility L β)⁻¹ = 1 := ENNReal.mul_inv_cancel hne hfin
        calc c2 * (3 * (susceptibility L β * B * B)) / susceptibility L β =
            3 * c2 * B * B * (susceptibility L β * (susceptibility L β)⁻¹) := by
              rw [div_eq_mul_inv]; ring
          _ = _ := by rw [this, mul_one]

theorem pow_tsum {ι : Type*} (f : ι → ℝ≥0∞) (n : ℕ) :
    (∑' i, f i) ^ n = ∑' v : Fin n → ι, ∏ i, f (v i) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', ih, ← ENNReal.tsum_mul_right]
    simp_rw [← ENNReal.tsum_mul_left]
    rw [← tsum_prod, ← (Fin.consEquiv (fun _ : Fin (n + 1) => ι)).tsum_eq]
    refine tsum_congr fun p => ?_
    simp [Fin.prod_univ_succ, Fin.consEquiv]

open scoped Classical in
/-- Counting a vertex and `n` marked vertices of a set. -/
theorem encard_mul_pow_tsum {X : Type*} (A : Set X) (g : X → ℝ≥0∞) (n : ℕ) :
    (A.encard : ℝ≥0∞) * (∑' v : A, g v) ^ n =
      ∑' x, ∑' v : Fin n → X, (∏ i, g (v i)) *
        (if ∀ i : Fin (n + 1), (Fin.cons x v : Fin (n + 1) → X) i ∈ A then 1 else 0) := by
  classical
  have h1 : (A.encard : ℝ≥0∞) = ∑' x, A.indicator (fun _ => (1 : ℝ≥0∞)) x := by
    rw [← ENNReal.tsum_set_one, tsum_subtype A fun _ => (1 : ℝ≥0∞)]
  have h2 : (∑' v : A, g v) = ∑' v, A.indicator g v := tsum_subtype A g
  rw [h1, h2, pow_tsum, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [← ENNReal.tsum_mul_left]
  refine tsum_congr fun v => ?_
  have hc : (∀ i : Fin (n + 1), (Fin.cons x v : Fin (n + 1) → X) i ∈ A) ↔
      x ∈ A ∧ ∀ i, v i ∈ A := by
    simp [Fin.forall_fin_succ]
  have hp : ∏ i, A.indicator g (v i) = (∏ i, g (v i)) * if ∀ i, v i ∈ A then 1 else 0 := by
    by_cases hv : ∀ i, v i ∈ A
    · rw [Finset.prod_congr rfl fun i _ => Set.indicator_of_mem (hv i) g]
      simp [hv]
    · obtain ⟨i, hi⟩ := not_forall.1 hv
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (Set.indicator_of_notMem hi g)]
      simp only [hv, ↓reduceIte, mul_zero]
  rw [hp]
  by_cases hx : x ∈ A <;> by_cases hv : ∀ i, v i ∈ A
  · have h3 := hc.2 ⟨hx, hv⟩
    simp only [hv, h3, Set.indicator_of_mem hx]
    simp
  · have h3 : ¬ ∀ i : Fin (n + 1), (Fin.cons x v : Fin (n + 1) → X) i ∈ A :=
      fun h => hv (hc.1 h).2
    simp only [hv, h3, ↓reduceIte]
    simp
  · have h3 : ¬ ∀ i : Fin (n + 1), (Fin.cons x v : Fin (n + 1) → X) i ∈ A :=
      fun h => hx (hc.1 h).1
    simp only [h3, ↓reduceIte, Set.indicator_of_notMem hx]
    simp
  · have h3 : ¬ ∀ i : Fin (n + 1), (Fin.cons x v : Fin (n + 1) → X) i ∈ A :=
      fun h => hx (hc.1 h).1
    simp only [h3, ↓reduceIte, Set.indicator_of_notMem hx]
    simp

theorem measurableSet_all_mem {k : ℕ} (y : Fin k → Fin 6 → ℤ) :
    MeasurableSet {ω : Bond → Bool | ∀ i, y i ∈ cluster ω 0} := by
  have : {ω : Bond → Bool | ∀ i, y i ∈ cluster ω 0} =
      ⋂ i, {ω : Bond → Bool | y i ∈ cluster ω 0} := by
    ext ω; simp
  rw [this]
  exact MeasurableSet.iInter fun i => measurableSet_mem_cluster (y i)

end Auxiliary18
end Z6
