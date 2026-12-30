/-
Parts of this file are adapted, with changes, from:
* TauCeti/Analysis/Fourier/Kronecker.lean
  Copyright (c) 2026 The Tau Ceti contributors. Apache License 2.0.
* lean/Z6/Analysis/BoxFourier.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/Analysis/BoxFourierGap.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/Analysis/BoxFourierSmall.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/Analysis/BoxWalkFourier.lean (perclib_research)
  Author: Tom Hutchcroft.
* lean/Z6/Analysis/BoxWalkHeatKernel.lean (perclib_research)
  Author: Tom Hutchcroft.
See NOTICE.
-/
module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec8
public import Z6.Foundations.EntryParameters
public import Z6.Proofs.EntryWalkHeatKernelAux
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-! # Heat-kernel and Fourier bounds for the spread-out walk -/

open Filter MeasureTheory UnitAddTorus Finset
open scoped DiscreteConvolution NNReal ENNReal Topology

public section

noncomputable section

namespace Z6

namespace Auxiliary1099

/-- The `n`-step mass of the walk, computed with finite sums over the box. -/
def mass (L : ℕ) : ℕ → (Fin 6 → ℤ) → ℝ
  | 0, z => if z = 0 then 1 else 0
  | n + 1, z => ∑ y ∈ box L, entryJ L * mass L n (z - y)

theorem entryJ_pos (L : ℕ) (hL : 1 ≤ L) : 0 < entryJ L := by
  have := two_L_pow_ge L hL
  rw [entryJ, rangeCount_cast]
  have : (0 : ℝ) < (2 * (L : ℝ) + 1) ^ 6 - 1 := by linarith
  positivity

theorem mass_nonneg (L : ℕ) (hL : 1 ≤ L) (n : ℕ) (z : Fin 6 → ℤ) : 0 ≤ mass L n z := by
  induction n generalizing z with
  | zero => unfold mass; split_ifs <;> norm_num
  | succ n ih =>
    unfold mass
    exact sum_nonneg fun y _ => mul_nonneg (entryJ_pos L hL).le (ih _)

/-- Additive convolution in `ℝ≥0∞` as an unrestricted sum. -/
theorem addConv_eq_tsum (f g : (Fin 6 → ℤ) → ℝ≥0∞) (z : Fin 6 → ℤ) :
    (f ⋆ᵣ₊ g) z = ∑' y, f y * g (z - y) := by
  rw [DiscreteConvolution.addRingConvolution_apply]
  let e : (Fin 6 → ℤ) ≃ DiscreteConvolution.addFiber z :=
    { toFun := fun y => ⟨(y, z - y), by simp [DiscreteConvolution.mem_addFiber]⟩
      invFun := fun ab => ab.1.1
      left_inv := fun y => rfl
      right_inv := fun ab => by
        obtain ⟨⟨a, b⟩, h⟩ := ab
        have h' : a + b = z := DiscreteConvolution.mem_addFiber.mp h
        apply Subtype.ext
        simp only
        rw [← h']
        simp }
  rw [← e.tsum_eq]
  rfl

theorem jpow_eq_mass (L : ℕ) (hL : 1 ≤ L) (n : ℕ) (z : Fin 6 → ℤ) :
    ((fun f : (Fin 6 → ℤ) → ℝ≥0∞ => (fun z => ENNReal.ofReal (interaction L z)) ⋆ᵣ₊ f)^[n]
      (fun z => if z = 0 then 1 else 0)) z = ENNReal.ofReal (mass L n z) := by
  induction n generalizing z with
  | zero =>
    simp only [Function.iterate_zero, id_eq, mass]
    split_ifs <;> simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', addConv_eq_tsum]
    simp only [ih]
    rw [tsum_eq_sum (s := box L)]
    · rw [mass, ENNReal.ofReal_sum_of_nonneg]
      · apply Finset.sum_congr rfl
        intro y hy
        simp only [interaction_eq_box, hy, ite_true]
        rw [ENNReal.ofReal_mul (entryJ_pos L hL).le]
      · exact fun y _ => mul_nonneg (entryJ_pos L hL).le (mass_nonneg L hL n _)
    · intro y hy
      simp [interaction_eq_box, hy]

/-- The symbol as a finite sum over the box. -/
def jh (L : ℕ) (θ : UnitAddTorus (Fin 6)) : ℂ := ∑ y ∈ box L, (entryJ L : ℂ) * mFourier y θ

theorem jhat_eq_jh (L : ℕ) (θ : UnitAddTorus (Fin 6)) :
    (∑' z, (interaction L z : ℂ) * mFourier z θ) = jh L θ := by
  unfold jh
  rw [tsum_eq_sum (s := box L)]
  · apply Finset.sum_congr rfl
    intro z hz
    simp [interaction_eq_box, hz]
  · intro z hz
    simp [interaction_eq_box, hz]

theorem continuous_jh (L : ℕ) : Continuous (jh L) := by
  unfold jh
  fun_prop

theorem integrable_cont {f : UnitAddTorus (Fin 6) → ℂ} (hf : Continuous f) :
    Integrable f (volume : Measure (UnitAddTorus (Fin 6))) :=
  hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

theorem integral_mFourier' (n : Fin 6 → ℤ) :
    ∫ x : UnitAddTorus (Fin 6), mFourier n x = if n = 0 then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp orthonormal_mFourier) 0 n
  simp only [ContinuousMap.inner_toLp, mFourier_zero, ContinuousMap.one_apply, map_one,
    mul_one, eq_comm (a := (0 : Fin 6 → ℤ))] at h
  rw [TauCeti.UnitAddTorus.volume_eq_pi_haarAddCircle, ← h]
  rfl

theorem integral_mFourier_neg' (z : Fin 6 → ℤ) :
    (∫ θ : UnitAddTorus (Fin 6), mFourier (-z) θ) = if z = 0 then 1 else 0 := by
  rw [integral_mFourier']
  simp

theorem inversion (L : ℕ) (n : ℕ) (z : Fin 6 → ℤ) :
    (∫ θ : UnitAddTorus (Fin 6), mFourier (-z) θ * jh L θ ^ n) = (mass L n z : ℂ) := by
  induction n generalizing z with
  | zero => simpa [mass, apply_ite] using integral_mFourier_neg' z
  | succ n ih =>
    calc
      _ = ∫ θ : UnitAddTorus (Fin 6), ∑ y ∈ box L,
          (entryJ L : ℂ) * (mFourier (-(z - y)) θ * jh L θ ^ n) := by
        apply integral_congr_ae
        filter_upwards with θ
        rw [pow_succ, ← mul_assoc]
        change (_ * jh L θ ^ n) * (∑ y ∈ box L, (entryJ L : ℂ) * mFourier y θ) = _
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y _
        rw [show -(z - y) = -z + y by abel, mFourier_add]
        ring
      _ = ∑ y ∈ box L, (entryJ L : ℂ) *
          ∫ θ : UnitAddTorus (Fin 6), mFourier (-(z - y)) θ * jh L θ ^ n := by
        rw [integral_finsetSum]
        · simp_rw [integral_const_mul]
        · intro y _
          exact (integrable_cont (by have := continuous_jh L; fun_prop)).const_mul _
      _ = _ := by
        simp only [ih, mass]
        push_cast
        rfl

theorem mass_le (L : ℕ) (hL : 1 ≤ L) (n : ℕ) (z : Fin 6 → ℤ) :
    mass L n z ≤ ∫ θ : UnitAddTorus (Fin 6), ‖jh L θ‖ ^ n := by
  have h := inversion L n z
  have hnorm (θ : UnitAddTorus (Fin 6)) : ‖mFourier (-z) θ‖ = 1 := by
    simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe,
      Finset.prod_const_one]
  calc mass L n z = ‖((mass L n z : ℝ) : ℂ)‖ := by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (mass_nonneg L hL n z)]
    _ = ‖∫ θ : UnitAddTorus (Fin 6), mFourier (-z) θ * jh L θ ^ n‖ := by rw [h]
    _ ≤ ∫ θ : UnitAddTorus (Fin 6), ‖mFourier (-z) θ * jh L θ ^ n‖ := norm_integral_le_integral_norm _
    _ = _ := by
      simp only [norm_mul, norm_pow, hnorm, one_mul]

theorem card_box (L : ℕ) : (box L).card = rangeCount L := by
  have h0 : (0 : Fin 6 → ℤ) ∈ Fintype.piFinset fun _ : Fin 6 => Icc (-(L : ℤ)) L := by
    simp [Fintype.mem_piFinset]
  rw [box, Finset.card_erase_of_mem h0, Fintype.card_piFinset]
  simp only [Int.card_Icc, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  rw [rangeCount]
  congr 2
  omega

theorem integral_sq_jh (L : ℕ) (hL : 1 ≤ L) :
    (∫ θ : UnitAddTorus (Fin 6), ‖jh L θ‖ ^ 2) = entryJ L := by
  have hj := entryJ_pos L hL
  have hD : (rangeCount L : ℝ) * entryJ L = 1 := by
    rw [entryJ]
    have : (0 : ℝ) < rangeCount L := by
      have := two_L_pow_ge L hL
      rw [rangeCount_cast]; linarith
    field_simp
  apply Complex.ofReal_injective
  rw [← integral_complex_ofReal]
  have h1 : ∀ θ : UnitAddTorus (Fin 6), (((‖jh L θ‖ ^ 2 : ℝ)) : ℂ) =
      ∑ y ∈ box L, ∑ w ∈ box L, ((entryJ L : ℂ) * entryJ L) * mFourier (y - w) θ := by
    intro θ
    have : (((‖jh L θ‖ ^ 2 : ℝ)) : ℂ) = jh L θ * (starRingEnd ℂ) (jh L θ) := by
      rw [Complex.mul_conj']
      push_cast; rfl
    rw [this]
    unfold jh
    rw [map_sum, Finset.sum_mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    apply Finset.sum_congr rfl
    intro w _
    rw [map_mul, Complex.conj_ofReal, ← mFourier_neg, sub_eq_add_neg, mFourier_add]
    ring
  simp_rw [h1]
  rw [integral_finsetSum _ (fun y _ => integrable_finsetSum _ (fun w _ => by
    exact (integrable_cont (by fun_prop)).const_mul _))]
  have h2 : ∀ y ∈ box L, (∫ θ : UnitAddTorus (Fin 6),
      ∑ w ∈ box L, ((entryJ L : ℂ) * entryJ L) * mFourier (y - w) θ) = (entryJ L : ℂ) * entryJ L := by
    intro y hy
    rw [integral_finsetSum _ (fun w _ => (integrable_cont (by fun_prop)).const_mul _)]
    simp_rw [integral_const_mul, integral_mFourier', sub_eq_zero]
    rw [Finset.sum_eq_single y]
    · simp
    · intro w _ hw; simp [Ne.symm hw]
    · intro h; exact absurd hy h
  rw [Finset.sum_congr rfl h2, Finset.sum_const, card_box, nsmul_eq_mul]
  have : ((rangeCount L : ℂ) * (entryJ L : ℂ) * entryJ L) = entryJ L := by
    have := congrArg (fun r : ℝ => (r : ℂ) * entryJ L) hD
    simpa using this
  rw [← mul_assoc]; exact this

theorem exists_lift (θ : UnitAddTorus (Fin 6)) :
    ∃ x : Fin 6 → ℝ, (∀ i, |x i| ≤ 1 / 2) ∧ (θ = fun i => (x i : UnitAddCircle)) ∧
      ∀ i, ‖θ i‖ = |x i| := by
  have hx i : (AddCircle.equivIoc 1 (-1 / 2) (θ i) : ℝ) ∈ Set.Ioc (-1 / 2 : ℝ) (-1 / 2 + 1) :=
    (AddCircle.equivIoc 1 (-1 / 2) (θ i)).2
  refine ⟨fun i => (AddCircle.equivIoc 1 (-1 / 2) (θ i) : ℝ), ?_, ?_, ?_⟩
  · intro i
    have := hx i
    rw [abs_le]
    constructor <;> linarith [this.1, this.2]
  · funext i
    exact (AddCircle.coe_equivIoc (p := 1) (a := -1 / 2)).symm
  · intro i
    have h1 : |(AddCircle.equivIoc 1 (-1 / 2) (θ i) : ℝ)| ≤ 1 / 2 := by
      have := hx i
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]
    have h2 := (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := (AddCircle.equivIoc 1 (-1 / 2) (θ i) : ℝ))
      one_ne_zero).2 (by simpa using h1)
    rw [← h2, AddCircle.coe_equivIoc]

theorem norm_le_half' (t : UnitAddCircle) : ‖t‖ ≤ 1 / 2 := by
  obtain ⟨x, hx, hxt, hn⟩ := exists_lift (fun _ : Fin 6 => t)
  rw [hn 0]; exact hx 0

theorem jh_eq_jr (L : ℕ) (hL : 1 ≤ L) (θ : UnitAddTorus (Fin 6)) :
    jh L θ = ((jr L (fun i => 2 * Real.pi * ‖θ i‖) : ℝ) : ℂ) := by
  obtain ⟨x, hx, hxt, hn⟩ := exists_lift θ
  have h1 : jh L θ = ((jr L (fun i => 2 * Real.pi * x i) : ℝ) : ℂ) := by
    rw [← jhat_eq_jh]
    conv_lhs => rw [hxt]
    exact jhat_lift L hL x
  have : ∀ i, dir L (2 * Real.pi * x i) = dir L (2 * Real.pi * ‖θ i‖) := by
    intro i
    rw [hn i, ← dir_abs L (2 * Real.pi * x i), abs_mul, abs_of_pos (by positivity : 0 < 2 * Real.pi)]
  have h2 : jr L (fun i => 2 * Real.pi * x i) = jr L (fun i => 2 * Real.pi * ‖θ i‖) := by
    unfold jr
    simp only [this]
  rw [h1, h2]

theorem integral_circle_norm (φ : ℝ → ℝ) :
    (∫ t : UnitAddCircle, φ ‖t‖) = ∫ x in (-1 / 2 : ℝ)..(1 / 2), φ |x| := by
  have h := UnitAddCircle.intervalIntegral_preimage (-1 / 2) (fun t => φ ‖t‖)
  rw [← h, show (-1 / 2 + 1 : ℝ) = 1 / 2 by norm_num]
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le (by norm_num)] at hx
  have hx' : |x| ≤ 1 / 2 := abs_le.mpr ⟨by linarith [hx.1], hx.2⟩
  have := (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) (x := x) one_ne_zero).2 (by simpa using hx')
  simp only
  rw [this]

theorem integral_gauss_circle (b : ℝ) (hb : 0 < b) :
    (∫ t : UnitAddCircle, Real.exp (-b * ‖t‖ ^ 2)) ≤ Real.sqrt (Real.pi / b) := by
  rw [integral_circle_norm (fun u => Real.exp (-b * u ^ 2))]
  simp only [sq_abs]
  rw [intervalIntegral.integral_of_le (by norm_num), ← integral_gaussian]
  exact setIntegral_le_integral (integrable_exp_neg_mul_sq hb)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)

private theorem abs_dir_le_inv (L : ℕ) (x : ℝ) (hx0 : 0 < x) (hx : x ≤ 1 / 2) :
    |dir L (2 * Real.pi * x)| ≤ 1 / ((2 * (L : ℝ) + 1) * (2 * x)) := by
  have hw : 0 < 2 * (L : ℝ) + 1 := by positivity
  have hsin : 2 * x ≤ Real.sin (Real.pi * x) := by
    have := Real.mul_le_sin (x := Real.pi * x) (by positivity) (by nlinarith [Real.pi_pos])
    have h2 : 2 / Real.pi * (Real.pi * x) = 2 * x := by field_simp
    linarith
  have hpos : 0 < Real.sin (Real.pi * x) := lt_of_lt_of_le (by positivity) hsin
  have hh : 2 * Real.pi * x / 2 = Real.pi * x := by ring
  rw [dir_eq_sin_div L _ (by rw [hh]; exact hpos.ne'), hh, abs_div, abs_mul, abs_of_pos hw,
    abs_of_pos hpos]
  rw [div_le_div_iff₀ (mul_pos hw hpos) (by positivity)]
  have := Real.abs_sin_le_one ((2 * (L : ℝ) + 1) * (2 * Real.pi * x) / 2)
  nlinarith [mul_le_mul_of_nonneg_left hsin hw.le,
    mul_le_mul_of_nonneg_right this (by positivity : 0 ≤ (2 * (L : ℝ) + 1) * (2 * x))]

theorem integral_dir_circle (L : ℕ) :
    (∫ t : UnitAddCircle, |dir L (2 * Real.pi * ‖t‖)|) ≤
      (1 + Real.log (2 * (L : ℝ) + 1)) / (2 * (L : ℝ) + 1) := by
  set N : ℝ := 2 * (L : ℝ) + 1 with hN
  have hN1 : 1 ≤ N := by rw [hN]; have : (0 : ℝ) ≤ L := Nat.cast_nonneg L; linarith
  have hNpos : 0 < N := by linarith
  rw [integral_circle_norm (fun u => |dir L (2 * Real.pi * u)|)]
  set φ : ℝ → ℝ := fun u => |dir L (2 * Real.pi * u)| with hφ
  have hcont : Continuous φ := by
    simp only [hφ, dir]
    fun_prop
  have hint : ∀ a b : ℝ, IntervalIntegrable (fun x => φ |x|) MeasureTheory.volume a b :=
    fun a b => (hcont.comp continuous_abs).intervalIntegrable a b
  have hsplit : ∫ x in (-1 / 2 : ℝ)..(1 / 2), φ |x| =
      (∫ x in (0:ℝ)..(1 / 2), φ x) + ∫ x in (0:ℝ)..(1 / 2), φ x := by
    rw [← intervalIntegral.integral_add_adjacent_intervals (hint (-1 / 2) 0) (hint 0 (1 / 2))]
    have h1 : ∫ x in (-1 / 2 : ℝ)..0, φ |x| = ∫ x in (0:ℝ)..(1 / 2), φ |x| := by
      have := intervalIntegral.integral_comp_neg (a := (0:ℝ)) (b := 1 / 2) (fun x => φ |x|)
      rw [show (-(1 / 2) : ℝ) = -1 / 2 by norm_num, neg_zero] at this
      simp only [abs_neg] at this
      exact this.symm
    have h2 : ∫ x in (0:ℝ)..(1 / 2), φ |x| = ∫ x in (0:ℝ)..(1 / 2), φ x := by
      apply intervalIntegral.integral_congr
      intro x hx
      rw [Set.uIcc_of_le (by norm_num)] at hx
      simp only [abs_of_nonneg hx.1]
    rw [h1, h2]
  rw [hsplit]
  set a : ℝ := 1 / (2 * N) with ha
  have ha0 : 0 < a := by positivity
  have ha1 : a ≤ 1 / 2 := by
    rw [ha, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hφc : ∀ a b : ℝ, IntervalIntegrable φ MeasureTheory.volume a b :=
    fun a b => hcont.intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hφc 0 a) (hφc a (1 / 2))]
  have hA : ∫ x in (0:ℝ)..a, φ x ≤ a := by
    calc ∫ x in (0:ℝ)..a, φ x ≤ ∫ x in (0:ℝ)..a, (1 : ℝ) := by
          apply intervalIntegral.integral_mono_on ha0.le (hφc 0 a) (by simp)
          intro x _
          exact abs_dir_le_one L _
      _ = a := by simp
  have hB : ∫ x in a..(1 / 2 : ℝ), φ x ≤ (1 / (2 * N)) * Real.log N := by
    calc ∫ x in a..(1 / 2 : ℝ), φ x ≤ ∫ x in a..(1 / 2 : ℝ), (1 / (2 * N)) * x⁻¹ := by
          apply intervalIntegral.integral_mono_on ha1 (hφc a _)
          · apply ContinuousOn.intervalIntegrable
            apply ContinuousOn.mul continuousOn_const
            apply ContinuousOn.inv₀ continuousOn_id
            intro x hx
            rw [Set.uIcc_of_le ha1] at hx
            exact (lt_of_lt_of_le ha0 hx.1).ne'
          · intro x hx
            have hx0 : 0 < x := lt_of_lt_of_le ha0 hx.1
            have := abs_dir_le_inv L x hx0 hx.2
            calc φ x ≤ 1 / (N * (2 * x)) := this
              _ = 1 / (2 * N) * x⁻¹ := by field_simp
      _ = (1 / (2 * N)) * Real.log N := by
          rw [intervalIntegral.integral_const_mul, integral_inv_of_pos ha0 (by norm_num)]
          congr 2
          rw [ha]
          field_simp
  have : (a + (1 / (2 * N)) * Real.log N) * 2 = (1 + Real.log N) / N := by
    rw [ha]; field_simp
  rw [← this]
  linarith

theorem norm_jh_eq (L : ℕ) (hL : 1 ≤ L) (θ : UnitAddTorus (Fin 6)) :
    ‖jh L θ‖ = |jr L (fun i => 2 * Real.pi * ‖θ i‖)| := by
  rw [jh_eq_jr L hL, Complex.norm_real, Real.norm_eq_abs]

theorem continuous_norm_jh (L : ℕ) : Continuous fun θ => ‖jh L θ‖ := (continuous_jh L).norm

theorem abs_jr_le (L : ℕ) (hL : 1 ≤ L) (s : Fin 6 → ℝ) :
    |jr L s| ≤ ((2 * (L : ℝ) + 1) ^ 6 * ∏ i, |dir L (s i)| + 1) / ((2 * (L : ℝ) + 1) ^ 6 - 1) := by
  have hA := two_L_pow_ge L hL
  have hpos : 0 < (2 * (L : ℝ) + 1) ^ 6 - 1 := by linarith
  unfold jr
  rw [abs_div, abs_of_pos hpos]
  apply div_le_div_of_nonneg_right _ hpos.le
  calc |(2 * (L : ℝ) + 1) ^ 6 * ∏ i, dir L (s i) - 1|
      ≤ |(2 * (L : ℝ) + 1) ^ 6 * ∏ i, dir L (s i)| + |(1 : ℝ)| := abs_sub _ _
    _ = _ := by rw [abs_mul, Finset.abs_prod, abs_of_pos (by linarith : (0 : ℝ) < (2 * (L : ℝ) + 1) ^ 6)]; simp

theorem integral_norm_jh_le (L : ℕ) (hL : 1 ≤ L) :
    (∫ θ : UnitAddTorus (Fin 6), ‖jh L θ‖) ≤ 2 * entryJ L * entryR L ^ 6 := by
  set N : ℝ := 2 * (L : ℝ) + 1 with hN
  have hA := two_L_pow_ge L hL
  have hpos : 0 < N ^ 6 - 1 := by rw [hN]; linarith
  have hNpos : 0 < N := by rw [hN]; positivity
  set H : UnitAddCircle → ℝ := fun t => |dir L (2 * Real.pi * ‖t‖)| with hH
  have hHc : Continuous H := by simp only [hH, dir]; fun_prop
  have hH0 : ∀ t, 0 ≤ H t := fun t => abs_nonneg _
  have hprod : ∫ θ : UnitAddTorus (Fin 6), ∏ i, H (θ i) = (∫ t, H t) ^ 6 := by
    have := integral_fintype_prod_volume_eq_pow (ι := Fin 6) (E := UnitAddCircle) H
    simpa using this
  have hI0 : 0 ≤ ∫ t, H t := integral_nonneg hH0
  have hI : ∫ t, H t ≤ (1 + Real.log N) / N := integral_dir_circle L
  have hint : Integrable (fun θ : UnitAddTorus (Fin 6) => ∏ i, H (θ i)) := by
    exact (Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _))
  have hmono : (∫ θ : UnitAddTorus (Fin 6), ‖jh L θ‖) ≤
      ∫ θ : UnitAddTorus (Fin 6), (N ^ 6 * ∏ i, H (θ i) + 1) / (N ^ 6 - 1) := by
    apply integral_mono ((continuous_norm_jh L).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _))
    · exact ((hint.const_mul _).add (integrable_const _)).div_const _
    · intro θ
      simp only
      rw [norm_jh_eq L hL]
      exact abs_jr_le L hL _ |>.trans_eq (by simp [hH, hN])
  refine hmono.trans ?_
  rw [integral_div, integral_add (hint.const_mul _) (integrable_const _), integral_const_mul,
    hprod]
  simp only [integral_const, probReal_univ, smul_eq_mul, one_mul]
  have hlogN : 0 ≤ Real.log N := Real.log_nonneg (by rw [hN]; have : (0:ℝ) ≤ L := Nat.cast_nonneg L; linarith)
  have h6 : (∫ t, H t) ^ 6 ≤ ((1 + Real.log N) / N) ^ 6 := pow_le_pow_left₀ hI0 hI 6
  have hR : 1 + Real.log N ≤ entryR L := by
    have hD : N ≤ ((rangeCount L : ℕ) : ℝ) := by
      rw [rangeCount_cast]
      have : N ^ 6 - 1 - N ≥ 0 := by
        have h3 : (3 : ℝ) ≤ N := by rw [hN]; have : (1 : ℝ) ≤ L := by exact_mod_cast hL
                                    linarith
        have h5 : (3 : ℝ) ^ 5 ≤ N ^ 5 := pow_le_pow_left₀ (by norm_num) h3 5
        nlinarith [mul_le_mul_of_nonneg_left h5 hNpos.le]
      linarith
    rw [entryR, entryJ, inv_inv]
    have := Real.log_le_log hNpos hD
    linarith
  have hR1 : 1 ≤ 1 + Real.log N := by linarith
  have hnum : N ^ 6 * ((1 + Real.log N) / N) ^ 6 + 1 ≤ 2 * entryR L ^ 6 := by
    rw [div_pow, ← mul_div_assoc, mul_comm, mul_div_assoc, div_self (by positivity), mul_one]
    have : (1 + Real.log N) ^ 6 ≤ entryR L ^ 6 := pow_le_pow_left₀ (by linarith) hR 6
    have h1 : (1 : ℝ) ≤ entryR L ^ 6 := one_le_pow₀ (by linarith)
    linarith
  have hj : entryJ L = (N ^ 6 - 1)⁻¹ := by rw [entryJ, rangeCount_cast]
  rw [hj, show 2 * (N ^ 6 - 1)⁻¹ * entryR L ^ 6 = (2 * entryR L ^ 6) / (N ^ 6 - 1) by field_simp]
  apply div_le_div_of_nonneg_right _ hpos.le
  calc N ^ 6 * (∫ t, H t) ^ 6 + 1 ≤ N ^ 6 * ((1 + Real.log N) / N) ^ 6 + 1 := by
        have := mul_le_mul_of_nonneg_left h6 (by positivity : 0 ≤ N ^ 6)
        linarith
    _ ≤ _ := hnum

theorem envelope (L : ℕ) (hL : 1 ≤ L) (m : ℕ) (θ : UnitAddTorus (Fin 6)) :
    ‖jh L θ‖ ^ (m + 2) ≤
      ∏ i, Real.exp (-(((m : ℝ) + 2) * (L : ℝ) ^ 2 * ((2 * Real.pi) ^ 2 / 24)) * ‖θ i‖ ^ 2) +
        (1 - 1 / 16000) ^ m * ‖jh L θ‖ ^ 2 := by
  set s : Fin 6 → ℝ := fun i => 2 * Real.pi * ‖θ i‖ with hs
  have hsπ : ∀ i, |s i| ≤ Real.pi := by
    intro i
    have h := norm_le_half' (θ i)
    rw [hs]
    simp only
    rw [abs_of_nonneg (by positivity)]
    nlinarith [Real.pi_pos]
  have hG : 0 ≤ ∏ i, Real.exp (-(((m : ℝ) + 2) * (L : ℝ) ^ 2 * ((2 * Real.pi) ^ 2 / 24)) * ‖θ i‖ ^ 2) :=
    prod_nonneg fun _ _ => (Real.exp_pos _).le
  have hF : ‖jh L θ‖ = |jr L s| := norm_jh_eq L hL θ
  have hF0 : 0 ≤ ‖jh L θ‖ := norm_nonneg _
  by_cases hsm : ∀ i, |s i| * (L : ℝ) ≤ 1
  · obtain ⟨h0, h1⟩ := jr_small L hL s hsm
    have hF' : ‖jh L θ‖ = jr L s := by rw [hF, abs_of_nonneg h0]
    have h2 := pow_le_pow_left₀ h0 h1 (m + 2)
    have he : Real.exp ((-(L : ℝ) ^ 2 / 24) * ∑ i, s i ^ 2) ^ (m + 2) =
        ∏ i, Real.exp (-(((m : ℝ) + 2) * (L : ℝ) ^ 2 * ((2 * Real.pi) ^ 2 / 24)) * ‖θ i‖ ^ 2) := by
      rw [← Real.exp_nat_mul, ← Real.exp_sum]
      congr 1
      simp only [Finset.mul_sum, hs]
      apply Finset.sum_congr rfl
      intro i _
      push_cast
      ring
    rw [hF']
    rw [hF'] at *
    refine (h2.trans_eq he).trans ?_
    exact le_add_of_nonneg_right (mul_nonneg (pow_nonneg (by norm_num) _) (sq_nonneg _))
  · push Not at hsm
    obtain ⟨i, hi⟩ := hsm
    have hgap := jr_far L hL s hsπ i hi.le
    have h2 : ‖jh L θ‖ ≤ 1 - 1 / 16000 := by rw [hF]; exact hgap
    rw [pow_add]
    exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hF0 h2 m) (sq_nonneg _)).trans
      (le_add_of_nonneg_left hG)

theorem integral_pow_le (L : ℕ) (hL : 1 ≤ L) (m : ℕ) :
    (∫ θ : UnitAddTorus (Fin 6), ‖jh L θ‖ ^ (m + 2)) ≤
      (Real.pi / (((m : ℝ) + 2) * (L : ℝ) ^ 2 * ((2 * Real.pi) ^ 2 / 24))) ^ 3 +
        (1 - 1 / 16000) ^ m * entryJ L := by
  set b : ℝ := ((m : ℝ) + 2) * (L : ℝ) ^ 2 * ((2 * Real.pi) ^ 2 / 24) with hb
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hbpos : 0 < b := by rw [hb]; positivity
  set g : UnitAddCircle → ℝ := fun t => Real.exp (-b * ‖t‖ ^ 2) with hg
  have hgc : Continuous g := by simp only [hg]; fun_prop
  have hprod : ∫ θ : UnitAddTorus (Fin 6), ∏ i, g (θ i) = (∫ t, g t) ^ 6 := by
    have := integral_fintype_prod_volume_eq_pow (ι := Fin 6) (E := UnitAddCircle) g
    simpa using this
  have hI0 : 0 ≤ ∫ t, g t := integral_nonneg fun t => (Real.exp_pos _).le
  have hI : ∫ t, g t ≤ Real.sqrt (Real.pi / b) := integral_gauss_circle b hbpos
  have hint : Integrable (fun θ : UnitAddTorus (Fin 6) => ∏ i, g (θ i)) :=
    Continuous.integrable_of_hasCompactSupport (by fun_prop) (HasCompactSupport.of_compactSpace _)
  have hint2 : Integrable (fun θ : UnitAddTorus (Fin 6) => ‖jh L θ‖ ^ 2) :=
    Continuous.integrable_of_hasCompactSupport ((continuous_norm_jh L).pow 2)
      (HasCompactSupport.of_compactSpace _)
  calc (∫ θ : UnitAddTorus (Fin 6), ‖jh L θ‖ ^ (m + 2))
      ≤ ∫ θ : UnitAddTorus (Fin 6), (∏ i, g (θ i) + (1 - 1 / 16000) ^ m * ‖jh L θ‖ ^ 2) :=
        integral_mono (Continuous.integrable_of_hasCompactSupport
          ((continuous_norm_jh L).pow _) (HasCompactSupport.of_compactSpace _))
          (hint.add (hint2.const_mul _)) (fun θ => envelope L hL m θ)
    _ = (∫ t, g t) ^ 6 + (1 - 1 / 16000) ^ m * entryJ L := by
        rw [integral_add hint (hint2.const_mul _), integral_const_mul, hprod, integral_sq_jh L hL]
    _ ≤ _ := by
        have h1 : (∫ t, g t) ^ 6 ≤ Real.sqrt (Real.pi / b) ^ 6 := pow_le_pow_left₀ hI0 hI 6
        have h2 : Real.sqrt (Real.pi / b) ^ 6 = (Real.pi / b) ^ 3 := by
          rw [show (6 : ℕ) = 2 * 3 from rfl, pow_mul, Real.sq_sqrt (by positivity)]
        linarith

theorem mass_one_le (L : ℕ) (hL : 1 ≤ L) (z : Fin 6 → ℤ) : mass L 1 z ≤ entryJ L := by
  have hj := (entryJ_pos L hL).le
  have h : mass L 1 z = ∑ y ∈ box L, if z = y then entryJ L else 0 := by
    show ∑ y ∈ box L, entryJ L * (if z - y = 0 then 1 else 0) = _
    apply Finset.sum_congr rfl
    intro y _
    simp [sub_eq_zero]
  rw [h, Finset.sum_ite_eq]
  split_ifs
  · exact le_rfl
  · exact hj

theorem range_pow_le (L : ℕ) (hL : 1 ≤ L) :
    (2 * (L : ℝ) + 1) ^ 6 - 1 ≤ 729 * (L : ℝ) ^ 6 := by
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have h : 2 * (L : ℝ) + 1 ≤ 3 * L := by linarith
  have := pow_le_pow_left₀ (by positivity) h 6
  have e : ((3 : ℝ) * L) ^ 6 = 729 * (L : ℝ) ^ 6 := by ring
  linarith

theorem heat_kernel_bound :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ L : ℕ, 1 ≤ L → ∀ n : ℕ, 1 ≤ n → ∀ z : Fin 6 → ℤ,
      mass L n z ≤ C * entryJ L / (n : ℝ) ^ 3 := by
  set a : ℝ := (2 * Real.pi) ^ 2 / 24 with ha
  have hapos : 0 < a := by rw [ha]; positivity
  set K : ℝ := (Real.pi / a) ^ 3 * 729 with hK
  set ρ : ℝ := 1 - 1 / 16000 with hρ
  have hρ0 : 0 < ρ := by rw [hρ]; norm_num
  set B : ℝ := (∑' n : ℕ, (n : ℝ) ^ 3 * ρ ^ n) / ρ ^ 2 with hB
  have hg := summable_pow_mul_geometric_of_norm_lt_one 3
    (by rw [hρ]; norm_num [Real.norm_eq_abs] : ‖ρ‖ < 1)
  have hBm (m : ℕ) : ρ ^ m * ((m : ℝ) + 2) ^ 3 ≤ B := by
    apply (le_div_iff₀ (sq_pos_of_pos hρ0)).2
    have h := hg.le_tsum (m + 2) (fun n _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _)
      (pow_nonneg hρ0.le _))
    simpa only [Nat.cast_add, Nat.cast_ofNat, pow_add, mul_assoc, mul_left_comm, mul_comm] using h
  have hK0 : 0 ≤ K := by rw [hK]; positivity
  have hB0 : 0 ≤ B := by
    have := hBm 0
    have h2 : (0 : ℝ) < ((0 : ℕ) : ℝ) + 2 := by norm_num
    have : 0 ≤ ρ ^ 0 * ((0 : ℝ) + 2) ^ 3 := by positivity
    have := hBm 0
    simp at this
    linarith
  refine ⟨max 1 (K + B), le_max_left _ _, fun L hL n hn z => ?_⟩
  have hj := entryJ_pos L hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  obtain _ | _ | m := n
  · omega
  · simp only [Nat.zero_add, Nat.cast_one, one_pow, div_one]
    exact (mass_one_le L hL z).trans (le_mul_of_one_le_left hj.le (le_max_left _ _))
  · have hN : 0 < (m : ℝ) + 2 := by positivity
    have hnear : (Real.pi / (((m : ℝ) + 2) * (L : ℝ) ^ 2 * a)) ^ 3 * ((m : ℝ) + 2) ^ 3 ≤
        K * entryJ L := by
      have hD : (1 : ℝ) / (L : ℝ) ^ 6 ≤ 729 * entryJ L := by
        have h1 := range_pow_le L hL
        have hrc : entryJ L = ((2 * (L : ℝ) + 1) ^ 6 - 1)⁻¹ := by rw [entryJ, rangeCount_cast]
        have hpos : 0 < (2 * (L : ℝ) + 1) ^ 6 - 1 := by
          have := two_L_pow_ge L hL; linarith
        rw [hrc, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) hpos]
        linarith
      calc (Real.pi / (((m : ℝ) + 2) * (L : ℝ) ^ 2 * a)) ^ 3 * ((m : ℝ) + 2) ^ 3
          = (Real.pi / a) ^ 3 * (1 / (L : ℝ) ^ 6) := by field_simp
        _ ≤ (Real.pi / a) ^ 3 * (729 * entryJ L) :=
          mul_le_mul_of_nonneg_left hD (by positivity)
        _ = K * entryJ L := by rw [hK]; ring
    have hfar : ρ ^ m * entryJ L * ((m : ℝ) + 2) ^ 3 ≤ B * entryJ L := by
      have := mul_le_mul_of_nonneg_right (hBm m) hj.le
      nlinarith [this]
    have h : mass L (m + 1 + 1) z ≤ _ := (mass_le L hL (m + 1 + 1) z).trans (integral_pow_le L hL m)
    have hcast : ((m + 1 + 1 : ℕ) : ℝ) = (m : ℝ) + 2 := by push_cast; ring
    rw [← ha, ← hρ] at h
    rw [hcast, le_div_iff₀ (by positivity)]
    have h3 : 0 ≤ ((m : ℝ) + 2) ^ 3 := by positivity
    have := mul_le_mul_of_nonneg_right h h3
    have e : (max 1 (K + B)) * entryJ L ≥ (K + B) * entryJ L :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hj.le
    rw [add_mul] at this
    have h4 := add_le_add hnear hfar
    have h5 : (K + B) * entryJ L = K * entryJ L + B * entryJ L := add_mul _ _ _
    exact this.trans (h4.trans (by rw [← h5]; exact e))

theorem tfn_sq (θ : UnitAddTorus (Fin 6)) :
    torusFreqNorm θ ^ 2 = ∑ i, (2 * Real.pi * ‖θ i‖) ^ 2 := by
  unfold torusFreqNorm
  rw [mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem d_eq (L : ℕ) (hL : 1 ≤ L) (θ : UnitAddTorus (Fin 6)) :
    1 - (∑' z, (interaction L z : ℂ) * mFourier z θ).re = 1 - jr L (fun i => 2 * Real.pi * ‖θ i‖) := by
  rw [jhat_eq_jh, jh_eq_jr L hL, Complex.ofReal_re]

theorem sπ (θ : UnitAddTorus (Fin 6)) (i : Fin 6) : |2 * Real.pi * ‖θ i‖| ≤ Real.pi := by
  have h := norm_le_half' (θ i)
  rw [abs_of_nonneg (by positivity)]
  nlinarith [Real.pi_pos]

theorem abs_le_tfn (θ : UnitAddTorus (Fin 6)) (i : Fin 6) :
    |2 * Real.pi * ‖θ i‖| ≤ torusFreqNorm θ := by
  have h1 : (2 * Real.pi * ‖θ i‖) ^ 2 ≤ torusFreqNorm θ ^ 2 := by
    rw [tfn_sq]
    exact Finset.single_le_sum (f := fun i => (2 * Real.pi * ‖θ i‖) ^ 2) (fun i _ => sq_nonneg _)
      (mem_univ i)
  have h0 : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
  exact abs_le_of_sq_le_sq h1 h0

theorem d_small (L : ℕ) (hL : 1 ≤ L) (θ : UnitAddTorus (Fin 6))
    (h : torusFreqNorm θ ≤ 1 / (L : ℝ)) :
    (1 / 16000) * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤
        1 - (∑' z, (interaction L z : ℂ) * mFourier z θ).re ∧
      1 - (∑' z, (interaction L z : ℂ) * mFourier z θ).re ≤ (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 := by
  rw [d_eq L hL]
  set s : Fin 6 → ℝ := fun i => 2 * Real.pi * ‖θ i‖ with hs
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hsm : ∀ i, |s i| * (L : ℝ) ≤ 1 := by
    intro i
    have := (abs_le_tfn θ i).trans h
    rw [le_div_iff₀ hLpos] at this
    exact this
  have hsq : torusFreqNorm θ ^ 2 = ∑ i, s i ^ 2 := tfn_sq θ
  have hLt : (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ 1 := by
    have h0 : 0 ≤ torusFreqNorm θ := by unfold torusFreqNorm; positivity
    have := mul_le_mul_of_nonneg_left h hLpos.le
    rw [mul_one_div_cancel hLpos.ne'] at this
    have := pow_le_pow_left₀ (by positivity) this 2
    nlinarith [this]
  obtain ⟨hP1, hP2⟩ := prod_dir_small L s hsm
  have hb := fun i => dir_bounds_of_small L (s i) (hsm i)
  have hdb := d_bounds L hL s
  constructor
  · have hx : (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 / 24 ≤ 1 := by linarith
    have := exp_neg_ge ((L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 / 24) (by positivity) hx
    have e : Real.exp ((-(L : ℝ) ^ 2 / 24) * ∑ i, s i ^ 2) =
        Real.exp (-((L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 / 24)) := by
      rw [← hsq]; congr 1; ring
    rw [e] at hP2
    have hpos : 0 ≤ (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 := by positivity
    linarith [hdb.1]
  · have h1 := one_sub_prod_le univ (fun i => dir L (s i)) (fun i => by linarith [(hb i).1])
      (fun i => (le_abs_self _).trans (abs_dir_le_one L _))
    have h2 : ∑ i, (1 - dir L (s i)) ≤ ∑ i : Fin 6, (L : ℝ) ^ 2 * s i ^ 2 / 3 :=
      sum_le_sum fun i _ => one_sub_dir_le L hL _
    have h3 : ∑ i : Fin 6, (L : ℝ) ^ 2 * s i ^ 2 / 3 = (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 / 3 := by
      rw [hsq, Finset.mul_sum, Finset.sum_div]
    rw [h3] at h2
    have hpos : 0 ≤ (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 := by positivity
    nlinarith [h1, h2, hdb.2]

theorem d_far (L : ℕ) (hL : 1 ≤ L) (θ : UnitAddTorus (Fin 6))
    (h : 1 / (L : ℝ) ≤ torusFreqNorm θ) :
    1 / 16000 ≤ 1 - (∑' z, (interaction L z : ℂ) * mFourier z θ).re := by
  rw [d_eq L hL]
  set s : Fin 6 → ℝ := fun i => 2 * Real.pi * ‖θ i‖ with hs
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hsπ : ∀ i, |s i| ≤ Real.pi := fun i => sπ θ i
  have hsq : torusFreqNorm θ ^ 2 = ∑ i, s i ^ 2 := tfn_sq θ
  have hdb := d_bounds L hL s
  by_cases hsm : ∀ i, |s i| * (L : ℝ) < 1
  · have hsm' : ∀ i, |s i| * (L : ℝ) ≤ 1 := fun i => (hsm i).le
    obtain ⟨hP1, hP2⟩ := prod_dir_small L s hsm'
    have hLt : 1 ≤ (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 := by
      have := mul_le_mul_of_nonneg_left h hLpos.le
      rw [mul_one_div_cancel hLpos.ne'] at this
      nlinarith [this]
    have e : Real.exp ((-(L : ℝ) ^ 2 / 24) * ∑ i, s i ^ 2) =
        Real.exp (-((L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 / 24)) := by
      rw [← hsq]; congr 1; ring
    rw [e] at hP2
    have h1 := Real.exp_le_exp.mpr (show -((L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 / 24) ≤ -(1 / 24 : ℝ) by
      linarith)
    have h2 := exp_neg_ge (1 / 24) (by norm_num) (by norm_num)
    linarith [hdb.1]
  · push Not at hsm
    obtain ⟨i, hi⟩ := hsm
    have := prod_dir_le_of_far L hL s hsπ i hi
    linarith [hdb.1]

theorem entryR_ge_one (L : ℕ) (hL : 1 ≤ L) : 1 ≤ entryR L := by
  have h := two_mul_le_rangeCount L
  have h1 : (1 : ℝ) ≤ (rangeCount L : ℝ) := by exact_mod_cast (by omega : 1 ≤ rangeCount L)
  rw [entryR, entryJ, inv_inv]
  have := Real.log_nonneg h1
  linarith

end Auxiliary1099

/-- Haar probability on the unit torus is the normalized Fourier integration measure. -/
theorem entry_walk_heat_kernel :
    ∃ C c radius : ℝ, 0 < C ∧ 0 < c ∧ 0 < radius ∧
      ∀ L : ℕ, 1 ≤ L →
        let J := fun z => ENNReal.ofReal (interaction L z)
        let atom : (Fin 6 → ℤ) → ℝ≥0∞ := fun z => if z = 0 then 1 else 0
        let Jpow (n : ℕ) := ((fun f => J ⋆ᵣ₊ f)^[n]) atom
        let Jhat (θ : UnitAddTorus (Fin 6)) := ∑' z, (interaction L z : ℂ) * mFourier z θ
        let d θ := 1 - (Jhat θ).re
        (∀ n : ℕ, 1 ≤ n → (⨆ z, Jpow n z) ≤
          ENNReal.ofReal (C * entryJ L / (n : ℝ) ^ 3)) ∧
        Integrable (fun θ => ‖Jhat θ‖) volume ∧
        (∫ θ, ‖Jhat θ‖) ≤ C * entryJ L * entryR L ^ 6 ∧
        (∀ θ, torusFreqNorm θ ≤ radius / L →
          c * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 ≤ d θ ∧
          d θ ≤ C * (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2) ∧
        (∀ θ, radius / L ≤ torusFreqNorm θ → c ≤ d θ) := by
  obtain ⟨C0, hC0, hH⟩ := Auxiliary1099.heat_kernel_bound
  refine ⟨max C0 2, 1 / 16000, 1, by positivity, by norm_num, by norm_num, ?_⟩
  intro L hL
  dsimp only
  have hj := Auxiliary1099.entryJ_pos L hL
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hLpos : (0 : ℝ) < L := by linarith
  have hCmax : C0 ≤ max C0 2 := le_max_left _ _
  have hJh (θ : UnitAddTorus (Fin 6)) :
      (∑' z, (interaction L z : ℂ) * mFourier z θ) = Auxiliary1099.jh L θ := Auxiliary1099.jhat_eq_jh L θ
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro n hn
    apply iSup_le
    intro z
    rw [Auxiliary1099.jpow_eq_mass L hL n z]
    apply ENNReal.ofReal_le_ofReal
    refine (hH L hL n hn z).trans ?_
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_right hCmax hj.le
  · simp only [hJh]
    exact Auxiliary1099.integrable_cont (Auxiliary1099.continuous_jh L) |>.norm
  · simp only [hJh]
    refine (Auxiliary1099.integral_norm_jh_le L hL).trans ?_
    have h1 : (0 : ℝ) ≤ entryJ L * entryR L ^ 6 := by
      have : 0 ≤ entryR L := by
        have := Auxiliary1099.entryR_ge_one L hL
        linarith
      positivity
    nlinarith [le_max_right C0 2]
  · intro θ hθ
    have := Auxiliary1099.d_small L hL θ (by simpa using hθ)
    refine ⟨this.1, this.2.trans ?_⟩
    have hp : 0 ≤ (L : ℝ) ^ 2 * torusFreqNorm θ ^ 2 := by positivity
    nlinarith [le_max_right C0 2, hC0]
  · intro θ hθ
    exact Auxiliary1099.d_far L hL θ (by simpa using hθ)

end Z6
