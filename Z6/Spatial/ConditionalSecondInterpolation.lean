module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Defs.Entry
import Z6.Analysis.Interpolation
import Z6.Defs.Sec5
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Spatial.ConditionalSecondInterpolationAux

/-!
# Conditional second moment by interpolation

This uses pointwise smoothness of the transforms and recovers the full second moment by a
supremum.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

private abbrev Site := Fin 6 → ℤ

private lemma volumeBiased_finLift_tsum {L : ℕ} {b : ℝ≥0}
    (hb : (b : ℝ≥0∞) < criticalIntensity L) :
    ∃ w : Finset Site → ℝ≥0∞, (∀ A, w A ≠ ⊤) ∧
      ∀ f : Finset Site → ℝ≥0∞, volumeBiased L b (finLift f) = ∑' A, w A * f A := by
  let w (A : Finset Site) :=
    percolationMeasure L b {ω | cluster ω 0 = (A : Set Site)} *
      (A.card : ℝ≥0∞) / susceptibility L b
  refine ⟨w, fun A => ?_, fun f => ?_⟩
  · have hm : percolationMeasure L b {ω | cluster ω 0 = (A : Set Site)} ≤ 1 := prob_le_one
    have hχ : susceptibility L b ≠ 0 := (zero_lt_one.trans_le (one_le_susceptibility L b)).ne'
    dsimp only [w]
    finiteness
  · rw [volumeBiased_eq_tsum hb, div_eq_mul_inv, ← ENNReal.tsum_mul_right]
    apply tsum_congr
    intro A
    rw [finLift_coe, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
    simp only [w, div_eq_mul_inv]
    ac_rfl

private noncomputable def weightedPack {α : Type} (S : Finset α) (w : α → ℝ≥0∞)
    (g : α → ℂ) : PiLp 2 (fun _ : S => ℂ) :=
  WithLp.toLp 2 fun a : S => Real.sqrt (w a).toReal • g a

private lemma weightedPack_contDiff {α : Type} (S : Finset α) (w : α → ℝ≥0∞)
    (f : α → ℝ → ℂ) (hf : ∀ a, ContDiff ℝ ((24 : ℕ) : WithTop ℕ∞) (f a)) :
    ContDiff ℝ ((24 : ℕ) : WithTop ℕ∞) (fun r => weightedPack S w fun a => f a r) := by
  apply (PiLp.continuousLinearEquiv 2 ℝ (fun _ : S => ℂ)).symm.contDiff.comp
  apply contDiff_pi.mpr
  intro a
  exact (hf a).const_smul (Real.sqrt (w a).toReal)

private lemma weightedPack_norm {α : Type} (S : Finset α) (w : α → ℝ≥0∞)
    (hw : ∀ a, w a ≠ ⊤) (g : α → ℂ) :
    ENNReal.ofReal (‖weightedPack S w g‖ ^ 2) = ∑ a ∈ S, w a * ‖g a‖ₑ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _),
    ← Finset.sum_coe_sort S (fun a => w a * ‖g a‖ₑ ^ 2)]
  apply Finset.sum_congr rfl
  intro a _
  change ENNReal.ofReal (‖Real.sqrt (w a).toReal • g a‖ ^ 2) = _
  rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _), mul_pow,
    Real.sq_sqrt ENNReal.toReal_nonneg, ENNReal.ofReal_mul ENNReal.toReal_nonneg,
    ENNReal.ofReal_toReal (hw a), ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

private lemma weightedPack_deriv {α : Type} (S : Finset α) (w : α → ℝ≥0∞)
    (f : α → ℝ → ℂ) (hf : ∀ a, ContDiff ℝ ((24 : ℕ) : WithTop ℕ∞) (f a))
    {n : ℕ} (hn : n ≤ 24) (r : ℝ) :
    iteratedDeriv n (fun x => weightedPack S w fun a => f a x) r =
      weightedPack S w (fun a => iteratedDeriv n (f a) r) := by
  let F (x : ℝ) := weightedPack S w fun a => f a x
  have hF := weightedPack_contDiff S w f hf
  apply PiLp.ext
  intro a
  let P := PiLp.proj (p := 2) (𝕜 := ℝ) (β := fun _ : S => ℂ) a
  change P (iteratedDeriv n F r) = _
  have hn' : (n : WithTop ℕ∞) ≤ (24 : ℕ) := by exact_mod_cast hn
  have hmap : iteratedDeriv n (P ∘ F) r = P (iteratedDeriv n F r) := by
    rw [iteratedDeriv_eq_iteratedFDeriv, P.iteratedFDeriv_comp_left hF.contDiffAt hn']
    rfl
  rw [← hmap]
  change iteratedDeriv n (Real.sqrt (w a).toReal • f a) r =
    Real.sqrt (w a).toReal • iteratedDeriv n (f a) r
  exact iteratedDeriv_const_smul ((hf a).contDiffAt.of_le hn') _

private lemma interpolation_weighted :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {α : Type} (w : α → ℝ≥0∞) (f : α → ℝ → ℂ) (ε K : ℝ),
      (∀ a, w a ≠ ⊤) → 0 ≤ ε → 0 ≤ K →
      (∀ a, ContDiff ℝ ((24 : ℕ) : WithTop ℕ∞) (f a)) →
      (∀ r ∈ Set.Icc (-1 : ℝ) 1, (∑' a, w a * ‖f a r‖ₑ ^ 2) ≤ ENNReal.ofReal (ε ^ 2)) →
      (∀ r ∈ Set.Icc (-1 : ℝ) 1,
        (∑' a, w a * ‖iteratedDeriv 24 (f a) r‖ₑ ^ 2) ≤ ENNReal.ofReal (K ^ 2)) →
      (∑' a, w a * ‖iteratedDeriv 2 (f a) 0‖ₑ ^ 2) ≤
        ENNReal.ofReal ((C * (ε + ε ^ (11 / 12 : ℝ) * K ^ (1 / 12 : ℝ))) ^ 2) := by
  obtain ⟨C, hC⟩ := interpolation_bound.{0} (m := 12) (by decide)
  refine ⟨|C|, abs_nonneg C, fun {α} w f ε K hw hε hK hf hsmall hlarge => ?_⟩
  rw [tsum_eq_iSup_sum]
  apply iSup_le
  intro S
  let F (r : ℝ) := weightedPack S w fun a => f a r
  have hF := weightedPack_contDiff S w f hf
  have hU : UniqueDiffOn ℝ (Set.Icc (-1 : ℝ) 1) :=
    uniqueDiffOn_Icc (by norm_num)
  have hw24 (r : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
      iteratedDerivWithin 24 F (Set.Icc (-1) 1) r = iteratedDeriv 24 F r :=
    iteratedDerivWithin_eq_iteratedDeriv hU hF.contDiffAt hr
  have hw2 : iteratedDerivWithin 2 F (Set.Icc (-1) 1) 0 = iteratedDeriv 2 F 0 :=
    iteratedDerivWithin_eq_iteratedDeriv hU (hF.contDiffAt.of_le (by norm_num))
      (by constructor <;> norm_num)
  have bound (g : α → ℂ) {B : ℝ} (hB : 0 ≤ B)
      (hg : (∑' a, w a * ‖g a‖ₑ ^ 2) ≤ ENNReal.ofReal (B ^ 2)) : ‖weightedPack S w g‖ ≤ B := by
    have hsq : ‖weightedPack S w g‖ ^ 2 ≤ B ^ 2 := by
      apply (ENNReal.ofReal_le_ofReal_iff (sq_nonneg B)).mp
      exact (weightedPack_norm S w hw g).le.trans ((sum_le_tsum S).trans hg)
    exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) hB hsq
  have hs (r : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) : ‖F r‖ ≤ ε := bound _ hε (hsmall r hr)
  have hl (r : ℝ) (hr : r ∈ Set.Icc (-1 : ℝ) 1) :
      ‖iteratedDerivWithin 24 F (Set.Icc (-1) 1) r‖ ≤ K := by
    rw [hw24 r hr, weightedPack_deriv S w f hf le_rfl]
    exact bound _ hK (hlarge r hr)
  have h := hC (PiLp 2 (fun _ : S => ℂ)) F ε K hF.contDiffOn hs hl
  have he : 1 - 1 / (12 : ℝ) = 11 / 12 := by norm_num
  change ‖iteratedDerivWithin 2 F (Set.Icc (-1) 1) 0‖ ≤
    C * (ε + ε ^ (1 - 1 / (12 : ℝ)) * K ^ (1 / 12 : ℝ)) at h
  rw [he, hw2, weightedPack_deriv S w f hf (by decide : 2 ≤ 24)] at h
  rw [← weightedPack_norm S w hw]
  exact ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _)
    (h.trans (mul_le_mul_of_nonneg_right (le_abs_self C) (by positivity))) _)

-- Together with the derivative exponent -0.287 this leaves an exponent above 3/10.
private lemma interpolation_scale {d G H a X Y : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (ha : 0 < a) (hG : a * d ^ (0.287 : ℝ) ≤ G) (hH : 1 ≤ H)
    (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    let ε := X * (2 * Real.log (1 / d)) * Real.sqrt (d / G) + X * d ^ 2 / Real.sqrt G
    let K := Y * H / G
    let U := 1001 * X / Real.sqrt a
    let V := Y / a
    0 ≤ ε ∧ 0 ≤ K ∧
      ε + ε ^ (11 / 12 : ℝ) * K ^ (1 / 12 : ℝ) ≤
        (U + U ^ (11 / 12 : ℝ) * V ^ (1 / 12 : ℝ)) * H * d ^ (3 / 10 : ℝ) := by
  intro ε K U V
  have hG0 : 0 < G := (mul_pos ha (Real.rpow_pos_of_pos hd _)).trans_le hG
  have hlog : 0 ≤ Real.log (1 / d) := Real.log_nonneg ((le_div_iff₀ hd).2 (by simpa using hd1))
  have hε : 0 ≤ ε := by dsimp [ε]; positivity
  have hK : 0 ≤ K := by dsimp [K]; positivity
  have hU : 0 ≤ U := by dsimp [U]; positivity
  have hV : 0 ≤ V := by dsimp [V]; positivity
  have hlog' : Real.log (1 / d) ≤ 500 * d ^ (-0.002 : ℝ) := by
    have h := Real.log_le_rpow_div (x := 1 / d) (ε := 0.002) (by positivity) (by norm_num)
    rw [one_div, ← Real.rpow_neg_eq_inv_rpow] at h
    simpa only [one_div, div_eq_mul_inv, one_mul, show (0.002 : ℝ)⁻¹ = 500 by norm_num,
      mul_comm (d ^ (-0.002 : ℝ)) 500] using h
  have hsqrt : Real.sqrt (a * d ^ (0.287 : ℝ)) = Real.sqrt a * d ^ (0.1435 : ℝ) := by
    rw [Real.sqrt_mul ha.le, Real.sqrt_eq_rpow (d ^ (0.287 : ℝ)), ← Real.rpow_mul hd.le]
    congr 2
    norm_num
  have hroot : 0 < Real.sqrt a := Real.sqrt_pos.2 ha
  have hrootG := Real.sqrt_le_sqrt hG
  rw [hsqrt] at hrootG
  have h1 : Real.sqrt (d / G) ≤ (Real.sqrt a)⁻¹ * d ^ (0.3565 : ℝ) := by
    rw [Real.sqrt_div hd.le]
    apply (div_le_iff₀ (Real.sqrt_pos.2 hG0)).2
    calc
      Real.sqrt d = ((Real.sqrt a)⁻¹ * d ^ (0.3565 : ℝ)) *
          (Real.sqrt a * d ^ (0.1435 : ℝ)) := by
        rw [mul_mul_mul_comm, inv_mul_cancel₀ hroot.ne', one_mul, ← Real.rpow_add hd, Real.sqrt_eq_rpow]
        congr 1
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hrootG (by positivity)
  have h2 : d ^ 2 / Real.sqrt G ≤ (Real.sqrt a)⁻¹ * d ^ (1.8565 : ℝ) := by
    apply (div_le_iff₀ (Real.sqrt_pos.2 hG0)).2
    calc
      d ^ 2 = ((Real.sqrt a)⁻¹ * d ^ (1.8565 : ℝ)) *
          (Real.sqrt a * d ^ (0.1435 : ℝ)) := by
        rw [mul_mul_mul_comm, inv_mul_cancel₀ hroot.ne', one_mul, ← Real.rpow_add hd,
          ← Real.rpow_natCast]
        congr 1
        norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hrootG (by positivity)
  have hp (x y : ℝ) (h : x ≤ y) : d ^ y ≤ d ^ x :=
    Real.rpow_le_rpow_of_exponent_ge hd hd1 h
  have hε' : ε ≤ U * H * d ^ (0.354 : ℝ) := calc
    ε ≤ X * (2 * (500 * d ^ (-0.002 : ℝ))) * ((Real.sqrt a)⁻¹ * d ^ (0.3565 : ℝ)) +
        X * ((Real.sqrt a)⁻¹ * d ^ (1.8565 : ℝ)) := by
      dsimp only [ε]
      rw [mul_div_assoc]
      exact add_le_add
        (mul_le_mul (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlog' (by norm_num)) hX)
          h1 (Real.sqrt_nonneg _) (by positivity)) (mul_le_mul_of_nonneg_left h2 hX)
    _ = 1000 * (X / Real.sqrt a) * d ^ (0.3545 : ℝ) +
        X / Real.sqrt a * d ^ (1.8565 : ℝ) := by
      rw [show d ^ (0.3545 : ℝ) = d ^ (-0.002 : ℝ) * d ^ (0.3565 : ℝ) by
        rw [← Real.rpow_add hd]; congr 1; norm_num]
      ring
    _ ≤ U * d ^ (0.354 : ℝ) := by
      dsimp only [U]
      convert add_le_add (mul_le_mul_of_nonneg_left (hp 0.354 0.3545 (by norm_num))
        (show 0 ≤ 1000 * (X / Real.sqrt a) by positivity))
        (mul_le_mul_of_nonneg_left (hp 0.354 1.8565 (by norm_num))
          (show 0 ≤ X / Real.sqrt a by positivity)) using 1; ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_mul_of_one_le_right hU hH) (by positivity)
  have hK' : K ≤ V * H * d ^ (-0.287 : ℝ) := by
    dsimp only [K, V]
    calc
      Y * H / G ≤ Y * H / (a * d ^ (0.287 : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hG
      _ = _ := by rw [Real.rpow_neg hd.le]; ring
  refine ⟨hε, hK, ?_⟩
  have hi : ε ^ (11 / 12 : ℝ) * K ^ (1 / 12 : ℝ) ≤
      (U * H * d ^ (0.354 : ℝ)) ^ (11 / 12 : ℝ) *
      (V * H * d ^ (-0.287 : ℝ)) ^ (1 / 12 : ℝ) :=
    mul_le_mul (Real.rpow_le_rpow hε hε' (by norm_num))
      (Real.rpow_le_rpow hK hK' (by norm_num)) (by positivity) (by positivity)
  have hform : (U * H * d ^ (0.354 : ℝ)) ^ (11 / 12 : ℝ) *
      (V * H * d ^ (-0.287 : ℝ)) ^ (1 / 12 : ℝ) =
      (U ^ (11 / 12 : ℝ) * V ^ (1 / 12 : ℝ)) * H *
        d ^ (0.354 * (11 / 12) + (-0.287) * (1 / 12) : ℝ) := by
    have hH0 : 0 ≤ H := zero_le_one.trans hH
    rw [Real.mul_rpow (mul_nonneg hU hH0) (by positivity),
      Real.mul_rpow (mul_nonneg hV hH0) (by positivity),
      Real.mul_rpow hU hH0, Real.mul_rpow hV hH0, ← Real.rpow_mul hd.le, ← Real.rpow_mul hd.le]
    calc
      _ = (U ^ (11 / 12 : ℝ) * V ^ (1 / 12 : ℝ)) *
          (H ^ (11 / 12 : ℝ) * H ^ (1 / 12 : ℝ)) *
          (d ^ (0.354 * (11 / 12) : ℝ) * d ^ ((-0.287) * (1 / 12) : ℝ)) := by ring
      _ = _ := by rw [← Real.rpow_add (by linarith : 0 < H), ← Real.rpow_add hd,
        show (11 / 12 : ℝ) + 1 / 12 = 1 by norm_num, Real.rpow_one]
  rw [hform] at hi
  calc
    _ ≤ U * H * d ^ (3 / 10 : ℝ) +
        (U ^ (11 / 12 : ℝ) * V ^ (1 / 12 : ℝ)) * H * d ^ (3 / 10 : ℝ) :=
      add_le_add (hε'.trans (mul_le_mul_of_nonneg_left (hp _ _ (by norm_num)) (by positivity)))
        (hi.trans (mul_le_mul_of_nonneg_left (hp _ _ (by norm_num)) (by positivity)))
    _ = _ := by ring

private lemma square_sum_bound (z : Fin 6 → ℂ) :
    ENNReal.ofReal (‖∑ i, z i‖ ^ 2) ≤ 6 * ∑ i, ‖z i‖ₑ ^ 2 := by
  have h := (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ z) 2).trans
    (sq_sum_le_card_mul_sum_sq (s := Finset.univ) (f := fun i => ‖z i‖))
  apply (ENNReal.ofReal_le_ofReal h).trans_eq
  rw [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat, ENNReal.ofReal_mul (by norm_num),
    ENNReal.ofReal_ofNat, ENNReal.ofReal_sum_of_nonneg (fun _ _ => sq_nonneg _)]
  simp only [ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]

set_option linter.unusedVariables false in
/-- **Interpolation with `m = 12`.** Under SH, there is `C` (independent of `H`) such that for every
`H ≥ 1`: at `t` in the stopped history, `d = λ(t)`, `s = t - 2 log(1/d)`, if `M_24(t) ≤ H ξ(t)^24`
then for every coordinate vector `e`, `‖f''(0)‖_(L²(P̂_s)) ≤ C H d^(3/10)` (`f` as in
`conditional_second_high_derivative`), and, summing the six directions, `‖h_2 - 1‖_(L²(P̂_s)) ≤ C
H d^(3/10)`. -/
theorem conditional_second_interpolation_of_inputs
    (h_conditional_second_transform_error : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
        ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
        ∀ w : EuclideanSpace ℝ (Fin 6), ‖w‖ ≤ 1 →
          volumeBiased L βs (finLift fun A =>
              ‖(∫ P, Complex.exp (((inner ℝ (w) P : ℝ) : ℂ) * Complex.I)
                ∂(seedMeasure L βs βt A)) -
                ((phi L βt (fun i => (((w) i / (2 * Real.pi * corrLength L βt) : ℝ) :
                UnitAddCircle)) : ℝ) : ℂ)‖ₑ ^ 2) ≤
            ENNReal.ofReal ((C * (2 * Real.log (1 / flowLambda L βt)) * Real.sqrt (flowLambda L βt / flowG L βs) +
              C * flowLambda L βt ^ 2 / Real.sqrt (flowG L βs)) ^ 2))
    (h_conditional_second_high_derivative : ∀ (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
      ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
        ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
        twoPointMoment L βt 24 ≤ H * corrLength L βt ^ 24 →
        ∀ i : Fin 6,
          (∀ A : Finset (Fin 6 → ℤ), ContDiff ℝ ((24 : ℕ) : WithTop ℕ∞)
            (fun r' : ℝ => (∫ P, Complex.exp (((inner ℝ (r' • EuclideanSpace.single i (1 : ℝ)) P : ℝ) : ℂ) * Complex.I)
                ∂(seedMeasure L βs βt A)) -
                ((phi L βt (fun l => (((r' • EuclideanSpace.single i (1 : ℝ)) l / (2 * Real.pi * corrLength L βt) : ℝ) :
                UnitAddCircle)) : ℝ) : ℂ))) ∧
          ∀ r : ℝ, r ∈ Set.Icc (-1 : ℝ) 1 →
          volumeBiased L βs (finLift fun A =>
              ‖iteratedDeriv 24 (fun r' : ℝ => (∫ P, Complex.exp (((inner ℝ (r' • EuclideanSpace.single i (1 : ℝ)) P : ℝ) : ℂ) * Complex.I)
                ∂(seedMeasure L βs βt A)) -
                ((phi L βt (fun l => (((r' • EuclideanSpace.single i (1 : ℝ)) l / (2 * Real.pi * corrLength L βt) : ℝ) :
                UnitAddCircle)) : ℝ) : ℂ)) r‖ₑ ^ 2) ≤
            ENNReal.ofReal ((C * H / flowG L βs) ^ 2))
    (h_stopped_scale_window : ∀ (W a : ℝ) (hW : 0 ≤ W) (ha : 0 < a)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ c > (0 : ℝ), ∃ Ct > (0 : ℝ), ∃ Cw > (0 : ℝ), ∃ Ca > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      (∀ β₀ : ℝ≥0, (β₀ : ℝ≥0∞) < criticalIntensity L →
        flowTime L β₀ = entryS0 L →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          (let Δ := flowTime L βt - entryS0 L
          let lambda₀ := flowLambda L β₀
          let lambdaT := flowLambda L βt
          lambda₀⁻¹ + (21 / 2 - δ) * Δ ≤ lambdaT⁻¹ ∧ lambdaT⁻¹ ≤ lambda₀⁻¹ + (21 / 2 + δ) * Δ) ∧
          (let θ₀ := (3 + δ) / (21 / 2 - δ)
          θ₀ < 0.287 ∧
          flowG L β₀ * (flowLambda L βt / flowLambda L β₀) ^ θ₀ ≤ flowG L βt ∧
          c * flowLambda L βt ^ (0.287 : ℝ) ≤ flowG L βt)) ∧
      (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
        entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
        |uRate L βt / flowLambda L βt + 1 / 2| ≤ δ ∧
        |gRate L βt| + |vRate L βt| + |uRate L βt| ≤ 10 * flowLambda L βt ∧
        (∀ βs : ℝ≥0, βs ≤ βt → entryS0 L ≤ flowTime L βs →
          flowG L βt ≤ flowG L βs ∧ flowV L βt ≤ flowV L βs ∧
          flowS L βt ≤ flowS L βs ∧ flowLambda L βt ≤ flowLambda L βs) ∧
        (∀ βs : ℝ≥0, βs ≤ βt →
          flowTime L βt - flowTime L βs ≤ W * Real.log (1 / flowLambda L βt) →
          let d := flowLambda L βt
          let ε := Cw * d * Real.log (1 / d)
          let h := flowTime L βt - flowTime L βs
          flowLambda L βs ≤ 2 * d ∧
          |flowG L βs / flowG L βt - 1| ≤ ε ∧
          |xiSqReal L βs / (xiSqReal L βt * Real.exp (-h)) - 1| ≤ ε ∧
          |zetaReal L βs / (zetaReal L βt * Real.exp (-2 * h)) - 1| ≤ ε) ∧
        (∃ βs : ℝ≥0, βs ≤ βt ∧ entryS0 L / 2 ≤ flowTime L βs ∧
          flowTime L βs = flowTime L βt - W * Real.log (1 / flowLambda L βt))) ∧
      ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
        entryS0 L / 2 ≤ flowTime L β → flowTime L β ≤ T →
        1 / 2 ≤ (β : ℝ) ∧ (β : ℝ) ≤ 2 ∧ flowTime L β ≤ Ct / flowLambda L β ∧
        c * flowLambda L β ^ (0.287 : ℝ) ≤ flowG L β ∧
        (β : ℝ) ^ 2 * flowG L β ^ 2 ≤ flowV L β ∧
        (let Site := Fin 6 → ℤ
        let G := flowG L β
        let χ := chiReal L β
        let p₂ := (lossP L β).toReal / (G ^ 2 * χ ^ 3)
        let E := rootBracket L β (fun ω A =>
          ∑' C : {C : Set Site // C ∈ clusters ω ∧ C ≠ A},
            (A.encard : ℝ≥0∞) * ((C : Set Site).encard : ℝ≥0∞) * mergeRate L A C *
              (mergeRate L A C / ENNReal.ofReal (G * χ))) / ENNReal.ofReal (G * χ ^ 2)
        lossP L β < ⊤ ∧ E < ⊤ ∧ p₂ = E.toReal ∧
        p₂ ≤ 6 * flowLambda L β ∧ lossQ L β / (G ^ 2 * χ ^ 3) ≤ 3 * flowLambda L β) ∧
        (let aβ := entryJ L / (Real.exp ((β : ℝ) * entryJ L) - 1)
        let nχ := flowG L β * chiReal L β / aβ
        nχ⁻¹ + ((rangeCount L : ℝ) * flowG L β * chiReal L β)⁻¹ ≤ Ca * flowLambda L β ^ a))
    (h_spatial_moment_flow : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0) (hβ0 : 0 < β)
          (hβ : (β : ℝ≥0∞) < criticalIntensity L) (p : ℕ),
      Summable (fun z => ‖latticeEuclid z‖ ^ p * normalizedTwoPoint L β z) ∧
      Summable (fun z => ‖latticeEuclid z‖ ^ p * sigmaLaw L β z) ∧
      DifferentiableAt ℝ (fun b : ℝ => twoPointMoment L b.toNNReal p) β ∧
      timeDeriv L (fun b : ℝ => twoPointMoment L b.toNNReal p) β + twoPointMoment L β p =
        sigmaMoment L β p ∧
      twoPointMoment L β 2 = xiSqReal L β ∧
      sigmaMoment L β 2 = (2 + uRate L β) * xiSqReal L β ∧
      (spatialSecondMoment L β).toReal = chiReal L β * twoPointMoment L β 2)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∀ H : ℝ, 1 ≤ H → ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
      ∀ βs : ℝ≥0, flowTime L βs = flowTime L βt - 2 * Real.log (1 / flowLambda L βt) →
      twoPointMoment L βt 24 ≤ H * corrLength L βt ^ 24 →
        (∀ i : Fin 6,
          volumeBiased L βs (finLift fun A =>
              ‖iteratedDeriv 2 (fun r' : ℝ => (∫ P, Complex.exp (((inner ℝ (r' • EuclideanSpace.single i (1 : ℝ)) P : ℝ) : ℂ) * Complex.I)
              ∂(seedMeasure L βs βt A)) -
              ((phi L βt (fun l => (((r' • EuclideanSpace.single i (1 : ℝ)) l / (2 * Real.pi * corrLength L βt) : ℝ) :
              UnitAddCircle)) : ℝ) : ℂ)) 0‖ₑ ^ 2) ≤
            ENNReal.ofReal ((C * H * flowLambda L βt ^ (3 / 10 : ℝ)) ^ 2)) ∧
        volumeBiased L βs (finLift fun A =>
            ENNReal.ofReal (((seedRadialMoment L βs βt 2 A).toReal - 1) ^ 2)) ≤
          ENNReal.ofReal ((C * H * flowLambda L βt ^ (3 / 10 : ℝ)) ^ 2) := by
  obtain ⟨X, Lx, hx⟩ := h_conditional_second_transform_error δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Y, hy⟩ := h_conditional_second_high_derivative δ M c₀ K K' hc₀ hc₀1
  obtain ⟨c, hc, Ct, hCt, _, _, _, _, Lw, hw⟩ :=
    h_stopped_scale_window 2 1 (by norm_num) zero_lt_one δ M c₀ K K' hc₀ hc₀1
  obtain ⟨Le, he⟩ := eventually_atTop.mp (tendsto_log_rangeCount.eventually_ge_atTop (Ct + 2))
  obtain ⟨Ci, hCi, hinterp⟩ := interpolation_weighted
  let a := min c (1 / 2)
  let U := 1001 * |X| / Real.sqrt a
  let V := |Y| / a
  let B := Ci * (U + U ^ (11 / 12 : ℝ) * V ^ (1 / 12 : ℝ))
  have ha : 0 < a := lt_min hc (by norm_num)
  have hB : 0 ≤ B := by dsimp [B, U, V]; positivity
  refine ⟨6 * B, fun H hH => ?_⟩
  obtain ⟨Ly, hy⟩ := hy H hH
  refine ⟨max (max 1 Le) (max Lw (max Lx Ly)), ?_⟩
  intro L hL T hist t ht hent htT s htime hMt
  have hL₁ : 1 ≤ L := by omega
  have hse : Ct + 1 ≤ entryS0 L / 2 := by
    have hl := he L (by omega)
    rw [entryS0_eq]
    nlinarith [sq_nonneg (Real.log (rangeCount L) - 1)]
  have htHalf : entryS0 L / 2 ≤ flowTime L t := by linarith only [hent, hse, hCt]
  obtain ⟨_, hwpost, hwide⟩ := hw L (by omega) T hist
  obtain ⟨htβ, _, htBound, htG, _, _⟩ := hwide t ht htHalf htT
  let d := flowLambda L t
  let G := flowG L s
  have ht0 : 0 < (t : ℝ) := by linarith only [htβ]
  have hd : 0 < d := flowLambda_pos hL₁ ht0 (by rwa [ENNReal.ofReal_coe_nnreal])
  have hd1 : d < 1 := by
    have htd := (le_div_iff₀ hd).mp htBound
    by_contra! hd'
    have htle := le_mul_of_one_le_right (show 0 ≤ flowTime L t by linarith) hd'
    linarith
  have hlog : 0 < Real.log (1 / d) := Real.log_pos ((lt_div_iff₀ hd).2 (by simpa using hd1))
  have hstt : flowTime L s < flowTime L t := by linarith only [htime, hlog]
  obtain ⟨_, _, hmono, _, u, _, huHalf, hutime⟩ := hwpost t ht hent htT
  have hsHalf : entryS0 L / 2 ≤ flowTime L s := by rwa [htime, ← hutime]
  have hsfin : susceptibility L s ≠ ⊤ := by
    intro htop
    have hp : 0 < flowTime L s := by linarith only [hsHalf, hse, hCt]
    simp [flowTime_coe, htop] at hp
  have hst : s < t := by
    by_contra! h
    exact hstt.not_ge (Auxiliary269.time_mono h hsfin)
  have hs : (s : ℝ≥0∞) < criticalIntensity L := (ENNReal.coe_le_coe.2 hst.le).trans_lt ht
  have hG : a * d ^ (0.287 : ℝ) ≤ G := by
    rcases le_or_gt (entryS0 L) (flowTime L s) with hpost | hentry
    · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)).trans
        (htG.trans (hmono s hst.le hpost).1)
    · have hp : d ^ (0.287 : ℝ) ≤ 1 := Real.rpow_le_one hd.le hd1.le (by norm_num)
      exact (mul_le_of_le_one_right ha.le hp).trans
        ((min_le_right _ _).trans (hist.2 s hs hsHalf hentry.le).1)
  have hξ : 0 < corrLength L t := Auxiliary92.corrLength_pos hL₁ ht0 ht
  have ht0' : (0 : ℝ≥0) < t := NNReal.coe_pos.1 ht0
  obtain ⟨hm, _, _, _, hM, _, _⟩ := h_spatial_moment_flow L hL₁ t ht0' ht 2
  obtain ⟨w, hwfin, hw⟩ := volumeBiased_finLift_tsum hs
  let f (i : Fin 6) (A : Finset Site) (r : ℝ) :=
    (∫ x, Complex.exp ((inner ℝ (r • EuclideanSpace.single i (1 : ℝ)) x : ℝ) *
      Complex.I) ∂seedMeasure L s t A) -
      (phi L t (fun l => (((r • EuclideanSpace.single i (1 : ℝ)) l /
        (2 * Real.pi * corrLength L t) : ℝ) : UnitAddCircle)) : ℂ)
  let ε := |X| * (2 * Real.log (1 / d)) * Real.sqrt (d / G) + |X| * d ^ 2 / Real.sqrt G
  let D := |Y| * H / G
  obtain ⟨hε, hD, hscale⟩ := interpolation_scale hd hd1.le ha hG hH (abs_nonneg X) (abs_nonneg Y)
  change 0 ≤ ε at hε
  change 0 ≤ D at hD
  have heqε :
      (X * (2 * Real.log (1 / d)) * Real.sqrt (d / G) + X * d ^ 2 / Real.sqrt G) ^ 2 =
        ε ^ 2 := by
    have he (q : ℝ) : q * (2 * Real.log (1 / d)) * Real.sqrt (d / G) +
        q * d ^ 2 / Real.sqrt G =
        q * ((2 * Real.log (1 / d)) * Real.sqrt (d / G) + d ^ 2 / Real.sqrt G) := by ring
    dsimp only [ε]
    rw [he, he, mul_pow, mul_pow, sq_abs]
  have heqD : (Y * H / G) ^ 2 = D ^ 2 := by
    dsimp only [D]
    rw [div_pow, div_pow, mul_pow, mul_pow, sq_abs]
  let R := B * H * d ^ (3 / 10 : ℝ)
  have hR : 0 ≤ R := by dsimp [R]; positivity
  have hdir (i : Fin 6) :
      (∑' A, w A * ‖iteratedDeriv 2 (f i A) 0‖ₑ ^ 2) ≤ ENNReal.ofReal (R ^ 2) := by
    have hhigh := hy L (by omega) T hist t ht hent htT s htime hMt i
    refine (hinterp w (f i) ε D hwfin hε hD hhigh.1 ?_ ?_).trans ?_
    · intro r hr
      let v := r • EuclideanSpace.single i (1 : ℝ)
      have hv : ‖v‖ ≤ 1 := by
        rw [norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]
        exact abs_le.2 hr
      have h := hx L (by omega) T hist t ht hent htT s htime v hv
      rw [hw] at h
      simpa only [d, G, heqε, f, v] using h
    · intro r hr
      have h := hhigh.2 r hr
      rw [hw] at h
      simpa only [d, G, heqD, f] using h
    · apply ENNReal.ofReal_le_ofReal
      apply pow_le_pow_left₀ (by positivity)
      calc
        _ ≤ Ci * ((U + U ^ (11 / 12 : ℝ) * V ^ (1 / 12 : ℝ)) * H * d ^ (3 / 10 : ℝ)) :=
          mul_le_mul_of_nonneg_left hscale hCi
        _ = R := by dsimp only [R, B]; ring
  have hR' : 6 * B * H * d ^ (3 / 10 : ℝ) = 6 * R := by dsimp only [R]; ring
  constructor
  · intro i
    rw [hw, hR']
    exact (hdir i).trans (ENNReal.ofReal_le_ofReal
      (pow_le_pow_left₀ hR (le_mul_of_one_le_left hR (by norm_num)) _))
  · rw [hw, hR']
    calc
      _ ≤ ∑' A, w A * (6 * ∑ i : Fin 6, ‖iteratedDeriv 2 (f i A) 0‖ₑ ^ 2) := by
        apply tsum_le_tsum
        intro A
        apply mul_le_mul_right
        have h := Auxiliary93.radial_sum_derivatives hL₁ hs ht hξ hm hM A
        change (((seedRadialMoment L s t 2 A).toReal - 1 : ℝ) : ℂ) =
          -∑ i, iteratedDeriv 2 (f i A) 0 at h
        have hnorm : ‖∑ i, iteratedDeriv 2 (f i A) 0‖ =
            |(seedRadialMoment L s t 2 A).toReal - 1| := by
          rw [← norm_neg (∑ i, iteratedDeriv 2 (f i A) 0), ← h,
            Complex.norm_real, Real.norm_eq_abs]
        have hsum := square_sum_bound fun i => iteratedDeriv 2 (f i A) 0
        rwa [hnorm, sq_abs] at hsum
      _ = 6 * ∑ i : Fin 6, ∑' A, w A * ‖iteratedDeriv 2 (f i A) 0‖ₑ ^ 2 := by
        have he (A : Finset Site) :
            w A * (6 * ∑ i : Fin 6, ‖iteratedDeriv 2 (f i A) 0‖ₑ ^ 2) =
              6 * ∑ i : Fin 6, w A * ‖iteratedDeriv 2 (f i A) 0‖ₑ ^ 2 := by
          rw [mul_left_comm (w A) 6, Finset.mul_sum]
        simp_rw [he]
        rw [ENNReal.tsum_mul_left, Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
      _ ≤ 6 * ∑ _i : Fin 6, ENNReal.ofReal (R ^ 2) :=
        mul_le_mul_right (Finset.sum_le_sum fun i _ => hdir i) _
      _ = ENNReal.ofReal ((6 * R) ^ 2) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
        rw [show (6 * R) ^ 2 = 36 * R ^ 2 by ring,
          ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 36), ENNReal.ofReal_ofNat, ← mul_assoc]
        norm_num

end Z6

end
