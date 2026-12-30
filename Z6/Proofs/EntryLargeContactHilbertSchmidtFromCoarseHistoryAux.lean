module

public import Mathlib
public import Z6.Defs.Sec2
public import Z6.Defs.Frontier
public import Z6.Foundations.Rerooting
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.EntryParameters
import Z6.Foundations.FourierMarkNorm
import Z6.Proofs.LargeContactLowFrequencyCap
import Z6.Proofs.MarkedRowCrudeSquareBoundAux
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Evolution.MarkResidualAndKernelIdentities
import Z6.Assembly.MarkResidualAndKernelIdentities

/-!
# Independent large contacts: the generic Hilbert–Schmidt bound

For any threshold `t > 0` and any `G > 0`, the independent squared Hilbert–Schmidt norm of `H(A,
B) = (G |A| |B|)⁻¹ ∑ₓ W(A, B + x) 1(W > t)` on the volume-biased shape space is at most `ζ² / (t
G²) ∫ q̂²`. The proof bounds `W 1(W > t) ≤ W² / t`, applies Parseval in `x` to the contact weight,
whose transform is `Ĵ e_A conj e_B`, uses `H ≤ 1 / G`, and evaluates the two independent
volume-biased expectations by `Ê[Z |X_θ|²] = q̂(θ)`. The window and the scale only enter through
`t` and `G`. The frequency integral is then split at a radius `r`: the inner ball has `ν`-mass at
most `(r / π)⁶`, and `q̂² ≤ 1`.
-/

public section

open MeasureTheory UnitAddTorus Set
open scoped NNReal ENNReal ComplexConjugate

namespace Z6
namespace Auxiliary589

/-- The weight `Z_A |X_θ(A)|²` of a set at a frequency. -/
noncomputable def mk (L : ℕ) (β : ℝ≥0) (A : Set (Fin 6 → ℤ)) (θ : UnitAddTorus (Fin 6)) :
    ℝ≥0∞ :=
  ENNReal.ofReal (normalizedVolume L β A * ‖fourierMark θ A‖ ^ 2)

theorem mergeRate_eq_ofReal (L : ℕ) (A B : Finset (Fin 6 → ℤ)) (x : Fin 6 → ℤ) :
    mergeRate L (A : Set (Fin 6 → ℤ)) ((· + x) '' (B : Set (Fin 6 → ℤ))) =
      ENNReal.ofReal (∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a)) := by
  have hc : ((· + x) '' (B : Set (Fin 6 → ℤ))) =
      ((B.image (· + x) : Finset (Fin 6 → ℤ)) : Set (Fin 6 → ℤ)) := by
    rw [Finset.coe_image]
  rw [hc, ← Auxiliary269.mergeRate_toReal_eq L A B x, ENNReal.ofReal_toReal]
  unfold mergeRate
  rw [Finset.tsum_subtype' A (fun a => ∑' b : ((B.image (· + x) : Finset (Fin 6 → ℤ)) :
    Set (Fin 6 → ℤ)), ENNReal.ofReal (interaction L ((b : Fin 6 → ℤ) - a)))]
  refine ENNReal.sum_ne_top.mpr fun a _ => ?_
  rw [Finset.tsum_subtype' (B.image (· + x)) (fun b => ENNReal.ofReal (interaction L (b - a)))]
  exact ENNReal.sum_ne_top.mpr fun _ _ => ENNReal.ofReal_ne_top

/-- The transform of the contact weight is `Ĵ e_A conj e_B`, so it is bounded by `|e_A| |e_B|`. -/
theorem norm_hat_W_le {L : ℕ} (hL : 1 ≤ L) (A B : Finset (Fin 6 → ℤ))
    (θ : UnitAddTorus (Fin 6)) :
    ‖∑' x, ((∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a) : ℝ) : ℂ) • mFourier x θ‖ ≤
      ‖∑ a ∈ A, mFourier a θ‖ * ‖∑ b ∈ B, mFourier b θ‖ := by
  set Jh : ℂ := ∑' y : Fin 6 → ℤ, (interaction L y : ℂ) * mFourier y θ with hJh
  have hJs : Summable fun y : Fin 6 → ℤ => (interaction L y : ℂ) * mFourier y θ :=
    (Auxiliary269.fourier_facts _ (Bridge.interaction_nonneg L) (Bridge.summable_interaction L)).1 θ
  have key : ∀ a b : Fin 6 → ℤ, HasSum
      (fun x => ((interaction L (b + x - a) : ℝ) : ℂ) * mFourier x θ)
      (mFourier a θ * conj (mFourier b θ) * Jh) := by
    intro a b
    have h := hJs.hasSum.mul_left (mFourier a θ * conj (mFourier b θ))
    refine (Equiv.addRight (a - b)).hasSum_iff.mp ?_
    convert h using 1
    funext y
    simp only [Function.comp_apply, Equiv.coe_addRight]
    have e1 : b + (y + (a - b)) - a = y := by abel
    have e2 : y + (a - b) = y + a + -b := by abel
    rw [e1, e2, mFourier_add, mFourier_add, mFourier_neg]
    ring
  have hsum : HasSum
      (fun x => ((∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a) : ℝ) : ℂ) • mFourier x θ)
      (∑ a ∈ A, ∑ b ∈ B, mFourier a θ * conj (mFourier b θ) * Jh) := by
    have h := hasSum_sum (s := A) fun a _ => hasSum_sum (s := B) fun b _ => key a b
    convert h using 1
    funext x
    simp only [smul_eq_mul, Complex.ofReal_sum, Finset.sum_mul]
  rw [hsum.tsum_eq]
  have hfac : (∑ a ∈ A, ∑ b ∈ B, mFourier a θ * conj (mFourier b θ) * Jh) =
      (∑ a ∈ A, mFourier a θ) * conj (∑ b ∈ B, mFourier b θ) * Jh := by
    rw [map_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  rw [hfac, norm_mul, norm_mul, Complex.norm_conj]
  have hJ : ‖Jh‖ ≤ 1 := Auxiliary214.norm_Jhat_le hL θ
  calc ‖∑ a ∈ A, mFourier a θ‖ * ‖∑ b ∈ B, mFourier b θ‖ * ‖Jh‖
      ≤ ‖∑ a ∈ A, mFourier a θ‖ * ‖∑ b ∈ B, mFourier b θ‖ * 1 := by gcongr
    _ = _ := mul_one _

/-- `W 1(W > t) ≤ W² / t`, summed with Parseval. -/
theorem num_le {L : ℕ} (hL : 1 ≤ L) {t : ℝ} (ht : 0 < t) (A B : Finset (Fin 6 → ℤ)) :
    (∑' x : Fin 6 → ℤ,
        let W := mergeRate L (A : Set (Fin 6 → ℤ)) ((· + x) '' (B : Set (Fin 6 → ℤ)))
        if ENNReal.ofReal t < W then W else 0) ≤
      ENNReal.ofReal t⁻¹ *
        ∫⁻ θ, ‖∑ a ∈ A, mFourier a θ‖ₑ ^ 2 * ‖∑ b ∈ B, mFourier b θ‖ₑ ^ 2 := by
  set w : (Fin 6 → ℤ) → ℝ := fun x => ∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a) with hw
  have hw0 : ∀ x, 0 ≤ w x := fun x =>
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _
  have h1 : ∀ x : Fin 6 → ℤ,
      (let W := mergeRate L (A : Set (Fin 6 → ℤ)) ((· + x) '' (B : Set (Fin 6 → ℤ)))
        if ENNReal.ofReal t < W then W else 0) ≤
        ENNReal.ofReal t⁻¹ * ‖((w x : ℝ) : ℂ)‖ₑ ^ 2 := by
    intro x
    simp only []
    rw [mergeRate_eq_ofReal]
    split_ifs with h
    · rw [ENNReal.ofReal_lt_ofReal_iff'] at h
      rw [← Auxiliary214.ofReal_norm_sq, Complex.norm_real, Real.norm_of_nonneg (hw0 x),
        ← ENNReal.ofReal_mul (by positivity)]
      apply ENNReal.ofReal_le_ofReal
      change w x ≤ t⁻¹ * w x ^ 2
      rw [inv_mul_eq_div, le_div_iff₀ ht]
      nlinarith [h.1, hw0 x]
    · positivity
  calc _ ≤ ∑' x, ENNReal.ofReal t⁻¹ * ‖((w x : ℝ) : ℂ)‖ₑ ^ 2 := tsum_le_tsum h1
    _ = ENNReal.ofReal t⁻¹ * ∑' x, ‖((w x : ℝ) : ℂ)‖ₑ ^ 2 := ENNReal.tsum_mul_left
    _ ≤ ENNReal.ofReal t⁻¹ * ∫⁻ θ, ‖∑' x, ((w x : ℝ) : ℂ) • mFourier x θ‖ₑ ^ 2 := by
        gcongr
        exact Auxiliary214.hy_dual _ (Auxiliary214.summable_norm_ofReal (Auxiliary269.summable_W L A B) hw0)
    _ ≤ _ := by
        gcongr with θ
        rw [← ofReal_norm, ← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_pow (norm_nonneg _),
          ← ENNReal.ofReal_mul (by positivity), ← mul_pow]
        apply ENNReal.ofReal_le_ofReal
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_hat_W_le hL A B θ) 2

theorem enorm_sum_sq_eq {L : ℕ} {β : ℝ≥0} (hζ : 0 < zetaReal L β) (A : Finset (Fin 6 → ℤ))
    (hA : A.Nonempty) (θ : UnitAddTorus (Fin 6)) :
    ‖∑ a ∈ A, mFourier a θ‖ₑ ^ 2 =
      ENNReal.ofReal (zetaReal L β * A.card) * mk L β (A : Set (Fin 6 → ℤ)) θ := by
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  rw [mk, normalizedVolume, Auxiliary214.encard_toReal_coe, Auxiliary214.fourierMark_coe, norm_mul, norm_inv,
    Complex.norm_real, Real.norm_of_nonneg hc.le, ← ENNReal.ofReal_mul (by positivity),
    ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  congr 1
  field_simp

theorem measurable_mk (L : ℕ) (β : ℝ≥0) (A : Finset (Fin 6 → ℤ)) :
    Measurable (mk L β (A : Set (Fin 6 → ℤ))) := by
  have hc : Continuous fun θ : UnitAddTorus (Fin 6) =>
      normalizedVolume L β (A : Set (Fin 6 → ℤ)) * ‖fourierMark θ (A : Set (Fin 6 → ℤ))‖ ^ 2 := by
    simp only [Auxiliary214.fourierMark_coe]
    have : Continuous fun θ : UnitAddTorus (Fin 6) => ∑ a ∈ A, mFourier a θ := by
      fun_prop
    fun_prop
  exact ENNReal.measurable_ofReal.comp hc.measurable

/-- The pointwise bound `H(A,B)² ≤ ζ² / (t G²) ∫ Z_A |X_A|² Z_B |X_B|²`. -/
theorem H_sq_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) {t G : ℝ} (ht : 0 < t) (hG : 0 < G)
    (hζ : 0 < zetaReal L β) (A B : Finset (Fin 6 → ℤ)) :
    ((∑' x : Fin 6 → ℤ,
        let W := mergeRate L (A : Set (Fin 6 → ℤ)) ((· + x) '' (B : Set (Fin 6 → ℤ)))
        if ENNReal.ofReal t < W then W else 0) /
      (ENNReal.ofReal G * ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞))) ^ 2 ≤
      ENNReal.ofReal (zetaReal L β ^ 2 / (t * G ^ 2)) *
        ∫⁻ θ, mk L β (A : Set (Fin 6 → ℤ)) θ * mk L β (B : Set (Fin 6 → ℤ)) θ := by
  set num := (∑' x : Fin 6 → ℤ,
        let W := mergeRate L (A : Set (Fin 6 → ℤ)) ((· + x) '' (B : Set (Fin 6 → ℤ)))
        if ENNReal.ofReal t < W then W else 0) with hnum
  have hn := num_le hL ht A B
  rw [← hnum] at hn
  by_cases hAB : A.Nonempty ∧ B.Nonempty
  · obtain ⟨hA, hB⟩ := hAB
    have hcA : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
    have hcB : (0 : ℝ) < B.card := by exact_mod_cast hB.card_pos
    have hD : ENNReal.ofReal G * ((A : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) *
        ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) = ENNReal.ofReal (G * A.card * B.card) := by
      simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_mul hG.le, ENNReal.ofReal_natCast,
        ENNReal.ofReal_natCast]
    rw [hD]
    set I := ∫⁻ θ, mk L β (A : Set (Fin 6 → ℤ)) θ * mk L β (B : Set (Fin 6 → ℤ)) θ with hI
    -- the crude bound `H ≤ 1 / G`
    have hcrude : num ≤ ENNReal.ofReal (A.card * B.card) := by
      have hle : ∀ x : Fin 6 → ℤ,
          (let W := mergeRate L (A : Set (Fin 6 → ℤ)) ((· + x) '' (B : Set (Fin 6 → ℤ)))
            if ENNReal.ofReal t < W then W else 0) ≤
            ENNReal.ofReal (∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a)) := by
        intro x
        simp only []
        rw [mergeRate_eq_ofReal]
        split_ifs
        · exact le_rfl
        · positivity
      calc num ≤ ∑' x : Fin 6 → ℤ,
            ENNReal.ofReal (∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a)) :=
            tsum_le_tsum hle
        _ = ENNReal.ofReal (∑' x : Fin 6 → ℤ, ∑ a ∈ A, ∑ b ∈ B, interaction L (b + x - a)) :=
            (ENNReal.ofReal_tsum_of_nonneg (fun x => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => Bridge.interaction_nonneg L _)
              (Auxiliary269.summable_W L A B)).symm
        _ = _ := by rw [Auxiliary269.tsum_W hL A B]
    have h1 : num / ENNReal.ofReal (G * A.card * B.card) ≤ ENNReal.ofReal (1 / G) := by
      refine ENNReal.div_le_of_le_mul (hcrude.trans_eq ?_)
      rw [← ENNReal.ofReal_mul (by positivity)]
      congr 1
      field_simp
    -- the Parseval bound
    have h2 : num / ENNReal.ofReal (G * A.card * B.card) ≤
        ENNReal.ofReal (zetaReal L β ^ 2 / (t * G)) * I := by
      refine ENNReal.div_le_of_le_mul (hn.trans_eq ?_)
      have he : ∀ θ, ‖∑ a ∈ A, mFourier a θ‖ₑ ^ 2 * ‖∑ b ∈ B, mFourier b θ‖ₑ ^ 2 =
          ENNReal.ofReal (zetaReal L β ^ 2 * A.card * B.card) *
            (mk L β (A : Set (Fin 6 → ℤ)) θ * mk L β (B : Set (Fin 6 → ℤ)) θ) := by
        intro θ
        rw [enorm_sum_sq_eq hζ A hA, enorm_sum_sq_eq hζ B hB]
        rw [show ENNReal.ofReal (zetaReal L β ^ 2 * A.card * B.card) =
          ENNReal.ofReal (zetaReal L β * A.card) * ENNReal.ofReal (zetaReal L β * B.card) by
            rw [← ENNReal.ofReal_mul (by positivity)]; ring_nf]
        ring
      simp_rw [he]
      rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top, ← hI, ← mul_assoc,
        ← ENNReal.ofReal_mul (by positivity),
        mul_right_comm (ENNReal.ofReal (zetaReal L β ^ 2 / (t * G))) I,
        ← ENNReal.ofReal_mul (by positivity)]
      congr 2
      field_simp
    calc (num / ENNReal.ofReal (G * A.card * B.card)) ^ 2
        = (num / ENNReal.ofReal (G * A.card * B.card)) *
            (num / ENNReal.ofReal (G * A.card * B.card)) := sq _
      _ ≤ ENNReal.ofReal (1 / G) * (ENNReal.ofReal (zetaReal L β ^ 2 / (t * G)) * I) :=
          mul_le_mul' h1 h2
      _ = _ := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity)]
          congr 2
          field_simp
  · have hz : num = 0 := by
      refine le_antisymm (hn.trans_eq ?_) (by positivity)
      rcases not_and_or.mp hAB with h | h
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        simp
      · rw [Finset.not_nonempty_iff_eq_empty.mp h]
        simp
    rw [hz, ENNReal.zero_div]
    simp

theorem volumeBiased_mk_eq {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)) :
    volumeBiased L β (fun A => mk L β A θ) = ENNReal.ofReal ((markedKernelHat L β θ).re) := by
  have h := mark_residual_and_kernel_identities hL hβ θ
  exact Auxiliary214.volumeBiased_mark_eq hβ θ h.2.2.2.1 h.2.2.2.2.1

/-- **Generic independent Hilbert–Schmidt bound.** For any threshold `t > 0` and any `G > 0`,
`Ê_A Ê_B H(A,B)² ≤ ζ² / (t G²) ∫ q̂(θ)² dθ`. -/
theorem hs_le {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {t G : ℝ} (ht : 0 < t) (hG : 0 < G) :
    let H (A B : Set (Fin 6 → ℤ)) : ℝ≥0∞ :=
      (∑' x : Fin 6 → ℤ,
        let W := mergeRate L A ((· + x) '' B)
        if ENNReal.ofReal t < W then W else 0) /
        (ENNReal.ofReal G * (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞))
    volumeBiased L β (fun A => volumeBiased L β (fun B => H A B ^ 2)) ≤
      ENNReal.ofReal (zetaReal L β ^ 2 / (t * G ^ 2)) *
        ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re) ^ 2 := by
  intro H
  have hζ := Auxiliary214.zetaReal_pos' hβ
  set K := ENNReal.ofReal (zetaReal L β ^ 2 / (t * G ^ 2)) with hK
  set I : Finset (Fin 6 → ℤ) → Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun A B =>
    ∫⁻ θ, mk L β (A : Set (Fin 6 → ℤ)) θ * mk L β (B : Set (Fin 6 → ℤ)) θ with hI
  have hpt : ∀ A B : Finset (Fin 6 → ℤ),
      H (A : Set (Fin 6 → ℤ)) (B : Set (Fin 6 → ℤ)) ^ 2 ≤ K * I A B :=
    fun A B => H_sq_le hL β ht hG hζ A B
  have hm : ∀ A : Finset (Fin 6 → ℤ),
      Measurable fun θ => Auxiliary214.wt L β A * mk L β (A : Set (Fin 6 → ℤ)) θ :=
    fun A => (measurable_mk L β A).const_mul _
  simp only [Auxiliary214.volumeBiased_eq_tsum hβ]
  calc ∑' A : Finset (Fin 6 → ℤ), Auxiliary214.wt L β A * ∑' B : Finset (Fin 6 → ℤ),
          Auxiliary214.wt L β B * H (A : Set (Fin 6 → ℤ)) (B : Set (Fin 6 → ℤ)) ^ 2
      ≤ ∑' A : Finset (Fin 6 → ℤ), ∑' B : Finset (Fin 6 → ℤ),
          K * (Auxiliary214.wt L β A * Auxiliary214.wt L β B * I A B) := by
        refine tsum_le_tsum fun A => ?_
        rw [← ENNReal.tsum_mul_left]
        refine tsum_le_tsum fun B => ?_
        calc Auxiliary214.wt L β A * (Auxiliary214.wt L β B * H (A : Set (Fin 6 → ℤ)) (B : Set (Fin 6 → ℤ)) ^ 2)
            ≤ Auxiliary214.wt L β A * (Auxiliary214.wt L β B * (K * I A B)) := by
              gcongr
              exact hpt A B
          _ = _ := by ring
    _ = K * ∑' A : Finset (Fin 6 → ℤ), ∑' B : Finset (Fin 6 → ℤ),
          Auxiliary214.wt L β A * Auxiliary214.wt L β B * I A B := by
        rw [← ENNReal.tsum_mul_left]
        congr 1
        funext A
        rw [← ENNReal.tsum_mul_left]
    _ = K * ∫⁻ θ, (∑' A : Finset (Fin 6 → ℤ), Auxiliary214.wt L β A * mk L β (A : Set (Fin 6 → ℤ)) θ) *
          (∑' B : Finset (Fin 6 → ℤ), Auxiliary214.wt L β B * mk L β (B : Set (Fin 6 → ℤ)) θ) := by
        congr 1
        have e1 : ∀ θ, (∑' A : Finset (Fin 6 → ℤ), Auxiliary214.wt L β A * mk L β (A : Set (Fin 6 → ℤ)) θ) *
            (∑' B : Finset (Fin 6 → ℤ), Auxiliary214.wt L β B * mk L β (B : Set (Fin 6 → ℤ)) θ) =
            ∑' A : Finset (Fin 6 → ℤ), ∑' B : Finset (Fin 6 → ℤ),
              (Auxiliary214.wt L β A * mk L β (A : Set (Fin 6 → ℤ)) θ) *
                (Auxiliary214.wt L β B * mk L β (B : Set (Fin 6 → ℤ)) θ) := by
          intro θ
          rw [← ENNReal.tsum_mul_right]
          congr 1
          funext A
          rw [← ENNReal.tsum_mul_left]
        simp_rw [e1]
        rw [lintegral_tsum (f := fun A θ => ∑' B : Finset (Fin 6 → ℤ),
          Auxiliary214.wt L β A * mk L β (A : Set (Fin 6 → ℤ)) θ *
            (Auxiliary214.wt L β B * mk L β (B : Set (Fin 6 → ℤ)) θ)) fun A =>
          (Measurable.tsum fun B => (hm A).mul (hm B)).aemeasurable]
        congr 1
        funext A
        rw [lintegral_tsum (f := fun B θ => Auxiliary214.wt L β A * mk L β (A : Set (Fin 6 → ℤ)) θ *
          (Auxiliary214.wt L β B * mk L β (B : Set (Fin 6 → ℤ)) θ)) fun B =>
          ((hm A).mul (hm B)).aemeasurable]
        congr 1
        funext B
        have e2 : ∀ θ, (Auxiliary214.wt L β A * mk L β (A : Set (Fin 6 → ℤ)) θ) *
            (Auxiliary214.wt L β B * mk L β (B : Set (Fin 6 → ℤ)) θ) =
            (Auxiliary214.wt L β A * Auxiliary214.wt L β B) *
              (mk L β (A : Set (Fin 6 → ℤ)) θ * mk L β (B : Set (Fin 6 → ℤ)) θ) := fun θ => by ring
        simp_rw [e2]
        exact (lintegral_const_mul _ ((measurable_mk L β A).mul (measurable_mk L β B))).symm
    _ = K * ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re) ^ 2 := by
        congr 1
        refine lintegral_congr fun θ => ?_
        rw [← Auxiliary214.volumeBiased_eq_tsum hβ (fun A => mk L β A θ), volumeBiased_mk_eq hL hβ θ, sq]

theorem ofReal_sq_le (x : ℝ) : ENNReal.ofReal x ^ 2 ≤ ENNReal.ofReal (x ^ 2) := by
  rcases le_or_gt 0 x with h | h
  · rw [← ENNReal.ofReal_pow h]
  · rw [ENNReal.ofReal_of_nonpos h.le]
    simp

theorem lintegral_volume_eq_nu {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β)
    (f : UnitAddTorus (Fin 6) → ℝ≥0∞) :
    ∫⁻ θ, f θ = ENNReal.ofReal ((corrLength L β ^ 6)⁻¹) * ∫⁻ θ, f θ ∂nuMeasure L β := by
  rw [nuMeasure, lintegral_smul_measure, smul_eq_mul, ← mul_assoc,
    ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity), ENNReal.ofReal_one,
    one_mul]

theorem marked_sq_le_one {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) : (markedKernelHat L β θ).re ^ 2 ≤ 1 := by
  obtain ⟨hs, h1⟩ := Auxiliary75.marked_mass hβ
  have hq0 : ∀ x, 0 ≤ markedKernel L β x := fun x =>
    div_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hn := (Auxiliary269.fourier_facts _ hq0 hs).2.2 θ
  have e : markedKernelHat L β θ = ∑' z, (markedKernel L β z : ℂ) * mFourier z θ := by
    simp only [markedKernelHat, smul_eq_mul]
  rw [← e, h1] at hn
  rw [← sq_abs]
  exact pow_le_one₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans hn)

/-- The frequency integral splits at the radius `r`: the inner ball has `ν`-mass at most
`(r / π)⁶` and `q̂² ≤ 1`. -/
theorem nu_split {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) {r : ℝ} (hr : 0 ≤ r) :
    ∫⁻ θ, ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β ≤
      ENNReal.ofReal ((r / Real.pi) ^ 6) +
        ∫⁻ θ in {θ | r < torusFreqNorm θ * corrLength L β},
          ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β := by
  set S := {θ : UnitAddTorus (Fin 6) | r < torusFreqNorm θ * corrLength L β} with hSdef
  have hcont : Continuous fun θ : UnitAddTorus (Fin 6) => torusFreqNorm θ * corrLength L β := by
    unfold torusFreqNorm
    fun_prop
  have hS : MeasurableSet S := (isOpen_lt continuous_const hcont).measurableSet
  rw [← lintegral_add_compl _ hS, add_comm]
  gcongr
  have hc : Sᶜ = {θ | torusFreqNorm θ * corrLength L β ≤ r} := by
    ext θ
    simp [S, not_lt]
  calc ∫⁻ θ in Sᶜ, ENNReal.ofReal ((markedKernelHat L β θ).re ^ 2) ∂nuMeasure L β
      ≤ ∫⁻ _ in Sᶜ, 1 ∂nuMeasure L β := lintegral_mono fun θ => by
        rw [← ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (marked_sq_le_one hβ θ)
    _ = nuMeasure L β Sᶜ := by rw [lintegral_one, Measure.restrict_apply_univ]
    _ = ENNReal.ofReal (corrLength L β ^ 6) * volume Sᶜ := by
        rw [nuMeasure, smul_apply, smul_eq_mul]
    _ ≤ ENNReal.ofReal (corrLength L β ^ 6) *
          ENNReal.ofReal ((r / (Real.pi * corrLength L β)) ^ 6) := by
        gcongr
        rw [hc, ← ENNReal.ofReal_toReal (measure_ne_top volume _)]
        exact ENNReal.ofReal_le_ofReal (Auxiliary269.ball_volume_le hξ hr)
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]
        congr 1
        rw [div_pow, div_pow, mul_pow]
        field_simp

end Auxiliary589
end Z6
