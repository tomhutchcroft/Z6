module

public import Z6.TwoPoint.Clock
public import Z6.TwoPoint.Tilt.Mass
public import Z6.TwoPoint.Tilt.Series
import Z6.Proofs.SeparatedTripleContactInitialValue

/-!
# The tilted row at a fixed intensity
-/

public section
open MeasureTheory Filter Set UnitAddTorus
open scoped NNReal ENNReal Classical ComplexConjugate

namespace Z6.TwoPoint.Tilt

/-- A frequency along one coordinate axis. -/
@[expose] noncomputable def axis (i : Fin 6) (τ : ℝ) : UnitAddTorus (Fin 6) :=
  Pi.single i (τ : UnitAddCircle)

theorem axis_norm (i : Fin 6) {τ : ℝ} (hτ : |τ| ≤ 1 / 2) :
    torusFreqNorm (axis i τ) = 2 * Real.pi * |τ| := by
  have h1 : ‖(τ : UnitAddCircle)‖ = |τ| :=
    (AddCircle.norm_coe_eq_abs_iff (p := (1 : ℝ)) one_ne_zero).2 (by simpa using hτ)
  have h2 : (∑ j, ‖axis i τ j‖ ^ 2) = |τ| ^ 2 := by
    rw [Finset.sum_eq_single i]
    · simp [axis, h1]
    · intro j _ hj; simp [axis, hj]
    · simp
  rw [torusFreqNorm, h2, Real.sqrt_sq (abs_nonneg _)]

theorem axis_mark (i : Fin 6) {ξ : ℝ} (hξ : 0 < ξ) (x : ℝ) (y : Pt) :
    mFourier y (axis i (x / (2 * Real.pi * ξ))) =
      Complex.exp (Complex.I * ((y i / ξ : ℝ) : ℂ) * x) := by
  have h1 : mFourier y (axis i (x / (2 * Real.pi * ξ))) =
      ∏ j, fourier (y j) (axis i (x / (2 * Real.pi * ξ)) j) := rfl
  rw [h1, Finset.prod_eq_single i]
  · simp only [axis, Pi.single_eq_same]
    rw [fourier_coe_apply]
    congr 1
    push_cast
    have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
    have : (ξ : ℂ) ≠ 0 := by exact_mod_cast hξ.ne'
    field_simp
  · intro j _ hj; simp [axis, hj]
  · simp

variable {L : ℕ} {β : ℝ≥0} {i : Fin 6} {ξ b : ℝ}

theorem wt_add (hb : 0 ≤ b) (x y : Pt) : wt i ξ b (x + y) ≤ wt i ξ b x * wt i ξ b y := by
  rw [wt, wt, wt, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← mul_add]
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (mul_le_mul_of_nonneg_left ?_ hb))
  rw [Pi.add_apply]
  push_cast
  rw [add_div]
  exact abs_add_le _ _

theorem wt_step (hb1 : b ≤ 1) (hξ : 1 ≤ ξ) (v : Pt) (hv : interaction L v ≠ 0) :
    wt i ξ b v ≤ ENNReal.ofReal (Real.exp L) := by
  refine ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 ?_)
  have h1 : |v i| ≤ (L : ℤ) := by
    by_contra h
    exact hv (by rw [interaction, ite_eq_right]; exact fun h' => h (h'.2 i))
  have h2 : |(v i : ℝ)| ≤ L := by exact_mod_cast h1
  have h3 : |(v i : ℝ) / ξ| ≤ L := by
    rw [abs_div, abs_of_pos (zero_lt_one.trans_le hξ)]
    exact (div_le_self (abs_nonneg _) hξ).trans h2
  calc b * |(v i : ℝ) / ξ| ≤ 1 * L := by gcongr
    _ = _ := one_mul _

/-- The normalized exterior row. -/
@[expose] noncomputable def r₁ (L : ℕ) (β : ℝ≥0) (A : Finset Pt) (y : Pt) : ℝ :=
  (flowG L β * chiReal L β * A.card)⁻¹ * (ext L β A y).toReal

/-- The uniform row on the seed. -/
@[expose] noncomputable def r₂ (A : Finset Pt) (y : Pt) : ℝ := if y ∈ A then (A.card : ℝ)⁻¹ else 0

theorem r₁_nonneg (hG : 0 < flowG L β) (hβ : Subcritical L β) (A : Finset Pt) (y : Pt) :
    0 ≤ r₁ L β A y := by
  have := chi_pos hβ
  unfold r₁; positivity

theorem r₂_nonneg (A : Finset Pt) (y : Pt) : 0 ≤ r₂ A y := by
  unfold r₂; split_ifs <;> positivity

theorem row₁ (hL : 1 ≤ L) (hβ : Subcritical L β) (hG : 0 < flowG L β) (hb : 0 ≤ b) (hb1 : b ≤ 1)
    (hξ : 1 ≤ ξ) (hm : (∑' x, twoPoint L β x * wt i ξ b x) ≤ ENNReal.ofReal (4 * chiReal L β))
    (A : Finset Pt) (u : Pt) (hu : u ∈ A) :
    (∑' y, ENNReal.ofReal (r₁ L β A y) * wt i ξ b (y - u)) ≤
      ENNReal.ofReal (4 * Real.exp L / flowG L β) *
        ((A.card : ℝ≥0∞)⁻¹ * ∑ a ∈ A, wt i ξ b (a - u)) := by
  have hχ := chi_pos hβ
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨u, hu⟩
  set q := (flowG L β * chiReal L β * A.card)⁻¹ with hq
  have hq0 : 0 ≤ q := by positivity
  calc (∑' y, ENNReal.ofReal (r₁ L β A y) * wt i ξ b (y - u))
      = ENNReal.ofReal q * ∑' y, ext L β A y * wt i ξ b (y - u) := by
        rw [← ENNReal.tsum_mul_left]
        refine tsum_congr fun y => ?_
        rw [r₁, ENNReal.ofReal_mul hq0, ENNReal.ofReal_toReal (ext_ne_top L β A y), mul_assoc]
    _ ≤ ENNReal.ofReal q * (ENNReal.ofReal (Real.exp L) * ENNReal.ofReal (4 * chiReal L β) *
          ∑ a ∈ A, wt i ξ b (a - u)) := by
        gcongr
        refine (ext_bound hL β A _ (wt_add hb) _ (wt_step hb1 hξ) u).trans ?_
        gcongr
    _ = _ := by
        rw [← mul_assoc, ← mul_assoc, ← mul_assoc, ← ENNReal.ofReal_mul hq0,
          ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_natCast,
          ← ENNReal.ofReal_inv_of_pos hc, ← ENNReal.ofReal_mul (by positivity)]
        congr 2
        rw [hq]
        field_simp

theorem row₂ (A : Finset Pt) (u : Pt) (hu : u ∈ A) :
    (∑' y, ENNReal.ofReal (r₂ A y) * wt i ξ b (y - u)) ≤
      ENNReal.ofReal 1 * ((A.card : ℝ≥0∞)⁻¹ * ∑ a ∈ A, wt i ξ b (a - u)) := by
  have hc : 0 < (A.card : ℝ) := by exact_mod_cast Finset.card_pos.2 ⟨u, hu⟩
  rw [tsum_eq_sum (s := A) fun y hy => by simp [r₂, hy], ENNReal.ofReal_one, one_mul,
    Finset.mul_sum]
  refine Finset.sum_le_sum fun y hy => le_of_eq ?_
  rw [r₂, ite_eq_left hy, ENNReal.ofReal_inv_of_pos hc, ENNReal.ofReal_natCast]

theorem r₂_sum (A : Finset Pt) (z : ℂ) :
    (∑' y : Pt, (r₂ A y : ℂ) * Complex.exp (Complex.I * ((y i / ξ : ℝ) : ℂ) * z)) =
      Xz i ξ z A := by
  rw [tsum_eq_sum (s := A) fun y hy => by simp [r₂, hy], Xz, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y hy => ?_
  rw [r₂, ite_eq_left hy]
  push_cast
  rfl

/-- The contact operator on an exponential mark. -/
theorem contact_exp (hL : 1 ≤ L) (hβ : Subcritical L β) (hb : 0 ≤ b) (hb1 : b ≤ 1) (hξ : 1 ≤ ξ)
    (hm : (∑' x, twoPoint L β x * wt i ξ b x) ≤ ENNReal.ofReal (4 * chiReal L β))
    {z : ℂ} (hz : ‖z‖ ≤ b) (f : Shape → ℂ)
    (hf : ∀ B : Finset Pt, ((B.card : ℝ) : ℂ) * f B =
      ∑ y ∈ B, Complex.exp (Complex.I * ((y i / ξ : ℝ) : ℂ) * z)) (A : Finset Pt) :
    contactOperator L β f A =
      ∑' y : Pt, (r₁ L β A y : ℂ) * Complex.exp (Complex.I * ((y i / ξ : ℝ) : ℂ) * z) := by
  rw [contactOperator_apply hβ A _ f hf, ← tsum_mul_left]
  · refine tsum_congr fun y => ?_
    rw [r₁]
    push_cast
    ring
  · refine ne_top_of_le_ne_top ?_ ((tsum_le_tsum fun y => ?_).trans
      (ext_bound hL β A _ (wt_add (i := i) (ξ := ξ) hb) _ (wt_step hb1 hξ) 0))
    · refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top
        (ne_top_of_le_ne_top ENNReal.ofReal_ne_top hm)) (ENNReal.sum_ne_top.2 fun _ _ => ?_)
      exact ENNReal.ofReal_ne_top
    · refine mul_le_mul' le_rfl ?_
      rw [← ofReal_norm, sub_zero]
      exact ENNReal.ofReal_le_ofReal (norm_exp_le hz)

/-- Real volume-biased means as sums over shapes. -/
theorem vbReal_sum (hβ : Subcritical L β) (N : Shape → ℝ) (hN : ∀ A, 0 ≤ N A) {M : ℝ}
    (hNM : ∀ A : Finset Pt, N A ≤ M) :
    Summable (fun A : Finset Pt => qw L β A * N A) ∧
      (∑' A : Finset Pt, qw L β A * N A) ≤ volumeBiasedReal L β N := by
  have hχ := chi_pos hβ
  let V := volumeBiased L β fun A => ENNReal.ofReal (N A)
  have h1 : V = ∑' A : Finset Pt, ENNReal.ofReal (qw L β A * N A) := by
    simp only [V]
    rw [vb_sum hβ]
    exact tsum_congr fun A => (ENNReal.ofReal_mul (qw_nonneg hβ A)).symm
  have hone : volumeBiased L β (fun _ => 1) = 1 := by
    rw [volumeBiased]
    simp only [mul_one]
    exact ENNReal.div_self (zero_lt_one.trans_le (one_le_susceptibility L β)).ne'
      (susceptibility_lt_top hβ).ne
  have hV : V ≠ ⊤ := by
    have h2 : V ≤ ENNReal.ofReal M := by
      calc V ≤ ∑' A : Finset Pt, ENNReal.ofReal M * (ENNReal.ofReal (qw L β A) * 1) := by
            rw [h1]
            refine tsum_le_tsum fun A => ?_
            rw [ENNReal.ofReal_mul (qw_nonneg hβ A), mul_one, mul_comm]
            gcongr
            exact hNM A
        _ = _ := by rw [ENNReal.tsum_mul_left, ← vb_sum hβ (fun _ => 1), hone, mul_one]
    exact ne_top_of_le_ne_top ENNReal.ofReal_ne_top h2
  have h3 : volumeBiasedReal L β N = V.toReal := by
    have hmeas : AEMeasurable (fun ω => ((cluster ω 0).encard : ℝ≥0∞).toReal * N (cluster ω 0))
        (percolationMeasure L β) := by
      refine ((aemeasurable_comp_cluster' hβ fun A => ENNReal.ofReal
        ((A.encard : ℝ≥0∞).toReal * N A)).ennreal_toReal).congr (ae_of_all _ fun ω => ?_)
      exact ENNReal.toReal_ofReal (mul_nonneg ENNReal.toReal_nonneg (hN _))
    simp only [V]
    rw [volumeBiasedReal, volumeBiased, ENNReal.toReal_div, chiReal_coe,
      integral_eq_lintegral_of_nonneg_ae
        (ae_of_all _ fun ω => mul_nonneg ENNReal.toReal_nonneg (hN _)) hmeas.aestronglyMeasurable]
    congr 2
    refine lintegral_congr_ae ((ae_encard_cluster_ne_top hβ).mono fun ω hω => ?_)
    simp only
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal hω]
  refine real_of_ennreal (fun A => mul_nonneg (qw_nonneg hβ A) (hN A)) ?_ ?_
  · rw [h3]; exact ENNReal.toReal_nonneg
  · rw [h3, ENNReal.ofReal_toReal hV, h1]

theorem norm_Xz_le (x : ℝ) (A : Finset Pt) : ‖Xz i ξ (x : ℂ) A‖ ≤ 1 := by
  rw [Xz, norm_mul, norm_inv, Complex.norm_natCast]
  have h1 : ‖∑ u ∈ A, Complex.exp (Complex.I * ((u i / ξ : ℝ) : ℂ) * x)‖ ≤ A.card := by
    refine (norm_sum_le _ _).trans (le_of_eq ?_)
    rw [Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun u _ => ?_]
    · simp
    · rw [mul_assoc, ← Complex.ofReal_mul, mul_comm, Complex.norm_exp_ofReal_mul_I]
  calc _ ≤ (A.card : ℝ)⁻¹ * A.card := by gcongr
    _ ≤ 1 := inv_mul_le_one

theorem Xz_mul (z : ℂ) (B : Finset Pt) : ((B.card : ℝ) : ℂ) * Xz i ξ z B =
    ∑ y ∈ B, Complex.exp (Complex.I * ((y i / ξ : ℝ) : ℂ) * z) := by
  rcases B.eq_empty_or_nonempty with rfl | hB
  · simp
  · have : (B.card : ℂ) ≠ 0 := by exact_mod_cast hB.card_pos.ne'
    rw [Xz]
    push_cast
    rw [← mul_assoc, mul_inv_cancel₀ this, one_mul]

theorem fourier_eq (hξ : 0 < ξ) (x : ℝ) (B : Finset Pt) :
    fourierMark (axis i (x / (2 * Real.pi * ξ))) B = Xz i ξ x B := by
  rw [fourierMark, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    Finset.tsum_subtype' B fun y => mFourier y (axis i (x / (2 * Real.pi * ξ))), Xz]
  simp_rw [axis_mark i hξ]
  push_cast
  rfl

theorem expMean_eq (t : ℝ) (B : Finset Pt) :
    ((expMean i (-(t / ξ)) B : ℝ) : ℂ) = Xz i ξ (Complex.I * t) B := by
  rw [expMean, sizeR, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast,
    Finset.tsum_subtype' B fun y => expWeight i (-(t / ξ)) y, Xz, div_eq_inv_mul]
  push_cast
  congr 1
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [expWeight, Complex.ofReal_exp]
  congr 1
  push_cast
  linear_combination ((y i : ℂ) / ξ * t) * (-Complex.I_mul_I)

end Z6.TwoPoint.Tilt
end
