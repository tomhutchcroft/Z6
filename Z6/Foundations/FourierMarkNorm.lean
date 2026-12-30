module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Foundations.TwoPoint
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.CovarianceSign
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Statements.IsISELaw
public import Z6.Foundations.Rerooting

/-!
# Mass transport for the Fourier mark

For `θ ∈ (ℝ/ℤ)⁶` (frequency `k = 2πθ`) the mark `X_k(A) = |A|⁻¹ ∑_(x ∈ A) e^(ik·x)` satisfies
`Ê|X_k|² = φ_k` below `β_c` (`fourier_mark_norm`).

**Proof.** For a finite cluster `K`, `|K| |X_k(K)|² = |K|⁻¹ ∑_(w, y ∈ K) cos(k·(y - w))`. Writing
`cos = (1 + cos) - 1` with `1 + cos ≥ 0`, the mass `F(A, w) = |A|⁻¹ ∑_(y ∈ A) (1 + cos(k·(y -
w)))` is translation invariant, so the rooted-law mass transport
`lintegral_tsum_cluster_of_invariant` gives `𝔼 ∑_(w ∈ K) F(K, w) = 𝔼[|K| F(K, 0)] = ∑_y τ(y) (1 +
cos(k·y)) = χ + ∑_y τ(y) cos(k·y)`. Subtracting `𝔼|K| = χ` and dividing by `χ` gives `∑_y μ(y)
cos(k·y) = Re φ_k = φ_k`.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary23

/-- `|∑_(x ∈ s) e^(ik·x)|² = ∑_(w, y ∈ s) cos(k·(y - w))`. -/
theorem norm_sum_mFourier_sq (θ : UnitAddTorus (Fin 6)) (s : Finset (Fin 6 → ℤ)) :
    ‖∑ x ∈ s, mFourier x θ‖ ^ 2 = ∑ w ∈ s, ∑ y ∈ s, (mFourier (y - w) θ).re := by
  have h : (∑ x ∈ s, mFourier x θ) * conj (∑ x ∈ s, mFourier x θ) =
      ∑ w ∈ s, ∑ y ∈ s, mFourier (y - w) θ := by
    rw [map_sum, Finset.sum_mul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun y _ => ?_
    rw [sub_eq_add_neg, mFourier_add, mFourier_neg]
  have h' := congrArg Complex.re h
  rw [Complex.mul_conj, Complex.ofReal_re, Complex.re_sum] at h'
  simp_rw [Complex.re_sum] at h'
  rw [← Complex.normSq_eq_norm_sq, h']

theorem norm_mFourier_apply_le (θ : UnitAddTorus (Fin 6)) (z : Fin 6 → ℤ) :
    ‖mFourier z θ‖ ≤ 1 := by
  have h := ContinuousMap.norm_coe_le_norm (mFourier z) θ
  rwa [mFourier_norm] at h

theorem abs_re_mFourier_le (θ : UnitAddTorus (Fin 6)) (z : Fin 6 → ℤ) :
    |(mFourier z θ).re| ≤ 1 :=
  (Complex.abs_re_le_norm _).trans (norm_mFourier_apply_le θ z)

theorem one_add_re_mFourier_nonneg (θ : UnitAddTorus (Fin 6)) (z : Fin 6 → ℤ) :
    0 ≤ 1 + (mFourier z θ).re := by
  have h := abs_le.1 (abs_re_mFourier_le θ z)
  linarith [h.1]

/-- The transported mass `F(A, w) = |A|⁻¹ ∑_(y ∈ A) (1 + cos(k·(y - w)))`. -/
noncomputable def transportMass (θ : UnitAddTorus (Fin 6))
    (p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ)) : ℝ≥0∞ :=
  (p.1.encard : ℝ≥0∞)⁻¹ *
    ∑' y : p.1, ENNReal.ofReal (1 + (mFourier ((y : Fin 6 → ℤ) - p.2) θ).re)

theorem transportMass_add (θ : UnitAddTorus (Fin 6)) (A : Set (Fin 6 → ℤ))
    (w x : Fin 6 → ℤ) : transportMass θ ((· + x) '' A, w + x) = transportMass θ (A, w) := by
  simp only [transportMass]
  rw [(add_left_injective x).injOn.encard_image,
    tsum_image (fun y => ENNReal.ofReal (1 + (mFourier (y - (w + x)) θ).re))
      (add_left_injective x).injOn]
  simp only [add_sub_add_right_eq_sub]

/-- The pointwise identity on a finite nonempty cluster:
`|A| |X_k(A)|² = ∑_(w ∈ A) F(A, w) - |A|`. -/
theorem mul_norm_sq_eq (θ : UnitAddTorus (Fin 6)) (A : Set (Fin 6 → ℤ)) (s : Finset (Fin 6 → ℤ))
    (hA : (s : Set (Fin 6 → ℤ)) = A) (hs : s.Nonempty) :
    (A.encard : ℝ≥0∞).toReal *
        ‖(((A.encard : ℝ≥0∞).toReal : ℂ))⁻¹ * ∑' x : A, mFourier (x : Fin 6 → ℤ) θ‖ ^ 2 =
      (∑' w : A, transportMass θ (A, w)).toReal - (A.encard : ℝ≥0∞).toReal := by
  subst hA
  have hpos : (0 : ℝ) < s.card := by exact_mod_cast hs.card_pos
  simp only [transportMass, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
    ENNReal.toReal_natCast]
  rw [Finset.tsum_subtype' s (fun x => mFourier x θ),
    Finset.tsum_subtype' s (fun w => ((s.card : ℝ≥0∞))⁻¹ * ∑' y : (s : Set (Fin 6 → ℤ)),
      ENNReal.ofReal (1 + (mFourier ((y : Fin 6 → ℤ) - w) θ).re))]
  have hin : ∀ w, ∑' y : (s : Set (Fin 6 → ℤ)),
      ENNReal.ofReal (1 + (mFourier ((y : Fin 6 → ℤ) - w) θ).re) =
        ∑ y ∈ s, ENNReal.ofReal (1 + (mFourier (y - w) θ).re) :=
    fun w => Finset.tsum_subtype' s (fun y => ENNReal.ofReal (1 + (mFourier (y - w) θ).re))
  simp_rw [hin]
  rw [ENNReal.toReal_sum fun w _ => ENNReal.mul_ne_top (ENNReal.inv_ne_top.2 (by
      exact_mod_cast hs.card_pos.ne')) (ENNReal.sum_ne_top.2 fun _ _ => ENNReal.ofReal_ne_top)]
  simp_rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast]
  simp_rw [ENNReal.toReal_sum fun _ _ => ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (one_add_re_mFourier_nonneg θ _), Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul, mul_one, ← Finset.mul_sum, Finset.sum_add_distrib,
    Finset.sum_const, nsmul_eq_mul]
  rw [norm_mul, mul_pow, norm_sum_mFourier_sq, norm_inv, Complex.norm_real, Real.norm_natCast]
  field_simp
  ring

/-- **Mass transport.** `𝔼 ∑_(w ∈ K) F(K, w) = ∑_y τ(y) (1 + cos(k·y))` below `β_c`. -/
theorem lintegral_tsum_transportMass {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    ∫⁻ ω, ∑' w : cluster ω 0, transportMass θ (cluster ω 0, w) ∂percolationMeasure L β =
      ∑' y, twoPoint L β y * ENNReal.ofReal (1 + (mFourier y θ).re) := by
  classical
  rw [lintegral_tsum_cluster_of_invariant hβ _ (transportMass_add θ)]
  have h1 : ∀ᵐ ω ∂percolationMeasure L β,
      ((cluster ω 0).encard : ℝ≥0∞) * transportMass θ (cluster ω 0, 0) =
        ∑' y, {ω' : Bond → Bool | y ∈ cluster ω' 0}.indicator
          (fun _ => ENNReal.ofReal (1 + (mFourier y θ).re)) ω := by
    refine (ae_encard_cluster_ne_top hβ).mono fun ω h => ?_
    simp only [transportMass]
    rw [← mul_assoc, ENNReal.mul_inv_cancel
      (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne' h, one_mul,
      tsum_subtype (cluster ω 0) fun y => ENNReal.ofReal (1 + (mFourier (y - 0) θ).re)]
    refine tsum_congr fun y => ?_
    simp only [Set.indicator_apply, Set.mem_ofPred_eq, sub_zero]
  rw [lintegral_congr_ae h1, lintegral_tsum fun y =>
    (measurable_const.indicator (measurableSet_mem_cluster y)).aemeasurable]
  refine tsum_congr fun y => ?_
  rw [lintegral_indicator_const (measurableSet_mem_cluster y), twoPoint, mul_comm]

theorem tsum_twoPoint_mul_ne_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    ∑' y, twoPoint L β y * ENNReal.ofReal (1 + (mFourier y θ).re) ≠ ⊤ := by
  have hle : ∀ y, twoPoint L β y * ENNReal.ofReal (1 + (mFourier y θ).re) ≤
      twoPoint L β y * 2 := by
    intro y
    have h := abs_le.1 (abs_re_mFourier_le θ y)
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by simp]
    gcongr
    linarith [h.2]
  refine ne_top_of_le_ne_top ?_ (tsum_le_tsum hle)
  rw [ENNReal.tsum_mul_right, tsum_twoPoint]
  exact ENNReal.mul_ne_top (susceptibility_lt_top hβ).ne ENNReal.ofNat_ne_top

theorem summable_twoPoint_mul_re {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    Summable fun y => (twoPoint L β y).toReal * (mFourier y θ).re := by
  refine Summable.of_norm_bounded (summable_twoPoint_toReal hβ) fun y => ?_
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact mul_le_of_le_one_right ENNReal.toReal_nonneg (abs_re_mFourier_le θ y)

theorem toReal_tsum_twoPoint_mul {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    (∑' y, twoPoint L β y * ENNReal.ofReal (1 + (mFourier y θ).re)).toReal =
      chiReal L β + ∑' y, (twoPoint L β y).toReal * (mFourier y θ).re := by
  rw [ENNReal.tsum_toReal_eq fun y =>
    ENNReal.mul_ne_top (twoPoint_ne_top L β y) ENNReal.ofReal_ne_top]
  have h : ∀ y, (twoPoint L β y * ENNReal.ofReal (1 + (mFourier y θ).re)).toReal =
      (twoPoint L β y).toReal + (twoPoint L β y).toReal * (mFourier y θ).re := by
    intro y
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (one_add_re_mFourier_nonneg θ y), mul_add,
      mul_one]
  rw [tsum_congr h, Summable.tsum_add (summable_twoPoint_toReal hβ)
    (summable_twoPoint_mul_re hβ θ), ← ENNReal.tsum_toReal_eq (twoPoint_ne_top L β),
    tsum_twoPoint, chiReal_coe]

/-- `φ_k = χ⁻¹ ∑_y τ(y) cos(k·y)`. -/
theorem phi_eq_tsum {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    phi L β θ = (∑' y, (twoPoint L β y).toReal * (mFourier y θ).re) / chiReal L β := by
  have hs : Summable fun x => (normalizedTwoPoint L β x : ℂ) • mFourier x θ := by
    refine Summable.of_norm_bounded (summable_normalizedTwoPoint hβ) fun x => ?_
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (normalizedTwoPoint_nonneg L β x)]
    exact mul_le_of_le_one_right (normalizedTwoPoint_nonneg L β x) (norm_mFourier_apply_le θ x)
  rw [phi, phiHat, Complex.re_tsum hs, ← tsum_div_const]
  refine tsum_congr fun y => ?_
  rw [smul_eq_mul, Complex.re_ofReal_mul, normalizedTwoPoint]
  ring

end Auxiliary23

/-- **Mass transport for the Fourier mark.** Below `β_c`, for every frequency (`k = 2πθ`) the mark
`X_k(A) = |A|⁻¹ ∑_(x ∈ A) e^(ik·x)` has `‖X_k‖₂² = Ê|X_k|² = φ_k`. -/
theorem fourier_mark_norm {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (θ : UnitAddTorus (Fin 6)) :
    volumeBiasedReal L β (fun A =>
        ‖(((A.encard : ℝ≥0∞).toReal : ℂ))⁻¹ * ∑' x : A, mFourier (x : Fin 6 → ℤ) θ‖ ^ 2) =
      phi L β θ := by
  rw [volumeBiasedReal, Auxiliary23.phi_eq_tsum hβ θ]
  congr 1
  have hae : ∀ᵐ ω ∂percolationMeasure L β,
      ((cluster ω 0).encard : ℝ≥0∞).toReal *
          ‖((((cluster ω 0).encard : ℝ≥0∞).toReal : ℂ))⁻¹ *
            ∑' x : cluster ω 0, mFourier (x : Fin 6 → ℤ) θ‖ ^ 2 =
        (∑' w : cluster ω 0, Auxiliary23.transportMass θ (cluster ω 0, w)).toReal -
          ((cluster ω 0).encard : ℝ≥0∞).toReal := by
    refine (ae_encard_cluster_ne_top hβ).mono fun ω h => ?_
    have hfin : (cluster ω 0).Finite := Set.encard_ne_top_iff.1 (ENat.toENNReal_ne_top.1 h)
    obtain ⟨s, hs⟩ := hfin.exists_finset_coe
    have hne : s.Nonempty := by
      rw [← Finset.coe_nonempty, hs]
      exact ⟨0, mem_cluster_self ω 0⟩
    exact Auxiliary23.mul_norm_sq_eq θ (cluster ω 0) s hs hne
  have hΦm : AEMeasurable (fun ω => ∑' w : cluster ω 0, Auxiliary23.transportMass θ (cluster ω 0, w))
      (percolationMeasure L β) :=
    aemeasurable_comp_cluster' hβ fun A => ∑' w : A, Auxiliary23.transportMass θ (A, w)
  have hΦ : ∫⁻ ω, ∑' w : cluster ω 0, Auxiliary23.transportMass θ (cluster ω 0, w)
      ∂percolationMeasure L β ≠ ⊤ := by
    rw [Auxiliary23.lintegral_tsum_transportMass hβ θ]
    exact Auxiliary23.tsum_twoPoint_mul_ne_top hβ θ
  have hχ : ∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β ≠ ⊤ :=
    (susceptibility_lt_top hβ).ne
  rw [integral_congr_ae hae, integral_sub (integrable_toReal_of_lintegral_ne_top hΦm hΦ)
      (integrable_toReal_of_lintegral_ne_top measurable_encard_cluster.aemeasurable hχ),
    integral_toReal hΦm (ae_lt_top' hΦm hΦ),
    integral_toReal measurable_encard_cluster.aemeasurable
      (ae_lt_top' measurable_encard_cluster.aemeasurable hχ),
    Auxiliary23.lintegral_tsum_transportMass hβ θ, Auxiliary23.toReal_tsum_twoPoint_mul hβ θ, chiReal_coe]
  have : (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) ∂percolationMeasure L β) =
      susceptibility L β := rfl
  rw [this]
  ring

end Z6

end
