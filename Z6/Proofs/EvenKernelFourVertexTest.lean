module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.CovarianceSign
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Foundations.TreeGraph
public import Z6.Foundations.TwoPoint
public import Z6.Statements.IsISELaw
public import Z6.Defs.Entry
import Z6.Defs.Sec5

/-!
# The four-vertex test for even kernels

The conditional theorem `even_kernel_four_vertex_test_of_inputs` takes the four-point tree-graph
bound and the stopped normalized volume moments as hypotheses.  The proof splits `|g|` at height
`a ξ⁻⁶`: the low part is bounded by `a Z` and uses the third normalized volume moment, the high
part uses the tree bound, Hölder, and the scaled Hausdorff-Young inequality; then `a` is balanced.
-/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary215

/-- Pointwise splitting of the tested energy at height `a ξ⁻⁶`. -/
theorem pointwise_split {a ξ ζ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hζ : 0 < ζ)
    (g gt : (Fin 6 → ℤ) → ℝ) (hgt : ∀ x, gt x = if a / ξ ^ 6 < |g x| then |g x| else 0)
    (A : Set (Fin 6 → ℤ)) :
    ENNReal.ofReal (((ξ ^ 6 * (((A.encard : ℝ≥0∞).toReal)⁻¹ *
        ∑' x : A, ∑' y : A, g ((x : Fin 6 → ℤ) - y))) / ζ) ^ 2) ≤
      2 * ENNReal.ofReal ((a * ((A.encard : ℝ≥0∞).toReal / ζ)) ^ 2) +
      2 * ENNReal.ofReal (((ξ ^ 6 * (((A.encard : ℝ≥0∞).toReal)⁻¹ *
        ∑' x : A, ∑' y : A, gt ((x : Fin 6 → ℤ) - y))) / ζ) ^ 2) := by
  by_cases hfin : A.Finite
  · have : Fintype A := hfin.fintype
    have hn : ((A.encard : ℝ≥0∞).toReal) = (Fintype.card A : ℝ) := by
      have h1 : A.ncard = Fintype.card A := by
        rw [← Nat.card_coe_set_eq, Nat.card_eq_fintype_card]
      rw [← hfin.cast_ncard_eq, h1]
      simp only [ENat.toENNReal_coe, ENNReal.toReal_natCast]
    set n : ℝ := (A.encard : ℝ≥0∞).toReal with hndef
    have hn0 : 0 ≤ n := ENNReal.toReal_nonneg
    simp_rw [tsum_fintype]
    set c : ℝ := a / ξ ^ 6 with hc
    have hc0 : 0 < c := by positivity
    have hgt0 : ∀ z, 0 ≤ gt z := fun z => by
      rw [hgt z]; split_ifs <;> simp
    have hgb : ∀ z, |g z| ≤ c + gt z := fun z => by
      rw [hgt z]; split_ifs with h
      · linarith
      · linarith [not_lt.1 h]
    set S : ℝ := ∑ x : A, ∑ y : A, g ((x : Fin 6 → ℤ) - y) with hS
    set Sg : ℝ := ∑ x : A, ∑ y : A, gt ((x : Fin 6 → ℤ) - y) with hSg
    have hSg0 : 0 ≤ Sg := Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hgt0 _
    have hSb : |S| ≤ n ^ 2 * c + Sg := by
      calc |S| ≤ ∑ x : A, ∑ y : A, |g ((x : Fin 6 → ℤ) - y)| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun x _ => ?_)
            exact Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ x : A, ∑ y : A, (c + gt ((x : Fin 6 → ℤ) - y)) :=
            Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hgb _
        _ = n ^ 2 * c + Sg := by
            simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hSg]
            rw [hn]; ring
    have hnn : n⁻¹ * n ^ 2 ≤ n := by
      rcases eq_or_ne n 0 with h | h
      · simp [h]
      · rw [pow_two, ← mul_assoc, inv_mul_cancel₀ h, one_mul]
    set u : ℝ := a * (n / ζ) with hu
    set v : ℝ := (ξ ^ 6 * (n⁻¹ * Sg)) / ζ with hv
    have hu0 : 0 ≤ u := by positivity
    have hv0 : 0 ≤ v := by positivity
    have hX : |(ξ ^ 6 * (n⁻¹ * S)) / ζ| ≤ u + v := by
      have habs : |(ξ ^ 6 * (n⁻¹ * S)) / ζ| = ξ ^ 6 * (n⁻¹ * |S|) / ζ := by
        rw [abs_div, abs_of_pos hζ, abs_mul, abs_of_pos (by positivity : 0 < ξ ^ 6), abs_mul,
          abs_of_nonneg (inv_nonneg.2 hn0)]
      have h1 : n⁻¹ * |S| ≤ n * c + n⁻¹ * Sg := by
        calc n⁻¹ * |S| ≤ n⁻¹ * (n ^ 2 * c + Sg) := by gcongr
          _ = (n⁻¹ * n ^ 2) * c + n⁻¹ * Sg := by ring
          _ ≤ n * c + n⁻¹ * Sg := by gcongr
      have h2 : ξ ^ 6 * c = a := by rw [hc]; field_simp
      have h3 : u + v = ξ ^ 6 * (n * c + n⁻¹ * Sg) / ζ := by
        rw [hu, hv, ← h2]; ring
      rw [habs, h3]
      gcongr
    have hsq : ((ξ ^ 6 * (n⁻¹ * S)) / ζ) ^ 2 ≤ 2 * u ^ 2 + 2 * v ^ 2 := by
      calc ((ξ ^ 6 * (n⁻¹ * S)) / ζ) ^ 2 = |(ξ ^ 6 * (n⁻¹ * S)) / ζ| ^ 2 := (sq_abs _).symm
        _ ≤ (u + v) ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hX 2
        _ ≤ 2 * u ^ 2 + 2 * v ^ 2 := by nlinarith [sq_nonneg (u - v)]
    calc ENNReal.ofReal (((ξ ^ 6 * (n⁻¹ * S)) / ζ) ^ 2) ≤ ENNReal.ofReal (2 * u ^ 2 + 2 * v ^ 2) :=
          ENNReal.ofReal_le_ofReal hsq
      _ = 2 * ENNReal.ofReal (u ^ 2) + 2 * ENNReal.ofReal (v ^ 2) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_mul (by norm_num)]
          simp
  · have h : (A.encard : ℝ≥0∞) = ⊤ := by
      rw [Set.Infinite.encard_eq hfin]; simp
    simp [h]

theorem volumeBiased_mono {L : ℕ} {β : ℝ≥0} {F G : Set (Fin 6 → ℤ) → ℝ≥0∞}
    (h : ∀ A, F A ≤ G A) : volumeBiased L β F ≤ volumeBiased L β G := by
  unfold volumeBiased
  exact ENNReal.div_le_div_right (lintegral_mono fun ω => by gcongr; exact h _) _

theorem volumeBiased_add {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F G : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β (fun A => F A + G A) = volumeBiased L β F + volumeBiased L β G := by
  rw [volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ, volumeBiased_eq_tsum hβ,
    ← ENNReal.add_div, ← tsum_add]
  congr 1
  exact tsum_congr fun _ => by ring

theorem volumeBiased_low {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {a : ℝ}
    (hζ : 0 < zetaReal L β) :
    volumeBiased L β (fun A => ENNReal.ofReal ((a * ((A.encard : ℝ≥0∞).toReal / zetaReal L β)) ^ 2))
      = ENNReal.ofReal (a ^ 2) *
        volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) := by
  rw [← volumeBiased_const_mul hβ]
  congr 1
  funext A
  have h0 : 0 ≤ normalizedVolume L β A := by unfold normalizedVolume; positivity
  rw [← ENNReal.ofReal_pow h0, ← ENNReal.ofReal_mul (by positivity), mul_pow]
  rfl

theorem scaling_algebra {a ξ S p : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (hS : 0 ≤ S) (hp : 0 < p) :
    ξ ^ (6 * (1 - (p / 2)⁻¹)) * ((a / ξ ^ 6) ^ (p / 2 - 2) * S) ^ (1 / (p / 2)) =
      a ^ (1 - 4 / p) * (ξ ^ 3 * S ^ ((1 : ℝ) / 2)) ^ (4 / p) := by
  have h6 : ∀ e : ℝ, (ξ ^ 6) ^ e = ξ ^ (6 * e) := fun e => by
    rw [← Real.rpow_natCast, ← Real.rpow_mul hξ.le]; norm_cast
  have h3 : ξ ^ 3 = ξ ^ (3 : ℝ) := by norm_cast
  have hq : 0 ≤ a / ξ ^ 6 := by positivity
  rw [Real.mul_rpow (Real.rpow_nonneg hq _) hS, ← Real.rpow_mul hq, h3,
    Real.mul_rpow (by positivity) (Real.rpow_nonneg hS _), ← Real.rpow_mul hξ.le,
    ← Real.rpow_mul hS, Real.div_rpow ha.le (by positivity), h6]
  have e1 : (p / 2 - 2) * (1 / (p / 2)) = 1 - 4 / p := by field_simp; ring
  have e2 : 1 / (p / 2) = 1 / 2 * (4 / p) := by field_simp; ring
  rw [e1, e2]
  have e3 : ξ ^ (6 * (1 - (p / 2)⁻¹)) / ξ ^ (6 * (1 - 4 / p)) = ξ ^ (3 * (4 / p)) := by
    rw [← Real.rpow_sub hξ]
    congr 1
    field_simp
    ring
  calc ξ ^ (6 * (1 - (p / 2)⁻¹)) * (a ^ (1 - 4 / p) / ξ ^ (6 * (1 - 4 / p)) * S ^ (1 / 2 * (4 / p)))
      = a ^ (1 - 4 / p) * (ξ ^ (6 * (1 - (p / 2)⁻¹)) / ξ ^ (6 * (1 - 4 / p))) *
          S ^ (1 / 2 * (4 / p)) := by ring
    _ = _ := by rw [e3]; ring

theorem scaled_gt_le {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β) {a : ℝ} (ha : 0 < a) {p : ℝ}
    (hp : 3 < p) (hp4 : p ≤ 4) (g : (Fin 6 → ℤ) → ℝ) (hg2 : Summable fun x => g x ^ 2)
    (gt : (Fin 6 → ℤ) → ℝ)
    (hgt : ∀ x, gt x = if a / corrLength L β ^ 6 < |g x| then |g x| else 0) :
    scaledNorm L β (ENNReal.ofReal (p / 2)) (fun x => (gt x : ℂ)) ≤
      ENNReal.ofReal (a ^ (1 - 4 / p) *
        (corrLength L β ^ 3 * (∑' x, g x ^ 2) ^ ((1 : ℝ) / 2)) ^ (4 / p)) := by
  have hs : 0 < p / 2 := by linarith
  have hs2 : p / 2 - 2 ≤ 0 := by linarith
  set ξ := corrLength L β with hξdef
  set c : ℝ := a / ξ ^ 6 with hc
  have hc0 : 0 < c := by positivity
  set S : ℝ := ∑' x, g x ^ 2 with hSdef
  have hS0 : 0 ≤ S := tsum_nonneg fun _ => sq_nonneg _
  have hpt : ∀ x, |gt x| ^ (p / 2) ≤ c ^ (p / 2 - 2) * g x ^ 2 := by
    intro x
    rw [hgt x]
    split_ifs with h
    · rw [abs_abs]
      have hpos : 0 < |g x| := hc0.trans h
      calc |g x| ^ (p / 2) = |g x| ^ (p / 2 - 2) * |g x| ^ (2 : ℝ) := by
            rw [← Real.rpow_add hpos]; congr 1; ring
        _ ≤ c ^ (p / 2 - 2) * g x ^ 2 := by
            have h1 : |g x| ^ (p / 2 - 2) ≤ c ^ (p / 2 - 2) :=
              Real.rpow_le_rpow_of_nonpos hc0 h.le hs2
            have h2 : |g x| ^ (2 : ℝ) = g x ^ 2 := by
              rw [Real.rpow_two, sq_abs]
            rw [h2]
            gcongr
    · simp only [abs_zero]
      rw [Real.zero_rpow hs.ne']
      positivity
  rw [scaledNorm, eLpNorm_count_eq_tsum (by simpa using hs) ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal hs.le]
  have hsum : ∑' x, ‖(gt x : ℂ)‖ₑ ^ (p / 2) ≤ ENNReal.ofReal (c ^ (p / 2 - 2) * S) := by
    calc ∑' x, ‖(gt x : ℂ)‖ₑ ^ (p / 2) ≤ ∑' x, ENNReal.ofReal (c ^ (p / 2 - 2) * g x ^ 2) := by
          refine tsum_le_tsum fun x => ?_
          rw [← ofReal_norm, Complex.norm_real, Real.norm_eq_abs,
            ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hs.le]
          exact ENNReal.ofReal_le_ofReal (hpt x)
      _ = ENNReal.ofReal (c ^ (p / 2 - 2) * S) := by
          rw [← ENNReal.ofReal_tsum_of_nonneg (fun x => by positivity)
            (hg2.mul_left _), tsum_mul_left]
  calc ENNReal.ofReal (ξ ^ (6 * (1 - (p / 2)⁻¹))) * (∑' x, ‖(gt x : ℂ)‖ₑ ^ (p / 2)) ^ (1 / (p / 2))
      ≤ ENNReal.ofReal (ξ ^ (6 * (1 - (p / 2)⁻¹))) *
          (ENNReal.ofReal (c ^ (p / 2 - 2) * S)) ^ (1 / (p / 2)) := by gcongr
    _ = ENNReal.ofReal (ξ ^ (6 * (1 - (p / 2)⁻¹)) * (c ^ (p / 2 - 2) * S) ^ (1 / (p / 2))) := by
        rw [ENNReal.ofReal_rpow_of_nonneg (by positivity) (by positivity),
          ← ENNReal.ofReal_mul (by positivity)]
    _ = _ := by rw [scaling_algebra ha hξ hS0 (by linarith)]

theorem norm_mFourier_le_one (θ : UnitAddTorus (Fin 6)) (z : Fin 6 → ℤ) :
    ‖mFourier z θ‖ ≤ 1 := by
  have h := ContinuousMap.norm_coe_le_norm (mFourier z) θ
  rwa [mFourier_norm] at h

theorem continuous_fourier_series {f : (Fin 6 → ℤ) → ℂ} (hf : Summable fun x => ‖f x‖) :
    Continuous fun θ : UnitAddTorus (Fin 6) => ∑' x, f x • mFourier x θ := by
  refine continuous_tsum (u := fun x => ‖f x‖) (fun x => ?_) hf fun x θ => ?_
  · exact (mFourier x).continuous.const_smul (f x)
  · rw [norm_smul]
    exact mul_le_of_le_one_right (norm_nonneg _) (norm_mFourier_le_one θ x)

theorem continuous_phi {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) :
    Continuous (phi L β) := by
  have h : Continuous fun θ : UnitAddTorus (Fin 6) =>
      ∑' x, (normalizedTwoPoint L β x : ℂ) • mFourier x θ := by
    refine continuous_fourier_series (Summable.of_norm_bounded (summable_normalizedTwoPoint hβ) ?_)
    intro x
    rw [norm_norm, Complex.norm_real]
    exact (Real.norm_of_nonneg (normalizedTwoPoint_nonneg L β x)).le
  exact Complex.continuous_re.comp h

theorem summable_gt {a ξ : ℝ} (ha : 0 < a) (hξ : 0 < ξ) (g gt : (Fin 6 → ℤ) → ℝ)
    (hg2 : Summable fun x => g x ^ 2)
    (hgt : ∀ x, gt x = if a / ξ ^ 6 < |g x| then |g x| else 0) :
    Summable fun x => ‖(gt x : ℂ)‖ := by
  have hc : 0 < (a / ξ ^ 6) ^ 2 := by positivity
  have hfin := (Filter.eventually_cofinite.1
    (hg2.tendsto_cofinite_zero.eventually (gt_mem_nhds hc)))
  refine (hasSum_sum_of_ne_finset_zero (s := hfin.toFinset) fun x hx => ?_).summable
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, not_not] at hx
  have hle : |g x| ≤ a / ξ ^ 6 := by
    by_contra h
    have h' := not_le.1 h
    have : (a / ξ ^ 6) ^ 2 < g x ^ 2 := by
      rw [← sq_abs (g x)]; exact pow_lt_pow_left₀ h' (by positivity) two_ne_zero
    exact lt_asymm hx this
  simp [hgt x, not_lt.2 hle]

theorem phi_part {L : ℕ} {β : ℝ≥0} {p : ℝ} (hp : 0 < p)
    (hφ : AEStronglyMeasurable (phi L β) (nuMeasure L β)) :
    (∫⁻ θ, ENNReal.ofReal (phi L β θ ^ 2) ^ (p / 2) ∂nuMeasure L β) ^ (1 / (p / 2)) =
      (eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β)) ^ 2 := by
  have hp0 : ENNReal.ofReal p ≠ 0 := by simpa using hp
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal hp0 ENNReal.ofReal_ne_top hφ,
    ENNReal.toReal_ofReal hp.le]
  have h1 : ∀ θ, ENNReal.ofReal (phi L β θ ^ 2) ^ (p / 2) = ‖phi L β θ‖ₑ ^ p := by
    intro θ
    rw [ENNReal.ofReal_rpow_of_nonneg (sq_nonneg _) (by positivity), ← ofReal_norm,
      ENNReal.ofReal_rpow_of_nonneg (norm_nonneg _) hp.le, Real.norm_eq_abs]
    congr 1
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    congr 1
    push_cast
    ring
  simp_rw [h1]
  rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
  congr 1
  push_cast
  field_simp

theorem high_integral_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) {a : ℝ} (ha : 0 < a) {p : ℝ} (hp : 3 < p) (hp4 : p ≤ 4)
    (g : (Fin 6 → ℤ) → ℝ) (hg2 : Summable fun x => g x ^ 2) (gt : (Fin 6 → ℤ) → ℝ)
    (hgt : ∀ x, gt x = if a / corrLength L β ^ 6 < |g x| then |g x| else 0) :
    ∫⁻ θ, ‖∑' x, (gt x : ℂ) • mFourier x θ‖ₑ * ENNReal.ofReal (phi L β θ ^ 2)
        ∂nuMeasure L β ≤
      ENNReal.ofReal (a ^ (1 - 4 / p) *
        (corrLength L β ^ 3 * (∑' x, g x ^ 2) ^ ((1 : ℝ) / 2)) ^ (4 / p)) *
      (eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β)) ^ 2 := by
  have hsum := summable_gt ha hξ g gt hg2 hgt
  have hs1 : 1 < p / 2 := by linarith
  have hconj : (p / 2).HolderConjugate (Real.conjExponent (p / 2)) :=
    Real.HolderConjugate.conjExponent hs1
  set r := Real.conjExponent (p / 2) with hr
  have hr1 : 0 < r := hconj.symm.pos
  have hHY : eLpNorm (fun θ => ∑' x, (gt x : ℂ) • mFourier x θ) (ENNReal.ofReal r)
      (nuMeasure L β) ≤ scaledNorm L β (ENNReal.ofReal (p / 2)) (fun x => (gt x : ℂ)) := by
    have := hconj.ennrealOfReal
    refine eLpNorm_tsum_smul_mFourier_nuMeasure_le L β hsum (p := ENNReal.ofReal (p / 2))
      (q := ENNReal.ofReal r) ?_
    calc ENNReal.ofReal (p / 2) ≤ ENNReal.ofReal 2 := ENNReal.ofReal_le_ofReal (by linarith)
      _ = 2 := by simp
  have hφ := continuous_phi hβ
  have hcont := continuous_fourier_series hsum
  have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq (nuMeasure L β) hconj.symm
    (f := fun θ => ‖∑' x, (gt x : ℂ) • mFourier x θ‖ₑ)
    (g := fun θ => ENNReal.ofReal (phi L β θ ^ 2))
    hcont.eNorm.aemeasurable (by fun_prop)
  have h1 : (∫⁻ θ, ‖∑' x, (gt x : ℂ) • mFourier x θ‖ₑ ^ r ∂nuMeasure L β) ^ (1 / r) =
      eLpNorm (fun θ => ∑' x, (gt x : ℂ) • mFourier x θ) (ENNReal.ofReal r) (nuMeasure L β) := by
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hr1) ENNReal.ofReal_ne_top
      hcont.aestronglyMeasurable, ENNReal.toReal_ofReal hr1.le]
  rw [phi_part (by linarith) hφ.aestronglyMeasurable, h1] at hH
  calc _ ≤ _ := hH
    _ ≤ _ := by
      gcongr
      exact hHY.trans (scaled_gt_le hξ ha hp hp4 g hg2 gt hgt)

theorem scaledNorm_two {L : ℕ} {β : ℝ≥0} (hξ : 0 < corrLength L β) (g : (Fin 6 → ℤ) → ℝ)
    (hg2 : Summable fun x => g x ^ 2) :
    scaledNorm L β 2 g =
      ENNReal.ofReal (corrLength L β ^ 3 * (∑' x, g x ^ 2) ^ ((1 : ℝ) / 2)) := by
  have hS0 : 0 ≤ ∑' x, g x ^ 2 := tsum_nonneg fun _ => sq_nonneg _
  rw [scaledNorm, eLpNorm_count_eq_tsum (by norm_num) (by norm_num)]
  have h1 : ∑' x, ‖g x‖ₑ ^ ((2 : ℝ≥0∞).toReal) = ENNReal.ofReal (∑' x, g x ^ 2) := by
    rw [ENNReal.ofReal_tsum_of_nonneg (fun x => sq_nonneg _) hg2]
    refine tsum_congr fun x => ?_
    rw [← ofReal_norm, Real.norm_eq_abs, ENNReal.toReal_ofNat,
      ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) (by norm_num), Real.rpow_two, sq_abs]
  rw [h1, ENNReal.toReal_ofNat, ENNReal.ofReal_rpow_of_nonneg hS0 (by norm_num),
    ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  have : (6 : ℝ) * (1 - (2 : ℝ)⁻¹) = (3 : ℕ) := by norm_num
  rw [this, Real.rpow_natCast]

theorem general_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (hζ : 0 < zetaReal L β) {p : ℝ} (hp : 3 < p) (hp4 : p ≤ 4)
    (g : (Fin 6 → ℤ) → ℝ) (hg2 : Summable fun x => g x ^ 2)
    (hT : ∀ a : ℝ, 0 < a → ∀ gt : (Fin 6 → ℤ) → ℝ,
      (∀ x, gt x = if a / corrLength L β ^ 6 < |g x| then |g x| else 0) →
      volumeBiased L β (fun A => ENNReal.ofReal
        ((corrLength L β ^ 6 *
            ((((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, gt ((x : Fin 6 → ℤ) - y))) /
          zetaReal L β) ^ 2)) ≤
      3 * ENNReal.ofReal ((flowV L β ^ 2)⁻¹) *
        (∫⁻ θ, ‖∑' x, (gt x : ℂ) • mFourier x θ‖ₑ * ENNReal.ofReal (phi L β θ ^ 2)
          ∂nuMeasure L β) ^ 2)
    {C₁ : ℝ} (hE3 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ≤
      ENNReal.ofReal C₁) {a : ℝ} (ha : 0 < a) :
    volumeBiased L β (fun A => ENNReal.ofReal
        (((corrLength L β ^ 6 *
          (((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, g ((x : (Fin 6 → ℤ)) - y))) /
          zetaReal L β) ^ 2)) ≤
      2 * (ENNReal.ofReal (a ^ 2) * ENNReal.ofReal C₁) +
      2 * (3 * ENNReal.ofReal ((flowV L β ^ 2)⁻¹) *
        (ENNReal.ofReal (a ^ (1 - 4 / p) *
          (corrLength L β ^ 3 * (∑' x, g x ^ 2) ^ ((1 : ℝ) / 2)) ^ (4 / p)) *
        (eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β)) ^ 2) ^ 2) := by
  set gt : (Fin 6 → ℤ) → ℝ := fun x => if a / corrLength L β ^ 6 < |g x| then |g x| else 0
    with hgtdef
  have hgt : ∀ x, gt x = if a / corrLength L β ^ 6 < |g x| then |g x| else 0 := fun x => rfl
  calc _ ≤ volumeBiased L β (fun A =>
          2 * ENNReal.ofReal ((a * ((A.encard : ℝ≥0∞).toReal / zetaReal L β)) ^ 2) +
          2 * ENNReal.ofReal (((corrLength L β ^ 6 * (((A.encard : ℝ≥0∞).toReal)⁻¹ *
            ∑' x : A, ∑' y : A, gt ((x : Fin 6 → ℤ) - y))) / zetaReal L β) ^ 2)) :=
        volumeBiased_mono fun A => pointwise_split ha hξ hζ g gt hgt A
    _ = 2 * volumeBiased L β (fun A =>
          ENNReal.ofReal ((a * ((A.encard : ℝ≥0∞).toReal / zetaReal L β)) ^ 2)) +
        2 * volumeBiased L β (fun A => ENNReal.ofReal
          (((corrLength L β ^ 6 * (((A.encard : ℝ≥0∞).toReal)⁻¹ *
            ∑' x : A, ∑' y : A, gt ((x : Fin 6 → ℤ) - y))) / zetaReal L β) ^ 2)) := by
        rw [volumeBiased_add hβ, volumeBiased_const_mul hβ, volumeBiased_const_mul hβ]
    _ ≤ _ := by
        rw [volumeBiased_low hβ hζ]
        gcongr
        refine (hT a ha gt hgt).trans ?_
        gcongr
        exact high_integral_bound hβ hξ ha hp hp4 g hg2 gt hgt

theorem eq_zero_of_small {X : ℝ≥0∞} {C₁ : ℝ}
    (h : ∀ a : ℝ, 0 < a → X ≤ 2 * (ENNReal.ofReal (a ^ 2) * ENNReal.ofReal C₁)) : X = 0 := by
  refine le_antisymm ?_ bot_le
  have e : (fun a : ℝ => 2 * (ENNReal.ofReal (a ^ 2) * ENNReal.ofReal C₁)) =
      fun a => ENNReal.ofReal (2 * (a ^ 2 * C₁)) := by
    funext a
    rw [← ENNReal.ofReal_mul (sq_nonneg a), ← ENNReal.ofReal_ofNat 2,
      ← ENNReal.ofReal_mul (by norm_num)]
  have ht : Tendsto (fun a : ℝ => 2 * (ENNReal.ofReal (a ^ 2) * ENNReal.ofReal C₁))
      (𝓝[>] 0) (𝓝 0) := by
    rw [e]
    have hc : Continuous fun a : ℝ => 2 * (a ^ 2 * C₁) := by fun_prop
    have h0 : Tendsto (fun a : ℝ => 2 * (a ^ 2 * C₁)) (𝓝[>] 0) (𝓝 (2 * (0 ^ 2 * C₁))) :=
      (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    have := ENNReal.tendsto_ofReal h0
    simpa using this
  exact ge_of_tendsto ht (eventually_nhdsWithin_of_forall fun a ha => h a ha)

theorem ofReal_sq_le (x : ℝ) : ENNReal.ofReal x ^ 2 ≤ ENNReal.ofReal (x ^ 2) := by
  rcases le_or_gt 0 x with h | h
  · rw [ENNReal.ofReal_pow h]
  · rw [ENNReal.ofReal_of_nonpos h.le]
    simp

theorem balance {p V φ₀ G₀ C₁ : ℝ} (hp : 3 < p) (hV : 0 < V) (hφ : 0 < φ₀) (hG : 0 < G₀)
    (hC₁ : 0 < C₁) :
    2 * (ENNReal.ofReal ((V ^ (-p / 4) * φ₀ ^ (p / 2) * G₀) ^ 2) * ENNReal.ofReal C₁) +
      2 * (3 * ENNReal.ofReal ((V ^ 2)⁻¹) *
        (ENNReal.ofReal ((V ^ (-p / 4) * φ₀ ^ (p / 2) * G₀) ^ (1 - 4 / p) * G₀ ^ (4 / p)) *
          ENNReal.ofReal φ₀ ^ 2) ^ 2) =
      (ENNReal.ofReal (Real.sqrt (2 * C₁ + 6) * V ^ (-p / 4)) * ENNReal.ofReal φ₀ ^ (p / 2) *
        ENNReal.ofReal G₀) ^ 2 := by
  set a : ℝ := V ^ (-p / 4) * φ₀ ^ (p / 2) * G₀ with ha
  have ha0 : 0 < a := by positivity
  have hkey : a ^ (1 - 4 / p) * G₀ ^ (4 / p) * φ₀ ^ 2 = a * V := by
    have h4 : a ^ (4 / p) = V⁻¹ * φ₀ ^ 2 * G₀ ^ (4 / p) := by
      rw [ha, Real.mul_rpow (by positivity) hG.le, Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hV.le, ← Real.rpow_mul hφ.le]
      have e1 : -p / 4 * (4 / p) = -1 := by field_simp
      have e2 : p / 2 * (4 / p) = (2 : ℕ) := by field_simp; norm_num
      rw [e1, e2, Real.rpow_neg_one, Real.rpow_natCast]
    rw [Real.rpow_sub ha0, Real.rpow_one, h4]
    field_simp
  have hQ : ENNReal.ofReal (a ^ (1 - 4 / p) * G₀ ^ (4 / p)) * ENNReal.ofReal φ₀ ^ 2 =
      ENNReal.ofReal (a * V) := by
    rw [← ENNReal.ofReal_pow hφ.le, ← ENNReal.ofReal_mul (by positivity), hkey]
  rw [hQ]
  have t2 : 3 * ENNReal.ofReal ((V ^ 2)⁻¹) * ENNReal.ofReal (a * V) ^ 2 =
      ENNReal.ofReal (3 * a ^ 2) := by
    rw [← ENNReal.ofReal_pow (by positivity), ← ENNReal.ofReal_ofNat 3,
      ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 1
    field_simp
  have hK : 0 ≤ 2 * C₁ + 6 := by positivity
  have t3 : (ENNReal.ofReal (Real.sqrt (2 * C₁ + 6) * V ^ (-p / 4)) * ENNReal.ofReal φ₀ ^ (p / 2) *
        ENNReal.ofReal G₀) ^ 2 = ENNReal.ofReal ((2 * C₁ + 6) * a ^ 2) := by
    rw [ENNReal.ofReal_rpow_of_nonneg hφ.le (by positivity), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_pow (by positivity)]
    congr 1
    rw [show Real.sqrt (2 * C₁ + 6) * V ^ (-p / 4) * φ₀ ^ (p / 2) * G₀ =
      Real.sqrt (2 * C₁ + 6) * a by rw [ha]; ring, mul_pow, Real.sq_sqrt hK]
  rw [t3, t2, ← ENNReal.ofReal_mul (by positivity : 0 ≤ a ^ 2), ← ENNReal.ofReal_ofNat 2,
    ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by norm_num),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  congr 1
  ring

end Auxiliary215

theorem even_kernel_four_vertex_test_of_inputs
    (h_four_point_tree_bound : ∀ (L : ℕ) (β : ℝ≥0) (_ : (β : ℝ≥0∞) < criticalIntensity L)
      (g : (Fin 6 → ℤ) → ℝ) (_ : ∀ x, g (-x) = g x) (_ : Summable fun x => g x ^ 2)
      (a : ℝ) (_ : 0 < a) (gt : (Fin 6 → ℤ) → ℝ)
      (_ : ∀ x, gt x = if a / corrLength L β ^ 6 < |g x| then |g x| else 0),
      volumeBiased L β (fun A => ENNReal.ofReal
        ((corrLength L β ^ 6 *
            ((((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, gt ((x : Fin 6 → ℤ) - y))) /
          zetaReal L β) ^ 2)) ≤
      3 * ENNReal.ofReal ((flowV L β ^ 2)⁻¹) *
        (∫⁻ θ, ‖∑' x, (gt x : ℂ) • mFourier x θ‖ₑ * ENNReal.ofReal (phi L β θ ^ 2)
          ∂nuMeasure L β) ^ 2)
    (h_stopped_normalized_volume_moments : ∀ (n : ℕ)
      (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (_ : 0 < c₀) (_ : c₀ ≤ 1),
      ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        EntryHistory L δ M c₀ K K' T →
        ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L →
          entryS0 L ≤ flowTime L βt → flowTime L βt ≤ T →
          let z := fun (b : ℝ≥0) k =>
            (volumeMoment L b k).toReal / (chiReal L b * zetaReal L b ^ (k - 1))
          ∀ k : ℕ, 1 ≤ k → k ≤ n →
            volumeMoment L βt k < ⊤ ∧ z βt k ≤ C ∧
            volumeBiased L βt (fun A => ENNReal.ofReal (normalizedVolume L βt A) ^ (k - 1)) =
              ENNReal.ofReal (z βt k))
    (p : ℝ) (hp : 3 < p) (hp4 : p ≤ 4)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C > (0 : ℝ), ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
    ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
      entryS0 L ≤ flowTime L β → flowTime L β ≤ T →
    ∀ g : (Fin 6 → ℤ) → ℝ, (∀ x, g (-x) = g x) → Summable (fun x => g x ^ 2) →
      volumeBiased L β (fun A => ENNReal.ofReal
        ((corrLength L β ^ 6 *
          (((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, g ((x : (Fin 6 → ℤ)) - y))) /
          zetaReal L β) ^ 2) ≤
        (ENNReal.ofReal (C * flowV L β ^ (-p / 4)) *
          (eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β)) ^ (p / 2) * scaledNorm L β 2 g) ^ 2 := by
  obtain ⟨C₁, hC₁, L₁, hL₁⟩ := h_stopped_normalized_volume_moments 3 δ M c₀ K K' hc₀ hc₀1
  refine ⟨Real.sqrt (2 * C₁ + 6), Real.sqrt_pos.2 (by positivity), L₁, ?_⟩
  intro L hL T hT β hβ h1 h2 g hgeven hg2
  have hmom := hL₁ L hL T hT β hβ h1 h2
  dsimp only at hmom
  have hm3 := hmom 3 (by norm_num) le_rfl
  have hE3 : volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ 2) ≤
      ENNReal.ofReal C₁ :=
    hm3.2.2.le.trans (ENNReal.ofReal_le_ofReal hm3.2.1)
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hV : 0 < flowV L β := flowV_pos hβ'
  by_cases hξ0 : corrLength L β = 0
  · have h0 : (fun A : Set (Fin 6 → ℤ) => ENNReal.ofReal
        ((corrLength L β ^ 6 *
          (((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, g ((x : (Fin 6 → ℤ)) - y))) /
          zetaReal L β) ^ 2) = fun _ => 0 := by
      funext A
      simp [hξ0]
    rw [h0]
    have : volumeBiased L β (fun _ => 0) = 0 := by simp [volumeBiased]
    rw [this]
    exact bot_le
  have hξ : 0 < corrLength L β := lt_of_le_of_ne (corrLength_nonneg L β) (Ne.symm hξ0)
  have hgen := fun a (ha : 0 < a) => Auxiliary215.general_bound hβ hξ hζ hp hp4 g hg2
    (fun a ha gt hgt => h_four_point_tree_bound L β hβ g hgeven hg2 a ha gt hgt) hE3 ha
  refine le_trans (Auxiliary215.volumeBiased_mono (G := fun A : Set (Fin 6 → ℤ) => ENNReal.ofReal
        (((corrLength L β ^ 6 *
          (((A.encard : ℝ≥0∞).toReal)⁻¹ * ∑' x : A, ∑' y : A, g ((x : (Fin 6 → ℤ)) - y))) /
          zetaReal L β) ^ 2)) fun A => Auxiliary215.ofReal_sq_le _) ?_
  rw [Auxiliary215.scaledNorm_two hξ g hg2]
  have hG0 : 0 ≤ corrLength L β ^ 3 * (∑' x, g x ^ 2) ^ ((1 : ℝ) / 2) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg (tsum_nonneg fun _ => sq_nonneg _) _)
  generalize corrLength L β ^ 3 * (∑' x, g x ^ 2) ^ ((1 : ℝ) / 2) = G₀ at hgen hG0 ⊢
  generalize eLpNorm (phi L β) (ENNReal.ofReal p) (nuMeasure L β) = Φ at hgen ⊢
  have hp0 : 0 < p := by linarith
  by_cases hz : Φ = 0 ∨ G₀ = 0
  · have hX := Auxiliary215.eq_zero_of_small (C₁ := C₁) fun a ha => (hgen a ha).trans (by
      have : ENNReal.ofReal (a ^ (1 - 4 / p) * G₀ ^ (4 / p)) * Φ ^ 2 = 0 := by
        rcases hz with hΦ0 | hG00
        · rw [hΦ0]; simp
        · rw [hG00, Real.zero_rpow (by positivity)]; simp
      rw [this]; simp)
    rw [hX]
    exact bot_le
  push Not at hz
  obtain ⟨hΦ0, hG00⟩ := hz
  have hGpos : 0 < G₀ := lt_of_le_of_ne hG0 (Ne.symm hG00)
  by_cases hΦt : Φ = ⊤
  · have hc : ENNReal.ofReal (Real.sqrt (2 * C₁ + 6) * flowV L β ^ (-p / 4)) ≠ 0 := by
      rw [ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact mul_pos (Real.sqrt_pos.2 (by positivity)) (Real.rpow_pos_of_pos hV _)
    rw [hΦt, ENNReal.top_rpow_of_pos (by linarith), ENNReal.mul_top hc,
      ENNReal.top_mul (by simpa using hGpos), ENNReal.top_pow two_ne_zero]
    exact le_top
  obtain ⟨φ₀, hφ, rfl⟩ : ∃ φ₀ : ℝ, 0 < φ₀ ∧ Φ = ENNReal.ofReal φ₀ :=
    ⟨Φ.toReal, ENNReal.toReal_pos hΦ0 hΦt, (ENNReal.ofReal_toReal hΦt).symm⟩
  have ha0 : 0 < flowV L β ^ (-p / 4) * φ₀ ^ (p / 2) * G₀ := by positivity
  have h := hgen _ ha0
  rw [Auxiliary215.balance hp hV hφ hGpos hC₁] at h
  exact h

end Z6

end
