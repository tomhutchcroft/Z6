module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Defs.Entry
import Z6.Spatial.ConditionalSecondHighDerivativeAux
import Z6.Spatial.MarkProfileDerivativeBoundsAux
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Proofs.EarlierClusterAttachmentException
import Z6.Proofs.LargeContactLowFrequencyCap

/-!
# Mark profile derivatives

The three transforms on the axis are differentiated by their displacement moments, and the profile
estimate follows from Leibniz's rule.
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary103

private abbrev LatticeSite := Fin 6 → ℤ

private theorem axis_phase {L : ℕ} {b : ℝ≥0} (hξ : 0 < corrLength L b)
    (w : ℝ) (z : LatticeSite) :
    mFourier z (axisFrequency L b w) =
      Complex.exp ((w : ℂ) * ((((z 0 : ℤ) : ℝ) / corrLength L b : ℝ) : ℂ) * Complex.I) := by
  classical
  simp only [mFourier, ContinuousMap.coe_mk, axisFrequency]
  rw [Finset.prod_eq_single (0 : Fin 6)]
  · simp only [Pi.single_eq_same, fourier_coe_apply, Complex.ofReal_one, div_one,
      Complex.ofReal_div, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_intCast]
    congr 1
    have hπ : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hξ' : (corrLength L b : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hξ.ne'
    field_simp
  · intro i _ hi
    simp [Pi.single_eq_of_ne hi]
  · simp

private theorem axis_coord_bound (z : LatticeSite) :
    |((z 0 : ℤ) : ℝ)| ≤ ‖latticeEuclid z‖ := by
  simpa only [latticeEuclid, PiLp.toLp_apply, Real.norm_eq_abs] using
    PiLp.norm_apply_le (latticeEuclid z) (0 : Fin 6)

private theorem axial_fourier_bounds {ι : Type*} [Countable ι] {L : ℕ} {b : ℝ≥0}
    (hξ : 0 < corrLength L b) (z : ι → LatticeSite) (q : ι → ℝ≥0∞)
    (hq : ∀ j : ℕ, (∑' i, ENNReal.ofReal (‖latticeEuclid (z i)‖^j) * q i) < ⊤) :
    let f := fun w : ℝ => (∑' i, (q i).toReal • mFourier (z i) (axisFrequency L b w)).re
    ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
      ∀ j : ℕ, ∀ w : ℝ, |iteratedDeriv j f w| ≤
        (∑' i, ENNReal.ofReal (‖latticeEuclid (z i)‖^j) * q i).toReal / corrLength L b ^ j := by
  let ξ := corrLength L b
  let a (i : ι) : ℝ := ((z i 0 : ℤ) : ℝ) / ξ
  let μ := Measure.sum fun i => q i • Measure.dirac (a i)
  have hq0 : (∑' i, q i) < ⊤ := by simpa using hq 0
  have hqi (i : ι) : q i ≠ ⊤ := ((le_tsum q i).trans_lt hq0).ne
  have : IsFiniteMeasure μ := ⟨by
    simp only [μ, Measure.sum_apply _ MeasurableSet.univ, smul_apply, Measure.dirac_apply_of_mem
      (mem_univ _), smul_eq_mul, mul_one]
    exact hq0⟩
  have hmoment (j : ℕ) : (∫⁻ x, ENNReal.ofReal (‖x‖^j) ∂μ) ≤
      ENNReal.ofReal ((ξ^j)⁻¹) * ∑' i, ENNReal.ofReal (‖latticeEuclid (z i)‖^j) * q i := by
    rw [show μ = Measure.sum (fun i => q i • Measure.dirac (a i)) by rfl, lintegral_sum_measure,
      ← ENNReal.tsum_mul_left]
    refine tsum_le_tsum fun i => ?_
    rw [lintegral_smul_measure, lintegral_dirac, smul_eq_mul]
    rw [mul_comm (q i), ← mul_assoc, ← ENNReal.ofReal_mul (by positivity : 0 ≤ (ξ^j)⁻¹)]
    apply mul_le_mul_left
    apply ENNReal.ofReal_le_ofReal
    dsimp only [a]
    rw [Real.norm_eq_abs, abs_div, abs_of_pos hξ, div_pow, div_eq_inv_mul]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) (axis_coord_bound _) _)
      (inv_nonneg.mpr (pow_nonneg hξ.le _))
  have hLp (j : ℕ) : MemLp id j μ := by
    have hmeas : AEStronglyMeasurable (id : ℝ → ℝ) μ := continuous_id.aestronglyMeasurable
    rcases j.eq_zero_or_pos with rfl | hj
    · simpa only [Nat.cast_zero] using (memLp_zero_iff_aestronglyMeasurable.mpr hmeas)
    · apply (eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top
        (by exact_mod_cast hj.ne') (by simp) hmeas).2
      simpa only [id_eq, ENNReal.toReal_natCast, ENNReal.rpow_natCast, ← ofReal_norm,
        ← ENNReal.ofReal_pow (norm_nonneg _)] using
        (hmoment j).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hq j))
  have hsum (w : ℝ) : (∑' i, (q i).toReal • mFourier (z i) (axisFrequency L b w)) =
      charFun μ w := by
    rw [charFun_apply_real]
    change _ = ∫ x, Complex.exp ((w : ℂ) * (x : ℂ) * Complex.I)
      ∂Measure.sum (fun i => q i • Measure.dirac (a i))
    have hz (x : ℝ) : ‖Complex.exp ((w : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
      rw [Complex.norm_exp]
      simp [Complex.mul_re, Complex.mul_im]
    have hqa : Summable fun i => (q i).toReal * ‖Complex.exp ((w : ℂ) * (a i : ℂ) * Complex.I)‖ := by
      simpa only [hz, mul_one] using (ENNReal.summable_toReal hq0.ne)
    rw [integral_sum_dirac_eq_tsum (f := fun x : ℝ => Complex.exp ((w : ℂ) * (x : ℂ) * Complex.I))
      hqi hqa]
    exact tsum_congr fun i => by rw [axis_phase hξ]
  dsimp only
  simp_rw [hsum]
  have hc : ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) (charFun μ) := contDiff_charFun' hLp
  refine ⟨Complex.reCLM.contDiff.comp hc, fun j w => ?_⟩
  have hr :
      iteratedDeriv j (fun w => (charFun μ w).re) w = (iteratedDeriv j (charFun μ) w).re := by
    simp only [iteratedDeriv]
    have h := Complex.reCLM.iteratedFDeriv_comp_left (x := w) hc.contDiffAt (i := j) (by simp)
    exact congrArg (fun k => k (fun _ => (1 : ℝ))) h
  rw [hr]
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [iteratedDeriv_charFun (hLp j), norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  have hle :
      ‖∫ x, (x : ℂ)^j * Complex.exp ((w : ℂ) * (x : ℂ) * Complex.I) ∂μ‖ₑ ≤
        ENNReal.ofReal ((ξ^j)⁻¹) * ∑' i, ENNReal.ofReal (‖latticeEuclid (z i)‖^j) * q i := by
    refine (eNorm_integral_le_lintegral_eNorm _).trans ((lintegral_mono fun x => ?_).trans (hmoment j))
    rw [← ofReal_norm, norm_mul, norm_pow, Complex.norm_real, Complex.norm_exp]
    simp [Complex.mul_re, Complex.mul_im]
  rw [← ofReal_norm] at hle
  have ht : ENNReal.ofReal ((ξ^j)⁻¹) * ∑' i, ENNReal.ofReal (‖latticeEuclid (z i)‖^j) * q i ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hq j).ne
  have hreal := (ENNReal.ofReal_le_iff_le_toReal ht).mp hle
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr
    (pow_nonneg (show 0 ≤ ξ from hξ.le) j))] at hreal
  simpa only [ξ, div_eq_mul_inv, mul_comm] using hreal

private theorem derivative_mul_bound {m j : ℕ} {f g : ℝ → ℝ} {a b w : ℝ}
    (hf : ContDiff ℝ (m : WithTop ℕ∞) f) (hg : ContDiff ℝ (m : WithTop ℕ∞) g)
    (hj : j ≤ m) (ha : ∀ i ≤ m, |iteratedDeriv i f w| ≤ a)
    (hb : ∀ i ≤ m, |iteratedDeriv i g w| ≤ b) :
    |iteratedDeriv j (fun x => f x * g x) w| ≤ (2 : ℝ)^j * (a*b) := by
  rw [iteratedDeriv_fun_mul (hf.of_le (by exact_mod_cast hj)).contDiffAt
    (hg.of_le (by exact_mod_cast hj)).contDiffAt]
  calc
    _ ≤ ∑ i ∈ Finset.range (j+1), ((j.choose i : ℝ) * (a*b)) := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hi' : i ≤ m := (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans hj
      rw [abs_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (ha i hi') (hb (j-i) (by omega)) (abs_nonneg _)
          ((abs_nonneg _).trans (ha i hi'))) (Nat.cast_nonneg _)
    _ = _ := by rw [← Finset.sum_mul, ← Nat.cast_sum, Nat.sum_range_choose, Nat.cast_pow]; norm_num

private theorem moment_real (q : LatticeSite → ℝ) (hq : ∀ z, 0 ≤ q z) (j : ℕ) :
    (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * ENNReal.ofReal (q z)).toReal =
      ∑' z, ‖latticeEuclid z‖ ^ j * q z := by
  rw [ENNReal.tsum_toReal_eq (fun _ => ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.ofReal_ne_top)]
  exact tsum_congr fun z => by
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (norm_nonneg _) _),
      ENNReal.toReal_ofReal (hq z)]

private theorem moments_at_most {ξ : ℝ} (hξ : 0 < ξ) {q : LatticeSite → ℝ≥0∞}
    (hmass : (∑' z, q z) = 1) {j m : ℕ} (hj : j ≤ m)
    (hfin : (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ m) * q z) < ⊤) :
    (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ j) * q z).toReal / ξ^j ≤
      1 + (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ m) * q z).toReal / ξ^m := by
  let S (p : ℕ) := ∑' z, ENNReal.ofReal ((‖latticeEuclid z‖ / ξ)^p) * q z
  have hp (p : ℕ) : S p =
      ENNReal.ofReal ((ξ^p)⁻¹) * ∑' z, ENNReal.ofReal (‖latticeEuclid z‖^p) * q z := by
    dsimp only [S]
    simp_rw [div_pow, div_eq_inv_mul, ENNReal.ofReal_mul
      (inv_nonneg.mpr (pow_nonneg hξ.le p)), mul_assoc, ENNReal.tsum_mul_left]
  have ht (p : ℕ) : (S p).toReal =
      (∑' z, ENNReal.ofReal (‖latticeEuclid z‖ ^ p) * q z).toReal / ξ^p := by
    rw [hp, ENNReal.toReal_mul, ENNReal.toReal_ofReal (inv_nonneg.mpr (pow_nonneg hξ.le p)),
      div_eq_mul_inv, mul_comm]
  have hb (r : ℝ) (hr : 0 ≤ r) : r^j ≤ 1 + r^m := by
    by_cases h : r ≤ 1
    · exact (pow_le_one₀ hr h).trans (le_add_of_nonneg_right (pow_nonneg hr _))
    · exact (pow_le_pow_right₀ (le_of_not_ge h) hj).trans (le_add_of_nonneg_left zero_le_one)
  have hle : S j ≤ 1 + S m := by
    unfold S
    refine (tsum_le_tsum fun z => mul_le_mul_left
      (ENNReal.ofReal_le_ofReal (hb _ (div_nonneg (norm_nonneg _) hξ.le))) (q z)).trans_eq ?_
    simp_rw [ENNReal.ofReal_add zero_le_one (pow_nonneg (div_nonneg (norm_nonneg _) hξ.le) _),
      ENNReal.ofReal_one, add_mul, one_mul, tsum_add, hmass]
  have hm : S m ≠ ⊤ := by
    rw [hp]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin.ne
  have he := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.one_ne_top, hm⟩) hle
  rw [ENNReal.toReal_add ENNReal.one_ne_top hm, ENNReal.toReal_one, ht, ht] at he
  exact he

end Auxiliary103

open Auxiliary103

-- The positive attachment formula below derives directly from cluster conditioning.

set_option linter.unusedVariables false in
/-- **Derivative bounds for `F = φ_k A_k`.** Under SH, for `n ≥ 1` there is `C_n`: at `t` in the
stopped history, with `k = w e₁/ξ` (`axisFrequency`), `K(w) = ‖T_k X_k‖₂²`, `φ(w) = φ_k` and `ω(w)
= ω_k = σ̂(k)`: `F = φ K - ω²`; for `j ≤ 2n` and every `w`, `|∂_w^j K| ≤ 2^j M_j^σ/(G ξ^j)`,
`|∂_w^j φ| ≤ M_j/ξ^j`, `|∂_w^j ω| ≤ M_j^σ/ξ^j`, `K ≤ Ê D² ≤ G⁻¹`, and hence `|F^(j)(w)| ≤ C_n/G`;
`F`, `K`, `φ`, `ω` are `2n` times continuously differentiable. -/
theorem mark_profile_derivative_bounds_of_inputs
    (h_spatial_moments_exit_closure : ∀ (N : ℕ) (hN : 12 ≤ N)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1),
    ∃ CN : ℝ, ∀ H : ℝ, 4 * CN < H → 2 * K N < H → ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
        twoPointMoment L βt (2 * N) ≤ H * corrLength L βt ^ (2 * N) →
          sigmaMoment L βt (2 * N) ≤
            19 / 8 * twoPointMoment L βt (2 * N) + CN * corrLength L βt ^ (2 * N)) ∧
      (∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
        twoPointMoment L βt (2 * N) < H * corrLength L βt ^ (2 * N)) ∧
      ∀ n : ℕ, 1 ≤ n → n ≤ N →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
          flowTime L βt ≤ T →
        twoPointMoment L βt (2 * n) + sigmaMoment L βt (2 * n) ≤
          C * corrLength L βt ^ (2 * n))
    (h_moment_generator : ∀ (L : ℕ) (hL : 1 ≤ L) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L),
    (∀ k : ℕ, 1 ≤ k →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1)))) < ⊤ ∧
      HasDerivWithinAt (fun b : ℝ => (volumeMoment L b.toNNReal k).toReal)
        ((rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            mergeRate L A B *
              (((A.encard : ℝ≥0∞) + ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞)) ^ (k + 1) -
                ((A.encard : ℝ≥0∞) ^ (k + 1) +
                  ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) ^ (k + 1))))).toReal / 2)
        (Set.Ici 0) β) ∧
    volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    (∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)) ∧
    DifferentiableWithinAt ℝ (fun b => Real.log (flowV L b)) (Set.Ici 0) β ∧
    vRate L β = 3 * vbCov L β (attachRate L β 1)
      (fun A => normalizedVolume L β (A : Set (Fin 6 → ℤ))))
    (h_mark_profile_attachment_representation : ∀ (L : ℕ) (β : ℝ≥0)
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (θ : UnitAddTorus (Fin 6)),
    phi L β θ * (markVariance L β θ).toReal =
      phi L β θ * (volumeBiased L β fun K =>
            (‖contactOperator L β (fourierMark (θ)) K‖₊ : ℝ≥0∞) ^ 2).toReal -
        ((∑' z, (sigmaLaw L β z : ℂ) • mFourier z (θ))).re ^ 2)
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
    (n : ℕ) (hn : 1 ≤ n)
    (δ M c₀ : ℝ) (K K' : ℕ → ℝ) (hc₀ : 0 < c₀) (hc₀1 : c₀ ≤ 1) :
    ∃ C : ℝ, ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
      EntryHistory L δ M c₀ K K' T →
      ∀ βt : ℝ≥0, (βt : ℝ≥0∞) < criticalIntensity L → entryS0 L ≤ flowTime L βt →
        flowTime L βt ≤ T →
        (∀ w : ℝ, markProfileF L βt w =
            phi L βt (axisFrequency L βt w) * (volumeBiased L βt fun K =>
            (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) K‖₊ : ℝ≥0∞) ^ 2).toReal -
              ((∑' z, (sigmaLaw L βt z : ℂ) • mFourier z (axisFrequency L βt w))).re ^ 2) ∧
        ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (markProfileF L βt) ∧
        ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞)
          (fun w : ℝ => (volumeBiased L βt fun K =>
            (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) K‖₊ : ℝ≥0∞) ^ 2).toReal) ∧
        ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (fun w : ℝ => phi L βt (axisFrequency L βt w)) ∧
        ContDiff ℝ ((2 * n : ℕ) : WithTop ℕ∞) (fun w : ℝ => ((∑' z, (sigmaLaw L βt z : ℂ) • mFourier z (axisFrequency L βt w))).re) ∧
        ∀ j : ℕ, j ≤ 2 * n → ∀ w : ℝ,
          |iteratedDeriv j
              (fun w : ℝ => (volumeBiased L βt fun K =>
            (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) K‖₊ : ℝ≥0∞) ^ 2).toReal) w| ≤
            2 ^ j * sigmaMoment L βt j / (flowG L βt * corrLength L βt ^ j) ∧
          |iteratedDeriv j (fun w : ℝ => phi L βt (axisFrequency L βt w)) w| ≤
            twoPointMoment L βt j / corrLength L βt ^ j ∧
          |iteratedDeriv j (fun w : ℝ => ((∑' z, (sigmaLaw L βt z : ℂ) • mFourier z (axisFrequency L βt w))).re) w| ≤
            sigmaMoment L βt j / corrLength L βt ^ j ∧
          (volumeBiased L βt fun K =>
            (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) K‖₊ : ℝ≥0∞) ^ 2).toReal ≤ (volumeBiased L βt (finLift fun A => ENNReal.ofReal (attachRate L βt 1 A ^ 2))).toReal ∧
          (volumeBiased L βt (finLift fun A => ENNReal.ofReal (attachRate L βt 1 A ^ 2))).toReal ≤ (flowG L βt)⁻¹ ∧
          |iteratedDeriv j (markProfileF L βt) w| ≤ C / flowG L βt := by
  let m := 2*n
  let N := max 12 n
  obtain ⟨CN, hCN⟩ :=
    h_spatial_moments_exit_closure N (le_max_left _ _) δ M c₀ K K' hc₀ hc₀1
  let H := max (4*CN) (2*K N) + 1
  obtain ⟨C₀, L₀, hC₀⟩ := hCN H
    ((le_max_left _ _).trans_lt (lt_add_one _)) ((le_max_right _ _).trans_lt (lt_add_one _))
  let B := 1 + max C₀ 0
  let C := (2 : ℝ)^m * ((2 : ℝ)^m * B^2 + B^2)
  refine ⟨C, max L₀ 1, ?_⟩
  intro L hL T hHist βt hβ ht₀ htT
  have hL₁ : 1 ≤ L := (le_max_right _ _).trans hL
  have hβp : 0 < (βt : ℝ) := by
    by_contra! h
    have hzero : (βt : ℝ) = 0 := le_antisymm h βt.coe_nonneg
    rw [hzero, flowTime, Auxiliary297.chiReal_zero, Real.log_one] at ht₀
    exact (zero_lt_one.trans_le (Auxiliary269.one_le_entryS0 hL₁)).not_ge ht₀
  have hξ := Auxiliary92.corrLength_pos hL₁ hβp hβ
  have hmean := (h_moment_generator L hL₁ βt hβ).2.1
  have hG := Auxiliary49.flowG_pos_of_mean_one hβ hmean
  have hG₁ := Auxiliary103.flowG_le_one hL₁ hβ hG hmean
  have hMB := (hC₀ L ((le_max_left _ _).trans hL) T hHist).2.2 n hn
    (le_max_right _ _) βt hβ ht₀ htT
  let ξ := corrLength L βt
  let G := flowG L βt
  let fφ : ℝ → ℝ := fun w => phi L βt (axisFrequency L βt w)
  let fω : ℝ → ℝ := fun w => ((∑' z, (sigmaLaw L βt z : ℂ) • mFourier z (axisFrequency L βt w))).re
  let fK : ℝ → ℝ := fun w => (volumeBiased L βt fun A =>
    (‖contactOperator L βt (fourierMark (axisFrequency L βt w)) A‖₊ : ℝ≥0∞)^2).toReal
  have hF : markProfileF L βt = fun w => fφ w * fK w - fω w ^ 2 := by
    funext w
    exact h_mark_profile_attachment_representation L βt hβ (axisFrequency L βt w)
  have hμ (j : ℕ) := twoPoint_weighted hL₁ hβ j
  have hσ (j : ℕ) := sigma_radial_lt_top hL₁ hβ hG hmean j
  have hμMoment (j : ℕ) : (∑' z, radial j z * ENNReal.ofReal (normalizedTwoPoint L βt z)).toReal =
      twoPointMoment L βt j := moment_real _ (normalizedTwoPoint_nonneg L βt) j
  have hσMoment (j : ℕ) : (∑' z, radial j z * ENNReal.ofReal (sigmaLaw L βt z)).toReal =
      sigmaMoment L βt j := moment_real _ (sigma_nonneg hL₁ hβ hG hmean) j
  simp only [radial] at hμMoment hσMoment
  have hμmass : (∑' z, ENNReal.ofReal (normalizedTwoPoint L βt z)) = 1 := by
    rw [← ENNReal.ofReal_tsum_of_nonneg (normalizedTwoPoint_nonneg L βt)
      (summable_normalizedTwoPoint hβ), tsum_normalizedTwoPoint hβ, ENNReal.ofReal_one]
  have hσmass := sigma_mass hL₁ hβ hG hmean
  have hμ_nn (j : ℕ) : 0 ≤ twoPointMoment L βt j := by
    rw [← hμMoment]
    exact ENNReal.toReal_nonneg
  have hσ_nn (j : ℕ) : 0 ≤ sigmaMoment L βt j := by
    rw [← hσMoment]
    exact ENNReal.toReal_nonneg
  have hBoth (j : ℕ) (hj : j ≤ m) :
      twoPointMoment L βt j / ξ^j ≤ B ∧ sigmaMoment L βt j / ξ^j ≤ B := by
    have hμj := moments_at_most hξ hμmass hj (hμ m)
    have hσj := moments_at_most hξ hσmass hj (hσ m)
    rw [hμMoment, hμMoment] at hμj
    rw [hσMoment, hσMoment] at hσj
    have hM : twoPointMoment L βt m + sigmaMoment L βt m ≤ C₀ * ξ^m := hMB
    have hm' : twoPointMoment L βt m ≤ max C₀ 0 * ξ^m :=
      (le_add_of_nonneg_right (hσ_nn m)).trans (hM.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hξ.le _)))
    have hs' : sigmaMoment L βt m ≤ max C₀ 0 * ξ^m :=
      (le_add_of_nonneg_left (hμ_nn m)).trans (hM.trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (pow_nonneg hξ.le _)))
    exact ⟨hμj.trans (add_le_add_right ((div_le_iff₀ (pow_pos hξ _)).2 hm') 1),
      hσj.trans (add_le_add_right ((div_le_iff₀ (pow_pos hξ _)).2 hs') 1)⟩
  have hφRaw := axial_fourier_bounds hξ (id : LatticeSite → LatticeSite)
    (fun z => ENNReal.ofReal (normalizedTwoPoint L βt z)) (fun j => hμ j)
  have hωRaw := axial_fourier_bounds hξ (id : LatticeSite → LatticeSite)
    (fun z => ENNReal.ofReal (sigmaLaw L βt z)) (fun j => hσ j)
  have hφ' : fφ = fun w => (∑' z, (ENNReal.ofReal (normalizedTwoPoint L βt z)).toReal •
      mFourier (id z) (axisFrequency L βt w)).re := by
    funext w
    simp only [fφ, phi, phiHat, ENNReal.toReal_ofReal (normalizedTwoPoint_nonneg L βt _),
      Complex.real_smul, smul_eq_mul, id_eq]
  have hω' : fω = fun w => (∑' z, (ENNReal.ofReal (sigmaLaw L βt z)).toReal •
      mFourier (id z) (axisFrequency L βt w)).re := by
    funext w
    simp only [fω, ENNReal.toReal_ofReal (sigma_nonneg hL₁ hβ hG hmean _),
      Complex.real_smul, smul_eq_mul, id_eq]
  dsimp only at hφRaw hωRaw
  rw [← hφ'] at hφRaw
  rw [← hω'] at hωRaw
  have hKBound j := square_radial_le hL₁ hβ hG hmean j
  have hKFin (j : ℕ) :
      (∑' p, radial j (p.2.1-p.2.2) * squareWeight L βt p) < ⊤ :=
    (hKBound j).trans_lt (ENNReal.mul_lt_top ENNReal.ofReal_lt_top (hσ j))
  have hKRaw := axial_fourier_bounds hξ (fun p : Finset LatticeSite × (LatticeSite × LatticeSite) =>
    p.2.1-p.2.2) (squareWeight L βt) hKFin
  have hK' : fK = fun w => (∑' p, (squareWeight L βt p).toReal •
      mFourier (p.2.1-p.2.2) (axisFrequency L βt w)).re := by
    funext w
    exact square_series hL₁ hβ hG hmean (axisFrequency L βt w)
  dsimp only at hKRaw
  rw [← hK'] at hKRaw
  have hφD (j : ℕ) (w : ℝ) :
      |iteratedDeriv j fφ w| ≤ twoPointMoment L βt j / ξ^j := by
    rw [← hμMoment]
    exact hφRaw.2 j w
  have hωD (j : ℕ) (w : ℝ) :
      |iteratedDeriv j fω w| ≤ sigmaMoment L βt j / ξ^j := by
    rw [← hσMoment]
    exact hωRaw.2 j w
  have hKD (j : ℕ) (w : ℝ) :
      |iteratedDeriv j fK w| ≤ (2 : ℝ)^j * sigmaMoment L βt j / (G * ξ^j) := by
    have hb := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (hσ j).ne) (hKBound j)
    simp only [radial] at hb
    rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (div_nonneg (by positivity) hG.le), hσMoment] at hb
    calc
      _ ≤ _ := (hKRaw.2 j w).trans (div_le_div_of_nonneg_right hb (pow_nonneg hξ.le _))
      _ = _ := by dsimp only [G, ξ]; ring
  have hφC : ContDiff ℝ (m : WithTop ℕ∞) fφ := hφRaw.1.of_le (by simp)
  have hωC : ContDiff ℝ (m : WithTop ℕ∞) fω := hωRaw.1.of_le (by simp)
  have hKC : ContDiff ℝ (m : WithTop ℕ∞) fK := hKRaw.1.of_le (by simp)
  have hFC : ContDiff ℝ (m : WithTop ℕ∞) (markProfileF L βt) := by
    rw [hF]
    exact (hφC.mul hKC).sub (hωC.pow 2)
  refine ⟨congrFun hF, hFC, hKC, hφC, hωC, ?_⟩
  intro j hj w
  obtain ⟨hcap₁, hcap₂⟩ := attachment_square_caps hL₁ hβ hG hmean (axisFrequency L βt w)
  refine ⟨hKD j w, hφD j w, hωD j w, hcap₁, hcap₂, ?_⟩
  have hjm : j ≤ m := hj
  have hB : 0 ≤ B := by dsimp only [B]; positivity
  have hφU (i : ℕ) (hi : i ≤ m) : |iteratedDeriv i fφ w| ≤ B :=
    (hφD i w).trans (hBoth i hi).1
  have hωU (i : ℕ) (hi : i ≤ m) : |iteratedDeriv i fω w| ≤ B :=
    (hωD i w).trans (hBoth i hi).2
  have hKU (i : ℕ) (hi : i ≤ m) : |iteratedDeriv i fK w| ≤ (2 : ℝ)^m * B / G := by
    calc
      _ ≤ (2 : ℝ)^i * sigmaMoment L βt i / (G * ξ^i) := hKD i w
      _ = ((2 : ℝ)^i * (sigmaMoment L βt i / ξ^i)) / G := by ring
      _ ≤ _ := div_le_div_of_nonneg_right (mul_le_mul
        (pow_le_pow_right₀ (by norm_num) hi) (hBoth i hi).2
        (div_nonneg (hσ_nn i) (pow_nonneg hξ.le _)) (by positivity)) hG.le
  have hprod := derivative_mul_bound hφC hKC hjm hφU hKU
  have hsq : |iteratedDeriv j (fun x => fω x ^ 2) w| ≤ (2 : ℝ)^j * (B*B) := by
    simpa only [pow_two] using derivative_mul_bound hωC hωC hjm hωU hωU
  have hωG : B * B ≤ B * B / G := (le_div_iff₀ hG).2
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hG₁ (mul_nonneg hB hB))
  rw [hF, iteratedDeriv_fun_sub ((hφC.mul hKC).of_le (by exact_mod_cast hjm)).contDiffAt
    ((hωC.pow 2).of_le (by exact_mod_cast hjm)).contDiffAt]
  calc
    _ ≤ (2 : ℝ)^j * (B * ((2 : ℝ)^m * B / G)) + (2 : ℝ)^j * (B*B) :=
      (abs_sub _ _).trans (add_le_add hprod hsq)
    _ ≤ (2 : ℝ)^m * (B * ((2 : ℝ)^m * B / G) + B*B/G) := by
      rw [← mul_add]
      exact mul_le_mul (pow_le_pow_right₀ (by norm_num) hjm)
        (add_le_add_right hωG _) (by positivity) (by positivity)
    _ = C / G := by dsimp only [C]; ring

end Z6
