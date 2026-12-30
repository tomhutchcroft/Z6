module

public import Mathlib
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.Sec3
public import Z6.Defs.Sec8
public import Z6.External.SpectralMeasureSupport
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
import Z6.Foundations.TreeGraph
import Z6.Foundations.Rerooting
import Z6.Foundations.FlowVariables
import Z6.Defs.Sec2
import Z6.Assembly.AttachmentNormalization
import Z6.Evolution.MarkedAttachmentMeansAux
import Z6.Foundations.Brackets

/-!
# Second attachment damping: the volume-biased second moment bound

The volume-biased second moment of the rescaled cluster volume times the centred first attachment
rate is bounded by the first attachment variance plus a small error.
-/

public section

open MeasureTheory UnitAddTorus Set
open scoped DiscreteConvolution NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace EntrySecondAttachmentSplit

/-- Tsum form of the volume-biased expectation. -/
private theorem ssad_vb_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (F : Set (Fin 6 → ℤ) → ℝ≥0∞) :
    volumeBiased L β F =
      (∑' A : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          ((A.card : ℝ≥0∞) * F (A : Set (Fin 6 → ℤ)))) / susceptibility L β := by
  rw [volumeBiased, lintegral_comp_cluster_eq_tsum hβ
    (fun A => (A.encard : ℝ≥0∞) * F A)]
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]

/-- Moments in tsum form. -/
private theorem ssad_moment_eq {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (k : ℕ) :
    volumeMoment L β k =
      ∑' A : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          ((A.card : ℝ≥0∞) ^ k) := by
  rw [volumeMoment, lintegral_comp_cluster_eq_tsum hβ (fun A => (A.encard : ℝ≥0∞) ^ k)]
  simp only [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe]

/-- The tree bound on the moment of the rescaled volume. -/
private theorem ssad_Ymoment {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hV : 99 / 100 ≤ flowV L β) {p : ℕ} (hp : 1 ≤ p) :
    (∑' A : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          ((A.card : ℝ≥0∞) * ENNReal.ofReal (((A.card : ℝ) / zetaReal L β) ^ p))) /
        susceptibility L β ≤
      ENNReal.ofReal ((Nat.doubleFactorial (2 * p - 1) : ℕ) * (100 / 99 : ℝ) ^ p) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχpos : 0 < chiReal L β := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hχfin : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hχeq : susceptibility L β = ENNReal.ofReal (chiReal L β) := by
    rw [chiReal_coe, ENNReal.ofReal_toReal hχfin]
  have hterm : ∀ A : Finset (Fin 6 → ℤ),
      percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          ((A.card : ℝ≥0∞) * ENNReal.ofReal (((A.card : ℝ) / zetaReal L β) ^ p)) =
        ENNReal.ofReal (((zetaReal L β) ^ p)⁻¹) *
          (percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
            ((A.card : ℝ≥0∞) ^ (p + 1))) := by
    intro A
    rw [div_pow, div_eq_mul_inv, ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow
      (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    ring
  rw [tsum_congr hterm, ENNReal.tsum_mul_left, ← ssad_moment_eq hβ]
  have hm := volumeMoment_le_tree L β (k := p + 1) (by omega)
  have hm' : volumeMoment L β (p + 1) ≤
      ENNReal.ofReal ((Nat.doubleFactorial (2 * p - 1) : ℕ) * chiReal L β ^ (2 * p + 1)) := by
    refine hm.trans (le_of_eq ?_)
    have h1 : 2 * (p + 1) - 3 = 2 * p - 1 := by omega
    have h2 : 2 * (p + 1) - 1 = 2 * p + 1 := by omega
    rw [h1, h2, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow hχpos.le, hχeq]
  calc ENNReal.ofReal (((zetaReal L β) ^ p)⁻¹) * volumeMoment L β (p + 1) / susceptibility L β
      ≤ ENNReal.ofReal (((zetaReal L β) ^ p)⁻¹) *
          ENNReal.ofReal ((Nat.doubleFactorial (2 * p - 1) : ℕ) * chiReal L β ^ (2 * p + 1)) /
          ENNReal.ofReal (chiReal L β) := by
        rw [hχeq]
        gcongr
    _ = ENNReal.ofReal (((zetaReal L β) ^ p)⁻¹ *
          ((Nat.doubleFactorial (2 * p - 1) : ℕ) * chiReal L β ^ (2 * p + 1)) /
          chiReal L β) := by
        rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_div_of_pos hχpos]
    _ ≤ _ := by
        apply ENNReal.ofReal_le_ofReal
        have hVd : 99 / 100 * chiReal L β ^ 2 ≤ zetaReal L β := by
          have := hV
          unfold flowV at this
          rw [le_div_iff₀ (by positivity)] at this
          exact this
        have hr : chiReal L β ^ 2 / zetaReal L β ≤ 100 / 99 := by
          rw [div_le_iff₀ hζ]; nlinarith
        have hr0 : 0 ≤ chiReal L β ^ 2 / zetaReal L β := by positivity
        have key : ((zetaReal L β) ^ p)⁻¹ *
            ((Nat.doubleFactorial (2 * p - 1) : ℕ) * chiReal L β ^ (2 * p + 1)) /
              chiReal L β =
            (Nat.doubleFactorial (2 * p - 1) : ℕ) * (chiReal L β ^ 2 / zetaReal L β) ^ p := by
          have hz : zetaReal L β ^ p ≠ 0 := by positivity
          have hc : chiReal L β ^ (2 * p + 1) = chiReal L β * (chiReal L β ^ 2) ^ p := by
            rw [pow_succ, pow_mul]; ring
          rw [hc, div_pow]
          field_simp
        rw [key]
        gcongr

private theorem ssad_ofReal_exp (x : ℝ) (hx : 0 ≤ x) :
    ENNReal.ofReal (Real.exp x) = ∑' k : ℕ, ENNReal.ofReal (x ^ k / (k.factorial : ℝ)) := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity)
    (Real.summable_pow_div_factorial x), Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]

private theorem ssad_df_le (n : ℕ) : Nat.doubleFactorial (2 * n + 1) ≤ 2 ^ (n + 1) * (n + 1).factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h : Nat.doubleFactorial (2 * (n + 1) + 1) = (2 * n + 3) * Nat.doubleFactorial (2 * n + 1) := by
      rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by ring, Nat.doubleFactorial_add_two]
    rw [h, pow_succ, Nat.factorial_succ (n + 1)]
    calc (2 * n + 3) * Nat.doubleFactorial (2 * n + 1)
        ≤ (2 * n + 3) * (2 ^ (n + 1) * (n + 1).factorial) := Nat.mul_le_mul_left _ ih
      _ ≤ 2 ^ (n + 1) * 2 * ((n + 1 + 1) * (n + 1).factorial) := by
        have : (2 * n + 3) ≤ 2 * (n + 1 + 1) := by omega
        calc (2 * n + 3) * (2 ^ (n + 1) * (n + 1).factorial)
            ≤ (2 * (n + 1 + 1)) * (2 ^ (n + 1) * (n + 1).factorial) := Nat.mul_le_mul_right _ this
          _ = _ := by ring

private theorem ssad_poly_le (k : ℕ) : (k + 1) * (k + 2) ≤ 4 * 2 ^ k := by
  induction k with
  | zero => norm_num
  | succ k ih =>
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · norm_num
    · rw [pow_succ]
      nlinarith

private theorem ssad_term_bound (k : ℕ) :
    (1 / 16 : ℝ) ^ k / (k.factorial : ℝ) *
        ((Nat.doubleFactorial (2 * (k + 2) - 1) : ℕ) * (100 / 99 : ℝ) ^ (k + 2)) ≤
      17 * (1 / 3 : ℝ) ^ k := by
  have h1 : Nat.doubleFactorial (2 * (k + 2) - 1) ≤ 2 ^ (k + 2) * (k + 2).factorial := by
    have := ssad_df_le (k + 1)
    rwa [show 2 * (k + 1) + 1 = 2 * (k + 2) - 1 by omega] at this
  have h2 : ((Nat.doubleFactorial (2 * (k + 2) - 1) : ℕ) : ℝ) ≤
      2 ^ (k + 2) * ((k + 2 : ℝ) * (k + 1) * (k.factorial : ℝ)) := by
    have := (Nat.cast_le (α := ℝ)).2 h1
    refine this.trans (le_of_eq ?_)
    rw [show k + 2 = (k + 1) + 1 by ring, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    ring
  have h3 : ((k : ℝ) + 1) * (k + 2) ≤ 4 * 2 ^ k := by exact_mod_cast ssad_poly_le k
  have hf : (0 : ℝ) < k.factorial := by positivity
  have h4 : (1 / 16 : ℝ) ^ k / (k.factorial : ℝ) *
        ((Nat.doubleFactorial (2 * (k + 2) - 1) : ℕ) * (100 / 99 : ℝ) ^ (k + 2)) ≤
      (1 / 16 : ℝ) ^ k / (k.factorial : ℝ) *
        (2 ^ (k + 2) * ((k + 2 : ℝ) * (k + 1) * (k.factorial : ℝ)) * (100 / 99 : ℝ) ^ (k + 2)) := by
    gcongr
  refine h4.trans ?_
  have h5 : (1 / 16 : ℝ) ^ k / (k.factorial : ℝ) *
        (2 ^ (k + 2) * ((k + 2 : ℝ) * (k + 1) * (k.factorial : ℝ)) * (100 / 99 : ℝ) ^ (k + 2)) =
      (1 / 16 : ℝ) ^ k * 2 ^ (k + 2) * (100 / 99 : ℝ) ^ (k + 2) * ((k + 1) * (k + 2)) := by
    field_simp
  rw [h5]
  have h6 : (1 / 16 : ℝ) ^ k * 2 ^ (k + 2) * (100 / 99 : ℝ) ^ (k + 2) * ((k + 1) * (k + 2)) ≤
      (1 / 16 : ℝ) ^ k * 2 ^ (k + 2) * (100 / 99 : ℝ) ^ (k + 2) * (4 * 2 ^ k) := by
    gcongr
  refine h6.trans ?_
  have h7 : (1 / 16 : ℝ) ^ k * 2 ^ (k + 2) * (100 / 99 : ℝ) ^ (k + 2) * (4 * 2 ^ k) =
      16 * (100 / 99 : ℝ) ^ 2 * ((100 / 99 : ℝ) / 4) ^ k := by
    have e16 : (16 : ℝ) ^ k = 2 ^ k * 2 ^ k * 2 ^ k * 2 ^ k := by
      rw [← mul_pow, ← mul_pow, ← mul_pow]; norm_num
    have e4 : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
    rw [div_pow (1 : ℝ) 16 k, div_pow (100 / 99 : ℝ) 4 k, pow_add, pow_add, one_pow, e16, e4]
    field_simp
    ring
  rw [h7]
  have h8 : ((100 / 99 : ℝ) / 4) ^ k ≤ (1 / 3 : ℝ) ^ k := by
    exact pow_le_pow_left₀ (by norm_num) (by norm_num) k
  calc 16 * (100 / 99 : ℝ) ^ 2 * ((100 / 99 : ℝ) / 4) ^ k
      ≤ 17 * ((100 / 99 : ℝ) / 4) ^ k := by
        gcongr
        norm_num
    _ ≤ 17 * (1 / 3 : ℝ) ^ k := by gcongr

/-- The exponential moment of the rescaled volume. -/
private theorem ssad_expMoment {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hV : 99 / 100 ≤ flowV L β) :
    (∑' A : Finset (Fin 6 → ℤ),
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          ((A.card : ℝ≥0∞) * ENNReal.ofReal
            (((A.card : ℝ) / zetaReal L β) ^ 2 *
              Real.exp ((1 / 16 : ℝ) * ((A.card : ℝ) / zetaReal L β))))) /
        susceptibility L β ≤ ENNReal.ofReal 26 := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  set P : Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun A =>
    percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} with hP
  have hpt : ∀ A : Finset (Fin 6 → ℤ),
      P A * ((A.card : ℝ≥0∞) * ENNReal.ofReal
            (((A.card : ℝ) / zetaReal L β) ^ 2 *
              Real.exp ((1 / 16 : ℝ) * ((A.card : ℝ) / zetaReal L β)))) =
        ∑' k : ℕ, ENNReal.ofReal ((1 / 16 : ℝ) ^ k / (k.factorial : ℝ)) *
          (P A * ((A.card : ℝ≥0∞) *
            ENNReal.ofReal (((A.card : ℝ) / zetaReal L β) ^ (k + 2)))) := by
    intro A
    have hY : 0 ≤ (A.card : ℝ) / zetaReal L β := by positivity
    rw [ENNReal.ofReal_mul (by positivity), ssad_ofReal_exp _ (by positivity),
      ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_left]
    refine tsum_congr fun k => ?_
    have : ENNReal.ofReal (((A.card : ℝ) / zetaReal L β) ^ 2) *
        ENNReal.ofReal (((1 / 16 : ℝ) * ((A.card : ℝ) / zetaReal L β)) ^ k / (k.factorial : ℝ)) =
        ENNReal.ofReal ((1 / 16 : ℝ) ^ k / (k.factorial : ℝ)) *
          ENNReal.ofReal (((A.card : ℝ) / zetaReal L β) ^ (k + 2)) := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity)]
      congr 1
      rw [mul_pow]
      ring
    calc P A * ((A.card : ℝ≥0∞) * (ENNReal.ofReal (((A.card : ℝ) / zetaReal L β) ^ 2) *
          ENNReal.ofReal (((1 / 16 : ℝ) * ((A.card : ℝ) / zetaReal L β)) ^ k /
            (k.factorial : ℝ))))
        = P A * ((A.card : ℝ≥0∞) * (ENNReal.ofReal ((1 / 16 : ℝ) ^ k / (k.factorial : ℝ)) *
          ENNReal.ofReal (((A.card : ℝ) / zetaReal L β) ^ (k + 2)))) := by rw [this]
      _ = _ := by ring
  rw [tsum_congr hpt, tsum_comm]
  have hterm : ∀ k : ℕ, (∑' A : Finset (Fin 6 → ℤ), ENNReal.ofReal ((1 / 16 : ℝ) ^ k / (k.factorial : ℝ)) *
          (P A * ((A.card : ℝ≥0∞) *
            ENNReal.ofReal (((A.card : ℝ) / zetaReal L β) ^ (k + 2))))) / susceptibility L β ≤
        ENNReal.ofReal (17 * (1 / 3 : ℝ) ^ k) := by
    intro k
    rw [ENNReal.tsum_mul_left, mul_div_assoc]
    refine le_trans (mul_le_mul' le_rfl (ssad_Ymoment hβ hV (p := k + 2) (by omega))) ?_
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have := ssad_term_bound k
    refine le_trans (le_of_eq ?_) this
    ring
  have hsum : (∑' k : ℕ, ENNReal.ofReal (17 * (1 / 3 : ℝ) ^ k)) = ENNReal.ofReal (51 / 2) := by
    have hg : HasSum (fun k : ℕ => 17 * (1 / 3 : ℝ) ^ k) (17 * (1 - 1 / 3)⁻¹) :=
      (hasSum_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left 17
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => by positivity) hg.summable, hg.tsum_eq]
    norm_num
  calc (∑' k : ℕ, ∑' A : Finset (Fin 6 → ℤ), ENNReal.ofReal ((1 / 16 : ℝ) ^ k / (k.factorial : ℝ)) *
          (P A * ((A.card : ℝ≥0∞) *
            ENNReal.ofReal (((A.card : ℝ) / zetaReal L β) ^ (k + 2))))) / susceptibility L β
      = ∑' k : ℕ, (∑' A : Finset (Fin 6 → ℤ), ENNReal.ofReal ((1 / 16 : ℝ) ^ k / (k.factorial : ℝ)) *
          (P A * ((A.card : ℝ≥0∞) *
            ENNReal.ofReal (((A.card : ℝ) / zetaReal L β) ^ (k + 2))))) / susceptibility L β := by
        simp only [div_eq_mul_inv]
        rw [ENNReal.tsum_mul_right]
    _ ≤ ∑' k : ℕ, ENNReal.ofReal (17 * (1 / 3 : ℝ) ^ k) := tsum_le_tsum hterm
    _ = ENNReal.ofReal (51 / 2) := hsum
    _ ≤ ENNReal.ofReal 26 := ENNReal.ofReal_le_ofReal (by norm_num)

private theorem ssad_point (Y n R : ℝ) (hY : 0 ≤ Y) (hn : n ^ 2 ≤ 1) :
    Y ^ 2 * n ^ 2 ≤ (32 * R) ^ 2 * n ^ 2 +
      Y ^ 2 * Real.exp ((1 / 16 : ℝ) * Y) * Real.exp (-(2 * R)) := by
  have hn0 : 0 ≤ n ^ 2 := sq_nonneg n
  have h2 : 0 ≤ Y ^ 2 * Real.exp ((1 / 16 : ℝ) * Y) * Real.exp (-(2 * R)) := by positivity
  by_cases h : Y ≤ 32 * R
  · have : Y ^ 2 ≤ (32 * R) ^ 2 := by
      apply pow_le_pow_left₀ hY h
    nlinarith
  · rw [not_le] at h
    have h3 : 1 ≤ Real.exp ((1 / 16 : ℝ) * Y) * Real.exp (-(2 * R)) := by
      rw [← Real.exp_add]
      apply Real.one_le_exp
      linarith
    have h4 : Y ^ 2 * n ^ 2 ≤ Y ^ 2 := by nlinarith [sq_nonneg Y]
    have h5 : Y ^ 2 ≤ Y ^ 2 * Real.exp ((1 / 16 : ℝ) * Y) * Real.exp (-(2 * R)) := by
      calc Y ^ 2 = Y ^ 2 * 1 := (mul_one _).symm
        _ ≤ Y ^ 2 * (Real.exp ((1 / 16 : ℝ) * Y) * Real.exp (-(2 * R))) :=
          mul_le_mul_of_nonneg_left h3 (sq_nonneg Y)
        _ = _ := by ring
    nlinarith [mul_nonneg (sq_nonneg (32 * R)) hn0]

private theorem ssad_exp_R {L : ℕ} (hL : 1 ≤ L) :
    Real.exp (-(2 * entryR L)) ≤ entryJ L ^ 2 := by
  have hj := entryJ_pos hL
  have e1 : Real.exp (Real.log (entryJ L)⁻¹) = (entryJ L)⁻¹ := Real.exp_log (inv_pos.2 hj)
  have e2 : -(2 * entryR L) = -2 + (-(Real.log (entryJ L)⁻¹) + -(Real.log (entryJ L)⁻¹)) := by
    rw [entryR]; ring
  have e3 : Real.exp (-Real.log (entryJ L)⁻¹) = entryJ L := by
    rw [Real.exp_neg, e1, inv_inv]
  rw [e2, Real.exp_add, Real.exp_add, e3]
  have : Real.exp (-2) ≤ 1 := by
    rw [Real.exp_le_one_iff]; norm_num
  nlinarith [sq_nonneg (entryJ L), mul_pos hj hj]

private theorem ssad_core {L : ℕ} (hL : 1 ≤ L) {β : ℝ≥0}
    (hβ : (β : ℝ≥0∞) < criticalIntensity L) (hG : 99 / 100 ≤ flowG L β)
    (hV : 99 / 100 ≤ flowV L β) :
    volumeBiased L β (fun A => ENNReal.ofReal
        (normalizedVolume L β A ^ 2 *
          (finLift (fun A => attachRate L β 1 A - 1) A) ^ 2)) ≤
      ENNReal.ofReal (1024 * entryR L ^ 2) * eta1 L β +
        ENNReal.ofReal (1024 * entryJ L ^ 2) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by
    rwa [ENNReal.ofReal_coe_nnreal]
  have hχpos : 0 < chiReal L β := chiReal_pos hβ'
  have hζ : 0 < zetaReal L β := zero_lt_one.trans_le (one_le_zetaReal hβ')
  have hχfin : susceptibility L β ≠ ⊤ := (susceptibility_lt_top hβ).ne
  have hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1 :=
    (attachment_normalization hL hβ).2.2.2.1
  set P : Finset (Fin 6 → ℤ) → ℝ≥0∞ := fun A =>
    percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} with hP
  set R := entryR L with hR
  -- bounds on the centred attachment rate
  have hn : ∀ A : Finset (Fin 6 → ℤ), (attachRate L β 1 A - 1) ^ 2 ≤ 1 := by
    intro A
    have h1 : attachRate L β 1 A ≤ (flowG L β)⁻¹ :=
      Auxiliary49.attachRate_one_le_inv_flowG hL hβ (by linarith) A
    have h2 : (flowG L β)⁻¹ ≤ 100 / 99 := by
      rw [inv_le_comm₀ (by linarith) (by norm_num)]
      linarith
    have h3 : 0 ≤ attachRate L β 1 A := by
      unfold attachRate
      exact div_nonneg ENNReal.toReal_nonneg
        (mul_nonneg (mul_nonneg (by linarith) (Nat.cast_nonneg _)) ENNReal.toReal_nonneg)
    nlinarith
  -- the right-hand side
  have hrhs : eta1 L β =
      (∑' A : Finset (Fin 6 → ℤ), P A * ((A.card : ℝ≥0∞) *
        ENNReal.ofReal ((attachRate L β 1 A - 1) ^ 2))) / susceptibility L β := by
    rw [eta1, hmean, ssad_vb_eq hβ]
    simp only [finLift_coe]
    rfl
  have hY : ∀ A : Finset (Fin 6 → ℤ),
      normalizedVolume L β (A : Set (Fin 6 → ℤ)) = (A.card : ℝ) / zetaReal L β := by
    intro A
    simp only [normalizedVolume, Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe,
      ENNReal.toReal_natCast]
  have hpt : ∀ A : Finset (Fin 6 → ℤ),
      P A * ((A.card : ℝ≥0∞) * ENNReal.ofReal
        (normalizedVolume L β (A : Set (Fin 6 → ℤ)) ^ 2 *
          (finLift (fun A => attachRate L β 1 A - 1) (A : Set (Fin 6 → ℤ))) ^ 2)) ≤
      ENNReal.ofReal (1024 * R ^ 2) *
        (P A * ((A.card : ℝ≥0∞) * ENNReal.ofReal ((attachRate L β 1 A - 1) ^ 2))) +
      ENNReal.ofReal (Real.exp (-(2 * R))) *
        (P A * ((A.card : ℝ≥0∞) * ENNReal.ofReal
          (((A.card : ℝ) / zetaReal L β) ^ 2 *
            Real.exp ((1 / 16 : ℝ) * ((A.card : ℝ) / zetaReal L β))))) := by
    intro A
    rw [hY, finLift_coe]
    have hY0 : 0 ≤ (A.card : ℝ) / zetaReal L β := by positivity
    have key : ENNReal.ofReal (((A.card : ℝ) / zetaReal L β) ^ 2 * (attachRate L β 1 A - 1) ^ 2) ≤
        ENNReal.ofReal (1024 * R ^ 2) * ENNReal.ofReal ((attachRate L β 1 A - 1) ^ 2) +
        ENNReal.ofReal (Real.exp (-(2 * R))) * ENNReal.ofReal
          (((A.card : ℝ) / zetaReal L β) ^ 2 *
            Real.exp ((1 / 16 : ℝ) * ((A.card : ℝ) / zetaReal L β))) := by
      calc _ ≤ ENNReal.ofReal ((32 * R) ^ 2 * (attachRate L β 1 A - 1) ^ 2 +
            ((A.card : ℝ) / zetaReal L β) ^ 2 *
              Real.exp ((1 / 16 : ℝ) * ((A.card : ℝ) / zetaReal L β)) *
              Real.exp (-(2 * R))) :=
            ENNReal.ofReal_le_ofReal (ssad_point _ _ R hY0 (hn A))
        _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity),
            ENNReal.ofReal_mul (by positivity), mul_comm (ENNReal.ofReal (Real.exp _)),
            ENNReal.ofReal_mul (by positivity)]
          have : (32 * R) ^ 2 = 1024 * R ^ 2 := by ring
          rw [this]
    calc _ ≤ P A * ((A.card : ℝ≥0∞) * (ENNReal.ofReal (1024 * R ^ 2) *
          ENNReal.ofReal ((attachRate L β 1 A - 1) ^ 2) +
        ENNReal.ofReal (Real.exp (-(2 * R))) * ENNReal.ofReal
          (((A.card : ℝ) / zetaReal L β) ^ 2 *
            Real.exp ((1 / 16 : ℝ) * ((A.card : ℝ) / zetaReal L β))))) := by gcongr
      _ = _ := by ring
  rw [ssad_vb_eq hβ, hrhs]
  calc (∑' A : Finset (Fin 6 → ℤ), P A * ((A.card : ℝ≥0∞) * ENNReal.ofReal
        (normalizedVolume L β (A : Set (Fin 6 → ℤ)) ^ 2 *
          (finLift (fun A => attachRate L β 1 A - 1) (A : Set (Fin 6 → ℤ))) ^ 2))) /
        susceptibility L β
      ≤ (∑' A : Finset (Fin 6 → ℤ),
          (ENNReal.ofReal (1024 * R ^ 2) *
            (P A * ((A.card : ℝ≥0∞) * ENNReal.ofReal ((attachRate L β 1 A - 1) ^ 2))) +
          ENNReal.ofReal (Real.exp (-(2 * R))) *
            (P A * ((A.card : ℝ≥0∞) * ENNReal.ofReal
              (((A.card : ℝ) / zetaReal L β) ^ 2 *
                Real.exp ((1 / 16 : ℝ) * ((A.card : ℝ) / zetaReal L β))))))) /
          susceptibility L β := by
        gcongr with A
        exact hpt A
    _ = ENNReal.ofReal (1024 * R ^ 2) *
          ((∑' A : Finset (Fin 6 → ℤ), P A * ((A.card : ℝ≥0∞) *
            ENNReal.ofReal ((attachRate L β 1 A - 1) ^ 2))) / susceptibility L β) +
        ENNReal.ofReal (Real.exp (-(2 * R))) *
          ((∑' A : Finset (Fin 6 → ℤ), P A * ((A.card : ℝ≥0∞) * ENNReal.ofReal
              (((A.card : ℝ) / zetaReal L β) ^ 2 *
                Real.exp ((1 / 16 : ℝ) * ((A.card : ℝ) / zetaReal L β))))) /
            susceptibility L β) := by
        rw [tsum_add, ENNReal.tsum_mul_left, ENNReal.tsum_mul_left, ENNReal.add_div,
          mul_div_assoc, mul_div_assoc]
    _ ≤ _ := by
        gcongr
        calc ENNReal.ofReal (Real.exp (-(2 * R))) * ((∑' A : Finset (Fin 6 → ℤ),
              P A * ((A.card : ℝ≥0∞) * ENNReal.ofReal
              (((A.card : ℝ) / zetaReal L β) ^ 2 *
                Real.exp ((1 / 16 : ℝ) * ((A.card : ℝ) / zetaReal L β))))) /
            susceptibility L β)
            ≤ ENNReal.ofReal (Real.exp (-(2 * R))) * ENNReal.ofReal 26 :=
              mul_le_mul' le_rfl (ssad_expMoment hβ hV)
          _ = ENNReal.ofReal (Real.exp (-(2 * R)) * 26) :=
              (ENNReal.ofReal_mul (Real.exp_pos _).le).symm
          _ ≤ _ := by
              apply ENNReal.ofReal_le_ofReal
              have := ssad_exp_R hL
              have hj := sq_nonneg (entryJ L)
              nlinarith

theorem volume_bound :
    ∀ (c₀ C₀ : ℝ), 0 < c₀ → 0 < C₀ →
      ∃ C : ℝ, 0 < C ∧ ∃ L₀ : ℕ, ∀ L : ℕ, L₀ ≤ L → ∀ T : ℝ,
        let βe := (1 - entryJ L ^ (1 / 100 : ℝ)).toNNReal
        let te := flowTime L βe
        let J := fun z => ENNReal.ofReal (interaction L z)
        let K3 := fun β =>
          let τ := twoPoint L β
          J ⋆ᵣ₊ (τ ⋆ᵣ₊ (τ ⋆ᵣ₊ τ))
        let K4 := fun β =>
          let τ := twoPoint L β
          let τ2 := τ ⋆ᵣ₊ τ
          J ⋆ᵣ₊ (τ2 ⋆ᵣ₊ τ2)
        te ≤ T →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L →
          1 ≤ chiReal L β → chiReal L β ≤ Real.exp T →
          c₀ ≤ flowG L β ∧
          Summable (fun z => ‖latticeEuclid z‖ ^ 4 * normalizedTwoPoint L β z) ∧
          twoPointMoment L β 4 ≤ C₀ * (entryQJ L * chiReal L β) ^ 2 ∧
          (⨆ z, K4 β z) ≤ ENNReal.ofReal (C₀ * entryJ L * chiReal L β)) →
        (∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          99 / 100 ≤ flowG L β ∧ 99 / 100 ≤ flowV L β ∧
          |gRate L β| + |vRate L β| ≤ 1 / 100 ∧
          (⨆ z, K3 β z) ≤ ENNReal.ofReal (1 / 1000)) →
        ∀ β : ℝ≥0, (β : ℝ≥0∞) < criticalIntensity L → te ≤ flowTime L β → flowTime L β ≤ T →
          let Y := fun A : Set (Fin 6 → ℤ) => normalizedVolume L β A
          let n₁ := finLift fun A => attachRate L β 1 A - 1
          volumeBiased L β (fun A => ENNReal.ofReal (Y A ^ 2 * n₁ A ^ 2)) ≤
            ENNReal.ofReal (C * entryR L ^ 2) * eta1 L β + ENNReal.ofReal (C * entryJ L ^ 2) := by
  intro c₀ C₀ _ _
  refine ⟨1024, by norm_num, 1, ?_⟩
  intro L hL T βe te J K3 K4 _ _ win β hβ hlo hhi Y n₁
  obtain ⟨hG, hV, _, _⟩ := win β hβ hlo hhi
  exact ssad_core hL hβ hG hV

end EntrySecondAttachmentSplit
end Z6
