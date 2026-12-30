module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.CommonBoundaryWeightForm

/-!
# Polynomial merger forms: the pair-law Cauchy-Schwarz bound

Bounds the root bracket of the pair sum by the two marginals through the
arithmetic-geometric mean inequality.
-/

public section

open MeasureTheory ProbabilityTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2671

open Auxiliary93

theorem amgm_enorm (u v : ℂ) (l : ℝ) (hl : 0 < l) :
    ‖u‖ₑ * ‖v‖ₑ ≤ ENNReal.ofReal (l / 2) * ‖u‖ₑ ^ 2 + ENNReal.ofReal (1 / (2 * l)) * ‖v‖ₑ ^ 2 := by
  rw [← ofReal_norm, ← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _),
    ← ENNReal.ofReal_pow (norm_nonneg _), ← ENNReal.ofReal_mul (norm_nonneg _),
    ← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by positivity),
    ← ENNReal.ofReal_add (by positivity) (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  set x := ‖u‖
  set y := ‖v‖
  have h : 0 ≤ (l * x - y) ^ 2 / (2 * l) := by positivity
  have : l / 2 * x ^ 2 + 1 / (2 * l) * y ^ 2 - x * y = (l * x - y) ^ 2 / (2 * l) := by
    field_simp
    ring
  linarith

theorem rootBracket_mono {L : ℕ} {β : ℝ≥0}
    {F G : (Bond → Bool) → Set Site → ℝ≥0∞} (h : F ≤ G) :
    rootBracket L β F ≤ rootBracket L β G :=
  lintegral_mono fun _ => ENNReal.div_le_div_right (h _ _) _

theorem enorm_pair_term_le (L : ℕ) (f g : Set Site → ℂ) (A B : Set Site) :
    ‖(((A.encard : ℝ≥0∞).toReal : ℂ) * ((B.encard : ℝ≥0∞).toReal : ℂ) *
        ((mergeRate L A B).toReal : ℂ)) * (conj (f A) * g B)‖ₑ ≤
      (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B * (‖f A‖ₑ * ‖g B‖ₑ) := by
  have h1 : ∀ x : ℝ≥0∞, ‖((x.toReal : ℝ) : ℂ)‖ₑ ≤ x := fun x => by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_toReal_le
  rw [eNorm_mul, eNorm_mul, eNorm_mul, eNorm_mul]
  have hc : ‖conj (f A)‖ₑ = ‖f A‖ₑ := by simp only [← ofReal_norm, Complex.norm_conj]
  rw [hc]
  gcongr
  · exact h1 _
  · exact h1 _
  · exact h1 _

theorem norm_R_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (f g : Set Site → ℂ) :
    ‖rootBracketComplex L β (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        (((A.encard : ℝ≥0∞).toReal : ℂ) * (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ) *
          ((mergeRate L A B).toReal : ℂ)) * (conj (f A) * g B))‖ₑ ≤
    rootBracket L β (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
          (‖f A‖ₑ * ‖g B‖ₑ)) := by
  unfold rootBracketComplex rootBracket
  refine (eNorm_integral_le_lintegral_eNorm _).trans (lintegral_mono_ae ?_)
  filter_upwards [ae_encard_cluster_ne_top hβ] with ω hfin
  have hzero : ((cluster ω 0).encard : ℝ≥0∞) ≠ 0 :=
    (zero_lt_one.trans_le (one_le_encard_cluster ω)).ne'
  have hr : ‖((((cluster ω 0).encard : ℝ≥0∞).toReal : ℝ) : ℂ)‖ₑ =
      ((cluster ω 0).encard : ℝ≥0∞) := by
    rw [← ofReal_norm, Complex.norm_real, Real.norm_of_nonneg ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal hfin]
  have hne : ((((cluster ω 0).encard : ℝ≥0∞).toReal : ℝ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr ⟨hzero, hfin⟩)
  rw [div_eq_mul_inv, eNorm_mul, eNorm_inv hne, hr, ← div_eq_mul_inv]
  refine ENNReal.div_le_div_right ?_ _
  exact eNorm_tsum_le_tsum_eNorm.trans (tsum_le_tsum fun B => enorm_pair_term_le L f g _ _)

/-- The attachment-weighted expectation. -/
noncomputable abbrev Bq (L : ℕ) (β : ℝ≥0) (F : Set Site → ℝ≥0∞) : ℝ≥0∞ :=
  volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * F K)

theorem Bq_eq (L : ℕ) (β : ℝ≥0) (F : Set Site → ℝ≥0∞) :
    Bq L β F = volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * F K) :=
  rfl

theorem R_bound {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hfirst : ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f A) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K))
    (hsecond : ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
      (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
      rootBracket L β (fun ω A =>
          ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
            (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
              f B) =
        ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K))
    (f g : Set Site → ℂ)
    (hg : ∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), ‖g ((· + z) '' K)‖ₑ = ‖g K‖ₑ)
    (l : ℝ) (hl : 0 < l) :
    ‖rootBracketComplex L β (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        (((A.encard : ℝ≥0∞).toReal : ℂ) * (((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞).toReal : ℂ) *
          ((mergeRate L A B).toReal : ℂ)) * (conj (f A) * g B))‖ₑ ≤
    ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
      (ENNReal.ofReal (l / 2) * Bq L β (fun K => ‖f K‖ₑ ^ 2) +
        ENNReal.ofReal (1 / (2 * l)) * Bq L β (fun K => ‖g K‖ₑ ^ 2)) := by
  have step : rootBracket L β (fun ω A =>
      ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
        (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
          (‖f A‖ₑ * ‖g B‖ₑ)) ≤
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
          ((A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
            (ENNReal.ofReal (l / 2) * ‖f A‖ₑ ^ 2) +
          (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
            (ENNReal.ofReal (1 / (2 * l)) * ‖g B‖ₑ ^ 2))) := by
    refine rootBracket_mono (fun _ A => tsum_le_tsum fun B => ?_)
    rw [← mul_add]
    exact mul_le_mul_right (amgm_enorm _ _ l hl) _
  refine (norm_R_le hβ f g).trans (step.trans ?_)
  rw [Auxiliary45.rootBracket_pair_add hβ
      (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B *
        (ENNReal.ofReal (l / 2) * ‖f A‖ₑ ^ 2))
      (fun A B => (A.encard : ℝ≥0∞) * (B.encard : ℝ≥0∞) * mergeRate L A B *
        (ENNReal.ofReal (1 / (2 * l)) * ‖g B‖ₑ ^ 2))]
  rw [hfirst (fun K => ENNReal.ofReal (l / 2) * ‖f K‖ₑ ^ 2),
    hsecond (fun K => ENNReal.ofReal (1 / (2 * l)) * ‖g K‖ₑ ^ 2)
      (fun z K => by simp only [hg z K])]
  have e : ∀ (c : ℝ≥0∞) (F : Set Site → ℝ≥0∞),
      volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * (c * F K)) =
        c * Bq L β F := by
    intro c F
    unfold Bq
    rw [← vb_const_mul hβ]
    congr 1
    funext K
    ring
  rw [e, e, ← mul_add]

theorem real_cs_of_amgm {x a b : ℝ} (hx : 0 ≤ x) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (h : ∀ l : ℝ, 0 < l → x ≤ l / 2 * a + 1 / (2 * l) * b) :
    x ≤ Real.sqrt a * Real.sqrt b := by
  by_contra hlt
  push Not at hlt
  rcases ha.eq_or_lt with ha0 | ha0
  · subst ha0
    have hxp : 0 < x := by simpa using hlt
    have := h (b / x + 1) (by positivity)
    simp only [mul_zero, zero_add] at this
    have h2 : 1 / (2 * (b / x + 1)) * b = b * x / (2 * (b + x)) := by
      field_simp
    rw [h2, le_div_iff₀ (by positivity)] at this
    nlinarith
  rcases hb.eq_or_lt with hb0 | hb0
  · subst hb0
    have hxp : 0 < x := by simpa using hlt
    have := h (x / a) (by positivity)
    simp only [mul_zero, add_zero] at this
    have h2 : x / a / 2 * a = x / 2 := by field_simp
    rw [h2] at this
    linarith
  · have hsa := Real.sqrt_pos.mpr ha0
    have hsb := Real.sqrt_pos.mpr hb0
    have := h (Real.sqrt b / Real.sqrt a) (by positivity)
    have h2 : Real.sqrt b / Real.sqrt a / 2 * a + 1 / (2 * (Real.sqrt b / Real.sqrt a)) * b =
        Real.sqrt a * Real.sqrt b := by
      have e1 : a = Real.sqrt a ^ 2 := (Real.sq_sqrt ha).symm
      have e2 : b = Real.sqrt b ^ 2 := (Real.sq_sqrt hb).symm
      field_simp
      nth_rewrite 1 [e1]
      nth_rewrite 2 [e2]
      ring
    linarith

theorem enn_cs_of_amgm {x a b : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤)
    (h : ∀ l : ℝ, 0 < l → x ≤ ENNReal.ofReal (l / 2) * a + ENNReal.ofReal (1 / (2 * l)) * b) :
    x ≤ a ^ (1 / 2 : ℝ) * b ^ (1 / 2 : ℝ) := by
  have hx : x ≠ ⊤ := by
    have := h 1 one_pos
    refine ne_top_of_le_ne_top ?_ this
    exact ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb⟩
  rw [← ENNReal.ofReal_toReal hx]
  have hr : ENNReal.ofReal x.toReal ≤ ENNReal.ofReal (Real.sqrt a.toReal * Real.sqrt b.toReal) := by
    refine ENNReal.ofReal_le_ofReal (real_cs_of_amgm ENNReal.toReal_nonneg ENNReal.toReal_nonneg
      ENNReal.toReal_nonneg fun l hl => ?_)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha,
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb⟩) (h l hl)
    simpa only [ENNReal.toReal_add (ENNReal.mul_ne_top ENNReal.ofReal_ne_top ha)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hb), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ l / 2),
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 1 / (2 * l))] using this
  refine hr.trans (le_of_eq ?_)
  rw [← ENNReal.ofReal_toReal (ENNReal.mul_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) ha)
    (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hb))]
  congr 1
  rw [ENNReal.toReal_mul, Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ENNReal.toReal_rpow,
    ENNReal.toReal_rpow]

end Auxiliary2671
end Z6
