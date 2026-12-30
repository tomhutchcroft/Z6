module

public import Mathlib
public import Z6.Combinatorics.PivotalMonotone
public import Z6.Defs.Entry
public import Z6.Defs.EntryItems
public import Z6.Defs.EntryStanding
public import Z6.Defs.Frontier
public import Z6.Defs.Sec3
public import Z6.Defs.Sec5
public import Z6.Defs.Sec6
public import Z6.External.Russo
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.RootedTestInterpolatedTreeNormAux
import Z6.Proofs.SmoothedPivotalGoodPartBoundAux2
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Foundations.FourierMarkNorm

/-! The height split of the rooted tree norm with a lower bound supplied abstractly, the domination of
a source row by the tested sum of an interaction convolution, the bound on the scaled norm of that
convolution, and the elementary absorption of the Fourier moment and the logarithm. -/

public section

open MeasureTheory UnitAddTorus Filter
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6

namespace Auxiliary2102

open Auxiliary343

/-- The height split of the rooted tree norm, with the lower part bounded by an abstract volume
estimate. -/
theorem interp_finite {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (P : ℝ≥0∞) (hP : 1 ≤ P) (Cl Cb : ℝ) (hCl : 0 ≤ Cl)
    (hCb : 0 < Cb)
    (hlowb : ∀ (g' : (Fin 6 → ℤ) → ℝ≥0∞) (t : ℝ), 0 ≤ t → (∀ x, g' x ≤ ENNReal.ofReal t) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2) P
          (rootedLaw L β) ≤ ENNReal.ofReal (zetaReal L β * t) * ENNReal.ofReal Cl)
    (q₀ ρ : ℝ) (hq₀ : 2 < q₀) (hρ : q₀ / 2 ≤ ρ)
    (htree : ∀ g' : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, g' x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2) P
          (rootedLaw L β) ≤
        ENNReal.ofReal (Cb * chiReal L β ^ 2 / corrLength L β ^ 6) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ 2 *
          scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g' x).toReal))
    (g : (Fin 6 → ℤ) → ℝ≥0∞) (hg : ∀ x, g x < ⊤) :
    eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2) P (rootedLaw L β) ≤
      ENNReal.ofReal ((Cl + Cb) * chiReal L β ^ 2 / corrLength L β ^ 6 *
          flowV L β ^ (1 - q₀ / (2 * ρ))) *
        (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ (q₀ / ρ) *
        scaledNorm L β (ENNReal.ofReal ρ) (fun x => (g x).toReal) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hV : 0 < flowV L β := flowV_pos hβ'
  have hζ : zetaReal L β = flowV L β * chiReal L β ^ 2 := by
    unfold flowV; field_simp
  have ha : 0 < q₀ / 2 := by linarith
  have hρpos : 0 < ρ := ha.trans_le hρ
  have hs : 0 < corrLength L β ^ 6 := pow_pos hξ 6
  have hq : q₀ / (2 * ρ) = (q₀ / 2) / ρ := by field_simp
  have hq2 : q₀ / ρ = 2 * ((q₀ / 2) / ρ) := by field_simp
  have hspos : 0 < q₀ / ρ := by positivity
  rw [hq]
  generalize hΦdef : eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β) = Φ at htree ⊢
  set N := scaledNorm L β (ENNReal.ofReal ρ) (fun x => (g x).toReal) with hNdef
  set X := eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2)
    P (rootedLaw L β) with hXdef
  have hCf : 0 < (Cl + Cb) * chiReal L β ^ 2 / corrLength L β ^ 6 *
      flowV L β ^ (1 - (q₀ / 2) / ρ) := by positivity
  set Cf := (Cl + Cb) * chiReal L β ^ 2 / corrLength L β ^ 6 *
      flowV L β ^ (1 - (q₀ / 2) / ρ) with hCfdef
  have hΦs : Φ ≠ 0 → Φ ^ (q₀ / ρ) ≠ 0 := fun h0 h => by
    rcases ENNReal.rpow_eq_zero_iff.1 h with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact h0 h1
    · linarith
  by_cases hΦ0 : Φ = 0
  · calc X ≤ _ := htree g hg
      _ = 0 := by rw [hΦ0]; simp
      _ ≤ _ := zero_le
  have hcne : ENNReal.ofReal Cf ≠ 0 := (ENNReal.ofReal_pos.2 hCf).ne'
  by_cases hN0 : N = 0
  · have hE : eLpNorm (fun x => (g x).toReal) (ENNReal.ofReal ρ) Measure.count = 0 := by
      have h := hN0
      simp only [hNdef, scaledNorm] at h
      rcases mul_eq_zero.1 h with h | h
      · exact absurd h (ENNReal.ofReal_pos.2 (Real.rpow_pos_of_pos hξ _)).ne'
      · exact h
    have hg0 : ∀ x, g x ≤ ENNReal.ofReal 0 := fun x => by
      have := le_eLpNorm_count hg (p := ENNReal.ofReal ρ) (by simpa using hρpos) x
      rwa [hE, ← ENNReal.ofReal_zero] at this
    have := hlowb g 0 le_rfl hg0
    calc X ≤ _ := this
      _ = 0 := by simp
      _ ≤ _ := zero_le
  by_cases hNtop : N = ⊤
  · rw [hNtop, ENNReal.mul_top (mul_ne_zero hcne (hΦs hΦ0))]
    exact le_top
  by_cases hΦtop : Φ = ⊤
  · rw [hΦtop, ENNReal.top_rpow_of_pos hspos, ENNReal.mul_top hcne, ENNReal.top_mul hN0]
    exact le_top
  clear_value N X
  obtain ⟨Nr, hNr, hNeq⟩ : ∃ Nr : ℝ, 0 < Nr ∧ N = ENNReal.ofReal Nr :=
    ⟨N.toReal, ENNReal.toReal_pos hN0 hNtop, (ENNReal.ofReal_toReal hNtop).symm⟩
  obtain ⟨Φr, hΦr, hΦeq⟩ : ∃ Φr : ℝ, 0 < Φr ∧ Φ = ENNReal.ofReal Φr :=
    ⟨Φ.toReal, ENNReal.toReal_pos hΦ0 hΦtop, (ENNReal.ofReal_toReal hΦtop).symm⟩
  subst hΦeq
  obtain ⟨h, hh⟩ : ∃ h : ℝ, h = (Φr ^ 2 / flowV L β) ^ ((q₀ / 2) / ρ) * Nr := ⟨_, rfl⟩
  have hhpos : 0 < h := by rw [hh]; positivity
  obtain ⟨hk1, hk2⟩ := key_real hV hΦr hNr ha hρpos
  rw [← hh] at hk1 hk2
  obtain ⟨t, ht⟩ : ∃ t : ℝ, t = h / corrLength L β ^ 6 := ⟨_, rfl⟩
  have htpos : 0 < t := by rw [ht]; positivity
  have hst : corrLength L β ^ 6 * t = h := by rw [ht]; field_simp
  have hup := upper_scaledNorm_le L β hξ hg (a := q₀ / 2) (ρ := ρ) (t := t) ha hρ htpos
  rw [hst, ← hNdef] at hup
  obtain ⟨Y, hYdef⟩ : ∃ Y, Y = scaledNorm L β (ENNReal.ofReal (q₀ / 2))
      (fun x => (upperPart g t x).toReal) := ⟨_, rfl⟩
  rw [← hYdef] at hup
  have hY : Y ≤ ENNReal.ofReal (((h ^ (q₀ / 2 - ρ)) * Nr ^ ρ) ^ (1 / (q₀ / 2))) := by
    calc Y = (Y ^ (q₀ / 2)) ^ (q₀ / 2)⁻¹ := (ENNReal.rpow_rpow_inv ha.ne' Y).symm
      _ ≤ (ENNReal.ofReal (h ^ (q₀ / 2 - ρ)) * N ^ ρ) ^ (q₀ / 2)⁻¹ :=
          ENNReal.rpow_le_rpow hup (inv_nonneg.2 ha.le)
      _ = _ := by
          rw [hNeq, ENNReal.ofReal_rpow_of_nonneg hNr.le hρpos.le,
            ← ENNReal.ofReal_mul (Real.rpow_nonneg hhpos.le _),
            ENNReal.ofReal_rpow_of_nonneg (mul_nonneg (Real.rpow_nonneg hhpos.le _)
              (Real.rpow_nonneg hNr.le _)) (inv_nonneg.2 ha.le), one_div]
  have hsplit : (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2) =
      (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum (lowerPart g t) p.1 p.2) +
        (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum (upperPart g t) p.1 p.2) := by
    funext p
    simp only [Pi.add_apply, testedSum]
    rw [← tsum_add]
    exact tsum_congr fun v => congrFun (lowerPart_add_upperPart g t) _
  have hlow := hlowb (lowerPart g t) t htpos.le (lowerPart_le g t)
  have hupp := htree (upperPart g t) (upperPart_lt_top hg t)
  rw [← hYdef] at hupp
  have hXle : X ≤ ENNReal.ofReal (zetaReal L β * t) * ENNReal.ofReal Cl +
      ENNReal.ofReal (Cb * chiReal L β ^ 2 / corrLength L β ^ 6) * ENNReal.ofReal Φr ^ 2 *
        ENNReal.ofReal (((h ^ (q₀ / 2 - ρ)) * Nr ^ ρ) ^ (1 / (q₀ / 2))) := by
    calc X = eLpNorm ((fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) =>
          testedSum (lowerPart g t) p.1 p.2) +
        (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum (upperPart g t) p.1 p.2))
          P (rootedLaw L β) := by rw [hXdef, hsplit]
      _ ≤ _ := eLpNorm_add_le hP
      _ ≤ _ := add_le_add hlow (hupp.trans (by gcongr))
  refine hXle.trans ?_
  have hYr : 0 ≤ ((h ^ (q₀ / 2 - ρ)) * Nr ^ ρ) ^ (1 / (q₀ / 2)) :=
    Real.rpow_nonneg (mul_nonneg (Real.rpow_nonneg hhpos.le _) (Real.rpow_nonneg hNr.le _)) _
  have hζpos : 0 < zetaReal L β := by rw [hζ]; positivity
  have hc1 : 0 ≤ Cb * chiReal L β ^ 2 / corrLength L β ^ 6 := by positivity
  have hζt : 0 ≤ zetaReal L β * t := (mul_pos hζpos htpos).le
  have hEq : zetaReal L β * t * Cl +
      Cb * chiReal L β ^ 2 / corrLength L β ^ 6 * Φr ^ 2 *
        ((h ^ (q₀ / 2 - ρ)) * Nr ^ ρ) ^ (1 / (q₀ / 2)) =
      Cf * Φr ^ (2 * ((q₀ / 2) / ρ)) * Nr := by
    rw [hζ, ht, hCfdef]
    linear_combination (Cl * chiReal L β ^ 2 / corrLength L β ^ 6) * hk1 +
      (Cb * chiReal L β ^ 2 / corrLength L β ^ 6) * hk2
  have e1 : ENNReal.ofReal (zetaReal L β * t * Cl) =
      ENNReal.ofReal (zetaReal L β * t) * ENNReal.ofReal Cl :=
    ENNReal.ofReal_mul hζt
  have e2 : ENNReal.ofReal (Cb * chiReal L β ^ 2 / corrLength L β ^ 6 * Φr ^ 2 *
        ((h ^ (q₀ / 2 - ρ)) * Nr ^ ρ) ^ (1 / (q₀ / 2))) =
      ENNReal.ofReal (Cb * chiReal L β ^ 2 / corrLength L β ^ 6) * ENNReal.ofReal Φr ^ 2 *
        ENNReal.ofReal (((h ^ (q₀ / 2 - ρ)) * Nr ^ ρ) ^ (1 / (q₀ / 2))) := by
    rw [ENNReal.ofReal_mul (mul_nonneg hc1 (sq_nonneg _)), ENNReal.ofReal_mul hc1,
      ENNReal.ofReal_pow hΦr.le]
  have e3 : ENNReal.ofReal (Cf * Φr ^ (2 * ((q₀ / 2) / ρ)) * Nr) =
      ENNReal.ofReal Cf * ENNReal.ofReal Φr ^ (2 * ((q₀ / 2) / ρ)) * ENNReal.ofReal Nr := by
    rw [ENNReal.ofReal_mul (mul_nonneg hCf.le (Real.rpow_nonneg hΦr.le _)),
      ENNReal.ofReal_mul hCf.le, ENNReal.ofReal_rpow_of_nonneg hΦr.le (by positivity)]
  rw [hNeq, hq2, ← e1, ← e2, ← ENNReal.ofReal_add (mul_nonneg hζt hCl)
    (mul_nonneg (mul_nonneg hc1 (sq_nonneg _)) hYr), ← e3]
  exact ENNReal.ofReal_le_ofReal hEq.le

/-- The lower part of the height split, from the rooted tree norm at the exponent `∞`. -/
theorem lower_of_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (P : ℝ≥0∞) (C₂ : ℝ) (hC₂ : 0 ≤ C₂) (q₀ : ℝ) (Φ : ℝ≥0∞)
    (htop : ∀ g' : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, g' x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2) P
          (rootedLaw L β) ≤
        ENNReal.ofReal (C₂ * chiReal L β ^ 2 / corrLength L β ^ 6 *
          flowV L β ^ (1 - q₀ / (2 * (⊤ : ℝ≥0∞).toReal))) *
          Φ ^ (q₀ / (⊤ : ℝ≥0∞).toReal) * scaledNorm L β ⊤ (fun x => (g' x).toReal))
    (g' : (Fin 6 → ℤ) → ℝ≥0∞) (t : ℝ) (ht : 0 ≤ t) (hg' : ∀ x, g' x ≤ ENNReal.ofReal t) :
    eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2) P
        (rootedLaw L β) ≤ ENNReal.ofReal (zetaReal L β * t) * ENNReal.ofReal C₂ := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hV : 0 < flowV L β := flowV_pos hβ'
  have hζ : zetaReal L β = flowV L β * chiReal L β ^ 2 := by
    unfold flowV; field_simp
  refine (htop g' fun x => (hg' x).trans_lt ENNReal.ofReal_lt_top).trans ?_
  simp only [ENNReal.toReal_top, div_zero, mul_zero, sub_zero, ENNReal.rpow_zero, mul_one,
    Real.rpow_one]
  have hN : scaledNorm L β ⊤ (fun x => (g' x).toReal) ≤
      ENNReal.ofReal (corrLength L β ^ 6 * t) := by
    unfold scaledNorm
    simp only [ENNReal.toReal_top, inv_zero, sub_zero, mul_one]
    have e6 : corrLength L β ^ (6 : ℝ) = corrLength L β ^ 6 := by
      exact_mod_cast Real.rpow_natCast _ 6
    rw [e6, ENNReal.ofReal_mul (by positivity)]
    gcongr
    rw [eLpNorm_exponent_top (measurable_of_countable _).aestronglyMeasurable]
    refine eLpNormEssSup_le_of_ae_eNorm_bound (Filter.Eventually.of_forall fun x => ?_)
    rw [Real.eNorm_eq_ofReal ENNReal.toReal_nonneg]
    exact ENNReal.ofReal_le_ofReal (ENNReal.toReal_le_of_le_ofReal ht (hg' x))
  calc _ ≤ ENNReal.ofReal (C₂ * chiReal L β ^ 2 / corrLength L β ^ 6 * flowV L β) *
        ENNReal.ofReal (corrLength L β ^ 6 * t) := by gcongr
    _ = _ := by
      rw [← ENNReal.ofReal_mul (by positivity), ← ENNReal.ofReal_mul (by rw [hζ]; positivity)]
      congr 1
      rw [hζ]
      field_simp

/-- The rooted tree norm with a constant uniform in the exponent `r ≥ q₀/2`, from the two
endpoints `r = q₀/2` and `r = ∞`. -/
theorem tree_uniform {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hξ : 0 < corrLength L β) (P : ℝ≥0∞) (hP : 1 ≤ P) (C₁ C₂ q₀ : ℝ) (hC₁ : 0 < C₁)
    (hC₂ : 0 ≤ C₂) (hq₀ : 2 < q₀)
    (h₁ : ∀ g' : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, g' x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2) P
          (rootedLaw L β) ≤
        ENNReal.ofReal (C₁ * chiReal L β ^ 2 / corrLength L β ^ 6 *
          flowV L β ^ (1 - q₀ / (2 * (ENNReal.ofReal (q₀ / 2)).toReal))) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^
            (q₀ / (ENNReal.ofReal (q₀ / 2)).toReal) *
          scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g' x).toReal))
    (h₂ : ∀ g' : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, g' x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2) P
          (rootedLaw L β) ≤
        ENNReal.ofReal (C₂ * chiReal L β ^ 2 / corrLength L β ^ 6 *
          flowV L β ^ (1 - q₀ / (2 * (⊤ : ℝ≥0∞).toReal))) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ (q₀ / (⊤ : ℝ≥0∞).toReal) *
          scaledNorm L β ⊤ (fun x => (g' x).toReal))
    (r : ℝ≥0∞) (hr : ENNReal.ofReal (q₀ / 2) ≤ r) (g : (Fin 6 → ℤ) → ℝ≥0∞)
    (hg : ∀ x, g x < ⊤) :
    eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g p.1 p.2) P (rootedLaw L β) ≤
      ENNReal.ofReal ((C₂ + C₁) * chiReal L β ^ 2 / corrLength L β ^ 6 *
          flowV L β ^ (1 - q₀ / (2 * r.toReal))) *
        (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ (q₀ / r.toReal) *
        scaledNorm L β r (fun x => (g x).toReal) := by
  have hβ' : ENNReal.ofReal (β : ℝ) < criticalIntensity L := by simpa using hβ
  have hχ : 0 < chiReal L β := chiReal_pos hβ'
  have hV : 0 < flowV L β := flowV_pos hβ'
  have hlowb := lower_of_top hβ hξ P C₂ hC₂ q₀ _ h₂
  have hq0 : q₀ ≠ 0 := by positivity
  have htree : ∀ g' : (Fin 6 → ℤ) → ℝ≥0∞, (∀ x, g' x < ⊤) →
      eLpNorm (fun p : Set (Fin 6 → ℤ) × (Fin 6 → ℤ) => testedSum g' p.1 p.2) P
          (rootedLaw L β) ≤
        ENNReal.ofReal (C₁ * chiReal L β ^ 2 / corrLength L β ^ 6) *
          (eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β)) ^ 2 *
          scaledNorm L β (ENNReal.ofReal (q₀ / 2)) (fun x => (g' x).toReal) := by
    intro g' hg'
    have h := h₁ g' hg'
    have e1 : (ENNReal.ofReal (q₀ / 2)).toReal = q₀ / 2 := ENNReal.toReal_ofReal (by linarith)
    have e2 : q₀ / (2 * (q₀ / 2)) = 1 := by field_simp
    have e3 : q₀ / (q₀ / 2) = 2 := by field_simp
    rw [e1, e2, e3, sub_self, Real.rpow_zero, mul_one, ENNReal.rpow_two] at h
    exact h
  by_cases hrtop : r = ⊤
  · subst hrtop
    refine (h₂ g hg).trans ?_
    gcongr
    linarith
  · have hρ : q₀ / 2 ≤ r.toReal := by
      have := ENNReal.toReal_mono hrtop hr
      rwa [ENNReal.toReal_ofReal (by linarith)] at this
    have hrρ : r = ENNReal.ofReal r.toReal := (ENNReal.ofReal_toReal hrtop).symm
    generalize r.toReal = ρ at hρ hrρ ⊢
    subst hrρ
    exact interp_finite hβ hξ P hP C₂ C₁ hC₂ hC₁ hlowb q₀ ρ hq₀ hρ htree g hg

/-- The norm of the low-frequency transform part is even in the site. -/
theorem fourier_low_neg (L : ℕ) (b : ℝ≥0) (S : Set (UnitAddTorus (Fin 6)))
    (x : Fin 6 → ℤ) :
    ‖∫ θ in S, markedKernelHat L b θ * conj (mFourier (-x) θ)‖ =
      ‖∫ θ in S, markedKernelHat L b θ * conj (mFourier x θ)‖ := by
  have h : ∀ θ, markedKernelHat L b θ * conj (mFourier (-x) θ) =
      conj (markedKernelHat L b θ * conj (mFourier x θ)) := by
    intro θ
    have hK : conj (markedKernelHat L b θ) = markedKernelHat L b θ :=
      Complex.conj_eq_iff_re.2 (Auxiliary426.marked_eq_re L b θ).symm
    rw [mFourier_neg, map_mul, hK]
  simp_rw [h]
  rw [integral_conj, Complex.norm_conj]

/-- The test `z ↦ ∑_b J(b) h(z + b)`. -/
noncomputable def convJ (L : ℕ) (h : (Fin 6 → ℤ) → ℝ) (z : Fin 6 → ℤ) : ℝ≥0∞ :=
  ∑' b, ENNReal.ofReal (interaction L b) * ENNReal.ofReal (h (z + b))

theorem summable_interaction_mul (L : ℕ) (f : (Fin 6 → ℤ) → ℝ) :
    Summable (fun b => interaction L b * f b) :=
  summable_of_ne_finset_zero (s := Finset.Icc (fun _ : Fin 6 => -(L : ℤ)) (fun _ => (L : ℤ)))
    fun b hb => by rw [Bridge.interaction_eq_zero_of_notMem L b hb, zero_mul]

theorem convJ_eq (L : ℕ) (h : (Fin 6 → ℤ) → ℝ) (hh : ∀ x, 0 ≤ h x) (z : Fin 6 → ℤ) :
    convJ L h z = ENNReal.ofReal (∑' y, interaction L y * h (z - y)) := by
  have e : (∑' y, interaction L y * h (z - y)) = ∑' b, interaction L b * h (z + b) := by
    rw [← (Equiv.neg (Fin 6 → ℤ)).tsum_eq (fun y => interaction L y * h (z - y))]
    refine tsum_congr fun b => ?_
    simp only [Equiv.neg_apply, Bridge.interaction_neg, sub_neg_eq_add]
  rw [e, ENNReal.ofReal_tsum_of_nonneg
    (fun b => mul_nonneg (Bridge.interaction_nonneg L b) (hh _)) (summable_interaction_mul L _),
    convJ]
  exact tsum_congr fun b => (ENNReal.ofReal_mul (Bridge.interaction_nonneg L b)).symm

theorem convJ_lt_top (L : ℕ) (h : (Fin 6 → ℤ) → ℝ) (hh : ∀ x, 0 ≤ h x) (z : Fin 6 → ℤ) :
    convJ L h z < ⊤ := by
  rw [convJ_eq L h hh z]
  exact ENNReal.ofReal_lt_top

theorem scaledNorm_convJ_le {L : ℕ} (hL : 1 ≤ L) (β : ℝ≥0) {r : ℝ≥0∞} (hr : 1 ≤ r)
    (h : (Fin 6 → ℤ) → ℝ) (hh : ∀ x, 0 ≤ h x) :
    scaledNorm L β r (fun z => (convJ L h z).toReal) ≤ scaledNorm L β r h := by
  have e : (fun z => (convJ L h z).toReal) = fun z => ∑' y, interaction L y * h (z - y) := by
    funext z
    rw [convJ_eq L h hh z, ENNReal.toReal_ofReal
      (tsum_nonneg fun y => mul_nonneg (Bridge.interaction_nonneg L y) (hh _))]
  rw [e]
  refine (scaledNorm_convolution_le L β (p := 1) (q := r) (r := r) le_rfl hr hr (by simp)
    (interaction L) h).trans ?_
  have h1 : scaledNorm L β 1 (interaction L) = 1 := by
    rw [scaledNorm, eLpNorm_one_eq_lintegral_eNorm (measurable_of_countable _).aestronglyMeasurable,
      lintegral_count]
    simp only [ENNReal.toReal_one, inv_one, sub_self, mul_zero, Real.rpow_zero,
      ENNReal.ofReal_one, one_mul]
    simp_rw [Real.eNorm_eq_ofReal (Bridge.interaction_nonneg L _)]
    rw [← ENNReal.ofReal_tsum_of_nonneg (Bridge.interaction_nonneg L)
      (Bridge.summable_interaction L), Bridge.interaction_eq_boxStep,
      PercLib.Analysis.tsum_boxStep (by decide) hL]
    simp
  rw [h1, one_mul]

/-- A source row dominated by a translation-invariant even majorant is dominated by the tested
sum of the interaction convolution. -/
theorem row_le_tested (L : ℕ) (β : ℝ≥0)
    (ρ : Finset (Fin 6 → ℤ) → (Fin 6 → ℤ) → (Fin 6 → ℤ) → ℝ≥0∞) (K : (Fin 6 → ℤ) → ℝ≥0∞)
    (hρ : ∀ A x y, ρ A x y ≤ K (y - x)) (heven : ∀ x, K (-x) = K x) (hfin : ∀ x, K x ≠ ⊤)
    (g h : (Fin 6 → ℤ) → ℝ) (hg : ∀ x, 0 ≤ g x)
    (hh : ∀ x, HasSum (fun y => (K y).toReal * g (x - y)) (h x))
    (C : Set (Fin 6 → ℤ)) (w : Fin 6 → ℤ) :
    sourceRowRate L β ρ (fun x => ENNReal.ofReal (g x)) C w ≤
      ENNReal.ofReal (corrLength L β ^ 6) / susceptibility L β ^ 2 *
        testedSum (convJ L h) C w := by
  by_cases hC : C.Finite
  swap
  · simp [sourceRowRate, finLift, hC]
  obtain ⟨F, rfl⟩ : ∃ F : Finset (Fin 6 → ℤ), C = F := ⟨hC.toFinset, hC.coe_toFinset.symm⟩
  rw [sourceRowRate, finLift_coe]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hin : ∀ a, ∑' x, K (x - a) * ENNReal.ofReal (g (x - w)) =
      ENNReal.ofReal (h (a - w)) := by
    intro a
    rw [← (Equiv.subLeft a).tsum_eq]
    have e : ∀ y, K (Equiv.subLeft a y - a) * ENNReal.ofReal (g (Equiv.subLeft a y - w)) =
        ENNReal.ofReal ((K y).toReal * g (a - w - y)) := by
      intro y
      simp only [Equiv.subLeft_apply]
      rw [show a - y - a = -y by abel, heven, show a - y - w = a - w - y by abel,
        ENNReal.ofReal_mul ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (hfin y)]
    simp_rw [e]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun y => mul_nonneg ENNReal.toReal_nonneg (hg _))
      (hh _).summable, (hh _).tsum_eq]
  have hout : ∀ v, ∑' a, ENNReal.ofReal (interaction L (a - v)) *
      ENNReal.ofReal (h (a - w)) = convJ L h (v - w) := by
    intro v
    rw [convJ, ← (Equiv.addLeft v).tsum_eq]
    refine tsum_congr fun b => ?_
    simp only [Equiv.coe_addLeft]
    rw [add_sub_cancel_left, show v + b - w = v - w + b by abel]
  calc ∑' a, ∑' x, ENNReal.ofReal (attachWeight L F a) * ρ F a x * ENNReal.ofReal (g (x - w))
      ≤ ∑' a, ∑' x, ∑ v ∈ F, ENNReal.ofReal (interaction L (a - v)) *
          (K (x - a) * ENNReal.ofReal (g (x - w))) := by
        refine tsum_le_tsum fun a => tsum_le_tsum fun x => ?_
        rw [attachWeight, ENNReal.ofReal_sum_of_nonneg
          (fun v _ => Bridge.interaction_nonneg L _), ← Finset.sum_mul, mul_assoc]
        gcongr
        exact hρ _ _ _
    _ = ∑ v ∈ F, ∑' a, ENNReal.ofReal (interaction L (a - v)) *
          ∑' x, K (x - a) * ENNReal.ofReal (g (x - w)) := by
        rw [← Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        refine tsum_congr fun a => ?_
        rw [Summable.tsum_finsetSum (fun _ _ => CompleteLattice.summable)]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [ENNReal.tsum_mul_left]
    _ = ∑ v ∈ F, convJ L h (v - w) := by
        simp_rw [hin, hout]
    _ = testedSum (convJ L h) (F : Set (Fin 6 → ℤ)) w := by
        rw [testedSum, Finset.tsum_subtype' F (fun v => convJ L h (v - w))]

/-- The `L^m` norm, as a lintegral of the `m`-th power, of a function dominated by a constant
multiple. -/
theorem lp_const_le {α : Type*} [MeasurableSpace α] (μ : Measure α) (m : ℕ) (hm : 1 ≤ m)
    (f F : α → ℝ≥0∞) (c : ℝ≥0∞) (hc : c ≠ ⊤) (hfF : ∀ x, f x ≤ c * F x)
    (hF : AEStronglyMeasurable F μ) :
    (∫⁻ x, f x ^ m ∂μ) ^ (1 / (m : ℝ)) ≤ c * eLpNorm F (ENNReal.ofReal m) μ := by
  have hmpos : (0 : ℝ) < m := by exact_mod_cast hm
  rw [eLpNorm_enn_eq F hF hmpos]
  calc (∫⁻ x, f x ^ m ∂μ) ^ (1 / (m : ℝ))
      ≤ (∫⁻ x, c ^ m * F x ^ (m : ℝ) ∂μ) ^ (1 / (m : ℝ)) := by
        gcongr with x
        rw [ENNReal.rpow_natCast, ← mul_pow]
        exact pow_le_pow_left₀ (by positivity) (hfF x) m
    _ = c * (∫⁻ x, F x ^ (m : ℝ) ∂μ) ^ (1 / (m : ℝ)) := by
        rw [lintegral_const_mul' _ _ (ENNReal.pow_ne_top hc),
          ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_natCast,
          ← ENNReal.rpow_mul, mul_one_div_cancel hmpos.ne', ENNReal.rpow_one]

/-- `φ ≥ 0`. -/
theorem phi_nonneg' {L : ℕ} {b : ℝ≥0} (hb : (b : ℝ≥0∞) < criticalIntensity L)
    (k : UnitAddTorus (Fin 6)) : 0 ≤ phi L b k := by
  rw [← fourier_mark_norm hb k, volumeBiasedReal]
  exact div_nonneg (integral_nonneg fun _ => by positivity) (chiReal_pos (by simpa using hb)).le

theorem phi_norm_pow_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {q₀ : ℝ}
    (hq : 0 < q₀) {A : ℝ} (hint : Integrable (fun θ => phi L β θ ^ q₀) (nuMeasure L β))
    (hA : ∫ θ, phi L β θ ^ q₀ ∂nuMeasure L β ≤ A) :
    eLpNorm (phi L β) (ENNReal.ofReal q₀) (nuMeasure L β) ^ q₀ ≤ ENNReal.ofReal A := by
  have hmeas : AEStronglyMeasurable (phi L β) (nuMeasure L β) :=
    (Auxiliary214.continuous_phi hβ).aestronglyMeasurable
  rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by simpa using hq) ENNReal.ofReal_ne_top hmeas,
    ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul, one_div_mul_cancel hq.ne', ENNReal.rpow_one]
  have e : ∀ θ, ‖phi L β θ‖ₑ ^ q₀ = ENNReal.ofReal (phi L β θ ^ q₀) := fun θ => by
    rw [Real.eNorm_eq_ofReal (phi_nonneg' hβ θ), ENNReal.ofReal_rpow_of_nonneg
      (phi_nonneg' hβ θ) hq.le]
  simp_rw [e]
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (Filter.Eventually.of_forall fun θ => Real.rpow_nonneg (phi_nonneg' hβ θ) _)]
  exact ENNReal.ofReal_le_ofReal hA

theorem rpow_le_one_add (x : ℝ≥0∞) {s : ℝ} (hs0 : 0 ≤ s) (hs1 : s ≤ 1) : x ^ s ≤ 1 + x := by
  rcases le_total x 1 with h | h
  · exact (ENNReal.rpow_le_one h hs0).trans le_self_add
  · calc x ^ s ≤ x ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_le h hs1
      _ = x := ENNReal.rpow_one x
      _ ≤ 1 + x := le_add_self

theorem phi_factor_le (Φ : ℝ≥0∞) {q₀ A ρ : ℝ} (hq : 2 < q₀) (hA : Φ ^ q₀ ≤ ENNReal.ofReal A)
    (hρ : ρ = 0 ∨ q₀ / 2 ≤ ρ) : Φ ^ (q₀ / ρ) ≤ 1 + ENNReal.ofReal A := by
  rcases hρ with h | h
  · rw [h, div_zero, ENNReal.rpow_zero]
    exact le_self_add
  · have hρ : 0 < ρ := by linarith
    rw [div_eq_mul_one_div, ENNReal.rpow_mul]
    refine (ENNReal.rpow_le_rpow hA (by positivity)).trans (rpow_le_one_add _ (by positivity) ?_)
    rw [div_le_one hρ]
    linarith

theorem log_absorb {d ε Cp : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) (hε : 0 < ε) (hCp : 0 ≤ Cp) :
    1 + Cp * (1 + Real.log (1 / d) ^ 4) ≤ (1 + Cp + Cp * (4 / ε) ^ 4) * d ^ (-ε) := by
  have hl0 : 0 ≤ Real.log (1 / d) := Real.log_nonneg (by rw [le_div_iff₀ hd]; linarith)
  have hl := Real.log_le_rpow_div (x := 1 / d) (by positivity) (ε := ε / 4) (by positivity)
  have hpow : ((1 / d) ^ (ε / 4)) ^ 4 = d ^ (-ε) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity), one_div, Real.inv_rpow hd.le,
      ← Real.rpow_neg hd.le]
    norm_num
  have hl4 : Real.log (1 / d) ^ 4 ≤ (4 / ε) ^ 4 * d ^ (-ε) := by
    calc Real.log (1 / d) ^ 4 ≤ ((1 / d) ^ (ε / 4) / (ε / 4)) ^ 4 := pow_le_pow_left₀ hl0 hl 4
      _ = _ := by
        rw [div_pow, hpow]
        field_simp
  have h1 : 1 ≤ d ^ (-ε) := Real.one_le_rpow_of_pos_of_le_one_of_nonpos hd hd1 (by linarith)
  nlinarith [mul_le_mul_of_nonneg_left hl4 hCp,
    mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + Cp)]

end Auxiliary2102

end Z6
