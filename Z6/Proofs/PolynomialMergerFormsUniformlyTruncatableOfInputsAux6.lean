module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec3
public import Z6.Defs.Sec6
public import Z6.Foundations.EntryParameters
public import Z6.Foundations.RootedLaw
public import Z6.Proofs.AlternatingExposureBoundaryIdentityAux
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux3
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux4
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux5
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.CommonBoundaryWeightForm

/-!
# Polynomial merger forms: moments of polynomially bounded tests

Moment bounds for tests dominated by `1 + Z^m` and for their parts above a truncation level.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2671

open Auxiliary93
open scoped Pointwise

theorem env_pow_real {x : ℝ} (hx : 0 ≤ x) (m j : ℕ) :
    (1 + x ^ m) ^ j ≤ 2 ^ j * (1 + x ^ (m * j)) := by
  have ha : 0 ≤ x ^ m := pow_nonneg hx m
  rw [pow_mul]
  rcases le_total (x ^ m) 1 with h | h
  · calc (1 + x ^ m) ^ j ≤ 2 ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
      _ ≤ _ := by
        have : 0 ≤ (x ^ m) ^ j := pow_nonneg ha j
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) j]
  · calc (1 + x ^ m) ^ j ≤ (2 * x ^ m) ^ j := pow_le_pow_left₀ (by positivity) (by linarith) j
      _ = 2 ^ j * (x ^ m) ^ j := mul_pow _ _ _
      _ ≤ _ := by
        have : 0 ≤ (x ^ m) ^ j := pow_nonneg ha j
        nlinarith [pow_pos (show (0 : ℝ) < 2 by norm_num) j]

/-- Envelope of a test by `1 + Z^m` on finite sets. -/
def Env (L : ℕ) (β : ℝ≥0) (m : ℕ) (f : Set Site → ℂ) : Prop :=
  ∀ A : Finset Site, ‖f A‖ ≤ 1 + normalizedVolume L β A ^ m

theorem enorm_env_pow {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {m : ℕ}
    {f : Set Site → ℂ} (hf : Env L β m f) (A : Finset Site) (j : ℕ) :
    ‖f A‖ₑ ^ j ≤ ENNReal.ofReal (2 ^ j) *
      (1 + ENNReal.ofReal (normalizedVolume L β A) ^ (m * j)) := by
  have hz : 0 ≤ normalizedVolume L β (A : Set Site) := Auxiliary214.normalizedVolume_nonneg hβ _
  rw [← ofReal_norm, ← ENNReal.ofReal_pow (norm_nonneg _)]
  calc _ ≤ ENNReal.ofReal ((1 + normalizedVolume L β A ^ m) ^ j) :=
        ENNReal.ofReal_le_ofReal (pow_le_pow_left₀ (norm_nonneg _) (hf A) j)
    _ ≤ ENNReal.ofReal (2 ^ j * (1 + normalizedVolume L β A ^ (m * j))) :=
        ENNReal.ofReal_le_ofReal (env_pow_real hz m j)
    _ = _ := by
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by norm_num) (by positivity),
        ENNReal.ofReal_pow hz, ENNReal.ofReal_one]

/-- The moment hypothesis. -/
def MomBound (L : ℕ) (β : ℝ≥0) (M : ℕ) (C : ℝ) : Prop :=
  ∀ n ≤ M, volumeBiased L β (fun A => ENNReal.ofReal (normalizedVolume L β A) ^ n) ≤
    ENNReal.ofReal C

theorem vb_env_pow {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {m : ℕ} {C : ℝ}
    (hC : MomBound L β (4 * m + 1) C) {f : Set Site → ℂ} (hf : Env L β m f) {j : ℕ}
    (hj : j ≤ 4) :
    volumeBiased L β (fun K => ‖f K‖ₑ ^ j) ≤ ENNReal.ofReal (2 ^ j * (1 + C)) := by
  have hmj : m * j ≤ 4 * m + 1 := by nlinarith
  calc _ ≤ volumeBiased L β (fun K => ENNReal.ofReal (2 ^ j) *
        (1 + ENNReal.ofReal (normalizedVolume L β K) ^ (m * j))) :=
        vb_mono_fin hβ fun A => enorm_env_pow hβ hf A j
    _ = ENNReal.ofReal (2 ^ j) * (1 + volumeBiased L β (fun K =>
        ENNReal.ofReal (normalizedVolume L β K) ^ (m * j))) := by
      rw [vb_const_mul hβ, vb_add hβ, Auxiliary265.volumeBiased_one hβ]
    _ ≤ ENNReal.ofReal (2 ^ j) * (1 + ENNReal.ofReal C) := by
      gcongr
      exact hC _ hmj
    _ ≤ _ := by
      have hC0 : 0 ≤ C := by
        have h0 := hC 0 (Nat.zero_le _)
        simp only [pow_zero, Auxiliary265.volumeBiased_one hβ] at h0
        have := ENNReal.toReal_mono ENNReal.ofReal_ne_top h0
        by_contra hh
        push Not at hh
        rw [ENNReal.ofReal_of_nonpos hh.le] at h0
        simp at h0
      rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by norm_num) hC0,
        ENNReal.ofReal_one]

/-- The part of a test above the truncation level. -/
noncomputable def tailPart (L : ℕ) (β : ℝ≥0) (H : ℝ) (f : Set Site → ℂ) : Set Site → ℂ :=
  open Classical in fun K => if normalizedVolume L β K ≤ H then 0 else f K

/-- The part of a test below the truncation level. -/
noncomputable def cutPart (L : ℕ) (β : ℝ≥0) (H : ℝ) (f : Set Site → ℂ) : Set Site → ℂ :=
  open Classical in fun K => if normalizedVolume L β K ≤ H then f K else 0

theorem cutPart_eq (L : ℕ) (β : ℝ≥0) (H : ℝ) (f : Set Site → ℂ) :
    cutPart L β H f = fun A => if normalizedVolume L β A ≤ H then f A else 0 := by
  unfold cutPart
  funext A
  split_ifs <;> rfl

theorem cutPart_add_tailPart (L : ℕ) (β : ℝ≥0) (H : ℝ) (f : Set Site → ℂ) (K : Set Site) :
    f K = cutPart L β H f K + tailPart L β H f K := by
  unfold cutPart tailPart
  split_ifs <;> simp

theorem normalizedVolume_vadd' (L : ℕ) (β : ℝ≥0) (x : Site) (A : Set Site) :
    normalizedVolume L β (x +ᵥ A) = normalizedVolume L β A := by
  have : (x +ᵥ A).encard = A.encard := by
    rw [← Set.image_vadd]
    exact (add_right_injective x).injOn.encard_image
  simp only [normalizedVolume, this]

theorem isCovariant_cutPart (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (H : ℝ)
    {f : Set Site → ℂ} (hf : IsCovariant θ f) : IsCovariant θ (cutPart L β H f) := by
  intro A hA x
  simp only [cutPart, normalizedVolume_vadd', hf A hA x]
  by_cases h : normalizedVolume L β A ≤ H <;> simp [h]

theorem isCovariant_tailPart (L : ℕ) (β : ℝ≥0) (θ : UnitAddTorus (Fin 6)) (H : ℝ)
    {f : Set Site → ℂ} (hf : IsCovariant θ f) : IsCovariant θ (tailPart L β H f) := by
  intro A hA x
  simp only [tailPart, normalizedVolume_vadd', hf A hA x]
  by_cases h : normalizedVolume L β A ≤ H <;> simp [h]

theorem env_cutPart {L : ℕ} {β : ℝ≥0} {m : ℕ} (H : ℝ) {f : Set Site → ℂ} (hf : Env L β m f) :
    Env L β m (cutPart L β H f) := by
  intro A
  have h0 : (0 : ℝ) ≤ 1 + normalizedVolume L β A ^ m := le_trans (norm_nonneg _) (hf A)
  unfold cutPart
  split_ifs
  · exact hf A
  · simpa using h0

theorem env_tailPart {L : ℕ} {β : ℝ≥0} {m : ℕ} (H : ℝ) {f : Set Site → ℂ} (hf : Env L β m f) :
    Env L β m (tailPart L β H f) := by
  intro A
  have h0 : (0 : ℝ) ≤ 1 + normalizedVolume L β A ^ m := le_trans (norm_nonneg _) (hf A)
  unfold tailPart
  split_ifs
  · simpa using h0
  · exact hf A

theorem tail_pow_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {m : ℕ} {H : ℝ}
    (hH : 1 ≤ H) {f : Set Site → ℂ} (hf : Env L β m f) (A : Finset Site) {j : ℕ}
    (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    ‖tailPart L β H f A‖ₑ ^ j ≤ ENNReal.ofReal (2 ^ (j + 1) / H) *
      ENNReal.ofReal (normalizedVolume L β A) ^ (4 * m + 1) := by
  have hz : 0 ≤ normalizedVolume L β (A : Set Site) := Auxiliary214.normalizedVolume_nonneg hβ _
  by_cases h : normalizedVolume L β (A : Set Site) ≤ H
  · have : tailPart L β H f A = 0 := by unfold tailPart; rw [ite_eq_left_iff.mpr (fun hh => absurd h hh)]
    rw [this]
    simp [zero_pow (by omega : j ≠ 0)]
  · push Not at h
    have : tailPart L β H f A = f A := by unfold tailPart; rw [ite_eq_right_iff.mpr (fun hh => absurd hh (not_le.mpr h))]
    rw [this]
    set Z := normalizedVolume L β (A : Set Site)
    have hZ1 : 1 ≤ Z := hH.trans h.le
    have hmj : m * j ≤ 4 * m := by nlinarith
    have e1 : Z ^ (m * j) * H ≤ Z ^ (4 * m + 1) := by
      calc Z ^ (m * j) * H ≤ Z ^ (m * j) * Z := by gcongr
        _ = Z ^ (m * j + 1) := (pow_succ _ _).symm
        _ ≤ Z ^ (4 * m + 1) := pow_le_pow_right₀ hZ1 (by omega)
    have e2 : 1 ≤ Z ^ (m * j) := one_le_pow₀ hZ1
    have hHp : 0 < H := by linarith
    calc ‖f A‖ₑ ^ j ≤ ENNReal.ofReal (2 ^ j) *
          (1 + ENNReal.ofReal (normalizedVolume L β A) ^ (m * j)) := enorm_env_pow hβ hf A j
      _ = ENNReal.ofReal (2 ^ j * (1 + Z ^ (m * j))) := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_add (by norm_num) (by positivity),
          ENNReal.ofReal_pow hz, ENNReal.ofReal_one]
      _ ≤ ENNReal.ofReal (2 ^ (j + 1) / H * Z ^ (4 * m + 1)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        rw [div_mul_eq_mul_div, le_div_iff₀ hHp, pow_succ]
        have e3 : (1 + Z ^ (m * j)) * H ≤ 2 * Z ^ (4 * m + 1) := by
          nlinarith [mul_le_mul_of_nonneg_right e2 hHp.le, e1]
        nlinarith [mul_le_mul_of_nonneg_left e3 (pow_pos (show (0 : ℝ) < 2 by norm_num) j).le]
      _ = _ := by
        rw [ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow hz]

theorem vb_tail_pow {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L) {m : ℕ} {C H : ℝ}
    (hC : MomBound L β (4 * m + 1) C) (hH : 1 ≤ H) {f : Set Site → ℂ} (hf : Env L β m f)
    {j : ℕ} (hj1 : 1 ≤ j) (hj4 : j ≤ 4) :
    volumeBiased L β (fun K => ‖tailPart L β H f K‖ₑ ^ j) ≤
      ENNReal.ofReal (2 ^ (j + 1) / H * C) := by
  calc _ ≤ volumeBiased L β (fun K => ENNReal.ofReal (2 ^ (j + 1) / H) *
        ENNReal.ofReal (normalizedVolume L β K) ^ (4 * m + 1)) :=
        vb_mono_fin hβ fun A => tail_pow_le hβ hH hf A hj1 hj4
    _ = ENNReal.ofReal (2 ^ (j + 1) / H) * volumeBiased L β (fun K =>
        ENNReal.ofReal (normalizedVolume L β K) ^ (4 * m + 1)) := vb_const_mul hβ _ _
    _ ≤ ENNReal.ofReal (2 ^ (j + 1) / H) * ENNReal.ofReal C := by
        gcongr
        exact hC _ le_rfl
    _ = _ := by
        rw [← ENNReal.ofReal_mul (by positivity)]

end Auxiliary2671
end Z6
