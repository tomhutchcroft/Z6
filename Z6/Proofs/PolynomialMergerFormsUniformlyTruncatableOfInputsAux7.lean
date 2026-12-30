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
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux6
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.CommonBoundaryWeightForm

/-!
# Polynomial merger forms: the pair-law bound for polynomially bounded tests
-/

public section

open MeasureTheory ProbabilityTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2671

open Auxiliary93

theorem half_bound {a u B : ℝ≥0∞} (h : B ≤ a ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) :
    B ^ (1 / 2 : ℝ) ≤ a ^ (1 / 4 : ℝ) * u ^ (1 / 4 : ℝ) := by
  calc B ^ (1 / 2 : ℝ) ≤ (a ^ (1 / 2 : ℝ) * u ^ (1 / 2 : ℝ)) ^ (1 / 2 : ℝ) :=
        ENNReal.rpow_le_rpow h (by norm_num)
    _ = _ := by
      rw [ENNReal.mul_rpow_of_nonneg _ _ (by norm_num), ← ENNReal.rpow_mul, ← ENNReal.rpow_mul]
      norm_num

theorem pair_bound {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hmean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1)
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
    (hsa : ∀ (θ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ)
      (_hf : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), f ((· + x) '' A) = mFourier x θ * f A)
      (_hg : ∀ (x : Fin 6 → ℤ) (A : Set (Fin 6 → ℤ)), g ((· + x) '' A) = mFourier x θ * g A)
      (_hf2 : volumeBiased L β (fun K => (‖f K‖₊ : ℝ≥0∞) ^ 2) < ⊤)
      (_hg2 : volumeBiased L β (fun K => (‖g K‖₊ : ℝ≥0∞) ^ 2) < ⊤),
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
    {m : ℕ} {C : ℝ} (hC : MomBound L β (4 * m + 1) C)
    {θ : UnitAddTorus (Fin 6)} (f g : Set Site → ℂ) (hf : IsCovariant θ f)
    (hg : IsCovariant θ g) (hfe : Env L β m f) (hge : Env L β m g) :
    eta1 L β < ⊤ ∧ Bq L β (fun K => ‖f K‖ₑ ^ 2) < ⊤ ∧ Bq L β (fun K => ‖g K‖ₑ ^ 2) < ⊤ ∧
    volumeBiased L β (fun K => ‖f K‖ₑ ^ 4) < ⊤ ∧ volumeBiased L β (fun K => ‖g K‖ₑ ^ 4) < ⊤ ∧
    ‖clusterInner L β f (contactOperator L β g)‖ₑ ≤
      Bq L β (fun K => ‖f K‖ₑ ^ 2) ^ (1 / 2 : ℝ) * Bq L β (fun K => ‖g K‖ₑ ^ 2) ^ (1 / 2 : ℝ) ∧
    Bq L β (fun K => ‖f K‖ₑ ^ 2) ^ (1 / 2 : ℝ) * Bq L β (fun K => ‖g K‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
      (1 + eta1 L β) ^ (1 / 2 : ℝ) * volumeBiased L β (fun K => ‖f K‖ₑ ^ 4) ^ (1 / 4 : ℝ) *
        volumeBiased L β (fun K => ‖g K‖ₑ ^ 4) ^ (1 / 4 : ℝ) := by
  have hU4 : ∀ {h : Set Site → ℂ}, Env L β m h → volumeBiased L β (fun K => ‖h K‖ₑ ^ 4) < ⊤ :=
    fun he => lt_of_le_of_lt (vb_env_pow hβ hC he (le_refl 4)) ENNReal.ofReal_lt_top
  have hU2 : ∀ {h : Set Site → ℂ}, Env L β m h → volumeBiased L β (fun K => ‖h K‖ₑ ^ 2) < ⊤ :=
    fun he => lt_of_le_of_lt (vb_env_pow hβ hC he (by norm_num)) ENNReal.ofReal_lt_top
  obtain ⟨_, heta⟩ := vb_D_sq hL hβ hmean
  have hBf := B_le_eta hL hβ hmean f (hU4 hfe).ne
  have hBg := B_le_eta hL hβ hmean g (hU4 hge).ne
  have hfin : ∀ {h : Set Site → ℂ}, Env L β m h →
      Bq L β (fun K => ‖h K‖ₑ ^ 2) < ⊤ := by
    intro h he
    refine lt_of_le_of_lt (B_le_eta hL hβ hmean h (hU4 he).ne) ?_
    exact ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg (by norm_num)
      (ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, heta⟩).ne)
      (ENNReal.rpow_lt_top_of_nonneg (by norm_num) (hU4 he).ne)
  have hmain := (sa_pair hL hβ hmean hfirst hsecond hsa f g hf hg (hU2 hfe) (hU2 hge)).2
  refine ⟨heta, hfin hfe, hfin hge, hU4 hfe, hU4 hge, ?_, ?_⟩
  · exact enn_cs_of_amgm (hfin hfe).ne (hfin hge).ne hmain
  · calc _ ≤ ((1 + eta1 L β) ^ (1 / 4 : ℝ) * volumeBiased L β (fun K => ‖f K‖ₑ ^ 4) ^ (1 / 4 : ℝ)) *
          ((1 + eta1 L β) ^ (1 / 4 : ℝ) * volumeBiased L β (fun K => ‖g K‖ₑ ^ 4) ^ (1 / 4 : ℝ)) :=
          mul_le_mul' (half_bound hBf) (half_bound hBg)
      _ = _ := by
        have : (1 + eta1 L β) ^ (1 / 2 : ℝ) = (1 + eta1 L β) ^ (1 / 4 : ℝ) *
            (1 + eta1 L β) ^ (1 / 4 : ℝ) := by
          rw [← ENNReal.rpow_add_of_nonneg _ _ (by norm_num) (by norm_num)]
          norm_num
        rw [this]
        ring

end Auxiliary2671
end Z6
