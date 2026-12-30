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
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux7
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.FourierVarianceThresholds
import Z6.Proofs.CommonBoundaryWeightForm

/-!
# Polynomial merger forms: inner products with the Fourier mark and the contact operator
-/

public section

open MeasureTheory ProbabilityTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2671

open Auxiliary93

/-- The consequences of the inputs used in the pair-law bounds. -/
structure PairInputs (L : ℕ) (β : ℝ≥0) : Prop where
  mean : volumeBiasedReal L β (finLift (attachRate L β 1)) = 1
  first : ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f A) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)
  second : ∀ f : Set (Fin 6 → ℤ) → ℝ≥0∞,
        (∀ (z : Fin 6 → ℤ) (K : Set (Fin 6 → ℤ)), f ((· + z) '' K) = f K) →
        rootBracket L β (fun ω A =>
            ∑' B : {B : Set (Fin 6 → ℤ) // B ∈ clusters ω ∧ B ≠ A},
              (A.encard : ℝ≥0∞) * ((B : Set (Fin 6 → ℤ)).encard : ℝ≥0∞) * mergeRate L A B *
                f B) =
          ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
            volumeBiased L β (fun K => ENNReal.ofReal (finLift (attachRate L β 1) K) * f K)
  sa : ∀ (θ : UnitAddTorus (Fin 6)) (f g : Set (Fin 6 → ℤ) → ℂ)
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
                  (conj (f A) * g B))

theorem pair_bound' {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (P : PairInputs L β) {m : ℕ} {C : ℝ} (hC : MomBound L β (4 * m + 1) C)
    {θ : UnitAddTorus (Fin 6)} (f g : Set Site → ℂ) (hf : IsCovariant θ f)
    (hg : IsCovariant θ g) (hfe : Env L β m f) (hge : Env L β m g) :
    eta1 L β < ⊤ ∧ Bq L β (fun K => ‖f K‖ₑ ^ 2) < ⊤ ∧ Bq L β (fun K => ‖g K‖ₑ ^ 2) < ⊤ ∧
    volumeBiased L β (fun K => ‖f K‖ₑ ^ 4) < ⊤ ∧ volumeBiased L β (fun K => ‖g K‖ₑ ^ 4) < ⊤ ∧
    ‖clusterInner L β f (contactOperator L β g)‖ₑ ≤
      Bq L β (fun K => ‖f K‖ₑ ^ 2) ^ (1 / 2 : ℝ) * Bq L β (fun K => ‖g K‖ₑ ^ 2) ^ (1 / 2 : ℝ) ∧
    Bq L β (fun K => ‖f K‖ₑ ^ 2) ^ (1 / 2 : ℝ) * Bq L β (fun K => ‖g K‖ₑ ^ 2) ^ (1 / 2 : ℝ) ≤
      (1 + eta1 L β) ^ (1 / 2 : ℝ) * volumeBiased L β (fun K => ‖f K‖ₑ ^ 4) ^ (1 / 4 : ℝ) *
        volumeBiased L β (fun K => ‖g K‖ₑ ^ 4) ^ (1 / 4 : ℝ) :=
  pair_bound hL hβ P.mean P.first P.second P.sa hC f g hf hg hfe hge

theorem cov_finset' {θ : UnitAddTorus (Fin 6)} {f : Set Site → ℂ} (hf : IsCovariant θ f) :
    Cov θ f := by
  unfold Cov
  intro A z
  rw [← Auxiliary257.finset_vadd_eq_image, Finset.coe_vadd_finset]
  exact hf _ A.finite_toSet z

theorem vb_energy_T {L : ℕ} {β : ℝ≥0} (hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {θ : UnitAddTorus (Fin 6)} (g : Set Site → ℂ) (hg : IsCovariant θ g)
    (hg2 : volumeBiased L β (fun K => ‖g K‖ₑ ^ 2) < ⊤) :
    volumeBiased L β (fun K => ‖contactOperator L β g K‖ₑ ^ 2) < ⊤ := by
  have he := contact_energy hL hβ g (cov_finset' hg) (energy_finite hβ g hg2)
  have he' : (∑' A : Finset Site, rootedMass L β A *
      ‖contactOperator L β g (A : Set Site)‖ₑ ^ 2) < ⊤ := by
    unfold energy at he
    exact he
  rw [vb_eq hβ]
  exact ENNReal.div_lt_top he'.ne (by
    rw [← chi_ofReal' hβ]
    simpa using chiReal_pos (by simpa using hβ))

theorem vb_prod_lt_top {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {u v : Set Site → ℂ} (hu : volumeBiased L β (fun K => ‖u K‖ₑ ^ 2) < ⊤)
    (hv : volumeBiased L β (fun K => ‖v K‖ₑ ^ 2) < ⊤) :
    volumeBiased L β (fun K => ‖conj (u K) * v K‖ₑ) < ⊤ := by
  have hc : ∀ x : ℂ, ‖conj x‖ₑ = ‖x‖ₑ := fun x => by simp only [← ofReal_norm, Complex.norm_conj]
  have hpt : ∀ K, ‖conj (u K) * v K‖ₑ ≤ ‖u K‖ₑ ^ 2 + ‖v K‖ₑ ^ 2 := by
    intro K
    rw [eNorm_mul, hc]
    rcases le_total ‖u K‖ₑ ‖v K‖ₑ with h | h
    · calc _ ≤ ‖v K‖ₑ * ‖v K‖ₑ := by gcongr
        _ = ‖v K‖ₑ ^ 2 := (sq _).symm
        _ ≤ _ := le_add_left le_rfl
    · calc _ ≤ ‖u K‖ₑ * ‖u K‖ₑ := by gcongr
        _ = ‖u K‖ₑ ^ 2 := (sq _).symm
        _ ≤ _ := le_add_right le_rfl
  refine lt_of_le_of_lt (vb_mono hβ hpt) ?_
  rw [vb_add hβ]
  exact ENNReal.add_lt_top.mpr ⟨hu, hv⟩

theorem enorm_inner_le {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (u v : Set Site → ℂ) :
    ‖clusterInner L β u v‖ₑ ≤ volumeBiased L β (fun K => ‖u K‖ₑ * ‖v K‖ₑ) := by
  have := enorm_vbc_le hβ (fun K => conj (u K) * v K)
  refine this.trans (le_of_eq ?_)
  congr 1
  funext K
  rw [eNorm_mul]
  simp only [← ofReal_norm, Complex.norm_conj]

theorem enorm_mark_le {θ : UnitAddTorus (Fin 6)} (A : Finset Site) :
    ‖fourierMark θ (A : Set Site)‖ₑ ≤ 1 := by
  unfold fourierMark
  rw [Set.encard_coe_eq_coe_finsetCard, ENat.toENNReal_coe, ENNReal.toReal_natCast]
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  have hc : (0 : ℝ) < A.card := by exact_mod_cast hA.card_pos
  have h1 : ‖(∑' x : (A : Set Site), mFourier (x : Site) θ)‖ ≤ A.card := by
    rw [Finset.tsum_subtype' A (fun x => mFourier x θ)]
    refine (norm_sum_le _ _).trans ?_
    simp [Auxiliary257.norm_mFourier_eq_one]
  rw [← ofReal_norm, ENNReal.ofReal_le_one, norm_mul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg hc.le]
  rw [inv_mul_le_iff₀ hc]
  simpa using h1

end Auxiliary2671
end Z6
