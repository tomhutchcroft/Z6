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
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux2
public import Z6.Proofs.PolynomialMergerFormsUniformlyTruncatableOfInputsAux3
import Z6.Evolution.ContactoperatorSelfAdjointAux
import Z6.Proofs.CommonBoundaryWeightForm

/-!
# Polynomial merger forms: the pair-law bound for covariant tests

From the self-adjointness and the moment generator, a Cauchy-Schwarz bound on the
inner product of a test with the contact operator applied to another test.
-/

public section

open MeasureTheory ProbabilityTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary2671

open Auxiliary93
open scoped Pointwise

/-- A test function set to zero off the finite sets. -/
noncomputable def fz (f : Set Site → ℂ) : Set Site → ℂ :=
  open Classical in fun K => if K.Finite then f K else 0

theorem fz_apply {f : Set Site → ℂ} {K : Set Site} (hK : K.Finite) : fz f K = f K := by
  simp [fz, hK]

theorem fz_cov {θ : UnitAddTorus (Fin 6)} {f : Set Site → ℂ} (hf : IsCovariant θ f)
    (x : Site) (A : Set Site) : fz f ((· + x) '' A) = mFourier x θ * fz f A := by
  by_cases hA : A.Finite
  · have hB : ((· + x) '' A).Finite := hA.image _
    have himg : ((· + x) '' A) = x +ᵥ A := by
      rw [← Set.image_vadd]
      congr 1
      funext y
      simp [add_comm]
    rw [fz_apply hB, fz_apply hA, himg]
    exact hf A hA x
  · have hB : ¬ ((· + x) '' A).Finite := fun h =>
      hA ((Set.finite_image_iff (add_left_injective x).injOn).mp h)
    have h1 : fz f ((· + x) '' A) = 0 := by unfold fz; rw [ite_eq_right hB]
    have h2 : fz f A = 0 := by unfold fz; rw [ite_eq_right hA]
    rw [h1, h2, mul_zero]

theorem vb_congr_fin {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F G : Set Site → ℝ≥0∞} (h : ∀ A : Finset Site, F (A : Set Site) = G (A : Set Site)) :
    volumeBiased L β F = volumeBiased L β G :=
  le_antisymm (vb_mono_fin hβ fun A => (h A).le) (vb_mono_fin hβ fun A => (h A).ge)

theorem vbc_congr_fin {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    {F G : Set Site → ℂ} (h : ∀ K : Set Site, K.Finite → F K = G K) :
    volumeBiasedComplex L β (fun _ K => F K) = volumeBiasedComplex L β (fun _ K => G K) := by
  unfold volumeBiasedComplex
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [Auxiliary257.ae_cluster_finite hβ] with ω hω
  simp only [h _ hω]

theorem contact_fz (L : ℕ) (β : ℝ≥0) (g : Set Site → ℂ) :
    contactOperator L β (fz g) = contactOperator L β g := by
  funext K
  unfold contactOperator finLift
  by_cases hK : K.Finite
  · simp only [hK, dite_true]
    congr 3
    funext ω
    refine tsum_congr fun B => ?_
    by_cases hB : B.1.Finite
    · rw [fz_apply hB]
    · have : B.1.encard = ⊤ := Set.encard_eq_top_iff.mpr hB
      simp [this]
  · simp [hK]

theorem enorm_mFourier (z : Site) (θ : UnitAddTorus (Fin 6)) : ‖mFourier z θ‖ₑ = 1 := by
  rw [← ofReal_norm, Auxiliary257.norm_mFourier_eq_one, ENNReal.ofReal_one]

theorem sa_pair {L : ℕ} {β : ℝ≥0} (_hL : 1 ≤ L) (hβ : (β : ℝ≥0∞) < criticalIntensity L)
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
    {θ : UnitAddTorus (Fin 6)} (f g : Set Site → ℂ) (hf : IsCovariant θ f)
    (hg : IsCovariant θ g)
    (hf2 : volumeBiased L β (fun K => ‖f K‖ₑ ^ 2) < ⊤)
    (hg2 : volumeBiased L β (fun K => ‖g K‖ₑ ^ 2) < ⊤) :
    clusterInner L β f (contactOperator L β g) =
        clusterInner L β (contactOperator L β f) g ∧
    ∀ l : ℝ, 0 < l → ‖clusterInner L β f (contactOperator L β g)‖ₑ ≤
      ENNReal.ofReal (l / 2) * Bq L β (fun K => ‖f K‖ₑ ^ 2) +
        ENNReal.ofReal (1 / (2 * l)) * Bq L β (fun K => ‖g K‖ₑ ^ 2) := by
  have hG : 0 < flowG L β := Auxiliary45.flowG_pos_of_attachment_mean hβ hmean
  have hχ : 0 < chiReal L β := chiReal_pos (by simpa using hβ)
  have hf2' : volumeBiased L β (fun K => (‖fz f K‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
    rw [vb_congr_fin hβ (G := fun K => ‖f K‖ₑ ^ 2) (fun A => by
      simp only [fz_apply A.finite_toSet]; rfl)]
    exact hf2
  have hg2' : volumeBiased L β (fun K => (‖fz g K‖₊ : ℝ≥0∞) ^ 2) < ⊤ := by
    rw [vb_congr_fin hβ (G := fun K => ‖g K‖ₑ ^ 2) (fun A => by
      simp only [fz_apply A.finite_toSet]; rfl)]
    exact hg2
  obtain ⟨h1, h2⟩ := hsa θ (fz f) (fz g) (fz_cov hf) (fz_cov hg) hf2' hg2'
  simp only [contact_fz] at h1 h2
  have e1 : clusterInner L β f (contactOperator L β g) =
      volumeBiasedComplex L β (fun _ K => conj (fz f K) * contactOperator L β g K) :=
    vbc_congr_fin hβ fun K hK => by rw [fz_apply hK]
  have e2 : clusterInner L β (contactOperator L β f) g =
      volumeBiasedComplex L β (fun _ K => conj (contactOperator L β f K) * fz g K) :=
    vbc_congr_fin hβ fun K hK => by rw [fz_apply hK]
  refine ⟨e1.trans (h1.trans e2.symm), fun l hl => ?_⟩
  rw [e1, h2, eNorm_mul]
  have hc : ‖((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)⁻¹‖ₑ =
      ENNReal.ofReal ((flowG L β * chiReal L β ^ 2)⁻¹) := by
    rw [← Complex.ofReal_inv, ← ofReal_norm, Complex.norm_real,
      Real.norm_of_nonneg (by positivity)]
  have hR := R_bound hβ hfirst hsecond (fz f) (fz g) (fun z K => by
    rw [fz_cov hg, eNorm_mul, enorm_mFourier, one_mul]) l hl
  have hBf : Bq L β (fun K => ‖fz f K‖ₑ ^ 2) = Bq L β (fun K => ‖f K‖ₑ ^ 2) :=
    by rw [Bq_eq, Bq_eq]; exact vb_congr_fin hβ fun A => by simp only [fz_apply A.finite_toSet]
  have hBg : Bq L β (fun K => ‖fz g K‖ₑ ^ 2) = Bq L β (fun K => ‖g K‖ₑ ^ 2) :=
    by rw [Bq_eq, Bq_eq]; exact vb_congr_fin hβ fun A => by simp only [fz_apply A.finite_toSet]
  rw [hBf, hBg] at hR
  rw [hc]
  calc _ ≤ ENNReal.ofReal ((flowG L β * chiReal L β ^ 2)⁻¹) *
        (ENNReal.ofReal (flowG L β * chiReal L β ^ 2) *
          (ENNReal.ofReal (l / 2) * Bq L β (fun K => ‖f K‖ₑ ^ 2) +
            ENNReal.ofReal (1 / (2 * l)) * Bq L β (fun K => ‖g K‖ₑ ^ 2))) := by gcongr
    _ = _ := by
      rw [← mul_assoc, ← ENNReal.ofReal_mul (by positivity), inv_mul_cancel₀ (by positivity),
        ENNReal.ofReal_one, one_mul]

end Auxiliary2671
end Z6
