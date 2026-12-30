module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Foundations.Rerooting
public import Z6.Proofs.MarkedTransformFactorizedEquationAux2
public import Z6.Proofs.MarkedTransformFactorizedEquationAux3
public import Z6.Proofs.MarkedTransformFactorizedEquationAux5
public import Z6.Proofs.MarkedTransformFactorizedEquationAux6
import Z6.Foundations.Brackets

/-!
# Marked transform factorized equation: one unordered partition
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary807

/-- The merger term of the partition with side `I`. -/
@[expose] noncomputable def Tm (L : ℕ) (β : ℝ≥0) {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6))
    (I : Finset (Fin (n + 2))) : ℂ :=
  rootBracketComplex L β (fun ω A =>
    ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
      ((((A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B).toReal : ℝ) : ℂ) *
        (mt L β h I A * mt L β h Iᶜ B.1)) / ((flowG L β * chiReal L β ^ 2 : ℝ) : ℂ)

theorem part_error {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β) (hχ : 0 < chiReal L β)
    (hindep : ∀ (A : Finset (Fin 6 → ℤ)) (E : Set (Bond → Bool)),
      MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} ∩
        closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E))
    {n : ℕ} (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0)
    (hint : ∀ J : Finset (Fin (n + 2)), (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      ‖mt L β h J (cluster ω 0)‖ₑ ∂percolationMeasure L β) < ⊤)
    (m : ℕ) (hm : n + 1 ≤ m) (R' ε1 : ℝ)
    (hfac : ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ R' →
      ∀ f g : Set (Fin 6 → ℤ) → ℂ, IsCovariant θ f → IsCovariant θ g →
        (∀ A : Finset (Fin 6 → ℤ), ‖f A‖ ≤ 1 + normalizedVolume L β A ^ m ∧
          ‖g A‖ ≤ 1 + normalizedVolume L β A ^ m) →
        ‖clusterInner L β f (contactOperator L β g) -
          clusterInner L β f (fourierMark θ) * clusterInner L β (fourierMark θ) g‖ < ε1)
    (I : Finset (Fin (n + 2)))
    (hR' : torusFreqNorm (-(∑ i ∈ I, h i)) * corrLength L β ≤ R')
    (hfin : rootBracket L β (fun ω A =>
      ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
        ((A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B) *
          ‖mt L β h I A * mt L β h Iᶜ B.1‖ₑ) < ⊤) :
    ‖Tm L β h I - Em L β h I * Em L β h Iᶜ‖ < ε1 := by
  classical
  set f : Set Site → ℂ := fun A => conj (mt L β h I A) with hf
  set g : Set Site → ℂ := mt L β h Iᶜ with hg
  have h1 : Tm L β h I = clusterInner L β f (contactOperator L β g) := by
    have hfin' : rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          ((A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B) *
            ‖conj (f A) * g B.1‖ₑ) < ⊤ := by
      simpa only [hf, hg, Complex.conj_conj] using hfin
    have := term_eq_inner hβ hG hχ hindep f g hfin'
    unfold Tm
    simpa only [hf, hg, Complex.conj_conj] using this
  set θ : UnitAddTorus (Fin 6) := -(∑ i ∈ I, h i) with hθ
  have hsum : ∑ i ∈ Iᶜ, h i = θ := by
    have := Finset.sum_add_sum_compl I h
    rw [hh] at this
    rw [hθ]
    exact eq_neg_of_add_eq_zero_right this
  have hbound (J : Finset (Fin (n + 2))) (A : Finset (Fin 6 → ℤ)) :
      ‖mt L β h J (A : Set Site)‖ ≤ 1 + normalizedVolume L β A ^ m := by
    refine (norm_mt_le hβ h J _).trans (pow_le_one_add_pow (normalizedVolume_nonneg hβ _) ?_)
    have : J.card ≤ n + 2 := by simpa using Finset.card_le_univ J
    omega
  have hmain := hfac θ hR' f g (isCovariant_conj_mt L β h I θ hθ)
    (isCovariant_mt L β h Iᶜ θ hsum.symm) (fun A => by
      refine ⟨?_, hbound _ A⟩
      simpa only [hf, Complex.norm_conj] using hbound I A)
  have e1 : clusterInner L β f (fourierMark θ) = Em L β h I := by
    rw [← em_reroot h I (hint I)]
    unfold clusterInner
    simp only [hf, Complex.conj_conj, hθ]
  have e2 : clusterInner L β (fourierMark θ) g = Em L β h Iᶜ := by
    rw [← em_reroot h Iᶜ (hint Iᶜ), hsum]
    unfold clusterInner
    congr 2
    funext _ K
    rw [hθ, fourierMark_torus_neg, neg_neg, Complex.conj_conj]
    ring
  rw [h1, ← e1, ← e2]
  exact hmain

end Auxiliary807
end Z6

end
