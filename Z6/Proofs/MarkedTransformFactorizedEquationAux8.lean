module

public import Mathlib
public import Z6.Defs.Frontier
public import Z6.Defs.Sec2
public import Z6.Defs.Sec6
public import Z6.Defs.Sec10
public import Z6.Foundations.Rerooting
public import Z6.Proofs.MarkedTransformFactorizedEquationAux2
public import Z6.Proofs.MarkedTransformFactorizedEquationAux3
public import Z6.Proofs.MarkedTransformFactorizedEquationAux4
public import Z6.Proofs.MarkedTransformFactorizedEquationAux6
public import Z6.Proofs.MarkedTransformFactorizedEquationAux7
import Z6.Foundations.ClusterConditioning
import Z6.Proofs.MarkedRowCrudeSquareBound
import Z6.Proofs.FourierVarianceThresholds

/-!
# Marked transform factorized equation: the estimate at a fixed intensity
-/

public section

open MeasureTheory UnitAddTorus Filter Set
open scoped NNReal ENNReal Topology ComplexConjugate

namespace Z6
namespace Auxiliary807

theorem core_at {L : ℕ} {β : ℝ≥0} (hβ : (β : ℝ≥0∞) < criticalIntensity L)
    (hG : 0 < flowG L β)
    {n : ℕ} (hn : 1 ≤ n) (h : Fin (n + 2) → UnitAddTorus (Fin 6)) (hh : ∑ i, h i = 0)
    (hint : ∀ J : Finset (Fin (n + 2)), (∫⁻ ω, ((cluster ω 0).encard : ℝ≥0∞) *
      ‖mt L β h J (cluster ω 0)‖ₑ ∂percolationMeasure L β) < ⊤)
    (m : ℕ) (hm : n + 1 ≤ m) (R' ε1 : ℝ) (hε1 : 0 < ε1)
    (hfac : ∀ θ : UnitAddTorus (Fin 6), torusFreqNorm θ * corrLength L β ≤ R' →
      ∀ f g : Set (Fin 6 → ℤ) → ℂ, IsCovariant θ f → IsCovariant θ g →
        (∀ A : Finset (Fin 6 → ℤ), ‖f A‖ ≤ 1 + normalizedVolume L β A ^ m ∧
          ‖g A‖ ≤ 1 + normalizedVolume L β A ^ m) →
        ‖clusterInner L β f (contactOperator L β g) -
          clusterInner L β f (fourierMark θ) * clusterInner L β (fourierMark θ) g‖ < ε1)
    (hR' : ∀ I : Finset (Fin (n + 2)),
      torusFreqNorm (-(∑ i ∈ I, h i)) * corrLength L β ≤ R')
    (hfin : ∀ I : Finset (Fin (n + 2)), 0 ∈ I → Iᶜ.Nonempty →
      rootBracket L β (fun ω A =>
        ∑' B : {B : Set Site // B ∈ clusters ω ∧ B ≠ A},
          ((A.encard : ℝ≥0∞) * (B.1.encard : ℝ≥0∞) * mergeRate L A B) *
            ‖mt L β h I A * mt L β h Iᶜ B.1‖ₑ) < ⊤)
    (P : Fin (n + 2) → ℝ)
    (hP : ∀ i, ‖((phi L β (-(h i)) : ℝ) : ℂ) - (P i : ℂ)‖ *
      ‖markedTransform L β h hh‖ ≤ ε1)
    (parts parts2 : Finset (Finset (Fin (n + 2))))
    (hparts : ∀ I, I ∈ parts ↔ 0 ∈ I ∧ Iᶜ.Nonempty)
    (hparts2 : ∀ I, I ∈ parts2 ↔ 0 ∈ I ∧ 2 ≤ I.card ∧ 2 ≤ Iᶜ.card) :
    ‖∑ I ∈ parts, Tm L β h I - ((∑ i, P i : ℝ) • markedTransform L β h hh +
      ∑ I ∈ parts2, Em L β h I * Em L β h Iᶜ)‖ < 2 ^ (n + 2) * (2 * ε1) := by
  classical
  have hχ : 0 < chiReal L β := Auxiliary214.chiReal_pos' hβ
  have hindep : ∀ (A : Finset (Fin 6 → ℤ)) (E : Set (Bond → Bool)), MeasurableSet E →
      percolationMeasure L β ({ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} ∩ closeAt A ⁻¹' E) =
        percolationMeasure L β {ω | cluster ω 0 = (A : Set (Fin 6 → ℤ))} *
          percolationMeasure L β (closeAt A ⁻¹' E) :=
    fun A E hE => cluster_conditioning_indep L β A 0 hE
  have hpe : ∀ I : Finset (Fin (n + 2)), 0 ∈ I → Iᶜ.Nonempty →
      ‖Tm L β h I - Em L β h I * Em L β h Iᶜ‖ < ε1 := fun I h0 hne =>
    part_error hβ hG hχ hindep h hh hint m hm R' ε1 hfac I (hR' I) (hfin I h0 hne)
  have hFv : ∀ j : Fin (n + 2), Em L β h (Finset.univ.erase j) = markedTransform L β h hh :=
    fun j => (em_erase_eq L β h hh hint j).trans (markedTransform_eq_em_erase L β n h hh).symm
  refine lt_of_lt_of_eq (core_sum n hn parts parts2 hparts hparts2 (Tm L β h) (Em L β h) P
    (markedTransform L β h hh) (2 * ε1) ?_ ?_) rfl
  · intro I hI
    obtain ⟨h0, -, h3⟩ := (hparts2 I).mp hI
    have := hpe I h0 (Finset.card_pos.mp (by omega))
    linarith
  · intro i
    have hmem0 := zero_mem_sing n i
    have hne : (sing n i)ᶜ.Nonempty := Finset.card_pos.mp (by
      rw [sing_compl_card]; split_ifs <;> omega)
    have h1 := hpe _ hmem0 hne
    by_cases hi : i = 0
    · subst hi
      have e1 : Em L β h (sing n 0) = ((phi L β (-(h 0)) : ℝ) : ℂ) := by
        rw [sing_zero]; exact em_singleton hβ h 0 (hint _)
      have e2 : Em L β h (sing n 0)ᶜ = markedTransform L β h hh := by
        rw [sing_zero, Finset.compl_singleton]; exact hFv 0
      rw [e1, e2] at h1
      have : ‖((phi L β (-(h 0)) : ℝ) : ℂ) * markedTransform L β h hh -
          (P 0 : ℂ) * markedTransform L β h hh‖ ≤ ε1 := by
        rw [← sub_mul, norm_mul]; exact hP 0
      have := norm_sub_le_norm_sub_add_norm_sub (Tm L β h (sing n 0))
        (((phi L β (-(h 0)) : ℝ) : ℂ) * markedTransform L β h hh)
        ((P 0 : ℂ) * markedTransform L β h hh)
      linarith
    · have e1 : Em L β h (sing n i) = markedTransform L β h hh := by
        rw [sing_ne n hi]; exact hFv i
      have e2 : Em L β h (sing n i)ᶜ = ((phi L β (-(h i)) : ℝ) : ℂ) := by
        rw [sing_ne n hi, ← Finset.compl_singleton, compl_compl]
        exact em_singleton hβ h i (hint _)
      rw [e1, e2] at h1
      have : ‖markedTransform L β h hh * ((phi L β (-(h i)) : ℝ) : ℂ) -
          (P i : ℂ) * markedTransform L β h hh‖ ≤ ε1 := by
        rw [mul_comm (markedTransform L β h hh), ← sub_mul, norm_mul]; exact hP i
      have := norm_sub_le_norm_sub_add_norm_sub (Tm L β h (sing n i))
        (markedTransform L β h hh * ((phi L β (-(h i)) : ℝ) : ℂ))
        ((P i : ℂ) * markedTransform L β h hh)
      linarith

end Auxiliary807
end Z6

end
